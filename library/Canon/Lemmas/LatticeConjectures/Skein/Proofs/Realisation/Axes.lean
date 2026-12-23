/-
The axes of the slabs and the centres of the balls of a cell system as curves.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.System

/-!
# Axes and centres

The axis of a slab and the centre of a ball are covered by smooth curves defined on the whole
line, the axes are closed in the thin part of a cell system and the centres in the manifold. So
invariants extend across them.

## Main results

* `LatticeConjectures.Skein.IsCellSystem.exists_curves_slabAxes`,
  `LatticeConjectures.Skein.exists_curves_ballCentres`: covering curves.
* `LatticeConjectures.Skein.IsCellSystem.isOpen_thinPart_diff_slabAxes`,
  `LatticeConjectures.Skein.isOpen_compl_ballCentres`: what is left is open.
-/

open CombinatorialMapB Set Real RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {P ι : Type*}

/-- The distance from the axis vanishes on the axis only. -/
theorem planarNorm_eq_zero_iff (q : ℝ × ℝ × ℝ) : planarNorm q = 0 ↔ q.1 = 0 ∧ q.2.1 = 0 := by
  rw [planarNorm, sqrt_eq_zero (by positivity), add_eq_zero_iff_of_nonneg (sq_nonneg _)
    (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]

/-- The distance from the origin vanishes at the origin only. -/
theorem spaceNorm_eq_zero_iff (q : ℝ × ℝ × ℝ) : spaceNorm q = 0 ↔ q = 0 := by
  rw [spaceNorm, sqrt_eq_zero (by positivity), add_eq_zero_iff_of_nonneg (by positivity)
    (sq_nonneg _), add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff,
    sq_eq_zero_iff, sq_eq_zero_iff]
  exact ⟨fun h => Prod.ext h.1.1 (Prod.ext h.1.2 h.2), by rintro rfl; simp⟩

omit [IsManifold I ∞ M] in
/-- The centres of balls are covered by finitely many smooth curves, constant ones. -/
theorem exists_curves_ballCentres [Finite ι] (ball : ι → ℝ × ℝ × ℝ → M) :
    ∃ (m : ℕ) (γ : Fin m → ℝ → M), (∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ j)) ∧
      ballCentres ball ⊆ ⋃ j, range (γ j) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨m, fun j _ => ball (e.symm j) 0, fun j => contMDiff_const, ?_⟩
  rintro _ hy
  obtain ⟨i, q, ⟨-, hq⟩, rfl⟩ := mem_iUnion.1 hy
  obtain rfl := (spaceNorm_eq_zero_iff q).1 hq
  exact mem_iUnion.2 ⟨e i, 0, congrArg (fun i => ball i 0) (e.symm_apply_apply i)⟩

omit [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The complement of the centres is open. -/
theorem isOpen_compl_ballCentres [T1Space M] [Finite ι] (ball : ι → ℝ × ℝ × ℝ → M) :
    IsOpen (ballCentres ball)ᶜ :=
  (isClosed_iUnion_of_finite fun _ => ((((Set.finite_singleton (0 : ℝ × ℝ × ℝ)).subset
    fun q hq => (spaceNorm_eq_zero_iff q).1 hq.2).image _).isClosed)).isOpen_compl

variable {Γ : CombinatorialMapB D V E F} {o : Manifold.Orientation I M} {G : ThickGraph Γ}
  {tube : P → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Ω : Set (ℝ × ℝ × ℝ)} {chart : ℝ × ℝ × ℝ → M}
  {slab : P → ℝ × ℝ × ℝ → M} {ball : ι → ℝ × ℝ × ℝ → M}

namespace IsCellSystem

/-- The axes of the slabs are covered by finitely many smooth curves. -/
theorem exists_curves_slabAxes [Finite P] (h : IsCellSystem o G tube Ω chart slab ball) :
    ∃ (m : ℕ) (γ : Fin m → ℝ → M), (∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ j)) ∧
      slabAxes slab ⊆ ⋃ j, range (γ j) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin P
  have hpos : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun t => by positivity
  let s : ℝ → ℝ := fun t => t / √(1 + t ^ 2)
  have hs : ContDiff ℝ ∞ s :=
    contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => (hpos t).ne')
      fun t => (sqrt_pos.2 (hpos t)).ne'
  have hmem : ∀ t, ((0 : ℝ), (0 : ℝ), s t) ∈ slabDom := fun t => by
    refine ⟨?_, abs_lt.1 ?_⟩
    · rw [(planarNorm_eq_zero_iff _).2 ⟨rfl, rfl⟩]
      norm_num
    · rw [abs_div, abs_of_pos (sqrt_pos.2 (hpos t)), div_lt_one (sqrt_pos.2 (hpos t)),
        lt_sqrt (abs_nonneg t), sq_abs]
      linarith
  refine ⟨m, fun j t => slab (e.symm j) (0, 0, s t), fun j => ?_, ?_⟩
  · exact (h.slab_family.isSpaceChart (e.symm j)).contMDiffOn.comp_contMDiff
      (contDiff_const.prodMk (contDiff_const.prodMk hs)).contMDiff hmem
  · rintro _ hy
    obtain ⟨p, q, ⟨hq, hr⟩, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨hx, hy'⟩ := (planarNorm_eq_zero_iff q).1 hr
    obtain ⟨hw, hw'⟩ : -1 < q.2.2 ∧ q.2.2 < 1 := hq.2
    have hw2 : 0 < 1 - q.2.2 ^ 2 := by nlinarith
    refine mem_iUnion.2 ⟨e p, q.2.2 / √(1 - q.2.2 ^ 2), ?_⟩
    have hst : s (q.2.2 / √(1 - q.2.2 ^ 2)) = q.2.2 := by
      have h1 : 1 + (q.2.2 / √(1 - q.2.2 ^ 2)) ^ 2 = (1 - q.2.2 ^ 2)⁻¹ := by
        rw [div_pow, sq_sqrt hw2.le]
        field_simp
        ring
      simp only [s, h1, sqrt_inv]
      field_simp
    change slab (e.symm (e p)) (0, 0, s _) = slab p q
    rw [e.symm_apply_apply, hst]
    exact congrArg (slab p) (Prod.ext hx.symm (Prod.ext hy'.symm rfl))

/-- The thin part off the axes is open. -/
theorem isOpen_thinPart_diff_slabAxes [CompleteSpace E']
    (h : IsCellSystem o G tube Ω chart slab ball) :
    IsOpen (thinPart chart Ω slab \ slabAxes slab) := by
  let S : Set (ℝ × ℝ × ℝ) := {q | q ∈ slabDom ∧ |q.2.2| < 1 / 2} \ {q | planarNorm q = 0}
  have hS : IsOpen S :=
    (isOpen_slabDom.inter (isOpen_lt (continuous_snd.comp continuous_snd).abs
      continuous_const)).sdiff (isClosed_eq continuous_planarNorm continuous_const)
  have e : thinPart chart Ω slab \ slabAxes slab = chart '' Ω ∪ ⋃ p, slab p '' S := by
    ext y
    constructor
    · rintro ⟨hy | hy, hya⟩
      · exact Or.inl hy
      · obtain ⟨p, q, hq, rfl⟩ := mem_iUnion.1 hy
        exact Or.inr (mem_iUnion.2 ⟨p, q, ⟨hq, fun h0 =>
          hya (mem_iUnion.2 ⟨p, q, ⟨hq.1, h0⟩, rfl⟩)⟩, rfl⟩)
    · rintro (hy | hy)
      · refine ⟨Or.inl hy, fun ha => ?_⟩
        obtain ⟨p, q, ⟨hq, h0⟩, rfl⟩ := mem_iUnion.1 ha
        exact Set.disjoint_left.1 (h.slab_inner p)
          (mem_image_of_mem _ ⟨hq, (le_of_eq h0).trans zero_le_one⟩) hy
      · obtain ⟨p, q, ⟨hq, h0⟩, rfl⟩ := mem_iUnion.1 hy
        refine ⟨Or.inr (mem_iUnion.2 ⟨p, q, hq, rfl⟩), fun ha => ?_⟩
        obtain ⟨p', q', ⟨hq', h0'⟩, he⟩ := mem_iUnion.1 ha
        obtain rfl : p' = p := by
          by_contra hne
          exact Set.disjoint_left.1 (h.slab_family.disjoint hne) (mem_image_of_mem _ hq')
            (he ▸ mem_image_of_mem _ hq.1)
        obtain rfl := (h.slab_family.isSpaceChart p').injOn hq' hq.1 he
        exact h0 h0'
  rw [e]
  exact h.chart_isSpaceChart.inverse.1.union (isOpen_iUnion fun p =>
    ((h.slab_family.isSpaceChart p).mono hS fun q hq => hq.1.1).inverse.1)

end IsCellSystem

end LatticeConjectures.Skein
