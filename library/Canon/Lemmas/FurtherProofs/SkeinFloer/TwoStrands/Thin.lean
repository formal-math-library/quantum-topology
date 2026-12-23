/-
Framed links whose centre lines miss a torus.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.TwoStrands.Defs
import Canon.Lemmas.Skein.PunctureIsotopy

/-!
# Framed links whose centre lines miss a torus

A framed link whose centre lines miss one of the tori of a thickened torus is isotopic to a thinner
one, which misses the torus.

## Main results

* `FurtherProofs.SkeinFloer.isCompact_gridTorus`: the tori are compact.
* `FurtherProofs.SkeinFloer.mk_mem_splitSpan_of_hasCoreSet`: the class of such a framed link.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {π : EuclideanSpace ℝ (Fin 3) → M}

/-- The torus of the points with third coordinate `h` is compact. -/
theorem isCompact_gridTorus (hπ : IsLatticeCover I π gridLattice) (h : ℝ) :
    IsCompact (π '' {p : EuclideanSpace ℝ (Fin 3) | p 2 = h}) := by
  have hset : π '' {p : EuclideanSpace ℝ (Fin 3) | p 2 = h} =
      (fun q : ℝ × ℝ => π !₂[q.1, q.2, h]) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(Int.fract (p 0), Int.fract (p 1)), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
      refine (hπ.2.2.2 _ _).2 ⟨⟨-⌊p 0⌋, ?_⟩, ⟨-⌊p 1⌋, ?_⟩, ?_⟩
      · simp [← Int.self_sub_floor]
      · simp [← Int.self_sub_floor]
      · have hp2 : p 2 = h := hp
        simp [hp2]
    · rintro ⟨q, -, rfl⟩
      exact ⟨_, by simp, rfl⟩
  rw [hset]
  exact (isCompact_Icc.prod isCompact_Icc).image (hπ.1.continuous.comp (by fun_prop))

variable [IsManifold I ∞ M]

/-- A framed link whose centre lines miss one of the tori has its class in the span of the classes
of the framed links which do: it is isotopic to a thinner one. -/
theorem mk_mem_splitSpan_of_hasCoreSet [T2Space M] (o : Manifold.Orientation I M)
    (R : Type*) [CommRing R] (A : Rˣ) (hπ : IsLatticeCover I π gridLattice) {L : FramedLink I M}
    {S : Set M} (hL : HasCoreSet L S) {h : ℝ}
    (hS : ∀ p : EuclideanSpace ℝ (Fin 3), p 2 = h → π p ∉ S) :
    SkeinModule.mk o R A L ∈ splitSpan o R A π := by
  obtain ⟨n, b, hb, hLb, hcore⟩ := hL
  have hu0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨ε, hε, hεU⟩ := exists_pos_forall_mem_of_core_mem (F := fun _ => b)
    (fun i => (hb.1 i).continuous.comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => q.2))
    (fun _ _ => hb.2.1) (isCompact_gridTorus hπ h).isClosed.isOpen_compl
    (fun _ _ i s hs => by
      obtain ⟨p, hp, hps⟩ := hs
      exact hS p hp (hps ▸ (hcore _).1 ⟨i, s, rfl⟩))
  have hw0 : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  have hw1 : min (ε / 2) 1 ≤ 1 := min_le_right _ _
  have hb' := hb.thinBand hw0 hw1
  rw [SkeinModule.mk_eq_of_isotopic o R A (FramedLink.bandIsotopic_thinBand hb hw0 hw1 hLb
    (L' := ⟨_, n, _, hb', rfl⟩) rfl).isotopic]
  refine Submodule.subset_span ⟨_, h, fun p hp hpL => ?_, rfl⟩
  obtain ⟨i, s, t, ht, hst⟩ := hpL
  rw [thinBand_apply] at hst
  refine hεU 0 hu0 i s (min (ε / 2) 1 * t) ?_ ⟨p, hp, hst.symm⟩
  rw [abs_mul, abs_of_pos hw0]
  exact (mul_le_of_le_one_right hw0.le ht).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hε))

end FurtherProofs.SkeinFloer
