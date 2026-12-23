/-
The crossings of a family in general position with the axes of tubes.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Moves
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.Crossings

/-!
# Stages without crossings

The crossings of a family in general position with the axes of tubes are finitely many, and the
stages over an interval of times without crossings form one loose move off the axes.

## Main results

* `LatticeConjectures.Removal.finite_axis_crossings`: finitely many crossings.
* `LatticeConjectures.Removal.exists_crossing_gap`: a time interval with one time of crossings.
* `LatticeConjectures.Removal.isLooseMove_segment`: a loose move off the axes.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Removal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)} {W A : Set M}

/-- The stages over an interval of times without crossings form a loose move off `A`. -/
theorem isLooseMove_segment (hψ : IsSpaceChart o ψ N) (hW : MapsTo ψ N W) (F : LooseFamily C)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, shapePoints (F.shapeAt t) ⊆ N) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hoff : ∀ t ∈ uIcc a b, ∀ x ∈ shapePoints (F.shapeAt t), ψ x ∉ A)
    {T T' : InManifold C o} (h0 : T.figure = Figure.image I ψ (shapeFigure (F.shapeAt a)))
    (h1 : T'.figure = Figure.image I ψ (shapeFigure (F.shapeAt b))) :
    IsLooseMove (W \ A) T T' := by
  let e : ℝ → ℝ := fun t => a + (b - a) * Real.smoothTransition t
  have he : ContDiff ℝ ∞ e :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  have hmem : ∀ t, e t ∈ uIcc a b := fun t => by
    have h0' := Real.smoothTransition.nonneg t
    have h1' := Real.smoothTransition.le_one t
    rcases le_total a b with h | h
    · rw [uIcc_of_le h]
      constructor <;> simp only [e] <;> nlinarith
    · rw [uIcc_of_ge h]
      constructor <;> simp only [e] <;> nlinarith
  have hI : ∀ t, e t ∈ Icc (0 : ℝ) 1 := fun t => uIcc_subset_Icc ha hb (hmem t)
  have het : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y],
      ContDiff ℝ ∞ fun p : ℝ × Y => (e p.1, p.2) := fun {Y} _ _ =>
    (he.comp contDiff_fst).prodMk contDiff_snd
  let G : LooseFamily C :=
    { graph := F.graph
      colouring := F.colouring
      strand := fun r p => F.strand r (e p.1, p.2)
      framing := fun r p => F.framing r (e p.1, p.2)
      plaque := fun c p => F.plaque c (e p.1, p.2)
      strand_contDiff := fun r => (F.strand_contDiff r).comp het
      framing_contDiff := fun r => (F.framing_contDiff r).comp het
      plaque_contDiff := fun c => (F.plaque_contDiff c).comp het
      isLoose := fun t _ => F.isLoose _ (hI t) }
  refine ⟨ψ, N, G, hψ, fun t _ => ⟨hF _ (hI t), ?_⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hW (hF _ (hI t) hx), hoff _ (hmem t) x hx⟩
  · change T.figure = Figure.image I ψ (shapeFigure (F.shapeAt (e 0)))
    simpa [e] using h0
  · change T'.figure = Figure.image I ψ (shapeFigure (F.shapeAt (e 1)))
    simpa [e] using h1

variable [CompleteSpace E] {m : ℕ} {σ : Fin m → ℝ × ℝ × ℝ → M}

/-- **Crossings in general position are finitely many.** -/
theorem finite_axis_crossings (hψ : IsSpaceChart o ψ N) (hW : MapsTo ψ N W)
    (hU : IsOpen (W \ A)) (hσ : ∀ j, IsSpaceChart o (σ j) univ)
    (hdisj : Pairwise fun i j => Disjoint (range (σ i)) (range (σ j)))
    (hA : A = ⋃ j, range fun z : ℝ => σ j (0, 0, z)) (F : LooseFamily C)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, shapePoints (F.shapeAt t) ⊆ N)
    (htr : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ j z,
      σ j (0, 0, z) = ψ (F.strand r (t, s)) →
      LinearIndependent ℝ ![fderiv ℝ (F.strand r) (t, s) (1, 0),
        fderiv ℝ (F.strand r) (t, s) (0, 1),
        deriv (invFunOn ψ N ∘ fun z : ℝ => σ j (0, 0, z)) z]) (r : Fin F.graph.ribbons) :
    {p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 | ψ (F.strand r p) ∈ A}.Finite := by
  set K := {p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 | ψ (F.strand r p) ∈ A} with hK
  have hNf : IsOpen (N ∩ ψ ⁻¹' (W \ A)) :=
    hψ.contMDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen hU
  have hmemN : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, F.strand r p ∈ N := fun p hp =>
    hF p.1 hp.1 (strand_mem_shapePoints (S := F.shapeAt p.1) r hp.2)
  have hKeq : K = (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) \ F.strand r ⁻¹' (N ∩ ψ ⁻¹' (W \ A)) := by
    ext p
    constructor
    · rintro ⟨hp, hA'⟩
      exact ⟨hp, fun h => h.2.2 hA'⟩
    · rintro ⟨hp, hp'⟩
      refine ⟨hp, ?_⟩
      by_contra hA'
      exact hp' ⟨hmemN p hp, hW (hmemN p hp), hA'⟩
  have hKc : IsCompact K := hKeq ▸ (isCompact_Icc.prod isCompact_Icc).diff
    (hNf.preimage (F.strand_contDiff r).continuous)
  have hiso : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, ψ (F.strand r q) ∈ A → q = p := by
    rintro ⟨t₀, s₀⟩ ⟨⟨ht, hs⟩, hA'⟩
    obtain ⟨j, z₀, hz⟩ := mem_iUnion.1 (hA ▸ hA')
    have hν : LinearIndependent ℝ
        ![fderiv ℝ (F.strand r) (t₀, s₀) (0, 1), F.framing r (t₀, s₀)] := by
      have h := (F.isLoose t₀ ht).framing_independent r s₀ hs
      rwa [show deriv (fun s => F.strand r (t₀, s)) s₀ = fderiv ℝ (F.strand r) (t₀, s₀) (0, 1) from
        (((F.strand_contDiff r).differentiable (by simp) (t₀, s₀)).hasFDerivAt.comp_hasDerivAt s₀
          ((hasDerivAt_const s₀ t₀).prodMk (hasDerivAt_id s₀))).deriv] at h
    obtain ⟨Ψ, Ω, w, -, hw, -, hΩ, h0, -, -, -, hplane, haxis, -, -⟩ :=
      exists_crossing_coordinates hψ hσ hdisj hA (F.strand_contDiff r)
        (hmemN _ ⟨ht, hs⟩) hz (htr r t₀ ht s₀ hs j z₀ hz) hν
    have hc : Continuous fun q : ℝ × ℝ => ((0 : ℝ), w * (q.1 - t₀), q.2 - s₀) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (x := (t₀, s₀))
      (hΩ.mem_nhds (by simpa [show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl] using h0))] with q hq hqA
    have hww : w * w = 1 := by rcases hw with rfl | rfl <;> norm_num
    have h2 := (haxis _ hq).1 (by rwa [hplane, ← mul_assoc, hww, one_mul, add_sub_cancel,
      add_sub_cancel])
    have hw0 : w ≠ 0 := fun h => by simp [h] at hww
    simp only [Prod.mk_eq_zero, mul_eq_zero, hw0, false_or, sub_eq_zero] at h2
    exact Prod.ext h2.1 h2.2
  obtain ⟨T, -, hT⟩ := hKc.elim_nhds_subcover (fun p => {q | ψ (F.strand r q) ∈ A → q = p}) hiso
  refine T.finite_toSet.subset fun q hq => ?_
  obtain ⟨p, hp, hpq⟩ := mem_iUnion₂.1 (hT hq)
  exact hpq hq.2 ▸ hp

/-- Near every time there is no other time of crossings. -/
theorem exists_crossing_gap (hψ : IsSpaceChart o ψ N) (hW : MapsTo ψ N W)
    (hU : IsOpen (W \ A)) (hσ : ∀ j, IsSpaceChart o (σ j) univ)
    (hdisj : Pairwise fun i j => Disjoint (range (σ i)) (range (σ j)))
    (hA : A = ⋃ j, range fun z : ℝ => σ j (0, 0, z)) (F : LooseFamily C)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, shapePoints (F.shapeAt t) ⊆ N)
    (hpl : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare, ψ (F.plaque c (t, q)) ∉ A)
    (htr : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ j z,
      σ j (0, 0, z) = ψ (F.strand r (t, s)) →
      LinearIndependent ℝ ![fderiv ℝ (F.strand r) (t, s) (1, 0),
        fderiv ℝ (F.strand r) (t, s) (0, 1),
        deriv (invFunOn ψ N ∘ fun z : ℝ => σ j (0, 0, z)) z]) (t₀ : ℝ) :
    ∃ ρ > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| ≤ ρ → t ≠ t₀ →
      ∀ x ∈ shapePoints (F.shapeAt t), ψ x ∉ A := by
  set B := ⋃ r, Prod.fst '' {p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 | ψ (F.strand r p) ∈ A}
  have hB : (B \ {t₀}).Finite := (finite_iUnion fun r =>
    (finite_axis_crossings hψ hW hU hσ hdisj hA F hF htr r).image _).sdiff
  obtain ⟨ρ, hρ, hρB⟩ := Metric.isOpen_iff.1 hB.isClosed.isOpen_compl t₀
    fun h => h.2 rfl
  refine ⟨ρ / 2, half_pos hρ, fun t ht htt hne x hx hxA => ?_⟩
  rcases hx with hx | hx
  · simp only [mem_iUnion, mem_image] at hx
    obtain ⟨r, s, hs, rfl⟩ := hx
    refine hρB (show t ∈ Metric.ball t₀ ρ by
      rw [Metric.mem_ball, Real.dist_eq]
      linarith) ⟨mem_iUnion.2 ⟨r, (t, s), ⟨⟨ht, hs⟩, hxA⟩, rfl⟩, hne⟩
  · simp only [mem_iUnion, mem_image] at hx
    obtain ⟨c, q, hq, rfl⟩ := hx
    exact hpl t ht c q hq hxA

end LatticeConjectures.Removal
