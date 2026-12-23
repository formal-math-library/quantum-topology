/-
The dimension of spaces of sections with a pole.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.Frame

/-!
# Sections are determined by finitely many values

A section of a flat unitary bundle with a pole of order at most `n` at the marked point vanishes if
it does so at `n + 1` points of the surface.  This bounds the dimension of spaces of sections.

## Main results

* `LaszloTheta.exists_inDifferentOrbits_notMem`: there are as many points as wished.
* `LaszloTheta.finiteDimensional_polarSections`: the sections form a space of finite dimension.
* `LaszloTheta.finrank_inf_pi_le`: the dimension of a space of sections with prescribed values.
-/

noncomputable section

open Set Filter Function Module
open Matrix (unitaryGroup)
open scoped MatrixGroups Topology
open FlatConnection UpperHalfPlane LaszloLoops QuantumRep.SUn

namespace LaszloTheta

variable {g k M n : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {P : ℂ → X}

omit [RiemannSurface X] in
/-- There are points on arbitrarily many orbits, off a finite set of the surface. -/
theorem exists_inDifferentOrbits_notMem (hP : IsUniformisation h P) {B : Set X} (hB : B.Finite)
    (q : ℕ) : ∃ x : Fin q → ℍ, InDifferentOrbits h x ∧ ∀ i, P (x i) ∉ B := by
  obtain ⟨U, hU, hinj⟩ := hP.injOn UpperHalfPlane.I
  have hX : Infinite X := ((infinite_of_mem_nhds _ hU).image hinj).to_subtype.of_injective _
    Subtype.val_injective
  have e := (hB.insert (P Complex.I)).infinite_compl.natEmbedding
  choose σ hσ using hP.surjective
  refine ⟨fun i => σ (e i), ⟨fun i hi => (e i).2 (Or.inl ?_), fun i j y hy => ?_⟩,
    fun i hi => (e i).2 (Or.inr (hσ (e i) ▸ hi))⟩
  · rw [← hσ (e i), (hP.eq_iff_mem_markedOrbit _).2 hi]
  · have h1 := (hP.eq_iff _ _).2 ⟨y, hy⟩
    rw [hσ, hσ] at h1
    exact Fin.ext (e.injective (Subtype.ext h1))

variable [CompactSpace X] [ConnectedSpace X]

/-- A section that vanishes at more points than the order of its pole is zero. -/
theorem eq_zero_of_forall_eq_zero (hP : IsUniformisation h P)
    (hc : h (SurfaceGroupExtension.centre g) = 1) (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ)
    {f : ℂ → Fin M → ℂ} (hf : f ∈ polarSections h R n) {x : Fin (n + 1) → ℍ}
    (hx : InDifferentOrbits h x) (h0 : ∀ i, f (x i) = 0) : f = 0 := by
  by_contra hne
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hne
  have hwi : 0 < w.im ∧ w ∉ markedOrbit h := by
    by_contra hcon
    exact hw (hf.2.2.1 w (by rwa [not_and_or, not_lt, not_not] at hcon))
  have hfr : IsSectionFrame h R n fun _ : Fin 1 => f :=
    ⟨fun _ => hf, ⟨w, hwi.1⟩, hwi.2, linearIndependent_unique_iff.2 hw⟩
  have h1 := hfr.card_le hP hc hR hx
  have h2 : {i | ¬ LinearIndependent ℂ fun _ : Fin 1 => f (x i)} = univ :=
    eq_univ_of_forall fun i hi => linearIndependent_unique_iff.1 hi (h0 i)
  rw [h2] at h1
  simp at h1

/-- The sections with a pole of bounded order form a space of finite dimension. -/
theorem finiteDimensional_polarSections (hP : IsUniformisation h P)
    (hc : h (SurfaceGroupExtension.centre g) = 1) (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ) :
    FiniteDimensional ℂ (polarSections h R n) := by
  obtain ⟨x, hx, -⟩ := exists_inDifferentOrbits_notMem hP finite_empty (n + 1)
  let φ : polarSections h R n →ₗ[ℂ] Fin (n + 1) → Fin M → ℂ :=
    LinearMap.pi fun i => LinearMap.proj (x i : ℂ) ∘ₗ Submodule.subtype _
  refine FiniteDimensional.of_injective φ ((injective_iff_map_eq_zero φ).2 fun f hf => ?_)
  exact Subtype.ext (eq_zero_of_forall_eq_zero hP hc hR f.2 hx fun i => congrFun hf i)

/-- The sections with values in given subspaces are determined by sufficiently many values. -/
theorem finrank_inf_pi_le (hP : IsUniformisation h P)
    (hc : h (SurfaceGroupExtension.centre g) = 1) (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ)
    (V : ℂ → Submodule ℂ (Fin M → ℂ)) {x : Fin (n + 1) → ℍ} (hx : InDifferentOrbits h x) :
    finrank ℂ ↥(polarSections h R n ⊓ Submodule.pi univ V) ≤ ∑ i, finrank ℂ (V (x i)) := by
  let φ : ↥(polarSections h R n ⊓ Submodule.pi univ V) →ₗ[ℂ] ∀ i, V (x i) :=
    LinearMap.pi fun i => (LinearMap.proj (x i : ℂ) ∘ₗ Submodule.subtype _).codRestrict (V (x i))
      fun f => f.2.2 _ (mem_univ _)
  rw [← finrank_pi_fintype]
  refine LinearMap.finrank_le_finrank_of_injective (f := φ)
    ((injective_iff_map_eq_zero φ).2 fun f hf => ?_)
  exact Subtype.ext (eq_zero_of_forall_eq_zero hP hc hR f.2.1 hx fun i =>
    congrArg Subtype.val (congrFun hf i))

end LaszloTheta
