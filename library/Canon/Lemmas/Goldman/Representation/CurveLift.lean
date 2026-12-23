/-
Curves through a smooth point of a space of representations.
-/
import Canon.Lemmas.Goldman.Representation.SmoothCurve
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Curves through a smooth point

At a smooth point every cocycle is the velocity of a smooth curve of representations, which stays
in any given open set.

## Main results

* `Goldman.IsLocalParametrization.exists_isSmoothCurve`: the curve along a vector.
* `Goldman.IsSmoothPoint.exists_isSmoothCurve`: every cocycle at a smooth point is a velocity.
* `Goldman.IsSmoothQuotient.exists_curve_of_cocycle`: the same in a smooth quotient.
-/

open TopologicalSpace Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {π : Type*} [Group π]

/-- Along a vector at a point of a parametrisation runs a smooth curve in a given open set, whose
velocity is the derivative of the parametrisation along the vector. -/
theorem IsLocalParametrization.exists_isSmoothCurve {n : ℕ}
    {V : Opens (EuclideanSpace 𝕜 (Fin n))} {ψ : V → (π →* G)} (hψ : IsLocalParametrization I ψ)
    (x : V) (v : EuclideanSpace 𝕜 (Fin n)) {U : Set (π →* G)} (hU : IsOpen[homTopology π G] U)
    (hxU : ψ x ∈ U) :
    ∃ c : 𝕜 → U, IsSmoothCurve I (fun t => (c t).1) ∧ (c 0).1 = ψ x ∧
      ∀ γ, velocity I (fun t => (c t).1) γ = show E from
        mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) I (fun y => ψ y γ * (ψ x γ)⁻¹) x v := by
  classical
  let _ := homTopology π G
  let τ : 𝕜 → EuclideanSpace 𝕜 (Fin n) := fun t => x.1 + t • v
  let W : Set (EuclideanSpace 𝕜 (Fin n)) := Subtype.val '' (ψ ⁻¹' U)
  have hpre : IsOpen (ψ ⁻¹' U) := hU.preimage hψ.isEmbedding.continuous
  have hW : IsOpen W := V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hpre
  have hτd : ContDiff 𝕜 ∞ τ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have h0W : τ 0 ∈ W := ⟨x, hxU, by simp [τ]⟩
  have hs : τ ⁻¹' W ∈ 𝓝 (0 : 𝕜) := (hW.preimage hτd.continuous).mem_nhds h0W
  have hWV : ∀ t, τ t ∈ W → τ t ∈ V := fun t ⟨y, _, hy⟩ => hy ▸ y.2
  let τ' : 𝕜 → V := fun t => if h : τ t ∈ W then ⟨τ t, hWV t h⟩ else x
  have hmem : ∀ t, ψ (τ' t) ∈ U := fun t => by
    by_cases h : τ t ∈ W
    · obtain ⟨y, hy, hy'⟩ := h
      rw [show τ' t = y from Subtype.ext (by simp [τ', show τ t ∈ W from ⟨y, hy, hy'⟩, hy'])]
      exact hy
    · simpa [τ', h] using hxU
  have hval : ∀ t ∈ τ ⁻¹' W, (τ' t).1 = τ t := fun t ht => by
    simp [τ', show τ t ∈ W from ht]
  have hτ' : ∀ t ∈ τ ⁻¹' W, ContMDiffAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) ∞ τ' t :=
    fun t ht => (ContMDiffAt.subtypeVal_comp_iff V τ' t).1
      ((hτd.contMDiff.contMDiffAt).congr_of_eventuallyEq
        (eventuallyEq_of_mem ((hW.preimage hτd.continuous).mem_nhds ht) hval))
  have h0 : τ' 0 = x := Subtype.ext ((hval 0 h0W).trans (by simp [τ]))
  refine ⟨fun t => ⟨ψ (τ' t), hmem t⟩, ⟨τ ⁻¹' W, hs, fun γ t ht => ?_⟩, ?_, fun γ => ?_⟩
  · exact ((hψ.contMDiff γ).contMDiffAt.comp t (hτ' t ht)).contMDiffWithinAt
  · exact congrArg ψ h0
  have hd : HasMFDerivAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) τ' 0
      (ContinuousLinearMap.toSpanSingleton 𝕜 v) := by
    refine ⟨(hτ' 0 h0W).continuousAt, ?_⟩
    have h1 : HasDerivAt τ v 0 := by
      exact one_smul 𝕜 v ▸ ((hasDerivAt_id (0 : 𝕜)).smul_const v).const_add x.1
    have h2 : (fun t => (τ' t).1) =ᶠ[𝓝 0] τ := eventuallyEq_of_mem hs hval
    exact ((h1.congr_of_eventuallyEq h2).hasFDerivAt).hasFDerivWithinAt
  let g : V → G := fun y => ψ y γ * (ψ x γ)⁻¹
  have hg : MDifferentiableAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) I g (τ' 0) :=
    ((hψ.contMDiff γ).mul contMDiff_const).contMDiffAt.mdifferentiableAt (n := ∞) (by simp)
  refine Eq.symm ?_
  show @id E (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) I g x v) =
    @id E (mfderiv 𝓘(𝕜, 𝕜) I (fun t => ψ (τ' t) γ * (ψ (τ' 0) γ)⁻¹) 0 (1 : 𝕜))
  rw [show (fun t => ψ (τ' t) γ * (ψ (τ' 0) γ)⁻¹) = g ∘ τ' from
    funext fun t => by rw [h0]; rfl,
    (hg.hasMFDerivAt.comp 0 hd).mfderiv]
  show @id E (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) I g x v) =
    @id E (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) I g (τ' 0) ((1 : 𝕜) • v))
  rw [one_smul, h0]

/-- At a smooth point every cocycle is the velocity of a smooth curve in a given open set. -/
theorem IsSmoothPoint.exists_isSmoothCurve {φ : π →* G} (hφ : IsSmoothPoint I φ)
    {U : Set (π →* G)} (hU : IsOpen[homTopology π G] U) (hφU : φ ∈ U)
    {u : π → GroupLieAlgebra I G}
    (hu : ∀ a b, u (a * b) = u a + LieGroup.adRepresentation I G (φ a) (u b)) :
    ∃ c : 𝕜 → U, IsSmoothCurve I (fun t => (c t).1) ∧ (c 0).1 = φ ∧
      ∀ γ, u γ = velocity I (fun t => (c t).1) γ := by
  obtain ⟨n, V, ψ, hψ, x, rfl, htan⟩ := hφ
  obtain ⟨v, hv⟩ := htan u hu
  obtain ⟨c, hc, hc0, hcv⟩ := hψ.exists_isSmoothCurve x v hU hφU
  exact ⟨c, hc, hc0, fun γ => (hv γ).trans (hcv γ).symm⟩

section Quotient

open groupCohomology

universe u

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type u} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {π : Type u} [Group π]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners 𝕜 EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold J ∞ M] [T2Space M] {U : Set (π →* G)} {p : U → M}

/-- In the domain of a smooth quotient every cocycle at a point is the velocity of a smooth curve
through the point. -/
theorem IsSmoothQuotient.exists_curve_of_cocycle (hp : IsSmoothQuotient I J U p) (φ : U)
    (z : cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp φ.1))) :
    ∃ c : 𝕜 → U, (∀ γ, ContMDiffAt 𝓘(𝕜, 𝕜) I ∞ (fun t => (c t).1 γ) 0) ∧ c 0 = φ ∧
      ∀ γ, z γ = velocity I (fun t => (c t).1) γ := by
  obtain ⟨c, hc, hc0, hv⟩ := (hp.isSmoothPoint φ.1 φ.2).exists_isSmoothCurve hp.isOpen φ.2
    (u := fun γ => z γ) fun a b =>
      ((mem_cocycles₁_iff (A := Rep.of ((LieGroup.adRepresentation I G).comp φ.1)) z).1 z.2 a b).trans
        (add_comm _ _)
  exact ⟨c, hc.contMDiffAt, Subtype.ext hc0, hv⟩

end Quotient

end Goldman

end
