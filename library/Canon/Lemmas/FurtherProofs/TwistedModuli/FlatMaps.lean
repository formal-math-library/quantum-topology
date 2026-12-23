/-
Flat bundles and homomorphisms of their structure groups.
-/
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Basic

/-!
# Flat bundles and homomorphisms of groups

A homomorphism of compact groups that extends to their complexifications takes the flat bundle of a
representation to that of the composite representation.

## Main results

* `UnitaryBundles.Cover.IsFlatAt.of_familyAlong`
-/

noncomputable section

open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong HomAlong)
open scoped MatrixGroups

namespace UnitaryBundles

variable {Γ : Type} [Group Γ] {j : Γ →* SL(2, ℝ)} {A A' : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing A'] [HopfAlgebra ℂ A'] {K K' : Type} [Group K] [Group K']
  {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {ι' : K' →* WithConv (A' →ₐ[ℂ] ℂ)} {θ : K' →* K}
  {π : A →ₐc[ℂ] A'} {ρ : Γ →* K'}

/-- A point of a torsor and its image under a map along a homomorphism of groups. -/
theorem translatePoint_comp_homAlong {B : Type} [CommRing B] [Algebra ℂ B] {P : AffineTorsor ℂ A B}
    {P' : AffineTorsor ℂ A' B} (r : HomAlong π (AlgHom.id ℂ B) P P') (p : P' →ₐ[ℂ] ℂ)
    {g : WithConv (A →ₐ[ℂ] ℂ)} {g' : WithConv (A' →ₐ[ℂ] ℂ)}
    (h : ∀ x, g'.ofConv (π x) = g.ofConv x) :
    translatePoint (p.comp r.toAlgHom) g = (translatePoint p g').comp r.toAlgHom := by
  refine AlgHom.ext fun x => ?_
  have h1 (z : TensorProduct ℂ P.A A) : Algebra.TensorProduct.lift (p.comp r.toAlgHom) g.ofConv
      (fun _ _ => .all _ _) z = Algebra.TensorProduct.lift p g'.ofConv (fun _ _ => .all _ _)
        (Algebra.TensorProduct.map r.toAlgHom (π : A →ₐ[ℂ] A') z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [h]
  exact (h1 _).trans (congrArg _ (r.coact_apply x).symm)

/-- The image of a flat frame under a map along a homomorphism of groups. -/
theorem IsFlatFrame.of_homAlong (hπ : ∀ k x, (ι' k).ofConv (π x) = (ι (θ k)).ofConv x)
    {D : Set UpperHalfPlane} {B : Type} [CommRing B] [Algebra ℂ B] {v : {z // z ∉ D} → B →ₐ[ℂ] ℂ}
    {P : AffineTorsor ℂ A B} {P' : AffineTorsor ℂ A' B} (r : HomAlong π (AlgHom.id ℂ B) P P')
    {σ : {z // z ∉ D} → P' →ₐ[ℂ] ℂ} (h : IsFlatFrame j ι' ρ v P' σ) :
    IsFlatFrame j ι (θ.comp ρ) v P fun z => (σ z).comp r.toAlgHom where
  apply_algebraMap z b := (congrArg (σ z) (r.map_algebraMap b)).trans (h.apply_algebraMap z b)
  exists_hasPoles x := h.exists_hasPoles _
  apply_smul γ z z' hz := by
    rw [← h.apply_smul γ z z' hz]
    exact translatePoint_comp_homAlong r (σ z') (hπ (ρ γ))

variable {C : TwoChartCurve ℂ} {R : Type} [CommRing R] [Algebra ℂ R] {T : TwoChartTorsor A C R}
  {V : TwoChartTorsor A' C R} {χ : R →ₐ[ℂ] ℂ} {U : Cover j C}

/-- **The bundle induced from a flat bundle** along a homomorphism `θ` of groups is the flat bundle
of the composite of the representation with `θ`. -/
theorem Cover.IsFlatAt.of_familyAlong
    (hπ : ∀ k x, (ι' k).ofConv (π x) = (ι (θ k)).ofConv x) (r : FamilyAlong π T V)
    (h : U.IsFlatAt ι' ρ V χ) : U.IsFlatAt ι (θ.comp ρ) T χ := by
  obtain ⟨σ₀, σ₁, σ, h₀, h₁, h, e₀, e₁⟩ := h
  refine ⟨_, _, _, h₀.of_homAlong hπ r.hom₀, h₁.of_homAlong hπ r.hom₁, h.of_homAlong hπ r.hom,
    fun z x => ?_, fun z x => ?_⟩
  · exact (congrArg (σ z) (DFunLike.congr_fun r.comm₀ x)).trans (e₀ z _)
  · exact (congrArg (σ z) (DFunLike.congr_fun r.comm₁ x)).trans (e₁ z _)

end UnitaryBundles
