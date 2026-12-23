/-
The big cell for a base of simple roots.
-/
import Canon.Lemmas.FurtherProofs.CompactFactors.Domain
import Canon.Lemmas.FurtherProofs.CompactFactors.Products
import Canon.Lemmas.FurtherProofs.VerlindeGroup.Cell
import Canon.Lemmas.FurtherProofs.VerlindeGroup.Complexification

/-!
# The big cell for a base of simple roots

The complexification of a simply connected compact form has a big cell for each base of simple
roots with coroots in the Lie algebra of the compact group.

## Main results

* `FurtherProofs.CompactFactors.nonempty_bialgEquiv`: complexifications of isomorphic groups.
* `FurtherProofs.CompactFactors.exists_cellDatum_of_base`: the big cell for simple roots.
-/

open HopfAlgebra

namespace FurtherProofs.CompactFactors

/-- Complexifications of isomorphic groups are isomorphic. -/
theorem nonempty_bialgEquiv {G K : Type*} [Group G] [TopologicalSpace G] [Group K]
    [TopologicalSpace K] {A B : Type*} [CommRing A] [HopfAlgebra ℂ A] [CommRing B]
    [HopfAlgebra ℂ B] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} {κ : K →* WithConv (B →ₐ[ℂ] ℂ)}
    (hι : IsComplexification ι) (hκ : IsComplexification κ) (e : G ≃ₜ* K) :
    Nonempty (A ≃ₐc[ℂ] B) := by
  obtain ⟨f, hf⟩ := exists_bialgHom hι hκ (q := e.toMulEquiv.toMonoidHom) e.continuous
  obtain ⟨g, hg⟩ := exists_bialgHom hκ hι (q := e.symm.toMulEquiv.toMonoidHom) e.symm.continuous
  exact ⟨.ofBialgHom g f
    (BialgHom.ext fun x ↦ hκ.injective <| funext fun k ↦ (hg k _).trans <| (hf _ x).trans <|
      congrArg (fun k ↦ (κ k).ofConv x) (e.apply_symm_apply k))
    (BialgHom.ext fun x ↦ hι.injective <| funext fun k ↦ (hf k _).trans <| (hg _ x).trans <|
      congrArg (fun k ↦ (ι k).ofConv x) (e.symm_apply_apply k))⟩

variable {n : Type} [Fintype n] [DecidableEq n] {K : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace K] {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}
  (hK : LieAlgebra.IsKilling.IsSimplyConnectedCompactForm
    (K.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ) {G : Type*} [Group G]
  [TopologicalSpace G] (e : G ≃ₜ* K) {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  [Algebra.FiniteType ℂ A] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} (hι : IsComplexification ι)

include hK e hι

open scoped Matrix.Norms.L2Operator in
/-- The complexification of a simply connected compact form has a big cell for each base of simple
roots with coroots in the Lie algebra of the compact group. -/
theorem exists_cellDatum_of_base {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable ℂ H L] (b : (LieAlgebra.IsKilling.rootSystem H).Base) {N : ℕ}
    (i : Fin N ≃ ↥b.support) (hint : ∀ a ∈ b.support,
      (2 * Real.pi * Complex.I : ℂ) • φ ((LieAlgebra.IsKilling.rootSystem H).coroot a : H) ∈
        Gauge.lieAlgebra (K.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype)) :
    IsDomain A ∧ ∃ (θ : L ≃ₗ⁅ℂ⁆ PointDerivation ℂ A)
      (D : CellDatum ℂ A H.root (Fin N → ℤ) (Fin N → ℤ)),
        Submodule.span ℤ (Set.range D.P.coroot) = ⊤ ∧ ∀ a, θ.symm (D.rootVector a) ∈
          LieAlgebra.rootSpace H (((a : H.root) : LieModule.Weight ℂ H L) : H → ℂ) := by
  obtain ⟨B, _, _, _, κ, η, τ, hκ, -, hτ, hη⟩ := VerlindeRow.exists_complexification H b i hK hint
  obtain ⟨f⟩ := nonempty_bialgEquiv hι hκ e
  let ψ : PointDerivation ℂ B ≃ₗ⁅ℂ⁆ PointDerivation ℂ A :=
    { PointDerivation.map (f : A →ₐc[ℂ] B) with
      invFun := PointDerivation.map (f.symm : B →ₐc[ℂ] A)
      left_inv := fun ξ ↦ PointDerivation.ext fun x ↦
        congrArg (PointDerivation.toForm ℂ B ξ) (f.apply_symm_apply x)
      right_inv := fun ξ ↦ PointDerivation.ext fun x ↦
        congrArg (PointDerivation.toForm ℂ A ξ) (f.symm_apply_apply x) }
  have := KTheory.ConjugationTwisting.simplyConnectedSpace_group hK.simplyConnectedSpace
  have := isDomain_of_isComplexification hκ
  have := f.toMulEquiv.isDomain B
  exact ⟨this, η.trans ψ, VerlindeRow.exists_cellDatum H b i (η.trans ψ)
    (τ.comp (f : A →ₐc[ℂ] B)) (hτ.comp f.surjective) fun i ↦ congrArg ψ (hη i)⟩

end FurtherProofs.CompactFactors
