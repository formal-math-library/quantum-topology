/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.AtlasVacua

/-!
# Theta vacua from frames

If the values of a vacuum at the words of two bundles differ by a unit whenever the bundles become
isomorphic over an affine base, then it is a theta vacuum.

## Main results

* `HopfAlgebra.CellDatum.VacuumModule.isTheta_of_frames`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum ℂ H ι X Y}
  {Z : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve Z.hom] {C : TwoChartCover Z.hom}
  {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm}

/-- **A vacuum whose values change by units between bundles glued by words is a theta vacuum.** -/
theorem VacuumModule.isTheta_of_frames {E : C.toTwoChartCurve.Disc} {m : ℕ}
    {N : D.VacuumModule hκ hκs m} {ψ : Module.Dual ℂ N.V} (hψ : ψ ∈ N.vacua E)
    (h : ∀ (W W' : D.WordBundle C) (z : Bun Z _) [IsAffine z.base.left] (g : z ⟶ W.M.obj)
        (g' : z ⟶ W'.M.obj), ∃ u : Γ(z.base.left, ⊤)ˣ, g.base.left.appTop (W.function E N ψ) =
          u.val * g'.base.left.appTop (W'.function E N ψ)) : N.IsTheta E ψ := by
  refine ⟨hψ, fun R _ _ w w' hw => ?_⟩
  let W := wordBundle D C R w
  let W' := wordBundle D C R w'
  obtain ⟨g, hg⟩ := W.exists_hom W' (f := AlgHom.id ℂ R) (by
    have h1 : pointsMap ℂ H (Algebra.TensorProduct.map (AlgHom.id ℂ R)
        (AlgHom.id ℂ C.toTwoChartCurve.A)) (D.word w) = D.word w := paramMap_id _
    exact h1.symm ▸ hw)
  have : IsAffine W'.M.obj.base.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  obtain ⟨u, hu⟩ := h W W' W'.M.obj g (𝟙 _)
  let e : R ≃+* Γ(W'.M.obj.base.left, ⊤) := RingEquiv.ofBijective W'.M.function
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv)
  refine ⟨Units.map (e.symm : _ →* R) u, e.injective ?_⟩
  rw [map_mul]
  exact (hg _).symm.trans (hu.trans (congrArg₂ (· * ·) (e.apply_symm_apply _).symm
    (ConcreteCategory.congr_hom (Scheme.Hom.id_appTop (X := W'.M.obj.base.left)) _)))

end HopfAlgebra.CellDatum
