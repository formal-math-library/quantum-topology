import Canon.Lemmas.ClassicalLanglands.DerivedTensor.DerivedHom
import Canon.Lemmas.LanglandsSatake.Kunneth.BoxEffacing
import Canon.Lemmas.LanglandsSatake.Kunneth.BoxMate
import Canon.Lemmas.LanglandsSatake.Kunneth.ChartEffacing
import Canon.Lemmas.LanglandsSatake.Kunneth.MateEffaceable

/-!
# The Künneth formula for direct images along `f × Z`

On products `P` of `X` and `Q` of `Y` with `Z` let `F = f × 1` for a morphism `f` with charts
around every point, as smooth morphisms have, and let `θ : F^* (N ⊠ C) ⟶ f^* N ⊠ C` send
`1 ⊗ (n ⊠ t)` to `(1 ⊗ n) ⊠ t`. Then the derived mate of `θ` is invertible at the shifts of
every quasi-coherent module.

## Main results

* `LanglandsSatake.isIso_derivedMate_box`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  DerivedCategory ClassicalLanglands ClassicalLanglands.SixOperations

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra sectionsScalars Abelian.hasFiniteBiproducts
  DerivedCategory.kInjectiveDerivedCommShift

variable {k : Type u} [Field k] [CharZero k] {X Y Z P Q : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [IsSeparated Y.hom] [IsSeparated Z.hom]
  {f : X ⟶ Y} {p : P ⟶ X} {q : P ⟶ Z} (H : IsPullback p.left q.left X.hom Z.hom)
  {pY : Q ⟶ Y} {qY : Q ⟶ Z} (HY : IsPullback pY.left qY.left Y.hom Z.hom) {F : P ⟶ Q}
  (hp : F ≫ pY = p ≫ f) (hq : F ≫ qY = q)
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf P))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Q))]
  [(Qh (C := SheafOfModules.{u} (differentialOperatorSheaf X))).IsLeftAdjoint]
  [(Qh (C := SheafOfModules.{u} (differentialOperatorSheaf P))).IsLeftAdjoint]
  [PreservesFiniteLimits (transferBimodule f).sheafTensorOnSheaves]
  [PreservesFiniteColimits (transferBimodule f).sheafTensorOnSheaves]
  [PreservesFiniteLimits (transferBimodule F).sheafTensorOnSheaves]
  [PreservesFiniteColimits (transferBimodule F).sheafTensorOnSheaves]
  {C : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {a : SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Q)}
  [a.Additive] [PreservesFiniteLimits a] [PreservesFiniteColimits a]
  {b : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf P)}
  [b.Additive] [PreservesFiniteLimits b] [PreservesFiniteColimits b]
  (φY : ∀ N, DModulePairing pY qY N C (a.obj N))
  (φX : ∀ M, DModulePairing p q M C (b.obj M))
  (hnat : ∀ {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)} (g : M ⟶ M')
    (U : X.left.Opens) (V : Z.left.Opens) (m : DSections M U) (t : DSections C V),
    (b.map g).val.app (op _) ((φX M).app U V m t) = (φX M').app U V (g.val.app (op U) m) t)
  (θ : a ⋙ (transferBimodule F).sheafTensorOnSheaves ⟶
    (transferBimodule f).sheafTensorOnSheaves ⋙ b)
  (hθ : ∀ N, IsPairingPullback (a := f) (b := 𝟙 Z) F (φY N) (φX (transferPullback f N))
    (fun _ => transferUnitOn f N le_rfl) (fun _ => AddMonoidHom.id _) (θ.app N))
  (hf : ∀ x : X.left, ∃ (d : ℕ) (c : FibreChart f d), x ∈ c.source)
  (hqX : ∀ M, isQuasicoherentDModule X M → isQuasicoherentDModule P (b.obj M))
  (hbX : ∀ M, isQuasicoherentDModule X M → ∀ U V, IsAffineOpen U → IsAffineOpen V →
    Function.Bijective (pairingTensor (φX M) U V))
  (hqY : ∀ N, isQuasicoherentDModule Y N → isQuasicoherentDModule Q (a.obj N))
  (hbY : ∀ N, isQuasicoherentDModule Y N → ∀ U V, IsAffineOpen U → IsAffineOpen V →
    Function.Bijective (pairingTensor (φY N) U V))

include H HY hp hq hnat hθ hf hqX hbX hqY hbY

/-- **Künneth.** The derived mate of `θ` is invertible at the shifts of every quasi-coherent
module. -/
theorem isIso_derivedMate_box {K : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hK : isQuasicoherentDModule X K) (m : ℤ) :
    IsIso ((derivedMate (transferBimodule f).sheafTensorHomAdjunction
      (transferBimodule F).sheafTensorHomAdjunction θ).app
        (((singleFunctor _ 0).obj K)⟦m⟧)) := by
  refine isIso_app_congr (isIso_derivedMate_app_single_of_effaceable
    (transferBimodule f).sheafTensorHomAdjunction (transferBimodule F).sheafTensorHomAdjunction θ
    (isQuasicoherentDModule X) (fun K hK => ?_) hK m) rfl rfl HEq.rfl rfl
  obtain ⟨n, d, c, J, l, hl, hcoker, hJ⟩ := exists_mono_chartExtended f hf ⟨K, hK⟩
  refine ⟨Fin n, inferInstance, fun i => (J i).obj, l, hl, hcoker, fun i => ?_⟩
  have := (hJ i).1
  have hJi := (J i).property
  obtain ⟨R, hR⟩ := exists_adapted_resolution_chart f (c i) hJi (hJ i).2
  obtain ⟨R', hR'⟩ := exists_adapted_resolution_box H HY hp hq (c i) (φX _) (hqX _ hJi)
    (hbX _ hJi) (hJ i).2
  exact ⟨isIso_mate_app_chartExtended H HY hp hq φY φX hnat θ hθ (c i) hJi (hqX _ hJi)
      (hbX _ hJi) hqY hbY,
    ⟨R, fun _ => exactAt_map_cochainComplex _ R hR⟩,
    R', fun _ => exactAt_map_cochainComplex _ R' hR'⟩

end LanglandsSatake

end
