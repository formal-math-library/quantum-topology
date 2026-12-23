import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.Pairing
import Canon.ClassicalLanglands.TorsorBundle
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedIdentity
import Canon.Lemmas.Comodule.RestrictExact

/-!
# Associated bundles along maps of torsors over a map of groups

A map of a torsor of `Spec H'` to a torsor of `Spec H` over one base, equivariant along a map of
Hopf algebras `π : H → H'`, restricts the sections of the bundle of a representation `V` to those
of the bundle of its restriction, compatibly with maps of torsors and with pairings.

## Main definitions

* `LanglandsSpectral.TorsorMapAlong`: these maps of torsors.
* `LanglandsSpectral.TorsorMapAlong.bundleRestrict`: the restriction of sections.

## Main results

* `LanglandsSpectral.TorsorMapAlong.bundlePairing_bundleRestrict`.
* `LanglandsSpectral.TorsorMapAlong.bundleRestrict_comparison`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry TensorProduct
open ClassicalLanglands hiding associatedBundle
open AlgebraicGeometry.SchemeTorsor

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H']

/-- The restriction of a representation along a map of Hopf algebras. -/
abbrev restrictRep (π : H →ₐc[k] H') (V : FDComod.{u, u} k H) : FDComod.{u, u} k H' :=
  V.restrict π.toCoalgHom

/-- An invariant form is invariant for the restrictions. -/
theorem pairTensor_restrictRep (π : H →ₐc[k] H') {V V' : FDComod.{u, u} k H}
    {B : V' →ₗ[k] V →ₗ[k] k}
    (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
      (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v)) (v' : V') (v : V) :
    SquareRoot.pairTensor B H' (TensorProduct.comm k V' H' ((restrictRep π V').coact v'))
      (TensorProduct.comm k V H' ((restrictRep π V).coact v)) = algebraMap k H' (B v' v) := by
  have h : ∀ {W : Type u} [AddCommGroup W] [Module k W] (z : W ⊗[k] H),
      TensorProduct.comm k W H' ((π : H →ₐ[k] H').toLinearMap.lTensor W z) =
        (π : H →ₐ[k] H').toLinearMap.rTensor W (TensorProduct.comm k W H z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  exact ((congrArg₂ (fun a b => SquareRoot.pairTensor B H' a b) (h _) (h _)).trans
    (SquareRoot.pairTensor_rTensor B (π : H →ₐ[k] H') _ _)).trans
      ((congrArg _ (hB v' v)).trans ((π : H →ₐ[k] H').commutes _))

variable {Y Y' : Over (Spec (CommRingCat.of k))}

/-- A map of torsors over one base that is equivariant along a map of groups. -/
structure TorsorMapAlong (π : H →ₐc[k] H')
    (P' : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y)
    (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y) where
  /-- The map of the total spaces. -/
  hom : P'.tot ⟶ P.tot
  hom_proj : hom ≫ P.proj = P'.proj
  act_hom : P'.act ≫ hom =
    lift (CartesianMonoidalCategory.fst _ _ ≫ hom)
      (CartesianMonoidalCategory.snd _ _ ≫ algHomEquivSpec (π : H →ₐ[k] H')) ≫ P.act

namespace TorsorMapAlong

variable {π : H →ₐc[k] H'}
  {P' : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  (w : TorsorMapAlong π P' P)

/-- The map lies over the identity of the base. -/
theorem left_proj : w.hom.left ≫ P.proj.left = P'.proj.left ≫ 𝟙 Y.left :=
  (congrArg CommaMorphism.left w.hom_proj).trans (Category.comp_id _).symm

/-- The equivariance on the actions as morphisms of schemes. -/
theorem changeFactor_comp :
    changeFactor (P'.proj.left ≫ Y.hom) (AlgHom.id k H') ≫ P'.schemeAct ≫ w.hom.left =
      inducedProductMap Y.hom Y.hom P.proj.left P'.proj.left (𝟙 Y.left) (Category.id_comp _)
        w.hom.left w.left_proj (π : H →ₐ[k] H') ≫ P.schemeAct := by
  let G' := (Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))
  let x := CartesianMonoidalCategory.fst P'.tot G' ≫ w.hom
  let y := CartesianMonoidalCategory.snd P'.tot G' ≫ algHomEquivSpec (π : H →ₐ[k] H')
  let l := lift x y
  let e₁ := (Limits.pullback.congrHom (Over.w P'.proj)
    (rfl : Spec.map (CommRingCat.ofHom (algebraMap k H')) = _)).hom
  let e₂ := (Limits.pullback.congrHom (Over.w P.proj)
    (rfl : Spec.map (CommRingCat.ofHom (algebraMap k H)) = _)).hom
  have hid : changeFactor (P'.proj.left ≫ Y.hom) (AlgHom.id k H') = 𝟙 _ :=
    Limits.pullback.hom_ext (by simp) (by simp)
  have h : P'.act.left ≫ w.hom.left = l.left ≫ P.act.left :=
    congrArg CommaMorphism.left w.act_hom
  have hr : inducedProductMap Y.hom Y.hom P.proj.left P'.proj.left (𝟙 Y.left)
      (Category.id_comp _) w.hom.left w.left_proj (π : H →ₐ[k] H') ≫ e₂ = e₁ ≫ l.left := by
    apply Limits.pullback.hom_ext
    · refine ((Category.assoc _ _ _).trans ((congrArg _ ((pullback.lift_fst _ _ _).trans
        (Category.comp_id _))).trans (pullback.lift_fst _ _ _))).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (e₁ ≫ ·) (congrArg (·.left) (lift_fst x y)))).symm
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) ((pullback.lift_fst _ _ _).trans (Category.comp_id _)))).symm
    · refine ((Category.assoc _ _ _).trans ((congrArg _ ((pullback.lift_snd _ _ _).trans
        (Category.comp_id _))).trans (pullback.lift_snd _ _ _))).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (e₁ ≫ ·) (congrArg (·.left) (lift_snd x y)))).symm
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))).symm
  rw [hid, Category.id_comp]
  exact (Category.assoc _ _ _).trans ((congrArg (e₁ ≫ ·) h).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ P.act.left) hr.symm).trans (Category.assoc _ _ _))))

/-- The restriction of the sections of an associated bundle. -/
def bundleRestrict (V : FDComod.{u, u} k H) :
    P.associatedBundle V ⟶ P'.associatedBundle (restrictRep π V) :=
  inducedHom Y.hom P.proj.left P'.proj.left P.schemeAct P.schemeAct_proj P'.schemeAct
    P'.schemeAct_proj w.hom.left w.left_proj (AlgHom.id k H') (π : H →ₐ[k] H') w.changeFactor_comp
    (V' := restrictRep π V) (LinearEquiv.refl k V)
    (fun v => by
      rw [AlgHom.toLinearMap_id, LinearEquiv.refl_toLinearMap]
      show LinearMap.id.lTensor V ((π : H →ₐ[k] H').toLinearMap.lTensor V (V.coact v)) =
        LinearMap.id.rTensor H' ((π : H →ₐ[k] H').toLinearMap.lTensor V (V.coact v))
      rw [LinearMap.lTensor_id, LinearMap.rTensor_id])
    Function.injective_id

/-- Restriction composes a section with the map of torsors. -/
theorem bundleRestrict_val (V : FDComod.{u, u} k H) (U : Y.left.Opens)
    (s : Γ(P.associatedBundle V, U)) :
    Subtype.val (p := fun x => x ∈ equivariantSections Y.hom P'.proj.left P'.schemeAct
        P'.schemeAct_proj (restrictRep π V) U) ((w.bundleRestrict V).app U s) =
      (totalPullback Y.hom Y.hom P.proj.left P'.proj.left (𝟙 Y.left) (Category.id_comp _)
        w.hom.left w.left_proj U).toLinearMap.rTensor V
        (Subtype.val (p := fun x => x ∈ equivariantSections Y.hom P.proj.left P.schemeAct
          P.schemeAct_proj V U) s) :=
  rfl

/-- **Restriction keeps the pairings.** -/
theorem bundlePairing_bundleRestrict {V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
    (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
      (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))
    (U : Y.left.Opens) (s' : Γ(P.associatedBundle V', U)) (s : Γ(P.associatedBundle V, U)) :
    P'.bundlePairing (V := restrictRep π V) (V' := restrictRep π V') B
        (pairTensor_restrictRep π hB) U ((w.bundleRestrict V').app U s')
        ((w.bundleRestrict V).app U s) =
      P.bundlePairing B hB U s' s := by
  let t := totalPullback Y.hom Y.hom P.proj.left P'.proj.left (𝟙 Y.left) (Category.id_comp _)
    w.hom.left w.left_proj U
  refine SquareRoot.app_injective Y.hom P'.proj.left P'.schemeAct P'.schemeAct_proj
    P'.isTorsorAction.existsUnique_toTotal U ?_
  refine (SquareRoot.app_sectionPairing Y.hom P'.proj.left P'.schemeAct P'.schemeAct_proj
    (V := restrictRep π V) (V' := restrictRep π V') B (pairTensor_restrictRep π hB)
    P'.isTorsorAction.existsUnique_toTotal U _ _).trans ?_
  refine ((congrArg₂ (fun a b => SquareRoot.pairTensor B _ a b) (w.bundleRestrict_val V' U s')
    (w.bundleRestrict_val V U s)).trans (SquareRoot.pairTensor_rTensor B t s'.1 s.1)).trans ?_
  refine (congrArg t (SquareRoot.app_sectionPairing Y.hom P.proj.left P.schemeAct P.schemeAct_proj
    B hB P.isTorsorAction.existsUnique_toTotal U s' s).symm).trans ?_
  exact totalPullback_app Y.hom Y.hom P.proj.left P'.proj.left (𝟙 Y.left) (Category.id_comp _)
    w.hom.left w.left_proj U _

variable {f : Y' ⟶ Y}
  {Q' : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y'}
  {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y'}

/-- **Restriction commutes with inverse images along maps of both torsors.** -/
theorem bundleRestrict_comparison (v : TorsorMapAlong π Q' Q) (m' : MapOver f Q' P')
    (m : MapOver f Q P) (h : m'.hom ≫ w.hom = v.hom ≫ m.hom) (V : FDComod.{u, u} k H) :
    w.bundleRestrict V ≫ bundleComparison m' (restrictRep π V) =
      bundleComparison m V ≫ (Scheme.Modules.pushforward f.left).map (v.bundleRestrict V) := by
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  ext s
  refine Subtype.ext ?_
  change (totalPullback Y.hom Y'.hom P'.proj.left Q'.proj.left f.left (Over.w f) m'.hom.left
      (congrArg CommaMorphism.left m'.isPullback.w) U).toLinearMap.rTensor V
        ((totalPullback Y.hom Y.hom P.proj.left P'.proj.left (𝟙 Y.left) (Category.id_comp _)
          w.hom.left w.left_proj U).toLinearMap.rTensor V (Subtype.val s)) =
    (totalPullback Y'.hom Y'.hom Q.proj.left Q'.proj.left (𝟙 Y'.left) (Category.id_comp _)
      v.hom.left v.left_proj (f.left ⁻¹ᵁ U)).toLinearMap.rTensor V
        ((totalPullback Y.hom Y'.hom P.proj.left Q.proj.left f.left (Over.w f) m.hom.left
          (congrArg CommaMorphism.left m.isPullback.w) U).toLinearMap.rTensor V (Subtype.val s))
  generalize Subtype.val s = z
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    exact map_zero _
  | add x y hx hy =>
    rw [map_add, map_add, map_add]
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) hx hy)
  | tmul a x =>
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
    exact congrArg (· ⊗ₜ[k] x) (overMap_square (z₁ := P'.proj.left ≫ Y.hom)
      (z₂ := Q.proj.left ≫ Y'.hom) w.hom.left
      (by rw [reassoc_of% w.left_proj]) m'.hom.left
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.hom)
        (congrArg CommaMorphism.left m'.isPullback.w)).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w f)))))
      m.hom.left ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.hom)
        (congrArg CommaMorphism.left m.isPullback.w)).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w f)))))
      v.hom.left (by rw [reassoc_of% v.left_proj])
      (congrArg CommaMorphism.left h) _ _ _ _ a)

end TorsorMapAlong

end LanglandsSpectral

end
