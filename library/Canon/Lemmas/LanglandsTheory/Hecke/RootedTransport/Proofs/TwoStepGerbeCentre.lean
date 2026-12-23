import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.TwoStepGerbe
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.RootBaseChange
import Canon.Lemmas.LanglandsSpectral.HK.CentrePullback
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeInvolution

/-!
# The central element of the slice of two steps with roots

The automorphism `-1` of the gerbe of the first step is that of an involution of the slice of
chains with roots that is the identity on chains, `-1` on the roots of both steps and `1` on the
root of the union.  Pullback of crystals takes the one involution to the other.

## Main definitions

* `LanglandsTheory.Hecke.stepCentre`

## Main results

* `LanglandsTheory.Hecke.map_stepCentre`, `LanglandsTheory.Hecke.root_stepCentre`
* `LanglandsTheory.Hecke.hoPullback_firstRootGerbe_involutionClass`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet ClassicalLanglands LanglandsStatement
  LanglandsSpectral DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat
open scoped TensorProduct

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hinv : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ)
  (hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c),
    (chainBase k H X).map φ ≫ w = (chainBase k H X).map g →
      ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hmul : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet A.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ m : A.RunDet D₁ ⊗[A.algebra] A.RunDet D₂ →ₗ[A.algebra] A.RunDet D₃,
      Function.Bijective m ∧ ∀ x₁ x₂ x₃, A.IsRunComposite h x₁ x₂ x₃ ↔ x₃ = m (x₁ ⊗ₜ x₂))
  (hcomp : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D₁ D₂ D₃ : RootSet A.operation} {E₁ E₂ E₃ : RootSet B.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {x₁ x₂ x₃ y₁ y₂ y₃},
    ChainPoint.IsRunPushed f h₁ x₁ y₁ → ChainPoint.IsRunPushed f h₂ x₂ y₂ →
      ChainPoint.IsRunPushed f h₃ x₃ y₃ → A.IsRunComposite h x₁ x₂ x₃ →
        B.IsRunComposite h' y₁ y₂ y₃)
  {ρ σ : FactorisationOperation.{u + 1}} (f : ρ ⟶ σ) {D₁ D₂ D₃ : RootSet ρ} {E : RootSet σ}
  (hD : RootSet.IsSplit D₁ D₂ D₃) (hall : ∀ D, D = D₁ ∨ D = D₂ ∨ D = D₃)
  (honly : ∀ {a b c : RootSet ρ}, RootSet.IsSplit a b c → a = D₁ ∧ b = D₂ ∧ c = D₃)
  (hE : RootSet.IsComap f D₃ E) (hone : ∀ p : RootSet σ, p = E)
  (v : RootedFibre k H X σ)

include hinv hpush hC hC' hE in
/-- **Morphisms of the slice with one map of chains agree on the roots of the union**, as both
are prescribed by the chain with roots of the slice. -/
theorem root_union_eq
    {w w' : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR' f) v).obj}
    (χ χ' : w ⟶ w') (hc : forgetMap χ.1 = forgetMap χ'.1) (hone : ∀ p : RootSet σ, p = E) (x) :
    χ.1.1.root (isComap_runAt (forgetMap χ.1) D₃) x =
      χ'.1.1.root (isComap_runAt (forgetMap χ'.1) D₃) x := by
  let TR := operationTransport (RootedChainPoint.toBase k H X) hR hR' f
  let t := transportHom (RootedChainPoint.toBase k H X) hR f w.1
  let t' := transportHom (RootedChainPoint.toBase k H X) hR f w'.1
  have : IsIso (RootedChainPoint.Hom.chain t).map := isIso_map_rootedTransportHom hR f w.1
  have : IsIso (RootedChainPoint.Hom.chain t').map := isIso_map_rootedTransportHom hR f w'.1
  have nat := fun ψ : w.1 ⟶ w'.1 =>
    (existsUnique_transportMap (RootedChainPoint.toBase k H X) hR @hR' f ψ).choose_spec.1.2
  have hG : ChainPoint.Hom.comp (RootedChainPoint.Hom.chain t) (forgetMap (TR.map χ.1)).1 =
      ChainPoint.Hom.comp (forgetMap χ.1).1 (RootedChainPoint.Hom.chain t') :=
    congrArg (fun m => RootedChainPoint.Hom.chain m) (nat χ.1)
  have hm : ChainPoint.Hom.comp (RootedChainPoint.Hom.chain w.2.1) (forgetMap (TR.map χ.1)).1 =
      RootedChainPoint.Hom.chain w'.2.1 :=
    congrArg (fun m => RootedChainPoint.Hom.chain m) (congrArg Subtype.val χ.2)
  let F := runAt (forgetObj (transportObj (RootedChainPoint.toBase k H X) hR f w'.1)) E
  have hone' : ∀ p, p = F :=
    eq_runAt_of_forall (forgetObj (transportObj (RootedChainPoint.toBase k H X) hR f w'.1)) hone
  have hE' := isComap_transport_run hR f hE w'.1
  have hGG : forgetMap (TR.map χ'.1) = forgetMap (TR.map χ.1) :=
    (cancel_mono (forgetTransportIso hR hC hC' f w'.1).hom).1
      ((forgetTransportIso_naturality hR @hR' hC @hC' f χ'.1).trans
        ((congrArg (fun e => (forgetTransportIso hR hC hC' f w.1).hom ≫
          (operationTransport (chainBase k H X) hC hC' f).map e) hc.symm).trans
            (forgetTransportIso_naturality hR @hR' hC @hC' f χ.1).symm))
  exact root_eq_of_comp_eq hinv @hpush (forgetMap χ.1).1 t t' (forgetMap (TR.map χ.1)).1 hG w.2.1
    w'.2.1 hm (χ := χ.1.1) (χ' := χ'.1.1) rfl (congrArg Subtype.val hc.symm)
    (χT := (TR.map χ.1).1) (χT' := (TR.map χ'.1).1) rfl (congrArg Subtype.val hGG)
    (nat χ.1) (nat χ'.1) (congrArg Subtype.val χ.2) (congrArg Subtype.val χ'.2) F hone' hE' _ _ x

include hD hall honly hE hone hmul hcomp in
/-- The automorphism `-1` of the gerbe of the first step comes from the slice. -/
theorem exists_map_eq_gerbeNeg
    (w : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR' f) v).obj) :
    ∃ χ : w ⟶ w, (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).map χ =
      (gerbeNeg (runLineOn hinv hpush hC hC' f (forgetObj v) D₁)).hom.app
        ((firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).obj w) :=
  (full_firstRootGerbe hinv @hpush hR @hR' hC @hC' f hD hall @honly hE hone hmul @hcomp
    v).map_surjective _

/-- Lifts along a faithful functor of a central element are natural. -/
theorem naturality_of_map_eq {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    (hF : F.Faithful) (α : 𝟭 D ⟶ 𝟭 D) (z : ∀ w : C, w ⟶ w)
    (hz : ∀ w, F.map (z w) = α.app (F.obj w)) {w w' : C} (χ : w ⟶ w') :
    χ ≫ z w' = z w ≫ χ :=
  hF.map_injective (by
    rw [F.map_comp, F.map_comp, hz, hz]
    exact α.naturality (F.map χ))

/-- Lifts along a faithful functor of an involution are involutions. -/
theorem comp_self_of_map_eq {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    (hF : F.Faithful) (α : 𝟭 D ⟶ 𝟭 D) (hα : ∀ P, α.app P ≫ α.app P = 𝟙 P) {w : C} {z : w ⟶ w}
    (hz : F.map z = α.app (F.obj w)) : z ≫ z = 𝟙 w :=
  hF.map_injective (by rw [F.map_comp, F.map_id, hz]; exact hα _)

/-- A based functor detects the endomorphisms over the identity. -/
theorem baseMap_eq_id_of_basedFunctor {𝒮 : Type*} [Category 𝒮] {𝒳 𝒴 : BasedCategory 𝒮}
    (Γ : 𝒳 ⥤ᵇ 𝒴) {w : 𝒳.obj} (z : w ⟶ w) (h : 𝒴.p.map (Γ.map z) = 𝟙 _) :
    𝒳.p.map z = 𝟙 _ := by
  refine (CategoryTheory.Functor.congr_hom Γ.w.symm z).trans ?_
  change eqToHom _ ≫ 𝒴.p.map (Γ.map z) ≫ eqToHom _ = _
  rw [h]
  exact (congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans
    ((eqToHom_trans _ _).trans (eqToHom_refl _ _))

/-- **The central element**: `-1` on the gerbe of the first step. -/
def stepCentre :
    (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR' f) v).baseCenter :=
  let Γ := firstRootGerbe hinv hpush hR hR' hC hC' f v D₁
  let L := runLineOn hinv hpush hC hC' f (forgetObj v) D₁
  let z := fun w => (exists_map_eq_gerbeNeg hinv hpush hR hR' hC hC' hmul hcomp f hD hall honly hE
    hone v w).choose
  have hz := fun w => (exists_map_eq_gerbeNeg hinv hpush hR hR' hC hC' hmul hcomp f hD hall honly
    hE hone v w).choose_spec
  ⟨{ app := z
     naturality := fun _ _ χ =>
      naturality_of_map_eq (faithful_firstRootGerbe hinv hpush hR hR' hC hC' f hD hall honly hE
        hone hmul hcomp v) (gerbeNeg L).hom z hz χ }, fun w =>
    baseMap_eq_id_of_basedFunctor Γ (z w)
      ((congrArg (squareRootGerbe L).p.map (hz w)).trans ((gerbeCentre L).2 (Γ.obj w)))⟩

/-- It is sent to `-1`. -/
theorem map_stepCentre
    (w : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR' f) v).obj) :
    (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).map
        ((stepCentre hinv hpush hR hR' hC hC' hmul hcomp f hD hall honly hE hone v).1.app w) =
      (gerbeNeg (runLineOn hinv hpush hC hC' f (forgetObj v) D₁)).hom.app
        ((firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).obj w) :=
  (exists_map_eq_gerbeNeg hinv @hpush hR @hR' hC @hC' hmul @hcomp f hD hall @honly hE hone v
    w).choose_spec

/-- It is an involution. -/
theorem stepCentre_mul_self :
    stepCentre hinv hpush hR hR' hC hC' hmul hcomp f hD hall honly hE hone v *
      stepCentre hinv hpush hR hR' hC hC' hmul hcomp f hD hall honly hE hone v = 1 := by
  exact Subtype.ext (NatTrans.ext (funext fun w =>
    comp_self_of_map_eq (faithful_firstRootGerbe hinv @hpush hR @hR' hC @hC' f hD hall @honly hE
      hone hmul @hcomp v) (gerbeNeg (runLineOn hinv hpush hC hC' f (forgetObj v) D₁)).hom
      (fun P => (gerbeNeg (runLineOn hinv hpush hC hC' f (forgetObj v) D₁)).hom_inv_id_app P)
      (map_stepCentre hinv @hpush hR @hR' hC @hC' hmul @hcomp f hD hall @honly hE hone v w)))

/-- **Its roots**: `-1` on both steps and `1` on the union, over the identity of chains. -/
theorem root_stepCentre
    (w : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR' f) v).obj) :
    let χ := ((stepCentre hinv hpush hR hR' hC hC' hmul hcomp f hD hall honly hE hone v).1.app w).1
    forgetMap χ = 𝟙 _ ∧ (∀ x, χ.1.root (isComap_runAt (forgetMap χ) D₁) x = -x) ∧
      (∀ x, χ.1.root (isComap_runAt (forgetMap χ) D₂) x = -x) ∧
      ∀ x, χ.1.root (isComap_runAt (forgetMap χ) D₃) x = x := by
  intro χ
  let z := (stepCentre hinv hpush hR hR' hC hC' hmul hcomp f hD hall honly hE hone v).1.app w
  have hz := map_stepCentre hinv @hpush hR @hR' hC @hC' hmul @hcomp f hD hall @honly hE hone v w
  have hc : forgetMap χ = 𝟙 _ :=
    congrArg (fun n => (chainsHom hinv hpush hR hR' hC hC' f v n).1) hz
  have h₁ : ∀ x, χ.1.root (isComap_runAt (forgetMap χ) D₁) x = -x := fun x =>
    congrArg (fun n => SquareRootPoint.Hom.root
      (P := (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).obj w)
      (Q := (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).obj w) n x) hz
  have h₃ : ∀ x, χ.1.root (isComap_runAt (forgetMap χ) D₃) x = x := fun x =>
    (root_union_eq hinv @hpush hR @hR' hC @hC' f hE v z (𝟙 w) hc hone x).trans
      (w.1.1.rootCast_rfl rfl x)
  refine ⟨hc, h₁, fun y => ?_, h₃⟩
  obtain ⟨hs, -, -⟩ := step_runs (forgetObj w.1) hD hall @honly
  have := w.1.1.invertible (runAt (forgetObj w.1) D₁)
  refine neg_eq_iff_eq_neg.1 (tmul_left_cancel (r₁ := LinearMap.id)
    (S := w.1.1.chain.algebra) (N₁ := w.1.1.root (runAt (forgetObj w.1) D₁))
    (top_unique fun x _ => Submodule.subset_span ⟨x, rfl⟩) fun x => ?_)
  apply (w.1.1.mul_bijective hs).injective
  refine Eq.trans ?_ (h₃ _)
  refine Eq.trans ?_ (RootedChainPoint.Hom.root_mul χ.1 (isComap_runAt (forgetMap χ) D₁)
    (isComap_runAt (forgetMap χ) D₂) (isComap_runAt (forgetMap χ) D₃) hs hs x y).symm
  exact congrArg (w.1.1.mul hs) (((TensorProduct.tmul_neg _ _).trans
    (TensorProduct.neg_tmul _ _).symm).trans (congrArg (· ⊗ₜ _) (h₁ x).symm))

/-- **Pullback takes the involution of crystals on the gerbe to that of the central element.** -/
theorem hoPullback_firstRootGerbe_involutionClass [CharZero k]
    (N : (Prestack.QCoh (squareRootGerbe
      (runLineOn hinv hpush hC hC' f (forgetObj v) D₁)).deRham : SSet.{u + 1}) _⦋0⦌) :
    (hoPullback (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁)).map
        (involutionClass (runLineOn hinv hpush hC hC' f (forgetObj v) D₁) N) =
      edgeHoClass (MonoidAction.actEdge
        (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR' f) v).centreAction
        (sliceTotal
          (operationTransport (RootedChainPoint.toBase k H X) hR hR' f) v
            ).lift_basePoint_centreAction
        (stepCentre hinv hpush hR hR' hC hC' hmul hcomp f hD hall honly hE hone v)
        ((dmodPullback (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁)).app _ N)) := by
  have := (Prestack.isStableCategory_qcoh
    (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR' f) v
      ).deRham).quasicategory
  refine (hoFunctor_map_edgeHoClass (dmodPullback (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁))
    _ _ (LanglandsSpectral.underlyingPullback_actEdge
      (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁)
      (stepCentre hinv hpush hR hR' hC hC' hmul hcomp f hD hall honly hE hone v)
      (gerbeCentre (runLineOn hinv hpush hC hC' f (forgetObj v) D₁))
      (fun w => map_stepCentre hinv @hpush hR @hR' hC @hC' hmul @hcomp f hD hall @honly hE hone v w)
      N)).trans ?_
  exact (congrArg₂ (· ≫ ·) (eqToHom_refl _ _) (congrArg (_ ≫ ·) (eqToHom_refl _ _))).trans
    ((Category.id_comp _).trans (Category.comp_id _))

end LanglandsTheory.Hecke
