/-
Halves of the regular boundary with simple classes.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularLabels
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularPairs
import Canon.Lemmas.FusionFieldTheory.Boundary.InducedExchange
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Lemmas.TensorCat.FusionCoeffValues
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain
import Canon.Lemmas.TensorCat.VecFinrank

/-!
# Halves with simple classes

In a reading, let a boundary `c` with a generator `o` be left adjoint to the evaluation of
`Vec_G^ω`. A half into the regular boundary is a half with left adjoint `o` moved by a translation,
so its class in the composite is the class of that half moved by the action of an object of `E`.
When the class is simple, this object is one pair of lines, and the left adjoint takes the unit to
`o` moved by one line. In the same way a half out of the regular boundary whose functional is
supported at one line, where it has dimension one, takes the unit to `o` moved by one line.

* `FusionFieldTheory.Boundary.exists_leftAdjoint_of_simple_class`: halves into it.
* `FusionFieldTheory.Boundary.exists_obj_unit_iso_of_simple_class`: halves out of it.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
  TensorCat.VecG MonoidalOpposite Module

open scoped Bicategory MonoidalLeftAction MonoidalRightAction

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w₁ v₁ u₁

variable {k : Type} [Field k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  {B : Type u₁} [Bicategory.{w₁, v₁} B] (R : Dualizable.TCReading k B)
  {c : FinBimodCat k (vect k) E} {o : c.carrier}
  (hc : ∀ b, ∃ a, Nonempty (o ⊙ᵣ P.functor.obj (single k ω a, mop (single k ω b)) ≅ o))

include hc in
set_option backward.isDefEq.respectTransparency false in
/-- When one pair in each second degree fixes the generator, every pair moves it as one line. -/
theorem exists_line_translate (a b : G) : ∃ x : G, Nonempty
    (o ⊙ᵣ P.functor.obj (single k ω a, mop (single k ω b)) ≅
      o ⊙ᵣ P.functor.obj (single k ω x, mop (single k ω 1))) := by
  obtain ⟨a', ⟨i⟩⟩ := hc b
  obtain ⟨j⟩ := nonempty_pair_tensor P a' b (a'⁻¹ * a) 1
  exact ⟨a'⁻¹ * a, ⟨(MonoidalRightAction.actionLeft E.carrier o).mapIso
      (eqToIso (by rw [mul_inv_cancel_left, one_mul]) ≪≫ j.symm) ≪≫
    MonoidalRightAction.actionAssocIso o _ _ ≪≫
      (MonoidalRightAction.actionRight c.carrier _).mapIso i⟩⟩

variable [IsSemisimple E.carrier]
  (hgen : ∀ X : c.carrier, ∃ e : E.carrier, Nonempty (X ≅ o ⊙ᵣ e))
  {Q : FinBimodCat k (vect k) (vect k)} (cQ : Composite (vectRegular E) P.evaluation Q)

include hgen hc in
set_option backward.isDefEq.respectTransparency false in
/-- **Halves into the regular boundary.** A half whose class is simple has a left adjoint taking
the unit to the generator moved by one line. -/
theorem exists_leftAdjoint_of_simple_class [IsSemisimple c.carrier]
    (adj : R.one c ⊣ R.one P.evaluation) {u : c ⟶ vectRegular E}
    {t : FinBimodCat.regular (vect k) ⟶ Q}
    (ht : adj.unit ≫ R.two u ▷ R.one P.evaluation =
      (R.unit _).inv ≫ R.two t ≫ (R.comp cQ).inv)
    [Simple (t.toFunctor.obj (𝟙_ (vect k).carrier))] :
    ∃ (L : vectRegular E ⟶ c) (x : G), Nonempty (Bicategory.Adjunction L u) ∧
      Nonempty (L.toFunctor.obj (𝟙_ E.carrier) ≅
        o ⊙ᵣ P.functor.obj (single k ω x, mop (single k ω 1))) := by
  have : IsSemisimple (vectRegular E).carrier := ‹IsSemisimple E.carrier›
  obtain ⟨m, hm, hsurj, hnat, hunit⟩ := exists_mateClasses R adj cQ
  -- every half is the reference half moved by a translation
  obtain ⟨L₁, ⟨eL₁⟩⟩ := exists_obj_unit (N := c) o
  obtain ⟨u₁, ⟨adj₁⟩⟩ := exists_rightAdjoint_of_isSemisimple L₁
  obtain ⟨L, ⟨adjL⟩⟩ := exists_leftAdjoint_of_isSemisimple u
  obtain ⟨e, ⟨eL⟩⟩ := hgen (L.toFunctor.obj (𝟙_ E.carrier))
  obtain ⟨T, ⟨eT⟩⟩ := exists_obj_unit (N := vectRegular E) e
  obtain ⟨T', ⟨adjT⟩⟩ := exists_rightAdjoint_of_isSemisimple T
  obtain ⟨iL⟩ := (nonempty_iso_iff_obj_unit (f := T ≫ L₁) (g := L)).2
    ⟨(nonempty_comp_obj_unit_iso T L₁).some ≪≫
      (MonoidalRightAction.actionLeft E.carrier _).mapIso eT ≪≫
        (MonoidalRightAction.actionRight c.carrier e).mapIso eL₁ ≪≫ eL.symm⟩
  let iu : u ≅ u₁ ≫ T' := Bicategory.conjugateIsoEquiv adjL (adjT.comp adj₁) iL
  -- its class is that of the reference half moved by the action
  obtain ⟨q, hq⟩ := hsurj (R.two u)
  obtain ⟨q₁, hq₁⟩ := hsurj (R.two u₁)
  obtain ⟨H, hH⟩ := Dualizable.exists_isInduced cQ cQ T' (𝟙 P.evaluation)
  obtain ⟨iq⟩ := (hm _ _).1 (hq.trans ((R.two_eq_iff.2 ⟨iu⟩).trans
    ((R.two_comp u₁ T').trans (by rw [← hq₁, hnat hH]))))
  obtain ⟨t', ⟨it'⟩, ht'⟩ := hunit q
  rw [hq, ht, cancel_epi, cancel_mono] at ht'
  obtain ⟨it⟩ := R.two_eq_iff.1 ht'
  obtain ⟨Φ, -, hΦ⟩ := exists_equivalence_induced cQ
  let y : E.carrier := T'.toFunctor.obj (𝟙_ E.carrier)
  let n : P.evaluation.carrier := Φ.inverse.obj q₁
  obtain ⟨i⟩ := hΦ hH n (b := y) ⟨Iso.refl _⟩
  have : Simple q := Simple.of_iso
    (it'.symm ≪≫ (evalUnit Q).mapIso it.symm :
      q ≅ t.toFunctor.obj (𝟙_ (vect k).carrier))
  have : Simple (Φ.inverse.obj q) := simple_obj Φ.inverse q
  let _ := IsLocallyFinite.toAbelian k P.evaluation.carrier
  have : Simple (y ⊙ₗ n : P.evaluation.carrier) := Simple.of_iso
    (Φ.unitIso.app _ ≪≫ Φ.inverse.mapIso
      (i.symm ≪≫ H.toFunctor.mapIso (Φ.counitIso.app q₁) ≪≫ iq.symm) :
      (y ⊙ₗ n : P.evaluation.carrier) ≅ Φ.inverse.obj q)
  have hn : ¬ IsZero n := fun h =>
    Simple.not_isZero (y ⊙ₗ n : P.evaluation.carrier) (isZero_leftAction P.evaluation y h)
  let F : E.carrier ⥤ P.evaluation.carrier := MonoidalLeftAction.actionRight E.carrier n
  have : F.Additive := (P.evaluation.leftAction_bilinear.2 n).1
  have : Simple (F.obj y) := ‹Simple (y ⊙ₗ n : P.evaluation.carrier)›
  obtain ⟨a, b, ⟨ey⟩⟩ := exists_iso_pair_of_simple_obj P F (y := y)
    (fun a b _ _ _ => not_isZero_pair_action P a b hn)
  -- the inverse translation is the left adjoint
  obtain ⟨S, ⟨eS⟩⟩ := exists_obj_unit (N := vectRegular E)
    (P.functor.obj (single k ω a⁻¹, mop (single k ω b⁻¹)))
  let eS' : (show E.carrier from S.toFunctor.obj (𝟙_ E.carrier)) ≅
      P.functor.obj (single k ω a⁻¹, mop (single k ω b⁻¹)) := eS
  obtain ⟨j⟩ := nonempty_pair_tensor_inv P a b
  obtain ⟨j'⟩ := nonempty_pair_tensor_inv P a⁻¹ b⁻¹
  obtain ⟨η⟩ := (nonempty_iso_iff_obj_unit (f := 𝟙 (vectRegular E)) (g := S ≫ T')).2
    ⟨j.symm ≪≫ MonoidalCategory.tensorIso (C := E.carrier) ey.symm eS'.symm ≪≫
      (nonempty_comp_obj_unit_iso S T').some.symm⟩
  obtain ⟨ε⟩ := (nonempty_iso_iff_obj_unit (f := T' ≫ S) (g := 𝟙 (vectRegular E))).2
    ⟨(nonempty_comp_obj_unit_iso T' S).some ≪≫
      MonoidalCategory.tensorIso (C := E.carrier) eS' ey ≪≫
      (eqToIso (by rw [inv_inv, inv_inv]) ≪≫ j' :
        P.functor.obj (single k ω a⁻¹, mop (single k ω b⁻¹)) ⊗
          P.functor.obj (single k ω a, mop (single k ω b)) ≅ 𝟙_ E.carrier)⟩
  let eqv := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
  let adjS : S ⊣ T' :=
    { unit := eqv.unit.hom
      counit := eqv.counit.hom
      left_triangle := congrArg Iso.hom eqv.left_triangle
      right_triangle := congrArg Iso.hom eqv.right_triangle }
  obtain ⟨iS⟩ : Nonempty (T ≅ S) :=
    ⟨((Bicategory.conjugateIsoEquiv adjS adjT).symm (Iso.refl _))⟩
  obtain ⟨x, ⟨ex⟩⟩ := exists_line_translate P hc a⁻¹ b⁻¹
  exact ⟨L, x, ⟨adjL⟩, ⟨eL ≪≫ (MonoidalRightAction.actionLeft E.carrier o).mapIso
    (eT.symm ≪≫ (nonempty_iso_iff_obj_unit.1 ⟨iS⟩).some ≪≫ eS) ≪≫ ex⟩⟩

include hgen hc in
set_option backward.isDefEq.respectTransparency false in
/-- **Halves out of the regular boundary.** A half whose functional is supported at one line, with
dimension one there, takes the unit to the generator moved by one line. -/
theorem exists_obj_unit_iso_of_simple_class (adj : R.one P.evaluation ⊣ R.one c)
    {u : vectRegular E ⟶ c} {L : Q ⟶ FinBimodCat.regular (vect k)}
    (hu : R.two u ▷ R.one P.evaluation ≫ adj.counit =
      (R.comp cQ).hom ≫ R.two L ≫ (R.unit _).hom) (z : G)
    (hz : finrank k ((show FGModuleCat.{0} k from
      L.toFunctor.obj ((unitTensor cQ).obj (single k ω z)))) = 1)
    (hz' : ∀ g : G, g ≠ z → finrank k ((show FGModuleCat.{0} k from
      L.toFunctor.obj ((unitTensor cQ).obj (single k ω g)))) = 0) :
    ∃ x : G, Nonempty (u.toFunctor.obj (𝟙_ E.carrier) ≅
      o ⊙ᵣ P.functor.obj (single k ω x, mop (single k ω 1))) := by
  obtain ⟨f, hf, hsurj, hnat, hdef⟩ := exists_functionalClasses R cQ
  obtain ⟨U, ⟨eU⟩⟩ := exists_obj_unit (N := c) o
  obtain ⟨e, ⟨eu⟩⟩ := hgen (u.toFunctor.obj (𝟙_ E.carrier))
  obtain ⟨T, ⟨eT⟩⟩ := exists_obj_unit (N := vectRegular E) e
  obtain ⟨iu⟩ := (nonempty_iso_iff_obj_unit (f := u) (g := T ≫ U)).2
    ⟨eu ≪≫ (MonoidalRightAction.actionRight c.carrier e).mapIso eU.symm ≪≫
      (MonoidalRightAction.actionLeft E.carrier _).mapIso eT.symm ≪≫
        (nonempty_comp_obj_unit_iso T U).some.symm⟩
  -- the functional is that of the reference half after the action
  obtain ⟨L₀, hL₀⟩ := hsurj (R.two U ▷ R.one P.evaluation ≫ adj.counit)
  obtain ⟨H, hH⟩ := Dualizable.exists_isInduced cQ cQ T (𝟙 P.evaluation)
  obtain ⟨iL⟩ := (hf L (H ≫ L₀)).1 (by
    rw [hdef, ← hu, ← hnat hH, hL₀, R.two_eq_iff.2 ⟨iu⟩, R.two_comp,
      Bicategory.comp_whiskerRight, Category.assoc])
  let u₀ : P.evaluation.carrier ⥤ FGModuleCat.{0} k := unitTensor cQ ⋙ L₀.toFunctor
  have : u₀.Additive := by
    have := L₀.isRightExactLinear.1
    have : (unitTensor cQ).Additive := (cQ.functor.isRightExactBilinear.1 _).1
    exact inferInstanceAs (Functor.Additive (_ ⋙ _))
  have hzero : ∀ V : FGModuleCat.{0} k, finrank k V = 0 → IsZero V := fun V h => by
    have := Module.finrank_zero_iff.1 h
    refine (IsZero.iff_id_eq_zero _).2 ?_
    ext x
    exact Subsingleton.elim _ _
  let line (g : G) : P.evaluation.carrier := single k ω g
  -- the functional at a line is the reference one at the moved line
  have hval : ∀ g, Nonempty ((show FGModuleCat.{0} k from
      L.toFunctor.obj ((unitTensor cQ).obj (line g))) ≅ u₀.obj (e ⊙ₗ line g)) := fun g => by
    obtain ⟨i⟩ := nonempty_induced_pure_unit_iso cQ cQ hH (line g) (b := e) eT
    let x := (unitTensor cQ).obj (line g)
    exact ⟨{ hom := iL.hom.1.app x
             inv := iL.inv.1.app x
             hom_inv_id := congrArg (fun t : L ⟶ L => t.1.app x) iL.hom_inv_id
             inv_hom_id :=
              congrArg (fun t : H ≫ L₀ ⟶ H ≫ L₀ => t.1.app x) iL.inv_hom_id } ≪≫
      L₀.toFunctor.mapIso i⟩
  have hpr : ∀ a b g, Nonempty ((P.functor.obj (single k ω a, mop (single k ω b)) ⊙ₗ line g :
      P.evaluation.carrier) ≅ line (a * g * b)) := fun a b g => by
    obtain ⟨l⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) a g
    obtain ⟨l'⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) (a * g) b
    exact ⟨P.evaluationIso (single k ω a, mop (single k ω b)) (line g) ≪≫
      (whiskerRightIso l (single k ω b : VecG k ω) ≪≫ l')⟩
  let act (g : G) : E.carrier ⥤ P.evaluation.carrier :=
    MonoidalLeftAction.actionRight E.carrier (line g)
  have : ∀ g, (act g).Additive := fun g => (P.evaluation.leftAction_bilinear.2 _).1
  let F : E.carrier ⥤ FGModuleCat.{0} k := act z ⋙ u₀
  have : Simple (F.obj e) := by
    have := fgModuleCat_simple_unit k
    refine Simple.of_iso ((fgModuleCat_nonempty_iso_iff_finrank_eq (F.obj e)
      (𝟙_ (FGModuleCat.{0} k))).2 ?_).some
    rw [fgModuleCat_finrank_tensorUnit, ← hz]
    exact ((fgModuleCat_nonempty_iso_iff_finrank_eq _ _).1 ⟨(hval z).some⟩).symm
  -- a pair cut out of the object sees the reference functional, so at one line only
  have hsupp : ∀ a b (p : e ⟶ P.functor.obj (single k ω a, mop (single k ω b)))
      (i : P.functor.obj (single k ω a, mop (single k ω b)) ⟶ e), i ≫ p = 𝟙 _ →
      ∀ g, g ≠ a * z * b → IsZero (u₀.obj (line g)) := fun a b p i hip g hg => by
    have hne : a⁻¹ * g * b⁻¹ ≠ z := fun h => hg (by rw [← h]; group)
    have h0 : IsZero (u₀.obj (e ⊙ₗ line (a⁻¹ * g * b⁻¹))) :=
      (hzero _ (hz' _ hne)).of_iso (hval _).some.symm
    have : Mono ((act (a⁻¹ * g * b⁻¹) ⋙ u₀).map i) :=
      (IsSplitMono.mk' ⟨(act (a⁻¹ * g * b⁻¹) ⋙ u₀).map p,
        by rw [← Functor.map_comp, hip, CategoryTheory.Functor.map_id]⟩).mono
    refine (IsZero.of_mono ((act (a⁻¹ * g * b⁻¹) ⋙ u₀).map i) h0).of_iso
      (u₀.mapIso ((eqToIso (by rw [show a * (a⁻¹ * g * b⁻¹) * b = g by group]) :
        line g ≅ line (a * (a⁻¹ * g * b⁻¹) * b)) ≪≫ (hpr _ _ _).some.symm))
  obtain ⟨a, b, ⟨ee⟩⟩ := exists_iso_pair_of_simple_obj P F (y := e) fun a b p i hip h => by
    have hall : ∀ g, IsZero (u₀.obj (line g)) := fun g => by
      by_cases hg : g = a * z * b
      · exact h.of_iso (u₀.mapIso (eqToIso (by rw [hg]) ≪≫ (hpr a b z).some.symm))
      · exact hsupp a b p i hip g hg
    obtain ⟨J, _, ja, jb, jp, ji, hsum⟩ := exists_sum_pairs P e
    refine id_nonzero (F.obj e) ?_
    rw [← F.map_id, ← hsum, Functor.map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [F.map_comp, ((hall _).of_iso (u₀.mapIso (hpr (ja j) (jb j) z).some)).eq_of_tgt
      (F.map (jp j)) 0, zero_comp]
  obtain ⟨x, ⟨ex⟩⟩ := exists_line_translate P hc a b
  exact ⟨x, ⟨eu ≪≫ (MonoidalRightAction.actionLeft E.carrier o).mapIso ee ≪≫ ex⟩⟩

end FusionFieldTheory.Boundary
