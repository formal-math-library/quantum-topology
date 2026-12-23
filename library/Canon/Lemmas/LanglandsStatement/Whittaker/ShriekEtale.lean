import Canon.Lemmas.Algebra.Homology.DerivedCategory.FreeArrow
import Canon.Lemmas.CategoryTheory.Triangulated.UniversalArrowBaseChange
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.LanglandsStatement.Whittaker.EtaleTransfer
import Canon.Lemmas.LanglandsStatement.Whittaker.Shriek

/-!
# Shriek images commute with étale change of base

Let `A → A'` be flat, carrying coordinates to coordinates, let `B' = A' ⊗_A B`, and let `u`, `v`,
`G`, `G'` be exact functors with the values of the four inverse images on free modules, in a square
sending units to units. Then the base change map is bijective at the free module. If it is so for
all such squares, a square, in no given relation with the shifts, carries a universal arrow out
of a perfect object to a universal arrow: the shriek image commutes with étale base change.

## Main results

* `DerivedGeometry.baseChangeBijective_free`: the case of the free module.
* `DerivedGeometry.isUniversalArrowTo_map_of_etale`: base change.
-/

noncomputable section

open CategoryTheory Category Limits Triangulated MulOpposite TensorProduct
open UniversalBaseChange

universe u

namespace DerivedGeometry

open DerivedCategory

/-- An arrow between the images of objects built from free modules is universal when it is so at
the translates of the free module, if these images of the free modules are compact. -/
theorem isUniversalArrowTo_of_bijective_free {R R' T T' : Type u} [Ring R] [Ring R'] [Ring T]
    [Ring T'] [HasDerivedCategory.{u} (ModuleCat.{u} R)] [HasDerivedCategory.{u} (ModuleCat.{u} R')]
    [HasDerivedCategory.{u} (ModuleCat.{u} T)] [HasDerivedCategory.{u} (ModuleCat.{u} T')]
    (F : DerivedCategory (ModuleCat.{u} R') ⥤ DerivedCategory (ModuleCat.{u} T'))
    [F.CommShift ℤ] [F.IsTriangulated] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F]
    {u' : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R')}
    {v' : DerivedCategory (ModuleCat.{u} T) ⥤ DerivedCategory (ModuleCat.{u} T')}
    [u'.CommShift ℤ] [u'.IsTriangulated] [v'.CommShift ℤ] [v'.IsTriangulated]
    {X : DerivedCategory (ModuleCat.{u} T)} {S : DerivedCategory (ModuleCat.{u} R)}
    (hX : ∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} T)))
      [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts],
        P (freeObject _) → P X)
    (hS : ∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R)))
      [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts],
        P (freeObject _) → P S)
    (hv : CompactThick.factorsFiniteSums.{u} _ (v'.obj (freeObject T)))
    (hu : CompactThick.factorsFiniteSums.{u} _ (u'.obj (freeObject R)))
    (f : v'.obj X ⟶ F.obj (u'.obj S))
    (hfree : ∀ m : ℤ, Function.Bijective fun φ : u'.obj S ⟶ (freeObject R')⟦m⟧ =>
      f ≫ F.map φ) :
    F.IsUniversalArrowTo f := by
  let compact := CompactThick.factorsFiniteSums.{u}
    (DerivedCategory (ModuleCat.{u} R'))
  let compact' := CompactThick.factorsFiniteSums.{u}
    (DerivedCategory (ModuleCat.{u} T'))
  have : compact.IsStableUnderRetracts := ⟨fun h hY J Z _ f => by
    obtain ⟨s, hs⟩ := hY Z (h.r ≫ f)
    exact ⟨s, by rw [← cancel_epi h.r, ← assoc, hs]⟩⟩
  have : compact'.IsStableUnderRetracts := ⟨fun h hY J Z _ f => by
    obtain ⟨s, hs⟩ := hY Z (h.r ≫ f)
    exact ⟨s, by rw [← cancel_epi h.r, ← assoc, hs]⟩⟩
  have : (compact.inverseImage u').IsStableUnderRetracts :=
    ⟨fun h hY => compact.prop_of_retract (h.map u') hY⟩
  have : (compact'.inverseImage v').IsStableUnderRetracts :=
    ⟨fun h hY => compact'.prop_of_retract (h.map v') hY⟩
  have hSc : compact (u'.obj S) := hS (compact.inverseImage u') hu
  have hXc : compact' (v'.obj X) := hX (compact'.inverseImage v') hv
  have := F.prop_universalAt_sigma f hXc hSc
  exact fun Y => F.bijective_comp_map_of_universalAt _
    (CompactLocalizing.prop_of_compact_generators (F.universalAt f)
      (fun _ : PUnit.{u + 1} => freeObject R')
      (fun _ m => finitelySupported_free_shift m) (fun _ => hfree)
      (fun Z h => isZero_of_free_shift (h PUnit.unit)) Y)

variable {k A B : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B))]

variable (k A) in
/-- Functions acting on the free module over the operators from the right. -/
def functionEnd : A →+* End (freeObject (differentialOperators k A)) :=
  (scalarEquiv (differentialOperators k A)).toRingHom.comp
    ((mulOperator (k := k) (A := A)).toRingHom.toOpposite fun a b => (Commute.all a b).map _)

variable (G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k B)))
  (eG : G.obj (freeObject (differentialOperators k A)) ≅ transferObject k A B)

/-- The arrow given by the structure map. -/
def unitArrow :
    freeObject (differentialOperators k B) ⟶ G.obj (freeObject (differentialOperators k A)) :=
  freeArrow _ (transferUnit k A B) ≫ eG.inv

variable [G.Additive]

/-- The arrows to the value on the free module are the transfer module. -/
def arrowEquiv :
    ArrowsTo (functionEnd k A) (freeObject (differentialOperators k B)) G ≃+
      transferOperators k A B :=
  AddEquiv.trans
    { toFun := fun x => toArrow (functionEnd k A) x ≫ eG.hom
      invFun := fun y => y ≫ eG.inv
      left_inv := fun x => by simp
      right_inv := fun y => by simp
      map_add' := fun x y => Preadditive.add_comp _ _ _ _ _ _ }
    (freeArrow (ModuleCat.of (differentialOperators k B) (transferOperators k A B))).symm

omit [G.Additive] in
theorem arrowEquiv_eq_iff
    {x : ArrowsTo (functionEnd k A) (freeObject (differentialOperators k B)) G}
    {t : transferOperators k A B} :
    arrowEquiv G eG x = t ↔ toArrow (functionEnd k A) x ≫ eG.hom =
      freeArrow (ModuleCat.of (differentialOperators k B) (transferOperators k A B)) t := by
  rw [arrowEquiv, AddEquiv.trans_apply, AddEquiv.symm_apply_eq]
  rfl

variable (heG : ∀ r : differentialOperators k A,
    G.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))) ≫ eG.hom =
      eG.hom ≫ (singleFunctor _ 0).map
        (DifferentialFrame.transferAction (differentialOperators k B) (transferOperators k A B)
          (op r)))

include heG

theorem arrowEquiv_smul (a : A)
    (x : ArrowsTo (functionEnd k A) (freeObject (differentialOperators k B)) G) :
    arrowEquiv G eG (a • x) = mulBefore a (arrowEquiv G eG x) := by
  rw [arrowEquiv_eq_iff]
  show (toArrow (functionEnd k A) x ≫ G.map ((singleFunctor _ 0).map
    (FilteredAlgebra.rightScalar (op (mulOperator (k := k) a))))) ≫ eG.hom = _
  rw [assoc, heG, ← assoc, (arrowEquiv_eq_iff G eG).1 rfl, freeArrow_comp_map]
  rfl

omit [G.Additive] in
/-- The arrows which generate. -/
theorem generator_comp_hom (b : B) (P : differentialOperators k A) :
    ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op (mulOperator (k := k) b))) ≫
        unitArrow G eG ≫
          G.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op P)))) ≫ eG.hom =
      freeArrow _ (op P • (b • transferUnit k A B)) := by
  simp only [unitArrow, assoc, heG, Iso.inv_hom_id_assoc]
  rw [← assoc, map_rightScalar_comp_freeArrow, freeArrow_comp_map]
  rfl

omit heG

variable [CharZero k] {A' B' : Type u} [CommRing A'] [Algebra k A'] [Algebra A A']
  [IsScalarTower k A A'] [CommRing B'] [Algebra k B'] [Algebra A B'] [IsScalarTower k A B']
  [Algebra A' B'] [IsScalarTower k A' B'] [IsScalarTower A A' B'] [Algebra B B']
  [IsScalarTower k B B'] [IsScalarTower A B B'] [Module.Flat A A'] [Algebra.IsPushout A A' B B']
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A'))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B'))]
  (G' : DerivedCategory (ModuleCat.{u} (differentialOperators k A')) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k B'))) [G'.Additive]
  (eG' : G'.obj (freeObject (differentialOperators k A')) ≅ transferObject k A' B')
  (heG' : ∀ r : differentialOperators k A',
    G'.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))) ≫ eG'.hom =
      eG'.hom ≫ (singleFunctor _ 0).map
        (DifferentialFrame.transferAction (differentialOperators k B') (transferOperators k A' B')
          (op r)))
  {uA : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k A'))}
  {vB : DerivedCategory (ModuleCat.{u} (differentialOperators k B)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k B'))} [vB.Additive]
  (e : G ⋙ vB ≅ uA ⋙ G')
  (eu : uA.obj (freeObject (differentialOperators k A)) ≅ freeObject (differentialOperators k A'))
  (ev : vB.obj (freeObject (differentialOperators k B)) ≅ freeObject (differentialOperators k B'))
  (heu : ∀ (r : differentialOperators k A) (P : differentialOperators k A'),
    (∀ a, P.1 (algebraMap A A' a) = algebraMap A A' (r.1 a)) →
    uA.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))) ≫ eu.hom =
      eu.hom ≫ (singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op P)))
  (hev : ∀ b : B,
    vB.map ((singleFunctor _ 0).map
        (FilteredAlgebra.rightScalar (op (mulOperator (k := k) b)))) ≫ ev.hom =
      ev.hom ≫ (singleFunctor _ 0).map
        (FilteredAlgebra.rightScalar (op (mulOperator (k := k) (algebraMap B B' b)))))
  (he : vB.map (unitArrow G eG) ≫ e.hom.app _ ≫ G'.map eu.hom = ev.hom ≫ unitArrow G' eG')
  {n : ℕ} (c : CoordinateSystem k A (Fin n)) (c' : CoordinateSystem k A' (Fin n))
  (hc : ∀ i, c'.coord i = algebraMap A A' (c.coord i))

include heu in
omit [CharZero k] [Module.Flat A A'] [IsScalarTower k A A'] in
theorem map_functionEnd (a : A) :
    uA.map (functionEnd k A a) ≫ eu.hom = eu.hom ≫ functionEnd k A' (algebraMap A A' a) :=
  heu _ (mulOperator (k := k) (algebraMap A A' a)) fun x => (map_mul _ a x).symm

/-- The arrows to the value on the free module at the top of the square, through `ev`. -/
def pushedEquiv :
    (vB.obj (freeObject (differentialOperators k B)) ⟶
      G'.obj (freeObject (differentialOperators k A'))) ≃+ transferOperators k A' B' :=
  AddEquiv.trans
    { toFun := fun y => (ev.inv ≫ y) ≫ eG'.hom
      invFun := fun z => ev.hom ≫ z ≫ eG'.inv
      left_inv := fun y => by simp
      right_inv := fun z => by simp
      map_add' := fun x y => by rw [Preadditive.comp_add, Preadditive.add_comp] }
    (freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k A' B'))).symm

omit [CharZero k] [Module.Flat A A'] [G'.Additive] [vB.Additive] [Algebra B B']
  [IsScalarTower k B B'] in
theorem pushedEquiv_eq_iff
    {y : vB.obj (freeObject (differentialOperators k B)) ⟶
      G'.obj (freeObject (differentialOperators k A'))} {t : transferOperators k A' B'} :
    pushedEquiv G' eG' ev y = t ↔ (ev.inv ≫ y) ≫ eG'.hom =
      freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k A' B')) t := by
  rw [pushedEquiv, AddEquiv.trans_apply, AddEquiv.symm_apply_eq]
  rfl

include heG heG' heu hev he in
omit [CharZero k] [Module.Flat A A'] [G.Additive] [G'.Additive] [vB.Additive] [IsScalarTower k A A']
  [Algebra A B'] [IsScalarTower k A B'] [IsScalarTower A A' B'] [IsScalarTower k B B']
  [IsScalarTower A B B'] [Algebra.IsPushout A A' B B'] in
/-- The pushed value of a generator. -/
theorem comp_pushValue_generator (b : B) (P : differentialOperators k A)
    (P' : differentialOperators k A')
    (hP : ∀ a, P'.1 (algebraMap A A' a) = algebraMap A A' (P.1 a))
    (x : freeObject (differentialOperators k B) ⟶ G.obj (freeObject (differentialOperators k A)))
    (hx : x ≫ eG.hom = freeArrow
      (ModuleCat.of (differentialOperators k B) (transferOperators k A B))
      (op P • (b • transferUnit k A B))) :
    (ev.inv ≫ pushValue e eu.hom x) ≫ eG'.hom =
      freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k A' B'))
        (op P' • (algebraMap B B' b • transferUnit k A' B')) := by
  obtain rfl : x =
      (singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op (mulOperator (k := k) b))) ≫
        unitArrow G eG ≫
          G.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op P))) := by
    rw [← cancel_mono eG.hom, hx, generator_comp_hom G eG heG]
  have hnat : vB.map (G.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op P)))) ≫
      e.hom.app _ = e.hom.app _ ≫
        G'.map (uA.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op P)))) :=
    e.hom.naturality _
  rw [← generator_comp_hom G' eG' heG', pushValue, vB.map_comp, vB.map_comp]
  simp only [assoc]
  rw [reassoc_of% hnat, ← G'.map_comp_assoc, heu P P' hP, G'.map_comp, assoc, reassoc_of% he,
    reassoc_of% (hev b), Iso.inv_hom_id_assoc]

include heG heG' heu hev he hc in
omit [Module.Flat A A'] [Algebra.IsPushout A A' B B'] [G.Additive] [G'.Additive] [Algebra A B']
  [IsScalarTower k A B'] [IsScalarTower A A' B'] [IsScalarTower k B B'] [IsScalarTower A B B'] in
/-- **The pushed value extends the operator.** -/
theorem pushedEquiv_pushValue
    (x : ArrowsTo (functionEnd k A) (freeObject (differentialOperators k B)) G) :
    pushedEquiv G' eG' ev (pushValue e eu.hom (toArrow (functionEnd k A) x)) =
      CoordinateSystem.pushOperator c c' (arrowEquiv G eG x) := by
  obtain ⟨t, rfl⟩ := (arrowEquiv G eG).symm.surjective x
  rw [AddEquiv.apply_symm_apply]
  obtain ⟨p, rfl⟩ := (c.transferEquiv B).surjective t
  induction p using MvPolynomial.induction_on' with
  | monomial m b =>
    let P : differentialOperators k A :=
      ⟨c.derivMonomial m, m.degree, c.isDifferentialOperatorLE_derivMonomial m⟩
    let P' : differentialOperators k A' :=
      ⟨c'.derivMonomial m, m.degree, c'.isDifferentialOperatorLE_derivMonomial m⟩
    have ht : c.transferEquiv B (MvPolynomial.monomial m b) =
        op P • (b • transferUnit k A B) :=
      Subtype.ext (c.transferOperator_monomial B m b)
    have ht' : CoordinateSystem.pushOperator (B' := B') c c'
        (c.transferEquiv B (MvPolynomial.monomial m b)) =
          op P' • (algebraMap B B' b • transferUnit k A' B') := by
      refine Subtype.ext ?_
      show c'.transferOperator B' (MvPolynomial.map (algebraMap B B')
        ((c.transferEquiv B).symm (c.transferEquiv B (MvPolynomial.monomial m b)))) = _
      rw [LinearEquiv.symm_apply_apply, MvPolynomial.map_monomial, c'.transferOperator_monomial]
      rfl
    rw [pushedEquiv_eq_iff, ht']
    refine comp_pushValue_generator G eG heG G' eG' heG' e eu ev heu hev he b P P'
      (fun a => c.derivMonomial_algebraMap_of_coord c' hc m a) _ ?_
    rw [← ht]
    exact (arrowEquiv_eq_iff G eG).1 (AddEquiv.apply_symm_apply _ _)
  | add p q hp hq =>
    rw [map_add, map_add, map_add, ← hp, ← hq, pushValue_add, map_add]

include heG heG' hev he hc in
/-- **The base change map is bijective at the free module.** -/
theorem bijective_baseChangeMap_free :
    Function.Bijective (baseChangeMap e (functionEnd k A) (functionEnd k A') eu.hom
      (map_functionEnd eu heu) (freeObject (differentialOperators k B))) := by
  have key : pushedEquiv G' eG' ev ∘ baseChangeMap e (functionEnd k A) (functionEnd k A') eu.hom
      (map_functionEnd eu heu) _ = CoordinateSystem.pushTensor (B' := B') c c' hc
        (arrowEquiv G eG) (arrowEquiv_smul G eG heG) := by
    funext z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      have h := pushedEquiv_pushValue G eG heG G' eG' heG' e eu ev heu hev he c c' hc x
      rw [pushedEquiv_eq_iff] at h
      simp only [Function.comp_apply, baseChangeMap_tmul, CoordinateSystem.pushTensor_tmul]
      rw [pushedEquiv_eq_iff, assoc, assoc,
        show G'.map (functionEnd k A' a) ≫ eG'.hom = eG'.hom ≫ (singleFunctor _ 0).map
          (DifferentialFrame.transferAction (differentialOperators k B')
            (transferOperators k A' B') (op (mulOperator (k := k) a))) from heG' _]
      simp only [← assoc] at h ⊢
      rw [h, freeArrow_comp_map]
      rfl
    | add p q hp hq => simp only [Function.comp_apply, map_add] at hp hq ⊢; rw [hp, hq]
  exact (Function.Bijective.of_comp_iff' (pushedEquiv G' eG' ev).bijective _).1
    (key ▸ c.bijective_pushTensor c' hc _ (arrowEquiv_smul G eG heG))

variable [G.CommShift ℤ] [G'.CommShift ℤ] [uA.CommShift ℤ] [vB.CommShift ℤ]

include eG eG' ev in
omit [CharZero k] [IsScalarTower k A A'] [Algebra A B'] [IsScalarTower k A B']
  [IsScalarTower A A' B'] [Algebra B B'] [IsScalarTower k B B'] [IsScalarTower A B B']
  [Module.Flat A A'] [Algebra.IsPushout A A' B B'] in
/-- The free module and its translates are where the base change maps are bijective. -/
theorem baseChangeBijective_free (m : ℤ) (e₀ : G ⋙ vB ≅ uA ⋙ G')
    (hkey : vB.map ((G.commShiftIso m).inv.app (freeObject (differentialOperators k A))) ≫
        e.hom.app ((freeObject (differentialOperators k A))⟦m⟧) =
      (vB.commShiftIso m).hom.app _ ≫ (shiftFunctor _ m).map (e₀.hom.app _) ≫
        (G'.commShiftIso m).inv.app _ ≫ G'.map ((uA.commShiftIso m).inv.app _))
    (hfree : Function.Bijective (baseChangeMap e₀ (functionEnd k A) (functionEnd k A') eu.hom
      (map_functionEnd eu heu) (freeObject (differentialOperators k B)))) :
    baseChangeBijective e (shiftEnd (functionEnd k A) m) (shiftEnd (functionEnd k A') m)
      (shiftArrow eu.hom m) (map_shiftEnd _ _ _ (map_functionEnd eu heu) m)
      (freeObject (differentialOperators k B)) := fun l => by
  by_cases h : l = m
  · subst h
    exact bijective_baseChangeMap_shift e _ _ _ _ e₀ l hkey hfree
  · have h₁ : ∀ x : ArrowsTo (shiftEnd (functionEnd k A) m)
        ((freeObject (differentialOperators k B))⟦l⟧) G, x = 0 := fun x =>
      (cancel_mono ((G.commShiftIso m).app (freeObject (differentialOperators k A)) ≪≫
        (shiftFunctor _ m).mapIso eG).hom).1
        ((free_shift_hom_single_eq_zero h _).trans zero_comp.symm)
    have h₂ : ∀ y : vB.obj ((freeObject (differentialOperators k B))⟦l⟧) ⟶
        G'.obj ((freeObject (differentialOperators k A'))⟦m⟧), y = 0 := fun y => by
      rw [← cancel_epi ((vB.commShiftIso l).app (freeObject (differentialOperators k B)) ≪≫
        (shiftFunctor _ l).mapIso ev).inv, comp_zero,
        ← cancel_mono ((G'.commShiftIso m).app (freeObject (differentialOperators k A')) ≪≫
          (shiftFunctor _ m).mapIso eG').hom, zero_comp]
      exact free_shift_hom_single_eq_zero h _
    have : Subsingleton (ArrowsTo (shiftEnd (functionEnd k A) m)
        ((freeObject (differentialOperators k B))⟦l⟧) G) :=
      ⟨fun x y => (h₁ x).trans (h₁ y).symm⟩
    exact ⟨fun p q _ => Subsingleton.elim p q, fun y => ⟨0, (map_zero _).trans (h₂ y).symm⟩⟩

variable (k A) in
/-- The free module as the transfer module of the identity. -/
def identityTransferIso : (𝟭 (DerivedCategory (ModuleCat.{u} (differentialOperators k A)))).obj
    (freeObject (differentialOperators k A)) ≅ transferObject k A A :=
  (singleFunctor _ 0).mapIso (LinearEquiv.toModuleIso (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton (differentialOperators k A) (transferOperators k A A)
      (transferUnit k A A))
    ⟨fun _ _ h => Subtype.ext (congrArg Subtype.val h :), fun t =>
      ⟨⟨t.1, t.2⟩, Subtype.ext (LinearMap.ext fun _ => rfl)⟩⟩))

omit [CharZero k] in
theorem map_rightScalar_comp_identityTransferIso (r : differentialOperators k A) :
    (𝟭 _ : _ ⥤ DerivedCategory (ModuleCat.{u} (differentialOperators k A))).map
        ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))) ≫
          (identityTransferIso k A).hom =
      (identityTransferIso k A).hom ≫ (singleFunctor _ 0).map
        (DifferentialFrame.transferAction (differentialOperators k A) (transferOperators k A A)
          (op r)) := by
  refine ((singleFunctor _ 0).map_comp _ _).symm.trans
    ((congrArg (singleFunctor _ 0).map ?_).trans ((singleFunctor _ 0).map_comp _ _))
  exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

omit [CharZero k] in
theorem unitArrow_identityTransferIso :
    unitArrow (𝟭 (DerivedCategory (ModuleCat.{u} (differentialOperators k A))))
      (identityTransferIso k A) = 𝟙 _ := by
  rw [unitArrow, ← cancel_mono (identityTransferIso k A).hom, assoc, Iso.inv_hom_id, comp_id,
    id_comp]
  rfl

variable (uA) in
/-- The square of `uA` with the identities. -/
def identitySquare : 𝟭 _ ⋙ uA ≅ uA ⋙ 𝟭 _ :=
  Iso.refl uA

instance commShift_identitySquare : NatTrans.CommShift (identitySquare uA).hom ℤ :=
  ⟨fun a => by
    ext X
    simp [identitySquare, Functor.commShiftIso_comp_hom_app]⟩

variable [G'.IsTriangulated] [uA.IsTriangulated] [vB.IsTriangulated]
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G']

include eG eG' ev heu hc in
omit [Algebra A B'] [IsScalarTower k A B'] [IsScalarTower A A' B'] [Algebra B B']
  [IsScalarTower k B B'] [IsScalarTower A B B'] [Algebra.IsPushout A A' B B'] in
/-- **Shriek images commute with étale base change.** The square carries a universal arrow out
of an object built from the free module, to one built from the free module, to a universal
arrow, when all squares have bijective base change maps at the free module. -/
theorem isUniversalArrowTo_map_of_etale
    {X : DerivedCategory (ModuleCat.{u} (differentialOperators k B))}
    {S : DerivedCategory (ModuleCat.{u} (differentialOperators k A))} {η : X ⟶ G.obj S}
    (hη : G.IsUniversalArrowTo η)
    (hfree : ∀ e₀ : G ⋙ vB ≅ uA ⋙ G',
      Function.Bijective (baseChangeMap e₀ (functionEnd k A) (functionEnd k A') eu.hom
        (map_functionEnd eu heu) (freeObject (differentialOperators k B))))
    (hX : ∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k B))))
      [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts],
        P (freeObject _) → P X)
    (hS : ∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k A))))
      [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts],
        P (freeObject _) → P S) :
    G'.IsUniversalArrowTo (vB.map η ≫ e.hom.app S) := by
  -- at the translates of the free module
  have hbij : ∀ m : ℤ, Function.Bijective fun φ : uA.obj S ⟶
      (freeObject (differentialOperators k A'))⟦m⟧ => (vB.map η ≫ e.hom.app S) ≫ G'.map φ :=
    fun m => by
    obtain ⟨e₀, he₀⟩ := exists_shiftSquare e m
    have h₁ := hX _
      (baseChangeBijective_free G eG G' eG' e eu ev heu m e₀ (he₀ _) (hfree e₀)) 0
    have h₂ := hS _ (baseChangeBijective_free (B := A) (B' := A')
      (𝟭 _) (identityTransferIso k A) (𝟭 _) (identityTransferIso k A')
      (uA := uA) (vB := uA) (identitySquare uA) eu eu heu m (identitySquare uA)
      (shiftSquare_of_commShift _ m _)
      (bijective_baseChangeMap_free (B := A) (B' := A')
        (𝟭 _) (identityTransferIso k A) map_rightScalar_comp_identityTransferIso
        (𝟭 _) (identityTransferIso k A') map_rightScalar_comp_identityTransferIso
        (uA := uA) (vB := uA) (identitySquare uA) eu eu heu
        (fun a => heu _ _ fun x => (map_mul (algebraMap A A') a x).symm)
        (by simp [unitArrow_identityTransferIso, identitySquare]) c c' hc)) 0
    exact bijective_comp_map e _ _ _ _ η (hη _)
      (bijective_of_retract _ _ _ _ _
        (Retract.ofIso ((shiftFunctorZero _ ℤ).app X).symm) h₁)
      (bijective_of_retract _ _ _ _ _
        (Retract.ofIso ((shiftFunctorZero _ ℤ).app S).symm) h₂)
  exact isUniversalArrowTo_of_bijective_free G' hX hS
    (CompactThick.factorsFiniteSums.{u}
      (DerivedCategory (ModuleCat.{u} (differentialOperators k B')))
      |>.prop_of_iso ev.symm factorsFiniteSums_free)
    (CompactThick.factorsFiniteSums.{u}
      (DerivedCategory (ModuleCat.{u} (differentialOperators k A')))
      |>.prop_of_iso eu.symm factorsFiniteSums_free)
    _ hbij

end DerivedGeometry

end
