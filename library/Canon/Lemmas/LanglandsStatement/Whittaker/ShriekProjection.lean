import Canon.Lemmas.LanglandsStatement.Whittaker.ProjectionTransfer
import Canon.Lemmas.LanglandsStatement.Whittaker.ShriekEtale

/-!
# Shriek images commute with projections

Let `A → A'` add one variable `z` to coordinates, let `B → B'` be its base change, and let `u`,
`v`, `G`, `G'` be exact functors with the values of the four inverse images on free modules, in a
square sending units to units. The free module goes to a module presented by `∂_z`, whose maps to
the first translate of the free module are the transfer module modulo `∂_z`, the base change of
the transfer module below. If this holds for all such squares, a square, in no given relation with
the shifts, carries a universal arrow out of a perfect object to a universal arrow: the shriek
image commutes with projections.

## Main results

* `DerivedGeometry.bijective_baseChangeMap_projection`: the case of the free module.
* `DerivedGeometry.isUniversalArrowTo_map_of_projection`: base change.
* `DerivedGeometry.prop_map_of_projection`: the image of an object built from the free module
  is built from it, so that projections and étale changes of base may be iterated.
-/

noncomputable section

open CategoryTheory Category Limits Triangulated Pretriangulated MulOpposite TensorProduct
open UniversalBaseChange

universe u

namespace DerivedGeometry

open DerivedCategory

variable {k A B : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] [Algebra A B] [IsScalarTower k A B] {A' B' : Type u} [CommRing A'] [Algebra k A']
  [Algebra A A'] [IsScalarTower k A A'] [CommRing B'] [Algebra k B'] [Algebra A' B']
  [IsScalarTower k A' B'] [Algebra B B'] [IsScalarTower k B B']
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A'))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B'))]
  {n d : ℕ} (c : CoordinateSystem k A (Fin n)) (c' : CoordinateSystem k A' (Fin n ⊕ Unit))
  (hc : ∀ i, c'.coord (.inl i) = algebraMap A A' (c.coord i))

/-- The connecting arrow of the presentation. -/
def projectionδ : transferObject k A A' ⟶ (freeObject (differentialOperators k A'))⟦(1 : ℤ)⟧ :=
  (c.shortExact_projectionSequence c' hc).singleδ

omit [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A))] in
/-- An operator moving past the connecting arrow of the presentation. -/
theorem map_transferAction_comp_projectionδ (r : differentialOperators k A)
    (P : differentialOperators k A')
    (hP : ∀ a, P.1 (algebraMap A A' a) = algebraMap A A' (r.1 a))
    (hcomm : CoordinateSystem.lastDeriv c' * P = P * CoordinateSystem.lastDeriv c') :
    (singleFunctor _ 0).map (DifferentialFrame.transferAction (differentialOperators k A')
        (transferOperators k A A') (op r)) ≫ projectionδ c c' hc =
      projectionδ c c' hc ≫ (shiftFunctor _ (1 : ℤ)).map
        ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op P))) :=
  let φ : c.projectionSequence c' hc ⟶ c.projectionSequence c' hc :=
    ShortComplex.homMk (FilteredAlgebra.rightScalar (op P)) (FilteredAlgebra.rightScalar (op P))
      (DifferentialFrame.transferAction (differentialOperators k A') (transferOperators k A A')
        (op r))
      (ModuleCat.hom_ext (LinearMap.ext fun (Q : differentialOperators k A') =>
        show Q * P * CoordinateSystem.lastDeriv c' = Q * CoordinateSystem.lastDeriv c' * P by
          rw [mul_assoc, mul_assoc, hcomm]))
      (ModuleCat.hom_ext (LinearMap.ext fun (Q : differentialOperators k A') =>
        Subtype.ext (LinearMap.ext fun a => show (Q.1 * P.1) (algebraMap A A' a) =
          Q.1 (algebraMap A A' (r.1 a)) from congrArg Q.1 (hP a))))
  ((ShortComplex.ShortExact.singleTriangle.map (c.shortExact_projectionSequence c' hc)
    (c.shortExact_projectionSequence c' hc) φ).comm₃).symm

include hc in
omit [CharZero k] [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A'))] in
/-- Functions commute with the last derivation when they come from below. -/
theorem lastDeriv_mul_mulOperator (a : A) :
    CoordinateSystem.lastDeriv c' * mulOperator (k := k) (algebraMap A A' a) =
      mulOperator (k := k) (algebraMap A A' a) * CoordinateSystem.lastDeriv c' :=
  Subtype.ext (LinearMap.ext fun y => show c'.deriv (.inr ()) (algebraMap A A' a * y) =
    algebraMap A A' a * c'.deriv (.inr ()) y by
      rw [Derivation.leibniz, c.deriv_last_algebraMap c' hc]
      simp)

variable (G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k B))) [G.Additive]
  (eG : G.obj (freeObject (differentialOperators k A)) ≅ transferObject k A B)
  (heG : ∀ r : differentialOperators k A,
    G.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))) ≫ eG.hom =
      eG.hom ≫ (singleFunctor _ 0).map
        (DifferentialFrame.transferAction (differentialOperators k B) (transferOperators k A B)
          (op r)))
  (G' : DerivedCategory (ModuleCat.{u} (differentialOperators k A')) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k B')))
  [G'.CommShift ℤ]
  (eG' : G'.obj (freeObject (differentialOperators k A')) ≅ transferObject k A' B')
  (heG' : ∀ r : differentialOperators k A',
    G'.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))) ≫ eG'.hom =
      eG'.hom ≫ (singleFunctor _ 0).map
        (DifferentialFrame.transferAction (differentialOperators k B') (transferOperators k A' B')
          (op r)))
  {uA : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k A'))}
  {vB : DerivedCategory (ModuleCat.{u} (differentialOperators k B)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k B'))}
  (e : G ⋙ vB ≅ uA ⋙ G')
  (eu : uA.obj (freeObject (differentialOperators k A)) ≅ transferObject k A A')
  (ev : vB.obj (freeObject (differentialOperators k B)) ≅ transferObject k B B')
  (heu : ∀ r : differentialOperators k A,
    uA.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))) ≫ eu.hom =
      eu.hom ≫ (singleFunctor _ 0).map
        (DifferentialFrame.transferAction (differentialOperators k A') (transferOperators k A A')
          (op r)))
  (hev : ∀ b : B,
    vB.map ((singleFunctor _ 0).map
        (FilteredAlgebra.rightScalar (op (mulOperator (k := k) b)))) ≫ ev.hom =
      ev.hom ≫ (singleFunctor _ 0).map
        (DifferentialFrame.transferAction (differentialOperators k B') (transferOperators k B B')
          (op (mulOperator (k := k) b))))
  (he : freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k B B'))
        (transferUnit k B B') ≫ ev.inv ≫ vB.map (unitArrow G eG) ≫ e.hom.app _ ≫ G'.map eu.hom =
      unitArrow G' eG' ≫ G'.map (freeArrow
        (ModuleCat.of (differentialOperators k A') (transferOperators k A A'))
        (transferUnit k A A')))

/-- The arrow to the first translate of the free module: the connecting one. -/
def connectingArrow :
    uA.obj (freeObject (differentialOperators k A)) ⟶
      (freeObject (differentialOperators k A'))⟦(1 : ℤ)⟧ :=
  eu.hom ≫ projectionδ c c' hc

include heu in
theorem map_functionEnd_connectingArrow (a : A) :
    uA.map (functionEnd k A a) ≫ connectingArrow c c' hc eu =
      connectingArrow c c' hc eu ≫
        shiftEnd (functionEnd k A') 1 (algebraMap A A' a) := by
  show uA.map ((singleFunctor _ 0).map
    (FilteredAlgebra.rightScalar (op (mulOperator (k := k) a)))) ≫ _ = _ ≫
      (shiftFunctor _ (1 : ℤ)).map ((singleFunctor _ 0).map
        (FilteredAlgebra.rightScalar (op (mulOperator (k := k) (algebraMap A A' a)))))
  rw [connectingArrow, reassoc_of% (heu _), map_transferAction_comp_projectionδ c c' hc _
    (mulOperator (k := k) (algebraMap A A' a)) (fun x => (map_mul _ a x).symm)
    (lastDeriv_mul_mulOperator c c' hc a), assoc]

variable (cB : CoordinateSystem k B (Fin d)) (cB' : CoordinateSystem k B' (Fin d ⊕ Unit))
  (hcB : ∀ i, cB'.coord (.inl i) = algebraMap B B' (cB.coord i))
  (hz : cB'.coord (.inr ()) = algebraMap A' B' (c'.coord (.inr ())))

/-- The arrows to the connecting translate, from the elements of the transfer module. -/
def connectedArrow : transferOperators k A' B' →+
    (vB.obj (freeObject (differentialOperators k B)) ⟶
      G'.obj ((freeObject (differentialOperators k A'))⟦(1 : ℤ)⟧)) :=
  AddMonoidHom.comp
    (AddMonoidHom.mk'
      (fun f => ev.hom ≫ f ≫ (shiftFunctor _ (1 : ℤ)).map eG'.inv ≫
        (G'.commShiftIso (1 : ℤ)).inv.app _)
      fun f f' => by rw [Preadditive.add_comp, Preadditive.comp_add])
    (extArrow (cB.shortExact_projectionSequence cB' hcB)
      (ModuleCat.of (differentialOperators k B') (transferOperators k A' B')))

theorem connectedArrow_apply (t : transferOperators k A' B') :
    connectedArrow G' eG' ev cB cB' hcB t =
      ev.hom ≫ extArrow (cB.shortExact_projectionSequence cB' hcB)
          (ModuleCat.of (differentialOperators k B') (transferOperators k A' B')) t ≫
        (shiftFunctor _ (1 : ℤ)).map eG'.inv ≫ (G'.commShiftIso (1 : ℤ)).inv.app _ :=
  rfl

theorem connectedArrow_apply_freeArrow (t : transferOperators k A' B') :
    connectedArrow G' eG' ev cB cB' hcB t =
      ev.hom ≫ projectionδ cB cB' hcB ≫ (shiftFunctor _ (1 : ℤ)).map
          (freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k A' B')) t ≫
            eG'.inv) ≫ (G'.commShiftIso (1 : ℤ)).inv.app _ := by
  rw [Functor.map_comp, assoc]
  exact congrArg (ev.hom ≫ ·) (assoc _ _ _)

theorem surjective_connectedArrow :
    Function.Surjective (connectedArrow G' eG' ev cB cB' hcB) := fun y => by
  obtain ⟨t, ht⟩ := surjective_extArrow (cB.shortExact_projectionSequence cB' hcB)
    (ModuleCat.of (differentialOperators k B') (transferOperators k A' B'))
    (ev.inv ≫ y ≫ (G'.commShiftIso (1 : ℤ)).hom.app _ ≫
      (shiftFunctor _ (1 : ℤ)).map eG'.hom)
  refine ⟨t, ?_⟩
  rw [connectedArrow_apply, ht]
  simp [← Functor.map_comp_assoc]

theorem connectedArrow_eq_zero_iff (t : transferOperators k A' B') :
    connectedArrow G' eG' ev cB cB' hcB t = 0 ↔
      ∃ s, t = CoordinateSystem.lastDeriv cB' • s := by
  rw [← extArrow_eq_zero_iff (cB.shortExact_projectionSequence cB' hcB)
    (ModuleCat.of (differentialOperators k B') (transferOperators k A' B'))]
  rw [connectedArrow_apply, Preadditive.IsIso.comp_left_eq_zero,
    show ((shiftFunctor _ (1 : ℤ)).map eG'.inv ≫ (G'.commShiftIso (1 : ℤ)).inv.app _) =
      ((shiftFunctor _ (1 : ℤ)).mapIso eG'.symm ≪≫ ((G'.commShiftIso (1 : ℤ)).app _).symm).hom
      from rfl, Preadditive.IsIso.comp_right_eq_zero]

include heG' in
theorem connectedArrow_comp_map (t : transferOperators k A' B') (P : differentialOperators k A') :
    connectedArrow G' eG' ev cB cB' hcB t ≫ G'.map ((shiftFunctor _ (1 : ℤ)).map
        ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op P)))) =
      connectedArrow G' eG' ev cB cB' hcB (op P • t) := by
  rw [connectedArrow_apply, connectedArrow_apply,
    show op P • t = (DifferentialFrame.transferAction (differentialOperators k B')
      (transferOperators k A' B') (op P)).hom t from rfl,
    ← extArrow_comp_map (cB.shortExact_projectionSequence cB' hcB)]
  simp only [assoc]
  rw [← G'.commShiftIso_inv_naturality, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    Iso.inv_comp_eq eG' |>.2
      ((assoc _ _ _).symm.trans ((congrArg (· ≫ eG'.inv) (heG' P).symm).trans
      ((assoc _ _ _).trans (by simp)))).symm]

variable [G'.IsTriangulated] [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B']

include heG' he hz in
omit [G.Additive] in
/-- **The connecting arrows correspond**: the unit goes to the unit. -/
theorem map_unitArrow_comp_connectingArrow :
    vB.map (unitArrow G eG) ≫ e.hom.app _ ≫ G'.map (connectingArrow c c' hc eu) =
      connectedArrow G' eG' ev cB cB' hcB (transferUnit k A' B') := by
  have hdA := (c.shortExact_projectionSequence c' hc).singleTriangle_distinguished
  have hdB := (cB.shortExact_projectionSequence cB' hcB).singleTriangle_distinguished
  obtain ⟨a, ha₁, ha₃⟩ : ∃ a : freeObject (differentialOperators k B') ⟶
      G'.obj (freeObject (differentialOperators k A')),
        (singleFunctor _ 0).map (FilteredAlgebra.rightScalar
            (op (CoordinateSystem.lastDeriv cB'))) ≫ unitArrow G' eG' =
          a ≫ G'.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar
            (op (CoordinateSystem.lastDeriv c')))) ∧
        projectionδ cB cB' hcB ≫ (shiftFunctor _ (1 : ℤ)).map a =
          (ev.inv ≫ vB.map (unitArrow G eG) ≫ e.hom.app _ ≫ G'.map eu.hom) ≫
            G'.map (projectionδ c c' hc) ≫ (G'.commShiftIso (1 : ℤ)).hom.app _ :=
    complete_distinguished_triangle_morphism₁ _ _ hdB (G'.map_distinguished _ hdA)
      (unitArrow G' eG')
      (ev.inv ≫ vB.map (unitArrow G eG) ≫ e.hom.app _ ≫ G'.map eu.hom) he
  have ha : a ≫ eG'.hom = freeArrow
      (ModuleCat.of (differentialOperators k B') (transferOperators k A' B'))
      (transferUnit k A' B') := by
    obtain ⟨t, ht⟩ := (freeArrow
      (ModuleCat.of (differentialOperators k B') (transferOperators k A' B'))).surjective
        (a ≫ eG'.hom)
    rw [← ht]
    refine congrArg _ (sub_eq_zero.1 (c'.eq_zero_of_op_lastDeriv_smul ?_))
    rw [smul_sub, sub_eq_zero, ← c.lastDeriv_smul_unit c' hc cB cB' hcB hz]
    refine (freeArrow
      (ModuleCat.of (differentialOperators k B') (transferOperators k A' B'))).injective ?_
    have h := congrArg (· ≫ eG'.hom) ha₁
    simp only [assoc] at h
    rw [heG', ← assoc a, ← ht, freeArrow_comp_map, unitArrow, assoc, Iso.inv_hom_id, comp_id,
      map_rightScalar_comp_freeArrow] at h
    exact h.symm
  rw [connectedArrow_apply_freeArrow, ← ha, assoc a, Iso.hom_inv_id, comp_id]
  rw [reassoc_of% ha₃, Iso.hom_inv_id_app, Iso.hom_inv_id_assoc, connectingArrow, G'.map_comp]
  exact congrArg (fun f => vB.map (unitArrow G eG) ≫ e.hom.app _ ≫ G'.map eu.hom ≫ f)
    (comp_id _).symm

include hev in
omit [G'.IsTriangulated] in
/-- Functions below move past the connecting arrows. -/
theorem map_rightScalar_comp_connectedArrow (b : B) (t : transferOperators k A' B') :
    vB.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar
        (op (mulOperator (k := k) b)))) ≫ connectedArrow G' eG' ev cB cB' hcB t =
      connectedArrow G' eG' ev cB cB' hcB (mulOperator (k := k) (algebraMap B B' b) • t) := by
  have hb : vB.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar
        (op (mulOperator (k := k) b)))) ≫ ev.hom ≫ projectionδ cB cB' hcB =
      ev.hom ≫ projectionδ cB cB' hcB ≫ (shiftFunctor _ (1 : ℤ)).map ((singleFunctor _ 0).map
        (FilteredAlgebra.rightScalar (op (mulOperator (k := k) (algebraMap B B' b))))) := by
    rw [reassoc_of% (hev b), map_transferAction_comp_projectionδ cB cB' hcB _
      (mulOperator (k := k) (algebraMap B B' b)) (fun x => (map_mul _ b x).symm)
      (lastDeriv_mul_mulOperator cB cB' hcB b)]
  have hcomb : (singleFunctor _ 0).map (FilteredAlgebra.rightScalar
        (op (mulOperator (k := k) (algebraMap B B' b)))) ≫
      freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k A' B')) t ≫
        eG'.inv =
      freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k A' B'))
        (mulOperator (k := k) (algebraMap B B' b) • t) ≫ eG'.inv := by
    rw [← assoc, map_rightScalar_comp_freeArrow]
  rw [connectedArrow_apply_freeArrow, connectedArrow_apply_freeArrow, reassoc_of% hb,
    ← Functor.map_comp_assoc, hcomb]

include heG heG' heu hev he hz in
omit [G.Additive] in
/-- The pushed value of a generator. -/
theorem pushValue_generator (b : B) (P : differentialOperators k A)
    (P' : differentialOperators k A')
    (hP : ∀ a, P'.1 (algebraMap A A' a) = algebraMap A A' (P.1 a))
    (hP' : CoordinateSystem.lastDeriv c' * P' = P' * CoordinateSystem.lastDeriv c')
    (x : freeObject (differentialOperators k B) ⟶ G.obj (freeObject (differentialOperators k A)))
    (hx : x ≫ eG.hom = freeArrow
      (ModuleCat.of (differentialOperators k B) (transferOperators k A B))
      (op P • (b • transferUnit k A B))) :
    pushValue e (connectingArrow c c' hc eu) x = connectedArrow G' eG' ev cB cB' hcB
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
  have hw : uA.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op P))) ≫
      connectingArrow c c' hc eu = connectingArrow c c' hc eu ≫ (shiftFunctor _ (1 : ℤ)).map
        ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op P'))) := by
    rw [connectingArrow, reassoc_of% (heu P),
      map_transferAction_comp_projectionδ c c' hc P P' hP hP', assoc]
  rw [pushValue, vB.map_comp, vB.map_comp]
  simp only [assoc]
  rw [reassoc_of% hnat, ← G'.map_comp, hw, G'.map_comp,
    reassoc_of% (map_unitArrow_comp_connectingArrow c c' hc G eG G' eG' heG' e eu ev he cB cB'
      hcB hz), connectedArrow_comp_map G' eG' heG',
    map_rightScalar_comp_connectedArrow G' eG' ev hev cB cB' hcB b]
  exact congrArg (connectedArrow G' eG' ev cB cB' hcB) (Subtype.ext (LinearMap.ext fun _ => rfl))

variable [vB.Additive]

include heG heG' heu hev he hz in
omit [G.Additive] in
/-- **The pushed value extends the operator.** -/
theorem pushValue_connectingArrow
    (x : ArrowsTo (functionEnd k A) (freeObject (differentialOperators k B)) G) :
    pushValue e (connectingArrow c c' hc eu) (toArrow (functionEnd k A) x) =
      connectedArrow G' eG' ev cB cB' hcB (c.projectionOperator c' B' (arrowEquiv G eG x)) := by
  obtain ⟨t, rfl⟩ := (arrowEquiv G eG).symm.surjective x
  rw [AddEquiv.apply_symm_apply]
  obtain ⟨p, rfl⟩ := (c.transferEquiv B).surjective t
  induction p using MvPolynomial.induction_on' with
  | monomial m b =>
    let P : differentialOperators k A :=
      ⟨c.derivMonomial m, m.degree, c.isDifferentialOperatorLE_derivMonomial m⟩
    let P' : differentialOperators k A' :=
      ⟨c'.derivMonomial (m.mapDomain Sum.inl), _, c'.isDifferentialOperatorLE_derivMonomial _⟩
    have ht' : c.projectionOperator c' B' (c.transferEquiv B (MvPolynomial.monomial m b)) =
        op P' • (algebraMap B B' b • transferUnit k A' B') := by
      rw [c.projectionOperator_transferEquiv c', MvPolynomial.map_monomial,
        MvPolynomial.rename_monomial]
      exact Subtype.ext (c'.transferOperator_monomial B' _ _)
    rw [ht']
    refine pushValue_generator c c' hc G eG heG G' eG' heG' e eu ev heu hev he cB cB' hcB hz b P P'
      (fun a => c.derivMonomial_mapDomain_algebraMap c' hc m a)
      (Subtype.ext (c'.lastDeriv_mul_derivMonomial _)) _ ?_
    rw [← show c.transferEquiv B (MvPolynomial.monomial m b) = op P • (b • transferUnit k A B) from
      Subtype.ext (c.transferOperator_monomial B m b)]
    exact (arrowEquiv_eq_iff G eG).1 (AddEquiv.apply_symm_apply _ _)
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, ← hp, ← hq, pushValue_add]

variable (bA : Module.Basis ℕ A A') (hbA : ∀ i, bA i = c'.coord (.inr ()) ^ i)
  (bB : Module.Basis ℕ B B') (hbB : ∀ i, bB i = algebraMap A' B' (c'.coord (.inr ()) ^ i))

omit [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A))] [G'.IsTriangulated]
  [vB.Additive] in
include hc hcB hz hbB in
/-- The connected arrows of the sums of extensions are all the arrows, once each. -/
theorem bijective_connectedArrow_projectionSum {N : Type*} [AddCommGroup N]
    (τ : N ≃+ transferOperators k A B) :
    Function.Bijective ((connectedArrow G' eG' ev cB cB' hcB).comp
      ((c.projectionSum c').comp
        (Finsupp.mapRange.addMonoidHom (ι := ℕ) τ.toAddMonoidHom))) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x h0 => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := (connectedArrow_eq_zero_iff G' eG' ev cB cB' hcB _).1 h0
    have h := (c.eq_zero_of_projectionSum_add c' hc cB cB' hcB hz bB hbB _ (-s)
      ((congrArg (· + _) hs).trans ((congrArg (_ + ·) (map_neg (DistribSMul.toAddMonoidHom
        (transferOperators k A' B') (CoordinateSystem.lastDeriv cB')) s)).trans
          (add_neg_cancel _)))).1
    exact Finsupp.mapRange_injective _ τ.map_zero τ.injective
      (h.trans Finsupp.mapRange_zero.symm)
  · intro y
    obtain ⟨t, rfl⟩ := surjective_connectedArrow G' eG' ev cB cB' hcB y
    obtain ⟨x, s, rfl⟩ := c.exists_eq_projectionSum_add c' hc cB cB' hcB hz bB hbB t
    obtain ⟨x, rfl⟩ := Finsupp.mapRange_surjective τ τ.map_zero τ.surjective x
    refine ⟨x, ?_⟩
    rw [map_add (connectedArrow G' eG' ev cB cB' hcB),
      (connectedArrow_eq_zero_iff G' eG' ev cB cB' hcB _).2 ⟨s, rfl⟩, add_zero]
    rfl

include heG heG' hev he hcB hz hbA in
/-- The base change map in the basis of powers of the last coordinate. -/
theorem baseChangeMap_single (i : ℕ)
    (x : ArrowsTo (functionEnd k A) (freeObject (differentialOperators k B)) G) :
    baseChangeMap e (functionEnd k A) (shiftEnd (functionEnd k A') 1)
        (connectingArrow c c' hc eu) (map_functionEnd_connectingArrow c c' hc eu heu)
        (freeObject (differentialOperators k B)) (bA i ⊗ₜ x) =
      connectedArrow G' eG' ev cB cB' hcB
        (mulBefore (c'.coord (.inr ()) ^ i) (c.projectionOperator c' B' (arrowEquiv G eG x))) := by
  rw [baseChangeMap_tmul, hbA,
    pushValue_connectingArrow c c' hc G eG heG G' eG' heG' e eu ev heu hev he cB cB' hcB hz]
  exact connectedArrow_comp_map G' eG' heG' ev cB cB' hcB _ _

include heG heG' hev he hcB hz hbA hbB in
/-- **The base change map is bijective at the free module.** -/
theorem bijective_baseChangeMap_projection :
    Function.Bijective (baseChangeMap e (functionEnd k A) (shiftEnd (functionEnd k A') 1)
      (connectingArrow c c' hc eu) (map_functionEnd_connectingArrow c c' hc eu heu)
      (freeObject (differentialOperators k B))) := by
  classical
  have hL := bijective_connectedArrow_projectionSum c c' hc G' eG' ev cB cB' hcB hz bB hbB
    (arrowEquiv G eG)
  let E : (ℕ →₀ ArrowsTo (functionEnd k A) (freeObject (differentialOperators k B)) G) →+
      A' ⊗[A] ArrowsTo (functionEnd k A) (freeObject (differentialOperators k B)) G :=
    (TensorProduct.equivFinsuppOfBasisLeft bA).symm.toAddEquiv.toAddMonoidHom
  have key : (baseChangeMap e (functionEnd k A) (shiftEnd (functionEnd k A') 1)
      (connectingArrow c c' hc eu) (map_functionEnd_connectingArrow c c' hc eu heu) _).comp E =
        (connectedArrow G' eG' ev cB cB' hcB).comp ((c.projectionSum c').comp
          (Finsupp.mapRange.addMonoidHom (arrowEquiv G eG).toAddMonoidHom)) :=
    Finsupp.addHom_ext fun i x => by
      have h₁ : E (Finsupp.single i x) = bA i ⊗ₜ x :=
        (TensorProduct.equivFinsuppOfBasisLeft_symm_apply bA _).trans
          (Finsupp.sum_single_index (tmul_zero _ _))
      rw [AddMonoidHom.comp_apply, h₁,
        baseChangeMap_single c c' hc G eG heG G' eG' heG' e eu ev heu hev he cB cB' hcB hz bA hbA]
      refine congrArg (connectedArrow G' eG' ev cB cB' hcB) ?_
      refine Eq.symm ((congrArg (c.projectionSum c')
        (Finsupp.mapRange_single (hf := map_zero (arrowEquiv G eG).toAddMonoidHom))).trans ?_)
      exact Finsupp.liftAddHom_apply_single _ i _
  rw [← key] at hL
  exact (Function.Bijective.of_comp_iff _
    (TensorProduct.equivFinsuppOfBasisLeft bA).symm.bijective).1 hL

variable [G.CommShift ℤ] [uA.CommShift ℤ] [vB.CommShift ℤ]

include eG eG' ev hcB hz hbB in
/-- The free module and its translates are where the base change maps are bijective. -/
theorem baseChangeBijective_projection (m : ℤ) (e₀ : G ⋙ vB ≅ uA ⋙ G')
    (hkey : vB.map ((G.commShiftIso m).inv.app (freeObject (differentialOperators k A))) ≫
        e.hom.app ((freeObject (differentialOperators k A))⟦m⟧) =
      (vB.commShiftIso m).hom.app _ ≫ (shiftFunctor _ m).map (e₀.hom.app _) ≫
        (G'.commShiftIso m).inv.app _ ≫ G'.map ((uA.commShiftIso m).inv.app _))
    (hfree : Function.Bijective (baseChangeMap e₀ (functionEnd k A)
      (shiftEnd (functionEnd k A') 1) (connectingArrow c c' hc eu)
      (map_functionEnd_connectingArrow c c' hc eu heu) (freeObject (differentialOperators k B)))) :
    baseChangeBijective e (shiftEnd (functionEnd k A) m)
      (shiftEnd (shiftEnd (functionEnd k A') 1) m) (shiftArrow (connectingArrow c c' hc eu) m)
      (map_shiftEnd _ _ _ (map_functionEnd_connectingArrow c c' hc eu heu) m)
      (freeObject (differentialOperators k B)) := fun l => by
  by_cases h : l = m
  · subst h
    exact bijective_baseChangeMap_shift e _ _ _ _ e₀ l hkey hfree
  · have h₁ : ∀ x : ArrowsTo (shiftEnd (functionEnd k A) m)
        ((freeObject (differentialOperators k B))⟦l⟧) G, x = 0 := fun x =>
      (cancel_mono ((G.commShiftIso m).app (freeObject (differentialOperators k A)) ≪≫
        (shiftFunctor _ m).mapIso eG).hom).1
        ((free_shift_hom_single_eq_zero h _).trans zero_comp.symm)
    have hd : ∀ t : transferOperators k A' B',
        CoordinateSystem.lastDeriv cB' • t = 0 → t = 0 := fun t ht =>
      (c.eq_zero_of_projectionSum_add c' hc cB cB' hcB hz bB hbB 0 t
        (by rw [map_zero, zero_add, ht])).2
    have h₂ : ∀ y : vB.obj ((freeObject (differentialOperators k B))⟦l⟧) ⟶
        G'.obj (((freeObject (differentialOperators k A'))⟦(1 : ℤ)⟧)⟦m⟧), y = 0 := fun y => by
      rw [← cancel_epi ((vB.commShiftIso l).app (freeObject (differentialOperators k B)) ≪≫
        (shiftFunctor _ l).mapIso ev).inv, comp_zero,
        ← cancel_mono ((G'.commShiftIso m).app
            ((freeObject (differentialOperators k A'))⟦(1 : ℤ)⟧) ≪≫
          (shiftFunctor _ m).mapIso ((G'.commShiftIso (1 : ℤ)).app _ ≪≫
            (shiftFunctor _ (1 : ℤ)).mapIso eG') ≪≫
          ((shiftFunctorAdd _ (1 : ℤ) m).app _).symm).hom, zero_comp]
      exact presented_shift_hom_eq_zero (cB.shortExact_projectionSequence cB' hcB)
        (ModuleCat.of (differentialOperators k B') (transferOperators k A' B')) hd
        (by omega) _
    have : Subsingleton (ArrowsTo (shiftEnd (functionEnd k A) m)
        ((freeObject (differentialOperators k B))⟦l⟧) G) :=
      ⟨fun x y => (h₁ x).trans (h₁ y).symm⟩
    exact ⟨fun p q _ => Subsingleton.elim p q, fun y => ⟨0, (map_zero _).trans (h₂ y).symm⟩⟩

include hc in
omit [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A))] in
/-- The transfer module of a projection is built from the free module. -/
theorem prop_transferObject_of_free
    (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k A'))))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] (h : P (freeObject _)) :
    P (transferObject k A A') :=
  P.ext_of_isTriangulatedClosed₃ (c.shortExact_projectionSequence c' hc).singleTriangle
    (c.shortExact_projectionSequence c' hc).singleTriangle_distinguished h h

variable [uA.IsTriangulated] [vB.IsTriangulated]
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G']

include hc eG eG' ev heu hcB hz hbA hbB in
/-- **Shriek images commute with projections.** The square carries a universal arrow out of an
object built from the free module, to one built from the free module, to a universal arrow,
when all squares have bijective base change maps at the free module. -/
theorem isUniversalArrowTo_map_of_projection
    {X : DerivedCategory (ModuleCat.{u} (differentialOperators k B))}
    {S : DerivedCategory (ModuleCat.{u} (differentialOperators k A))} {η : X ⟶ G.obj S}
    (hη : G.IsUniversalArrowTo η)
    (hfree : ∀ e₀ : G ⋙ vB ≅ uA ⋙ G', Function.Bijective (baseChangeMap e₀ (functionEnd k A)
      (shiftEnd (functionEnd k A') 1) (connectingArrow c c' hc eu)
      (map_functionEnd_connectingArrow c c' hc eu heu) (freeObject (differentialOperators k B))))
    (hX : ∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k B))))
      [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts],
        P (freeObject _) → P X)
    (hS : ∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k A))))
      [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts],
        P (freeObject _) → P S) :
    G'.IsUniversalArrowTo (vB.map η ≫ e.hom.app S) := by
  have : Module.Flat A A' := .of_linearEquiv bA.repr
  -- at the translates of the free module
  have hone : ∀ m : ℤ, Function.Bijective fun φ : uA.obj S ⟶
      ((freeObject (differentialOperators k A'))⟦(1 : ℤ)⟧)⟦m⟧ =>
        (vB.map η ≫ e.hom.app S) ≫ G'.map φ := fun m => by
    obtain ⟨e₀, he₀⟩ := exists_shiftSquare e m
    have h₁ := hX _ (baseChangeBijective_projection c c' hc G eG G' eG' e eu ev heu cB cB'
      hcB hz bB hbB m e₀ (he₀ _) (hfree e₀)) 0
    have h₂ := hS _ (baseChangeBijective_projection (B := A) (B' := A') c c' hc
      (𝟭 _) (identityTransferIso k A) (𝟭 _) (identityTransferIso k A')
      (uA := uA) (vB := uA) (identitySquare uA) eu eu heu c c' hc (by simp) bA (by simpa using hbA)
      m (identitySquare uA) (shiftSquare_of_commShift _ m _)
      (bijective_baseChangeMap_projection (B := A) (B' := A') c c' hc
        (𝟭 _) (identityTransferIso k A) map_rightScalar_comp_identityTransferIso
        (𝟭 _) (identityTransferIso k A') map_rightScalar_comp_identityTransferIso
        (uA := uA) (vB := uA) (identitySquare uA) eu eu heu (fun a => heu _)
        (by simp [unitArrow_identityTransferIso, identitySquare])
        c c' hc (by simp) bA hbA bA (by simpa using hbA))) 0
    exact bijective_comp_map e _ _ _ _ η (hη _)
      (bijective_of_retract _ _ _ _ _
        (Retract.ofIso ((shiftFunctorZero _ ℤ).app X).symm) h₁)
      (bijective_of_retract _ _ _ _ _
        (Retract.ofIso ((shiftFunctorZero _ ℤ).app S).symm) h₂)
  exact isUniversalArrowTo_of_bijective_free G' hX hS
    (ObjectProperty.prop_of_iso _ ev.symm
      (prop_transferObject_of_free cB cB' hcB _ factorsFiniteSums_free))
    (ObjectProperty.prop_of_iso _ eu.symm
      (prop_transferObject_of_free c c' hc _ factorsFiniteSums_free))
    _ fun m => Functor.bijective_comp_map_of_iso
      ((shiftFunctorAdd' _ (1 : ℤ) (m - 1) m (by omega)).app _).symm (hone (m - 1))

omit [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B'] in
include hc eu in
/-- Inverse image along a projection preserves being built from the free module. -/
theorem prop_map_of_projection
    {S : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    (hS : ∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k A))))
      [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts],
        P (freeObject _) → P S)
    (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k A'))))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts]
    (h : P (freeObject _)) : P (uA.obj S) :=
  have : (P.inverseImage uA).IsStableUnderRetracts :=
    ⟨fun r hY => P.prop_of_retract (r.map uA) hY⟩
  hS (P.inverseImage uA) (P.prop_of_iso eu.symm (prop_transferObject_of_free c c' hc P h))

end DerivedGeometry

end
