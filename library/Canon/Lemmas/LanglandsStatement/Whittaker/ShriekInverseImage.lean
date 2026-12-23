import Canon.Lemmas.Algebra.Homology.DerivedCategory.ArrowGeneration
import Canon.Lemmas.LanglandsStatement.Whittaker.ShriekSquare

/-!
# Base change of shriek images for inverse images

Let all four functors of a square have on free modules the values of inverse image, with the
action of all operators below. Inverse image is right exact, so the generation asked by the base
change theorems holds, and along an étale change of coordinates the transfer module is free of
rank one. So any square of inverse images carries the shriek image to the shriek image.

## Main results

* `DerivedGeometry.CoordinateSystem.etaleUnitIso`: the étale transfer module is free.
* `DerivedGeometry.mem_closure_pushedGenerators`: generation.
* `DerivedGeometry.isUniversalArrowTo_map_inverseImage_of_etale`: the étale case.
* `DerivedGeometry.isUniversalArrowTo_map_inverseImage_of_projection`: projections.
-/

noncomputable section

open CategoryTheory Category Limits Triangulated Pretriangulated MulOpposite DerivedCategory

universe u

namespace DerivedGeometry

variable {k A A' : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A] [CommRing A']
  [Algebra k A'] [Algebra A A'] [IsScalarTower k A A']

namespace CoordinateSystem

variable {n : ℕ} (c : CoordinateSystem k A (Fin n)) (c' : CoordinateSystem k A' (Fin n))
  (hc : ∀ i, c'.coord i = algebraMap A A' (c.coord i))

include c c' hc in
/-- The operators of an étale algebra are the transfer module, through the unit. -/
theorem bijective_toSpanSingleton_transferUnit :
    Function.Bijective (LinearMap.toSpanSingleton (differentialOperators k A')
      (transferOperators k A A') (transferUnit k A A')) := by
  refine ⟨fun P Q h => ?_, fun t => ?_⟩
  · have h' : (⟨P.1, P.2⟩ : transferOperators k A' A') = ⟨Q.1, Q.2⟩ :=
      c.transferOperators_ext c' hc fun a => congrArg (fun s : transferOperators k A A' => s.1 a) h
    exact Subtype.ext (congrArg (fun s : transferOperators k A' A' => s.1) h')
  · obtain ⟨p, rfl⟩ := (c.transferEquiv A').surjective t
    refine ⟨⟨c'.operator p, c'.mem_differentialOperators_iff.2 ⟨p, rfl⟩⟩,
      Subtype.ext (LinearMap.ext fun a => ?_)⟩
    refine Eq.trans ?_ (c.transferOperator_algebraMap_of_coord c' hc p a)
    show c'.operator p (algebraMap A A' a) = c'.transferOperator A' p (algebraMap A A' a)
    induction p using MvPolynomial.induction_on' with
    | monomial m x => simp [transferOperator_monomial]
    | add p q hp hq => simp [hp, hq]

variable [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A'))]

/-- Along an étale change of coordinates the transfer module is free. -/
def etaleUnitIso : freeObject (differentialOperators k A') ≅ transferObject k A A' :=
  (singleFunctor _ 0).mapIso (LinearEquiv.toModuleIso
    (LinearEquiv.ofBijective _ (c.bijective_toSpanSingleton_transferUnit c' hc)))

theorem etaleUnitIso_hom : (c.etaleUnitIso c' hc).hom = freeArrow
    (ModuleCat.of (differentialOperators k A') (transferOperators k A A'))
    (transferUnit k A A') :=
  rfl

/-- An operator passes the unit to its extension. -/
theorem map_transferAction_comp_etaleUnitIso_inv (r : differentialOperators k A)
    (P : differentialOperators k A')
    (hP : ∀ a, P.1 (algebraMap A A' a) = algebraMap A A' (r.1 a)) :
    (singleFunctor _ 0).map (DifferentialFrame.transferAction (differentialOperators k A')
        (transferOperators k A A') (op r)) ≫ (c.etaleUnitIso c' hc).inv =
      (c.etaleUnitIso c' hc).inv ≫
        (singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op P)) := by
  rw [Iso.comp_inv_eq, assoc, Iso.eq_inv_comp, etaleUnitIso_hom, map_rightScalar_comp_freeArrow]
  exact (freeArrow_comp_map _ _).trans
    (congrArg _ (Subtype.ext (LinearMap.ext fun a => (hP a).symm)))

end CoordinateSystem

variable {B B' : Type u} [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  [CommRing B'] [Algebra k B'] [Algebra A' B'] [IsScalarTower k A' B'] [Algebra B B']
  [IsScalarTower k B B']
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A'))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B'))]
  (G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k B))) [G.Additive]
  (eG : G.obj (freeObject (differentialOperators k A)) ≅ transferObject k A B)
  (heG : ∀ r : differentialOperators k A,
    G.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))) ≫ eG.hom =
      eG.hom ≫ (singleFunctor _ 0).map
        (DifferentialFrame.transferAction (differentialOperators k B) (transferOperators k A B)
          (op r)))
  {vB : DerivedCategory (ModuleCat.{u} (differentialOperators k B)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k B'))}
  [vB.CommShift ℤ] [vB.IsTriangulated] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) vB]
  (ev : vB.obj (freeObject (differentialOperators k B)) ≅ transferObject k B B')
  (hev : ∀ r : differentialOperators k B,
    vB.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))) ≫ ev.hom =
      ev.hom ≫ (singleFunctor _ 0).map
        (DifferentialFrame.transferAction (differentialOperators k B') (transferOperators k B B')
          (op r)))
  {n d : ℕ} (c : CoordinateSystem k A (Fin n)) (cB : CoordinateSystem k B (Fin d))

variable (k B B') in
/-- The unit of the transfer module below, as an arrow to the pushed free module. -/
abbrev pushedUnit : freeObject (differentialOperators k B') ⟶
    vB.obj (freeObject (differentialOperators k B)) :=
  freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k B B'))
    (transferUnit k B B') ≫ ev.inv

omit [CharZero k] [vB.CommShift ℤ] [vB.IsTriangulated]
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) vB] in
include hev in
/-- Functions below move past the unit. -/
theorem pushedUnit_comp_map_mulOperator (b : B) :
    pushedUnit k B B' ev ≫ vB.map ((singleFunctor _ 0).map
        (FilteredAlgebra.rightScalar (op (mulOperator (k := k) b)))) =
      (singleFunctor _ 0).map (FilteredAlgebra.rightScalar
        (op (mulOperator (k := k) (algebraMap B B' b)))) ≫ pushedUnit k B B' ev := by
  rw [← cancel_mono ev.hom]
  simp only [pushedUnit, assoc, hev, Iso.inv_hom_id, comp_id, Iso.inv_hom_id_assoc]
  rw [freeArrow_comp_map, map_rightScalar_comp_freeArrow]
  exact congrArg _ (Subtype.ext (LinearMap.ext fun x => map_mul (algebraMap B B') b x))

omit [G.Additive] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) vB] in
include heG hev c in
/-- The images of the arrows to the value of `G` on the free module. -/
theorem mem_closure_pushedUnit_comp_map (b : B')
    (x : freeObject (differentialOperators k B) ⟶
      G.obj (freeObject (differentialOperators k A))) :
    (singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op (mulOperator (k := k) b))) ≫
        pushedUnit k B B' ev ≫ vB.map x ∈
      AddSubgroup.closure (Set.range fun p : B' × differentialOperators k A =>
        (singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op (mulOperator (k := k) p.1))) ≫
          pushedUnit k B B' ev ≫ vB.map (unitArrow G eG ≫
            G.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op p.2))))) := by
  obtain ⟨t, ht⟩ := (freeArrow
    (ModuleCat.of (differentialOperators k B) (transferOperators k A B))).surjective (x ≫ eG.hom)
  obtain rfl : x = freeArrow
      (ModuleCat.of (differentialOperators k B) (transferOperators k A B)) t ≫ eG.inv := by
    rw [ht, assoc, Iso.hom_inv_id, comp_id]
  clear ht
  obtain ⟨p, rfl⟩ := (c.transferEquiv B).surjective t
  induction p using MvPolynomial.induction_on' with
  | monomial m b₀ =>
    let P : differentialOperators k A :=
      ⟨c.derivMonomial m, m.degree, c.isDifferentialOperatorLE_derivMonomial m⟩
    rw [show c.transferEquiv B (MvPolynomial.monomial m b₀) =
        op P • (b₀ • transferUnit k A B) from
      Subtype.ext (c.transferOperator_monomial B m b₀)]
    refine AddSubgroup.subset_closure ⟨⟨b * algebraMap B B' b₀, P⟩, ?_⟩
    have hgen := generator_comp_hom G eG heG b₀ P
    rw [← Iso.eq_comp_inv] at hgen
    have hb := pushedUnit_comp_map_mulOperator ev hev b₀
    simp only [pushedUnit, assoc] at hb ⊢
    rw [← hgen]
    simp only [vB.map_comp]
    rw [reassoc_of% hb, ← Functor.map_comp_assoc]
    refine congrArg (fun f => (singleFunctor _ 0).map f ≫ _) (ModuleCat.hom_ext
      (LinearMap.ext fun (Q : differentialOperators k B') => ?_))
    show Q * mulOperator (k := k) (b * algebraMap B B' b₀) =
      Q * mulOperator (k := k) b * mulOperator (k := k) (algebraMap B B' b₀)
    rw [map_mul, mul_assoc]
  | add p q hp hq =>
    rw [map_add, map_add, Preadditive.add_comp, vB.map_add, Preadditive.comp_add,
      Preadditive.comp_add]
    exact add_mem hp hq

omit [vB.CommShift ℤ] [vB.IsTriangulated]
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) vB] in
include hev cB in
/-- The arrows to the pushed free module. -/
theorem mem_closure_pushedUnit
    (z : freeObject (differentialOperators k B') ⟶
      vB.obj (freeObject (differentialOperators k B))) :
    z ∈ AddSubgroup.closure (Set.range fun p : B' × differentialOperators k B =>
      (singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op (mulOperator (k := k) p.1))) ≫
        pushedUnit k B B' ev ≫
          vB.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op p.2)))) := by
  obtain ⟨t, ht⟩ := (freeArrow
    (ModuleCat.of (differentialOperators k B') (transferOperators k B B'))).surjective
      (z ≫ ev.hom)
  obtain rfl : z = freeArrow
      (ModuleCat.of (differentialOperators k B') (transferOperators k B B')) t ≫ ev.inv := by
    rw [ht, assoc, Iso.hom_inv_id, comp_id]
  clear ht
  obtain ⟨p, rfl⟩ := (cB.transferEquiv B').surjective t
  induction p using MvPolynomial.induction_on' with
  | monomial m b =>
    let P : differentialOperators k B :=
      ⟨cB.derivMonomial m, m.degree, cB.isDifferentialOperatorLE_derivMonomial m⟩
    refine AddSubgroup.subset_closure ⟨⟨b, P⟩, ?_⟩
    rw [← cancel_mono ev.hom]
    simp only [pushedUnit, assoc, hev, Iso.inv_hom_id, comp_id, Iso.inv_hom_id_assoc]
    rw [freeArrow_comp_map, map_rightScalar_comp_freeArrow]
    exact congrArg _ (Subtype.ext (cB.transferOperator_monomial B' m b).symm)
  | add p q hp hq =>
    rw [map_add, map_add, Preadditive.add_comp]
    exact add_mem hp hq

omit [G.Additive] in
include heG hev c cB in
/-- **Generation**: the arrows to the pushed value of `G` on the free module are sums of
functions times images of operators. -/
theorem mem_closure_pushedGenerators
    (y : freeObject (differentialOperators k B') ⟶
      vB.obj (G.obj (freeObject (differentialOperators k A)))) :
    y ∈ AddSubgroup.closure (Set.range fun p : B' × differentialOperators k A =>
      (singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op (mulOperator (k := k) p.1))) ≫
        pushedUnit k B B' ev ≫ vB.map (unitArrow G eG ≫
          G.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op p.2))))) := by
  let T := ModuleCat.of (differentialOperators k B) (transferOperators k A B)
  have hright := mem_closure_comp_map vB (P := freeObject (differentialOperators k B'))
    factorsFiniteSums_free (fun {j} hj f => by
      rw [← cancel_mono ((shiftFunctor _ j).map ev.hom), zero_comp,
        ← cancel_epi ((shiftFunctorZero _ ℤ).app (freeObject (differentialOperators k B'))).hom,
        comp_zero]
      exact free_shift_hom_single_eq_zero (by omega) _) T (y ≫ vB.map eG.hom)
  have hy : y = (y ≫ vB.map eG.hom) ≫ vB.map eG.inv := by
    rw [assoc, ← vB.map_comp, Iso.hom_inv_id, vB.map_id, comp_id]
  rw [hy]
  clear hy
  generalize y ≫ vB.map eG.hom = y' at hright ⊢
  induction hright using AddSubgroup.closure_induction with
  | mem y' hy' =>
    obtain ⟨⟨z, t⟩, rfl⟩ := hy'
    rw [assoc, ← vB.map_comp]
    induction mem_closure_pushedUnit ev hev cB z using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨⟨b, Q⟩, rfl⟩ := hz
      simp only [assoc, ← vB.map_comp]
      simpa only [pushedUnit, assoc] using mem_closure_pushedUnit_comp_map G eG heG ev hev c b
        ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op Q)) ≫ freeArrow T t ≫ eG.inv)
    | zero => rw [zero_comp]; exact zero_mem _
    | add z z' _ _ h h' => rw [Preadditive.add_comp]; exact add_mem h h'
    | neg z _ h => rw [Preadditive.neg_comp]; exact neg_mem h
  | zero => rw [zero_comp]; exact zero_mem _
  | add z z' _ _ h h' => rw [Preadditive.add_comp]; exact add_mem h h'
  | neg z _ h => rw [Preadditive.neg_comp]; exact neg_mem h

variable [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B']
  (G' : DerivedCategory (ModuleCat.{u} (differentialOperators k A')) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k B')))
  (eG' : G'.obj (freeObject (differentialOperators k A')) ≅ transferObject k A' B')
  (heG' : ∀ r : differentialOperators k A',
    G'.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))) ≫ eG'.hom =
      eG'.hom ≫ (singleFunctor _ 0).map
        (DifferentialFrame.transferAction (differentialOperators k B') (transferOperators k A' B')
          (op r)))
  {uA : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k A'))}
  (e : G ⋙ vB ≅ uA ⋙ G')
  (eu : uA.obj (freeObject (differentialOperators k A)) ≅ transferObject k A A')
  (heu : ∀ r : differentialOperators k A,
    uA.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))) ≫ eu.hom =
      eu.hom ≫ (singleFunctor _ 0).map
        (DifferentialFrame.transferAction (differentialOperators k A') (transferOperators k A A')
          (op r)))
  [G.CommShift ℤ] [G'.CommShift ℤ] [G'.IsTriangulated] [uA.CommShift ℤ] [uA.IsTriangulated]
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G']
  {X : DerivedCategory (ModuleCat.{u} (differentialOperators k B))}
  {S : DerivedCategory (ModuleCat.{u} (differentialOperators k A))} {η : X ⟶ G.obj S}
  (hη : G.IsUniversalArrowTo η)
  (hX : ∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k B))))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts],
      P (freeObject _) → P X)
  (hS : ∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k A))))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts],
      P (freeObject _) → P S)

include heG heG' heu hev c cB hη hX hS in
/-- **Inverse images along an étale change of coordinates keep shriek images.** -/
theorem isUniversalArrowTo_map_inverseImage_of_etale [Module.Flat A A']
    [Algebra.IsPushout A A' B B'] [IsScalarTower k A B'] (c' : CoordinateSystem k A' (Fin n))
    (hc : ∀ i, c'.coord i = algebraMap A A' (c.coord i)) (cB' : CoordinateSystem k B' (Fin d))
    (hcB : ∀ i, cB'.coord i = algebraMap B B' (cB.coord i)) :
    G'.IsUniversalArrowTo (vB.map η ≫ e.hom.app S) := by
  refine isUniversalArrowTo_map_of_etale_of_generates G eG heG G' eG' heG' e
    (eu ≪≫ (c.etaleUnitIso c' hc).symm) (ev ≪≫ (cB.etaleUnitIso cB' hcB).symm)
    (fun r P hP => ?_) (fun b => ?_) c c' hc (fun y => ?_) hη hX hS
  · rw [Iso.trans_hom, Iso.symm_hom, reassoc_of% (heu r), assoc,
      c.map_transferAction_comp_etaleUnitIso_inv c' hc r P hP]
  · rw [Iso.trans_hom, Iso.symm_hom, reassoc_of% (hev (mulOperator (k := k) b)), assoc,
      cB.map_transferAction_comp_etaleUnitIso_inv cB' hcB _
        (mulOperator (k := k) (algebraMap B B' b)) fun x => (map_mul _ b x).symm]
  · simpa only [pushedUnit, Iso.trans_inv, Iso.symm_inv, CoordinateSystem.etaleUnitIso_hom,
      assoc] using
      mem_closure_pushedGenerators G eG heG ev hev c cB y

include heG heG' heu hev c cB hη hX hS in
/-- **Inverse images along projections keep shriek images.** -/
theorem isUniversalArrowTo_map_inverseImage_of_projection
    (c' : CoordinateSystem k A' (Fin n ⊕ Unit))
    (hc : ∀ i, c'.coord (.inl i) = algebraMap A A' (c.coord i))
    (cB' : CoordinateSystem k B' (Fin d ⊕ Unit))
    (hcB : ∀ i, cB'.coord (.inl i) = algebraMap B B' (cB.coord i))
    (hz : cB'.coord (.inr ()) = algebraMap A' B' (c'.coord (.inr ())))
    (bA : Module.Basis ℕ A A') (hbA : ∀ i, bA i = c'.coord (.inr ()) ^ i)
    (bB : Module.Basis ℕ B B') (hbB : ∀ i, bB i = algebraMap A' B' (c'.coord (.inr ()) ^ i)) :
    G'.IsUniversalArrowTo (vB.map η ≫ e.hom.app S) :=
  isUniversalArrowTo_map_of_projection_of_generates G eG heG G' eG' heG' e eu ev heu
    (fun b => hev (mulOperator (k := k) b)) c c' hc cB cB' hcB hz
    (fun y => by
      simpa only [pushedUnit, assoc] using mem_closure_pushedGenerators G eG heG ev hev c cB y)
    bA hbA bB hbB hη hX hS

end DerivedGeometry

end
