import Canon.Lemmas.LanglandsStatement.Whittaker.ShriekProjection

/-!
# Base change of shriek images in any square of inverse images

Base change is proved at the free module for squares of the four functors that send units to
units. Any square can be normalised: its value on units commutes with the functions below, so it
is the unit times a function `c`; `c` is invertible as soon as the pushed value of `G` on the free
module is generated over functions by the images of the operators, as it is for inverse image,
which is right exact; and multiplication by `c` is absorbed in the comparison of free modules.

## Main results

* `DerivedGeometry.isUniversalArrowTo_map_of_etale_of_generates`: the étale case.
* `DerivedGeometry.isUniversalArrowTo_map_of_projection_of_generates`: projections.
-/

noncomputable section

open CategoryTheory Category Limits Triangulated Pretriangulated MulOpposite

universe u

namespace DerivedGeometry

open DerivedCategory

variable {k A B A' B' : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] [Algebra A B] [IsScalarTower k A B] [CommRing A'] [Algebra k A'] [Algebra A A']
  [IsScalarTower k A A'] [CommRing B'] [Algebra k B'] [Algebra A' B'] [IsScalarTower k A' B']
  [Algebra B B'] [IsScalarTower k B B'] [Algebra A B'] [IsScalarTower A A' B']
  [IsScalarTower A B B']
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A'))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B'))]
  (G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k B)))
  (eG : G.obj (freeObject (differentialOperators k A)) ≅ transferObject k A B)
  (heG : ∀ r : differentialOperators k A,
    G.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))) ≫ eG.hom =
      eG.hom ≫ (singleFunctor _ 0).map
        (DifferentialFrame.transferAction (differentialOperators k B) (transferOperators k A B)
          (op r)))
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
  {vB : DerivedCategory (ModuleCat.{u} (differentialOperators k B)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k B'))}
  (e : G ⋙ vB ≅ uA ⋙ G')

omit [CharZero k] [Algebra A A'] [IsScalarTower k A A'] [Algebra A' B'] [IsScalarTower k A' B']
  [Algebra B B'] [IsScalarTower k B B'] [Algebra A B'] [IsScalarTower A A' B']
  [IsScalarTower A B B'] [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A'))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B'))] in
include heG in
/-- Functions below pass the unit. -/
theorem unitArrow_comp_map_mulOperator (a : A) :
    unitArrow G eG ≫ G.map ((singleFunctor _ 0).map
        (FilteredAlgebra.rightScalar (op (mulOperator (k := k) a)))) =
      (singleFunctor _ 0).map
          (FilteredAlgebra.rightScalar (op (mulOperator (k := k) (algebraMap A B a)))) ≫
        unitArrow G eG := by
  rw [← cancel_mono eG.hom]
  simp only [unitArrow, assoc, heG, Iso.inv_hom_id, comp_id, Iso.inv_hom_id_assoc]
  rw [freeArrow_comp_map, map_rightScalar_comp_freeArrow]
  exact congrArg _ (Subtype.ext (LinearMap.ext fun x => map_mul (algebraMap A B) a x))

section Etale

variable (eu : uA.obj (freeObject (differentialOperators k A)) ≅
    freeObject (differentialOperators k A'))
  (ev : vB.obj (freeObject (differentialOperators k B)) ≅
    freeObject (differentialOperators k B'))
  (heu : ∀ (r : differentialOperators k A) (P : differentialOperators k A'),
    (∀ a, P.1 (algebraMap A A' a) = algebraMap A A' (r.1 a)) →
    uA.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))) ≫ eu.hom =
      eu.hom ≫ (singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op P)))
  (hev : ∀ b : B,
    vB.map ((singleFunctor _ 0).map
        (FilteredAlgebra.rightScalar (op (mulOperator (k := k) b)))) ≫ ev.hom =
      ev.hom ≫ (singleFunctor _ 0).map
        (FilteredAlgebra.rightScalar (op (mulOperator (k := k) (algebraMap B B' b)))))
  {n : ℕ} (c : CoordinateSystem k A (Fin n)) (c' : CoordinateSystem k A' (Fin n))
  (hc : ∀ i, c'.coord i = algebraMap A A' (c.coord i))
  (hgen : ∀ y : freeObject (differentialOperators k B') ⟶
      vB.obj (G.obj (freeObject (differentialOperators k A))),
    y ∈ AddSubgroup.closure (Set.range fun p : B' × differentialOperators k A =>
      (singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op (mulOperator (k := k) p.1))) ≫
        ev.inv ≫ vB.map (unitArrow G eG ≫
          G.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op p.2))))))

include heG heG' heu hev hc in
omit [CharZero k] [IsScalarTower k A A'] [IsScalarTower k B B'] in
/-- A square sends units to a function times units. -/
theorem exists_map_unitArrow_eq_smul :
    ∃ f : B', (ev.inv ≫ vB.map (unitArrow G eG) ≫ e.hom.app _ ≫ G'.map eu.hom) ≫ eG'.hom =
      freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k A' B'))
        (f • transferUnit k A' B') := by
  obtain ⟨t, ht⟩ := (freeArrow
    (ModuleCat.of (differentialOperators k B') (transferOperators k A' B'))).surjective
      ((ev.inv ≫ vB.map (unitArrow G eG) ≫ e.hom.app _ ≫ G'.map eu.hom) ≫ eG'.hom)
  have hcomm : ∀ a : A, mulBefore (algebraMap A A' a) t =
      mulOperator (k := k) (algebraMap B B' (algebraMap A B a)) • t := fun a => by
    refine (freeArrow
      (ModuleCat.of (differentialOperators k B') (transferOperators k A' B'))).injective ?_
    rw [← map_rightScalar_comp_freeArrow, ht,
      show mulBefore (algebraMap A A' a) t = (DifferentialFrame.transferAction
        (differentialOperators k B') (transferOperators k A' B')
          (op (mulOperator (k := k) (algebraMap A A' a)))).hom t from rfl,
      ← freeArrow_comp_map, ht]
    have hnat : vB.map (G.map ((singleFunctor _ 0).map
          (FilteredAlgebra.rightScalar (op (mulOperator (k := k) a))))) ≫ e.hom.app _ =
        e.hom.app _ ≫ G'.map (uA.map ((singleFunctor _ 0).map
          (FilteredAlgebra.rightScalar (op (mulOperator (k := k) a))))) :=
      e.hom.naturality _
    have hb : (singleFunctor _ 0).map (FilteredAlgebra.rightScalar
          (op (mulOperator (k := k) (algebraMap B B' (algebraMap A B a))))) ≫ ev.inv =
        ev.inv ≫ vB.map ((singleFunctor _ 0).map
          (FilteredAlgebra.rightScalar (op (mulOperator (k := k) (algebraMap A B a))))) := by
      rw [Iso.eq_inv_comp, ← assoc, ← hev, assoc, Iso.hom_inv_id, comp_id]
    simp only [assoc]
    rw [reassoc_of% hb, ← vB.map_comp_assoc,
      ← unitArrow_comp_map_mulOperator G eG heG, vB.map_comp_assoc, reassoc_of% hnat,
      ← G'.map_comp_assoc, heu _ (mulOperator (k := k) (algebraMap A A' a))
        (fun x => (map_mul _ a x).symm), G'.map_comp_assoc, heG']
  refine ⟨t.1 1, ht.symm.trans (congrArg _ (Subtype.ext (LinearMap.ext fun y => ?_)))⟩
  obtain ⟨l, hl⟩ := t.2
  refine c'.apply_eq_mul_algebraMap hl (fun i => LinearMap.ext fun x => ?_) y
  have h := congrArg (fun s : transferOperators k A' B' => s.1 x) (hcomm (c.coord i))
  rw [scalarCommutator_apply, LinearMap.zero_apply, sub_eq_zero, smul_eq_mul, Algebra.smul_def,
    hc, ← IsScalarTower.algebraMap_apply A A' B']
  rw [IsScalarTower.algebraMap_apply A B B']
  exact h

include heG' heu hc hgen in
omit [Algebra B B'] [IsScalarTower k B B'] [Algebra A B'] [IsScalarTower A A' B']
  [IsScalarTower A B B'] in
/-- That function is invertible. -/
theorem isUnit_of_map_unitArrow_eq_smul {f : B'}
    (hf : (ev.inv ≫ vB.map (unitArrow G eG) ≫ e.hom.app _ ≫ G'.map eu.hom) ≫ eG'.hom =
      freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k A' B'))
        (f • transferUnit k A' B')) : IsUnit f := by
  classical
  let v := (freeArrow
    (ModuleCat.of (differentialOperators k B') (transferOperators k A' B'))).symm
  let val : (freeObject (differentialOperators k B') ⟶
      vB.obj (G.obj (freeObject (differentialOperators k A)))) → B' := fun y =>
    (v ((y ≫ e.hom.app _ ≫ G'.map eu.hom) ≫ eG'.hom)).1 1
  have hmem : ∀ y, val y ∈ Ideal.span ({f} : Set B') := fun y => by
    induction hgen y using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨⟨b, P⟩, rfl⟩ := hy
      obtain ⟨p, hp⟩ := c.mem_differentialOperators_iff.1 P.2
      have hlift : ∀ a, c'.operator (MvPolynomial.map (algebraMap A A') p) (algebraMap A A' a) =
          algebraMap A A' (P.1 a) := fun a => by
        rw [← hp]
        clear hp
        induction p using MvPolynomial.induction_on' with
        | monomial m x =>
          rw [MvPolynomial.map_monomial, CoordinateSystem.operator_monomial,
            CoordinateSystem.operator_monomial, LinearMap.smul_apply, LinearMap.smul_apply,
            smul_eq_mul, smul_eq_mul, map_mul, c.derivMonomial_algebraMap_of_coord c' hc]
        | add p q hp hq => simp [hp, hq]
      let P' : differentialOperators k A' :=
        ⟨_, c'.mem_differentialOperators_iff.2 ⟨MvPolynomial.map (algebraMap A A') p, rfl⟩⟩
      have hnat : vB.map (G.map ((singleFunctor _ 0).map
            (FilteredAlgebra.rightScalar (op P)))) ≫ e.hom.app _ = e.hom.app _ ≫
          G'.map (uA.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op P)))) :=
        e.hom.naturality _
      have hval : ((singleFunctor _ 0).map
            (FilteredAlgebra.rightScalar (op (mulOperator (k := k) b))) ≫
          ev.inv ≫ vB.map (unitArrow G eG ≫ G.map ((singleFunctor _ 0).map
            (FilteredAlgebra.rightScalar (op P))))) ≫ e.hom.app _ ≫ G'.map eu.hom ≫ eG'.hom =
          freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k A' B'))
            (mulOperator (k := k) b • (op P' • (f • transferUnit k A' B'))) := by
        rw [← map_rightScalar_comp_freeArrow]
        simp only [assoc, vB.map_comp]
        rw [reassoc_of% hnat, ← G'.map_comp_assoc, heu P P' hlift, G'.map_comp_assoc, heG']
        congr 1
        refine Eq.trans ?_ ((congrArg (· ≫ (singleFunctor _ 0).map
          (DifferentialFrame.transferAction (differentialOperators k B')
            (transferOperators k A' B') (op P'))) hf).trans (freeArrow_comp_map _ _))
        simp only [assoc]
      show (v _).1 1 ∈ _
      rw [show v _ = mulOperator (k := k) b • (op P' • (f • transferUnit k A' B')) from
        (freeArrow _).symm_apply_eq.2 (by simpa only [assoc] using hval)]
      refine Ideal.mem_span_singleton'.2 ⟨b * algebraMap A' B' (P'.1 1), ?_⟩
      show _ = b * (f * algebraMap A' B' (P'.1 1))
      ring
    | zero =>
      have : val 0 = 0 := by simp [val, v]
      rw [this]
      exact zero_mem _
    | add y z _ _ hy hz =>
      have : val (y + z) = val y + val z := by
        simp [val, v, Preadditive.add_comp]
      rw [this]
      exact add_mem hy hz
    | neg y _ hy =>
      have : val (-y) = -val y := by
        simp [val, v, Preadditive.neg_comp]
      rw [this]
      exact neg_mem hy
  have h1 : val (unitArrow G' eG' ≫ G'.map eu.inv ≫ e.inv.app _) = 1 := by
    show (v _).1 1 = 1
    rw [show v _ = transferUnit k A' B' from (freeArrow _).symm_apply_eq.2 (by
      simp [unitArrow])]
    exact map_one (algebraMap A' B')
  have h := hmem (unitArrow G' eG' ≫ G'.map eu.inv ≫ e.inv.app _)
  rw [h1] at h
  exact isUnit_of_dvd_one (Ideal.mem_span_singleton.1 h)

variable [Module.Flat A A'] [Algebra.IsPushout A A' B B'] [IsScalarTower k A B']
  [G.Additive] [vB.Additive] [G.CommShift ℤ] [G'.CommShift ℤ] [uA.CommShift ℤ] [vB.CommShift ℤ]
  [G'.IsTriangulated] [uA.IsTriangulated] [vB.IsTriangulated]
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G']

include heG heG' heu hev hc hgen in
/-- **Shriek images commute with étale base change**, in any square. -/
theorem isUniversalArrowTo_map_of_etale_of_generates
    {X : DerivedCategory (ModuleCat.{u} (differentialOperators k B))}
    {S : DerivedCategory (ModuleCat.{u} (differentialOperators k A))} {η : X ⟶ G.obj S}
    (hη : G.IsUniversalArrowTo η)
    (hX : ∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k B))))
      [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts],
        P (freeObject _) → P X)
    (hS : ∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k A))))
      [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts],
        P (freeObject _) → P S) :
    G'.IsUniversalArrowTo (vB.map η ≫ e.hom.app S) := by
  refine isUniversalArrowTo_map_of_etale G eG G' eG' e eu ev heu c c' hc hη (fun e₀ => ?_) hX hS
  obtain ⟨f, hf⟩ := exists_map_unitArrow_eq_smul G eG heG G' eG' heG' e₀ eu ev heu hev c c' hc
  obtain ⟨g, hg⟩ := (isUnit_of_map_unitArrow_eq_smul G eG G' eG' heG' e₀ eu ev heu c c' hc
    hgen hf).exists_right_inv
  have hmul : ∀ x y : B', x * y = 1 →
      FilteredAlgebra.rightScalar (op (mulOperator (k := k) x)) ≫
        FilteredAlgebra.rightScalar (op (mulOperator (k := k) y)) = 𝟙 _ := fun x y hxy =>
    ModuleCat.hom_ext (LinearMap.ext fun (P : differentialOperators k B') =>
      show P * mulOperator (k := k) x * mulOperator (k := k) y = P by
        rw [mul_assoc, ← map_mul, hxy, map_one, mul_one])
  let σ : freeObject (differentialOperators k B') ≅ freeObject (differentialOperators k B') :=
    (singleFunctor _ 0).mapIso ⟨_, _, hmul f g hg, hmul g f (mul_comm f g ▸ hg)⟩
  refine bijective_baseChangeMap_free G eG heG G' eG' heG' e₀ eu (ev ≪≫ σ) heu (fun b => ?_)
    ?_ c c' hc
  · rw [Iso.trans_hom, reassoc_of% (hev b), assoc]
    refine congrArg (ev.hom ≫ ·) ?_
    show (singleFunctor _ 0).map _ ≫ (singleFunctor _ 0).map _ =
      (singleFunctor _ 0).map _ ≫ (singleFunctor _ 0).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg _ (ModuleCat.hom_ext (LinearMap.ext fun (P : differentialOperators k B') => ?_))
    show P * mulOperator (k := k) (algebraMap B B' b) * mulOperator (k := k) f =
      P * mulOperator (k := k) f * mulOperator (k := k) (algebraMap B B' b)
    rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, mul_comm f]
  · rw [← cancel_mono eG'.hom, ← cancel_epi ev.inv]
    simp only [assoc, Iso.trans_hom, unitArrow, Iso.inv_hom_id, comp_id, Iso.inv_hom_id_assoc]
      at hf ⊢
    rw [hf]
    exact (map_rightScalar_comp_freeArrow (M := ModuleCat.of (differentialOperators k B')
      (transferOperators k A' B')) (mulOperator (k := k) f) (transferUnit k A' B')).symm

end Etale

section Projection

variable (eu : uA.obj (freeObject (differentialOperators k A)) ≅ transferObject k A A')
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
  {n d : ℕ} (c : CoordinateSystem k A (Fin n)) (c' : CoordinateSystem k A' (Fin n ⊕ Unit))
  (hc : ∀ i, c'.coord (.inl i) = algebraMap A A' (c.coord i))
  (cB : CoordinateSystem k B (Fin d)) (cB' : CoordinateSystem k B' (Fin d ⊕ Unit))
  (hcB : ∀ i, cB'.coord (.inl i) = algebraMap B B' (cB.coord i))
  (hz : cB'.coord (.inr ()) = algebraMap A' B' (c'.coord (.inr ())))
  [G'.CommShift ℤ] [G'.IsTriangulated]
  (hgen : ∀ y : freeObject (differentialOperators k B') ⟶
      vB.obj (G.obj (freeObject (differentialOperators k A))),
    y ∈ AddSubgroup.closure (Set.range fun p : B' × differentialOperators k A =>
      (singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op (mulOperator (k := k) p.1))) ≫
        freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k B B'))
          (transferUnit k B B') ≫ ev.inv ≫ vB.map (unitArrow G eG ≫
            G.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op p.2))))))

/-- The arrows to the pushed transfer module given by elements. -/
def restrictedArrow : transferOperators k A' B' →+
    (freeObject (differentialOperators k B') ⟶ G'.obj (transferObject k A A')) :=
  AddMonoidHom.mk'
    (fun t => freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k A' B')) t ≫
      eG'.inv ≫ G'.map (freeArrow
        (ModuleCat.of (differentialOperators k A') (transferOperators k A A'))
        (transferUnit k A A')))
    fun s t => by rw [map_add, Preadditive.add_comp]

omit [G'.CommShift ℤ] [G'.IsTriangulated] [Algebra A B'] [IsScalarTower A A' B']
  [IsScalarTower A B B'] [Algebra B B'] [IsScalarTower k B B'] [Algebra A B] [IsScalarTower k A B]
  [CharZero k] [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B))] in
theorem restrictedArrow_apply (t : transferOperators k A' B') :
    restrictedArrow (A := A) G' eG' t =
      freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k A' B')) t ≫
        eG'.inv ≫ G'.map (freeArrow
          (ModuleCat.of (differentialOperators k A') (transferOperators k A A'))
          (transferUnit k A A')) :=
  rfl

omit [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B'] [Algebra B B']
  [IsScalarTower k B B'] [Algebra A B] [IsScalarTower k A B]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B))] in
include hc in
theorem surjective_restrictedArrow : Function.Surjective (restrictedArrow (A := A) G' eG') :=
  fun y => by
  have hz : ∀ z : freeObject (differentialOperators k B') ⟶
      (G'.obj (freeObject (differentialOperators k A')))⟦(1 : ℤ)⟧, z = 0 := fun z => by
    rw [← cancel_mono ((shiftFunctor _ (1 : ℤ)).map eG'.hom), zero_comp,
      ← cancel_epi ((shiftFunctorZero _ ℤ).app _).hom, comp_zero]
    exact free_shift_hom_single_eq_zero (by omega) _
  obtain ⟨x, hx⟩ : ∃ x : freeObject (differentialOperators k B') ⟶
      G'.obj (freeObject (differentialOperators k A')), y = x ≫ G'.map (freeArrow
        (ModuleCat.of (differentialOperators k A') (transferOperators k A A'))
        (transferUnit k A A')) :=
    Triangle.coyoneda_exact₃ _ (G'.map_distinguished _
      (c.shortExact_projectionSequence c' hc).singleTriangle_distinguished) y (hz _)
  obtain ⟨t, ht⟩ := (freeArrow
    (ModuleCat.of (differentialOperators k B') (transferOperators k A' B'))).surjective
      (x ≫ eG'.hom)
  refine ⟨t, ?_⟩
  rw [restrictedArrow_apply, ht, assoc, Iso.hom_inv_id_assoc, hx]

omit [G'.CommShift ℤ] [G'.IsTriangulated] [Algebra A A'] [IsScalarTower k A A'] [Algebra A B']
  [IsScalarTower A A' B'] [IsScalarTower A B B'] [Algebra B B'] [IsScalarTower k B B']
  [Algebra A B] [IsScalarTower k A B]
  [CharZero k] [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B))] in
include heG' in
theorem freeArrow_comp_inv_comp_map (t : transferOperators k A' B')
    (P : differentialOperators k A') :
    (freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k A' B')) t ≫
        eG'.inv) ≫ G'.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op P))) =
      freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k A' B'))
        (op P • t) ≫ eG'.inv := by
  rw [← cancel_mono eG'.hom]
  simp only [assoc, heG', Iso.inv_hom_id, comp_id, Iso.inv_hom_id_assoc]
  exact freeArrow_comp_map _ _

omit [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B'] [Algebra B B']
  [IsScalarTower k B B'] [Algebra A B] [IsScalarTower k A B]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B))] in
include hc heG' in
theorem restrictedArrow_eq_zero_iff (t : transferOperators k A' B') :
    restrictedArrow (A := A) G' eG' t = 0 ↔
      ∃ s, t = op (CoordinateSystem.lastDeriv c') • s := by
  have hd := G'.map_distinguished _
    (c.shortExact_projectionSequence c' hc).singleTriangle_distinguished
  rw [restrictedArrow_apply, ← assoc]
  constructor
  · intro h
    obtain ⟨x, hx⟩ : ∃ x : freeObject (differentialOperators k B') ⟶
        G'.obj (freeObject (differentialOperators k A')),
          freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k A' B')) t ≫
            eG'.inv = x ≫ G'.map ((singleFunctor _ 0).map
              (FilteredAlgebra.rightScalar (op (CoordinateSystem.lastDeriv c')))) :=
      Triangle.coyoneda_exact₂ _ hd _ h
    obtain ⟨s, hs⟩ := (freeArrow
      (ModuleCat.of (differentialOperators k B') (transferOperators k A' B'))).surjective
        (x ≫ eG'.hom)
    refine ⟨s, (freeArrow
      (ModuleCat.of (differentialOperators k B') (transferOperators k A' B'))).injective
        ((cancel_mono eG'.inv).1 ?_)⟩
    rw [hx, ← freeArrow_comp_inv_comp_map G' eG' heG', hs, assoc x eG'.hom, Iso.hom_inv_id,
      comp_id]
  · rintro ⟨s, rfl⟩
    rw [← freeArrow_comp_inv_comp_map G' eG' heG', assoc]
    exact (congrArg (_ ≫ ·) (comp_distTriang_mor_zero₁₂ _ hd)).trans comp_zero

omit [G'.CommShift ℤ] [G'.IsTriangulated] [Algebra A B'] [IsScalarTower A A' B']
  [IsScalarTower A B B'] [Algebra B B'] [IsScalarTower k B B'] [Algebra A B] [IsScalarTower k A B]
  [CharZero k] [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B))] in
include heG' in
theorem restrictedArrow_comp_map (t : transferOperators k A' B') (r : differentialOperators k A)
    (P : differentialOperators k A')
    (hP : ∀ a, P.1 (algebraMap A A' a) = algebraMap A A' (r.1 a)) :
    restrictedArrow (A := A) G' eG' t ≫ G'.map ((singleFunctor _ 0).map
        (DifferentialFrame.transferAction (differentialOperators k A') (transferOperators k A A')
          (op r))) = restrictedArrow (A := A) G' eG' (op P • t) := by
  have h : freeArrow (ModuleCat.of (differentialOperators k A') (transferOperators k A A'))
        (transferUnit k A A') ≫ (singleFunctor _ 0).map
      (DifferentialFrame.transferAction (differentialOperators k A') (transferOperators k A A')
        (op r)) =
      (singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op P)) ≫
        freeArrow (ModuleCat.of (differentialOperators k A') (transferOperators k A A'))
          (transferUnit k A A') := by
    rw [map_rightScalar_comp_freeArrow]
    exact (freeArrow_comp_map _ _).trans
      (congrArg _ (Subtype.ext (LinearMap.ext fun a => (hP a).symm)))
  have h' := freeArrow_comp_inv_comp_map G' eG' heG' t P
  simp only [assoc] at h'
  rw [restrictedArrow_apply, restrictedArrow_apply, assoc, assoc, ← G'.map_comp, h, G'.map_comp,
    reassoc_of% h']

omit [G'.CommShift ℤ] [G'.IsTriangulated] [Algebra A B'] [IsScalarTower A A' B']
  [IsScalarTower A B B'] [Algebra B B'] [IsScalarTower k B B'] [Algebra A B] [IsScalarTower k A B]
  [CharZero k] [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B))] in
theorem map_rightScalar_comp_restrictedArrow (Q : differentialOperators k B')
    (t : transferOperators k A' B') :
    (singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op Q)) ≫
        restrictedArrow (A := A) G' eG' t = restrictedArrow (A := A) G' eG' (Q • t) := by
  rw [restrictedArrow_apply, restrictedArrow_apply, ← assoc, map_rightScalar_comp_freeArrow]

omit [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B'] [Algebra B B']
  [IsScalarTower k B B'] [Algebra A B] [IsScalarTower k A B]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B))] in
include hc heG' in
/-- The value at one depends on the arrow only. -/
theorem apply_one_eq_of_restrictedArrow_eq {s t : transferOperators k A' B'}
    (h : restrictedArrow (A := A) G' eG' s = restrictedArrow (A := A) G' eG' t) :
    s.1 1 = t.1 1 := by
  obtain ⟨r, hr⟩ := (restrictedArrow_eq_zero_iff G' eG' heG' c c' hc (s - t)).1
    (((restrictedArrow (A := A) G' eG').map_sub s t).trans (sub_eq_zero.2 h))
  have h1 := congrArg (fun t : transferOperators k A' B' => t.1 1) hr
  change s.1 1 - t.1 1 = r.1 (c'.deriv (.inr ()) 1) at h1
  rwa [Derivation.map_one_eq_zero, map_zero, sub_eq_zero] at h1

omit [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B']
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B))] in
include hc heG' in
/-- An arrow commuting with the functions below is given by a multiple of the unit. -/
theorem exists_restrictedArrow_eq_smul (t : transferOperators k A' B')
    (h : ∀ i, restrictedArrow (A := A) G' eG' (mulBefore (c'.coord (.inl i)) t) =
      restrictedArrow (A := A) G' eG' (algebraMap A' B' (c'.coord (.inl i)) • t)) :
    ∃ f : B', restrictedArrow (A := A) G' eG' t =
      restrictedArrow (A := A) G' eG' (f • transferUnit k A' B') := by
  classical
  obtain ⟨p, rfl⟩ := (c'.transferEquiv B').surjective t
  obtain ⟨r, hr⟩ := CoordinateSystem.exists_eq_rename_add_mul_X p
  let q := MvPolynomial.aeval
    (Sum.elim MvPolynomial.X fun _ => (0 : MvPolynomial (Fin n) B')) p
  have hzero : restrictedArrow (A := A) G' eG'
      (c'.transferEquiv B' (r * MvPolynomial.X (Sum.inr ()))) = 0 :=
    (restrictedArrow_eq_zero_iff G' eG' heG' c c' hc _).2
      ⟨_, (c'.op_lastDeriv_smul_transferEquiv r).symm⟩
  -- the derivatives of the part without the last variable are multiples of it
  have hq₀ : ∀ i, MvPolynomial.pderiv i q = 0 := fun i => by
    obtain ⟨s, hs⟩ := (restrictedArrow_eq_zero_iff G' eG' heG' c c' hc
      (mulBefore (c'.coord (.inl i)) (c'.transferEquiv B' p) -
        algebraMap A' B' (c'.coord (.inl i)) • c'.transferEquiv B' p)).1
      (((restrictedArrow (A := A) G' eG').map_sub _ _).trans (sub_eq_zero.2 (h i)))
    obtain ⟨u, rfl⟩ := (c'.transferEquiv B').surjective s
    have hs' : MvPolynomial.pderiv (Sum.inl i) p = u * MvPolynomial.X (Sum.inr ()) := by
      refine (c'.transferEquiv B').injective ?_
      rw [← c'.op_lastDeriv_smul_transferEquiv, ← hs]
      refine Subtype.ext ((c'.scalarCommutator_transferOperator B' _ _).symm.trans
        (LinearMap.ext fun x => ?_))
      rw [scalarCommutator_apply, smul_eq_mul, Algebra.smul_def (A := B')]
      rfl
    rw [hr, map_add, MvPolynomial.pderiv_rename Sum.inl_injective, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_of_ne (by simp), mul_zero, add_zero] at hs'
    have := congrArg
      (MvPolynomial.aeval (Sum.elim MvPolynomial.X fun _ => (0 : MvPolynomial (Fin n) B'))) hs'
    rwa [map_add, map_mul, map_mul, MvPolynomial.aeval_rename, Sum.elim_comp_inl,
      MvPolynomial.aeval_X_left_apply, MvPolynomial.aeval_X, Sum.elim_inr, mul_zero, mul_zero,
      add_zero] at this
  have hq₁ : q = MvPolynomial.C (MvPolynomial.coeff 0 q) := MvPolynomial.ext _ _ fun m => by
    rw [MvPolynomial.coeff_C]
    split_ifs with hm
    · rw [hm]
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (Ne.symm hm)
      exact CoordinateSystem.coeff_eq_zero_of_pderiv_eq_zero k hi (hq₀ i)
  refine ⟨MvPolynomial.coeff 0 q, ?_⟩
  have hC : c'.transferEquiv B' (MvPolynomial.rename Sum.inl q) =
      MvPolynomial.coeff 0 q • transferUnit k A' B' := by
    rw [hq₁, MvPolynomial.rename_C, MvPolynomial.coeff_C, if_pos rfl]
    exact Subtype.ext (LinearMap.ext fun y => c'.transferOperator_C_apply B' _ y)
  rw [← hC, hr, (c'.transferEquiv B').map_add,
    (restrictedArrow (A := A) G' eG').map_add, hzero, add_zero]

omit [CharZero k] [G'.CommShift ℤ] [G'.IsTriangulated] [Algebra A' B'] [IsScalarTower k A' B']
  [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B'] in
include heG heu hev in
/-- The pushed unit commutes with the functions below. -/
theorem pushedUnit_comp_map (a : A) :
    (freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k B B'))
        (transferUnit k B B') ≫ ev.inv ≫ vB.map (unitArrow G eG) ≫ e.hom.app _ ≫ G'.map eu.hom) ≫
      G'.map ((singleFunctor _ 0).map
        (DifferentialFrame.transferAction (differentialOperators k A') (transferOperators k A A')
          (op (mulOperator (k := k) a)))) =
    (singleFunctor _ 0).map (FilteredAlgebra.rightScalar
        (op (mulOperator (k := k) (algebraMap B B' (algebraMap A B a))))) ≫
      freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k B B'))
        (transferUnit k B B') ≫ ev.inv ≫ vB.map (unitArrow G eG) ≫ e.hom.app _ ≫ G'.map eu.hom := by
  have hnat : vB.map (G.map ((singleFunctor _ 0).map
        (FilteredAlgebra.rightScalar (op (mulOperator (k := k) a))))) ≫ e.hom.app _ =
      e.hom.app _ ≫ G'.map (uA.map ((singleFunctor _ 0).map
        (FilteredAlgebra.rightScalar (op (mulOperator (k := k) a))))) :=
    e.hom.naturality _
  have h₁ : ev.inv ≫ vB.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar
      (op (mulOperator (k := k) (algebraMap A B a))))) =
      (singleFunctor _ 0).map (DifferentialFrame.transferAction (differentialOperators k B')
        (transferOperators k B B') (op (mulOperator (k := k) (algebraMap A B a)))) ≫ ev.inv := by
    rw [Iso.inv_comp_eq, ← assoc, ← hev, assoc, Iso.hom_inv_id, comp_id]
  have h₂ : (singleFunctor _ 0).map (FilteredAlgebra.rightScalar
        (op (mulOperator (k := k) (algebraMap B B' (algebraMap A B a))))) ≫
      freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k B B'))
        (transferUnit k B B') =
      freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k B B'))
        (transferUnit k B B') ≫ (singleFunctor _ 0).map (DifferentialFrame.transferAction
          (differentialOperators k B') (transferOperators k B B')
            (op (mulOperator (k := k) (algebraMap A B a)))) := by
    rw [map_rightScalar_comp_freeArrow, freeArrow_comp_map]
    exact congrArg _ (Subtype.ext (LinearMap.ext fun x => (map_mul (algebraMap B B') _ x).symm))
  rw [reassoc_of% h₂, ← reassoc_of% h₁, ← vB.map_comp_assoc,
    ← unitArrow_comp_map_mulOperator G eG heG, vB.map_comp_assoc, reassoc_of% hnat]
  simp only [assoc, ← G'.map_comp, heu]

omit [Algebra A B] [IsScalarTower k A B] [Algebra A B'] [IsScalarTower A A' B']
  [IsScalarTower A B B'] [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B))] in
include hc hcB heG' in
/-- The function of a square is horizontal: the square completes to triangles. -/
theorem deriv_last_eq_zero_of_comm {f : B'}
    (w : transferObject k B B' ⟶ G'.obj (transferObject k A A'))
    (hw : freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k B B'))
        (transferUnit k B B') ≫ w =
      restrictedArrow (A := A) G' eG' (f • transferUnit k A' B')) :
    cB'.deriv (.inr ()) f = 0 := by
  obtain ⟨a, ha⟩ : ∃ a : freeObject (differentialOperators k B') ⟶
      G'.obj (freeObject (differentialOperators k A')),
        (singleFunctor _ 0).map (FilteredAlgebra.rightScalar
            (op (CoordinateSystem.lastDeriv cB'))) ≫
          freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k A' B'))
            (f • transferUnit k A' B') ≫ eG'.inv =
        a ≫ G'.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar
          (op (CoordinateSystem.lastDeriv c')))) := by
    obtain ⟨a, ha, -⟩ := complete_distinguished_triangle_morphism₁ _ _
      (cB.shortExact_projectionSequence cB' hcB).singleTriangle_distinguished
      (G'.map_distinguished _
        (c.shortExact_projectionSequence c' hc).singleTriangle_distinguished)
      (freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k A' B'))
        (f • transferUnit k A' B') ≫ eG'.inv)
      w (hw.trans (assoc _ _ _).symm)
    exact ⟨a, ha⟩
  obtain ⟨s, hs⟩ := (freeArrow
    (ModuleCat.of (differentialOperators k B') (transferOperators k A' B'))).surjective
      (a ≫ eG'.hom)
  have h : CoordinateSystem.lastDeriv cB' • (f • transferUnit k A' B') =
      op (CoordinateSystem.lastDeriv c') • s := by
    refine (freeArrow (ModuleCat.of (differentialOperators k B')
      (transferOperators k A' B'))).injective ((cancel_mono eG'.inv).1 ?_)
    rw [← freeArrow_comp_inv_comp_map G' eG' heG', hs, assoc a eG'.hom, Iso.hom_inv_id, comp_id,
      ← ha, ← map_rightScalar_comp_freeArrow, assoc]
  have h1 := congrArg (fun t : transferOperators k A' B' => t.1 1) h
  change cB'.deriv (.inr ()) (f * algebraMap A' B' 1) =
    s.1 (c'.deriv (.inr ()) 1) at h1
  rwa [map_one, mul_one, Derivation.map_one_eq_zero, map_zero] at h1

include heG heG' heu hev hc hcB in
/-- A square sends units to a horizontal function times units. -/
theorem exists_map_unitArrow_eq_restrictedArrow :
    ∃ f : B', cB'.deriv (.inr ()) f = 0 ∧
      freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k B B'))
        (transferUnit k B B') ≫ ev.inv ≫ vB.map (unitArrow G eG) ≫ e.hom.app _ ≫ G'.map eu.hom =
      restrictedArrow (A := A) G' eG' (f • transferUnit k A' B') := by
  obtain ⟨t, ht⟩ := surjective_restrictedArrow G' eG' c c' hc
    (freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k B B'))
      (transferUnit k B B') ≫ ev.inv ≫ vB.map (unitArrow G eG) ≫ e.hom.app _ ≫ G'.map eu.hom)
  obtain ⟨f, hf⟩ := exists_restrictedArrow_eq_smul G' eG' heG' c c' hc t fun i => by
    have h := pushedUnit_comp_map G eG heG G' e eu ev heu hev (c.coord i)
    rw [← ht, restrictedArrow_comp_map G' eG' heG' _ _
      (mulOperator (k := k) (algebraMap A A' (c.coord i))) (fun x => (map_mul _ _ x).symm),
      map_rightScalar_comp_restrictedArrow] at h
    rw [mulBefore, hc]
    refine h.trans (congrArg (restrictedArrow (A := A) G' eG')
      (Subtype.ext (LinearMap.ext fun x => ?_)))
    show algebraMap B B' (algebraMap A B (c.coord i)) * _ =
      algebraMap A' B' (algebraMap A A' (c.coord i)) * _
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  exact ⟨f, deriv_last_eq_zero_of_comm G' eG' heG' c c' hc cB cB' hcB
    (ev.inv ≫ vB.map (unitArrow G eG) ≫ e.hom.app _ ≫ G'.map eu.hom) (ht.symm.trans hf),
    ht.symm.trans hf⟩

include heG' heu hc in
omit [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B'] [G'.CommShift ℤ]
  [G'.IsTriangulated] in
/-- The value of a pushed generator. -/
theorem generator_comp_eq {f : B'}
    (hf : freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k B B'))
        (transferUnit k B B') ≫ ev.inv ≫ vB.map (unitArrow G eG) ≫ e.hom.app _ ≫ G'.map eu.hom =
      restrictedArrow (A := A) G' eG' (f • transferUnit k A' B'))
    (b : B') (P : differentialOperators k A) :
    ∃ P' : differentialOperators k A', ((singleFunctor _ 0).map
        (FilteredAlgebra.rightScalar (op (mulOperator (k := k) b))) ≫
      freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k B B'))
        (transferUnit k B B') ≫ ev.inv ≫ vB.map (unitArrow G eG ≫
          G.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op P))))) ≫
        e.hom.app _ ≫ G'.map eu.hom = restrictedArrow (A := A) G' eG'
          (mulOperator (k := k) b • (op P' • (f • transferUnit k A' B'))) := by
  classical
  obtain ⟨P', hP'⟩ : ∃ P' : differentialOperators k A',
      ∀ a, P'.1 (algebraMap A A' a) = algebraMap A A' (P.1 a) := by
    obtain ⟨p, hp⟩ := c.mem_differentialOperators_iff.1 P.2
    refine ⟨⟨_, c'.mem_differentialOperators_iff.2
      ⟨MvPolynomial.rename Sum.inl (MvPolynomial.map (algebraMap A A') p), rfl⟩⟩, fun a => ?_⟩
    show c'.operator _ _ = _
    rw [← hp]
    clear hp
    induction p using MvPolynomial.induction_on' with
    | monomial m x =>
      rw [MvPolynomial.map_monomial, MvPolynomial.rename_monomial,
        CoordinateSystem.operator_monomial, CoordinateSystem.operator_monomial,
        LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
        c.derivMonomial_mapDomain_algebraMap c' hc]
    | add p q hp hq => simp [hp, hq]
  refine ⟨P', ?_⟩
  have hnat : vB.map (G.map ((singleFunctor _ 0).map
        (FilteredAlgebra.rightScalar (op P)))) ≫ e.hom.app _ = e.hom.app _ ≫
      G'.map (uA.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op P)))) :=
    e.hom.naturality _
  rw [← map_rightScalar_comp_restrictedArrow, ← restrictedArrow_comp_map G' eG' heG' _ P P' hP',
    ← hf]
  simp only [assoc, vB.map_comp]
  rw [reassoc_of% hnat, ← G'.map_comp, heu, G'.map_comp]

include heG' heu hc hgen in
omit [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B'] in
/-- That function is invertible. -/
theorem isUnit_of_map_unitArrow_eq_restrictedArrow {f : B'}
    (hf : freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k B B'))
        (transferUnit k B B') ≫ ev.inv ≫ vB.map (unitArrow G eG) ≫ e.hom.app _ ≫ G'.map eu.hom =
      restrictedArrow (A := A) G' eG' (f • transferUnit k A' B')) : IsUnit f := by
  have hone : ∀ {s t : transferOperators k A' B'}, restrictedArrow (A := A) G' eG' s =
      restrictedArrow (A := A) G' eG' t → s.1 1 = t.1 1 := fun h =>
    apply_one_eq_of_restrictedArrow_eq G' eG' heG' c c' hc h
  have hmem : ∀ y (t : transferOperators k A' B'),
      y ≫ e.hom.app _ ≫ G'.map eu.hom = restrictedArrow (A := A) G' eG' t →
        t.1 1 ∈ Ideal.span ({f} : Set B') := fun y => by
    induction hgen y using AddSubgroup.closure_induction with
    | mem y hy =>
      intro t ht
      obtain ⟨⟨b, P⟩, rfl⟩ := hy
      obtain ⟨P', hP'⟩ := generator_comp_eq G eG G' eG' heG' e eu ev heu c c' hc hf b P
      rw [hone (ht.symm.trans hP')]
      refine Ideal.mem_span_singleton'.2 ⟨b * algebraMap A' B' (P'.1 1), ?_⟩
      show _ = b * (f * algebraMap A' B' (P'.1 1))
      ring
    | zero =>
      intro t ht
      rw [hone (ht.symm.trans (zero_comp.trans (restrictedArrow (A := A) G' eG').map_zero.symm))]
      exact zero_mem _
    | add y z _ _ hy hz =>
      intro t ht
      obtain ⟨s, hs⟩ := surjective_restrictedArrow G' eG' c c' hc
        (y ≫ e.hom.app _ ≫ G'.map eu.hom)
      obtain ⟨r, hr⟩ := surjective_restrictedArrow G' eG' c c' hc
        (z ≫ e.hom.app _ ≫ G'.map eu.hom)
      have h := hone (ht.symm.trans ((Preadditive.add_comp _ _ _ _ _ _).trans
        (((restrictedArrow (A := A) G' eG').map_add s r).trans (by rw [hs, hr])).symm))
      rw [h]
      exact add_mem (hy s hs.symm) (hz r hr.symm)
    | neg y _ hy =>
      intro t ht
      have h := hy (-t) (by
        rw [(restrictedArrow (A := A) G' eG').map_neg, ← ht, Preadditive.neg_comp, neg_neg])
      simpa using neg_mem h
  have h := hmem (restrictedArrow (A := A) G' eG' (transferUnit k A' B') ≫ G'.map eu.inv ≫
    e.inv.app _) (transferUnit k A' B') (by simp [← G'.map_comp])
  rw [show (transferUnit k A' B').1 1 = 1 from map_one (algebraMap A' B')] at h
  exact isUnit_of_dvd_one (Ideal.mem_span_singleton.1 h)

variable [G.Additive] [vB.Additive] [G.CommShift ℤ] [uA.CommShift ℤ]
  [vB.CommShift ℤ] [uA.IsTriangulated] [vB.IsTriangulated]
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G']
  (bA : Module.Basis ℕ A A') (hbA : ∀ i, bA i = c'.coord (.inr ()) ^ i)
  (bB : Module.Basis ℕ B B') (hbB : ∀ i, bB i = algebraMap A' B' (c'.coord (.inr ()) ^ i))

include heG heG' heu hev hc hcB hz hgen hbA hbB in
/-- **Shriek images commute with projections**, in any square. -/
theorem isUniversalArrowTo_map_of_projection_of_generates
    {X : DerivedCategory (ModuleCat.{u} (differentialOperators k B))}
    {S : DerivedCategory (ModuleCat.{u} (differentialOperators k A))} {η : X ⟶ G.obj S}
    (hη : G.IsUniversalArrowTo η)
    (hX : ∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k B))))
      [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts],
        P (freeObject _) → P X)
    (hS : ∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k A))))
      [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts],
        P (freeObject _) → P S) :
    G'.IsUniversalArrowTo (vB.map η ≫ e.hom.app S) := by
  refine isUniversalArrowTo_map_of_projection c c' hc G eG G' eG' e eu ev heu cB cB' hcB hz bA
    hbA bB hbB hη (fun e₀ => ?_) hX hS
  obtain ⟨f, hf₀, hf⟩ := exists_map_unitArrow_eq_restrictedArrow G eG heG G' eG' heG' e₀ eu ev heu
    hev c c' hc cB cB' hcB
  obtain ⟨f', hf'⟩ := (isUnit_of_map_unitArrow_eq_restrictedArrow G eG G' eG' heG' e₀ eu ev heu
    c c' hc hgen hf).exists_right_inv
  have hf₀' : cB'.deriv (.inr ()) f' = 0 := by
    have h := congrArg (cB'.deriv (.inr ())) hf'
    rw [Derivation.leibniz, hf₀, smul_zero, add_zero, Derivation.map_one_eq_zero] at h
    calc cB'.deriv (.inr ()) f' = f' * (f • cB'.deriv (.inr ()) f') := by
          rw [smul_eq_mul, ← mul_assoc, mul_comm f', hf', one_mul]
      _ = 0 := by rw [h, mul_zero]
  obtain ⟨x, rfl⟩ :=
    c'.exists_algebraMap_eq_of_deriv_last_eq_zero cB cB' hcB hz bB hbB hf₀
  obtain ⟨y, rfl⟩ :=
    c'.exists_algebraMap_eq_of_deriv_last_eq_zero cB cB' hcB hz bB hbB hf₀'
  have hinj : Function.Injective (algebraMap B B') := fun a b hab => by
    have h0 : bB 0 = 1 := by rw [hbB, pow_zero, map_one]
    have := congrArg (fun w => bB.repr w 0)
      (show a • bB 0 = b • bB 0 by rw [h0, Algebra.smul_def, Algebra.smul_def, hab])
    simpa using this
  have hxy : x * y = 1 := hinj (by rw [map_mul, hf', map_one])
  have hmul : ∀ x y : B, x * y = 1 →
      DifferentialFrame.transferAction (differentialOperators k B') (transferOperators k B B')
          (op (mulOperator (k := k) x)) ≫
        DifferentialFrame.transferAction (differentialOperators k B') (transferOperators k B B')
          (op (mulOperator (k := k) y)) = 𝟙 _ := fun x y hxy =>
    ModuleCat.hom_ext (LinearMap.ext fun (t : transferOperators k B B') =>
      show op (mulOperator (k := k) y) • op (mulOperator (k := k) x) • t = t by
        rw [← mul_smul, ← op_mul, ← map_mul, hxy, map_one, op_one, one_smul])
  let σ : transferObject k B B' ≅ transferObject k B B' :=
    (singleFunctor _ 0).mapIso ⟨_, _, hmul x y hxy, hmul y x (mul_comm x y ▸ hxy)⟩
  refine bijective_baseChangeMap_projection c c' hc G eG heG G' eG' heG' e₀ eu (ev ≪≫ σ) heu
    (fun b => ?_) ?_ cB cB' hcB hz bA hbA bB hbB
  · rw [Iso.trans_hom, reassoc_of% (hev b), assoc]
    refine congrArg (ev.hom ≫ ·) ?_
    show (singleFunctor _ 0).map _ ≫ (singleFunctor _ 0).map _ =
      (singleFunctor _ 0).map _ ≫ (singleFunctor _ 0).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg _ (ModuleCat.hom_ext (LinearMap.ext fun (t : transferOperators k B B') => ?_))
    show op (mulOperator (k := k) x) • op (mulOperator (k := k) b) • t =
      op (mulOperator (k := k) b) • op (mulOperator (k := k) x) • t
    rw [← mul_smul, ← mul_smul, ← op_mul, ← op_mul, ← map_mul, ← map_mul, mul_comm b]
  · have hσ : freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k B B'))
        (transferUnit k B B') ≫ σ.inv =
        (singleFunctor _ 0).map (FilteredAlgebra.rightScalar
          (op (mulOperator (k := k) (algebraMap B B' y)))) ≫
          freeArrow (ModuleCat.of (differentialOperators k B') (transferOperators k B B'))
            (transferUnit k B B') := by
      rw [map_rightScalar_comp_freeArrow]
      exact (freeArrow_comp_map _ _).trans
        (congrArg _ (Subtype.ext (LinearMap.ext fun z => map_mul (algebraMap B B') y z)))
    rw [Iso.trans_inv, assoc, reassoc_of% hσ, hf, map_rightScalar_comp_restrictedArrow,
      show mulOperator (k := k) (algebraMap B B' y) •
          (algebraMap B B' x • transferUnit k A' B') = transferUnit k A' B' from
        Subtype.ext (LinearMap.ext fun z => by
          show algebraMap B B' y * (algebraMap B B' x * algebraMap A' B' z) = algebraMap A' B' z
          rw [← mul_assoc, ← map_mul, mul_comm y, hxy, map_one, one_mul])]
    exact (assoc _ _ _).symm

end Projection

end DerivedGeometry

end
