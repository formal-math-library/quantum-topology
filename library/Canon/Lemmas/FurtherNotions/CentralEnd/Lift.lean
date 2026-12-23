import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Monoidal

/-!
# Central functors are braided functors to the central endomorphisms

The functor `J.lift` from a braided linear category `E` to the central endomorphisms of a linear
Gray category that a central functor `J` gives is braided and linear, with the cells of `J`, and
`J` is determined by it.  Every braided linear functor to the central endomorphisms arises so.

## Main definitions

* `FurtherNotions.CentralEnd.ofFunctor F`: the central functor of a braided linear functor `F`.
* `FurtherNotions.CentralEnd.equivBraided D E`: central functors are the braided linear functors.

## Main results

* `FurtherNotions.CentralEnd.comm_ε`: the unit cells of a central functor commute with half-braidings.
* `FurtherNotions.CentralEnd.ofFunctor_lift`: the central functor of `J.lift` is `J`.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion FurtherProofs.MultifusionClassification
open Functor.LaxMonoidal (ε μ)

namespace FurtherNotions.CentralEnd

/-- Whiskering with a 1-morphism isomorphic to the identity is faithful. -/
theorem whiskerRight_injective {B : Type*} [Bicategory B] {a b : B} {p q : a ⟶ b} {θ η : p ⟶ q}
    {r : b ⟶ b} (e : 𝟙 b ≅ r) (h : θ ▷ r = η ▷ r) : θ = η := by
  have h' : θ ▷ 𝟙 b = η ▷ 𝟙 b := by
    rw [← cancel_mono (q ◁ e.hom), ← whisker_exchange, ← whisker_exchange, h]
  simpa [whiskerRight_id] using h'

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι}

/-- 2-morphisms commute with half-braidings if they do so after whiskering with a central
endomorphism that consists of units. -/
theorem comm_of_whiskerRight {z z' y : D.CentralEnd} {i j : ι} {x : D.hom i j}
    {f : z.app i ⟶ z'.app i} {g : z.app j ⟶ z'.app j} (e : 𝟙 (D.unit i) ≅ y.app i)
    (h : (D.actRight x).map (f ▷ y.app i) ≫ (CentralEnd.compBraiding z' y x).hom =
      (CentralEnd.compBraiding z y x).hom ≫ (D.actLeft x).map (g ▷ y.app j)) :
    (D.actRight x).map f ≫ (z'.halfBraiding x).hom =
      (z.halfBraiding x).hom ≫ (D.actLeft x).map g := by
  have e' : 𝟙 x = (D.actRight x).obj (𝟙 (D.unit i)) := eq_of_arr (by simp [D.unit_tensor])
  refine whiskerRight_injective (eqToIso e' ≪≫ (D.actRight x).mapIso e) ?_
  simp only [CentralEnd.compBraiding, Iso.trans_hom, eqToIso.hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, actRight_map_whiskerRight, actLeft_map_whiskerRight, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, cancel_epi] at h
  rw [whisker_exchange_assoc] at h
  simp only [← Category.assoc, cancel_mono] at h
  simpa using h

/-- The half-braiding of a composite, followed by a 2-morphism. -/
theorem compBraiding_hom_comp (z z' : D.CentralEnd) {i j : ι} (x : D.hom i j) {p : x ⟶ x}
    (θ : (D.actLeft x).obj (z.app j ≫ z'.app j) ⟶ p) :
    (CentralEnd.compBraiding z z' x).hom ≫ θ = eqToHom (D.actRight_comp x _ _) ≫
      (z.halfBraiding x).hom ▷ _ ≫ _ ◁ (z'.halfBraiding x).hom ≫
        eqToHom (D.actLeft_comp x _ _).symm ≫ θ := by
  simp [CentralEnd.compBraiding]

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] (J : D.CentralFunctor E)

/-- The tensor cells of a central functor commute with the half-braidings. -/
theorem comm_μ (e e' : E) {i j : ι} (x : D.hom i j) :
    (D.actRight x).map (μ (J.fn i) e e') ≫
        (J.halfBraiding (MonoidalCategoryStruct.tensorObj e e') x).hom =
      (CentralEnd.compBraiding (J.obj e) (J.obj e') x).hom ≫
        (D.actLeft x).map (μ (J.fn j) e e') :=
  (J.monoidal e e' x).trans (compBraiding_hom_comp (J.obj e) (J.obj e') x _).symm

/-- The tensor cells of a central functor, as isomorphisms of central endomorphisms. -/
def μIso (e e' : E) :
    CentralEnd.comp (J.obj e) (J.obj e') ≅ J.obj (MonoidalCategoryStruct.tensorObj e e') :=
  CentralEnd.isoMk (fun i => Functor.Monoidal.μIso (J.fn i) e e') (comm_μ J e e')

/-- The unit cells of a central functor commute with the half-braidings. -/
theorem comm_ε {i j : ι} (x : D.hom i j) :
    (D.actRight x).map (ε (J.fn i)) ≫
        (J.halfBraiding (MonoidalCategoryStruct.tensorUnit E) x).hom =
      ((CentralEnd.unit D).halfBraiding x).hom ≫ (D.actLeft x).map (ε (J.fn j)) := by
  let z := J.obj (MonoidalCategoryStruct.tensorUnit E)
  let m : CentralEnd.comp z z ≅ z := μIso J _ _ ≪≫ J.lift.mapIso
    (MonoidalCategoryStruct.leftUnitor (MonoidalCategoryStruct.tensorUnit E))
  have hm : ∀ i, ((CentralEnd.leftUnitor z).hom ≫ m.inv).app i = ε (J.fn i) ▷ z.app i := fun i =>
    (Iso.comp_inv_eq (Functor.Monoidal.μIso (J.fn i) _ _ ≪≫ (J.fn i).mapIso
      (MonoidalCategoryStruct.leftUnitor _))).2 (Functor.LaxMonoidal.left_unitality (J.fn i) _)
  have h := ((CentralEnd.leftUnitor z).hom ≫ m.inv).comm x
  rw [hm, hm] at h
  exact comm_of_whiskerRight (z := CentralEnd.unit D) (z' := z) (y := z)
    (Functor.Monoidal.εIso (J.fn i)) h

/-- The functor to central endomorphisms is monoidal, with the cells of the central functor. -/
instance : J.lift.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := CentralEnd.isoMk (fun i => Functor.Monoidal.εIso (J.fn i)) (comm_ε J)
      μIso := μIso J
      μIso_hom_natural_left := fun f e =>
        CentralEnd.hom_ext fun i => Functor.LaxMonoidal.μ_natural_left (J.fn i) f e
      μIso_hom_natural_right := fun e f =>
        CentralEnd.hom_ext fun i => Functor.LaxMonoidal.μ_natural_right (J.fn i) e f
      associativity := fun e e' e'' =>
        CentralEnd.hom_ext fun i => Functor.LaxMonoidal.associativity (J.fn i) e e' e''
      left_unitality := fun e =>
        CentralEnd.hom_ext fun i => Functor.LaxMonoidal.left_unitality (J.fn i) e
      right_unitality := fun e =>
        CentralEnd.hom_ext fun i => Functor.LaxMonoidal.right_unitality (J.fn i) e }

instance : J.lift.Braided where
  braided e e' := CentralEnd.hom_ext fun i => Functor.LaxBraided.braided (F := J.fn i) e e'

instance : J.lift.Additive where
  map_add {_ _ _ _} := CentralEnd.hom_ext fun i => (J.linear i).1.map_add

instance : J.lift.Linear k where
  map_smul f r := CentralEnd.hom_ext fun i => (J.linear i).2.map_smul f r

/-- The central functor of a braided linear functor to the central endomorphisms. -/
def ofFunctor (F : E ⥤ D.CentralEnd) [F.Braided] [F.Additive] [F.Linear k] :
    D.CentralFunctor E where
  fn i := F ⋙ LinearGrayCat.CentralEnd.eval i
  linear i := ⟨inferInstance, inferInstance⟩
  halfBraiding e _ _ x := (F.obj e).halfBraiding x
  natural e _ _ _ _ f := (F.obj e).natural f
  tensor e _ _ _ x y := (F.obj e).tensor x y
  natural_hom a _ _ x := (F.map a).comm x
  monoidal e e' i j x := by
    have h (i : ι) : μ (F ⋙ LinearGrayCat.CentralEnd.eval i) e e' = (μ F e e').app i :=
      Category.id_comp _
    rw [h, h]
    exact ((μ F e e').comm x).trans (compBraiding_hom_comp (F.obj e) (F.obj e') x _)

/-- Central functors with the same braided functors and half-braidings are equal. -/
theorem ext_centralFunctor {J J' : D.CentralFunctor E} (h : J.fn = J'.fn)
    (hb : HEq J.braided J'.braided) (hh : HEq (@J.halfBraiding) (@J'.halfBraiding)) : J = J' := by
  obtain ⟨fn, _⟩ := J
  obtain ⟨fn', _⟩ := J'
  subst h
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hh
  rfl

/-- A central functor is determined by its functor to the central endomorphisms. -/
theorem ofFunctor_lift : ofFunctor J.lift = J :=
  ext_centralFunctor rfl (heq_of_eq (funext fun _ => Functor.Braided.toMonoidal_injective _
    (Functor.Monoidal.toLaxMonoidal_injective _ (Functor.LaxMonoidal.ext
      (Category.id_comp _) (funext₂ fun _ _ => Category.id_comp _))))) HEq.rfl

variable (D E) in
/-- Central functors are the braided linear functors to the central endomorphisms. -/
def equivBraided : D.CentralFunctor E ≃
    {F : (F : E ⥤ D.CentralEnd) × F.Braided // F.1.Additive ∧ F.1.Linear k} where
  toFun J := ⟨⟨J.lift, inferInstance⟩, inferInstance, inferInstance⟩
  invFun F := have := F.1.2; have := F.2.1; have := F.2.2; ofFunctor F.1.1
  left_inv := ofFunctor_lift
  right_inv F := by
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
    exact Functor.Braided.toMonoidal_injective _ (Functor.Monoidal.toLaxMonoidal_injective _
      (Functor.LaxMonoidal.ext (CentralEnd.hom_ext fun _ => Category.id_comp _)
        (funext₂ fun _ _ => CentralEnd.hom_ext fun _ => Category.id_comp _)))

end FurtherNotions.CentralEnd
