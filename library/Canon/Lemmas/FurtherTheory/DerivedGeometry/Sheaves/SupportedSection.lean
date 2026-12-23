import Canon.Lemmas.DerivedGeometry.DG.FreeSection
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges

/-!
# A section of the family of modules with an edge that is not coCartesian

Let `P` be a property of semifree algebras that passes along maps.  The algebras with `P`, each as
a module over itself, and the zero module over every other algebra form a section of the family
of modules: the maps from the algebras without `P` to those with `P` go from zero.  Such a map is
no coCartesian edge, as the base change of the zero module is zero.

## Main definitions and results

* `FurtherTheory.supportedSection hP`: the section;
* `FurtherTheory.not_isCoCartesianEdge_supportedSection`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace FurtherTheory

variable {k : Type u} [CommRing k]

/-- A property of semifree algebras that passes along their maps. -/
def PassesAlongMaps (P : {R : CommDGAlgCat.{u} k // IsSemifree R} → Prop) : Prop :=
  ∀ ⦃R S : {R : CommDGAlgCat.{u} k // IsSemifree R}⦄,
    ((tensorForms R.1).obj (op ⦋0⦌) ⟶ (tensorForms S.1).obj (op ⦋0⦌)) → P R → P S

variable {P : {R : CommDGAlgCat.{u} k // IsSemifree R} → Prop}

variable (P) in
/-- The algebra as a module over itself if it has the property, and otherwise the zero module. -/
noncomputable def supportedTuple (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    SemifreeTuple k :=
  ⟨R, FinPtd.of 1, fun _ => SemifreeModule.free R.1.obj fun _ : {_x : PUnit.{u + 1} // P R} => 0⟩

/-- A map of coefficients, on the combinations of the generators that the property allows. -/
noncomputable def supportedMap {p q : Prop} (h : p → q) {A B : DGAlgCat.{u} k} (χ : A ⟶ B) :
    ({_x : PUnit.{u + 1} // p} →₀ A.carrier) →+ ({_x : PUnit.{u + 1} // q} →₀ B.carrier) :=
  (Finsupp.mapDomain.addMonoidHom fun i => ⟨i.1, h i.2⟩).comp
    (Finsupp.mapRange.addMonoidHom χ.toAlgHom.toRingHom.toAddMonoidHom)

lemma supportedMap_single {p q : Prop} (h : p → q) {A B : DGAlgCat.{u} k} (χ : A ⟶ B)
    (i : {_x : PUnit.{u + 1} // p}) (c : A.carrier) :
    supportedMap h χ (Finsupp.single i c) = Finsupp.single ⟨i.1, h i.2⟩ (χ.toAlgHom c) := by
  change Finsupp.mapDomain _ (Finsupp.mapRange.addMonoidHom _ (Finsupp.single i c)) = _
  rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single, Finsupp.mapDomain_single]
  rfl

lemma supportedMap_apply {p q : Prop} (h : p → q) {A B : DGAlgCat.{u} k} (χ : A ⟶ B)
    (x : {_x : PUnit.{u + 1} // p} →₀ A.carrier) (i : {_x : PUnit.{u + 1} // p}) :
    supportedMap h χ x ⟨i.1, h i.2⟩ = χ.toAlgHom (x i) :=
  Finsupp.mapDomain_apply (fun _ _ _ => Subsingleton.elim _ _) _ i

/-- Two maps out of the combinations agree if they do so on the multiples of the generators. -/
lemma supported_hom_ext {p : Prop} {A : Type*} [AddCommMonoid A] {N : Type*} [AddCommMonoid N]
    {f g : ({_x : PUnit.{u + 1} // p} →₀ A) →+ N}
    (h : ∀ i c, f (Finsupp.single i c) = g (Finsupp.single i c)) (x) : f x = g x :=
  DFunLike.congr_fun (Finsupp.addHom_ext h) x

/-- The zero differential on combinations of generators, applied to a multiple of a generator. -/
lemma extendD_zero_single {A : DGAlgCat.{u} k} {ι : Type u} (i : ι) (c : A.carrier) :
    SemifreeModule.extendD A (fun _ => (0 : ι →₀ A.carrier)) (Finsupp.single i c) =
      Finsupp.single i (A.d c) := by
  rw [SemifreeModule.extendD_single, smul_zero, add_zero]

lemma supportedMap_extendD {p q : Prop} (h : p → q) {A B : DGAlgCat.{u} k} (χ : A ⟶ B)
    (x : {_x : PUnit.{u + 1} // p} →₀ A.carrier) :
    supportedMap h χ (SemifreeModule.extendD A (fun _ => 0) x) =
      SemifreeModule.extendD B (fun _ => 0) (supportedMap h χ x) := by
  refine supported_hom_ext (f := (supportedMap h χ).comp (SemifreeModule.extendD A fun _ => 0))
    (g := (SemifreeModule.extendD B fun _ => 0).comp (supportedMap h χ)) (fun i c => ?_) x
  change supportedMap h χ (SemifreeModule.extendD A _ (Finsupp.single i c)) =
    SemifreeModule.extendD B _ (supportedMap h χ (Finsupp.single i c))
  rw [extendD_zero_single, supportedMap_single, supportedMap_single, extendD_zero_single, χ.map_d]

/-- A map of algebras on one level of forms, applied to the coefficients. -/
noncomputable def supportedLevel {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (h : P R → P S)
    {n : SimplexCategoryᵒᵖ} (χ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n) :
    (supportedTuple P R).level n ⟶ (supportedTuple P S).level n where
  algHom := χ
  indexHom := 𝟙 _
  maps a := MultilinearMap.ofSemilinear χ.hom _ a (ModuleTuple.fibre_id a) _
    (supportedMap h χ.hom)
    (fun {m} (x : {_x : PUnit.{u + 1} // P R} →₀ _) hx j => by
      by_cases hp : P R
      · exact (congrArg (· ∈ _) (supportedMap_apply h χ.hom x ⟨j.1, hp⟩)).mpr
          (χ.hom.map_mem (hx ⟨j.1, hp⟩))
      · have : IsEmpty {_x : PUnit.{u + 1} // P R} := ⟨fun i => hp i.2⟩
        obtain rfl : x = 0 := Subsingleton.elim _ _
        exact (congrArg (· ∈ _) (DFunLike.congr_fun (map_zero (supportedMap h χ.hom)) j)).mpr
          (zero_mem _))
    (fun r (x : {_x : PUnit.{u + 1} // P R} →₀ _) => by
      refine supported_hom_ext (f := (supportedMap h χ.hom).comp (DistribSMul.toAddMonoidHom _ r))
        (g := (DistribSMul.toAddMonoidHom _ (χ.hom.toAlgHom r)).comp (supportedMap h χ.hom))
        (fun i c => ?_) x
      change supportedMap h χ.hom (r • Finsupp.single i c) =
        χ.hom.toAlgHom r • supportedMap h χ.hom (Finsupp.single i c)
      rw [Finsupp.smul_single, supportedMap_single, supportedMap_single, Finsupp.smul_single,
        smul_eq_mul, smul_eq_mul, map_mul])
    (fun (x : {_x : PUnit.{u + 1} // P R} →₀ _) =>
      (congrArg (fun δ => supportedMap h χ.hom (SemifreeModule.extendD _ δ x))
        (baseChange_free_differential _ _)).trans ((supportedMap_extendD h χ.hom x).trans
          (congrArg (fun δ => SemifreeModule.extendD _ δ (supportedMap h χ.hom x))
            (baseChange_free_differential _ _).symm)))

lemma supportedLevel_id {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (h : P R → P R)
    (n : SimplexCategoryᵒᵖ) :
    supportedLevel h (𝟙 ((tensorForms R.1).obj n)) = 𝟙 _ :=
  ModuleTuple.Hom.ext rfl rfl fun _ _ => supported_hom_ext (f := supportedMap h _)
    (g := AddMonoidHom.id _) (fun i c => supportedMap_single h _ i c) _

lemma supportedLevel_comp {R S T : {R : CommDGAlgCat.{u} k // IsSemifree R}} (h : P R → P S)
    (h' : P S → P T) {n : SimplexCategoryᵒᵖ}
    (χ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n)
    (χ' : (tensorForms S.1).obj n ⟶ (tensorForms T.1).obj n) :
    supportedLevel (h' ∘ h) (χ ≫ χ') = supportedLevel h χ ≫ supportedLevel h' χ' := by
  refine ModuleTuple.Hom.ext rfl (Category.comp_id _).symm fun a x => ?_
  change _ = (Int.negOnePow (crossing _ _ _) : ℤ) • _
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  · refine supported_hom_ext (f := supportedMap (h' ∘ h) (χ ≫ χ').hom)
      (g := (supportedMap h' χ'.hom).comp (supportedMap h χ.hom)) (fun i c => ?_) _
    change _ = supportedMap h' χ'.hom (supportedMap h χ.hom (Finsupp.single i c))
    rw [supportedMap_single, supportedMap_single, supportedMap_single]
    rfl
  · rintro b - c - ⟨hbc, i, i', hi, hi', h⟩
    obtain rfl : b = i := Option.some_injective _ hi
    obtain rfl : c = i' := Option.some_injective _ hi'
    exact lt_asymm hbc h

lemma levelMap_supportedLevel {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (h : P R → P S)
    {n n' : SimplexCategoryᵒᵖ} (f : n ⟶ n')
    (χ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n)
    (χ' : (tensorForms R.1).obj n' ⟶ (tensorForms S.1).obj n')
    (hf : (tensorForms R.1).map f ≫ χ' = χ ≫ (tensorForms S.1).map f) :
    (supportedTuple P R).levelMap f ≫ supportedLevel h χ' =
      supportedLevel h χ ≫ (supportedTuple P S).levelMap f := by
  refine ModuleTuple.Hom.ext hf rfl fun a x => ?_
  show (Int.negOnePow (crossing _ _ _) : ℤ) • _ = (Int.negOnePow (crossing _ _ _) : ℤ) • _
  refine congrArg₂ (fun (s : ℤ) w => s • w) rfl ?_
  refine supported_hom_ext
    (f := (supportedMap h χ'.hom).comp (Finsupp.mapRange.addMonoidHom
      ((tensorForms R.1).map f).hom.toAlgHom.toRingHom.toAddMonoidHom))
    (g := (Finsupp.mapRange.addMonoidHom
      ((tensorForms S.1).map f).hom.toAlgHom.toRingHom.toAddMonoidHom).comp
        (supportedMap h χ.hom)) (fun i c => ?_) _
  change supportedMap h χ'.hom (Finsupp.mapRange.addMonoidHom _ (Finsupp.single i c)) =
    Finsupp.mapRange.addMonoidHom _ (supportedMap h χ.hom (Finsupp.single i c))
  rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single, supportedMap_single,
    supportedMap_single, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
  exact congrArg (Finsupp.single _) (congrArg
    (fun g : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n' => g.hom.toAlgHom c) hf)

variable (hP : PassesAlongMaps P)

/-- A simplex of maps of algebras carries the property along. -/
lemma PassesAlongMaps.of_simplex (hP : PassesAlongMaps P)
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {d : SimplexCategoryᵒᵖ}
    (F : (sHom (tensorForms R.1) (tensorForms S.1)).obj d) (h : P R) : P S :=
  hP (F.app (op ⦋0⦌) (SimplexCategory.const ⦋0⦌ d.unop 0).op) h

/-- The simplicial functor of the section. -/
noncomputable def supportedFunctor :
    EnrichedFunctor SSet.{u} (semifreeAlgebras k).Obj (moduleTuples k).Obj where
  obj R := supportedTuple P R
  map R S :=
    { app := fun d => ↾fun F =>
        ⟨{ app := fun n θ => supportedLevel (hP.of_simplex F.1) (F.1.app n θ)
           naturality := fun f θ =>
            levelMap_supportedLevel (hP.of_simplex F.1) f _ _ (F.1.naturality f θ) }, F.2⟩
      naturality := fun _ _ _ => rfl }
  map_id R := by
    refine NatTrans.ext (funext fun d => ?_)
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    apply Subtype.ext
    refine tupleSimplex_ext rfl ?_
    exact supportedLevel_id _ _
  map_comp R S T := by
    refine NatTrans.ext (funext fun d => ?_)
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    apply Subtype.ext
    refine tupleSimplex_ext rfl ?_
    exact supportedLevel_comp _ _ _ _

/-- The section of the family of modules: the algebra itself where the property holds, and zero
elsewhere. -/
noncomputable def supportedSection : DGAlgebra k ⟶ moduleFamily k where
  app _ := ↾fun S => EnrichedFunctor.comp SSet S (supportedFunctor hP)
  naturality _ _ _ := rfl

theorem supportedSection_toAlgebra :
    supportedSection hP ≫ moduleFamilyToAlgebra k = 𝟙 (DGAlgebra k) :=
  rfl

theorem supportedSection_toNFin :
    supportedSection hP ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
  ext d S
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The tuple over a vertex. -/
lemma tupleOf_supportedSection (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    tupleOf ((supportedSection hP).app _ (algebraVertex R)) = supportedTuple P R :=
  rfl

/-- The zero differential on combinations of generators is that of the coefficients. -/
lemma extendD_zero_apply {A : DGAlgCat.{u} k} {ι : Type u} (x : ι →₀ A.carrier) (i : ι) :
    SemifreeModule.extendD A (fun _ => (0 : ι →₀ A.carrier)) x i = A.d (x i) := by
  classical
  refine DFunLike.congr_fun (Finsupp.addHom_ext (f := (Finsupp.applyAddHom i).comp
    (SemifreeModule.extendD A fun _ => (0 : ι →₀ A.carrier)))
    (g := A.d.toAddMonoidHom.comp (Finsupp.applyAddHom i)) fun j c => ?_) x
  change SemifreeModule.extendD A _ (Finsupp.single j c) i = A.d (Finsupp.single j c i)
  rw [extendD_zero_single, Finsupp.single_apply, Finsupp.single_apply]
  split
  · rfl
  · exact (map_zero _).symm

lemma d_one (A : DGAlgCat.{u} k) : A.d 1 = 0 := by
  have h := A.d_mul 1 (SetLike.GradedOne.one_mem (A := A.deg))
  rwa [Int.negOnePow_zero, Units.val_one, one_smul, mul_one, mul_one, one_mul, left_eq_add] at h

/-- The algebra as a module over itself has homology in degree zero if its unit is no boundary. -/
lemma not_homologyVanishes_supportedTuple {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hS : P S) (h₀ : ∀ y, S.1.obj.d y ≠ 1) (a : Fin 1) :
    ¬ ((supportedTuple P S).obj a).toDGModule.HomologyVanishes 0 := by
  intro h
  let i : {_x : PUnit.{u + 1} // P S} := ⟨PUnit.unit, hS⟩
  obtain ⟨z, -, hz⟩ := h (x := (Finsupp.single i 1 : {_x : PUnit.{u + 1} // P S} →₀ _))
    ⟨SemifreeModule.single_mem _ SetLike.GradedOne.one_mem (zero_add _),
      (extendD_zero_single i 1).trans
        ((congrArg (Finsupp.single i) (d_one _)).trans (Finsupp.single_zero i))⟩
  refine h₀ ((show {_x : PUnit.{u + 1} // P S} →₀ S.1.obj.carrier from z) i) ?_
  refine (extendD_zero_apply _ i).symm.trans ((DFunLike.congr_fun
    (show SemifreeModule.extendD _ _ _ = Finsupp.single i 1 from hz) i).trans ?_)
  exact Finsupp.single_eq_same

/-- The edge from an algebra without the property to one with it, in which the unit is no boundary,
is not coCartesian. -/
theorem not_isCoCartesianEdge_supportedSection [Algebra ℚ k]
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1) (hR : ¬ P R) (hS : P S)
    (h₀ : ∀ y, S.1.obj.d y ≠ 1) :
    ¬ InfinityCat.IsCoCartesianEdge (moduleFamilyProj k)
      ((supportedSection hP).app _ (algebraEdge φ).edge) := by
  intro h
  have hN : (supportedSection hP).app _ (algebraEdge φ).edge ∈ (singleModules k).obj (op ⦋1⦌) :=
    (mem_ofSimplex_vertex_iff _ _).2
      (ConcreteCategory.congr_hom (NatTrans.congr_app (supportedSection_toNFin hP) (op ⦋1⦌)) _)
  obtain ⟨X, Y, f, hf⟩ := SemifreePair.exists_edge_eq ⟨_, hN⟩
  have hδ : ∀ j : Fin 2, tupleOf ((moduleFamily k).δ j (SemifreePair.edge f)) =
      tupleOf ((supportedSection hP).app _ ((DGAlgebra k).δ j (algebraEdge φ).edge)) := fun j =>
    congrArg tupleOf ((congrArg ((moduleFamily k).δ j) hf).trans
      (SSet.δ_naturality_apply (supportedSection hP) j _).symm)
  have h₁ : X.tuple = supportedTuple P R :=
    (congrArg tupleOf (SSet.δ_naturality_apply (SemifreePair.toFamily k) 1
      (ComposableArrows.mk₁ f))).trans ((hδ 1).trans
        (congrArg (fun v => tupleOf ((supportedSection hP).app _ v)) (algebraEdge φ).src_eq))
  have h₂ : Y.tuple = supportedTuple P S :=
    (congrArg tupleOf (SSet.δ_naturality_apply (SemifreePair.toFamily k) 0
      (ComposableArrows.mk₁ f))).trans ((hδ 0).trans
        (congrArg (fun v => tupleOf ((supportedSection hP).app _ v)) (algebraEdge φ).tgt_eq))
  have hX : IsEmpty X.module.basis := by
    have : ∀ a, IsEmpty ((supportedTuple P R).obj a).basis := fun _ => ⟨fun i => hR i.2⟩
    rw [← h₁] at this
    exact this 0
  have hY : ¬ Y.module.toDGModule.HomologyVanishes 0 := by
    have : ∀ a, ¬ ((supportedTuple P S).obj a).toDGModule.HomologyVanishes 0 :=
      not_homologyVanishes_supportedTuple hS h₀
    rw [← h₂] at this
    exact this 0
  have hq := (SemifreePair.isCoCartesianEdge_edge_proj_iff f).1
    ((congrArg (InfinityCat.IsCoCartesianEdge (moduleFamilyProj k)) hf).mpr h)
  refine hY fun y hy => ?_
  obtain ⟨x, -, hx⟩ := (hq 0).1 y hy
  have : x = 0 := Subsingleton.elim (α := X.module.basis →₀ _) x 0
  rw [this, map_zero, zero_sub] at hx
  exact neg_mem_iff.1 hx

end FurtherTheory
