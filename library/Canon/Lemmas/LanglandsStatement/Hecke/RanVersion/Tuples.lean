import Canon.Lemmas.LanglandsStatement.Hecke.RanVersion

/-!
# The Hecke stack of tuples as a base change of the Ran version

A tuple of points of `X` has a set of entries, and the union of its graphs is that of the graphs of
the entries.  So the Hecke stack of `ι`-tuples is the base change of the Ran version of the Hecke
stack along `X^ι → Ran(X)`.  Over a reduced algebra every point of the Ran version has a tuple.

## Main definitions and results

* `LanglandsStatement.pointsToRan X ι`: the map `X^ι → Ran(X)`.
* `LanglandsStatement.heckeToRan X G ι`: the map of the Hecke stack of `ι`-tuples to it.
* `LanglandsStatement.isEquivalence_heckeToRanTuples`: the base change.
* `LanglandsStatement.exists_heckeToRan_eq`: the points over reduced algebras.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry

namespace AlgebraicGeometry.SchemeTorsor.MapOver

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y U V : Over B} (S T : SchemeTorsor G Y)
  {j : U ⟶ Y} {l : V ⟶ Y} {a : V ⟶ U} {b : U ⟶ V} (wa : a ≫ j = l ≫ 𝟙 Y) (wb : b ≫ l = j ≫ 𝟙 Y)

/-- An isomorphism of restrictions carried along a map and back is the one given. -/
theorem pullIso_idMap_pullIso (h : b ≫ a = 𝟙 U) (α : S.pullback j ≅ T.pullback j) :
    (idMap S rfl).pullIso (idMap T rfl) b wb ((idMap S rfl).pullIso (idMap T rfl) a wa α) = α := by
  have hb := pullIso_hom_fst (idMap S rfl) (idMap T rfl) b wb
    ((idMap S rfl).pullIso (idMap T rfl) a wa α)
  have ha := pullIso_hom_fst (idMap S rfl) (idMap T rfl) a wa α
  have hba : ((idMap S rfl).restrict b wb).hom ≫ ((idMap S rfl).restrict a wa).hom = 𝟙 _ := by
    apply (S.isPullback_pullbackFst j).hom_ext
    · simp only [Category.assoc, restrict_hom_fst, idMap_hom, Category.comp_id, Category.id_comp]
    · simp only [Category.assoc, restrict_hom_proj, restrict_hom_proj_assoc, h, Category.comp_id,
        Category.id_comp]
  simp only [idMap_hom, Category.comp_id] at ha hb
  refine Iso.ext (SchemeTorsor.hom_ext ((T.isPullback_pullbackFst j).hom_ext ?_ ?_))
  · rw [hb, ha, reassoc_of% hba]
  · rw [Hom.hom_proj, Hom.hom_proj]

end AlgebraicGeometry.SchemeTorsor.MapOver

namespace LanglandsStatement

variable {k : CommRingCat.{u}} {X : Over (Spec k)}

section Tuples

variable {ι : Type u} [Finite ι] [Nonempty ι] {R R' : CommAlgCat.{u} k}

/-- The set of entries of a tuple of points, over the reduced quotient. -/
def ranOfTuple (x : ι → ((algSpec k).obj (op R) ⟶ X)) : (ranPoints X).obj R :=
  ⟨Set.range fun i => redSpecι R ≫ x i, Set.finite_range _, Set.range_nonempty _⟩

/-- The set of entries is natural. -/
theorem ranOfTuple_map (f : R ⟶ R') {x : ι → ((algSpec k).obj (op R) ⟶ X)}
    {x' : ι → ((algSpec k).obj (op R') ⟶ X)} (h : ∀ i, x' i = (algSpec k).map f.op ≫ x i) :
    ranOfTuple x' = (ranPoints X).map f (ranOfTuple x) := by
  refine Subtype.ext (Eq.trans ?_ (Set.range_comp _ _))
  refine congrArg Set.range (funext fun i => ?_)
  change redSpecι R' ≫ x' i = _ ≫ redSpecι R ≫ x i
  rw [h, ← Category.assoc, redSpecι_naturality, Category.assoc]
  rfl

/-- Over a reduced algebra the points of the Ran space are the sets of entries of tuples. -/
theorem exists_ranOfTuple_eq {R : CommAlgCat.{u} k} [IsReduced R] (T : (ranPoints X).obj R) :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : Nonempty ι) (x : ι → ((algSpec k).obj (op R) ⟶ X)),
      ranOfTuple x = T := by
  have : IsIso ((CommAlgCat.toReduction k).app R) := by
    have : IsIso ((forget (CommAlgCat k)).map ((CommAlgCat.toReduction k).app R)) :=
      (isIso_iff_bijective _).2 ⟨fun _ _ h =>
        sub_eq_zero.1 (mem_nilradical.1 (Ideal.Quotient.eq.1 h)).eq_zero,
        Ideal.Quotient.mkₐ_surjective k (nilradical R)⟩
    exact isIso_of_reflects_iso _ (forget (CommAlgCat k))
  have : IsIso (redSpecι R) := inferInstanceAs (IsIso ((algSpec k).map _))
  have := T.2.1.fintype
  have := T.2.2.coe_sort
  refine ⟨T.1, inferInstance, inferInstance, fun i => inv (redSpecι R) ≫ i.1, Subtype.ext ?_⟩
  simp [ranOfTuple]

end Tuples

variable (X) in
/-- The map `X^ι → Ran(X)` that takes a tuple to its set of entries. -/
def pointsToRan (ι : Type u) [Finite ι] [Nonempty ι] :
    (pointsStack X ι).toBasedCategory ⥤ᵇ (ranStack X).toBasedCategory :=
  ClassicalPrestack.ofFunctorMap
    { app _ := ↾ranOfTuple
      naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x =>
        ranOfTuple_map (X := X) (ι := ι) (x := x) f fun _ => rfl }

variable [IsSeparated X.hom]

section Graphs

variable {ι : Type u} [Fintype ι] [Nonempty ι] {R R' : CommAlgCat.{u} k}

/-- The graphs of a tuple and those of its entries over the reduced quotient have one union. -/
theorem ranOffOpens_ranOfTuple (x : ι → ((algSpec k).obj (op R) ⟶ X)) :
    ranOffOpens (ranOfTuple x) = graphsComplementOpens x := by
  ext y
  refine Iff.trans ?_ (mem_graphsComplementOpens x y).symm
  have h (i : ι) : Set.range (redGraph (redSpecι R ≫ x i)).left =
      Set.range (pullback.lift (x i).left (𝟙 _) ((Over.w (x i)).trans (Category.id_comp _).symm) :
        ((algSpec k).obj (op R)).left ⟶ pullback X.hom ((algSpec k).obj (op R)).hom) := by
    have e : redGraph (redSpecι R ≫ x i) = redSpecι R ≫ lift (x i) (𝟙 _) := by simp
    rw [e, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.2 (redSpecι R).left.surjective, Set.image_univ]
    rfl
  constructor
  · exact fun H i => h i ▸ H _ ⟨i, rfl⟩
  · rintro H _ ⟨i, rfl⟩
    exact h i ▸ H i

/-- The complement of the graphs of the entries of a tuple is that of the graphs of the tuple. -/
def ranOffIso (x : ι → ((algSpec k).obj (op R) ⟶ X)) :
    ranOff (ranOfTuple x) ≅ graphsComplement x :=
  Over.isoMk (Scheme.isoOfEq _ (ranOffOpens_ranOfTuple x))
    (Scheme.isoOfEq_hom_ι_assoc _ (ranOffOpens_ranOfTuple x) _)

theorem ranOffIso_hom_ι (x : ι → ((algSpec k).obj (op R) ⟶ X)) :
    (ranOffIso x).hom ≫ graphsComplementι x = ranOffι (ranOfTuple x) ≫ 𝟙 _ :=
  Over.OverMorphism.ext ((Scheme.isoOfEq_hom_ι _ (ranOffOpens_ranOfTuple x)).trans
    (Category.comp_id _).symm)

theorem ranOffIso_inv_ι (x : ι → ((algSpec k).obj (op R) ⟶ X)) :
    (ranOffIso x).inv ≫ ranOffι (ranOfTuple x) = graphsComplementι x ≫ 𝟙 _ :=
  (Iso.inv_comp_eq _).2 ((Category.comp_id _).symm.trans (by
    rw [Category.comp_id, Category.comp_id, ranOffIso_hom_ι, Category.comp_id]))

/-- The maps of the complements over a map of algebras correspond. -/
theorem ranOffMap_comp_ranOffIso (f : R ⟶ R') {x : ι → ((algSpec k).obj (op R) ⟶ X)}
    {x' : ι → ((algSpec k).obj (op R') ⟶ X)} (h : ∀ i, x' i = (algSpec k).map f.op ≫ x i) :
    ranOffMap f (ranOfTuple_map f h) ≫ (ranOffIso x).hom =
      (ranOffIso x').hom ≫ graphsComplementMap _ x x' h :=
  graphsComplement.hom_ext (by
    rw [Category.assoc, Category.assoc, ranOffIso_hom_ι, Category.comp_id, ranOffMap_ι,
      graphsComplementMap_ι, ← Category.assoc, ranOffIso_hom_ι, Category.comp_id])

end Graphs

variable (X) (G : Over (Spec k)) [GrpObj G] (ι : Type u) [Fintype ι] [Nonempty ι]

/-- The map from the Hecke stack of `ι`-tuples to the Ran version that keeps the set of entries of
the tuple, both torsors and the isomorphism off the graphs. -/
def heckeToRan : (heckeStack X G ι).toBasedCategory ⥤ᵇ (ranHeckeStack X G).toBasedCategory where
  obj A :=
    { algebra := A.algebra
      points := ranOfTuple A.points
      source := A.source
      target := A.target
      modification := (SchemeTorsor.MapOver.idMap A.source rfl).pullIso (.idMap A.target rfl)
        (ranOffIso A.points).hom (ranOffIso_hom_ι _) A.modification }
  map {A C} m :=
    { map := m.map
      points_eq := ranOfTuple_map m.map m.points_eq
      source := m.source
      target := m.target
      modification_comm := SchemeTorsor.MapOver.pullIso_idMap_comm m.source m.target
        (graphsComplementMap _ A.points C.points m.points_eq) (ranOffMap m.map _) _ _
        (graphsComplementMap_ι _ _ _ _) (ranOffMap_ι _ _) (ranOffIso_hom_ι _) (ranOffIso_hom_ι _)
        (ranOffMap_comp_ranOffIso _ _) m.modification_comm }
  map_id _ := RanHeckePoint.Hom.ext rfl rfl rfl
  map_comp _ _ := RanHeckePoint.Hom.ext rfl rfl rfl
  w := rfl

variable {X G ι} in
/-- The point of the Hecke stack given by a tuple and a point of the Ran version over the set of its
entries. -/
def HeckePoint.ofRan {R : CommAlgCat.{u} k} (x : ι → ((algSpec k).obj (op R) ⟶ X))
    (P Q : SchemeTorsor G (X ⊗ (algSpec k).obj (op R)))
    (α : P.pullback (ranOffι (ranOfTuple x)) ≅ Q.pullback (ranOffι (ranOfTuple x))) :
    HeckePoint X G ι where
  algebra := R
  points := x
  source := P
  target := Q
  modification := (SchemeTorsor.MapOver.idMap P rfl).pullIso (.idMap Q rfl) (ranOffIso x).inv
    (ranOffIso_inv_ι x) α

theorem heckeToRan_ofRan_modification {R : CommAlgCat.{u} k}
    (x : ι → ((algSpec k).obj (op R) ⟶ X)) (P Q : SchemeTorsor G (X ⊗ (algSpec k).obj (op R)))
    (α : P.pullback (ranOffι (ranOfTuple x)) ≅ Q.pullback (ranOffι (ranOfTuple x))) :
    ((heckeToRan X G ι).obj (HeckePoint.ofRan x P Q α)).modification = α :=
  SchemeTorsor.MapOver.pullIso_idMap_pullIso P Q _ _ (Iso.hom_inv_id _) α

/-- The map from the Hecke stack of `ι`-tuples to the base change of the Ran version to `X^ι`. -/
def heckeToRanTuples : (heckeStack X G ι).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.fiberProduct (ranHeckePoints X G) (pointsToRan X ι)).toBasedCategory where
  obj A := ⟨(heckeToRan X G ι).obj A, (heckePoints X G ι).obj A, Iso.refl _,
    IsHomLift.map (ranStack X).p (𝟙 _)⟩
  map m := ⟨(heckeToRan X G ι).map m, (heckePoints X G ι).map m, CategoryOfElements.ext _ _ _ rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- A point is determined by its tuple and its image in the Ran version. -/
theorem ofRan_heckeToRan_modification (A : HeckePoint X G ι) :
    (HeckePoint.ofRan A.points A.source A.target
      ((heckeToRan X G ι).obj A).modification).modification = A.modification :=
  SchemeTorsor.MapOver.pullIso_idMap_pullIso _ _ _ _ (Iso.inv_hom_id _) _

instance : (heckeToRanTuples X G ι).toFunctor.Faithful where
  map_injective {A C m n} h := by
    have h' := congrArg ClassicalPrestack.FiberProductPoint.Hom.fst h
    exact HeckePoint.Hom.ext (congrArg RanHeckePoint.Hom.map h')
      (congrArg (fun z : RanHeckePoint.Hom _ _ => z.source.hom) h')
      (congrArg (fun z : RanHeckePoint.Hom _ _ => z.target.hom) h')

instance : (heckeToRanTuples X G ι).toFunctor.Full where
  map_surjective {A C} f := by
    obtain ⟨m, ⟨g, hg⟩, w⟩ := f
    obtain rfl : m.map = g := congrArg Subtype.val w
    have hp (i : ι) : C.points i = (algSpec k).map m.map.op ≫ A.points i := (congrFun hg i).symm
    have h := SchemeTorsor.MapOver.pullIso_idMap_comm m.source m.target
      (ranOffMap m.map m.points_eq) (graphsComplementMap _ A.points C.points hp) _ _
      (ranOffMap_ι _ _) (graphsComplementMap_ι _ _ _ _) (ranOffIso_inv_ι A.points)
      (ranOffIso_inv_ι C.points) ((Iso.comp_inv_eq _).2 (((Iso.eq_inv_comp _).2
        (ranOffMap_comp_ranOffIso m.map hp).symm).trans (Category.assoc _ _ _).symm))
      m.modification_comm
    refine ⟨⟨m.map, hp, m.source, m.target, ?_⟩, rfl⟩
    rw [← ofRan_heckeToRan_modification X G ι A, ← ofRan_heckeToRan_modification X G ι C]
    exact h

instance : (heckeToRanTuples X G ι).toFunctor.EssSurj where
  mem_essImage := by
    rintro ⟨⟨R, T, P, Q, α⟩, ⟨S, x⟩, e, he⟩
    obtain rfl : S = R := ClassicalPrestack.FiberProductPoint.base_eq ⟨_, _, e, he⟩
    have he' : e.hom.1 = 𝟙 S := by
      refine (@IsHomLift.fac' _ _ _ _ (ranStack X).p _ _ _ _ (𝟙 S) e.hom he).trans ?_
      exact (Category.id_comp _).trans (Category.id_comp _)
    obtain rfl : ranOfTuple x = T := by
      have h := e.hom.2
      rw [he'] at h
      exact h.symm.trans ((ranPoints X).map_id_apply S T)
    obtain rfl : e = Iso.refl _ := Iso.ext (CategoryOfElements.ext _ _ _ he')
    exact ⟨.ofRan x P Q α, ⟨eqToIso (congrArg (fun β =>
      ClassicalPrestack.FiberProductPoint.mk (F := ranHeckePoints X G) (G := pointsToRan X ι)
        (RanHeckePoint.mk S (ranOfTuple x) P Q β) (Sigma.mk S x) (Iso.refl _) he)
          (heckeToRan_ofRan_modification X G ι x P Q α))⟩⟩

/-- **The Hecke stack of `ι`-tuples is the base change of the Ran version along `X^ι → Ran(X)`.** -/
theorem isEquivalence_heckeToRanTuples : (heckeToRanTuples X G ι).toFunctor.IsEquivalence where

variable {X G}

/-- **Over a reduced algebra every point of the Ran version comes from a tuple.** -/
theorem exists_heckeToRan_eq (A : RanHeckePoint X G) [IsReduced A.algebra] :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : Nonempty ι) (C : HeckePoint X G ι),
      (heckeToRan X G ι).obj C = A := by
  obtain ⟨R, T, P, Q, α⟩ := A
  obtain ⟨ι, _, _, x, rfl⟩ := exists_ranOfTuple_eq (R := R) T
  exact ⟨ι, _, ‹_›, .ofRan x P Q α, congrArg (RanHeckePoint.mk R (ranOfTuple x) P Q)
    (heckeToRan_ofRan_modification X G ι x P Q α)⟩

end LanglandsStatement

end
