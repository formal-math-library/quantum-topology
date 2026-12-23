import Canon.Lemmas.DerivedGeometry.DGModule.ModuleNerve
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UnitFrames
import Canon.Lemmas.InfinityCat.CoherentSubcategory
import Canon.Lemmas.InfinityCat.CoherentAdjoinBottom
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Single modules over varying algebras as a coherent nerve

Semifree modules over varying semifree algebras, with the families of maps that keep the
position, form a simplicial category.  Its coherent nerve is the part of the family of modules
over the pointed set with one point, so arrows there are studied on strict mapping objects.

## Main definitions and results

* `LanglandsSpectral.singleTuples k`: the simplicial category.
* `LanglandsSpectral.singleNerveIso k`: its coherent nerve is `singleModules k`.
* `LanglandsSpectral.unitSingleFunctor k`: the algebras as modules over themselves.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral

variable (k : Type u) [CommRing k]

/-- A semifree algebra with a semifree module over it. -/
abbrev SingleModule : Type (u + 1) :=
  Σ R : {R : CommDGAlgCat.{u} k // IsSemifree R}, SemifreeModule R.1.obj

variable {k} in
/-- The simplices of maps of tuples that keep the position. -/
def positionMaps (P Q : SingleModule k) :
    (tupleMaps (oneTuple P.1 P.2) (oneTuple Q.1 Q.2) : SSet.{u}).Subcomplex where
  obj _ := {F | ∀ n θ, (F.1.app n θ).indexHom = 𝟙 _}
  map _ _ hF := fun n _ => hF n _

/-- The simplicial category of single modules. -/
def singleTuples : SimplicialSubcategory (SimplicialObject (ModuleTuple.{u} k))
    (SingleModule k) where
  obj P := (oneTuple P.1 P.2).forms
  hom P Q :=
    { obj := fun d => {F | F ∈ (tupleMaps (oneTuple P.1 P.2) (oneTuple Q.1 Q.2)).obj d ∧
        ∀ n θ, (F.app n θ).indexHom = 𝟙 _}
      map := fun f _ hF => ⟨(tupleMaps _ _).map f hF.1, fun n _ => hF.2 n _⟩ }
  id_mem P := ⟨(moduleTuples k).id_mem (oneTuple P.1 P.2), fun _ _ => rfl⟩
  comp_mem {P Q T _ _ _} ha hb :=
    ⟨(moduleTuples k).comp_mem (x := oneTuple P.1 P.2) (y := oneTuple Q.1 Q.2)
      (z := oneTuple T.1 T.2) ha.1 hb.1,
      fun n θ => (congrArg₂ (· ≫ ·) (ha.2 n θ) (hb.2 n θ)).trans (Category.id_comp _)⟩

/-- The single modules among all tuples. -/
def singleTuplesIncl : EnrichedFunctor SSet.{u} (singleTuples k).Obj (moduleTuples k).Obj where
  obj P := oneTuple P.1 P.2
  map _ _ := SSet.Subcomplex.homOfLE (fun _ _ hF => hF.1)
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- Single modules keep the position. -/
theorem mapOfEnriched_singleTuplesIncl_toNFin :
    CoherentNerve.mapOfEnriched (singleTuplesIncl k) ≫ moduleFamilyToNFin k =
      SSet.const (NFin.pt.{u + 1} 1) := by
  ext d T
  let T' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
    (singleTuples k).Obj := T
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun a b f => heq_of_eq ?_
  change (moduleTuplesToFinPtd k).map ((CoherentNerve.underlying
    (T'.comp SSet (singleTuplesIncl k))).map _) = _
  rw [CoherentNerve.underlying_map]
  exact ((T'.map _ _).app (op ⦋0⦌) _).2.2 _ _

/-- The coherent nerve of single modules, among the single modules of the family. -/
def toModuleObjects : SimplicialNerve (singleTuples k).Obj ⟶ singleModules k :=
  SSet.Subcomplex.lift (CoherentNerve.mapOfEnriched (singleTuplesIncl k))
    (range_le_fibre _ _ _ (mapOfEnriched_singleTuplesIncl_toNFin k))

instance : IsIso (toModuleObjects k) := by
  have : ∀ d, IsIso ((toModuleObjects k).app d) := fun d => by
    rw [isIso_iff_bijective]
    refine ⟨fun T T' h => CoherentNerve.comp_injective (G := singleTuplesIncl k) ?_
      (fun _ _ _ _ _ e => Subtype.ext (congrArg Subtype.val e :)) (congrArg Subtype.val h),
      fun x => ?_⟩
    · rintro ⟨R, M⟩ ⟨R', M'⟩ h
      obtain ⟨rfl, -, hM⟩ := SemifreeTuple.mk.inj h
      exact congrArg (Sigma.mk R) (congrFun (eq_of_heq hM) 0)
    let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (moduleTuples k).Obj := x.1
    have hN := (mem_ofSimplex_vertex_iff _ _).1 x.2
    have hex : ∀ a, ∃ P : SingleModule k, S.obj ⟨a⟩ = (singleTuplesIncl k).obj P := by
      intro a
      have h₂ : (S.obj ⟨a⟩).index.card = 1 :=
        congrArg (fun F : ComposableArrows FinPtd.{u + 1} d.unop.len => (F.obj a.down).card) hN
      generalize S.obj ⟨a⟩ = X at h₂
      obtain ⟨alg, ⟨m⟩, obj⟩ := X
      obtain rfl : m = 1 := h₂
      exact ⟨⟨alg, obj 0⟩, congrArg (SemifreeTuple.mk _ _)
        (funext fun i => congrArg obj (Fin.fin_one_eq_zero i))⟩
    choose P hP using hex
    obtain ⟨T, hT⟩ := CoherentNerve.exists_comp_eq (G := singleTuplesIncl k)
      (fun _ _ _ _ _ e => Subtype.ext (congrArg (·.1) e)) S P hP fun a b e s => by
        let F : (sHom ((singleTuplesIncl k).obj (P a)) ((singleTuplesIncl k).obj (P b))).obj e :=
          CoherentNerve.sCast (hP a) (hP b) ((S.map ⟨a⟩ ⟨b⟩).app e s)
        have hk : KeepsPositions F :=
          keepsPositions_sCast (hP a) (hP b) (keepsPositions_of_mem_moduleObjects x a b s)
        refine ⟨⟨F.1, F.2, fun n θ => funext fun i => ?_⟩, rfl⟩
        obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hk n θ i)
        exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
    exact ⟨T, Subtype.ext hT⟩
  exact NatIso.isIso_of_isIso_app _

/-- The single modules of the family are the coherent nerve of their simplicial category. -/
def singleNerveIso : SimplicialNerve (singleTuples k).Obj ≅ (singleModules k : SSet.{u + 1}) :=
  asIso (toModuleObjects k)

/-- The algebras as modules over themselves, among single modules. -/
def unitSingleFunctor : EnrichedFunctor SSet.{u} (semifreeAlgebras k).Obj (singleTuples k).Obj where
  obj R := ⟨R, SemifreeModule.unit (show {R : CommDGAlgCat.{u} k // IsSemifree R} from R).1.obj⟩
  map R S :=
    { app := fun d => ↾fun F =>
        ⟨(((unitFunctor k).map R S).app d F).1, (((unitFunctor k).map R S).app d F).2,
          fun _ _ => rfl⟩
      naturality := fun _ _ _ => rfl }
  map_id R := by
    ext d ⟨⟩
    exact Subtype.ext (congrArg Subtype.val
      (ConcreteCategory.congr_hom (NatTrans.congr_app ((unitFunctor k).map_id R) d) PUnit.unit) :)
  map_comp R S T := by
    ext d p
    exact Subtype.ext (congrArg Subtype.val
      (ConcreteCategory.congr_hom (NatTrans.congr_app ((unitFunctor k).map_comp R S T) d) p) :)

/-- Their nerve is the section of unit modules. -/
theorem unitSingleFunctor_comp :
    CoherentNerve.mapOfEnriched (unitSingleFunctor k) ≫ toModuleObjects k =
      unitObjectsSection k :=
  rfl

variable {k} [Algebra ℚ k]

/-- The mapping objects of single modules are Kan complexes. -/
instance kanComplex_singleTuples (P Q : (singleTuples k).Obj) : SSet.KanComplex (sHom P Q) := by
  have hK : SSet.KanComplex
      (tupleMaps (oneTuple (k := k) P.1 P.2) (oneTuple Q.1 Q.2) : SSet.{u}) :=
    kanComplex_moduleTuples_hom k (oneTuple P.1 P.2) (oneTuple Q.1 Q.2)
  have hc : (positionMaps (k := k) P Q).IsComponentwise := fun d F θ hF n φ => by
    have h₁ := indexHom_restrict k F.1 (𝟙 d) φ
    have h₂ := indexHom_restrict k F.1 (𝟙 d) θ
    rw [Category.id_comp] at h₁ h₂
    refine h₁.trans (h₂.symm.trans ?_)
    refine Eq.trans ?_ (hF (op ⦋0⦌) (𝟙 _))
    exact congrArg (fun φ => (F.1.app (op ⦋0⦌) φ).indexHom) (Category.comp_id θ).symm
  have := hc.kanComplex
  let f : sHom P Q ⟶ (positionMaps (k := k) P Q : SSet.{u}) :=
    { app := fun _ => ↾fun F => ⟨⟨F.1, F.2.1⟩, F.2.2⟩
      naturality := fun _ _ _ => rfl }
  have hi : IsIso f := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    exact ⟨fun _ _ h => Subtype.ext (congrArg (fun z => z.1.1) h),
      fun F => ⟨⟨F.1.1, F.1.2, F.2⟩, rfl⟩⟩
  exact @CoherentNerve.AdjoinBottom.kanComplex_of_isIso _ _ f hi _

end LanglandsSpectral
