/-
The simplicial functors of the members of a simplex of the operadic nerve.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveFibreOver
import Canon.Lemmas.InfinityCat.OperadicNerveMemberExt
import Canon.Lemmas.InfinityCat.CoherentHorn
import Canon.Lemmas.InfinityCat.CoherentRetract

/-!
# The simplicial functors of the members of a simplex of families

A simplex of the operadic nerve over the pointed set `⟨m⟩` is a simplicial functor `σ` from a
simplicial thickening to the simplicial category of families, all of whose families have `m`
members.  For an index `i < m` the one-member families of the members of index `i` are
retracts of the families of `σ`, and conjugating `σ` by these retractions gives the simplicial
functor of the members of index `i`, which lies over `⟨1⟩`.  More generally one can conjugate
only over an upper part of the linear order; this gives the simplices of a homotopy from `σ`
to its members.

* `OperadicNerve.cylData`: the retract data on `σ` given by an index `i` and a monotone map
  to `{0, 1}`.
* `OperadicNerve.memberSimplex`: the simplicial functor of the members of index `i`.
* `OperadicNerve.eq_of_memberSimplex_eq`: a simplicial functor over `⟨m⟩` is determined by its
  simplicial functors of members.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace InfinityCat

namespace OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

namespace Fam

/-- A family `x` itself, for the value `0`, or the one-member family of its member of index
`j`, for the value `1`. -/
def cylObj (ε : Fin 2) (x : Fam U hC) (j : Fin x.1) : Fam U hC :=
  match ε with
  | 0 => x
  | 1 => singleObj U hC (x.2 j)

/-- The identity of a family, for the value `0`, or the inclusion of the one-member family of
its member of index `j`, for the value `1`. -/
def cylIncl (ε : Fin 2) (x : Fam U hC) (j : Fin x.1) : cylObj ε x j ⟶ x :=
  match ε with
  | 0 => 𝟙 x
  | 1 => memberIncl x j

/-- The identity of a family, for the value `0`, or the morphism to the one-member family of
its member of index `j`, for the value `1`. -/
def cylProj (ε : Fin 2) (x : Fam U hC) (j : Fin x.1) : x ⟶ cylObj ε x j :=
  match ε with
  | 0 => 𝟙 x
  | 1 => memberHom x j

/-- In both cases the family or its member is a retract of the family. -/
theorem cylIncl_comp_cylProj (ε : Fin 2) (x : Fam U hC) (j : Fin x.1) :
    cylIncl ε x j ≫ cylProj ε x j = 𝟙 _ := by
  fin_cases ε
  · exact Category.id_comp _
  · exact memberIncl_comp_memberHom x j

/-- The absorption of the idempotents of the retractions, for a continuous family of
morphisms: if `jy` is the only index that the morphisms of a simplex `w` send to `jz`, then
`w` followed by the retraction of the target for a value `ε'` absorbs the idempotent of the
source for a value `ε ≤ ε'`. -/
theorem sComp_cylProj_absorb {y z : Fam U hC} {d : SimplexCategoryᵒᵖ}
    (w : (sHom y z).obj d) (ε ε' : Fin 2) (hε : ε ≤ ε') (jy : Fin y.1) (jz : Fin z.1)
    (hw : ∀ t i, Hom.index (simplexMap w t) i = some jz ↔ i = jy) :
    CoherentNerve.sComp (CoherentNerve.constSimplex (cylProj ε y jy ≫ cylIncl ε y jy) d)
        (CoherentNerve.sComp w (CoherentNerve.constSimplex (cylProj ε' z jz) d)) =
      CoherentNerve.sComp w (CoherentNerve.constSimplex (cylProj ε' z jz) d) := by
  fin_cases ε
  · change CoherentNerve.sComp (CoherentNerve.constSimplex (𝟙 y ≫ 𝟙 y) d) _ = _
    rw [Category.comp_id, CoherentNerve.constSimplex_id, CoherentNerve.sId_comp]
  · fin_cases ε'
    · exact absurd hε (by decide)
    · exact sComp_memberHom_absorb w jy jz hw

end Fam

section Simplices

variable {m : ℕ} {J : Type u} [LinearOrder J]
  {σ : EnrichedFunctor SSet.{u} (SimplicialThickening J) (Fam U hC)}

/-- The retract data on a simplicial functor `σ` over the pointed set `⟨m⟩` given by an index
`i` and a monotone map `t` to `{0, 1}`: the family `σ a` itself where `t a = 0`, and the
one-member family of its member of index `i` where `t a = 1`. -/
noncomputable def cylData (hσ : IsOver m σ) (i : Fin m) (t : J →o Fin 2) :
    CoherentNerve.RetractData σ where
  obj a := Fam.cylObj (t a) (σ.obj ⟨a⟩) (Fin.cast (hσ.card a).symm i)
  incl a := Fam.cylIncl (t a) (σ.obj ⟨a⟩) (Fin.cast (hσ.card a).symm i)
  proj a := Fam.cylProj (t a) (σ.obj ⟨a⟩) (Fin.cast (hσ.card a).symm i)
  incl_proj a := Fam.cylIncl_comp_cylProj _ _ _
  absorb a b d v := by
    refine Fam.sComp_cylProj_absorb _ (t a) (t b)
      (t.monotone (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0))) _ _
      fun s j => ?_
    rw [hσ.index a b d v s j, Option.some_inj]
    constructor
    · intro h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · rintro rfl
      rfl

/-- The conjugate of a simplicial functor by the retract data of the constant map `0` is the
simplicial functor itself. -/
theorem cylData_functor_zero (hσ : IsOver m σ) (i : Fin m) :
    (cylData hσ i (OrderHom.const J 0)).functor = σ :=
  CoherentNerve.RetractData.functor_eq_self _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- The simplicial functor of the members of index `i` of a simplicial functor over the pointed
set `⟨m⟩`: its objects are the one-member families of the members of index `i`, and its
morphisms are the restrictions to these members. -/
noncomputable def memberSimplex (hσ : IsOver m σ) (i : Fin m) :
    EnrichedFunctor SSet.{u} (SimplicialThickening J) (Fam U hC) :=
  (cylData hσ i (OrderHom.const J 1)).functor

/-- The simplicial functor of the members of index `i` lies over the pointed set `⟨1⟩`. -/
theorem isOver_memberSimplex (hσ : IsOver m σ) (i : Fin m) : IsOver 1 (memberSimplex hσ i) := by
  refine ⟨fun _ => rfl, fun a b d v s j => ?_⟩
  change Fam.Hom.index (Fam.simplexMap (CoherentNerve.sComp
    (CoherentNerve.constSimplex (Fam.memberIncl (σ.obj ⟨a⟩) (Fin.cast (hσ.card a).symm i)) d)
    (CoherentNerve.sComp ((σ.map ⟨a⟩ ⟨b⟩).app d v) (CoherentNerve.constSimplex
      (Fam.memberHom (σ.obj ⟨b⟩) (Fin.cast (hσ.card b).symm i)) d))) s) j = _
  rw [Fam.simplexMap_sComp, Fam.simplexMap_sComp, Fam.simplexMap_constSimplex,
    Fam.simplexMap_constSimplex]
  refine (Fam.Hom.index_comp _ _ _).trans ?_
  change Fam.Hom.index (Fam.simplexMap ((σ.map ⟨a⟩ ⟨b⟩).app d v) s ≫
    Fam.memberHom (σ.obj ⟨b⟩) (Fin.cast (hσ.card b).symm i)) (Fin.cast (hσ.card a).symm i) = _
  rw [Fam.Hom.index_comp, hσ.index a b d v s, Option.bind_some, Fam.index_memberHom]
  exact (if_pos (Fin.ext rfl)).trans (congrArg some (Subsingleton.elim _ _))

/-- A simplicial functor over the pointed set `⟨m⟩` is determined by its simplicial functors of
members. -/
theorem eq_of_memberSimplex_eq
    {σ' : EnrichedFunctor SSet.{u} (SimplicialThickening J) (Fam U hC)}
    (hσ : IsOver m σ) (hσ' : IsOver m σ')
    (h : ∀ i, memberSimplex hσ i = memberSimplex hσ' i) : σ = σ' :=
  CoherentNerve.enrichedFunctor_ext_of_sigma fun a b d v =>
    Fam.sigma_ext_of_members (hσ.card a.as) (hσ.card b.as) (hσ'.card a.as) (hσ'.card b.as) _ _
      (hσ.index a.as b.as d v) (hσ'.index a.as b.as d v) fun i =>
        congrArg (fun F : EnrichedFunctor SSet.{u} (SimplicialThickening J) (Fam U hC) =>
          (⟨F.obj a, F.obj b, (F.map a b).app d v⟩ :
            Σ X Y : Fam U hC, (sHom X Y).obj d)) (h i)

end Simplices

/-- The restriction of a simplicial functor over the pointed set `⟨m⟩` along a monotone map of
linear orders lies over `⟨m⟩`. -/
theorem isOver_comap {m : ℕ} {J K : Type u} [LinearOrder J] [LinearOrder K]
    {σ : EnrichedFunctor SSet.{u} (SimplicialThickening J) (Fam U hC)}
    (hσ : IsOver m σ) (f : K →o J) :
    IsOver m ((SimplicialThickening.functor f).comp SSet σ) :=
  ⟨fun k => hσ.card (f k),
    fun a b d v t i => hσ.index (f a) (f b) d (CoherentNerve.Chains.push f v) t i⟩

end OperadicNerve

end InfinityCat
