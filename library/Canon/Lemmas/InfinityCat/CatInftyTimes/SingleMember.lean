import Canon.Lemmas.InfinityCat.CatInftyTimes.Product
import Canon.Lemmas.InfinityCat.CoherentSubcategory

/-!
# Infinity-categories as families with one member

An infinity-category is a family with one member.  This identifies the infinity-category of
infinity-categories with the fibre of the Cartesian operad over the pointed set with one point
besides the base point.

## Main definitions and results

* `InfinityCat.CatInftyTimes.single`: the map to the Cartesian operad, injective on simplices.
* `InfinityCat.CatInftyTimes.range_single_le`, `InfinityCat.CatInftyTimes.exists_single_eq`: its
  image is the fibre.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

noncomputable section

namespace InfinityCat

namespace CatFamily

/-- Restriction of the simplices of a simplicial set of maps along a map. -/
def restrictSource {A B : SSet.{u}} (f : A ⟶ B) (Y : SSet.{u}) : sHom B Y ⟶ sHom A Y where
  app d := ↾fun s =>
    { app := fun c g => f.app c ≫ Functor.HomObj.app s c g
      naturality := fun {c c'} g h => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        exact (congrArg (evalSimplex s c' _) (NatTrans.naturality_apply f g x)).trans
          (ConcreteCategory.congr_hom (Functor.HomObj.naturality s g h) (f.app c x)) }
  naturality _ _ _ := rfl

/-- Restriction along a map keeps the simplices of the cores. -/
theorem restrictSource_mem_core {A B : SSet.{u}} (f : A ⟶ B) {Y : SSet.{u}}
    {d : SimplexCategoryᵒᵖ} {s : (sHom B Y).obj d} (hs : s ∈ (core (sHom B Y)).obj d) :
    (restrictSource f Y).app d s ∈ (core (sHom A Y)).obj d := fun e => by
  refine isInvertibleEdge_of_edge_eq ?_ ((hs e).map (restrictSource f Y))
  exact NatTrans.naturality_apply (restrictSource f Y) e.op s

/-- An infinity-category as a family with one member. -/
def singleObj (C : CatObj.{u}) : CatFamily.{u} :=
  ⟨1, fun _ => C⟩

/-- The product of the members of a family with one member, projected to this member. -/
def singleProj (C : CatObj.{u}) (j : Fin 1) :
    (singleObj C).inputs (fun i => some i) j ⟶ C.carrier :=
  piSSetProj (X := fun i : {i : Fin 1 // some i = some j} => (singleObj C).member i.1) ⟨j, rfl⟩

/-- The action on mapping spaces. -/
def singleMap (C D : CatObj.{u}) :
    (CatObj.mappingSpace C D : SSet.{u}) ⟶ mapObj (singleObj C) (singleObj D) where
  app d := ↾fun s => ⟨fun i => some i, fun j =>
    ⟨(restrictSource (singleProj C j) D.carrier).app d s.1, restrictSource_mem_core _ s.2⟩⟩
  naturality _ _ _ := rfl

/-- An infinity-category as a family with one member, as a simplicial functor. -/
def single : EnrichedFunctor SSet.{u} CatObj.{u} CatFamily.{u} where
  obj := singleObj
  map := singleMap
  map_id X := by
    ext d ⟨⟩
    exact mapObj_ext rfl fun j c f x => rfl
  map_comp X Y Z := by
    ext d ⟨s, t⟩
    exact mapObj_ext rfl fun j c f x => rfl

theorem singleMap_injective (C D : CatObj.{u}) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((singleMap C D).app d) := by
  intro s t h
  refine Subtype.ext (Functor.functorHom_ext fun c f => ?_)
  ext x
  have h' := congrFun (eq_of_heq (Sigma.mk.inj h).2) (0 : Fin 1)
  exact congrArg (fun r => evalSimplex r.1 c f fun _ => x) h'

/-- A simplex of a mapping space of families with one member that is not over the constant map
is a simplex of the mapping space of the members. -/
theorem exists_singleMap_eq {C D : CatObj.{u}} {d : SimplexCategoryᵒᵖ}
    (s : (mapObj (singleObj C) (singleObj D)).obj d) (h : ∃ i, s.1 i ≠ none) :
    ∃ t, (singleMap C D).app d t = s := by
  obtain ⟨α, s⟩ := s
  obtain rfl : α = fun i : Fin 1 => some i := by
    obtain ⟨i, hi⟩ := h
    funext j
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hi
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
    exact Eq.trans hk (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  refine ⟨⟨(restrictSource (piSSetLift fun _ => 𝟙 C.carrier) D.carrier).app d (s (0 : Fin 1)).1,
    restrictSource_mem_core _ (s (0 : Fin 1)).2⟩, mapObj_ext rfl fun j c f x => ?_⟩
  obtain rfl : (0 : Fin 1) = j := Subsingleton.elim (α := Fin 1) _ _
  refine congrArg (evalSimplex (s (0 : Fin 1)).1 c f) (funext fun q => ?_)
  obtain rfl : ⟨(0 : Fin 1), rfl⟩ = q := Subtype.ext (Subsingleton.elim (α := Fin 1) _ _)
  rfl

/-- The first component of a transported simplex. -/
theorem index_sCast {X Y X' Y' : CatFamily.{u}} (hX : X' = X) (hY : Y' = Y)
    {d : SimplexCategoryᵒᵖ} (s : (sHom X' Y').obj d) (h : ∃ i, Sigma.fst s i ≠ none) :
    ∃ i, Sigma.fst (CoherentNerve.sCast hX hY s) i ≠ none := by
  subst hX hY
  exact h

theorem exists_singleObj_eq (X : CatFamily.{u}) (h : X.card = 1) : ∃ C, X = singleObj C := by
  obtain ⟨n, X⟩ := X
  obtain rfl : n = 1 := h
  exact ⟨X 0, congrArg (Sigma.mk 1) (funext fun i => congrArg X (Subsingleton.elim _ _))⟩

open CoherentNerve in
/-- A coherent diagram of families with one member in which no map of the index sets is constant at
the base point is a coherent diagram of infinity-categories. -/
theorem exists_comp_single_eq {J : Type u} [LinearOrder J]
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening J) CatFamily.{u})
    (h₀ : ∀ a, card (S.obj ⟨a⟩) = 1) (h₁ : ∀ (a b : J) (h : a ≤ b),
      ∃ i, index ((CoherentNerve.underlying S).map (edgePath a b h)) i ≠ none) :
    ∃ U : EnrichedFunctor SSet.{u} (SimplicialThickening J) CatObj.{u},
      U.comp SSet single = S := by
  choose C hC using fun a => exists_singleObj_eq _ (h₀ a)
  refine exists_comp_eq singleMap_injective S C hC fun a b d s =>
    exists_singleMap_eq _ (index_sCast (hC a) (hC b) _ ?_)
  let p : SimplicialThickening.mk a ⟶ ⟨b⟩ :=
    (show ComposableArrows _ d.unop.len from s).obj 0
  let e : edgePath a b (SimplicialThickening.Path.le p) ⟶ p := ⟨⟨⟨fun t ht => by
    rcases ht with rfl | rfl
    exacts [p.left, p.right]⟩⟩⟩
  have h := map_underlying_eq_of_hom isConstantOnEdges_indexFunctor S e
  obtain ⟨i, hi⟩ := h₁ a b (SimplicialThickening.Path.le p)
  have h' : index ((CoherentNerve.underlying S).map p) i ≠ none :=
    (congrFun h i).symm.trans_ne hi
  have hp : (Chains a b).map (SimplexCategory.const ⦋0⦌ d.unop 0).op s = homEquiv' _ _ p :=
    ComposableArrows.ext₀ rfl
  rw [underlying_map, ← hp, NatTrans.naturality_apply] at h'
  exact ⟨i, h'⟩

end CatFamily

namespace CatInftyTimes

open CatFamily CoherentNerve

/-- The map from the infinity-category of infinity-categories to the Cartesian operad that takes an
infinity-category to the family with this one member. -/
def single : CatInfty.{u} ⟶ CatInftyTimes.{u} :=
  mapOfEnriched CatFamily.single

theorem single_app_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective (single.{u}.app d) :=
  comp_injective (G := CatFamily.single)
    (fun _ _ h => congrFun (eq_of_heq (Sigma.mk.inj h).2) (0 : Fin 1)) singleMap_injective

/-- The families with one member lie over the pointed set with one point besides the base point. -/
theorem range_single_le : Subcomplex.range single.{u} ≤ underlying proj := by
  rintro ⟨d⟩ _ ⟨U, rfl⟩
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const d ⦋0⦌ 0, ?_⟩
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  rfl

/-- The simplices over the pointed set with one point besides the base point have families with one
member and maps that are not constant at the base point. -/
theorem index_ne_none {n : ℕ} {S : CatInftyTimes.{u} _⦋n⦌}
    (hS : S ∈ (underlying proj.{u}).obj (op ⦋n⦌)) :
    (∀ a, card (EnrichedFunctor.obj S ⟨a⟩) = 1) ∧ ∀ (a b : ULift.{u} (Fin (n + 1))) (h : a ≤ b),
      ∃ i, index ((CoherentNerve.underlying S).map (edgePath a b h)) i ≠ none := by
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hS
  have key : ∀ K : ComposableArrows FinPtd.{u + 1} n, NFin.map f.op (NFin.pt 1) = K →
      (∀ i, FinPtd.card (K.obj i) = 1) ∧ ∀ (i j : Fin (n + 1)) (h : i ≤ j),
        ∃ x, (K.map (homOfLE h) : Fin _ → Option (Fin _)) x ≠ none := by
    rintro _ rfl
    exact ⟨fun _ => rfl, fun i j h => ⟨(0 : Fin 1), Option.some_ne_none _⟩⟩
  obtain ⟨h₀, h₁⟩ := key _ hf
  exact ⟨fun a => h₀ a.down, fun a b h => h₁ a.down b.down h⟩

/-- **The fibre of the Cartesian operad** over the pointed set with one point besides the base point
consists of the families with one member. -/
theorem exists_single_eq {n : ℕ} {S : CatInftyTimes.{u} _⦋n⦌}
    (hS : S ∈ (underlying proj.{u}).obj (op ⦋n⦌)) : ∃ U, single.app (op ⦋n⦌) U = S :=
  let ⟨h₀, h₁⟩ := index_ne_none hS
  exists_comp_single_eq S h₀ h₁

end CatInftyTimes

end InfinityCat
