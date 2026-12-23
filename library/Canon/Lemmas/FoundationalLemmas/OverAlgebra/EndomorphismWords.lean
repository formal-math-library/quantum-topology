import Canon.Lemmas.InfinityCat.BMInert
import Canon.Lemmas.SSet.NerveCocartesianEdge

/-!
# Operations on one set over the bimodule operad

For a type `V` the category `EndWord V` has the objects of `BM^⊗`, each letter standing for a
copy of `V`, and as maps the maps of `BM^⊗` with, at each output letter, a function to `V` from
the families of elements of `V` indexed by its fibre.  It is the coloured operad of `BM^⊗` times
the operad of operations on `V`: an algebra in a colour `a` is a monoid structure on `V` and a
module is an action.  A monoid `G`, acting on itself from both sides, is the section
`EndWord.multiplication G`; multiplication is done in the order of each fibre.

* `FoundationalLemmas.OverAlgebra.EndWord.existsUnique_of_inert`: a map over an inert one all of
  whose
  operations are bijective is coCartesian over pointed finite sets.
* `FoundationalLemmas.OverAlgebra.EndWord.multiplication_inert`: those of the section over inert
  maps are so.
-/

open CategoryTheory

noncomputable section

namespace FoundationalLemmas.OverAlgebra

/-- A word of `BM^⊗` every letter of which stands for `V`. -/
structure EndWord (V : Type) where
  /-- The word. -/
  word : BM

namespace EndWord

variable {V : Type}

/-- A map of words with an operation on `V` for each output letter. -/
structure Hom (X Y : EndWord V) where
  /-- The map of words. -/
  map : X.word ⟶ Y.word
  /-- The operation at each output letter, on the values at the letters of its fibre. -/
  oper : ∀ j, (∀ i, map.toAss.toFun i = some j → V) → V

/-- Maps with equal maps of words and equal operations are equal. -/
theorem Hom.ext_of_eq {X Y : EndWord V} {f g : Hom X Y} (h : f.map = g.map)
    (h' : ∀ j x, f.oper j x = g.oper j fun i hi => x i (h ▸ hi)) : f = g := by
  obtain ⟨α, φ⟩ := f
  obtain ⟨β, ψ⟩ := g
  obtain rfl : α = β := h
  congr 1
  funext j x
  exact h' j x

/-- The index map of a composite sends a letter where the two index maps send it. -/
theorem toFun_comp {x y z : BM} (f : x ⟶ y) (g : y ⟶ z) {i : Fin x.n} {j : Fin y.n}
    (h : f.toAss.toFun i = some j) : (f ≫ g).toAss.toFun i = g.toAss.toFun j :=
  congrArg g.toAss.toFinPointed.hom.toFun h

/-- Words on `V` with operations as maps, composed by substitution. -/
instance : Category.{0} (EndWord V) where
  Hom := Hom
  id _ := ⟨𝟙 _, fun j x => x j rfl⟩
  comp f g := ⟨f.map ≫ g.map, fun k x => g.oper k fun j hj =>
    f.oper j fun i hi => x i ((toFun_comp _ _ hi).trans hj)⟩
  id_comp _ := Hom.ext_of_eq (Category.id_comp _) fun _ _ => rfl
  comp_id _ := Hom.ext_of_eq (Category.comp_id _) fun _ _ => rfl
  assoc _ _ _ := Hom.ext_of_eq (Category.assoc _ _ _) fun _ _ => rfl

variable (V) in
/-- The word of an object. -/
def forget : EndWord V ⥤ BM where
  obj X := X.word
  map f := f.map

/-- Over an inert map, a map with bijective operations is coCartesian over pointed finite sets. -/
theorem existsUnique_of_inert {X Y : EndWord V} (f : X ⟶ Y)
    (hf : FinPointed.inert ((BM.toAss ⋙ Ass.toFinPointed).map f.map))
    (hop : ∀ j, Function.Bijective (f.oper j)) ⦃Z : EndWord V⦄ (g : X ⟶ Z)
    (w : (forget V ⋙ BM.toAss ⋙ Ass.toFinPointed).obj Y ⟶
      (forget V ⋙ BM.toAss ⋙ Ass.toFinPointed).obj Z)
    (hw : (forget V ⋙ BM.toAss ⋙ Ass.toFinPointed).map f ≫ w =
      (forget V ⋙ BM.toAss ⋙ Ass.toFinPointed).map g) :
    ∃! h : Y ⟶ Z, (forget V ⋙ BM.toAss ⋙ Ass.toFinPointed).map h = w ∧ f ≫ h = g := by
  obtain ⟨h, ⟨hh, hfh⟩, hu⟩ := SSet.BMInert.bm_isCoCartesian_of_inert f.map hf g.map w hw
  choose pre hfib hpre hlo hhi using
    SSet.BMInert.fibre_eq_singleton_of_inert f.map hf
  have hsome : ∀ i k, g.map.toAss.toFun i = some k →
      ∃ j, f.map.toAss.toFun i = some j ∧ h.toAss.toFun j = some k := by
    intro i k hi
    rw [← hfh] at hi
    cases hj : f.map.toAss.toFun i with
    | none =>
      have : (f.map ≫ h).toAss.toFun i = none :=
        (congrArg h.toAss.toFinPointed.hom.toFun hj).trans h.toAss.toFinPointed.hom.map_point
      exact absurd (hi.symm.trans this) (by simp)
    | some j => exact ⟨j, rfl, (toFun_comp _ _ hj).symm.trans hi⟩
  choose out hout₁ hout₂ using hsome
  let e := fun j => Equiv.ofBijective (f.oper j) (hop j)
  refine ⟨⟨h, fun k y => g.oper k fun i hi =>
    (e (out i k hi)).symm (y (out i k hi) (hout₂ i k hi)) i (hout₁ i k hi)⟩,
    ⟨hh, Hom.ext_of_eq hfh fun k x => ?_⟩, ?_⟩
  · refine congrArg (g.oper k) (funext fun i => funext fun hi => ?_)
    exact congrFun (congrFun ((e _).symm_apply_apply _) i) _
  · rintro h' ⟨hw', rfl⟩
    obtain rfl : h = h'.map := (hu h'.map ⟨hw', rfl⟩).symm
    refine Hom.ext_of_eq rfl fun k y => ?_
    refine congrArg (h'.oper k) (funext fun j => funext fun hj => ?_)
    refine ((e j).apply_symm_apply (y j hj)).symm.trans
      (congrArg (f.oper j) (funext fun i => funext fun hi => ?_))
    have key : ∀ (j' : Fin Y.word.n) (h1 : f.map.toAss.toFun i = some j')
        (h2 : h'.map.toAss.toFun j' = some k),
        (e j).symm (y j hj) i hi = (e j').symm (y j' h2) i h1 := by
      intro j' h1 h2
      obtain rfl : j = j' := Option.some_injective _ (hi.symm.trans h1)
      rfl
    exact key _ _ _

section Multiplication

variable (G : Type) [Monoid G]

/-- The product of the values on a fibre, in its order. -/
def fibreProd {x y : BM} (f : x ⟶ y) (j : Fin y.n)
    (v : ∀ i, f.toAss.toFun i = some j → G) : G :=
  ((f.toAss.fibre j).map fun i => if h : f.toAss.toFun i = some j then v i h else 1).prod

/-- A monoid as a bimodule over itself: every operation is the product in the order of the
fibre. -/
def multiplication : BM ⥤ EndWord G where
  obj x := ⟨x⟩
  map f := ⟨f, fibreProd G f⟩
  map_id x := Hom.ext_of_eq rfl fun j v => by
    change fibreProd G (𝟙 x) j v = v j rfl
    change ([j].map fun i => if h : (𝟙 x : x ⟶ x).toAss.toFun i = some j then v i h else 1).prod
      = v j rfl
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact dif_pos rfl
  map_comp {x y z} f g := Hom.ext_of_eq rfl fun k v => by
    change fibreProd G (f ≫ g) k v = fibreProd G g k fun j hj =>
      fibreProd G f j fun i hi => v i ((toFun_comp f g hi).trans hj)
    change (((g.toAss.fibre k).flatMap f.toAss.fibre).map _).prod = _
    rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
    have hj' := (g.toAss.mem_fibre j k).1 hj
    rw [dif_pos hj']
    refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
    have hi' := (f.toAss.mem_fibre i j).1 hi
    rw [dif_pos hi', dif_pos ((toFun_comp f g hi').trans hj')]

/-- The multiplication lies over `BM^⊗`. -/
theorem multiplication_forget : multiplication G ⋙ forget G = 𝟭 BM := rfl

/-- Over an inert map every operation of the multiplication is bijective: it reads off the one
letter of the fibre. -/
theorem multiplication_inert {x y : BM} (f : x ⟶ y)
    (hf : FinPointed.inert ((BM.toAss ⋙ Ass.toFinPointed).map f)) (j : Fin y.n) :
    Function.Bijective (((multiplication G).map f).oper j) := by
  obtain ⟨i, hfib, hi, -, -⟩ := SSet.BMInert.fibre_eq_singleton_of_inert f hf j
  have hprod : ∀ v : ∀ i, f.toAss.toFun i = some j → G, fibreProd G f j v = v i hi := fun v => by
    rw [fibreProd, hfib, List.map_singleton, List.prod_singleton, dif_pos hi]
  have hop : ∀ v, ((multiplication G).map f).oper j v = v i hi := hprod
  have honly : ∀ i', f.toAss.toFun i' = some j → i' = i := fun i' h =>
    List.mem_singleton.1 (hfib ▸ (f.toAss.mem_fibre i' j).2 h)
  refine ⟨fun v w h => funext fun i' => funext fun h' => ?_, fun a => ⟨fun _ _ => a, hop _⟩⟩
  obtain rfl := honly i' h'
  exact ((hop v).symm.trans h).trans (hop w)

end Multiplication

end EndWord

end FoundationalLemmas.OverAlgebra
