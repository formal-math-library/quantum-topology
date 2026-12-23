import Canon.Lemmas.HigherCat.ArrowsOverPoint
import Canon.Lemmas.HigherCat.BarGamma

/-!
# The `Γ`-object of the bar construction along the first indices

The `j`-fold bar construction of a commutative monoid `M`, read along the first `j` entries of
the multi-index and constant in the other entries, gives a `Γ`-object of n-uple simplicial
spaces with discrete levels: its cells of a shape `K` at `⟨1⟩` are the box functions on the
grid of the shape `(K 0, …, K (j - 1))`. It is the symmetric monoidal higher category with one
object and one cell in each dimension below `j`, whose cells of dimension `j` are the elements
of `M`, with only identity cells above them. So, for the natural numbers and four indices, the
identity cell of dimension `j - 1` of an object has an arrow to itself that is not its identity
arrow, for `j = 1`, `2` and `3`: test objects for conditions on the cells over the unit.

## Main definitions and results

* `HigherCat.initIndex j n h`: the functor taking a multi-index to its first `j` entries.
* `HigherCat.barInitGamma j n h`: the `Γ`-object of the bar construction along the first `j`
  indices, as a functor of the monoid.
* `HigherCat.barInitGamma.exists_hom_ne_idHom`, `exists_hom_idHom_ne_idHom`,
  `exists_hom_idHom_idHom_ne_idHom`: for the natural numbers, four indices and `j = 1`, `2`,
  `3`, an arrow other than the identity arrow from an object, from its identity arrow and from
  the identity arrow of that to itself.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- The functor taking a multi-index with `n` entries to its first `j` entries. -/
def initIndex (j n : ℕ) (h : j ≤ n) :
    (Fin n → SimplexCategory) ⥤ (Fin j → SimplexCategory) :=
  Functor.pi' fun i => Pi.eval (fun _ : Fin n => SimplexCategory) (Fin.castLE h i)

/-- The `Γ`-object of the bar construction of a commutative monoid along the first `j` indices,
as a functor of the monoid: the level `K` of its value at `⟨m⟩` is the discrete simplicial set on
the `m`-tuples of box functions on the grid of the shape `(K 0, …, K (j - 1))`. -/
def barInitGamma (j n : ℕ) (h : j ≤ n) :
    AddCommMonCat.{u} ⥤ SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  barMon j ⋙ (Functor.whiskeringLeft _ _ _).obj (initIndex j n h).op ⋙ gammaMonoid

namespace barInitGamma

variable {j n : ℕ}

/-- A level of the value at `⟨1⟩` one of whose first `j` entries is `⦋0⦌` has at most one
simplex in each dimension. -/
theorem subsingleton_obj_obj (M : Type u) [AddCommMonoid M] (h : j ≤ n)
    {K : Fin n → SimplexCategory} (i : Fin j) (hK : (K (Fin.castLE h i)).len = 0)
    (l : SimplexCategoryᵒᵖ) :
    Subsingleton (((((barInitGamma j n h).obj (AddCommMonCat.of M)).obj (1 : ℕ)).obj
      (op K)).obj l) :=
  ⟨fun c c' => funext fun a =>
    (boxSubmonoid.eq_zero_of_len_eq_zero (A := M)
      (m := fun i : Fin j => K (Fin.castLE h i)) (i := i) hK (c a)).trans
    (boxSubmonoid.eq_zero_of_len_eq_zero (A := M)
      (m := fun i : Fin j => K (Fin.castLE h i)) (i := i) hK (c' a)).symm⟩

/-- For the natural numbers a level of the value at `⟨1⟩` whose first `j` entries are `⦋1⦌` has
two distinct vertices. -/
theorem exists_vertex_ne (h : j ≤ n) {K : Fin n → SimplexCategory}
    (hK : ∀ i : Fin j, K (Fin.castLE h i) = ⦋1⦌) :
    ∃ c c₀ : ((((barInitGamma j n h).obj (AddCommMonCat.of ℕ)).obj (1 : ℕ)).obj (op K)) _⦋0⦌,
      c ≠ c₀ := by
  obtain ⟨f, hf⟩ := (boxSubmonoid.eval_corner_bijective (A := ℕ)
    (m := fun i : Fin j => K (Fin.castLE h i)) (funext hK)).2 1
  refine ⟨fun _ => f, fun _ => 0, fun h' => ?_⟩
  have h0 : f = 0 := congrFun h' 0
  rw [h0] at hf
  exact zero_ne_one hf

/-- For the natural numbers and the bar construction along the first of four indices, every
object of the value at `⟨1⟩` has an arrow to itself that is not its identity arrow. -/
theorem exists_hom_ne_idHom (h : 1 ≤ 4) {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
    (hB : B = (barInitGamma 1 4 h).obj (AddCommMonCat.of ℕ)) (x : (B.obj (1 : ℕ)).Obj) :
    ∃ f : ((B.obj (1 : ℕ)).homSpace x x).Obj, f ≠ (B.obj (1 : ℕ)).idHom x := by
  subst hB
  exact exists_hom_ne_idHom_of_subsingleton (n := 3)
    (subsingleton_obj_obj ℕ h (K := (consFunctor 3).obj (⦋0⦌, zeroIndex 3)) 0 rfl)
    (exists_vertex_ne h (K := (consFunctor 3).obj (⦋1⦌, zeroIndex 3)) fun i => by
      fin_cases i
      rfl) x

/-- For the natural numbers and the bar construction along the first two of four indices, the
identity arrow of every object of the value at `⟨1⟩` has an arrow to itself that is not its
identity arrow. -/
theorem exists_hom_idHom_ne_idHom (h : 2 ≤ 4) {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
    (hB : B = (barInitGamma 2 4 h).obj (AddCommMonCat.of ℕ)) (x : (B.obj (1 : ℕ)).Obj) :
    ∃ g : (((B.obj (1 : ℕ)).homSpace x x).homSpace ((B.obj (1 : ℕ)).idHom x)
        ((B.obj (1 : ℕ)).idHom x)).Obj,
      g ≠ ((B.obj (1 : ℕ)).homSpace x x).idHom ((B.obj (1 : ℕ)).idHom x) := by
  subst hB
  exact exists_hom_ne_idHom_of_subsingleton (n := 2)
    (subsingleton_homSpace_obj_obj (n := 3) x x ((consFunctor 2).obj (⦋0⦌, zeroIndex 2))
      (subsingleton_obj_obj ℕ h 0 rfl) (subsingleton_obj_obj ℕ h 1 rfl))
    (exists_vertex_ne_homSpace (n := 3) x x ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))
      (subsingleton_obj_obj ℕ h 0 rfl)
      (exists_vertex_ne h fun i => by
        fin_cases i <;> rfl)) _

/-- For the natural numbers and the bar construction along the first three of four indices,
the identity arrow of the identity arrow of every object of the value at `⟨1⟩` has an arrow to
itself that is not its identity arrow. -/
theorem exists_hom_idHom_idHom_ne_idHom (h : 3 ≤ 4)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
    (hB : B = (barInitGamma 3 4 h).obj (AddCommMonCat.of ℕ)) (x : (B.obj (1 : ℕ)).Obj) :
    ∃ k : ((((B.obj (1 : ℕ)).homSpace x x).homSpace ((B.obj (1 : ℕ)).idHom x)
        ((B.obj (1 : ℕ)).idHom x)).homSpace
        (((B.obj (1 : ℕ)).homSpace x x).idHom ((B.obj (1 : ℕ)).idHom x))
        (((B.obj (1 : ℕ)).homSpace x x).idHom ((B.obj (1 : ℕ)).idHom x))).Obj,
      k ≠ (((B.obj (1 : ℕ)).homSpace x x).homSpace ((B.obj (1 : ℕ)).idHom x)
        ((B.obj (1 : ℕ)).idHom x)).idHom
        (((B.obj (1 : ℕ)).homSpace x x).idHom ((B.obj (1 : ℕ)).idHom x)) := by
  subst hB
  exact exists_hom_ne_idHom_of_subsingleton (n := 1)
    (subsingleton_homSpace_obj_obj (n := 2) _ _ ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))
      (subsingleton_homSpace_obj_obj (n := 3) x x _
        (subsingleton_obj_obj ℕ h 0 rfl) (subsingleton_obj_obj ℕ h 1 rfl))
      (subsingleton_homSpace_obj_obj (n := 3) x x _
        (subsingleton_obj_obj ℕ h 0 rfl) (subsingleton_obj_obj ℕ h 2 rfl)))
    (exists_vertex_ne_homSpace (n := 2) _ _ ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))
      (subsingleton_homSpace_obj_obj (n := 3) x x _
        (subsingleton_obj_obj ℕ h 0 rfl) (subsingleton_obj_obj ℕ h 1 rfl))
      (exists_vertex_ne_homSpace (n := 3) x x _
        (subsingleton_obj_obj ℕ h 0 rfl)
        (exists_vertex_ne h fun i => by
          fin_cases i <;> rfl))) _

end barInitGamma

end HigherCat
