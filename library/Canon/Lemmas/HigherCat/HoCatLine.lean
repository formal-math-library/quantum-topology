import Canon.Lemmas.HigherCat.HoCatDiscrete
import Canon.Lemmas.HigherCat.HoCatMonoid
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# The even and odd lines: a symmetric monoidal homotopy category with automorphisms

The even and the odd line, each with the two signs as its automorphisms and no other morphisms,
form a category; the tensor product adds the degrees of lines and the signs of morphisms. This
category is a commutative monoid in categories, so its nerve is a simplicial commutative monoid
`lineChains` and gives a `Γ`-object `lineGamma` of simplicial spaces with discrete levels.

The homotopy category of the value of `lineGamma` at `⟨1⟩` is the category of the two lines:
every morphism is an automorphism and is determined by its sign (`lineHom_ext`). It carries a
monoidal structure `lineMonoidal` and two symmetries: `lineSymmetric`, with symmetry of sign
`0`, which is the structure of the commutative monoid, and `lineSuperSymmetric`, with the sign
of the Koszul rule, in which the symmetry of the odd line with itself is not the identity.
Unlike the homotopy categories of commutative monoids these are not determined by their
objects, so they test conditions on the morphisms of a symmetric monoidal structure on a
homotopy category.

## Main definitions and results

* `HigherCat.lineChains`, `HigherCat.lineGamma`: the simplicial commutative monoid and the
  `Γ`-object of the lines.
* `HigherCat.lineSgn i f`: the sign at the entry `i` of a morphism of the homotopy category of
  a value of `lineGamma`; `HigherCat.lineSgn_map`: its behaviour under the morphisms of `Γ`.
* `HigherCat.lineLoop p s`: the automorphism with sign `s`;
  `HigherCat.exists_eq_eqToHom_comp_lineLoop`, `HigherCat.lineHom_ext`: morphisms of lines are
  automorphisms determined by their signs.
* `HigherCat.lineMonoidal`, `HigherCat.lineSymmetric`, `HigherCat.lineSuperSymmetric`: the
  monoidal structure and the two symmetries.
* `HigherCat.lineTensorIso`, `HigherCat.lineUnitIso`: the comparison of the tensor product and
  the unit with the `Γ`-object.
-/

namespace HigherCat

open CategoryTheory MonoidalCategory Simplicial Opposite NUpleSimplicialSpace

/-! ### The Γ-object of the even and odd lines -/

/-- The additive functions of pairs of elements of `{0, …, l}` with values in the integers
modulo `2`: the functions `d` with `d i j + d j k = d i k`. They label the edges of the
standard `l`-simplex by signs, compatibly with composition. -/
def signCocycles (l : ℕ) : AddSubmonoid (Fin (l + 1) → Fin (l + 1) → ZMod 2) where
  carrier := {d | ∀ i j k, d i j + d j k = d i k}
  zero_mem' := fun _ _ _ => add_zero _
  add_mem' := fun {d d'} hd hd' i j k => by
    change (d i j + d' i j) + (d j k + d' j k) = d i k + d' i k
    rw [← hd i j k, ← hd' i j k]
    exact add_add_add_comm _ _ _ _

/-- The simplicial commutative monoid whose `l`-simplices are the pairs of a degree, an integer
modulo `2`, and an additive labelling of the edges of the standard `l`-simplex by signs. It is
the nerve of the category with two objects, the even and the odd line, in which each object has
the two signs as its automorphisms and there are no other morphisms; the addition is the tensor
product of lines. -/
def lineChains : SimplexCategoryᵒᵖ ⥤ AddCommMonCat.{0} where
  obj l := AddCommMonCat.of (ZMod 2 × signCocycles l.unop.len)
  map θ := AddCommMonCat.ofHom (AddMonoidHom.prodMap (AddMonoidHom.id (ZMod 2))
    { toFun := fun d => ⟨fun i j => d.1 (θ.unop.toOrderHom i) (θ.unop.toOrderHom j),
        fun _ _ _ => d.2 _ _ _⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl })
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The Γ-object of the even and odd lines: its value at `⟨m⟩` is the simplicial space with
discrete levels whose `l`-simplices are the `m`-tuples of `l`-simplices of `lineChains`. -/
def lineGamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1) :=
  gammaMonoid.obj ((Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ lineChains)

/-- The simplicial set of `m`-tuples of simplices of `lineChains`. -/
def lineTuples (m : ℕ) : SSet.{0} :=
  lineChains ⋙ gammaSet.flip.obj m

/-- The map of simplicial sets of tuples given by a morphism of `Γ`. -/
def lineTuplesMap {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m') :
    lineTuples m ⟶ lineTuples m' :=
  Functor.whiskerLeft lineChains (gammaSet.flip.map g)

/-- The value of the Γ-object of the lines at `⟨m⟩` is the simplicial space with discrete
levels of the simplicial set of `m`-tuples. -/
theorem lineGamma_obj (m : ℕ) : lineGamma.obj m = discreteSpace.obj (lineTuples m) :=
  rfl

/-- The Γ-object of the lines sends a morphism of `Γ` to the map of simplicial spaces with
discrete levels of the map of tuples. -/
theorem lineGamma_map {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m') :
    lineGamma.map g = discreteSpace.map (lineTuplesMap g) :=
  rfl

/-! ### Signs of morphisms -/

/-- The sign of an edge of the nerve of the lines: the label of the edge from `0` to `1`. -/
def lineEdgeSign : ZMod 2 × signCocycles 1 →+ ZMod 2 where
  toFun x := x.2.1 0 1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The functor from the homotopy category of the value at `⟨m⟩` of the Γ-object of the lines
to the group of signs, taken as a category with one object: the class of an arrow, a tuple of
edges, goes to the sign of its entry number `i`. -/
noncomputable def lineSign (m : ℕ) (i : Fin m) :
    hoCat (lineGamma.obj m) ⥤ SingleObj (Multiplicative (ZMod 2)) :=
  discreteSpace.hoCatLift (lineTuples m) (fun _ => SingleObj.star _)
    (fun _ _ e => Multiplicative.ofAdd (lineEdgeSign (e.edge i)))
    (fun x => by
      have h := (x i).2.2 0 0 0
      have h0 : (x i).2.1 0 0 = 0 := by simpa using h
      exact congrArg Multiplicative.ofAdd h0)
    (fun x y z e₀₁ e₁₂ e₀₂ c => by
      have h := (c.simplex i).2.2 0 1 2
      rw [← c.d₂, ← c.d₀, ← c.d₁]
      exact congrArg Multiplicative.ofAdd ((add_comm _ _).trans h))

/-- The sign at the entry `i` of a morphism of the homotopy category of the value at `⟨m⟩` of
the Γ-object of the lines, an integer modulo `2`. -/
noncomputable def lineSgn {m : ℕ} (i : Fin m) {p q : hoCat (lineGamma.obj m)} (f : p ⟶ q) :
    ZMod 2 :=
  Multiplicative.toAdd ((lineSign m i).map f)

section Sgn

variable {m : ℕ} (i : Fin m)

/-- The sign of an identity is `0`. -/
theorem lineSgn_id (p : hoCat (lineGamma.obj m)) : lineSgn i (𝟙 p) = 0 :=
  congrArg Multiplicative.toAdd ((lineSign m i).map_id p)

/-- The sign of a composite is the sum of the signs. -/
theorem lineSgn_comp {p q r : hoCat (lineGamma.obj m)} (f : p ⟶ q) (g : q ⟶ r) :
    lineSgn i (f ≫ g) = lineSgn i f + lineSgn i g :=
  (congrArg Multiplicative.toAdd ((lineSign m i).map_comp f g)).trans (add_comm _ _)

/-- The sign of a transport isomorphism is `0`. -/
theorem lineSgn_eqToHom {p q : hoCat (lineGamma.obj m)} (h : p = q) :
    lineSgn i (eqToHom h) = 0 := by
  subst h
  exact lineSgn_id i p

/-- The sign of a transport isomorphism is `0`. -/
theorem lineSgn_eqToIso_hom {p q : hoCat (lineGamma.obj m)} (h : p = q) :
    lineSgn i (eqToIso h).hom = 0 :=
  lineSgn_eqToHom i h

/-- The sign of the inverse of a transport isomorphism is `0`. -/
theorem lineSgn_eqToIso_inv {p q : hoCat (lineGamma.obj m)} (h : p = q) :
    lineSgn i (eqToIso h).inv = 0 :=
  lineSgn_eqToHom i h.symm

/-- The sign of the class of an arrow is the sign of its underlying edge. -/
theorem lineSgn_homMk {x y : (lineTuples m) _⦋0⦌}
    (a : ((discreteSpace.obj (lineTuples m)).homSpace x y).Obj) :
    lineSgn i (hoCat.homMk (X := lineGamma.obj m) a) =
      lineEdgeSign ((discreteSpace.homObjEquiv (lineTuples m) x y a).edge i) := by
  unfold lineSgn lineSign
  exact congrArg Multiplicative.toAdd (discreteSpace.hoCatLift_map_homMk (lineTuples m) _ _ _ _ a)

end Sgn

/-- Pushing forward along a map of pointed sets is additive in the tuple. -/
theorem gammaPush_add {M : Type} [AddCommMonoid M] {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1))
    (a b : Fin m → M) : gammaPush f (a + b) = gammaPush f a + gammaPush f b := by
  funext j
  simp only [gammaPush, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The signs of the image of a morphism under the functor induced by a morphism `g` of `Γ`
are the push-forward along `g` of its signs: the sign at `j` is the sum of the signs at the
elements sent to `j`. -/
theorem lineSgn_map {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m') (j : Fin m')
    {p q : hoCat (lineGamma.obj m)} (f : p ⟶ q) :
    lineSgn j ((hoCat.map (lineGamma.map g)).map f) =
      gammaPush g.hom.toFun (fun i => lineSgn i f) j := by
  refine hoCat.hom_induction (X := lineGamma.obj m)
    (P := fun {x y} f => lineSgn j ((hoCat.map (lineGamma.map g)).map f) =
      gammaPush g.hom.toFun (fun i => lineSgn i f) j) (fun x => ?_) (fun {x y z} f a ih => ?_) f
  · rw [CategoryTheory.Functor.map_id, lineSgn_id]
    simp [gammaPush, lineSgn_id]
  · rw [CategoryTheory.Functor.map_comp]
    rw [lineSgn_comp]
    rw [ih]
    rw [hoCat.map_map_homMk]
    have h₁ : (fun i => lineSgn i (f ≫ hoCat.homMk a)) =
        (fun i => lineSgn i f) + fun i => lineSgn i (hoCat.homMk a) :=
      funext fun i => lineSgn_comp i f (hoCat.homMk a)
    rw [h₁, gammaPush_add]
    refine congrArg (gammaPush g.hom.toFun (fun i => lineSgn i f) j + ·) ?_
    refine (lineSgn_homMk j _).trans ?_
    have h₂ := congrFun (gammaPush_map lineEdgeSign g.hom.toFun
      (discreteSpace.homObjEquiv (lineTuples m) y z a).edge) j
    have h₃ : (fun i => lineSgn i (hoCat.homMk (X := lineGamma.obj m) a)) =
        lineEdgeSign ∘ (discreteSpace.homObjEquiv (lineTuples m) y z a).edge :=
      funext fun i => lineSgn_homMk i a
    rw [h₃, ← h₂]
    exact congrArg (fun e : (lineTuples m').Edge _ _ => lineEdgeSign (e.edge j))
      (discreteSpace.homObjEquiv_homSpaceMap (N := lineTuples m) y z (lineTuplesMap g) a)

/-! ### Loops and the normal form of morphisms -/

/-- An additive labelling vanishes on the pairs `(i, i)`. -/
theorem signCocycles.apply_self {l : ℕ} (d : signCocycles l) (i : Fin (l + 1)) : d.1 i i = 0 := by
  simpa using d.2 i i i

/-- An additive labelling is symmetric, since signs are their own opposites. -/
theorem signCocycles.apply_symm {l : ℕ} (d : signCocycles l) (i j : Fin (l + 1)) :
    d.1 j i = d.1 i j := by
  have h := d.2 i j i
  rw [signCocycles.apply_self] at h
  have key : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
  exact key _ _ h

/-- The only additive labelling of the standard `0`-simplex is zero. -/
theorem signCocycles.eq_zero (d : signCocycles 0) : d = 0 :=
  Subtype.ext (funext fun i => funext fun j => by
    have hj : j = i := Fin.ext (by have := j.2; have := i.2; omega)
    rw [hj]
    exact signCocycles.apply_self d i)

/-- The additive labelling with value `c i + c j` at `(i, j)`, for a labelling `c` of the
vertices. -/
def signCoboundary {l : ℕ} (c : Fin (l + 1) → ZMod 2) : signCocycles l :=
  ⟨fun i j => c i + c j, fun i j k => by
    have key : ∀ a b e : ZMod 2, a + b + (b + e) = a + e := by decide
    exact key _ _ _⟩

/-- An additive labelling of the standard `1`-simplex is determined by its value at `(0, 1)`. -/
theorem signCocycles.eq_signCoboundary (d : signCocycles 1) :
    d = signCoboundary ![0, d.1 0 1] := by
  refine Subtype.ext (funext fun i => funext fun j => ?_)
  have key : ∀ a : ZMod 2, a + a = 0 := by decide
  fin_cases i <;> fin_cases j
  · exact (signCocycles.apply_self d 0).trans (add_zero _).symm
  · exact (zero_add _).symm
  · exact (signCocycles.apply_symm d 0 1).trans (add_zero _).symm
  · exact (signCocycles.apply_self d 1).trans (key _).symm

/-- Two vertices of the simplicial set of tuples with the same degrees are equal. -/
theorem lineTuples_vertex_ext {m : ℕ} {x y : (lineTuples m) _⦋0⦌}
    (h : ∀ i, (x i).1 = (y i).1) : x = y :=
  funext fun i => Prod.ext (h i)
    ((signCocycles.eq_zero _).trans (signCocycles.eq_zero _).symm)

/-- The edge from a line to itself with sign `s`. -/
def lineLoopEdge (x : (lineTuples 1) _⦋0⦌) (s : ZMod 2) : (lineTuples 1).Edge x x :=
  SSet.Edge.mk (fun i => ((x i).1, signCoboundary ![0, s]))
    (lineTuples_vertex_ext fun _ => rfl) (lineTuples_vertex_ext fun _ => rfl)

/-- The automorphism with sign `s` of an object of the homotopy category of the lines. -/
noncomputable def lineLoop (p : hoCat (lineGamma.obj (1 : ℕ))) (s : ZMod 2) : p ⟶ p :=
  hoCat.homMk (X := lineGamma.obj (1 : ℕ))
    ((discreteSpace.homObjEquiv (lineTuples 1) p.as p.as).symm (lineLoopEdge p.as s))

/-- The sign of the automorphism with sign `s` is `s`. -/
theorem lineSgn_lineLoop (p : hoCat (lineGamma.obj (1 : ℕ))) (s : ZMod 2) :
    lineSgn 0 (lineLoop p s) = s := by
  refine (lineSgn_homMk 0 _).trans ?_
  rw [Equiv.apply_symm_apply]
  exact zero_add s

/-- The edge with sign `0` is the degenerate edge. -/
theorem lineLoopEdge_zero (x : (lineTuples 1) _⦋0⦌) : lineLoopEdge x 0 = SSet.Edge.id x := by
  refine SSet.Edge.ext (funext fun i => Prod.ext rfl (Subtype.ext (funext fun a =>
    funext fun b => ?_)))
  have key : ∀ (d : signCocycles 0) (u v : Fin (0 + 1)), d.1 u v = 0 := fun d u v => by
    rw [signCocycles.eq_zero d]
    rfl
  have hz : ((lineTuples 1).σ 0 x i).2.1 a b = 0 := key _ _ _
  refine Eq.trans ?_ hz.symm
  fin_cases a <;> fin_cases b <;> rfl

/-- The automorphism with sign `0` is the identity. -/
theorem lineLoop_zero (p : hoCat (lineGamma.obj (1 : ℕ))) : lineLoop p 0 = 𝟙 p :=
  (congrArg (fun e => hoCat.homMk (X := lineGamma.obj (1 : ℕ))
      ((discreteSpace.homObjEquiv (lineTuples 1) p.as p.as).symm e)) (lineLoopEdge_zero p.as)).trans
    ((congrArg (hoCat.homMk (X := lineGamma.obj (1 : ℕ))) ((Equiv.symm_apply_eq _).2
      (discreteSpace.homObjEquiv_idHom (lineTuples 1) p.as).symm)).trans
        (hoCat.homMk_idHom (X := lineGamma.obj (1 : ℕ)) p.as))

/-- The triangle with edges of signs `s`, `s'` and `s + s'` on a line. -/
def lineLoopTriangle (x : (lineTuples 1) _⦋0⦌) (s s' : ZMod 2) :
    SSet.Edge.CompStruct (lineLoopEdge x s) (lineLoopEdge x s') (lineLoopEdge x (s + s')) := by
  have key : ∀ s s' : ZMod 2, s + s = 0 + 0 ∧ s + (s + s') = 0 + s' ∧ s + s' + s = s' + 0 ∧
      s + s' + (s + s') = s' + s' := by decide
  refine SSet.Edge.CompStruct.mk (fun i => ((x i).1, signCoboundary ![0, s, s + s'])) ?_ ?_ ?_
  · refine funext fun i => Prod.ext rfl (Subtype.ext (funext fun a => funext fun b => ?_))
    fin_cases a <;> fin_cases b <;> rfl
  · refine funext fun i => Prod.ext rfl (Subtype.ext (funext fun a => funext fun b => ?_))
    fin_cases a <;> fin_cases b
    · exact (key s s').1
    · exact (key s s').2.1
    · exact (key s s').2.2.1
    · exact (key s s').2.2.2
  · refine funext fun i => Prod.ext rfl (Subtype.ext (funext fun a => funext fun b => ?_))
    fin_cases a <;> fin_cases b <;> rfl

/-- The composite of the automorphisms with signs `s` and `s'` is the automorphism with sign
`s + s'`. -/
theorem lineLoop_comp (p : hoCat (lineGamma.obj (1 : ℕ))) (s s' : ZMod 2) :
    lineLoop p s ≫ lineLoop p s' = lineLoop p (s + s') :=
  discreteSpace.homMk_symm_comp_of_compStruct (lineTuples 1) (lineLoopTriangle p.as s s')

/-- Every morphism of the homotopy category of the lines is an automorphism with a sign: its
source and target are equal, and up to the transport along this equality it is the
automorphism with some sign `s`. -/
theorem exists_eq_eqToHom_comp_lineLoop {p q : hoCat (lineGamma.obj (1 : ℕ))} (f : p ⟶ q) :
    ∃ (h : p = q) (s : ZMod 2), f = eqToHom h ≫ lineLoop q s := by
  refine hoCat.hom_induction (X := lineGamma.obj (1 : ℕ))
    (P := fun {x y} f => ∃ (h : hoCat.mk (X := lineGamma.obj (1 : ℕ)) x = hoCat.mk y)
      (s : ZMod 2), f = eqToHom h ≫ lineLoop (hoCat.mk y) s)
    (fun x => ⟨rfl, 0, ?_⟩) (fun {x y z} f a ih => ?_) f
  · rw [lineLoop_zero]
    exact (Category.comp_id _).symm
  · obtain ⟨h, s, rfl⟩ := ih
    have hyz : y = z := lineTuples_vertex_ext fun i => by
      have h₁ : ((discreteSpace.homObjEquiv (lineTuples 1) y z a).edge i).1 = (y i).1 :=
        congrArg (fun v : (lineTuples 1) _⦋0⦌ => (v i).1)
          (discreteSpace.homObjEquiv (lineTuples 1) y z a).src_eq
      have h₂ : ((discreteSpace.homObjEquiv (lineTuples 1) y z a).edge i).1 = (z i).1 :=
        congrArg (fun v : (lineTuples 1) _⦋0⦌ => (v i).1)
          (discreteSpace.homObjEquiv (lineTuples 1) y z a).tgt_eq
      exact h₁.symm.trans h₂
    subst hyz
    have ha : a = (discreteSpace.homObjEquiv (lineTuples 1) y y).symm (lineLoopEdge y
        (lineEdgeSign ((discreteSpace.homObjEquiv (lineTuples 1) y y a).edge 0))) := by
      refine (Equiv.eq_symm_apply _).2 (SSet.Edge.ext (funext fun i => ?_))
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact Prod.ext (congrArg (fun v : (lineTuples 1) _⦋0⦌ => (v 0).1)
        (discreteSpace.homObjEquiv (lineTuples 1) y y a).src_eq)
        (signCocycles.eq_signCoboundary _)
    have ha' : hoCat.homMk (X := lineGamma.obj (1 : ℕ)) a = lineLoop (hoCat.mk y)
        (lineEdgeSign ((discreteSpace.homObjEquiv (lineTuples 1) y y a).edge 0)) :=
      congrArg (hoCat.homMk (X := lineGamma.obj (1 : ℕ))) ha
    refine ⟨h, s + lineEdgeSign ((discreteSpace.homObjEquiv (lineTuples 1) y y a).edge 0), ?_⟩
    exact (Category.assoc _ _ _).trans (congrArg (eqToHom h ≫ ·)
      ((congrArg (lineLoop (hoCat.mk y) s ≫ ·) ha').trans (lineLoop_comp _ s _)))

/-- A morphism of the homotopy category of the lines has equal source and target. -/
theorem eq_of_lineHom {p q : hoCat (lineGamma.obj (1 : ℕ))} (f : p ⟶ q) : p = q := by
  obtain ⟨h, -⟩ := exists_eq_eqToHom_comp_lineLoop f
  exact h

/-- Two morphisms of the homotopy category of the lines with the same source, the same target
and the same sign are equal. -/
theorem lineHom_ext {p q : hoCat (lineGamma.obj (1 : ℕ))} {f g : p ⟶ q}
    (h : lineSgn 0 f = lineSgn 0 g) : f = g := by
  obtain ⟨h₁, s, rfl⟩ := exists_eq_eqToHom_comp_lineLoop f
  obtain ⟨h₂, s', rfl⟩ := exists_eq_eqToHom_comp_lineLoop g
  rw [lineSgn_comp, lineSgn_comp, lineSgn_eqToHom, lineSgn_lineLoop, lineSgn_lineLoop, zero_add,
    zero_add] at h
  rw [h]

/-! ### The tensor product of lines -/

/-- The tuple of pairs of a degree and a labelling that an object of the homotopy category of
the value at `⟨m⟩` of the Γ-object of the lines is. -/
def lineEl {m : ℕ} (p : hoCat (lineGamma.obj m)) : Fin m → ZMod 2 × signCocycles 0 :=
  p.as

/-- The object of the homotopy category of the value at `⟨m⟩` of the Γ-object of the lines given
by a tuple. -/
def lineObj {m : ℕ} (t : Fin m → ZMod 2 × signCocycles 0) : hoCat (lineGamma.obj m) :=
  hoCat.mk (X := lineGamma.obj m) t

/-- The degree of a line, an object of the homotopy category of the lines: `0` for the even
line and `1` for the odd line. -/
def lineDeg (p : hoCat (lineGamma.obj (1 : ℕ))) : ZMod 2 :=
  (lineEl p 0).1

/-- The tensor product of two morphisms of lines: the automorphism of the tensor product of
the lines whose sign is the sum of the two signs. -/
noncomputable def lineTensorHom {p p' q q' : hoCat (lineGamma.obj (1 : ℕ))} (f : p ⟶ p')
    (g : q ⟶ q') : lineObj (lineEl p + lineEl q) ⟶ lineObj (lineEl p' + lineEl q') :=
  eqToHom (by rw [eq_of_lineHom f, eq_of_lineHom g]) ≫ lineLoop _ (lineSgn 0 f + lineSgn 0 g)

/-- The sign of a tensor product of morphisms is the sum of the signs. -/
theorem lineSgn_lineTensorHom {p p' q q' : hoCat (lineGamma.obj (1 : ℕ))} (f : p ⟶ p')
    (g : q ⟶ q') : lineSgn 0 (lineTensorHom f g) = lineSgn 0 f + lineSgn 0 g := by
  unfold lineTensorHom
  rw [lineSgn_comp, lineSgn_eqToHom, lineSgn_lineLoop, zero_add]

/-- The tensor product, the unit and the associativity and unit constraints of the homotopy
category of the lines: the tensor product of two lines is the line whose degree is the sum of
the degrees, the sign of a tensor product of morphisms is the sum of the signs, the unit is
the even line, and the constraints are transport isomorphisms. -/
@[instance_reducible]
noncomputable def lineMonoidalStruct :
    MonoidalCategoryStruct (hoCat (lineGamma.obj (1 : ℕ))) where
  tensorObj p q := lineObj (lineEl p + lineEl q)
  whiskerLeft p _ _ f := lineTensorHom (𝟙 p) f
  whiskerRight f q := lineTensorHom f (𝟙 q)
  tensorHom f g := lineTensorHom f g
  tensorUnit := lineObj 0
  associator p q r := eqToIso (congrArg lineObj (add_assoc (lineEl p) (lineEl q) (lineEl r)))
  leftUnitor p := eqToIso (congrArg lineObj (zero_add (lineEl p)))
  rightUnitor p := eqToIso (congrArg lineObj (add_zero (lineEl p)))

section Struct

attribute [local instance] lineMonoidalStruct

variable {p p' q q' : hoCat (lineGamma.obj (1 : ℕ))}

/-- The sign of a tensor product of morphisms of lines is the sum of the signs. -/
theorem lineSgn_tensorHom (f : p ⟶ p') (g : q ⟶ q') :
    lineSgn 0 (f ⊗ₘ g) = lineSgn 0 f + lineSgn 0 g :=
  lineSgn_lineTensorHom f g

/-- Tensoring with a line on the left does not change the sign of a morphism. -/
theorem lineSgn_whiskerLeft (p : hoCat (lineGamma.obj (1 : ℕ))) (g : q ⟶ q') :
    lineSgn 0 (p ◁ g) = lineSgn 0 g :=
  (lineSgn_lineTensorHom (𝟙 p) g).trans (by rw [lineSgn_id, zero_add])

/-- Tensoring with a line on the right does not change the sign of a morphism. -/
theorem lineSgn_whiskerRight (f : p ⟶ p') (q : hoCat (lineGamma.obj (1 : ℕ))) :
    lineSgn 0 (f ▷ q) = lineSgn 0 f :=
  (lineSgn_lineTensorHom f (𝟙 q)).trans (by rw [lineSgn_id, add_zero])

/-- The associativity constraint of lines has sign `0`. -/
theorem lineSgn_associator_hom (p q r : hoCat (lineGamma.obj (1 : ℕ))) :
    lineSgn 0 (α_ p q r).hom = 0 :=
  lineSgn_eqToHom 0 (congrArg lineObj (add_assoc (lineEl p) (lineEl q) (lineEl r)))

/-- The inverse of the associativity constraint of lines has sign `0`. -/
theorem lineSgn_associator_inv (p q r : hoCat (lineGamma.obj (1 : ℕ))) :
    lineSgn 0 (α_ p q r).inv = 0 :=
  lineSgn_eqToHom 0 (congrArg lineObj (add_assoc (lineEl p) (lineEl q) (lineEl r))).symm

/-- The left unit constraint of lines has sign `0`. -/
theorem lineSgn_leftUnitor_hom (p : hoCat (lineGamma.obj (1 : ℕ))) :
    lineSgn 0 (λ_ p).hom = 0 :=
  lineSgn_eqToHom 0 (congrArg lineObj (zero_add (lineEl p)))

/-- The inverse of the left unit constraint of lines has sign `0`. -/
theorem lineSgn_leftUnitor_inv (p : hoCat (lineGamma.obj (1 : ℕ))) :
    lineSgn 0 (λ_ p).inv = 0 :=
  lineSgn_eqToHom 0 (congrArg lineObj (zero_add (lineEl p))).symm

/-- The right unit constraint of lines has sign `0`. -/
theorem lineSgn_rightUnitor_hom (p : hoCat (lineGamma.obj (1 : ℕ))) :
    lineSgn 0 (ρ_ p).hom = 0 :=
  lineSgn_eqToHom 0 (congrArg lineObj (add_zero (lineEl p)))

/-- The inverse of the right unit constraint of lines has sign `0`. -/
theorem lineSgn_rightUnitor_inv (p : hoCat (lineGamma.obj (1 : ℕ))) :
    lineSgn 0 (ρ_ p).inv = 0 :=
  lineSgn_eqToHom 0 (congrArg lineObj (add_zero (lineEl p))).symm

/-- The degree of a tensor product of lines is the sum of the degrees. -/
theorem lineDeg_tensorObj (p q : hoCat (lineGamma.obj (1 : ℕ))) :
    lineDeg (p ⊗ q) = lineDeg p + lineDeg q :=
  rfl

end Struct

/-- The monoidal structure of the homotopy category of the lines. -/
@[instance_reducible]
noncomputable def lineMonoidal : MonoidalCategory (hoCat (lineGamma.obj (1 : ℕ))) :=
  { lineMonoidalStruct with
    tensorHom_def := fun f g => lineHom_ext (by
      simp [lineSgn_tensorHom, lineSgn_whiskerLeft, lineSgn_whiskerRight, lineSgn_comp])
    id_tensorHom_id := fun p q => lineHom_ext (by
      simp [lineSgn_tensorHom, lineSgn_id])
    tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => lineHom_ext (by
      simp only [lineSgn_tensorHom, lineSgn_comp]
      exact add_add_add_comm _ _ _ _)
    whiskerLeft_id := fun p q => lineHom_ext (by
      simp [lineSgn_whiskerLeft, lineSgn_id])
    id_whiskerRight := fun p q => lineHom_ext (by
      simp [lineSgn_whiskerRight, lineSgn_id])
    associator_naturality := fun f₁ f₂ f₃ => lineHom_ext (by
      simp [lineSgn_tensorHom, lineSgn_comp, lineSgn_associator_hom, add_assoc])
    leftUnitor_naturality := fun f => lineHom_ext (by
      simp [lineSgn_whiskerLeft, lineSgn_comp, lineSgn_leftUnitor_hom])
    rightUnitor_naturality := fun f => lineHom_ext (by
      simp [lineSgn_whiskerRight, lineSgn_comp, lineSgn_rightUnitor_hom])
    pentagon := fun p q r t => lineHom_ext (by
      simp [lineSgn_whiskerLeft, lineSgn_whiskerRight, lineSgn_comp, lineSgn_associator_hom])
    triangle := fun p q => lineHom_ext (by
      simp [lineSgn_whiskerLeft, lineSgn_whiskerRight, lineSgn_comp, lineSgn_associator_hom,
        lineSgn_leftUnitor_hom, lineSgn_rightUnitor_hom]) }

/-! ### Two symmetries -/

section Braiding

attribute [local instance] lineMonoidal

/-- The symmetry of the tensor product of lines with sign `0`. -/
noncomputable def lineBraiding (p q : hoCat (lineGamma.obj (1 : ℕ))) : p ⊗ q ≅ q ⊗ p :=
  eqToIso (congrArg lineObj (add_comm (lineEl p) (lineEl q)))

/-- The symmetry with sign `0` has sign `0`. -/
theorem lineSgn_lineBraiding_hom (p q : hoCat (lineGamma.obj (1 : ℕ))) :
    lineSgn 0 (lineBraiding p q).hom = 0 :=
  lineSgn_eqToHom 0 (congrArg lineObj (add_comm (lineEl p) (lineEl q)))

/-- The symmetric monoidal structure of the homotopy category of the lines in which the
symmetry has sign `0`: the one of the lines as a commutative monoid in categories. -/
@[instance_reducible]
noncomputable def lineSymmetric : SymmetricCategory (hoCat (lineGamma.obj (1 : ℕ))) where
  braiding := lineBraiding
  braiding_naturality_right p _ _ f := lineHom_ext (by
    simp [lineSgn_whiskerLeft, lineSgn_whiskerRight, lineSgn_comp, lineSgn_lineBraiding_hom])
  braiding_naturality_left f p := lineHom_ext (by
    simp [lineSgn_whiskerLeft, lineSgn_whiskerRight, lineSgn_comp, lineSgn_lineBraiding_hom])
  hexagon_forward p q r := lineHom_ext (by
    simp [lineSgn_whiskerLeft, lineSgn_whiskerRight, lineSgn_comp, lineSgn_lineBraiding_hom,
      lineSgn_associator_hom])
  hexagon_reverse p q r := lineHom_ext (by
    simp [lineSgn_whiskerLeft, lineSgn_whiskerRight, lineSgn_comp, lineSgn_lineBraiding_hom,
      lineSgn_associator_inv])
  symmetry p q := lineHom_ext (by
    simp [lineSgn_comp, lineSgn_lineBraiding_hom, lineSgn_id])

/-- The symmetry of the tensor product of lines with the sign of the Koszul rule: the product
of the degrees, so that exchanging two odd lines has sign `1`. -/
noncomputable def lineSuperBraiding (p q : hoCat (lineGamma.obj (1 : ℕ))) : p ⊗ q ≅ q ⊗ p where
  hom := eqToHom (congrArg lineObj (add_comm (lineEl p) (lineEl q))) ≫
    lineLoop _ (lineDeg p * lineDeg q)
  inv := eqToHom (congrArg lineObj (add_comm (lineEl q) (lineEl p))) ≫
    lineLoop _ (lineDeg p * lineDeg q)
  hom_inv_id := lineHom_ext (by
    rw [lineSgn_comp, lineSgn_comp, lineSgn_comp, lineSgn_eqToHom, lineSgn_eqToHom,
      lineSgn_lineLoop, lineSgn_lineLoop, lineSgn_id, zero_add]
    exact CharTwo.add_self_eq_zero _)
  inv_hom_id := lineHom_ext (by
    rw [lineSgn_comp, lineSgn_comp, lineSgn_comp, lineSgn_eqToHom, lineSgn_eqToHom,
      lineSgn_lineLoop, lineSgn_lineLoop, lineSgn_id, zero_add]
    exact CharTwo.add_self_eq_zero _)

/-- The sign of the symmetry of the Koszul rule is the product of the degrees. -/
theorem lineSgn_lineSuperBraiding_hom (p q : hoCat (lineGamma.obj (1 : ℕ))) :
    lineSgn 0 (lineSuperBraiding p q).hom = lineDeg p * lineDeg q := by
  unfold lineSuperBraiding
  rw [lineSgn_comp, lineSgn_eqToHom, lineSgn_lineLoop, zero_add]

/-- The symmetric monoidal structure of the homotopy category of the lines with the symmetry of
the Koszul rule: the same monoidal structure, with the symmetry of two odd lines of sign `1`. -/
@[instance_reducible]
noncomputable def lineSuperSymmetric : SymmetricCategory (hoCat (lineGamma.obj (1 : ℕ))) where
  braiding := lineSuperBraiding
  braiding_naturality_right p _ _ f := by
    obtain rfl := eq_of_lineHom f
    exact lineHom_ext (by
      simp only [lineSgn_whiskerLeft, lineSgn_whiskerRight, lineSgn_comp,
        lineSgn_lineSuperBraiding_hom]
      exact add_comm _ _)
  braiding_naturality_left f p := by
    obtain rfl := eq_of_lineHom f
    exact lineHom_ext (by
      simp only [lineSgn_whiskerLeft, lineSgn_whiskerRight, lineSgn_comp,
        lineSgn_lineSuperBraiding_hom]
      exact add_comm _ _)
  hexagon_forward p q r := lineHom_ext (by
    simp only [lineSgn_whiskerLeft, lineSgn_whiskerRight, lineSgn_comp,
      lineSgn_lineSuperBraiding_hom, lineSgn_associator_hom, lineDeg_tensorObj]
    ring)
  hexagon_reverse p q r := lineHom_ext (by
    simp only [lineSgn_whiskerLeft, lineSgn_whiskerRight, lineSgn_comp,
      lineSgn_lineSuperBraiding_hom, lineSgn_associator_inv, lineDeg_tensorObj]
    ring)
  symmetry p q := lineHom_ext (by
    simp only [lineSgn_comp, lineSgn_lineSuperBraiding_hom, lineSgn_id]
    rw [mul_comm]
    exact CharTwo.add_self_eq_zero _)

end Braiding

/-! ### The comparison isomorphisms with the Γ-object -/

/-- The functor induced by a morphism `g` of `Γ` sends the object given by a tuple to the object
given by its push-forward along `g`. -/
theorem lineGamma_map_obj {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m')
    (T : hoCat (lineGamma.obj m)) :
    (hoCat.map (lineGamma.map g)).obj T = lineObj (gammaPush g.hom.toFun (lineEl T)) :=
  rfl

/-- A natural isomorphism between two functors to the homotopy category of the lines that agree
on objects and on the signs of morphisms: its components are transport isomorphisms. -/
noncomputable def lineNatIso {C : Type*} [Category C] {F G : C ⥤ hoCat (lineGamma.obj (1 : ℕ))}
    (hobj : ∀ T : C, F.obj T = G.obj T)
    (hsgn : ∀ (T T' : C) (f : T ⟶ T'), lineSgn 0 (F.map f) = lineSgn 0 (G.map f)) : F ≅ G :=
  NatIso.ofComponents (fun T => eqToIso (hobj T)) (fun f => lineHom_ext (by
    rw [lineSgn_comp, lineSgn_comp, lineSgn_eqToIso_hom, lineSgn_eqToIso_hom, hsgn _ _ f]
    exact (add_zero _).trans (zero_add _).symm))

/-- The components of the natural isomorphism between two functors that agree on objects and
signs are the transport isomorphisms. -/
theorem lineNatIso_hom_app {C : Type*} [Category C] {F G : C ⥤ hoCat (lineGamma.obj (1 : ℕ))}
    (hobj : ∀ T : C, F.obj T = G.obj T)
    (hsgn : ∀ (T T' : C) (f : T ⟶ T'), lineSgn 0 (F.map f) = lineSgn 0 (G.map f)) (T : C) :
    (lineNatIso hobj hsgn).hom.app T = eqToHom (hobj T) :=
  rfl

section Comparison

attribute [local instance] lineMonoidal

/-- For a morphism `g` from `⟨2⟩` to `⟨1⟩` of `Γ` with value `1` at both elements, the tensor
product of the images of an object over `⟨2⟩` under the two Segal morphisms is its image
under `g`. -/
theorem lineTensor_obj_eq (g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ))
    (hg : g.hom.toFun = Fin.cases 0 ![1, 1]) (T : hoCat (lineGamma.obj (2 : ℕ))) :
    ((hoCat.map (lineGamma.map (SegalGamma.segalMorphism 2 0))).prod'
        (hoCat.map (lineGamma.map (SegalGamma.segalMorphism 2 1))) ⋙
      tensor (hoCat (lineGamma.obj (1 : ℕ)))).obj T = (hoCat.map (lineGamma.map g)).obj T := by
  obtain ⟨h₁, h₂, h₃⟩ := gammaPush_pair (ZMod 2 × signCocycles 0) (lineEl T)
  change lineObj (gammaPush (m := 2) (k := 1) (SegalGamma.segalMorphism 2 0).hom.toFun
      (lineEl T) + gammaPush (m := 2) (k := 1) (SegalGamma.segalMorphism 2 1).hom.toFun
      (lineEl T)) = lineObj (gammaPush (m := 2) (k := 1) g.hom.toFun (lineEl T))
  rw [hg, h₁, h₂, h₃]
  rfl

/-- The comparison of the tensor product of lines with the Γ-object of the lines: for a
morphism `g` from `⟨2⟩` to `⟨1⟩` of `Γ` with value `1` at both elements, the tensor product of
the images of an object over `⟨2⟩` under the two Segal morphisms is its image under `g`,
naturally. -/
noncomputable def lineTensorIso (g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ))
    (hg : g.hom.toFun = Fin.cases 0 ![1, 1]) :
    (hoCat.map (lineGamma.map (SegalGamma.segalMorphism 2 0))).prod'
        (hoCat.map (lineGamma.map (SegalGamma.segalMorphism 2 1))) ⋙
      tensor (hoCat (lineGamma.obj (1 : ℕ))) ≅ hoCat.map (lineGamma.map g) :=
  lineNatIso (lineTensor_obj_eq g hg) (fun T T' f => by
    change lineSgn 0 ((hoCat.map (lineGamma.map (SegalGamma.segalMorphism 2 0))).map f ⊗ₘ
      (hoCat.map (lineGamma.map (SegalGamma.segalMorphism 2 1))).map f) = _
    obtain ⟨h₁, h₂, h₃⟩ := gammaPush_pair (ZMod 2) (fun i => lineSgn i f)
    rw [lineSgn_tensorHom, lineSgn_map, lineSgn_map, lineSgn_map, hg, h₁, h₂, h₃])

/-- The components of the comparison of the tensor product with the Γ-object are transport
isomorphisms. -/
theorem lineTensorIso_hom_app (g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ))
    (hg : g.hom.toFun = Fin.cases 0 ![1, 1]) (T : hoCat (lineGamma.obj (2 : ℕ))) :
    (lineTensorIso g hg).hom.app T = eqToHom (lineTensor_obj_eq g hg T) :=
  rfl

/-- The unit line is the image of every object over `⟨0⟩` under a morphism from `⟨0⟩` to `⟨1⟩`
of `Γ`. -/
theorem lineUnit_obj_eq (g : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ))
    (T : hoCat (lineGamma.obj (0 : ℕ))) :
    ((Functor.const (hoCat (lineGamma.obj (0 : ℕ)))).obj
      (𝟙_ (hoCat (lineGamma.obj (1 : ℕ))))).obj T = (hoCat.map (lineGamma.map g)).obj T := by
  change lineObj 0 = lineObj (gammaPush (m := 0) (k := 1) g.hom.toFun (lineEl T))
  refine congrArg lineObj (funext fun j => ?_)
  simp [gammaPush]

/-- The comparison of the unit line with the Γ-object of the lines: the unit is the image of
the object over `⟨0⟩` under a morphism from `⟨0⟩` to `⟨1⟩` of `Γ`, naturally. -/
noncomputable def lineUnitIso (g : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)) :
    (Functor.const (hoCat (lineGamma.obj (0 : ℕ)))).obj (𝟙_ (hoCat (lineGamma.obj (1 : ℕ)))) ≅
      hoCat.map (lineGamma.map g) :=
  lineNatIso (lineUnit_obj_eq g) (fun T T' f => by
    change lineSgn 0 (𝟙 _) = _
    rw [lineSgn_id, lineSgn_map]
    simp [gammaPush])

/-- The components of the comparison of the unit with the Γ-object are transport
isomorphisms. -/
theorem lineUnitIso_hom_app (g : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ))
    (T : hoCat (lineGamma.obj (0 : ℕ))) :
    (lineUnitIso g).hom.app T = eqToHom (lineUnit_obj_eq g T) :=
  rfl

end Comparison

section Symmetric

attribute [local instance] lineMonoidal lineSymmetric

/-- In the structure of the commutative monoid of lines the symmetry has sign `0`. -/
theorem lineSgn_braiding_hom (p q : hoCat (lineGamma.obj (1 : ℕ))) :
    lineSgn 0 (β_ p q).hom = 0 :=
  lineSgn_lineBraiding_hom p q

end Symmetric

section SuperSymmetric

attribute [local instance] lineMonoidal lineSuperSymmetric

/-- In the structure of the Koszul rule the sign of the symmetry is the product of the
degrees. -/
theorem lineSgn_superBraiding_hom (p q : hoCat (lineGamma.obj (1 : ℕ))) :
    lineSgn 0 (β_ p q).hom = lineDeg p * lineDeg q :=
  lineSgn_lineSuperBraiding_hom p q

end SuperSymmetric

end HigherCat
