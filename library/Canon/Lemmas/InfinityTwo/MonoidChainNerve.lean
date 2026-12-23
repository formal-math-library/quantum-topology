/-
The strings of composable elements of a preordered monoid, as a simplicial object in simplicial
sets.
-/
import Canon.Lemmas.HigherCat.OrderedMonoidNerve
import Canon.Lemmas.InfinityTwo.HoVertex
import Canon.Lemmas.SSet.HomSpaceNerve
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Strings of composable elements of a preordered monoid

A commutative monoid `M` with a preorder for which multiplication is monotone is a 2-category
with one object: its 1-morphisms are the elements of `M`, composed by multiplication, and there
is a 2-morphism from `a` to `b` exactly when `a ≤ b`. Its strings of `n` composable 1-morphisms
form the preorder `HigherCat.MonoidChain M n`, and the nerves of these preorders form a
simplicial object in simplicial sets, `HigherCat.monoidChainNerve M`. This file proves the facts
about it that tests of notions of `(∞,2)`-categories use, without naming those notions:

* its levels are nerves of preorders, so they are quasicategories, and its level `0` has exactly
  one simplex in each degree, so it is a Kan complex;
* a string of `n₁ + n₂` steps is a string of `n₁` steps glued to a string of `n₂` steps
  (`HigherCat.MonoidChain.glue`), so the level `n₁ + n₂` is the product of the levels `n₁` and
  `n₂`, which over a base with one simplex in each degree is their comma object
  (`HigherCat.monoidChainNerve_segal`);
* for a partial order, two vertices of a level are isomorphic in its homotopy category exactly
  when the strings are equal (`HigherCat.monoidChainNerve.nonempty_hoIso_vertex_iff`).
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory Limits

namespace SSet

section Unique

variable {E F B : SSet.{u}}

/-- The simplicial set of maps into a simplicial set with at most one simplex in each degree has
at most one simplex in each degree. -/
theorem subsingleton_sHom_obj (A : SSet.{u}) (hB : ∀ n, Subsingleton (B.obj n))
    (n : SimplexCategoryᵒᵖ) : Subsingleton ((sHom A B).obj n) :=
  ⟨fun x y => Functor.functorHom_ext fun Y f => by
    ext a
    exact (hB Y).elim _ _⟩

/-- A map of simplicial sets from one with exactly one simplex in each degree to one with at most
one simplex in each degree is an isomorphism as soon as the target has a simplex in each
degree. -/
theorem isIso_of_subsingleton_obj {X Y : SSet.{u}} (f : X ⟶ Y)
    (hX : ∀ n, Subsingleton (X.obj n)) (hX' : ∀ n, Nonempty (X.obj n))
    (hY : ∀ n, Subsingleton (Y.obj n)) : IsIso f := by
  have : ∀ n, IsIso (f.app n) := fun n => by
    rw [isIso_iff_bijective]
    refine ⟨fun a b _ => (hX n).elim a b, fun y => ?_⟩
    obtain ⟨x⟩ := hX' n
    exact ⟨x, (hY n).elim _ _⟩
  exact NatIso.isIso_of_isIso_app _

/-- Over a base with exactly one simplex in each degree, the comma object of `p` and `q` is the
product of their sources. -/
theorem isIso_comma_toProd_of_unique (p : E ⟶ B) (q : F ⟶ B)
    (hB : ∀ n, Subsingleton (B.obj n)) (hB' : ∀ n, Nonempty (B.obj n)) :
    IsIso (comma.toProd p q) := by
  have h : IsIso (lift (B.evVertex 0) (B.evVertex 1)) := by
    refine isIso_of_subsingleton_obj _ (subsingleton_sHom_obj _ hB) (fun n => ?_) (fun n => ?_)
    · obtain ⟨b⟩ := hB' n
      exact ⟨(B.toEHomStdSimplexZero ≫ eHomWhiskerRight SSet
        (stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) B).app n b⟩
    · have := subsingleton_sHom_obj Δ[0] hB n
      exact inferInstanceAs (Subsingleton ((sHom Δ[0] B).obj n × (sHom Δ[0] B).obj n))
  exact pullback_snd_iso_of_left_iso _ _

/-- Over a base with exactly one simplex in each degree, a pair of maps into the sources of `p`
and `q` lifts to their comma object, with any prescribed arrow component; the lift is an
isomorphism when the pair is. -/
theorem exists_comma_lift_of_unique (p : E ⟶ B) (q : F ⟶ B)
    (hB : ∀ n, Subsingleton (B.obj n)) (hB' : ∀ n, Nonempty (B.obj n)) {X : SSet.{u}}
    (a : X ⟶ E) (b : X ⟶ F) (c : X ⟶ sHom Δ[1] B) :
    ∃ s : X ⟶ comma p q, s ≫ comma.toProd p q = lift a b ∧ s ≫ comma.toArrow p q = c ∧
      (IsIso (lift a b) → IsIso s) := by
  have := isIso_comma_toProd_of_unique p q hB hB'
  refine ⟨lift a b ≫ inv (comma.toProd p q), by simp, ?_, fun h => inferInstance⟩
  ext n x
  exact (subsingleton_sHom_obj Δ[1] hB n).elim _ _

end Unique

section NerveProd

variable {P P₁ P₂ : Type u} [Preorder P] [Preorder P₁] [Preorder P₂]

/-- If two monotone maps `f₁ : P → P₁`, `f₂ : P → P₂` together identify the preorder `P` with
the product of `P₁` and `P₂`, with monotone inverse `g`, then the nerve of `P` is the product of
the nerves of `P₁` and `P₂`. -/
theorem isIso_lift_nerveMap_of_monotone (f₁ : P →o P₁) (f₂ : P →o P₂) (g : P₁ → P₂ → P)
    (hg : ∀ a a' b b', a ≤ a' → b ≤ b' → g a b ≤ g a' b')
    (h₁ : ∀ a b, f₁ (g a b) = a) (h₂ : ∀ a b, f₂ (g a b) = b) (h : ∀ x, g (f₁ x) (f₂ x) = x) :
    IsIso (lift (nerveMap f₁.monotone.functor) (nerveMap f₂.monotone.functor)) := by
  have : ∀ n, IsIso ((lift (nerveMap f₁.monotone.functor) (nerveMap f₂.monotone.functor)).app n) :=
    fun n => by
    rw [isIso_iff_bijective]
    constructor
    · intro x y hxy
      have e₁ : (nerveMap f₁.monotone.functor).app n x = (nerveMap f₁.monotone.functor).app n y :=
        congrArg Prod.fst hxy
      have e₂ : (nerveMap f₂.monotone.functor).app n x = (nerveMap f₂.monotone.functor).app n y :=
        congrArg Prod.snd hxy
      refine nerve.ext_of_isThin (funext fun i => ?_)
      have a₁ : f₁ (x.obj i) = f₁ (y.obj i) := congrArg (fun z => z.obj i) e₁
      have a₂ : f₂ (x.obj i) = f₂ (y.obj i) := congrArg (fun z => z.obj i) e₂
      rw [← h (x.obj i), ← h (y.obj i), a₁, a₂]
    · rintro ⟨y₁, y₂⟩
      have hm : Monotone fun i : Fin (n.unop.len + 1) => g (y₁.obj i) (y₂.obj i) :=
        fun i j hij => hg _ _ _ _ (leOfHom (y₁.map (homOfLE hij))) (leOfHom (y₂.map (homOfLE hij)))
      refine ⟨hm.functor, Prod.ext ?_ ?_⟩
      · exact nerve.ext_of_isThin (funext fun i => h₁ _ _)
      · exact nerve.ext_of_isThin (funext fun i => h₂ _ _)
  exact NatIso.isIso_of_isIso_app _

end NerveProd

end SSet

namespace HigherCat

section Index

/-- The first `n₁ + 1` vertices among `n₁ + n₂ + 1`. -/
def frontIncl (n₁ n₂ : ℕ) : Fin (n₁ + 1) →o Fin (n₁ + n₂ + 1) :=
  ⟨Fin.castLE (by omega), fun _ _ h => h⟩

/-- The last `n₂ + 1` vertices among `n₁ + n₂ + 1`. -/
def backIncl (n₁ n₂ : ℕ) : Fin (n₂ + 1) →o Fin (n₁ + n₂ + 1) :=
  ⟨Fin.natAdd n₁, fun _ _ h => Nat.add_le_add_left h _⟩

/-- The vertex among the first `n₁ + 1` nearest to a vertex among `n₁ + n₂ + 1`. -/
def cutFront (n₁ n₂ : ℕ) : Fin (n₁ + n₂ + 1) →o Fin (n₁ + 1) where
  toFun i := ⟨min i n₁, by omega⟩
  monotone' i j h := by
    have h' : (i : ℕ) ≤ j := h
    exact Fin.mk_le_mk.2 (by omega)

/-- The vertex among the last `n₂ + 1` nearest to a vertex among `n₁ + n₂ + 1`. -/
def cutBack (n₁ n₂ : ℕ) : Fin (n₁ + n₂ + 1) →o Fin (n₂ + 1) where
  toFun i := ⟨i - n₁, by omega⟩
  monotone' i j h := by
    have h' : (i : ℕ) ≤ j := h
    exact Fin.mk_le_mk.2 (by omega)

/-- The value of `frontIncl`. -/
theorem frontIncl_val (n₁ n₂ : ℕ) (i : Fin (n₁ + 1)) : (frontIncl n₁ n₂ i : ℕ) = i := rfl

/-- The value of `backIncl`. -/
theorem backIncl_val (n₁ n₂ : ℕ) (i : Fin (n₂ + 1)) : (backIncl n₁ n₂ i : ℕ) = n₁ + i := rfl

/-- The value of `cutFront`. -/
theorem cutFront_val (n₁ n₂ : ℕ) (i : Fin (n₁ + n₂ + 1)) :
    (cutFront n₁ n₂ i : ℕ) = min (i : ℕ) n₁ := rfl

/-- The value of `cutBack`. -/
theorem cutBack_val (n₁ n₂ : ℕ) (i : Fin (n₁ + n₂ + 1)) : (cutBack n₁ n₂ i : ℕ) = i - n₁ := rfl

end Index

section Glue

variable {M : Type u} [CommMonoid M]

/-- Two chains that agree between `i` and `j` for all `i ≤ j` are equal. -/
theorem MonoidChain.ext_of_le {n : ℕ} {c c' : MonoidChain M n}
    (h : ∀ i j, i ≤ j → c.1 i j = c'.1 i j) : c = c' := by
  apply Subtype.ext
  funext i j
  rcases le_total i j with hij | hij
  · exact h i j hij
  · rw [c.2.1 i j hij, c'.2.1 i j hij]

/-- The chain of `n₁ + n₂` steps made of a chain of `n₁` steps followed by a chain of `n₂`
steps. -/
def MonoidChain.glue {n₁ n₂ : ℕ} (c₁ : MonoidChain M n₁) (c₂ : MonoidChain M n₂) :
    MonoidChain M (n₁ + n₂) :=
  ⟨fun i j => c₁.1 (cutFront n₁ n₂ i) (cutFront n₁ n₂ j) * c₂.1 (cutBack n₁ n₂ i) (cutBack n₁ n₂ j),
    fun i j h => by
      beta_reduce
      rw [c₁.2.1 _ _ ((cutFront n₁ n₂).monotone h), c₂.2.1 _ _ ((cutBack n₁ n₂).monotone h),
        mul_one],
    fun i j l h h' => by
      beta_reduce
      rw [mul_mul_mul_comm, c₁.2.2 _ _ _ ((cutFront n₁ n₂).monotone h)
        ((cutFront n₁ n₂).monotone h'), c₂.2.2 _ _ _ ((cutBack n₁ n₂).monotone h)
        ((cutBack n₁ n₂).monotone h')]⟩

/-- The entries of a glued chain. -/
theorem MonoidChain.glue_apply {n₁ n₂ : ℕ} (c₁ : MonoidChain M n₁) (c₂ : MonoidChain M n₂)
    (i j : Fin (n₁ + n₂ + 1)) :
    (c₁.glue c₂).1 i j =
      c₁.1 (cutFront n₁ n₂ i) (cutFront n₁ n₂ j) * c₂.1 (cutBack n₁ n₂ i) (cutBack n₁ n₂ j) :=
  rfl

/-- The first `n₁` steps of a glued chain. -/
theorem MonoidChain.reindex_frontIncl_glue [Preorder M] {n₁ n₂ : ℕ} (c₁ : MonoidChain M n₁)
    (c₂ : MonoidChain M n₂) : MonoidChain.reindex (frontIncl n₁ n₂) (c₁.glue c₂) = c₁ := by
  apply Subtype.ext
  funext i j
  have h1 : ∀ i : Fin (n₁ + 1), cutFront n₁ n₂ (frontIncl n₁ n₂ i) = i := fun i =>
    Fin.ext (by rw [cutFront_val, frontIncl_val]; omega)
  have h2 : ∀ i : Fin (n₁ + 1), cutBack n₁ n₂ (frontIncl n₁ n₂ i) = 0 := fun i =>
    Fin.ext (by rw [cutBack_val, frontIncl_val, Fin.val_zero]; omega)
  rw [MonoidChain.reindex_apply, MonoidChain.glue_apply, h1, h1, h2, h2, c₂.2.1 0 0 le_rfl,
    mul_one]

/-- The last `n₂` steps of a glued chain. -/
theorem MonoidChain.reindex_backIncl_glue [Preorder M] {n₁ n₂ : ℕ} (c₁ : MonoidChain M n₁)
    (c₂ : MonoidChain M n₂) : MonoidChain.reindex (backIncl n₁ n₂) (c₁.glue c₂) = c₂ := by
  apply Subtype.ext
  funext i j
  have h1 : ∀ i : Fin (n₂ + 1), cutFront n₁ n₂ (backIncl n₁ n₂ i) = Fin.last n₁ := fun i =>
    Fin.ext (by rw [cutFront_val, backIncl_val, Fin.val_last]; omega)
  have h2 : ∀ i : Fin (n₂ + 1), cutBack n₁ n₂ (backIncl n₁ n₂ i) = i := fun i =>
    Fin.ext (by rw [cutBack_val, backIncl_val]; omega)
  rw [MonoidChain.reindex_apply, MonoidChain.glue_apply, h1, h1, h2, h2, c₁.2.1 _ _ le_rfl,
    one_mul]

/-- A chain of `n₁ + n₂` steps is its first `n₁` steps glued to its last `n₂` steps. -/
theorem MonoidChain.glue_reindex [Preorder M] {n₁ n₂ : ℕ} (c : MonoidChain M (n₁ + n₂)) :
    (MonoidChain.reindex (frontIncl n₁ n₂) c).glue (MonoidChain.reindex (backIncl n₁ n₂) c) =
      c := by
  refine MonoidChain.ext_of_le fun i j hij => ?_
  have hij' : (i : ℕ) ≤ j := hij
  rw [MonoidChain.glue_apply, MonoidChain.reindex_apply, MonoidChain.reindex_apply]
  rcases le_total (j : ℕ) n₁ with hj | hj
  · have e1 : frontIncl n₁ n₂ (cutFront n₁ n₂ i) = i :=
      Fin.ext (by rw [frontIncl_val, cutFront_val]; omega)
    have e2 : frontIncl n₁ n₂ (cutFront n₁ n₂ j) = j :=
      Fin.ext (by rw [frontIncl_val, cutFront_val]; omega)
    have e3 : backIncl n₁ n₂ (cutBack n₁ n₂ j) ≤ backIncl n₁ n₂ (cutBack n₁ n₂ i) :=
      Fin.le_def.2 (by rw [backIncl_val, cutBack_val, backIncl_val, cutBack_val]; omega)
    rw [e1, e2, c.2.1 _ _ e3, mul_one]
  · rcases le_total (i : ℕ) n₁ with hi | hi
    · have e1 : frontIncl n₁ n₂ (cutFront n₁ n₂ i) = i :=
        Fin.ext (by rw [frontIncl_val, cutFront_val]; omega)
      have e2 : backIncl n₁ n₂ (cutBack n₁ n₂ j) = j :=
        Fin.ext (by rw [backIncl_val, cutBack_val]; omega)
      have e3 : frontIncl n₁ n₂ (cutFront n₁ n₂ j) = backIncl n₁ n₂ (cutBack n₁ n₂ i) :=
        Fin.ext (by rw [frontIncl_val, cutFront_val, backIncl_val, cutBack_val]; omega)
      rw [e1, e2, e3]
      exact c.2.2 _ _ _ (Fin.le_def.2 (by rw [backIncl_val, cutBack_val]; omega))
        (Fin.le_def.2 (by rw [backIncl_val, cutBack_val]; omega))
    · have e1 : backIncl n₁ n₂ (cutBack n₁ n₂ i) = i :=
        Fin.ext (by rw [backIncl_val, cutBack_val]; omega)
      have e2 : backIncl n₁ n₂ (cutBack n₁ n₂ j) = j :=
        Fin.ext (by rw [backIncl_val, cutBack_val]; omega)
      have e3 : frontIncl n₁ n₂ (cutFront n₁ n₂ j) ≤ frontIncl n₁ n₂ (cutFront n₁ n₂ i) :=
        Fin.le_def.2 (by rw [frontIncl_val, cutFront_val, frontIncl_val, cutFront_val]; omega)
      rw [e1, e2, c.2.1 _ _ e3, one_mul]

/-- Gluing is monotone in both chains. -/
theorem MonoidChain.glue_le_glue [Preorder M] [MulLeftMono M] {n₁ n₂ : ℕ}
    {c₁ c₁' : MonoidChain M n₁} {c₂ c₂' : MonoidChain M n₂} (h₁ : c₁ ≤ c₁') (h₂ : c₂ ≤ c₂') :
    c₁.glue c₂ ≤ c₁'.glue c₂' := by
  intro i j
  show c₁.1 (cutFront n₁ n₂ i) (cutFront n₁ n₂ j) * c₂.1 (cutBack n₁ n₂ i) (cutBack n₁ n₂ j) ≤
    c₁'.1 (cutFront n₁ n₂ i) (cutFront n₁ n₂ j) * c₂'.1 (cutBack n₁ n₂ i) (cutBack n₁ n₂ j)
  calc c₁.1 (cutFront n₁ n₂ i) (cutFront n₁ n₂ j) * c₂.1 (cutBack n₁ n₂ i) (cutBack n₁ n₂ j)
      ≤ c₁.1 (cutFront n₁ n₂ i) (cutFront n₁ n₂ j) *
          c₂'.1 (cutBack n₁ n₂ i) (cutBack n₁ n₂ j) := mul_le_mul_right (h₂ _ _) _
    _ = c₂'.1 (cutBack n₁ n₂ i) (cutBack n₁ n₂ j) *
          c₁.1 (cutFront n₁ n₂ i) (cutFront n₁ n₂ j) := mul_comm _ _
    _ ≤ c₂'.1 (cutBack n₁ n₂ i) (cutBack n₁ n₂ j) *
          c₁'.1 (cutFront n₁ n₂ i) (cutFront n₁ n₂ j) := mul_le_mul_right (h₁ _ _) _
    _ = c₁'.1 (cutFront n₁ n₂ i) (cutFront n₁ n₂ j) *
          c₂'.1 (cutBack n₁ n₂ i) (cutBack n₁ n₂ j) := mul_comm _ _

end Glue

section Def

variable (M : Type u) [Monoid M] [Preorder M]

/-- The simplicial object of strings of composable 1-morphisms of the 2-category with one object
given by a preordered monoid `M`: its level `n` is the nerve of the preorder of chains of `n`
composable elements of `M`. -/
def monoidChainNerve : SimplicialObject SSet.{u} where
  obj n := nerve (MonoidChain M n.unop.len)
  map θ := nerveMap (MonoidChain.reindex θ.unop.toOrderHom).monotone.functor
  map_id _ := rfl
  map_comp _ _ := rfl

variable {M}

/-- The vertex of the level `n` given by a chain of length `n`. -/
def monoidChainNerve.vertex {n : ℕ} (c : MonoidChain M n) :
    ((monoidChainNerve M) _⦋n⦌) _⦋0⦌ :=
  nerveEquiv.symm c

/-- Every vertex of the level `n` is given by a chain of length `n`. -/
theorem monoidChainNerve.exists_vertex_eq {n : ℕ} (v : ((monoidChainNerve M) _⦋n⦌) _⦋0⦌) :
    ∃ c : MonoidChain M n, monoidChainNerve.vertex c = v :=
  ⟨nerveEquiv v, nerveEquiv.symm_apply_apply v⟩

/-- Distinct chains give distinct vertices. -/
theorem monoidChainNerve.vertex_injective {n : ℕ} :
    Function.Injective (monoidChainNerve.vertex (M := M) (n := n)) :=
  nerveEquiv.symm.injective

/-- A simplicial operator acts on the vertices of the levels by restriction of chains. -/
theorem monoidChainNerve.map_vertex {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (c : MonoidChain M n) :
    ((monoidChainNerve M).map θ.op).app (op ⦋0⦌) (monoidChainNerve.vertex c) =
      monoidChainNerve.vertex (MonoidChain.reindex θ.toOrderHom c) :=
  rfl

end Def

section Faces

variable {M : Type u} [Monoid M] [Preorder M]

omit [Preorder M] in
/-- A string of one step is the string of the list of its step. -/
theorem MonoidChain.eq_ofList_one (c : MonoidChain M 1) : c = MonoidChain.ofList [c.1 0 1] 1 :=
  MonoidChain.ext_one (MonoidChain.ofList_one_entry _).symm

omit [Preorder M] in
/-- The entries of the string of a list of two elements: the two steps and their product. -/
theorem MonoidChain.ofList_two_entries (a b : M) :
    (MonoidChain.ofList [a, b] 2).1 0 1 = a ∧ (MonoidChain.ofList [a, b] 2).1 1 2 = b ∧
      (MonoidChain.ofList [a, b] 2).1 0 2 = a * b := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [MonoidChain.ofList_apply]

/-- The faces of the level `2` act on vertices by the faces of strings of two steps. -/
theorem monoidChainNerve.δ_vertex (i : Fin 3) (m : MonoidChain M 2) :
    ((monoidChainNerve M).δ i).app (op ⦋0⦌) (monoidChainNerve.vertex m) =
      monoidChainNerve.vertex (MonoidChain.face i m) :=
  rfl

/-- The degeneracy of the level `0` sends its vertex to the string of the unit of `M`. -/
theorem monoidChainNerve.σ_vertex (c : MonoidChain M 0) :
    ((monoidChainNerve M).σ 0).app (op ⦋0⦌) (monoidChainNerve.vertex c) =
      monoidChainNerve.vertex (MonoidChain.ofList [1] 1) := by
  have h : MonoidChain.reindex (SimplexCategory.σ (0 : Fin 1)).toOrderHom c =
      MonoidChain.ofList [1] 1 :=
    MonoidChain.ext_one ((c.2.1 _ _ le_rfl).trans (MonoidChain.ofList_one_entry 1).symm)
  exact congrArg monoidChainNerve.vertex h

/-- The vertex number `i` of a simplex of a level, which is a chain of strings, is the vertex of
the string number `i` of the chain. -/
theorem monoidChainNerve.map_const {n : ℕ} {U : SimplexCategoryᵒᵖ}
    (t : ((monoidChainNerve M) _⦋n⦌).obj U) (i : Fin (U.unop.len + 1)) :
    ((monoidChainNerve M) _⦋n⦌).map (SimplexCategory.const ⦋0⦌ U.unop i).op t =
      monoidChainNerve.vertex (t.obj i) :=
  nerve.ext_of_isThin (funext fun _ => rfl)

end Faces

section Levels

variable (M : Type u) [Monoid M] [Preorder M]

/-- Every level is the nerve of a preorder, hence a quasicategory. -/
theorem monoidChainNerve_quasicategory (n : SimplexCategoryᵒᵖ) :
    ((monoidChainNerve M).obj n).Quasicategory :=
  inferInstanceAs (nerve (MonoidChain M n.unop.len)).Quasicategory

omit [Preorder M] in
/-- There is exactly one string with no step. -/
theorem subsingleton_monoidChain_zero : Subsingleton (MonoidChain M 0) :=
  ⟨fun c c' => Subtype.ext (funext fun i => funext fun j => by
    rw [c.2.1 i j (Fin.le_def.2 (by omega)), c'.2.1 i j (Fin.le_def.2 (by omega))])⟩

/-- The level `0` has at most one simplex in each degree. -/
theorem subsingleton_monoidChainNerve_zero_obj (n : SimplexCategoryᵒᵖ) :
    Subsingleton (((monoidChainNerve M) _⦋0⦌).obj n) :=
  ⟨fun _ _ => nerve.ext_of_isThin (funext fun _ =>
    (subsingleton_monoidChain_zero M).elim _ _)⟩

/-- The level `0` has a simplex in each degree. -/
theorem nonempty_monoidChainNerve_zero_obj (n : SimplexCategoryᵒᵖ) :
    Nonempty (((monoidChainNerve M) _⦋0⦌).obj n) :=
  ⟨(Functor.const (Fin (n.unop.len + 1))).obj (MonoidChain.ofList [] 0)⟩

/-- The level `0`, a point, is a Kan complex. -/
theorem monoidChainNerve_kanComplex_zero : ((monoidChainNerve M) _⦋0⦌).KanComplex := by
  have hT : IsTerminal ((monoidChainNerve M) _⦋0⦌) :=
    IsTerminal.ofUniqueHom
      (fun X => { app := fun n => ↾fun _ => (nonempty_monoidChainNerve_zero_obj M n).some
                  naturality := fun n m f => by
                    ext x
                    exact (subsingleton_monoidChainNerve_zero_obj M m).elim _ _ })
      (fun X φ => by
        ext n x
        exact (subsingleton_monoidChainNerve_zero_obj M n).elim _ _)
  exact SSet.kanComplex_of_trivialFibrations_toUnit
    (SSet.trivialFibrations_toUnit_of_isTerminal_obj hT)

end Levels

section Segal

variable (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- The level `n₁ + n₂` is the product of the levels `n₁` and `n₂`, through the first `n₁` and
the last `n₂` steps of a string. -/
theorem isIso_lift_monoidChainNerve_map (n₁ n₂ : ℕ) :
    IsIso (lift
      ((monoidChainNerve M).map (SimplexCategory.mkHom (⟨Fin.castLE (by omega), fun _ _ h => h⟩ :
        Fin (n₁ + 1) →o Fin (n₁ + n₂ + 1))).op)
      ((monoidChainNerve M).map (SimplexCategory.mkHom
        (⟨Fin.natAdd n₁, fun _ _ h => Nat.add_le_add_left h _⟩ :
          Fin (n₂ + 1) →o Fin (n₁ + n₂ + 1))).op)) :=
  SSet.isIso_lift_nerveMap_of_monotone (MonoidChain.reindex (frontIncl n₁ n₂))
    (MonoidChain.reindex (backIncl n₁ n₂)) MonoidChain.glue
    (fun _ _ _ _ h₁ h₂ => MonoidChain.glue_le_glue h₁ h₂) MonoidChain.reindex_frontIncl_glue
    MonoidChain.reindex_backIncl_glue MonoidChain.glue_reindex

/-- The Segal condition of a simplicial object in quasicategories, for the strings of a
preordered commutative monoid: the level `n₁ + n₂` maps to the comma object of the last vertex
of the level `n₁` and the first vertex of the level `n₂`, over the first `n₁` and the last `n₂`
steps and the constant arrow, by a map inducing equivalences on homotopy categories of
simplicial sets of maps. The map is an isomorphism. -/
theorem monoidChainNerve_segal (n₁ n₂ : ℕ) :
    ∃ s : (monoidChainNerve M) _⦋n₁ + n₂⦌ ⟶ SSet.comma
        ((monoidChainNerve M).map (SimplexCategory.const ⦋0⦌ ⦋n₁⦌ (Fin.last n₁)).op)
          ((monoidChainNerve M).map (SimplexCategory.const ⦋0⦌ ⦋n₂⦌ 0).op),
      s ≫ SSet.comma.toProd _ _ = lift
        ((monoidChainNerve M).map (SimplexCategory.mkHom
          (⟨Fin.castLE (by omega), fun _ _ h => h⟩ : Fin (n₁ + 1) →o Fin (n₁ + n₂ + 1))).op)
        ((monoidChainNerve M).map (SimplexCategory.mkHom
          (⟨Fin.natAdd n₁, fun _ _ h => Nat.add_le_add_left h _⟩ :
            Fin (n₂ + 1) →o Fin (n₁ + n₂ + 1))).op) ∧
      s ≫ SSet.comma.toArrow _ _ = (monoidChainNerve M).map (SimplexCategory.const ⦋0⦌ ⦋n₁ + n₂⦌
        (Fin.natAdd n₁ (0 : Fin (n₂ + 1)))).op ≫
          ((monoidChainNerve M) _⦋0⦌).toEHomStdSimplexZero ≫
          eHomWhiskerRight SSet
            (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) _ ∧
      ∀ A : SSet.{u}, (SSet.hoEHomMap A s).IsEquivalence := by
  obtain ⟨s, h1, h2, h3⟩ := SSet.exists_comma_lift_of_unique
    ((monoidChainNerve M).map (SimplexCategory.const ⦋0⦌ ⦋n₁⦌ (Fin.last n₁)).op)
    ((monoidChainNerve M).map (SimplexCategory.const ⦋0⦌ ⦋n₂⦌ 0).op)
    (subsingleton_monoidChainNerve_zero_obj M) (nonempty_monoidChainNerve_zero_obj M)
    ((monoidChainNerve M).map (SimplexCategory.mkHom
      (⟨Fin.castLE (by omega), fun _ _ h => h⟩ : Fin (n₁ + 1) →o Fin (n₁ + n₂ + 1))).op)
    ((monoidChainNerve M).map (SimplexCategory.mkHom
      (⟨Fin.natAdd n₁, fun _ _ h => Nat.add_le_add_left h _⟩ :
        Fin (n₂ + 1) →o Fin (n₁ + n₂ + 1))).op)
    ((monoidChainNerve M).map (SimplexCategory.const ⦋0⦌ ⦋n₁ + n₂⦌
        (Fin.natAdd n₁ (0 : Fin (n₂ + 1)))).op ≫
          ((monoidChainNerve M) _⦋0⦌).toEHomStdSimplexZero ≫
          eHomWhiskerRight SSet
            (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) _)
  have := h3 (isIso_lift_monoidChainNerve_map M n₁ n₂)
  exact ⟨s, h1, h2, fun A => SSet.isEquivalence_hoEHomMap_of_isIso s A⟩

end Segal

section Ho

variable {M : Type u} [Monoid M] [PartialOrder M]

/-- For a partial order, two vertices of a level name isomorphic objects of its homotopy
category exactly when the strings are equal. -/
theorem monoidChainNerve.nonempty_hoIso_vertex_iff {n : ℕ} (c c' : MonoidChain M n) :
    Nonempty ((SSet.hoFunctor.obj.equiv ((monoidChainNerve M) _⦋n⦌)).symm
        (monoidChainNerve.vertex c) ≅
      (SSet.hoFunctor.obj.equiv ((monoidChainNerve M) _⦋n⦌)).symm
        (monoidChainNerve.vertex c')) ↔ c = c' := by
  refine (SSet.nonempty_hoIso_nerve_iff c c').trans ⟨?_, ?_⟩
  · rintro ⟨e⟩
    exact Subtype.ext (funext fun i => funext fun j =>
      le_antisymm (leOfHom e.hom i j) (leOfHom e.inv i j))
  · rintro rfl
    exact ⟨Iso.refl _⟩

end Ho

end HigherCat
