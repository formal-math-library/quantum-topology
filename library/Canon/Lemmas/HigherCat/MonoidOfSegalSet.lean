import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal
import Mathlib.CategoryTheory.SingleObj

/-!
# The monoid of a strict Segal set with one vertex

In a simplicial set with one vertex in which every path of edges is the spine of exactly one
simplex, the edges form a monoid: the product `x * y` is the long edge of the triangle with
edges `y` and `x`. The simplicial set is the nerve of this monoid, naturally in the simplicial
set.

## Main definitions and results

* `HigherCat.edgeMonoid T v`: the monoid of edges.
* `HigherCat.monoidOfSegalSet G`: the monoids of edges of a functorial family of such sets.
* `HigherCat.monoidOfSegalSetNerveIso G`: the family is that of the nerves of its monoids.
* `HigherCat.nerveEdgeMulEquiv M`: the monoid of edges of the nerve of a monoid `M` is `M`.
-/

universe v u

open CategoryTheory Simplicial Opposite SimplexCategory

namespace HigherCat

section

variable (T : SSet.{u}) [T.IsStrictSegal] [Subsingleton (T _⦋0⦌)] (v : T _⦋0⦌)

/-- The edge from the vertex `i` to the vertex `j` of a simplex. -/
def edgeBetween {n : ℕ} (x : T _⦋n⦌) (i j : Fin (n + 1)) (h : i ≤ j) : T _⦋1⦌ :=
  T.map (mkOfLe i j h).op x

omit [T.IsStrictSegal] [Subsingleton (T _⦋0⦌)] in
/-- The edge between two vertices of a face is the edge between their images. -/
theorem edgeBetween_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : T _⦋n⦌) (i j : Fin (m + 1)) (h : i ≤ j) :
    edgeBetween T (T.map f.op x) i j h =
      edgeBetween T x (f.toOrderHom i) (f.toOrderHom j) (f.toOrderHom.monotone h) := by
  rw [edgeBetween, edgeBetween, ← Functor.map_comp_apply, ← op_comp]
  exact congrArg (fun g : ⦋1⦌ ⟶ ⦋n⦌ => T.map g.op x) (by ext k; fin_cases k <;> rfl)

/-- Simplices with the same short edges are equal. -/
theorem ext_of_edgeBetween {n : ℕ} (x y : T _⦋n⦌)
    (h : ∀ i : Fin n, edgeBetween T x i.castSucc i.succ (Fin.castSucc_le_succ i) =
      edgeBetween T y i.castSucc i.succ (Fin.castSucc_le_succ i)) : x = y := by
  refine (SSet.StrictSegal.ofIsStrictSegal T).spineInjective
    (SSet.Path.ext (funext fun _ => Subsingleton.elim (α := T _⦋0⦌) _ _) (funext fun i => ?_))
  exact h i

/-- The simplex with given short edges. -/
noncomputable def simplexOfEdges {n : ℕ} (f : Fin n → T _⦋1⦌) : T _⦋n⦌ :=
  (SSet.StrictSegal.ofIsStrictSegal T).spineToSimplex
    { vertex := fun _ => v
      arrow := f
      arrow_src := fun _ => Subsingleton.elim (α := T _⦋0⦌) _ _
      arrow_tgt := fun _ => Subsingleton.elim (α := T _⦋0⦌) _ _ }

/-- The short edges of the simplex with given short edges are the given ones. -/
theorem edgeBetween_simplexOfEdges {n : ℕ} (f : Fin n → T _⦋1⦌) (i : Fin n) :
    edgeBetween T (simplexOfEdges T v f) i.castSucc i.succ (Fin.castSucc_le_succ i) = f i :=
  SSet.StrictSegal.spineToSimplex_arrow _ i _

/-- The product of two edges: `x * y` is the long edge of the triangle whose first edge is `y`
and whose second edge is `x`. -/
noncomputable def edgeMul (x y : T _⦋1⦌) : T _⦋1⦌ :=
  edgeBetween T (simplexOfEdges T v ![y, x]) 0 2 (by decide)

/-- The long edge of a triangle of a simplex is the product of its two short edges. -/
theorem edgeMul_edgeBetween {n : ℕ} (x : T _⦋n⦌) {i j l : Fin (n + 1)} (h₁ : i ≤ j) (h₂ : j ≤ l) :
    edgeMul T v (edgeBetween T x j l h₂) (edgeBetween T x i j h₁) =
      edgeBetween T x i l (h₁.trans h₂) := by
  have e : simplexOfEdges T v ![edgeBetween T x i j h₁, edgeBetween T x j l h₂] =
      T.map (mkOfLeComp i j l h₁ h₂).op x := by
    refine ext_of_edgeBetween T _ _ fun a => ?_
    rw [edgeBetween_simplexOfEdges, edgeBetween_map]
    fin_cases a <;> rfl
  rw [edgeMul, e, edgeBetween_map]
  rfl

omit [T.IsStrictSegal] in
/-- The edge from a vertex to itself is the degenerate edge. -/
theorem edgeBetween_self {n : ℕ} (x : T _⦋n⦌) (i : Fin (n + 1)) :
    edgeBetween T x i i le_rfl = T.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v := by
  have e : mkOfLe i i le_rfl =
      SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋n⦌ i := by
    ext k
    fin_cases k <;> rfl
  rw [edgeBetween, e, op_comp, Functor.map_comp_apply]
  exact congrArg _ (Subsingleton.elim _ _)

omit [T.IsStrictSegal] [Subsingleton (T _⦋0⦌)] in
/-- An edge is the edge between its two vertices. -/
theorem edgeBetween_zero_one (a : T _⦋1⦌) : edgeBetween T a 0 1 (by decide) = a := by
  rw [edgeBetween, show mkOfLe (n := 1) 0 1 (by decide) = 𝟙 ⦋1⦌ from by
    ext k; fin_cases k <;> rfl]
  exact Functor.map_id_apply T _ a

/-- The monoid of edges of a strict Segal set with one vertex. -/
@[instance_reducible]
noncomputable def edgeMonoid : Monoid (T _⦋1⦌) where
  mul := edgeMul T v
  one := T.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v
  mul_assoc a b c := by
    let s : T _⦋3⦌ := simplexOfEdges T v ![c, b, a]
    have h01 : edgeBetween T s 0 1 (by decide) = c := edgeBetween_simplexOfEdges T v _ 0
    have h12 : edgeBetween T s 1 2 (by decide) = b := edgeBetween_simplexOfEdges T v _ 1
    have h23 : edgeBetween T s 2 3 (by decide) = a := edgeBetween_simplexOfEdges T v _ 2
    show edgeMul T v (edgeMul T v a b) c = edgeMul T v a (edgeMul T v b c)
    rw [← h01, ← h12, ← h23, edgeMul_edgeBetween, edgeMul_edgeBetween, edgeMul_edgeBetween,
      edgeMul_edgeBetween]
  one_mul a := by
    have h := edgeMul_edgeBetween T v a (zero_le : (0 : Fin 2) ≤ 1) (le_refl (1 : Fin 2))
    rwa [edgeBetween_self T v a 1, edgeBetween_zero_one T a] at h
  mul_one a := by
    have h := edgeMul_edgeBetween T v a (le_refl (0 : Fin 2)) (zero_le : (0 : Fin 2) ≤ 1)
    rwa [edgeBetween_self T v a 0, edgeBetween_zero_one T a] at h

/-- A map of strict Segal sets with one vertex carries the product of two edges to the product
of their images. -/
theorem app_edgeMul {T' : SSet.{u}} [T'.IsStrictSegal] [Subsingleton (T' _⦋0⦌)] (v' : T' _⦋0⦌)
    (f : T ⟶ T') (x y : T _⦋1⦌) :
    f.app (op ⦋1⦌) (edgeMul T v x y) =
      edgeMul T' v' (f.app (op ⦋1⦌) x) (f.app (op ⦋1⦌) y) := by
  let s := simplexOfEdges T v ![y, x]
  have h : ∀ i j h, f.app (op ⦋1⦌) (edgeBetween T s i j h) =
      edgeBetween T' (f.app (op ⦋2⦌) s) i j h :=
    fun i j h => NatTrans.naturality_apply f _ _
  have hy : edgeBetween T s 0 1 (by decide) = y := edgeBetween_simplexOfEdges _ _ _ 0
  have hx : edgeBetween T s 1 2 (by decide) = x := edgeBetween_simplexOfEdges _ _ _ 1
  conv_rhs => rw [← hx, ← hy, h, h, edgeMul_edgeBetween]
  exact h 0 2 (by decide)

end

variable {C : Type*} [Category.{v} C] (G : C ⥤ SSet.{u}) [∀ c, (G.obj c).IsStrictSegal]
  [∀ c, Unique ((G.obj c) _⦋0⦌)]

/-- The monoid of edges of the value at `c`. -/
noncomputable def edgeMonCat (c : C) : MonCat.{u} :=
  @MonCat.of ((G.obj c) _⦋1⦌) (edgeMonoid (G.obj c) default)

/-- The map of monoids of edges given by a morphism of the indexing category. -/
noncomputable def edgeMonHom {c d : C} (φ : c ⟶ d) : edgeMonCat G c ⟶ edgeMonCat G d :=
  letI := edgeMonoid (G.obj c) default
  letI := edgeMonoid (G.obj d) default
  MonCat.ofHom (X := (G.obj c) _⦋1⦌) (Y := (G.obj d) _⦋1⦌)
    { toFun := (G.map φ).app (op ⦋1⦌)
      map_one' := by
        change (G.map φ).app (op ⦋1⦌) ((G.obj c).map _ default) = (G.obj d).map _ default
        rw [NatTrans.naturality_apply]
        exact congrArg _ (Subsingleton.elim _ _)
      map_mul' := app_edgeMul (G.obj c) default default (G.map φ) }

/-- On an edge the map of monoids of edges is the map of edges. -/
theorem edgeMonHom_apply {c d : C} (φ : c ⟶ d) (x : edgeMonCat G c) :
    (edgeMonHom G φ).hom x = (G.map φ).app (op ⦋1⦌) x :=
  rfl

/-- The monoids of edges of a family of strict Segal sets with one vertex, functorially. -/
noncomputable def monoidOfSegalSet : C ⥤ MonCat.{u} where
  obj := edgeMonCat G
  map φ := edgeMonHom G φ
  map_id c := by
    refine MonCat.hom_ext (MonoidHom.ext fun x => ?_)
    rw [edgeMonHom_apply, G.map_id]
    rfl
  map_comp φ ψ := by
    refine MonCat.hom_ext (MonoidHom.ext fun x => ?_)
    rw [edgeMonHom_apply, G.map_comp]
    rfl

/-- The nerve of a monoid, as a functor. -/
def monoidNerveFunctor : MonCat.{u} ⥤ SSet.{u} where
  obj M := nerve (SingleObj M)
  map f := nerveMap (SingleObj.mapHom _ _ f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A simplex as a chain of edges. -/
noncomputable def chainOfSimplex (c : C) {n : ℕ} (x : (G.obj c) _⦋n⦌) :
    ComposableArrows (SingleObj (edgeMonCat G c)) n where
  obj _ := SingleObj.star _
  map f := edgeBetween (G.obj c) x _ _ (leOfHom f)
  map_id i := edgeBetween_self (G.obj c) default x i
  map_comp f g := (edgeMul_edgeBetween (G.obj c) default x (leOfHom f) (leOfHom g)).symm

/-- A family of strict Segal sets with one vertex is the family of nerves of its monoids of
edges. -/
noncomputable def monoidOfSegalSetNerveIso : G ≅ monoidOfSegalSet G ⋙ monoidNerveFunctor :=
  NatIso.ofComponents (fun c => NatIso.ofComponents
    (fun Δ => Equiv.toIso (Equiv.ofBijective
      (fun x => (chainOfSimplex G c (n := Δ.unop.len) x :
        (nerve (SingleObj (edgeMonCat G c))).obj Δ))
      ⟨fun x y h => by
        refine ext_of_edgeBetween (G.obj c) x y fun i => ?_
        have := CategoryTheory.Functor.congr_hom h (homOfLE (Fin.castSucc_le_succ i))
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at this
        exact this,
      fun F => ⟨simplexOfEdges (G.obj c) default fun i =>
          F.map (homOfLE (Fin.castSucc_le_succ i)), by
        refine ComposableArrows.ext (fun _ => rfl) fun i hi => ?_
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact edgeBetween_simplexOfEdges (G.obj c) default _ ⟨i, hi⟩⟩⟩))
    (fun {Δ Δ'} g => by
      ext x
      refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact edgeBetween_map (G.obj c) g.unop x a b (leOfHom f)))
    (fun {c d} φ => by
      ext Δ x
      refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact (NatTrans.naturality_apply (G.map φ) _ x).symm)

/-- The monoid of edges of the nerve of a monoid is the monoid: an edge goes to its element. -/
noncomputable def nerveEdgeMulEquiv (M : Type u) [Monoid M] [(nerve (SingleObj M)).IsStrictSegal]
    [Subsingleton ((nerve (SingleObj M)) _⦋0⦌)] (v : (nerve (SingleObj M)) _⦋0⦌) :
    letI := edgeMonoid (nerve (SingleObj M)) v
    (nerve (SingleObj M)) _⦋1⦌ ≃* M :=
  letI := edgeMonoid (nerve (SingleObj M)) v
  { toFun := fun e => ComposableArrows.hom e
    invFun := fun m => ComposableArrows.mk₁ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) m
    left_inv := fun e => ComposableArrows.ext₁ rfl rfl (by simp)
    right_inv := fun m => rfl
    map_mul' := fun x y => by
      let s := simplexOfEdges (nerve (SingleObj M)) v ![y, x]
      have hy : edgeBetween (nerve (SingleObj M)) s 0 1 (by decide) = y :=
        edgeBetween_simplexOfEdges _ _ _ 0
      have hx : edgeBetween (nerve (SingleObj M)) s 1 2 (by decide) = x :=
        edgeBetween_simplexOfEdges _ _ _ 1
      show ComposableArrows.hom (edgeBetween (nerve (SingleObj M)) s 0 2 (by decide)) =
        ComposableArrows.hom x * ComposableArrows.hom y
      conv_rhs => rw [← hx, ← hy]
      exact (s : ComposableArrows (SingleObj M) 2).map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
        (homOfLE (by decide : (1 : Fin 3) ≤ 2)) }

end HigherCat
