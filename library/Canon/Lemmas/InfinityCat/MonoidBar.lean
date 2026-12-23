import Canon.InfinityCat.DeltaMonoidal
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# The bar construction of a monoid

The bar construction of a monoid `M` is the functor on the opposite of `Δ¹` that sends `[k]` to
`M^k` and a monotone map `φ` from `[m]` to `[k]` to the map `M^k → M^m` multiplying, in their
order, the entries of index `φ j ≤ i < φ (j + 1)`.  The nerve of its category of elements, over
the nerve of the opposite of `Δ¹`, is the monoidal infinity-category of the monoid `M` regarded
as a monoidal category with the elements of `M` as objects and only identity morphisms.

## Main definitions and results

* `InfinityCat.MonoidBar.barFunctor M`: the bar construction.
* `InfinityCat.MonoidBar.barFunctor_map_cellHom`: the cells of `[k]` induce the projections of
  `M^k`, and `InfinityCat.MonoidBar.barFunctor_segal`: Segal's condition.
* `InfinityCat.MonoidBar.barMap_one`: the maps of the bar construction send families of units
  to families of units.
-/

namespace InfinityCat

namespace MonoidBar

universe u

open CategoryTheory SSet Simplicial Opposite

variable {M : Type u} [Monoid M]

/-- The ordered product `x a * x (a + 1) * ⋯ * x (b - 1)` of the entries of a family of `k`
elements of a monoid; entries of index `≥ k` count as `1`, and the product is `1` when
`b ≤ a`. -/
def segProd {k : ℕ} (x : Fin k → M) (a b : ℕ) : M :=
  ((List.range' a (b - a)).map fun i => if h : i < k then x ⟨i, h⟩ else 1).prod

/-- The empty ordered product is `1`. -/
theorem segProd_self {k : ℕ} (x : Fin k → M) (a : ℕ) : segProd x a a = 1 := by
  simp [segProd]

/-- The ordered product of one entry is that entry. -/
theorem segProd_succ {k : ℕ} (x : Fin k → M) (a : ℕ) (h : a < k) :
    segProd x a (a + 1) = x ⟨a, h⟩ := by
  simp [segProd, h]

/-- Ordered products over adjacent intervals multiply to the ordered product over their
union. -/
theorem segProd_mul {k : ℕ} (x : Fin k → M) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    segProd x a b * segProd x b c = segProd x a c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hbc
  unfold segProd
  rw [← List.prod_append, ← List.map_append]
  have h1 : a + d - a = d := by omega
  have h2 : a + d + e - (a + d) = e := by omega
  have h3 : a + d + e - a = d + e := by omega
  rw [h1, h2, h3]
  have := List.range'_append (s := a) (m := d) (n := e) (step := 1)
  rw [one_mul] at this
  rw [this]

/-- The map `M^k → M^m` of the bar construction induced by a monotone map `φ` from
`{0, …, m}` to `{0, …, k}`: the entry of index `j` of the image of `x` is the ordered product
of the entries of `x` of index `φ j ≤ i < φ (j + 1)`. -/
def barMap {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) (x : Fin k → M) : Fin m → M :=
  fun j => segProd x (φ j.castSucc) (φ j.succ)

/-- An ordered product of entries of the image of `x` is the ordered product of the entries of
`x` over the corresponding interval. -/
theorem segProd_barMap {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) (x : Fin k → M)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ m) :
    segProd (barMap φ x) a b =
      segProd x (φ ⟨a, by omega⟩) (φ ⟨b, by omega⟩) := by
  induction b, hab using Nat.le_induction with
  | base => rw [segProd_self, segProd_self]
  | succ b hab ih =>
    have hb' : b ≤ m := by omega
    rw [← segProd_mul (barMap φ x) hab (Nat.le_succ b), ih hb',
      segProd_succ (barMap φ x) b (by omega)]
    have h1 : (φ ⟨a, by omega⟩ : ℕ) ≤ φ ⟨b, by omega⟩ :=
      Fin.le_def.1 (φ.monotone (Fin.mk_le_mk.2 hab))
    have h2 : (φ ⟨b, by omega⟩ : ℕ) ≤ φ ⟨b + 1, by omega⟩ :=
      Fin.le_def.1 (φ.monotone (Fin.mk_le_mk.2 (Nat.le_succ b)))
    exact segProd_mul x h1 h2

/-- The identity induces the identity of `M^k`. -/
theorem barMap_id {k : ℕ} (x : Fin k → M) : barMap OrderHom.id x = x := by
  funext j
  exact segProd_succ x j j.isLt

/-- The maps of the bar construction compose contravariantly. -/
theorem barMap_comp {l m k : ℕ} (ψ : Fin (l + 1) →o Fin (m + 1))
    (φ : Fin (m + 1) →o Fin (k + 1)) (x : Fin k → M) :
    barMap (φ.comp ψ) x = barMap ψ (barMap φ x) := by
  funext j
  have hj1 : ((ψ j.castSucc : Fin (m + 1)) : ℕ) ≤ ψ j.succ :=
    Fin.le_def.1 (ψ.monotone (Fin.castSucc_lt_succ).le)
  have := segProd_barMap φ x (ψ j.castSucc) (ψ j.succ) hj1 (by omega)
  exact this.symm

variable (M) in
/-- The bar construction of the monoid `M`, as a functor on the opposite of `Δ¹`: it sends
`[k]` to `M^k` and a monotone map `φ` from `[m]` to `[k]` to the map `M^k → M^m` that
multiplies, in their order, the entries of index `φ j ≤ i < φ (j + 1)`. -/
def barFunctor : (DeltaN.{u} 1)ᵒᵖ ⥤ Type u where
  obj X := Fin (X.unop.shape 0).len → M
  map f := ↾(barMap (f.unop 0).toOrderHom)
  map_id X := by
    ext x
    exact congrFun (barMap_id x) _
  map_comp f g := by
    ext x
    exact congrFun (barMap_comp (g.unop 0).toOrderHom (f.unop 0).toOrderHom x) _

/-- In the bar construction the inert morphism that picks out a cell of `[k]` induces the
projection of `M^k` onto the entry of that cell. -/
theorem barFunctor_map_cellHom (I : Fin 1 → SimplexCategory) (c : DeltaN.Cell I)
    (x : Fin (I 0).len → M) (j : Fin 1) :
    (barFunctor M).map (DeltaN.cellHom.{u} I c).op x j = x (c 0) := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  change segProd x ((SimplexCategory.mkOfSucc (c 0)).toOrderHom (Fin.castSucc (0 : Fin 1)))
    ((SimplexCategory.mkOfSucc (c 0)).toOrderHom (Fin.succ (0 : Fin 1))) = _
  have h0 : ((SimplexCategory.mkOfSucc (c 0)).toOrderHom (Fin.castSucc (0 : Fin 1)) : ℕ) = c 0 :=
    rfl
  have h1 : ((SimplexCategory.mkOfSucc (c 0)).toOrderHom (Fin.succ (0 : Fin 1)) : ℕ) =
      (c 0 : ℕ) + 1 := rfl
  rw [h0, h1]
  exact segProd_succ x (c 0) (c 0).isLt

variable (M) in
/-- Segal's condition for the bar construction: the maps induced by the cells of `[k]` identify
`M^k` with the product of `k` copies of `M`. -/
theorem barFunctor_segal (I : Fin 1 → SimplexCategory) :
    Function.Bijective fun (a : (barFunctor.{u} M).obj (op (DeltaN.of I))) (c : DeltaN.Cell I) =>
      (barFunctor M).map (DeltaN.cellHom I c).op a := by
  constructor
  · intro x y h
    funext i
    have := congrFun (congrFun h ((Equiv.piUnique fun k => Fin (I k).len).symm i)) (0 : Fin 1)
    exact ((barFunctor_map_cellHom I _ x 0).symm.trans this).trans
      (barFunctor_map_cellHom I _ y 0)
  · intro y
    refine ⟨fun i => y ((Equiv.piUnique fun k => Fin (I k).len).symm i) (0 : Fin 1), ?_⟩
    funext c j
    have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst hj
    refine (barFunctor_map_cellHom I c _ 0).trans ?_
    have hc : (Equiv.piUnique fun k => Fin (I k).len).symm (c 0) = c :=
      (Equiv.piUnique fun k => Fin (I k).len).symm_apply_apply c
    rw [hc]

/-- An ordered product of units is the unit. -/
theorem segProd_one {k : ℕ} (a b : ℕ) : segProd (fun _ : Fin k => (1 : M)) a b = 1 := by
  unfold segProd
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  split_ifs <;> rfl

/-- The maps of the bar construction send the family of units to the family of units. -/
theorem barMap_one {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) :
    barMap φ (fun _ : Fin k => (1 : M)) = fun _ => 1 :=
  funext fun _ => segProd_one _ _

end MonoidBar

end InfinityCat
