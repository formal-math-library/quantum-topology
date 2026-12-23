import Canon.Lemmas.InfinityCat.Operators.Basic
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Binary products of operations

In a category of operators an operation out of an object `a` is a morphism to an object over
`{*, 1}`.  Its selection is the pointed map below it.  Two operations with disjoint selections
give a morphism into the pair of their targets, so, followed by the coCartesian arrow to the
tensor product, an operation to the tensor product: their combination.

The laws of this combination are those of a tensor product, and the coherence of the monoidal
category of operations follows from them.

## Main results

* `InfinityCat.Operators.combine`: the combination of two operations.
* `InfinityCat.Operators.isUniversalArrow_combine`: it is coCartesian if both operations are.
-/

universe w u v

open CategoryTheory

namespace InfinityCat

namespace Operators

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}

/-- The objects over `{*, 1}`, with the morphisms over the identity. -/
abbrev Colour (P : E ⥤ FinPtd.{w}) : Type u := P.Fiber (FinPtd.of.{w} 1)

/-- A morphism of objects over `{*, 1}` lies over the identity. -/
theorem map_colourHom {x y : Colour P} (u : x ⟶ y) :
    P.map u.1 = eqToHom (x.2.trans y.2.symm) :=
  have : P.IsHomLift (𝟙 (FinPtd.of.{w} 1)) u.1 := u.2
  (IsHomLift.fac' P (𝟙 (FinPtd.of.{w} 1)) u.1).trans (by simp)

/-- The selection of an operation: the pointed map to `{*, 1}` below it. -/
def selection {a : E} {x : Colour P} (f : a ⟶ x.1) : P.obj a ⟶ FinPtd.of.{w} 1 :=
  P.map f ≫ eqToHom x.2

theorem selection_comp {a b : E} {x : Colour P} (h : a ⟶ b) (f : b ⟶ x.1) :
    selection (h ≫ f) = P.map h ≫ selection f := by
  simp [selection]

@[simp]
theorem selection_comp_colourHom {a : E} {x y : Colour P} (f : a ⟶ x.1) (u : x ⟶ y) :
    selection (f ≫ u.1) = selection f := by
  simp [selection, map_colourHom]

/-- Two selections are disjoint if no point is selected by both. -/
def Disjoint {m : FinPtd.{w}} (φ ψ : m ⟶ FinPtd.of.{w} 1) : Prop :=
  ∀ k, φ k = none ∨ ψ k = none

/-- The union of two selections. -/
def union {m : FinPtd.{w}} (φ ψ : m ⟶ FinPtd.of.{w} 1) : m ⟶ FinPtd.of.{w} 1 :=
  fun k => (φ k).or (ψ k)

/-- The selection of no point. -/
def noPoint (m : FinPtd.{w}) : m ⟶ FinPtd.of.{w} 1 := fun _ => none

theorem Disjoint.symm {m : FinPtd.{w}} {φ ψ : m ⟶ FinPtd.of.{w} 1} (h : Disjoint φ ψ) :
    Disjoint ψ φ :=
  fun k => (h k).symm

theorem disjoint_noPoint_left {m : FinPtd.{w}} (φ : m ⟶ FinPtd.of.{w} 1) :
    Disjoint (noPoint m) φ :=
  fun _ => Or.inl rfl

theorem disjoint_noPoint_right {m : FinPtd.{w}} (φ : m ⟶ FinPtd.of.{w} 1) :
    Disjoint φ (noPoint m) :=
  fun _ => Or.inr rfl

theorem Disjoint.comp {m m' : FinPtd.{w}} {φ ψ : m ⟶ FinPtd.of.{w} 1} (h : Disjoint φ ψ)
    (χ : m' ⟶ m) : Disjoint (χ ≫ φ) (χ ≫ ψ) := by
  intro k
  change (χ k).bind φ = none ∨ (χ k).bind ψ = none
  rcases χ k with _ | l
  · exact Or.inl rfl
  · exact h l

theorem comp_union {m m' : FinPtd.{w}} (χ : m' ⟶ m) (φ ψ : m ⟶ FinPtd.of.{w} 1) :
    χ ≫ union φ ψ = union (χ ≫ φ) (χ ≫ ψ) := by
  funext k
  change (χ k).bind (union φ ψ) = ((χ k).bind φ).or ((χ k).bind ψ)
  rcases χ k with _ | l <;> rfl

theorem union_comm {m : FinPtd.{w}} (φ ψ : m ⟶ FinPtd.of.{w} 1) : union φ ψ = union ψ φ := by
  funext k
  change (φ k).or (ψ k) = (ψ k).or (φ k)
  rcases φ k with _ | a <;> rcases ψ k with _ | b <;> simp
  exact Subsingleton.elim (α := Fin 1) a b

theorem union_assoc {m : FinPtd.{w}} (φ ψ χ : m ⟶ FinPtd.of.{w} 1) :
    union (union φ ψ) χ = union φ (union ψ χ) := by
  funext k
  exact Option.or_assoc

@[simp]
theorem union_noPoint_left {m : FinPtd.{w}} (φ : m ⟶ FinPtd.of.{w} 1) :
    union (noPoint m) φ = φ :=
  rfl

@[simp]
theorem union_noPoint_right {m : FinPtd.{w}} (φ : m ⟶ FinPtd.of.{w} 1) :
    union φ (noPoint m) = φ := by
  funext k
  exact Option.or_none

theorem disjoint_union_left {m : FinPtd.{w}} {φ ψ χ : m ⟶ FinPtd.of.{w} 1} :
    Disjoint (union φ ψ) χ ↔ Disjoint φ χ ∧ Disjoint ψ χ := by
  simp only [Disjoint, union, Option.or_eq_none_iff]
  grind

theorem disjoint_union_right {m : FinPtd.{w}} {φ ψ χ : m ⟶ FinPtd.of.{w} 1} :
    Disjoint φ (union ψ χ) ↔ Disjoint φ ψ ∧ Disjoint φ χ := by
  simp only [Disjoint, union, Option.or_eq_none_iff]
  grind

/-- The maps `ρ^i` for different `i` are disjoint. -/
theorem disjoint_rho {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    Disjoint (FinPtd.rho.{w} n i) (FinPtd.rho.{w} n j) := by
  intro k
  change (if k = i then some (0 : Fin 1) else none) = none ∨
    (if k = j then some (0 : Fin 1) else none) = none
  grind

/-- Two operations with equal selections are parallel over pointed finite sets. -/
theorem map_eq_of_selection_eq {a : E} {x y : Colour P} {f : a ⟶ x.1} {g : a ⟶ y.1}
    (h : selection f = selection g) :
    P.map f ≫ eqToHom (x.2.trans y.2.symm) = P.map g := by
  rw [← cancel_mono (eqToHom y.2)]
  simpa [selection] using h

/-- Morphisms out of the target of a universal operation that agree on it are equal. -/
theorem colourHom_ext {a : E} {x y : Colour P} {f : a ⟶ x.1} (hf : IsUniversalArrow P f)
    {u v : x ⟶ y} (h : f ≫ u.1 = f ≫ v.1) : u = v :=
  Subtype.ext (hf.hom_ext (by rw [map_colourHom, map_colourHom]) h)

/-- The morphism from the target of a universal operation to that of a parallel one. -/
noncomputable def desc {a : E} {x y : Colour P} {f : a ⟶ x.1} (hf : IsUniversalArrow P f)
    (g : a ⟶ y.1) (h : selection f = selection g) : x ⟶ y :=
  let c := hf y.1 g _ (map_eq_of_selection_eq h)
  ⟨c.choose, IsHomLift.of_fac' P _ _ x.2 y.2 (by rw [c.choose_spec.1.1]; simp)⟩

@[reassoc (attr := simp)]
theorem fac_desc {a : E} {x y : Colour P} {f : a ⟶ x.1} {hf : IsUniversalArrow P f}
    {g : a ⟶ y.1} {h : selection f = selection g} : f ≫ (desc hf g h).1 = g :=
  (hf y.1 g _ (map_eq_of_selection_eq h)).choose_spec.1.2

/-- Two parallel universal operations have isomorphic targets. -/
noncomputable def descIso {a : E} {x y : Colour P} {f : a ⟶ x.1} {g : a ⟶ y.1}
    (hf : IsUniversalArrow P f) (hg : IsUniversalArrow P g) (h : selection f = selection g) :
    x ≅ y where
  hom := desc hf g h
  inv := desc hg f h.symm
  hom_inv_id := colourHom_ext hf (by
    change f ≫ (desc hf g h).1 ≫ (desc hg f h.symm).1 = f ≫ 𝟙 _
    simp)
  inv_hom_id := colourHom_ext hg (by
    change g ≫ (desc hg f h.symm).1 ≫ (desc hf g h).1 = g ≫ 𝟙 _
    simp)

@[reassoc (attr := simp)]
theorem fac_descIso {a : E} {x y : Colour P} {f : a ⟶ x.1} {g : a ⟶ y.1}
    {hf : IsUniversalArrow P f} {hg : IsUniversalArrow P g} {h : selection f = selection g} :
    f ≫ (descIso hf hg h).hom.1 = g :=
  fac_desc (hf := hf) (h := h)

/-- The selection of a projection of a tuple is `ρ^i`. -/
theorem selection_proj {n : ℕ} {a : E} {x : Fin n → Colour P} {π : ∀ i, a ⟶ (x i).1}
    (hπ : IsOperatorTuple P π) (ha : P.obj a = FinPtd.of n) (i : Fin n) :
    selection (π i) = eqToHom ha ≫ FinPtd.rho.{w} n i := by
  have := (hπ i).toIsHomLift
  simp [selection, IsHomLift.fac' P (FinPtd.rho.{w} n i) (π i)]

/-- A family of operations with pairwise disjoint selections comes from a morphism into a
tuple. -/
theorem exists_into_tuple (hP : IsOperatorCategory P) {n : ℕ} {a : E} {x : Fin n → Colour P}
    {π : ∀ i, a ⟶ (x i).1} (hπ : IsOperatorTuple P π) (ha : P.obj a = FinPtd.of n) {b : E}
    (f : ∀ i, b ⟶ (x i).1) (hf : ∀ i j, i ≠ j → Disjoint (selection (f i)) (selection (f j))) :
    ∃ h : b ⟶ a, ∀ i, h ≫ π i = f i := by
  classical
  let φ : P.obj b ⟶ FinPtd.of.{w} n := fun k =>
    if hk : ∃ i, selection (f i) k ≠ none then some hk.choose else none
  have hφ : ∀ i, φ ≫ FinPtd.rho.{w} n i = selection (f i) := by
    intro i
    funext k
    change (φ k).bind (FinPtd.rho.{w} n i) = selection (f i) k
    by_cases hk : ∃ j, selection (f j) k ≠ none
    · have hφk : φ k = some hk.choose := dif_pos hk
      rw [hφk]
      change (if hk.choose = i then some (0 : Fin 1) else none) = _
      split
      · rename_i e
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (e ▸ hk.choose_spec)
        rw [hc]
        exact congrArg some (Subsingleton.elim (α := Fin 1) 0 c)
      · rename_i e
        exact (((hf _ _ e) k).resolve_left hk.choose_spec).symm
    · have hφk : φ k = none := dif_neg hk
      rw [hφk]
      push Not at hk
      exact (hk i).symm
  obtain ⟨h, ⟨-, hh⟩, -⟩ := hP.existsUnique_components π ha hπ b φ f fun i =>
    IsHomLift.of_fac P _ _ rfl (x i).2 (by rw [hφ i]; simp [selection])
  exact ⟨h, hh⟩

section

variable (hP : IsOperatorCategory P)

/-- The tuple of a pair of objects. -/
noncomputable def pairObj (x y : Colour P) : E :=
  (hP.exists_tuple (fun i : Fin 2 => (![x, y] i).1) fun i => (![x, y] i).2).choose

/-- The projections of the pair. -/
noncomputable def pairProj (x y : Colour P) (i : Fin 2) : pairObj hP x y ⟶ (![x, y] i).1 :=
  (hP.exists_tuple (fun i : Fin 2 => (![x, y] i).1) fun i => (![x, y] i).2).choose_spec.choose i

theorem pairObj_spec (x y : Colour P) :
    P.obj (pairObj hP x y) = FinPtd.of 2 ∧ IsOperatorTuple P (pairProj hP x y) :=
  (hP.exists_tuple (fun i : Fin 2 => (![x, y] i).1) fun i => (![x, y] i).2).choose_spec.choose_spec

/-- The first projection of a pair. -/
noncomputable def pairFst (x y : Colour P) : pairObj hP x y ⟶ x.1 := pairProj hP x y 0

/-- The second projection of a pair. -/
noncomputable def pairSnd (x y : Colour P) : pairObj hP x y ⟶ y.1 := pairProj hP x y 1

theorem pairObj_hom_ext {x y : Colour P} {a : E} {h h' : a ⟶ pairObj hP x y}
    (h₀ : h ≫ pairFst hP x y = h' ≫ pairFst hP x y)
    (h₁ : h ≫ pairSnd hP x y = h' ≫ pairSnd hP x y) : h = h' :=
  (pairObj_spec hP x y).2.hom_ext hP (pairObj_spec hP x y).1 (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)

/-- The target of a chosen coCartesian lift of a selection. -/
noncomputable def liftColour (a : E) (φ : P.obj a ⟶ FinPtd.of.{w} 1) : Colour P :=
  ⟨(hP.exists_lift a φ).choose,
    have := (hP.exists_lift a φ).choose_spec.choose_spec.toIsHomLift
    IsHomLift.codomain_eq P φ (hP.exists_lift a φ).choose_spec.choose⟩

/-- A chosen universal operation with a given selection. -/
noncomputable def liftOp (a : E) (φ : P.obj a ⟶ FinPtd.of.{w} 1) :
    a ⟶ (liftColour hP a φ).1 :=
  (hP.exists_lift a φ).choose_spec.choose

theorem isUniversalArrow_liftOp (a : E) (φ : P.obj a ⟶ FinPtd.of.{w} 1) :
    IsUniversalArrow P (liftOp hP a φ) :=
  isUniversalArrow_of_isStronglyCocartesian (hP.exists_lift a φ).choose_spec.choose_spec

@[simp]
theorem selection_liftOp (a : E) (φ : P.obj a ⟶ FinPtd.of.{w} 1) :
    selection (liftOp hP a φ) = φ := by
  have : P.IsHomLift φ (liftOp hP a φ) :=
    (hP.exists_lift a φ).choose_spec.choose_spec.toIsHomLift
  simp [selection, IsHomLift.fac' P φ (liftOp hP a φ)]

/-- The tensor product, the target of the coCartesian arrow out of the pair over the map that
folds `{*, 1, 2}`. -/
noncomputable def tensorColour (x y : Colour P) : Colour P :=
  liftColour hP (pairObj hP x y) (eqToHom (pairObj_spec hP x y).1 ≫ FinPtd.fold.{w} 2)

/-- The coCartesian arrow from a pair to the tensor product. -/
noncomputable def mul (x y : Colour P) : pairObj hP x y ⟶ (tensorColour hP x y).1 :=
  liftOp hP _ _

theorem isUniversalArrow_mul (x y : Colour P) : IsUniversalArrow P (mul hP x y) :=
  isUniversalArrow_liftOp hP _ _

/-- The folding map of two points is the union of `ρ^0` and `ρ^1`. -/
theorem fold_two : FinPtd.fold.{w} 2 = union (FinPtd.rho.{w} 2 0) (FinPtd.rho.{w} 2 1) := by
  funext (k : Fin 2)
  fin_cases k <;> rfl

theorem selection_mul (x y : Colour P) :
    selection (mul hP x y) =
      union (selection (pairFst hP x y)) (selection (pairSnd hP x y)) := by
  obtain ⟨ha, hπ⟩ := pairObj_spec hP x y
  have hsel := fun i => selection_proj (x := ![x, y]) hπ ha i
  refine Eq.trans ?_ (congrArg₂ union (hsel 0) (hsel 1)).symm
  rw [← comp_union, ← fold_two]
  exact selection_liftOp hP _ _

theorem exists_pairing {a : E} {x y : Colour P} (f : a ⟶ x.1) (g : a ⟶ y.1)
    (H : Disjoint (selection f) (selection g)) :
    ∃ h : a ⟶ pairObj hP x y, h ≫ pairFst hP x y = f ∧ h ≫ pairSnd hP x y = g := by
  obtain ⟨h, hh⟩ := exists_into_tuple hP (pairObj_spec hP x y).2 (pairObj_spec hP x y).1
    (Fin.cons (α := fun i : Fin 2 => a ⟶ (![x, y] i).1) f (Fin.cons g fun i => i.elim0))
    (by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact H
      · exact H.symm
      · exact absurd rfl hij)
  exact ⟨h, hh 0, hh 1⟩

/-- The combination of two operations with disjoint selections. -/
noncomputable def combine {a : E} {x y : Colour P} (f : a ⟶ x.1) (g : a ⟶ y.1)
    (H : Disjoint (selection f) (selection g)) : a ⟶ (tensorColour hP x y).1 :=
  (exists_pairing hP f g H).choose ≫ mul hP x y

/-- The combination is computed by any morphism into the pair with the two components. -/
theorem combine_eq {a : E} {x y : Colour P} {f : a ⟶ x.1} {g : a ⟶ y.1}
    (H : Disjoint (selection f) (selection g)) {h : a ⟶ pairObj hP x y}
    (h₀ : h ≫ pairFst hP x y = f) (h₁ : h ≫ pairSnd hP x y = g) :
    combine hP f g H = h ≫ mul hP x y := by
  obtain ⟨e₀, e₁⟩ := (exists_pairing hP f g H).choose_spec
  rw [combine, pairObj_hom_ext hP (e₀.trans h₀.symm) (e₁.trans h₁.symm)]

/-- Equal operations have equal combinations. -/
theorem combine_congr {a : E} {x y : Colour P} {f f' : a ⟶ x.1} {g g' : a ⟶ y.1}
    (hf : f = f') (hg : g = g') (H : Disjoint (selection f) (selection g)) :
    combine hP f g H = combine hP f' g' (hf ▸ hg ▸ H) := by
  subst hf hg
  rfl

/-- Combination is natural in the source. -/
theorem comp_combine {a b : E} (k : b ⟶ a) {x y : Colour P} (f : a ⟶ x.1) (g : a ⟶ y.1)
    (H : Disjoint (selection f) (selection g)) :
    k ≫ combine hP f g H = combine hP (k ≫ f) (k ≫ g) (by simpa [selection_comp] using H.comp (P.map k)) := by
  obtain ⟨e₀, e₁⟩ := (exists_pairing hP f g H).choose_spec
  refine Eq.trans ?_ (combine_eq hP _ (h := k ≫ (exists_pairing hP f g H).choose)
    ((Category.assoc _ _ _).trans (congrArg (k ≫ ·) e₀)) ((Category.assoc _ _ _).trans (congrArg (k ≫ ·) e₁))).symm
  rw [combine, Category.assoc]

@[simp]
theorem selection_combine {a : E} {x y : Colour P} (f : a ⟶ x.1) (g : a ⟶ y.1)
    (H : Disjoint (selection f) (selection g)) :
    selection (combine hP f g H) = union (selection f) (selection g) := by
  obtain ⟨e₀, e₁⟩ := (exists_pairing hP f g H).choose_spec
  rw [combine, selection_comp, selection_mul, comp_union]
  congr 1
  · exact (selection_comp _ _).symm.trans (congrArg selection e₀)
  · exact (selection_comp _ _).symm.trans (congrArg selection e₁)

/-- The combination of universal operations is universal. -/
theorem isUniversalArrow_combine {a : E} {x y : Colour P} {f : a ⟶ x.1} {g : a ⟶ y.1}
    (H : Disjoint (selection f) (selection g)) (hf : IsUniversalArrow P f)
    (hg : IsUniversalArrow P g) : IsUniversalArrow P (combine hP f g H) := by
  obtain ⟨e₀, e₁⟩ := (exists_pairing hP f g H).choose_spec
  refine IsUniversalArrow.comp ?_ (isUniversalArrow_mul hP x y)
  refine (pairObj_spec hP x y).2.isUniversalArrow_of_components hP (pairObj_spec hP x y).1 _ ?_
  intro i
  fin_cases i
  · change IsUniversalArrow P (_ ≫ pairFst hP x y)
    rw [e₀]
    exact hf
  · change IsUniversalArrow P (_ ≫ pairSnd hP x y)
    rw [e₁]
    exact hg

/-- The empty tuple. -/
noncomputable def emptyObj : E :=
  (hP.exists_tuple (n := 0) (fun i => i.elim0) fun i => i.elim0).choose

theorem obj_emptyObj : P.obj (emptyObj hP) = FinPtd.of 0 :=
  (hP.exists_tuple (n := 0) (fun i => i.elim0) fun i => i.elim0).choose_spec.choose_spec.1

/-- The empty tuple is terminal. -/
theorem existsUnique_toEmpty (a : E) : ∃! _ : a ⟶ emptyObj hP, True := by
  obtain ⟨π, ha, hπ⟩ := (hP.exists_tuple (n := 0) (fun i => i.elim0) fun i => i.elim0).choose_spec
  obtain ⟨h, -, -⟩ := hP.existsUnique_components π ha hπ a (fun _ => none) (fun i => i.elim0)
    fun i => i.elim0
  exact ⟨h, trivial, fun h' _ => hπ.hom_ext hP ha fun i => i.elim0⟩

/-- The unit object, the target of the coCartesian arrow out of the empty tuple. -/
noncomputable def unitColour : Colour P :=
  liftColour hP (emptyObj hP) (noPoint (P.obj (emptyObj hP)))

/-- The operation that selects nothing, with value the unit object. -/
noncomputable def unitOp (a : E) : a ⟶ (unitColour hP).1 :=
  (existsUnique_toEmpty hP a).choose ≫ liftOp hP (emptyObj hP) _

@[simp]
theorem comp_unitOp {a b : E} (k : b ⟶ a) : k ≫ unitOp hP a = unitOp hP b :=
  (Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ liftOp hP (emptyObj hP) _)
    ((existsUnique_toEmpty hP b).unique (y₁ := k ≫ _) trivial trivial))

@[simp]
theorem selection_unitOp (a : E) : selection (unitOp hP a) = noPoint (P.obj a) := by
  refine (selection_comp _ (liftOp hP (emptyObj hP) (noPoint _))).trans ?_
  rw [selection_liftOp]
  funext k
  change Option.bind _ (fun _ => none) = none
  simp

/-- The operation to the unit object is universal. -/
theorem isUniversalArrow_unitOp (a : E) : IsUniversalArrow P (unitOp hP a) := by
  obtain ⟨π, ha, hπ⟩ := (hP.exists_tuple (n := 0) (fun i => i.elim0) fun i => i.elim0).choose_spec
  exact (hπ.isUniversalArrow_of_components hP ha _ fun i => i.elim0).comp
    (isUniversalArrow_liftOp hP _ _)

end

end Operators

end InfinityCat
