import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Rims over a category with no arrows but identities

Let `K` be a thin category in which every arrow is a loop.  The chains of `K ⋆ [n]` are the
images of the simplices of `Δ[n + 1]` under the cones at the objects of `K`, those missing a vertex
of `[n]` coming from the horn at `0`.  So maps on the rim are families of maps on the horn that
agree away from `0`.

## Main results

* `InfinityCat.FreeSections.exists_rim_desc`: maps on the rim from maps on horns.
* `InfinityCat.FreeSections.exists_join_desc`: maps on the join from maps on simplices.
* `InfinityCat.FreeSections.rim_hom_ext`, `InfinityCat.FreeSections.join_hom_ext`.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat.FreeSections

open NerveCone

variable {K : Type u} [Category.{v} K]

/-- The position of an object of `K ⋆ [n]` in `[n + 1]`. -/
def spot {n : ℕ} : Join K (Fin (n + 1)) → Fin (n + 2)
  | .left _ => 0
  | .right i => i.succ

/-- Arrows go up. -/
theorem spot_le {n : ℕ} {z z' : Join K (Fin (n + 1))} (f : z ⟶ z') : spot z ≤ spot z' := by
  cases f with
  | left a b g => exact le_rfl
  | right a b g => exact Fin.succ_le_succ_iff.2 (leOfHom g)
  | edge c d => exact Fin.zero_le _

/-- The chain of `K ⋆ [n]` at an object `k`: first `k`, then `[n]`. -/
def coneFunctor (k : K) (n : ℕ) : Fin (n + 2) ⥤ Join K (Fin (n + 1)) where
  obj i := Fin.cases (motive := fun _ => Join K (Fin (n + 1))) (.left k) .right i
  map {i j} f := by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact 𝟙 _
      | succ j => exact Join.edge k j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd (leOfHom f) (not_le.2 (Fin.succ_pos i))
      | succ j => exact (Join.inclRight K _).map (homOfLE (Fin.succ_le_succ_iff.1 (leOfHom f)))
  map_id i := by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact (Join.inclRight K _).map_id i
  map_comp {i j l} f g := by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero =>
        induction l using Fin.cases with
        | zero => exact (Category.id_comp _).symm
        | succ l => exact (Category.id_comp _).symm
      | succ j =>
        induction l using Fin.cases with
        | zero => exact absurd (leOfHom g) (not_le.2 (Fin.succ_pos j))
        | succ l => exact Subsingleton.elim (α := PUnit) _ _
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd (leOfHom f) (not_le.2 (Fin.succ_pos i))
      | succ j =>
        induction l using Fin.cases with
        | zero => exact absurd (leOfHom g) (not_le.2 (Fin.succ_pos j))
        | succ l => exact (Join.inclRight K _).map_comp _ _

theorem spot_coneFunctor (k : K) (n : ℕ) (i : Fin (n + 2)) :
    spot ((coneFunctor k n).obj i) = i := by
  induction i using Fin.cases <;> rfl

/-- The cone at `k`, as a simplex of the nerve. -/
def coneSimplex (k : K) (n : ℕ) :
    (Δ[n + 1] : SSet.{max u v}) ⟶ nerve (Join K (Fin (n + 1))) :=
  SSet.yonedaEquiv.symm (coneFunctor k n)

/-- The simplex of `Δ[n + 1]` under a chain of `K ⋆ [n]`. -/
def collapse {n : ℕ} {d : SimplexCategoryᵒᵖ} (x : (nerve (Join K (Fin (n + 1)))).obj d) :
    (Δ[n + 1] : SSet.{max u v}).obj d :=
  stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => spot ((x : ComposableArrows _ d.unop.len).obj i),
      fun _ _ h => spot_le ((x : ComposableArrows _ d.unop.len).map (homOfLE h))⟩)

theorem collapse_map {n : ℕ} {d d' : SimplexCategoryᵒᵖ} (φ : d ⟶ d')
    (x : (nerve (Join K (Fin (n + 1)))).obj d) :
    collapse ((nerve (Join K (Fin (n + 1)))).map φ x) =
      (Δ[n + 1] : SSet.{max u v}).map φ (collapse x) :=
  rfl

/-- The cone at `k` of a simplex is at the spots of that simplex. -/
theorem collapse_coneSimplex (k : K) {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (y : (Δ[n + 1] : SSet.{max u v}).obj d) : collapse ((coneSimplex k n).app d y) = y := by
  refine stdSimplex.ext _ _ fun i => ?_
  exact spot_coneFunctor k n _

/-- A chain misses a vertex of `[n]` exactly when its spots lie in the horn at `0`. -/
theorem mem_rim_iff {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (x : (nerve (Join K (Fin (n + 1)))).obj d) :
    x ∈ (rim K n).obj d ↔ collapse x ∈ (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{max u v}).Subcomplex).obj d := by
  obtain ⟨⟨m⟩⟩ := d
  rw [mem_horn_iff_notMem_range]
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l.succ, Fin.succ_ne_zero l, fun ⟨i, hi⟩ => hl i ?_⟩
    change spot ((x : ComposableArrows _ m).obj i) = l.succ at hi
    rcases hx : (x : ComposableArrows _ m).obj i with a | b
    · rw [hx] at hi
      exact absurd hi.symm (Fin.succ_ne_zero l)
    · rw [hx] at hi
      exact congrArg Join.right (Fin.succ_injective _ hi)
  · rintro ⟨j, hj, hj'⟩
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hj
    exact ⟨l, fun i hi => hj' ⟨i, congrArg spot hi⟩⟩

/-- The horn at `0` in the rim, by the cone at `k`. -/
def rimPart (k : K) (n : ℕ) : (Λ[n + 1, 0] : SSet.{max u v}) ⟶ (rim K n : SSet.{max u v}) :=
  Subcomplex.lift ((Λ[n + 1, 0] : (Δ[n + 1] : SSet.{max u v}).Subcomplex).ι ≫ coneSimplex k n) (by
    rintro d _ ⟨y, rfl⟩
    refine (mem_rim_iff _).2 ?_
    change collapse ((coneSimplex k n).app d y.1) ∈ _
    rw [collapse_coneSimplex]
    exact y.2)

theorem rimPart_ι (k : K) (n : ℕ) : rimPart k n ≫ (rim K n).ι =
    (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{max u v}).Subcomplex).ι ≫ coneSimplex k n :=
  Subcomplex.lift_ι _ _

section

variable [Quiver.IsThin K] [Nonempty K] (hK : ∀ {k k' : K}, (k ⟶ k') → k = k')

/-- The object of `K` of the first object of a chain, if it has one. -/
def label {n : ℕ} {d : SimplexCategoryᵒᵖ} (x : (nerve (Join K (Fin (n + 1)))).obj d) : K :=
  match (x : ComposableArrows _ d.unop.len).obj 0 with
  | .left k => k
  | .right _ => Classical.arbitrary K

omit [Quiver.IsThin K] in
include hK in
/-- The left objects of a chain are its label. -/
theorem obj_eq_label {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (x : (nerve (Join K (Fin (n + 1)))).obj d) {i : Fin (d.unop.len + 1)} {k : K}
    (hi : (x : ComposableArrows _ d.unop.len).obj i = .left k) : k = label x := by
  have f := (x : ComposableArrows _ d.unop.len).map (homOfLE (Fin.zero_le i))
  rw [hi] at f
  rcases h0 : (x : ComposableArrows _ d.unop.len).obj 0 with a | b
  · rw [h0] at f
    simp only [label, h0]
    exact (hK f.down).symm
  · rw [h0] at f
    exact (Join.false_of_right_to_left f).elim

include hK in
/-- **Every chain is the cone of its spots at its label.** -/
theorem coneSimplex_collapse {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (x : (nerve (Join K (Fin (n + 1)))).obj d) :
    (coneSimplex (label x) n).app d (collapse x) = x := by
  have hsub : ∀ a b : Join K (Fin (n + 1)), Subsingleton (a ⟶ b) := fun a b => ⟨fun f g => by
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg ULift.up (Subsingleton.elim f.down g.down)
    · exact Subsingleton.elim (α := PUnit) f g
    · exact (Join.false_of_right_to_left f).elim
    · exact congrArg ULift.up (Subsingleton.elim f.down g.down)⟩
  refine CategoryTheory.Functor.ext (fun i => ?_) fun _ _ _ => (hsub _ _).elim _ _
  change (coneFunctor (label x) n).obj (spot ((x : ComposableArrows _ d.unop.len).obj i)) = _
  rcases hi : (x : ComposableArrows _ d.unop.len).obj i with a | b
  · exact congrArg Join.left (obj_eq_label hK x hi).symm
  · rfl

include hK in
/-- Maps out of the nerve of `K ⋆ [n]` are determined on the cones. -/
theorem join_hom_ext {n : ℕ} {X : SSet.{max u v}} {f g : nerve (Join K (Fin (n + 1))) ⟶ X}
    (h : ∀ k, coneSimplex k n ≫ f = coneSimplex k n ≫ g) : f = g := by
  ext d x
  rw [← coneSimplex_collapse hK x]
  exact congrArg (fun φ : (Δ[n + 1] : SSet.{max u v}) ⟶ X => φ.app d (collapse x)) (h _)

include hK in
/-- Maps out of the rim are determined on the horns. -/
theorem rim_hom_ext {n : ℕ} {X : SSet.{max u v}} {f g : (rim K n : SSet.{max u v}) ⟶ X}
    (h : ∀ k, rimPart k n ≫ f = rimPart k n ≫ g) : f = g := by
  ext d ⟨x, hx⟩
  have e : (rimPart (label x) n).app d ⟨collapse x, (mem_rim_iff x).1 hx⟩ = ⟨x, hx⟩ :=
    Subtype.ext (coneSimplex_collapse hK x)
  rw [← e]
  exact congrArg (fun φ : (Λ[n + 1, 0] : SSet.{max u v}) ⟶ X => φ.app d _) (h _)

end

/-- A simplex missing a vertex is a simplex of the face opposite it. -/
theorem exists_app_δ_eq.{w} {n : ℕ} {d : SimplexCategoryᵒᵖ} (j : Fin (n + 2))
    (y : (Δ[n + 1] : SSet.{w}).obj d) (h : ∀ i, stdSimplex.asOrderHom y i ≠ j) :
    ∃ y', (stdSimplex.δ j : (Δ[n] : SSet.{w}) ⟶ _).app d y' = y := by
  choose f hf using fun i => Fin.exists_succAbove_eq (h i)
  refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨f, fun a b hab =>
    (Fin.succAbove_le_succAbove_iff (p := j)).1 ?_⟩), stdSimplex.ext _ _ fun i => hf i⟩
  rw [hf a, hf b]
  exact (stdSimplex.asOrderHom y).monotone hab

variable [Nonempty K] (hK : ∀ {k k' : K}, (k ⟶ k') → k = k') {X : SSet.{max u v}}

include hK in
/-- **A family of maps on the horns that agree away from `0` is a map on the rim.** -/
theorem exists_rim_desc {r : ℕ} (h : K → ((Λ[r + 2, 0] : SSet.{max u v}) ⟶ X))
    (hagree : ∀ (k k' : K) (j : Fin (r + 3)) (hj : j ≠ 0),
      stdSimplex.δ 0 ≫ horn.ι 0 j hj ≫ h k = stdSimplex.δ 0 ≫ horn.ι 0 j hj ≫ h k') :
    ∃ f : (rim K (r + 1) : SSet.{max u v}) ⟶ X, ∀ k, rimPart k (r + 1) ≫ f = h k := by
  -- the value at a simplex that avoids `0` does not depend on `k`
  have hfree : ∀ (k k' : K) {d : SimplexCategoryᵒᵖ} (y : (Λ[r + 2, 0] : SSet.{max u v}).obj d),
      (∀ i, stdSimplex.asOrderHom y.1 i ≠ 0) → (h k).app d y = (h k').app d y := by
    intro k k' d y hy
    obtain ⟨j, hj, hj'⟩ : ∃ j : Fin (r + 3), j ≠ 0 ∧ ∀ i, stdSimplex.asOrderHom y.1 i ≠ j := by
      obtain ⟨⟨m⟩⟩ := d
      obtain ⟨j, hj, hj'⟩ := (mem_horn_iff_notMem_range y.1 0).1 y.2
      exact ⟨j, hj, fun i hi => hj' ⟨i, hi⟩⟩
    obtain ⟨y₁, hy₁⟩ := exists_app_δ_eq j y.1 hj'
    obtain ⟨z, hz⟩ := exists_app_δ_eq 0 y₁ fun i hi => hy i (by
      rw [← hy₁]
      change j.succAbove (stdSimplex.asOrderHom y₁ i) = 0
      rw [hi]
      exact Fin.succAbove_ne_zero_zero hj)
    have e : (horn.ι 0 j hj).app d ((stdSimplex.δ 0).app d z) = y := Subtype.ext (by
      rw [hz, ← hy₁]
      exact congrArg (fun φ : (Δ[r + 1] : SSet.{max u v}) ⟶ _ => φ.app d y₁) (horn.ι_ι 0 j hj))
    rw [← e]
    exact congrArg (fun φ : (Δ[r] : SSet.{max u v}) ⟶ X => φ.app d z) (hagree k k' j hj)
  let v : ∀ {d : SimplexCategoryᵒᵖ} (x : (rim K (r + 1) : SSet.{max u v}).obj d),
      (Λ[r + 2, 0] : SSet.{max u v}).obj d := fun x => ⟨collapse x.1, (mem_rim_iff x.1).1 x.2⟩
  refine ⟨⟨fun d => ↾fun x => (h (label x.1)).app d (v x),
    fun d d' φ => ConcreteCategory.hom_ext _ _ fun x => ?_⟩, fun k => ?_⟩
  · change (h (label ((rim K (r + 1) : SSet.{max u v}).map φ x).1)).app d'
      ((Λ[r + 2, 0] : SSet.{max u v}).map φ (v x)) = X.map φ ((h (label x.1)).app d (v x))
    refine Eq.trans ?_ (NatTrans.naturality_apply (h (label x.1)) φ (v x))
    let x' := (rim K (r + 1) : SSet.{max u v}).map φ x
    rcases h0 : (x'.1 : ComposableArrows _ d'.unop.len).obj 0 with a | b
    · have e₁ : label x'.1 = a := (obj_eq_label hK x'.1 h0).symm
      have e₂ : a = label x.1 :=
        obj_eq_label hK x.1 (i := φ.unop.toOrderHom 0) h0
      rw [show label ((rim K (r + 1) : SSet.{max u v}).map φ x).1 = label x.1 from e₁.trans e₂]
    · refine hfree _ _ _ fun i hi => ?_
      have f := (x'.1 : ComposableArrows _ d'.unop.len).map (homOfLE (Fin.zero_le i))
      rw [h0] at f
      change spot ((x'.1 : ComposableArrows _ d'.unop.len).obj i) = 0 at hi
      rcases hx : (x'.1 : ComposableArrows _ d'.unop.len).obj i with a | c
      · rw [hx] at f
        exact (Join.false_of_right_to_left f).elim
      · rw [hx] at hi
        exact Fin.succ_ne_zero c hi
  · ext d y
    have ev : v ((rimPart k (r + 1)).app d y) = y := Subtype.ext (collapse_coneSimplex k y.1)
    change (h (label ((rimPart k (r + 1)).app d y).1)).app d (v ((rimPart k (r + 1)).app d y)) = _
    rw [ev]
    by_cases h0 : stdSimplex.asOrderHom y.1 0 = 0
    · have e : k = label ((rimPart k (r + 1)).app d y).1 :=
        obj_eq_label hK _ (i := 0) (congrArg (coneFunctor k (r + 1)).obj h0)
      rw [← e]
      rfl
    · refine hfree _ _ _ fun i hi => h0 (le_antisymm ?_ (Fin.zero_le _))
      exact ((stdSimplex.asOrderHom y.1).monotone (Fin.zero_le i)).trans_eq hi

omit [Nonempty K] in
/-- The cones agree on the simplices avoiding `0`. -/
theorem coneSimplex_app_eq_of_ne_zero (k k' : K) {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (y : (Δ[n + 1] : SSet.{max u v}).obj d) (hy : ∀ i, stdSimplex.asOrderHom y i ≠ 0) :
    (coneSimplex k n).app d y = (coneSimplex k' n).app d y := by
  refine CategoryTheory.Functor.ext (fun i => ?_) fun i j f => ?_
  · obtain ⟨l, hl⟩ := Fin.exists_succ_eq.2 (hy i)
    change (coneFunctor k n).obj (stdSimplex.asOrderHom y i) =
      (coneFunctor k' n).obj (stdSimplex.asOrderHom y i)
    rw [← hl]
    rfl
  · obtain ⟨l, hl⟩ := Fin.exists_succ_eq.2 (hy j)
    have e : ((coneSimplex k n).app d y).obj j = Join.right l := by
      change (coneFunctor k n).obj (stdSimplex.asOrderHom y j) = _
      rw [← hl]
      rfl
    have := hom_right_subsingleton (((coneSimplex k n).app d y).obj i) l
    exact (e ▸ this : Subsingleton (((coneSimplex k n).app d y).obj i ⟶ _)).elim _ _

include hK in
/-- **A family of maps on simplices that agree away from `0` is a map on the join.** -/
theorem exists_join_desc {n : ℕ} (g : K → ((Δ[n + 1] : SSet.{max u v}) ⟶ X))
    (hagree : ∀ k k', stdSimplex.δ 0 ≫ g k = stdSimplex.δ 0 ≫ g k') :
    ∃ G : nerve (Join K (Fin (n + 1))) ⟶ X, ∀ k, coneSimplex k n ≫ G = g k := by
  have hfree : ∀ (k k' : K) {d : SimplexCategoryᵒᵖ} (y : (Δ[n + 1] : SSet.{max u v}).obj d),
      (∀ i, stdSimplex.asOrderHom y i ≠ 0) → (g k).app d y = (g k').app d y := by
    intro k k' d y hy
    obtain ⟨z, rfl⟩ := exists_app_δ_eq 0 y hy
    exact congrArg (fun φ : (Δ[n] : SSet.{max u v}) ⟶ X => φ.app d z) (hagree k k')
  refine ⟨⟨fun d => ↾fun x => (g (label x)).app d (collapse x),
    fun d d' φ => ConcreteCategory.hom_ext _ _ fun x => ?_⟩, fun k => ?_⟩
  · change (g (label ((nerve _).map φ x))).app d' ((Δ[n + 1] : SSet.{max u v}).map φ (collapse x)) =
      X.map φ ((g (label x)).app d (collapse x))
    refine Eq.trans ?_ (NatTrans.naturality_apply (g (label x)) φ (collapse x))
    let x' := (nerve (Join K (Fin (n + 1)))).map φ x
    rcases h0 : (x' : ComposableArrows _ d'.unop.len).obj 0 with a | b
    · have e₁ : label x' = a := (obj_eq_label hK x' h0).symm
      have e₂ : a = label x := obj_eq_label hK x (i := φ.unop.toOrderHom 0) h0
      rw [show label ((nerve _).map φ x) = label x from e₁.trans e₂]
    · refine hfree _ _ _ fun i hi => ?_
      have f := (x' : ComposableArrows _ d'.unop.len).map (homOfLE (Fin.zero_le i))
      rw [h0] at f
      change spot ((x' : ComposableArrows _ d'.unop.len).obj i) = 0 at hi
      rcases hx : (x' : ComposableArrows _ d'.unop.len).obj i with a | c
      · rw [hx] at f
        exact (Join.false_of_right_to_left f).elim
      · rw [hx] at hi
        exact Fin.succ_ne_zero c hi
  · ext d y
    change (g (label ((coneSimplex k n).app d y))).app d
      (collapse ((coneSimplex k n).app d y)) = _
    rw [collapse_coneSimplex]
    by_cases h0 : stdSimplex.asOrderHom y 0 = 0
    · have e : k = label ((coneSimplex k n).app d y) :=
        obj_eq_label hK _ (i := 0) (congrArg (coneFunctor k n).obj h0)
      rw [← e]
      rfl
    · refine hfree _ _ _ fun i hi => h0 (le_antisymm ?_ (Fin.zero_le _))
      exact ((stdSimplex.asOrderHom y).monotone (Fin.zero_le i)).trans_eq hi

end InfinityCat.FreeSections
