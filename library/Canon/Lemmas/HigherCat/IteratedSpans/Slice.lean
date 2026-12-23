import Canon.Lemmas.HigherCat.IteratedSpans.Basic

/-!
# Shapes of iterated spans in one direction

The shapes of a grid of iterated spans in which the number of steps in one direction varies: the
slices of an n-uple simplicial space.

## Main definitions

* `HigherCat.SpanShape.slice i k f`: the map of shapes given by a map `f` of direction `i`.
* `HigherCat.SpanShape.widen i x`: the shape `x` with the longest interval in direction `i`.
* `HigherCat.SpanShape.edge i k x`: the shape of a single step in direction `i`.

## Main results

* `HigherCat.SpanShape.isCut_slice`: two steps are cut into the first and the second.
-/

open CategoryTheory Simplicial

namespace HigherCat

section Slice

variable {n : ℕ} (i : Fin n) (k : Fin n → SimplexCategory) {a b : SimplexCategory}

/-- The direction that varies in a slice. -/
theorem sliceFunctor_comp_eval :
    sliceFunctor i k ⋙ Pi.eval (fun _ => SimplexCategory) i = 𝟭 SimplexCategory :=
  if_pos rfl

/-- The other directions do not vary. -/
theorem sliceFunctor_map_of_ne {j : Fin n} (hj : j ≠ i) (f g : a ⟶ b) :
    (sliceFunctor i k).map f j = (sliceFunctor i k).map g j := by
  have h : ∀ G : SimplexCategory ⥤ SimplexCategory, G = (Functor.const _).obj (k j) →
      G.map f = G.map g := by
    rintro _ rfl
    rfl
  exact h (sliceFunctor i k ⋙ Pi.eval (fun _ => SimplexCategory) j) (if_neg hj)

instance : Subsingleton (Fin (((sliceFunctor i k).obj ⦋0⦌ i).len + 1)) := by
  have h : ∀ G : SimplexCategory ⥤ SimplexCategory, G = 𝟭 _ →
      Subsingleton (Fin ((G.obj ⦋0⦌).len + 1)) := by
    rintro _ rfl
    exact inferInstanceAs (Subsingleton (Fin 1))
  exact h _ (sliceFunctor_comp_eval i k)

end Slice

namespace SpanShape

variable {n : ℕ} {m : SegalGamma} (i : Fin n) {k : Fin n → SimplexCategory}

/-- The shape with the longest interval in direction `i`. -/
def widen : SpanShape m k →o SpanShape m k where
  toFun x := ⟨Function.update x.box i ⊤, x.labels, x.zero_notMem⟩
  monotone' x y h := ⟨fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simpa [hj] using h.1 j, h.2⟩

theorem widen_box_self (x : SpanShape m k) : (widen i x).box i = ⊤ :=
  Function.update_self ..

theorem widen_box_of_ne {j : Fin n} (hj : j ≠ i) (x : SpanShape m k) :
    (widen i x).box j = x.box j :=
  Function.update_of_ne hj ..

theorem le_widen (x : SpanShape m k) : x ≤ widen i x := by
  refine ⟨fun j => ?_, le_rfl⟩
  rcases eq_or_ne j i with rfl | hj
  · exact le_top.trans_eq (widen_box_self j x).symm
  · exact (widen_box_of_ne i hj x).ge

variable (k) in
/-- The shapes of a slice along a map of the direction that varies. -/
abbrev slice {a b : SimplexCategory} (f : a ⟶ b) :
    SpanShape m ((sliceFunctor i k).obj a) →o SpanShape m ((sliceFunctor i k).obj b) :=
  map (𝟙 m) ((sliceFunctor i k).map f)

variable {a b c : SimplexCategory}

theorem slice_id (x : SpanShape m ((sliceFunctor i k).obj a)) : slice i k (𝟙 a) x = x := by
  rw [slice, CategoryTheory.Functor.map_id]
  rfl

theorem slice_comp (f : a ⟶ b) (g : b ⟶ c) (x : SpanShape m ((sliceFunctor i k).obj a)) :
    slice i k (f ≫ g) x = slice i k g (slice i k f x) := by
  rw [slice, Functor.map_comp]
  rfl

variable {i}

/-- The other directions do not vary. -/
theorem slice_box_of_ne {j : Fin n} (hj : j ≠ i) (f g : a ⟶ b)
    (x : SpanShape m ((sliceFunctor i k).obj a)) :
    (slice i k f x).box j = (slice i k g x).box j :=
  congrArg (fun h => (x.box j).map (SimplexCategory.Hom.toOrderHom h))
    (sliceFunctor_map_of_ne i k hj f g)

/-- Shapes of the slice with a single place are determined by the other directions. -/
theorem eq_of_box {x y : SpanShape m ((sliceFunctor i k).obj ⦋0⦌)}
    (h : ∀ j ≠ i, x.box j = y.box j) (hl : x.labels = y.labels) : x = y := by
  refine SpanShape.ext (funext fun j => ?_) hl
  rcases eq_or_ne j i with rfl | hj
  · exact NonemptyInterval.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  · exact h j hj

theorem slice_widen_slice (v : ⦋0⦌ ⟶ ⦋1⦌) (σ : ⦋1⦌ ⟶ ⦋0⦌)
    (x : SpanShape m ((sliceFunctor i k).obj ⦋0⦌)) :
    slice i k σ (widen i (slice i k v x)) = x := by
  refine eq_of_box (fun j hj => ?_) rfl
  refine (congrArg (fun y => NonemptyInterval.map _ y) (widen_box_of_ne i hj _)).trans ?_
  refine (congrArg (fun y : SpanShape m _ => y.box j) (slice_comp i v σ x).symm).trans ?_
  exact (slice_box_of_ne hj _ (𝟙 _) x).trans (congrArg (fun y => y.box j) (slice_id i x))

/-- An interval with at most two places is a place or the longest one. -/
theorem eq_slice_or_eq_widen (x : SpanShape m ((sliceFunctor i k).obj ⦋1⦌)) :
    (∃ (v : Fin 2) (x₀ : SpanShape m ((sliceFunctor i k).obj ⦋0⦌)),
      x = slice i k (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) x₀) ∨ x = widen i x := by
  have h : ∀ (G : SimplexCategory ⥤ SimplexCategory) (_ : G = 𝟭 _)
      (I : NonemptyInterval (Fin ((G.obj ⦋1⦌).len + 1))), (∃ v : Fin 2,
        ∀ J : NonemptyInterval (Fin ((G.obj ⦋0⦌).len + 1)),
          I = J.map (G.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)).toOrderHom) ∨ I = ⊤ := by
    rintro _ rfl (⟨⟨p, q⟩, h⟩ : NonemptyInterval (Fin 2))
    rcases eq_or_ne p q with rfl | hpq
    · exact .inl ⟨p, fun J => rfl⟩
    · have hp : p = 0 := by have h : p ≤ q := h; omega
      have hq : q = 1 := by have h : p ≤ q := h; omega
      subst hp hq
      exact .inr rfl
  obtain ⟨v, hv⟩ | hx := h _ (sliceFunctor_comp_eval i k) (x.box i)
  · refine .inl ⟨v, slice i k (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) x,
      SpanShape.ext (funext fun j => ?_) rfl⟩
    rcases eq_or_ne j i with rfl | hj
    · exact hv _
    · rw [← slice_comp, slice_box_of_ne hj _ (𝟙 _), slice_id]
  · refine .inr (SpanShape.ext (funext fun j => ?_) rfl)
    rcases eq_or_ne j i with rfl | hj
    · exact hx.trans (widen_box_self j x).symm
    · exact (widen_box_of_ne i hj x).symm

/-- The longest interval with two places is cut in the slice with three places. -/
theorem isCut_slice (x : SpanShape m ((sliceFunctor i k).obj ⦋0⦌)) (v : ⦋0⦌ ⟶ ⦋1⦌) :
    IsCut i (slice i k (SimplexCategory.δ 1) (widen i (slice i k v x)))
      (slice i k (SimplexCategory.δ 2) (widen i (slice i k v x)))
      (slice i k (SimplexCategory.δ 0) (widen i (slice i k v x)))
      (slice i k (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) x) := by
  have h : ∀ (G : SimplexCategory ⥤ SimplexCategory) (_ : G = 𝟭 _)
      (I : NonemptyInterval (Fin ((G.obj ⦋0⦌).len + 1))),
      (G.map (SimplexCategory.δ (2 : Fin 3))).toOrderHom ⊥ =
        (G.map (SimplexCategory.δ (1 : Fin 3))).toOrderHom ⊥ ∧
      (G.map (SimplexCategory.δ (2 : Fin 3))).toOrderHom ⊤ =
        (G.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)).toOrderHom I.fst ∧
      (G.map (SimplexCategory.δ (0 : Fin 3))).toOrderHom ⊥ =
        (G.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)).toOrderHom I.snd ∧
      (G.map (SimplexCategory.δ (0 : Fin 3))).toOrderHom ⊤ =
        (G.map (SimplexCategory.δ (1 : Fin 3))).toOrderHom ⊤ ∧
      (G.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)).toOrderHom I.fst =
        (G.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)).toOrderHom I.snd := by
    rintro _ rfl I
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h _ (sliceFunctor_comp_eval i k) (x.box i)
  have hf := widen_box_self i (slice i k v x)
  have fst (f : ⦋1⦌ ⟶ ⦋2⦌) : ((slice i k f (widen i (slice i k v x))).box i).fst =
      ((sliceFunctor i k).map f i).toOrderHom ⊥ :=
    congrArg (fun I : NonemptyInterval (Fin (((sliceFunctor i k).obj ⦋1⦌ i).len + 1)) =>
      ((sliceFunctor i k).map f i).toOrderHom I.fst) hf
  have snd (f : ⦋1⦌ ⟶ ⦋2⦌) : ((slice i k f (widen i (slice i k v x))).box i).snd =
      ((sliceFunctor i k).map f i).toOrderHom ⊤ :=
    congrArg (fun I : NonemptyInterval (Fin (((sliceFunctor i k).obj ⦋1⦌ i).len + 1)) =>
      ((sliceFunctor i k).map f i).toOrderHom I.snd) hf
  have others (f : ⦋1⦌ ⟶ ⦋2⦌) (j) (hj : j ≠ i) :
      (slice i k f (widen i (slice i k v x))).box j =
        (slice i k (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) x).box j :=
    (congrArg (fun I => I.map ((sliceFunctor i k).map f j).toOrderHom)
      (widen_box_of_ne i hj _)).trans ((congrArg (fun y => y.box j) (slice_comp i v f x).symm).trans
        (slice_box_of_ne hj _ _ x))
  exact
    { left_fst := (fst _).trans (h₁.trans (fst _).symm)
      left_snd := (snd _).trans h₂
      right_fst := (fst _).trans h₃
      right_snd := (snd _).trans (h₄.trans (snd _).symm)
      place := h₅
      others := fun j hj => ⟨(others _ j hj).trans (others _ j hj).symm,
        (others _ j hj).trans (others _ j hj).symm, (others _ j hj).symm⟩
      labels := ⟨rfl, rfl, rfl⟩ }

/-- The parts of a shape that is cut are smaller. -/
theorem IsCut.le {x y z w : SpanShape m k} (h : IsCut i x y z w) :
    y ≤ x ∧ z ≤ x ∧ w ≤ y ∧ w ≤ z := by
  have hy := (y.box i).fst_le_snd
  have hz := (z.box i).fst_le_snd
  have key {a b : SpanShape m k} (h₁ : (b.box i).fst ≤ (a.box i).fst)
      (h₂ : (a.box i).snd ≤ (b.box i).snd) (h₃ : ∀ j ≠ i, a.box j = b.box j)
      (h₄ : a.labels = b.labels) : a ≤ b := by
    refine ⟨fun j => ?_, h₄.le⟩
    rcases eq_or_ne j i with rfl | hj
    exacts [⟨h₁, h₂⟩, (h₃ j hj).le]
  refine ⟨key h.left_fst.ge ?_ (fun j hj => (h.others j hj).1) h.labels.1,
    key ?_ h.right_snd.le (fun j hj => (h.others j hj).2.1) h.labels.2.1,
    key ?_ ?_ (fun j hj => (h.others j hj).2.2.trans (h.others j hj).1.symm)
      (h.labels.2.2.trans h.labels.1.symm),
    key ?_ ?_ (fun j hj => (h.others j hj).2.2.trans (h.others j hj).2.1.symm)
      (h.labels.2.2.trans h.labels.2.1.symm)⟩
  · rw [h.left_snd, h.place, ← h.right_fst, ← h.right_snd]
    exact hz
  · rw [h.right_fst, ← h.place, ← h.left_snd, ← h.left_fst]
    exact hy
  · rw [← h.left_snd]
    exact hy
  · rw [h.left_snd, h.place]
  · rw [h.right_fst, h.place]
  · rw [← h.right_fst]
    exact hz

variable (i k) in
/-- The longest interval with two places. -/
def edge : SpanShape m ((sliceFunctor i k).obj ⦋0⦌) →o SpanShape m ((sliceFunctor i k).obj ⦋1⦌) :=
  (widen i).comp (slice i k (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))

theorem edge_eq (v : Fin 2) (x : SpanShape m ((sliceFunctor i k).obj ⦋0⦌)) :
    edge i k x = widen i (slice i k (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) x) := by
  refine SpanShape.ext (funext fun j => ?_) rfl
  rcases eq_or_ne j i with rfl | hj
  · exact (widen_box_self j _).trans (widen_box_self j _).symm
  · exact (widen_box_of_ne i hj _).trans
      ((slice_box_of_ne hj _ _ x).trans (widen_box_of_ne i hj _).symm)

theorem le_edge (v : Fin 2) (x : SpanShape m ((sliceFunctor i k).obj ⦋0⦌)) :
    slice i k (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) x ≤ edge i k x :=
  (le_widen i _).trans_eq (edge_eq v x).symm

theorem edge_slice (σ : ⦋1⦌ ⟶ ⦋0⦌) (x : SpanShape m ((sliceFunctor i k).obj ⦋1⦌)) :
    edge i k (slice i k σ x) = widen i x := by
  refine SpanShape.ext (funext fun j => ?_) rfl
  rcases eq_or_ne j i with rfl | hj
  · exact (widen_box_self j _).trans (widen_box_self j _).symm
  · refine (widen_box_of_ne i hj _).trans (Eq.trans ?_ (widen_box_of_ne i hj _).symm)
    rw [← slice_comp, slice_box_of_ne hj _ (𝟙 _), slice_id]

end SpanShape

end HigherCat
