import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete

/-!
# The intervals as the opposite of the simplex category

Monotone maps of simplices and maps of intervals determine each other by adjunction: the functor
from the opposite of the simplex category to the intervals is an isomorphism of categories.

## Main definitions

* `FurtherNotions.simplices`: the inverse functor, from the intervals to the simplices.

## Main results

* `FurtherNotions.intervals_comp_simplices`, `FurtherNotions.simplices_comp_intervals`: the two functors are
  inverse to each other.
-/

open CategoryTheory Simplicial Opposite HigherFusion

open FusEmbedding.IsFusionTensorCocomplete (intervals)

namespace FurtherNotions

variable {m n : ℕ}

/-- The map of intervals of a monotone map `f` is adjoint to it on the elements before the last. -/
theorem map'_le_castSucc_iff (f : Fin (n + 1) →o Fin (m + 1)) (x : Fin (m + 2)) (y : Fin (n + 1)) :
    SimplexCategory.II.map' f x ≤ y.castSucc ↔ x ≤ (f y).castSucc := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ : ∃ z, Fin.castSucc z = SimplexCategory.II.map' f x :=
      ⟨_, Fin.castSucc_castPred _ (ne_of_lt (h.trans_lt (Fin.castSucc_lt_last y)))⟩
    rw [← hz] at h
    exact ((SimplexCategory.II.map'_eq_castSucc_iff f x z).1 hz.symm).1.trans
      (Fin.castSucc_le_castSucc_iff.2 (f.monotone (Fin.castSucc_le_castSucc_iff.1 h)))
  · intro h
    exact Finset.min'_le _ _ ((SimplexCategory.II.castSucc_mem_finset_iff f x y).2 h)

/-- An element of an interval is determined by the elements above it other than the last. -/
theorem eq_of_forall_le_castSucc_iff {a b : Fin (n + 2)}
    (h : ∀ y : Fin (n + 1), a ≤ y.castSucc ↔ b ≤ y.castSucc) : a = b := by
  have key : ∀ a b : Fin (n + 2), (∀ y : Fin (n + 1), a ≤ y.castSucc ↔ b ≤ y.castSucc) → a ≤ b := by
    intro a b h
    obtain ⟨y, rfl⟩ | rfl := b.eq_castSucc_or_eq_last
    · exact (h y).2 le_rfl
    · exact Fin.le_last a
  exact le_antisymm (key a b h) (key b a fun y => (h y).symm)

/-- The monotone map adjoint to a map of intervals: it sends `y` to the last element that goes to
`y` or below. -/
def cut (g : BarIndex.Hom (n + 1) (m + 1)) : Fin (m + 1) →o Fin (n + 1) where
  toFun y := (Finset.univ.filter fun x : Fin (n + 1) => g.toOrderHom x.castSucc ≤ y.castSucc).max'
    ⟨0, by simp [g.map_first]⟩
  monotone' y y' h := Finset.max'_subset _ fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.trans (Fin.castSucc_le_castSucc_iff.2 h)

/-- The adjunction between a map of intervals and its monotone map. -/
theorem le_cut_iff (g : BarIndex.Hom (n + 1) (m + 1)) (x : Fin (n + 1)) (y : Fin (m + 1)) :
    x ≤ cut g y ↔ g.toOrderHom x.castSucc ≤ y.castSucc := by
  constructor
  · intro h
    have := Finset.max'_mem (Finset.univ.filter fun x : Fin (n + 1) =>
      g.toOrderHom x.castSucc ≤ y.castSucc) ⟨0, by simp [g.map_first]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact (g.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.2 h)).trans this
  · intro h
    exact Finset.le_max' _ _ (by simpa using h)

/-- A map of intervals is that of its monotone map. -/
theorem map'_cut (g : BarIndex.Hom (n + 1) (m + 1)) (x : Fin (n + 2)) :
    SimplexCategory.II.map' (cut g) x = g.toOrderHom x := by
  refine eq_of_forall_le_castSucc_iff fun y => (map'_le_castSucc_iff _ _ _).trans ?_
  obtain ⟨x, rfl⟩ | rfl := x.eq_castSucc_or_eq_last
  · exact Fin.castSucc_le_castSucc_iff.trans (le_cut_iff g x y)
  · rw [g.map_last]
    simp only [Fin.le_def, Fin.val_last, Fin.val_castSucc]
    omega

/-- A monotone map is that of its map of intervals. -/
theorem cut_map' (f : Fin (m + 1) →o Fin (n + 1)) (h₀ h₁) :
    cut (⟨⟨SimplexCategory.II.map' f, SimplexCategory.II.monotone_map' f⟩, h₀, h₁⟩ :
      BarIndex.Hom (n + 1) (m + 1)) = f := by
  refine OrderHom.ext _ _ (funext fun y => eq_of_forall_le_iff fun x => ?_)
  exact (le_cut_iff _ _ _).trans ((map'_le_castSucc_iff f x.castSucc y).trans
    Fin.castSucc_le_castSucc_iff)

/-- The interval of `n + 2` letters as the simplex `⦋n⦌`. -/
def simplices : BarIndex ⥤ SimplexCategoryᵒᵖ where
  obj n := op ⦋n.n⦌
  map g := (SimplexCategory.mkHom (cut g)).op
  map_id n := by
    refine congrArg (fun k => (SimplexCategory.mkHom k).op) ?_
    refine OrderHom.ext _ _ (funext fun y => eq_of_forall_le_iff fun x => ?_)
    exact (le_cut_iff _ _ _).trans Fin.castSucc_le_castSucc_iff
  map_comp {a b c} g g' := by
    refine congrArg (fun k => (SimplexCategory.mkHom k).op) ?_
    refine OrderHom.ext _ _ (funext fun y => eq_of_forall_le_iff fun x => ?_)
    refine (le_cut_iff _ _ _).trans (Iff.trans ?_ (le_cut_iff g _ _).symm)
    change g'.toOrderHom (g.toOrderHom x.castSucc) ≤ _ ↔ _
    obtain ⟨z, hz⟩ | hz := (g.toOrderHom x.castSucc).eq_castSucc_or_eq_last
    · rw [hz]
      exact (le_cut_iff g' z y).symm.trans Fin.castSucc_le_castSucc_iff.symm
    · rw [hz, g'.map_last]
      simp only [Fin.le_def, Fin.val_last, Fin.val_castSucc]
      have h₁ := y.isLt
      have h₂ := (cut g' y).isLt
      constructor <;> intro h <;> omega

/-- Simplices are determined by their intervals. -/
theorem intervals_comp_simplices : intervals ⋙ simplices = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq
    (congrArg (fun k => (SimplexCategory.mkHom k).op) (cut_map' f.unop.toOrderHom _ _))

/-- Intervals are determined by their simplices. -/
theorem simplices_comp_intervals : simplices ⋙ intervals = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq
    (BarIndex.Hom.ext (OrderHom.ext _ _ (funext fun x => map'_cut f x)))

end FurtherNotions
