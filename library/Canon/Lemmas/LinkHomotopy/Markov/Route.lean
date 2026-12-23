/-
Homotopies of paths in products and in lifts.
-/
import Canon.Lemmas.LinkHomotopy.Config
import Canon.Lemmas.LinkHomotopy.Polygon
import Canon.Lemmas.LinkHomotopy.Relation.Algebra

/-!
# Paths in products and in lifts

A path in a product of a plane set with an interval is determined up to homotopy by its horizontal
part.  Paths that are images of paths in a convex set are homotopic in the image.

## Main results

* `Path.HomotopicIn.map_mapsTo`: images of homotopic paths.
* `LinkHomotopy.homotopicIn_of_fst`: paths in a product.
* `LinkHomotopy.homotopicIn_of_convex_lift`: images of paths in a convex set.
* `Path.mem_of_trans`: the parts of a composite path.
-/

open Set
open scoped unitInterval

noncomputable section

namespace Path

variable {X : Type*} [TopologicalSpace X] {S : Set X}

/-- The parts of a composite path lie where it does. -/
theorem mem_of_trans {x y z : X} {γ : Path x y} {δ : Path y z} (h : ∀ t, γ.trans δ t ∈ S) :
    (∀ t, γ t ∈ S) ∧ ∀ t, δ t ∈ S := by
  have h' : range γ ∪ range δ ⊆ S := by
    rw [← Path.trans_range]
    exact range_subset_iff.2 h
  exact ⟨fun t => h' (Or.inl (mem_range_self t)), fun t => h' (Or.inr (mem_range_self t))⟩

end Path

namespace Path.HomotopicIn

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {T : Set Y}
  {a b : X} {a' b' : Y} {p q : Path a b} {p' q' : Path a' b'}

/-- Paths that are images of homotopic paths under a continuous map are homotopic. -/
theorem map_mapsTo (h : p.HomotopicIn S q) (f : C(X, Y)) (hf : MapsTo f S T)
    (hp : ∀ t, p' t = f (p t)) (hq : ∀ t, q' t = f (q t)) : p'.HomotopicIn T q' := by
  have ha : a' = f a := by rw [← p.source, ← hp, p'.source]
  have hb : b' = f b := by rw [← p.target, ← hp, p'.target]
  convert (h.map f.continuous hf).cast ha hb using 1
  · exact Path.ext (funext hp)
  · exact Path.ext (funext hq)

end Path.HomotopicIn

namespace LinkHomotopy

/-- In the product of a plane set with a convex set of heights, paths with homotopic horizontal
parts are homotopic. -/
theorem homotopicIn_of_fst {F : Set ℂ} {J : Set ℝ} (hJ : Convex ℝ J) {a b : ℂ × ℝ}
    {Γ Γ' : Path a b} (hΓ : ∀ t, (Γ t).2 ∈ J) (hΓ' : ∀ t, (Γ' t).2 ∈ J)
    {π π' : Path a.1 b.1} (hπ : ∀ t, (Γ t).1 = π t) (hπ' : ∀ t, (Γ' t).1 = π' t)
    (h : π.HomotopicIn F π') : Γ.HomotopicIn (F ×ˢ J) Γ' := by
  obtain ⟨G, hG⟩ := h.exists_homotopy
  exact Path.HomotopicIn.of_homotopy
    { toFun := fun x => (G x, (1 - (x.1 : ℝ)) * (Γ x.2).2 + x.1 * (Γ' x.2).2)
      continuous_toFun := by fun_prop
      map_zero_left := fun t => Prod.ext (by simp [hπ]) (by simp)
      map_one_left := fun t => Prod.ext (by simp [hπ']) (by simp)
      prop' := fun t x hx => by
        have h0 : G (t, 0) = a.1 := by simp
        have h1 : G (t, 1) = b.1 := by simp
        rcases hx with rfl | rfl <;> exact Prod.ext (by simp) (by simp [← add_mul]) }
    fun x => ⟨hG x, hJ (hΓ x.2) (hΓ' x.2) (sub_nonneg.2 x.1.2.2) x.1.2.1 (sub_add_cancel 1 _)⟩

/-- Paths that are images of paths with common end points in a convex set are homotopic in every
set that contains the image of the convex set. -/
theorem homotopicIn_of_convex_lift {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] {K : Set E} (hK : Convex ℝ K) (Φ : C(E, X)) {S : Set X}
    (hS : MapsTo Φ K S) {u v : E} {a b : X} {p q : Path a b} (p₀ q₀ : Path u v)
    (hp₀ : ∀ t, p₀ t ∈ K) (hq₀ : ∀ t, q₀ t ∈ K) (hp : ∀ t, p t = Φ (p₀ t))
    (hq : ∀ t, q t = Φ (q₀ t)) : p.HomotopicIn S q :=
  (Path.HomotopicIn.of_convex hK subset_rfl hp₀ hq₀).map_mapsTo Φ hS hp hq

end LinkHomotopy

end
