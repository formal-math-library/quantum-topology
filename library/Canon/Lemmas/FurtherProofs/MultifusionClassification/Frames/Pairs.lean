import Canon.HigherFusion.FusionTwo.Classification.WittContext
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.AdjointDuals
import Canon.Lemmas.ShortProofs.HigherFusion.WittInvertible

/-!
# Morita contexts from pairs of objects

A linear Gray category with a central functor from super vector spaces is a Morita context if its
restrictions to the pairs of the first object and another one are Morita contexts, and the objects
between two different objects are products through the first one (`invertibleContext_of_pairs`).

The products have duals, and the 1-morphisms to an object with a dual are 1-morphisms to a unit.
-/

universe w u

open CategoryTheory Bicategory Limits HigherFusion TensorCat
open ShortProofs.HigherFusion (InvertibleContext)
open ShortProofs.HigherFusion.WittInvertible (isCondensate_unit)
open ShortProofs.HigherFusion (InvertibleContext)

namespace FurtherProofs.MultifusionClassification

section

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l : ι}
  {x : D.hom i j} {y : D.hom j i}

/-- If the unit is a condensate of a product, products with the second factor are nonzero. -/
theorem not_isZero_tensor (h : (D.hom i i).IsCondensate (fun _ : PUnit.{1} => D.tensor x y)
    (D.unit i)) {z : D.hom i l} (hz : ¬ IsZero (𝟙 z)) : ¬ IsZero (𝟙 (D.tensor y z)) := fun h₀ => by
  have h₁ : IsZero (𝟙 (D.tensor (D.tensor x y) z)) := by
    have := ((D.left x).linear (D.tensor y z) (D.tensor y z)).1
    rw [D.tensor_assoc, ← (D.left x).map_id]
    exact Functor.map_isZero _ h₀
  obtain ⟨m, a, f, g, s, r, hs⟩ := h.map (D.right z)
  have h₂ : IsZero (𝟙 (D.tensor (D.unit i) z)) := by
    refine (IsZero.iff_id_eq_zero _).2 (hs.symm.trans (Finset.sum_eq_zero fun t _ => ?_))
    have h₃ : IsZero (f t ≫ g t) := LinearTwoCat.isZero_comp_right (g t)
      ((LinearTwoCat.isZero_comp_left (f t) h₁).of_iso (ρ_ (f t)).symm)
    rw [h₃.eq_of_tgt (s t) 0, zero_comp]
  exact hz (by rwa [D.unit_tensor] at h₂)

end

variable {k : Type u} [Field k]

/-- **Morita contexts are recognised on the pairs of the first object and another one**, if all
objects between two different objects are products through the first one. -/
theorem invertibleContext_of_pairs {n : ℕ}
    (D : CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1)
    (h : ∀ j, InvertibleContext k (D.reindex ![0, j]))
    (h' : ∀ i j, i ≠ j → ∀ x : D.toGrayCat.hom i j, ∃ (y : D.toGrayCat.hom i 0)
      (y' : D.toGrayCat.hom 0 j), D.toGrayCat.tensor y y' = x) : InvertibleContext k D := by
  have hl {i : Fin (n + 1)} (x y : D.toGrayCat.hom i i) : IsLocallyFinite x y :=
    ⟨(h i).isFiniteSemisimple 1 1 x y, fun f => (h i).hasAdjoints (i := 1) (j := 1) f⟩
  have ha {i j : Fin (n + 1)} {x : D.toGrayCat.hom i j} {y : D.toGrayCat.hom j i}
      (h : D.toGrayCat.IsDualPair x y) : IsAdjointPair x y := by
    obtain ⟨ev, coev, h⟩ := ArrowClasses.isDualPair_iff.1 h
    exact ⟨ev, coev, h, (hl _ _).2 ev, (hl _ _).2 coev⟩
  have hd : D.toGrayCat.HasDuals := fun {i j} x => by
    by_cases hij : i = j
    · subst hij
      exact (h i).hasDuals (i := 1) (j := 1) x
    · obtain ⟨y, y', rfl⟩ := h' i j hij x
      obtain ⟨⟨a, ha₁⟩, b, hb₁⟩ := (h i).hasDuals (i := 1) (j := 0) y
      obtain ⟨⟨a', ha₂⟩, b', hb₂⟩ := (h j).hasDuals (i := 0) (j := 1) y'
      exact ⟨⟨_, ((ha ha₁).tensor (ha ha₂)).isDualPair⟩, _, ((ha hb₂).tensor (ha hb₁)).isDualPair⟩
  have hf {i j : Fin (n + 1)} (x y : D.toGrayCat.hom i j) : IsLocallyFinite x y := by
    obtain ⟨z, hz⟩ := (hd y).2
    exact (isLocallyFinite_iff_unit (ha hz) x).2 (hl _ _)
  exact
    { isFiniteSemisimple := fun i j x y => (hf x y).1
      hasAdjoints := fun {i j x y} => (hf x y).2
      hasDuals := hd
      isFusion := fun i => (h i).isFusion 1
      mugerCenter_eq := fun i => (h i).mugerCenter_eq 1
      detectedByUnit := fun i => (h i).detectedByUnit 1
      exists_not_isZero := fun i j => by
        obtain ⟨u, hu⟩ := (h i).exists_not_isZero 0 1
        obtain ⟨y, hy⟩ := (h j).exists_not_isZero 0 1
        obtain ⟨⟨v, hv⟩, -⟩ := (h i).hasDuals u
        exact ⟨_, not_isZero_tensor (D := D.toGrayCat) (isCondensate_unit (h i) hv hu) hy⟩ }

end FurtherProofs.MultifusionClassification
