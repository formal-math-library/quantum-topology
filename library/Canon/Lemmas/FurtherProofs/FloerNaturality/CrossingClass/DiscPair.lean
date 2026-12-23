/-
Two circles on the surface of a splitting that meet once and bound discs in the two sides.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Pairs of circles with discs in the two sides

A stabilisation has two new circles, which meet in one point and bound discs in the two
handlebodies. Such pairs are carried along by maps which are local diffeomorphisms near the
circles and extend to continuous maps of the two sides.

## Main definitions and results

* `FurtherProofs.CrossingClass.IsDiscPair A B a b`: the pairs.
* `FurtherProofs.CrossingClass.IsDiscPair.map`: their images.
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff

namespace FurtherProofs.CrossingClass

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  {X' : Type*} [TopologicalSpace X'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X']

/-- The derivative in the angle of a circle in a three-manifold. -/
def direction (a : Circle → X) (s : Circle) : EuclideanSpace ℝ (Fin 3) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun θ : ℝ => a (s * Circle.exp θ)) 0 (1 : ℝ)

/-- The circle is the rim of a disc in the set. -/
def BoundsIn {X : Type*} [TopologicalSpace X] (a : Circle → X) (A : Set X) : Prop :=
  ∃ F : closedBall (0 : ℂ) 1 → X, Continuous F ∧ range F ⊆ A ∧
    ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = a u

/-- The smooth circles `a` and `b`, common to the sides `A` and `B`, meet in one point and have
independent directions there; `a` bounds a disc in `A` and `b` one in `B`. -/
structure IsDiscPair (A B : Set X) (a b : Circle → X) : Prop where
  left_isSmoothEmbedding : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ a
  right_isSmoothEmbedding : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ b
  left_subset : range a ⊆ A ∩ B
  right_subset : range b ⊆ A ∩ B
  exists_crossing : ∃ s t, a s = b t ∧ range a ∩ range b = {a s} ∧
    LinearIndependent ℝ ![direction a s, direction b t]
  left_bounds : BoundsIn a A
  right_bounds : BoundsIn b B

/-- The direction of the image of a circle. -/
theorem direction_comp {a : Circle → X} (ha : ContMDiff (𝓡 1) (𝓡 3) ∞ a) {G : X → X'} {s : Circle}
    (hG : MDifferentiableAt (𝓡 3) (𝓡 3) G (a s)) :
    direction (G ∘ a) s = mfderiv (𝓡 3) (𝓡 3) G (a s) (direction a s) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun θ : ℝ => a (s * Circle.exp θ)) 0 :=
    (ha.comp (contMDiff_const.mul contMDiff_circleExp)).mdifferentiable (by simp) 0
  have key : ∀ p, p = a s → MDifferentiableAt (𝓡 3) (𝓡 3) G p ∧
      (mfderiv (𝓡 3) (𝓡 3) G p : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓡 3) (𝓡 3) G (a s) := by
    rintro _ rfl
    exact ⟨hG, rfl⟩
  obtain ⟨h2, h3⟩ := key (a (s * Circle.exp 0)) (by rw [Circle.exp_zero, mul_one])
  exact (mfderiv_comp_apply (0 : ℝ) h2 h1 (1 : ℝ)).trans
    (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
      L (direction a s)) h3)

/-- Discs in a set are carried along by a continuous map of the set. -/
theorem BoundsIn.map {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {a : Circle → X}
    {A : Set X} (h : BoundsIn a A) {A' : Set X'} {r : X → X'} (hr : ContinuousOn r A)
    (hA : MapsTo r A A') : BoundsIn (r ∘ a) A' :=
  let ⟨F, hF, hFA, hFa⟩ := h
  ⟨r ∘ F, hr.comp_continuous hF fun z => hFA (mem_range_self z),
    range_subset_iff.2 fun z => hA (hFA (mem_range_self z)),
    fun z u hz => congrArg r (hFa z u hz)⟩

/-- **The image of a pair** under a local diffeomorphism near the circles, injective on them, which
extends from the circles to continuous maps of the two sides. -/
theorem IsDiscPair.map [IsManifold (𝓡 3) ∞ X] [IsManifold (𝓡 3) ∞ X'] [T2Space X] [T2Space X']
    {A B : Set X} {a b : Circle → X} (h : IsDiscPair A B a b) {A' B' : Set X'} {G : X → X'}
    (hG : ∀ x ∈ range a ∪ range b, ContMDiffAt (𝓡 3) (𝓡 3) ∞ G x)
    (hGd : ∀ x ∈ range a ∪ range b, Injective (mfderiv (𝓡 3) (𝓡 3) G x))
    (hGi : InjOn G (range a ∪ range b)) {r r' : X → X'} (hr : ContinuousOn r A)
    (hA : MapsTo r A A') (hrG : EqOn r G (range a ∪ range b)) (hr' : ContinuousOn r' B)
    (hB : MapsTo r' B B') (hrG' : EqOn r' G (range a ∪ range b)) :
    IsDiscPair A' B' (G ∘ a) (G ∘ b) := by
  have hemb : ∀ {c : Circle → X}, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ c →
      range c ⊆ range a ∪ range b → Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (G ∘ c) := by
    intro c hc hcr
    obtain ⟨h1, h2, h3⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hc
    refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
      ⟨fun u => (hG _ (hcr (mem_range_self u))).comp u (h1 u), fun u v e => h2
        (hGi (hcr (mem_range_self u)) (hcr (mem_range_self v)) e), fun u => ?_⟩
    rw [mfderiv_comp u ((hG _ (hcr (mem_range_self u))).mdifferentiableAt (by simp))
      (h1.mdifferentiable (by simp) _)]
    exact (hGd _ (hcr (mem_range_self u))).comp (h3 u)
  have hsub : ∀ {c : Circle → X}, range c ⊆ A ∩ B → range c ⊆ range a ∪ range b →
      range (G ∘ c) ⊆ A' ∩ B' := by
    rintro c hc hcr _ ⟨u, rfl⟩
    have h1 := hcr (mem_range_self u)
    rw [comp_apply, mem_inter_iff]
    nth_rw 1 [← hrG h1]
    rw [← hrG' h1]
    exact ⟨hA (hc (mem_range_self u)).1, hB (hc (mem_range_self u)).2⟩
  have ha : range a ⊆ range a ∪ range b := subset_union_left
  have hb : range b ⊆ range a ∪ range b := subset_union_right
  obtain ⟨s, t, hst, hone, hli⟩ := h.exists_crossing
  refine ⟨hemb h.left_isSmoothEmbedding ha, hemb h.right_isSmoothEmbedding hb,
    hsub h.left_subset ha, hsub h.right_subset hb, ⟨s, t, congrArg G hst, ?_, ?_⟩, ?_, ?_⟩
  · rw [range_comp, range_comp, ← hGi.image_inter ha hb, hone, image_singleton, comp_apply]
  · have hs := ha (mem_range_self s)
    have ht := hb (mem_range_self t)
    rw [direction_comp h.left_isSmoothEmbedding.contMDiff
        ((hG _ hs).mdifferentiableAt (by simp)),
      direction_comp h.right_isSmoothEmbedding.contMDiff
        ((hG _ ht).mdifferentiableAt (by simp))]
    set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) G (a s)
    have hL : ∀ p, a s = p → (mfderiv (𝓡 3) (𝓡 3) G p :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = L := by
      rintro _ rfl
      rfl
    have h1 : ![L (direction a s), mfderiv (𝓡 3) (𝓡 3) G (b t) (direction b t)] =
        L.toLinearMap ∘ ![direction a s, direction b t] := by
      funext i
      fin_cases i
      · rfl
      · exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
          L (direction b t)) (hL _ hst)
    exact h1 ▸ hli.map' L.toLinearMap (LinearMap.ker_eq_bot.2 (hGd _ hs))
  · rw [← show r ∘ a = G ∘ a from funext fun u => hrG (ha (mem_range_self u))]
    exact h.left_bounds.map hr hA
  · rw [← show r' ∘ b = G ∘ b from funext fun u => hrG' (hb (mem_range_self u))]
    exact h.right_bounds.map hr' hB

/-- The image of a pair under a diffeomorphism. -/
theorem IsDiscPair.image [IsManifold (𝓡 3) ∞ X] [T2Space X] {A B : Set X} {a b : Circle → X}
    (h : IsDiscPair A B a b) (Φ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) :
    IsDiscPair (Φ '' A) (Φ '' B) (Φ ∘ a) (Φ ∘ b) :=
  h.map (fun x _ => Φ.contMDiff x)
    (fun x _ => ((Φ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective)
    Φ.injective.injOn Φ.continuous.continuousOn (mapsTo_image _ _) (eqOn_refl _ _)
    Φ.continuous.continuousOn (mapsTo_image _ _) (eqOn_refl _ _)

end FurtherProofs.CrossingClass

end
