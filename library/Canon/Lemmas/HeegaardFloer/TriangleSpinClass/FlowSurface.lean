/-
Neighbourhoods of the surface of a triangle.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.FloerAnalysis.SpinClass.FieldFlows
import Canon.Lemmas.FloerAnalysis.SpinClass.SideTurns
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.Basic
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.Placement

/-!
# Neighbourhoods of the surface of a triangle

In a four-manifold with two ends that have a common handlebody the surface `F` of a triangle misses
sets in this handlebody and in the two others that are off the trajectories of the tuples.

## Main results

* `FloerAnalysis.TriangleSpinClass.edgePoints_eq`: the tuples of the first edge.
* `FloerAnalysis.TriangleSpinClass.IsPlacement.flowSurface_subset`: the surface misses the sets.
-/

open scoped Manifold ContDiff Real
open HeegaardFloer HeegaardFloer.IsGeneratorSpinClass Manifold Set Function
open FloerAnalysis.SpinClass FloerAnalysis.TriangleSpinClass

noncomputable section

namespace FloerAnalysis

namespace TriangleSpinClass

/-- The points of the first edge and the basepoint, read from the parameters of the edge. -/
theorem edgePoints_eq {S : Type} [TopologicalSpace S] [Nonempty S] {d : ℕ} {a : Fin d → Circle → S}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {v : Fin d → ℝ → ℝ}
    (hv : IsBoundaryLift a u (-(π / 2)) (π / 2) v) (z : S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    edgePoints z u t = insert z (range fun k => a k (Circle.exp (v k (π * t - π / 2)))) := by
  have ht' : π * t - π / 2 ∈ Icc (-(π / 2)) (π / 2) := by
    constructor <;> nlinarith [ht.1, ht.2, Real.pi_pos]
  rw [edgePoints, ← hv.2 _ ht']
  congr 1
  ext p
  rw [mem_ofPred_eq, SymmetricProductSpace.points_mk]
  simp

/-- The points of a tuple on a torus are on its circles. -/
theorem edgePoints_subset {S : Type} [TopologicalSpace S] [Nonempty S] {d : ℕ}
    {b : Fin d → Circle → S} {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {t : ℝ}
    (h : ∀ p : Metric.closedBall (0 : ℂ) 1,
      (p : ℂ) = Complex.exp ((π * t - π / 2 : ℝ) * Complex.I) → u p ∈ torus (range ∘ b))
    (z : S) : edgePoints z u t ⊆ insert z (⋃ i, range (b i)) := by
  have hmem : Complex.exp ((π * t - π / 2 : ℝ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le
  obtain ⟨P, hP, hPu⟩ := h ⟨_, hmem⟩ rfl
  refine insert_subset_insert fun p hp => ?_
  rw [mem_ofPred_eq, show diskExtension u _ = u ⟨_, hmem⟩ from dif_pos hmem, ← hPu,
    SymmetricProductSpace.points_mk] at hp
  obtain ⟨k, rfl⟩ : ∃ k, P k = p := by simpa using hp
  exact mem_iUnion.2 ⟨k, hP k⟩

/-- At the first vertex the points are on the circles of the second family. -/
theorem edgePoints_zero_subset {S : Type} [TopologicalSpace S] [Nonempty S] {d : ℕ}
    {b : Fin d → Circle → S} {A C : Set (SymmetricProductSpace S d)}
    {x y v : SymmetricProductSpace S d}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle A (torus (range ∘ b)) C x y v u) (z : S) :
    edgePoints z u 0 ⊆ insert z (⋃ i, range (b i)) := by
  refine edgePoints_subset (fun p hp => hu.2.2.2.2.1 p ?_ ?_ ?_) z
  · rw [hp, Complex.norm_exp_ofReal_mul_I]
  · rw [hp, Complex.exp_ofReal_mul_I_re]
    simp
  · rw [hp, Complex.exp_ofReal_mul_I_im]
    simp

/-- At the last vertex of the edge the points are on the circles of the third family. -/
theorem edgePoints_one_subset {S : Type} [TopologicalSpace S] [Nonempty S] {d : ℕ}
    {g : Fin d → Circle → S} {A B : Set (SymmetricProductSpace S d)}
    {x y v : SymmetricProductSpace S d}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle A B (torus (range ∘ g)) x y v u) (z : S) :
    edgePoints z u 1 ⊆ insert z (⋃ i, range (g i)) := by
  have e : π * 1 - π / 2 = π / 2 := by ring
  refine edgePoints_subset (fun p hp => hu.2.2.2.2.2 p ?_ ?_ ?_) z
  · rw [hp, Complex.norm_exp_ofReal_mul_I]
  · rw [hp, Complex.exp_ofReal_mul_I_re, e]
    simp
  · rw [hp, Complex.exp_ofReal_mul_I_im, e]
    simp

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {w : ∀ q : M, TangentSpace (𝓡 3) q} {g : ℕ}

/-- A point is on its trajectory. -/
theorem mem_trajectory (F : LowerFlow w g) (p : M) : p ∈ trajectory w p :=
  ⟨fun t => F.Θ t p, F.integral p, F.flow_zero p, subset_closure ⟨0, F.flow_zero p⟩⟩

variable [T2Space M] [CompactSpace M]

/-- A trajectory meets the level once. -/
theorem eq_of_mem_trajectory (F : LowerFlow w g) {p q : M} (hp : p ∈ F.level) (hq : q ∈ F.level)
    (h : q ∈ trajectory w p) : q = p := by
  obtain ⟨γ, hγ, rfl, hγq⟩ := h
  by_contra hne
  refine disjoint_left.1 (F.disjoint_trajectory (K := {q}) hγ hp ?_) rfl hγq
  rintro _ rfl
  exact ⟨F.ne_zero_of_level hq, fun _ e => hne ((F.exit_level hq).symm.trans e)⟩

variable {N X : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {G G' : ℕ}
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {U V : Set M}
  {U' V' : Set N} {ι : S → M} {ι' : S → N} {c : M × unitInterval → X} {j : N → X}

namespace IsPlacement

variable (H : IsPlacement oM oN U U' ι ι' c j)

include H

omit [T2Space M] [CompactSpace M] [CompactSpace N] in
/-- The surface of `N` is that of `M` at the time `1`. -/
theorem apply_surface (h' : IsSurfaceComplexStructure oN G' U' V' ι') (p : S) :
    j (ι' p) = c (ι p, 1) := by
  obtain ⟨i, O, -, hO, -, hj, -, hi⟩ := H.exists_map
  rw [(hj _ (hO (h'.range_eq.le ⟨p, rfl⟩).1)).2, hi]

omit [CompactSpace M] [CompactSpace N] in
/-- A point of the second handlebody of `N` lies in the product of the handlebody with the interval
or in `M` only if it is a point of the surface. -/
theorem exists_eq_surface (h : IsSurfaceComplexStructure oM G U V ι)
    (h' : IsSurfaceComplexStructure oN G' U' V' ι') {q : M} {t : unitInterval} {x : N}
    (hx : j x = c (q, t)) (hq : t = 0 ∨ q ∈ U) (hxu : x ∈ V') :
    t = 1 ∧ ∃ p, q = ι p ∧ x = ι' p := by
  obtain ⟨rfl, hxl⟩ := H.eq_one x (q, t) hq hx
  obtain ⟨p, rfl⟩ := h'.range_eq.ge ⟨hxl, hxu⟩
  exact ⟨rfl, p, (Prod.ext_iff.1 (H.injOn hq (.inr (h.range_eq.le ⟨p, rfl⟩).1)
    (hx.symm.trans (H.apply_surface h' p)))).1, rfl⟩

/-- **The surface of a triangle misses** sets of the three handlebodies off the trajectories. -/
theorem flowSurface_subset [Nonempty S] (h : IsSurfaceComplexStructure oM G U V ι)
    (h' : IsSurfaceComplexStructure oN G' U' V' ι') {d d' k : ℕ} {α β : Fin d → Circle → M}
    {w : ∀ q : M, TangentSpace (𝓡 3) q} (hw : IsCompatibleField U V α β w)
    {α' β' : Fin d' → Circle → N} {w' : ∀ q : N, TangentSpace (𝓡 3) q}
    (hw' : IsCompatibleField U' V' α' β' w') {z : S}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S k)} {A : Set (M × unitInterval)}
    (hA : ∀ x ∈ A, x.1 ∈ U ∧ (x.2 = 0 ∨ x.1 ∈ range ι))
    (hAu : ∀ x ∈ A, ∀ p ∈ edgePoints z u x.2, x.1 ∉ trajectory w (ι p))
    {B : Set M} (hBu : ∀ q ∈ B, ∀ p ∈ edgePoints z u 0, q ∉ trajectory w (ι p))
    {C : Set N} (hC : C ⊆ V') (hCu : ∀ q ∈ C, ∀ p ∈ edgePoints z u 1, q ∉ trajectory w' (ι' p)) :
    flowSurface c j U ι ι' z w w' u ⊆ (c '' A ∪ (fun q => c (q, 0)) '' B ∪ j '' C)ᶜ := by
  obtain ⟨F, -, hFl, -⟩ := exists_lowerFlow hw h.isHeegaardSplitting.union_eq_univ
  obtain ⟨F', -, hFl', -⟩ := exists_lowerFlow hw' h'.isHeegaardSplitting.union_eq_univ
  have hl : ∀ p, ι p ∈ F.level := fun p => (h.range_eq.trans hFl.symm).le ⟨p, rfl⟩
  have hl' : ∀ p, ι' p ∈ F'.level := fun p => (h'.range_eq.trans hFl'.symm).le ⟨p, rfl⟩
  have hj := H.isBoundaryPiece.2.1.injective
  rintro _ (⟨t, p, hp, q, hq, hqt, rfl⟩ | ⟨p, hp, q, hq, rfl⟩)
  · rintro ((⟨x, hx, hxq⟩ | ⟨x, hx, hxq⟩) | ⟨x, hx, hxq⟩)
    · obtain rfl := H.injOn (.inr (hA x hx).1) hqt hxq
      exact hAu _ hx p hp hq
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (H.injOn (.inl rfl) hqt hxq)
      exact hBu _ hx p hp hq
    · obtain ⟨rfl, p', rfl, rfl⟩ := H.exists_eq_surface h h' hxq hqt (hC hx)
      obtain rfl := h.isEmbedding.injective (eq_of_mem_trajectory F (hl p) (hl p') hq)
      exact hCu _ hx p' hp (mem_trajectory F' _)
  · rintro ((⟨x, hx, hxq⟩ | ⟨x, hx, hxq⟩) | ⟨x, hx, hxq⟩)
    · obtain ⟨hx1, -⟩ := H.eq_one q x (.inr (hA x hx).1) hxq.symm
      obtain ⟨p', hp'⟩ := (hA x hx).2.resolve_left (by simp [hx1])
      obtain rfl : x = (ι p', 1) := Prod.ext hp'.symm hx1
      obtain rfl := hj (hxq.symm.trans (H.apply_surface h' p').symm)
      obtain rfl := h'.isEmbedding.injective (eq_of_mem_trajectory F' (hl' _) (hl' _) hq)
      exact hAu _ hx p' hp (mem_trajectory F _)
    · exact zero_ne_one (H.eq_one q (x, 0) (.inl rfl) hxq.symm).1
    · obtain rfl := hj hxq
      exact hCu _ hx p hp hq

end IsPlacement

end TriangleSpinClass

end FloerAnalysis

end
