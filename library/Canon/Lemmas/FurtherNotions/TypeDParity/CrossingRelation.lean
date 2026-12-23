/-
Degrees of maps of a bordered manifold to the circle as crossing numbers of a diagram.
-/
import Canon.Lemmas.BorderedFloer.Crossings
import Canon.Lemmas.BorderedFloer.DiagramExistence.Admissibility
import Canon.Lemmas.BorderedFloer.GeneratorCount.Crossings
import Canon.Lemmas.BorderedFloer.Gluing.Velocity
import Canon.Lemmas.FurtherNotions.TypeDParity.SurfaceMap

/-!
# The relation of the crossings of a diagram

A map of a bordered manifold to the circle gives a combination of the β-circles of a diagram that
crosses every α-circle evenly and every α-arc, modulo two, as often as the degree of the map along
the closed core of its handle.

## Main results

* `BorderedFloer.GeneratorCount.exists_crossing_relation`: the combination.
-/

open Set Filter Topology HeegaardFloer Bruschlinsky FloerAnalysis BorderedFloer.Gluing
open FloerTheory.AbsoluteGrading FloerTheory.BorderedUniqueness.NiceCode
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace BorderedFloer.GeneratorCount

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The β-circles of a diagram are attaching circles. -/
theorem isAttachingFamily_beta : IsAttachingFamily H.beta H.puncture :=
  ⟨fun j => (H.circle_spec.1 j).1, H.circle_spec.2.2.1, H.isPreconnected_compl_betaSet,
    puncture_notMem_betaSet H⟩

/-- The surface of a diagram is closed of the genus of the diagram. -/
theorem isOfType_surface : Surface.IsOfType H.Surface H.genus 0 0 :=
  have ⟨η⟩ := H.genus_spec
  (Manifold3.isOfType_frontier_handlebody H.genus).of_homeomorph η.symm

variable {H} {q : Fin (4 * k)} {c : Circle → H.Surface}

/-- Transverse curves cross with a sign. -/
theorem crossingSign_ne_zero_of_im {a b : Circle → H.Surface} {s t : Circle} {r : ℝ} (hr : r ≠ 0)
    {v : ℂ} (h : velocity b t = r * v) (hv : (conj v * velocity a s).im ≠ 0) :
    crossingSign a b s t ≠ 0 := by
  have hsign : ∀ σ : SignType, (σ : ℤ) = 0 → σ = 0 := by decide
  refine fun h0 => mul_ne_zero hr hv ?_
  rw [← Complex.im_ofReal_mul, ← mul_assoc, ← Complex.conj_ofReal, ← map_mul, ← h, ← neg_eq_zero,
    ← Complex.conj_im, map_mul, Complex.conj_conj, mul_comm]
  exact sign_eq_zero_iff.1 (hsign _ h0)

/-- A smoothed arc has the crossings of the arc with the β-circles. -/
theorem IsSmoothedArc.range_inter (h : IsSmoothedArc H q c) (j : Fin H.genus) :
    range (H.beta j) ∩ range c = range (H.beta j) ∩ range (H.arc (Z.matching q)) :=
  Set.ext fun x => and_congr_right fun hx => h.mem_range_iff x fun hd =>
    disjoint_left.1 (H.circle_spec.1 j).2 hx (disc_subset_source H (by norm_num) hd)

/-- A smoothed arc crosses the β-circles transversely. -/
theorem IsSmoothedArc.crossingSign_ne_zero (h : IsSmoothedArc H q c) {j : Fin H.genus}
    {s t : Circle} (hst : H.beta j s = c t) : crossingSign (H.beta j) c s t ≠ 0 := by
  have hx : c t ∉ H.endChart.source :=
    hst ▸ disjoint_left.1 (H.circle_spec.1 j).2 (mem_range_self s)
  have hd : c t ∉ disc H (1 / 4) := fun hd => hx (disc_subset_source H (by norm_num) hd)
  obtain ⟨v, hv⟩ := (h.mem_range_iff _ hd).1 (mem_range_self t)
  have hc := h.isSmoothEmbedding
  have hv1 : v ≠ 1 := fun e => hx (by
    rw [← hv, e, (H.arc_spec.1 _).2.1]
    exact H.endChart_spec.1)
  obtain ⟨hva, hv0⟩ := (H.arc_spec.1 _).2.2.1 v hv1
  obtain ⟨r, hr⟩ := exists_real_mul_velocity (H.arc_spec.1 _).1 hva hv0 (hc.contMDiff t) hv.symm
    ((hc.isEmbedding.continuous.continuousAt.eventually
      ((isClosed_disc H (by norm_num)).isOpen_compl.mem_nhds hd)).mono fun w hw =>
        (h.mem_range_iff _ hw).1 (mem_range_self w))
  exact crossingSign_ne_zero_of_im (fun h0 => DomainFiniteness.velocity_ne_zero hc t (by
    rw [hr, h0, Complex.ofReal_zero, zero_mul])) hr (H.transverse.2 _ j v s (hv.trans hst.symm))

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M} {φ : Z.Surface → M}

/-- **The relation of the crossings.**  For a map of the manifold to the circle some combination of
the β-circles crosses every α-circle evenly, and every arc, modulo two, as often as the degree of
the map along the closed core of its handle. -/
theorem exists_crossing_relation (h : H.Represents o φ) (f : C(M, Circle)) :
    ∃ y : Fin H.genus → ZMod 2,
      (∀ i, ∑ j, y j * (range (H.beta j) ∩ range (H.alpha i)).ncard = 0) ∧
      ∀ (q : Fin (4 * k)) (γ : C(Circle, M)), IsClosedCore φ q γ →
        ∑ j, y j * (range (H.beta j) ∩ range (H.arc (Z.matching q))).ncard =
          (Circle.degree (f.comp γ) : ZMod 2) := by
  obtain ⟨F, hF, hFc⟩ := exists_surfaceMap h f
  obtain ⟨y, hy⟩ := exists_degree_eq_sum (isOfType_surface H) (isAttachingFamily_beta H) (cls F)
    fun j => hF _ (.inl ⟨j, rfl⟩)
  have key : ∀ (c : Circle → H.Surface) (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c),
      (∀ j, (range (H.beta j) ∩ range c).Finite) →
      (∀ j s t, H.beta j s = c t → crossingSign (H.beta j) c s t ≠ 0) →
        ∑ j, (y j : ZMod 2) * (range (H.beta j) ∩ range c).ncard =
          (Circle.degree (F.comp (circleMap hc)) : ZMod 2) := fun c hc hfin htr => by
    refine Eq.trans ?_ (congrArg (Int.cast : ℤ → ZMod 2) (hy c hc htr)).symm
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Int.cast_mul, algebraicIntersection_cast_two (H.circle_spec.1 j).1.isEmbedding.injective
      hc.isEmbedding.injective (hfin j) (htr j)]
  have hfin : ∀ (j : Fin H.genus) {a : Set H.Surface}, a ⊆ H.alphaSet →
      (range (H.beta j) ∩ a).Finite := fun j a ha =>
    (finite_crossings H).subset fun x hx => ⟨ha hx.2, mem_iUnion.2 ⟨j, hx.1⟩⟩
  refine ⟨fun j => y j, fun i => ?_, fun q γ hγ => ?_⟩
  · rw [key _ (H.circle_spec.2.1 i).1
      (fun j => hfin j fun x hx => .inl (.inr (mem_iUnion.2 ⟨i, hx⟩)))
      fun j s t hst => crossingSign_ne_zero_of_im one_ne_zero (by rw [Complex.ofReal_one, one_mul])
        (H.transverse.1 i j t s hst.symm), hF _ (.inr ⟨i, rfl⟩), Int.cast_zero]
  · obtain ⟨c, hc⟩ := exists_smoothedArc H q
    rw [← hFc q (circleMap hc.isSmoothEmbedding) γ hc hγ, ← key c hc.isSmoothEmbedding (fun j => by
      rw [hc.range_inter]
      exact hfin j fun x hx => .inr (mem_iUnion.2 ⟨_, hx⟩)) fun j s t => hc.crossingSign_ne_zero]
    simp only [hc.range_inter]

end BorderedFloer.GeneratorCount
