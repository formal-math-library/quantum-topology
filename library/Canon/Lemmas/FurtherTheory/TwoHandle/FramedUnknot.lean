/-
The triples of the surgeries on the unknot with an integral framing.
-/
import Canon.Lemmas.FurtherTheory.TwoHandle.FramedUnknotCurves
import Canon.Lemmas.FurtherTheory.TwoHandle.Signature
import Canon.Lemmas.FloerTheory.AbsoluteGrading.PermutedBoundary
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Periodic
import Canon.Lemmas.Inertia.Diagonal
import Canon.Lemmas.Surface.TorusType

/-!
# The triples of a framed unknot

The circles of `FloerAnalysis.FramedUnknot` are the triple of the surgery on the unknot with the
framing `m`.  Its periodic domains are the multiples of one, of square `m`, so that the signature
is the sign of `m`; for `m = 0` the second homology has a class that pairs to zero with all.

## Main results

* `FloerAnalysis.IsPointedTriple.sum_boundary_left`, `IsPointedTriple.sum_boundary_middle`: the
  boundary of a periodic domain has intersection number zero with the circles.
* `FloerAnalysis.FramedUnknot.isTwoHandleTriple_iff`: the circles are a triple of one component.
* `FloerAnalysis.FramedUnknot.hasPeriodicBoundary_domain`: the boundary of the domain.
* `FloerAnalysis.FramedUnknot.isTripleSignature_iff`: the signature.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerAnalysis

section Balance

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {P : S → ℤ} {ja jb jc : Fin d → ℤ}

/-- The boundary of a periodic domain has intersection number zero with the first circles. -/
theorem IsPointedTriple.sum_boundary_left (h : IsPointedTriple a b c z)
    (hP : HasPeriodicBoundary a b c z P ja jb jc) (i : Fin d) :
    ∑ j, jb j * algebraicIntersection (a i) (b j) +
      ∑ j, jc j * algebraicIntersection (a i) (c j) = 0 := by
  obtain ⟨-, ha, hb, hc, hab, hac, -, htri⟩ := h
  obtain ⟨hcon, -, -, hjb, hjc⟩ := hP
  exact CurveBalance.boundary_balance (Diag.isCurveFamily_of_isSmoothEmbedding ha.1 ha.2.1)
    (Diag.isCurveFamily_of_isSmoothEmbedding hb.1 hb.2.1)
    (Diag.isCurveFamily_of_isSmoothEmbedding hc.1 hc.2.1)
    (fun i j s t e h0 => hab i j s t e (by simp [crossingSign, h0]))
    (fun i j s t e h0 => hac i j s t e (by simp [crossingSign, h0])) htri hcon hjb hjc i

/-- The boundary of a periodic domain has intersection number zero with the second circles. -/
theorem IsPointedTriple.sum_boundary_middle (h : IsPointedTriple a b c z)
    (hP : HasPeriodicBoundary a b c z P ja jb jc) (i : Fin d) :
    ∑ j, ja j * algebraicIntersection (b i) (a j) +
      ∑ j, jc j * algebraicIntersection (b i) (c j) = 0 := by
  obtain ⟨hcon, hz, hja, hjb, hjc⟩ := hP
  refine h.swap.sum_boundary_left (P := P) (ja := jb) ⟨?_, hz, hjb, hja, ?_⟩ i
  · simpa only [offTriple, union_comm (Manifold3.circleSet b)] using hcon
  · simpa only [union_comm (Manifold3.circleSet b)] using hjc

end Balance

namespace FramedUnknot

open TorusCircles

/-- A family of one circle has no other circles. -/
theorem otherCircles_fin_one {S : Type*} (g : Fin 1 → Circle → S) (T : Set S) (i : Fin 1) :
    otherCircles g T i = T := by
  simp only [otherCircles, union_eq_left, iUnion_subset_iff]
  exact fun j hj => absurd (Subsingleton.elim j i) hj

/-- **The circles of a framed unknot are a pointed triple.** -/
theorem isPointedTriple (m : ℤ) : IsPointedTriple curveA curveB (curveC m) point := by
  have hA : ∀ i s, velocity (curveA i) s = 1 := velocity_meridianCurve 1
  have hB : ∀ i s, velocity (curveB i) s = Complex.I := velocity_longitudeCurve 1
  have hC : ∀ i s, velocity (curveC m i) s = 1 + m * Complex.I := velocity_curveC m
  refine ⟨Surface.isOfType_torus, attaching_curveA, attaching_curveB, attaching_curveC m,
    fun i j s t _ => ?_, fun i j s t e => ?_, fun i j s t _ => ?_, ?_⟩
  · rw [crossingSign, hA, hB]
    simp
  · have hm : m ≠ 0 := by
      rintro rfl
      have h : (1 : Circle) = Circle.exp (π / 2) * t ^ (0 : ℤ) := congrArg Prod.snd e
      exact exp_half_pi_ne_one (by rw [h, zpow_zero, mul_one])
    rw [crossingSign, hA, hC]
    rcases lt_or_gt_of_ne hm with h | h <;> simp [h]
  · rw [crossingSign, hB, hC]
    simp
  · simp only [circleSet_fin_one]
    rw [inter_assoc, inter_curveB_curveC]
    refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
    obtain ⟨h1, rfl⟩ := hq
    exact exp_half_pi_ne_one (mem_range_meridianCurve.1 h1)

/-- **The triple of a framed unknot has one component**, and no other number. -/
theorem isTwoHandleTriple_iff (m : ℤ) (n : ℕ) :
    IsTwoHandleTriple curveA curveB (curveC m) point n ↔ n = 1 := by
  have hcard : (range (curveB 0) ∩ range (curveC m 0)).ncard = 1 := by
    rw [inter_curveB_curveC, ncard_singleton]
  constructor
  · rintro ⟨-, σ, L, rfl, -, -, hnot⟩
    have h0 : (0 : Fin 1) ∈ L := by
      by_contra h
      have h2 := (hnot 0 h).1
      rw [Subsingleton.elim (σ 0) 0, hcard] at h2
      omega
    rw [show L = Finset.univ from Finset.eq_univ_of_forall fun i => Subsingleton.elim 0 i ▸ h0]
    rfl
  · rintro rfl
    exact ⟨isPointedTriple m, 1, Finset.univ, rfl, fun i j hj => absurd (Subsingleton.elim _ _) hj,
      fun i _ => Subsingleton.elim 0 i ▸ hcard, fun i hi => absurd (Finset.mem_univ i) hi⟩

/-- The points off the three circles. -/
theorem offTriple_eq (m : ℤ) : offTriple curveA curveB (curveC m) =
    (range (curveA 0) ∪ range (curveB 0) ∪ range (curveC m 0))ᶜ := by
  simp only [offTriple, circleSet_fin_one]

/-- **The domain of the framed unknot is periodic**, with the boundary `-a - m b + c`. -/
theorem hasPeriodicBoundary_domain (m : ℤ) :
    HasPeriodicBoundary curveA curveB (curveC m) point (domain m) (fun _ => -1) (fun _ => -m)
      (fun _ => 1) := by
  refine ⟨fun x hx y hy => ?_, sub_self _, fun i s hs => ?_, fun i s hs => ?_, fun i s hs => ?_⟩
  · rw [offTriple_eq] at hx hy
    exact isPreconnected_connectedComponentIn.constant (fun q hq => (ContinuousAt.congr
      continuousAt_const ((eventually_eq m (connectedComponentIn_subset _ _ hq)).mono
        fun _ h => h.symm)).continuousWithinAt) hy (mem_connectedComponentIn hx)
  all_goals
    obtain rfl := Subsingleton.elim 0 i
    simp only [otherCircles_fin_one, circleSet_fin_one] at hs
  exacts [(eventually_jump m s).1 hs, (eventually_jump m s).2.1 hs, (eventually_jump m s).2.2 hs]

/-- The meridian and the framing cross once, negatively. -/
theorem algebraicIntersection_curveB_curveC (m : ℤ) :
    algebraicIntersection (curveB 0) (curveC m 0) = -1 := by
  have hset : {p : Circle × Circle | curveB 0 p.1 = curveC m 0 p.2} =
      {(Circle.exp (π / 2), (1 : Circle))} := by
    ext p
    constructor
    · intro h
      have h1 : (1 : Circle) = p.2 := congrArg Prod.fst (show curveB 0 p.1 = curveC m 0 p.2 from h)
      have h2 : p.1 = Circle.exp (π / 2) * p.2 ^ m :=
        congrArg Prod.snd (show curveB 0 p.1 = curveC m 0 p.2 from h)
      exact Prod.ext (by rw [h2, ← h1, one_zpow, mul_one]) h1.symm
    · rintro rfl
      exact Prod.ext rfl (by rw [one_zpow, mul_one] :
        Circle.exp (π / 2) = Circle.exp (π / 2) * (1 : Circle) ^ m)
  rw [algebraicIntersection, hset, finsum_mem_singleton, crossingSign, velocity_curveC, curveB,
    velocity_longitudeCurve]
  simp

/-- The first circle and the meridian cross once, positively. -/
theorem algebraicIntersection_curveA_curveB :
    algebraicIntersection (curveA 0) (curveB 0) = 1 := by
  have hset : {p : Circle × Circle | curveA 0 p.1 = curveB 0 p.2} =
      {((1 : Circle), (1 : Circle))} := by
    ext p
    constructor
    · intro h
      have h1 : p.1 = (1 : Circle) := congrArg Prod.fst (show curveA 0 p.1 = curveB 0 p.2 from h)
      have h2 : (1 : Circle) = p.2 := congrArg Prod.snd (show curveA 0 p.1 = curveB 0 p.2 from h)
      exact Prod.ext h1 h2.symm
    · rintro rfl
      rfl
  rw [algebraicIntersection, hset, finsum_mem_singleton, crossingSign, curveA, curveB,
    velocity_longitudeCurve, velocity_meridianCurve]
  simp

/-- **The periodic domains of the framed unknot** are the multiples of one, off the circles. -/
theorem eq_mul_domain {m : ℤ} {R : AngleTorus → ℤ} {ja jb jc : Fin 1 → ℤ}
    (h : HasPeriodicBoundary curveA curveB (curveC m) point R ja jb jc) :
    ∀ p ∈ offTriple curveA curveB (curveC m), R p = jc 0 * domain m p := by
  have hT := isPointedTriple m
  have hd := h.combination 1 (-jc 0) (hasPeriodicBoundary_domain m)
  have h1 := hT.sum_boundary_left hd 0
  have h2 := hT.sum_boundary_middle hd 0
  simp only [Fin.sum_univ_one, algebraicIntersection_swap (curveA 0) (curveB 0),
    algebraicIntersection_curveA_curveB, algebraicIntersection_curveB_curveC, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at h1 h2
  have hz : HasPeriodicBoundary curveA curveB (curveC m) point
      ((1 : ℤ) • R + (-jc 0) • domain m) 0 0 0 := by
    convert hd using 1 <;> funext i <;> obtain rfl := Subsingleton.elim 0 i <;> simp <;> linarith
  intro p hp
  have := hT.eq_zero_of_boundary_zero hz p hp
  simp at this
  linarith

/-- The generator has the framing as its square. -/
theorem hasIntersectionPairing_domain (m : ℤ) :
    HasIntersectionPairing curveA curveB (curveC m) point (domain m) (domain m) m :=
  ⟨_, _, _, _, _, _, hasPeriodicBoundary_domain m, hasPeriodicBoundary_domain m, by
    simp [algebraicIntersection_curveB_curveC]⟩

/-- **The signature of the framed unknot** is the sign of the framing. -/
theorem isTripleSignature_iff (m σ : ℤ) :
    IsTripleSignature curveA curveB (curveC m) point σ ↔ σ = m.sign := by
  rw [(isPointedTriple m).isTripleSignature_iff (N := 1) (P := fun _ => domain m)
    (M := Matrix.of fun _ _ => m) (fun R hR => ?_)
    (fun _ => ⟨_, _, _, hasPeriodicBoundary_domain m⟩)
    (fun _ _ => hasIntersectionPairing_domain m)]
  · rw [Matrix.signature_map_intCast_of_subsingleton _ 0, Matrix.of_apply]
  · obtain ⟨ja, jb, jc, h⟩ := hR
    exact ⟨1, fun _ => jc 0, one_ne_zero, fun p hp => by simp [eq_mul_domain h p hp]⟩

end FramedUnknot

end FloerAnalysis

end
