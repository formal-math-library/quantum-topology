/-
Lemmas only: the two basepoints of a triple of the zero surgery.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.PeriodicSums
import Canon.Lemmas.FloerAnalysis.SURG.ClassEdges
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Basic
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.LongitudeShift
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.PointMeasureTurns

/-!
# The two basepoints of the zero surgery

In a triple of the zero surgery the two basepoints lie next to a point of the meridian that is on
no other circle.  The boundary of a disc between the points of the last two tori runs around the
meridian as often as not at all, since the longitude crosses the meridian once.  So the disc has the
same multiplicity at the two basepoints, and the top generator is the same for both.

## Main results

* `FurtherNotions.KnotFloer.IsZeroSurgeryTriple.apply_eq`: functions without a jump at the meridian.
* `FurtherNotions.KnotFloer.IsZeroSurgeryTriple.eq_of_disc`: the discs of the last pair.
* `FurtherNotions.KnotFloer.IsZeroSurgeryTriple.isTopIntersectionPoint`: the top generator.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery FloerTheory.AbsoluteGrading Manifold3

noncomputable section

namespace FurtherNotions.KnotFloer

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {w z : S} {i j : Fin d} {P : S → ℤ}

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The meridian meets no other circle of the last family, and the longitude no other one of the
middle family. -/
theorem disjoint_of_meet_once {n : ℕ} (hs : HasSubordinatePosition b c z n)
    (hij : (range (b i) ∩ range (c j)).ncard = 1) :
    (∀ l, l ≠ j → Disjoint (range (b i)) (range (c l))) ∧
      ∀ k, k ≠ i → Disjoint (range (b k)) (range (c j)) := by
  obtain ⟨σ, L, -, hne, -, -⟩ := hs
  obtain rfl : j = σ i := by
    by_contra hj
    rw [disjoint_iff_inter_eq_empty.1 (hne i j hj), ncard_empty] at hij
    exact absurd hij (by norm_num)
  exact ⟨hne i, fun k hk => hne k _ fun h => hk (σ.injective h).symm⟩

variable [Nonempty S]

namespace IsZeroSurgeryTriple

variable (h : IsZeroSurgeryTriple a b c w z i j P)
include h

/-- The meridian and the longitude meet once. -/
theorem ncard_eq_one : (range (b i) ∩ range (c j)).ncard = 1 := by
  obtain ⟨s, t, m, -, hp, -⟩ := h.crosses
  rw [hp, ncard_singleton]

/-- **A function without a jump across the meridian** has one value at the two basepoints. -/
theorem apply_eq {f : S → ℤ}
    (hf : ∀ p ∈ offTriple a b c, ∀ q ∈ connectedComponentIn (offTriple a b c) p, f q = f p)
    (h0 : ∀ θ, b i (Circle.exp θ) ∉ circleSet a ∪ circleSet c → HasJump f (b i) θ 0) :
    f w = f z := by
  obtain ⟨s, t, m, hst, -, hm, hr⟩ := h.crosses
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective m
  have hoff : ∀ {p}, IsPointedTriple a b c p → p ∈ offTriple a b c := fun hT h' =>
    h'.elim (fun h' => h'.elim hT.2.1.2.2.2 hT.2.2.1.2.2.2) hT.2.2.2.1.2.2.2
  have hw := hoff h.isTwoHandleTriple.1.1
  have hz := hoff h.isTwoHandleTriple.2.1
  have hs : crossingSign (b i) (c j) s t = 1 ∨ crossingSign (b i) (c j) s t = -1 := by
    have hne := h.isTwoHandleTriple.1.1.2.2.2.2.2.2.1 i j s t hst
    revert hne
    rw [crossingSign]
    rcases SignType.sign ((starRingEnd ℂ) (velocity (b i) s) * velocity (c j) t).im with _ | _ | _
    all_goals simp
  obtain ⟨r, h1, h2, h3⟩ := ((h0 θ hm).and hr).exists
  have e1 := hf w hw _ h2
  have e2 := hf z hz _ h3
  have key : ∀ r : ℝ, besideCurve (b i) (Circle.exp θ) r = sidePoint (b i) θ r := fun _ => rfl
  rw [key] at e1 e2
  rcases hs with hs | hs
  all_goals
    rw [hs] at e1 e2
    simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul, neg_neg] at e1 e2
    omega

/-- The basepoints lie in one region of the first and the last family. -/
theorem mem_connectedComponentIn :
    w ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ c)) z := by
  classical
  have hT := h.isTwoHandleTriple.2.1
  have hz : z ∈ offCurves (range ∘ a) (range ∘ c) := fun h' =>
    h'.elim hT.2.1.2.2.2 hT.2.2.2.1.2.2.2
  set R := connectedComponentIn (offCurves (range ∘ a) (range ∘ c)) z with hR
  let f : S → ℤ := fun p => if p ∈ R then 1 else 0
  have hreg : ∀ u ∈ offCurves (range ∘ a) (range ∘ c),
      ∀ v ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ c)) u, f v = f u := by
    intro u _ v hv
    have huv := connectedComponentIn_eq hv
    have : v ∈ R ↔ u ∈ R := by
      constructor
      · intro hvR
        rw [hR, connectedComponentIn_eq hvR, ← huv]
        exact _root_.mem_connectedComponentIn ‹_›
      · intro huR
        rw [hR, connectedComponentIn_eq huR]
        exact hv
    simp only [f, this]
  have hcl : IsClosed (circleSet a ∪ circleSet c) := by
    have h1 : ∀ {g : Fin d → Circle → S}, IsCurveFamily g → IsClosed (circleSet g) :=
      fun hg => isClosed_iUnion_of_finite fun k => (isCompact_range (hg.continuous k)).isClosed
    exact (h1 hT.2.1.isCurveFamily).union (h1 hT.2.2.2.1.isCurveFamily)
  have hsub : offTriple a b c ⊆ offCurves (range ∘ a) (range ∘ c) := fun p hp h' =>
    hp (h'.elim (fun h' => Or.inl (Or.inl h')) Or.inr)
  have := h.apply_eq (f := f) (fun p hp q hq => hreg p (hsub hp) q
    (connectedComponentIn_mono _ hsub hq)) fun θ hθ => hasJump_zero hcl hreg hθ
  have hzR : f z = 1 := if_pos (_root_.mem_connectedComponentIn hz)
  by_contra hw
  rw [hzR, show f w = 0 from if_neg hw] at this
  exact absurd this (by norm_num)

/-- **The discs of the last pair** have one multiplicity at the two basepoints. -/
theorem eq_of_disc {θ θ' : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ') {n n' : ℤ}
    (hn : IsClassMultiplicity (range ∘ b) (range ∘ c) w φ n)
    (hn' : IsClassMultiplicity (range ∘ b) (range ∘ c) z φ n') : n = n' := by
  have hT := h.isTwoHandleTriple.1.1
  have hTz := h.isTwoHandleTriple.2.1
  have := hT.1.compactSpace
  have hb := hT.2.2.1.isCurveFamily
  have hc := hT.2.2.2.1.isCurveFamily
  obtain ⟨hdb, hdc⟩ := disjoint_of_meet_once h.isTwoHandleTriple.1.2 h.ncard_eq_one
  obtain ⟨p, hp⟩ := Set.ncard_eq_one.1 h.ncard_eq_one
  obtain ⟨f, sb, eb, sc, ec, hreg, hf, hB, hC, hsum⟩ := exists_disc_edges hb hc φ
  obtain ⟨v, hvd, hv, -⟩ := exists_isDualClass_cls (hT.2.2.2.1.1 j)
  set A : S → ℝ := fun q => Complex.arg (v q)
  -- the ends on the meridian
  have hend : ∀ {s t : Fin d → ℝ} {x : SymmetricProductSpace S d},
      SymmetricProductSpace.mk (fun k => b k (Circle.exp (s k))) = x →
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = x →
      b i (Circle.exp (s i)) = p := fun {s t x} hs ht => by
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (ht.trans hs.symm)
    have h1 : b i (Circle.exp (s i)) ∈ range (c (σ i)) := ⟨_, (congrFun hσ i).symm⟩
    have h2 : σ i = j := by_contra fun hne => disjoint_left.1 (hdb _ hne) (mem_range_self _) h1
    have h3 : b i (Circle.exp (s i)) ∈ range (b i) ∩ range (c j) := ⟨mem_range_self _, h2 ▸ h1⟩
    rwa [hp] at h3
  have hs := hend hB.start hC.finish
  have he := hend hB.finish hC.start
  obtain ⟨n₀, hn₀⟩ := Circle.exp_eq_exp.1 (hb.injective i (he.trans hs.symm))
  -- the lifts of the map dual to the longitude
  have hlift : ∀ {γ : Circle → S}, Continuous γ →
      Disjoint (range γ) (range (c j)) ∨ range γ ⊆ range (c j) →
      IsCircleLift v γ fun t => A (γ (Circle.exp t)) := fun {γ} hγ hor => by
    refine ⟨?_, fun t => Circle.exp_arg _⟩
    rcases hor with hd | hsub
    · exact continuous_iff_continuousAt.2 fun t => (continuousAt_arg_of_ne fun h' =>
        disjoint_left.1 hd (mem_range_self _) ((hv _).1 h')).comp
          (f := fun t : ℝ => γ (Circle.exp t)) (hγ.comp Circle.exp.continuous).continuousAt
    · simp only [A, fun t => (hv (γ (Circle.exp t))).2 (hsub (mem_range_self _))]
      exact continuous_const
  choose Hb hHb using fun k => exists_isCircleLift v (hb.continuous k)
  choose Hc hHc using fun k => exists_isCircleLift v (hc.continuous k)
  have h1 : ∀ k, k ≠ i → Hb k (eb k) - Hb k (sb k) -
      (A (b k (Circle.exp (eb k))) - A (b k (Circle.exp (sb k)))) = 0 := fun k hk => by
    linarith [(hHb k).sub_eq_sub (hlift (hb.continuous k) (Or.inl (hdc k hk))) (sb k) (eb k)]
  have h2 : ∀ k, Hc k (ec k) - Hc k (sc k) =
      A (c k (Circle.exp (ec k))) - A (c k (Circle.exp (sc k))) := fun k => by
    linarith [(hHc k).sub_eq_sub (hlift (hc.continuous k) (by
      rcases eq_or_ne k j with rfl | hk
      exacts [Or.inr subset_rfl, Or.inl (hc.disjoint hk)])) (sc k) (ec k)]
  have h3 := Circle.lift_add_int_mul (hHb i).1 (f := v.comp ⟨b i, hb.continuous i⟩) (hHb i).2
    (sb i) n₀
  rw [← hn₀] at h3
  have hx := sum_eq_sum_points A hB.start
  have hy := sum_eq_sum_points A hB.finish
  rw [← sum_eq_sum_points A hC.finish] at hx
  rw [← sum_eq_sum_points A hC.start] at hy
  have hs0 := hsum v Hb Hc hHb hHc
  have h4 : ∑ k, (Hb k (eb k) - Hb k (sb k) -
      (A (b k (Circle.exp (eb k))) - A (b k (Circle.exp (sb k))))) =
      (n₀ * Circle.degree (v.comp ⟨b i, hb.continuous i⟩) : ℤ) * (2 * π) := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hk => h1 k hk, he, hs, h3]
    push_cast
    ring
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib (f := fun k => A (b k (Circle.exp (eb k)))),
    hx, hy] at h4
  rw [Finset.sum_congr rfl fun k _ => h2 k,
    Finset.sum_sub_distrib (f := fun k => A (c k (Circle.exp (ec k))))] at hs0
  have h5 : ((n₀ * Circle.degree (v.comp ⟨b i, hb.continuous i⟩) : ℤ) : ℝ) * (2 * π) = 0 := by
    linarith
  have h6 := Int.cast_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right (by positivity))
  have htr : ∀ s t, c j s = b i t → crossingSign (c j) (b i) s t ≠ 0 := fun s t e h' => by
    rw [Reflection.crossingSign_swap, neg_eq_zero] at h'
    exact hT.2.2.2.2.2.2.1 i j t s e.symm h'
  have h7 : Circle.degree (v.comp ⟨b i, hb.continuous i⟩) ≠ 0 := fun h' => by
    have h8 := hvd (b i) (hT.2.2.1.1 i) htr
    rw [degree_cls] at h8
    have h9 := algebraicIntersection_mul_self_of_meet_once (hc.injective j) (hb.injective i)
      ((inter_comm _ _).trans hp) htr
    rw [h8.symm.trans h', mul_zero] at h9
    exact zero_ne_one h9
  have hn0 : n₀ = 0 := (mul_eq_zero.1 h6).resolve_right h7
  have heq : eb i = sb i := by rw [hn₀, hn0, Int.cast_zero, zero_mul, add_zero]
  -- no jump across the meridian
  have hsub : offTriple a b c ⊆ (circleSet b ∪ circleSet c)ᶜ := fun p hp h' =>
    hp (h'.elim (fun h' => Or.inl (Or.inr h')) Or.inr)
  have key := h.apply_eq (f := f) (fun p hp q hq => hreg p (hsub hp) q
    (connectedComponentIn_mono _ hsub hq)) fun θ hθ => by
      have := hB.jump i θ fun h' => hθ (Or.inr h')
      rwa [heq, crossCount_self] at this
  rw [(hf w hT.2.2.1.2.2.2 hT.2.2.2.1.2.2.2 n).1 hn,
    (hf z hTz.2.2.1.2.2.2 hTz.2.2.2.1.2.2.2 n').1 hn', key]

/-- **The top generator** is the same for the two basepoints. -/
theorem isTopIntersectionPoint {θ : SymmetricProductSpace S d}
    (hθ : IsTopIntersectionPoint (range ∘ b) (range ∘ c) w θ) :
    IsTopIntersectionPoint (range ∘ b) (range ∘ c) z θ := by
  refine ⟨hθ.1, fun θ' hθ' => ?_⟩
  obtain ⟨φ, μ, n, hμ, hn, h0⟩ := hθ.2 θ' hθ'
  have hTz := h.isTwoHandleTriple.2.1
  obtain ⟨n', hn'⟩ := CLS.exists_hasClassMultiplicity (p := z)
    (fun k hk => hTz.2.2.1.2.2.2 (mem_iUnion.2 ⟨k, hk⟩))
    (fun k hk => hTz.2.2.2.1.2.2.2 (mem_iUnion.2 ⟨k, hk⟩)) φ
  exact ⟨φ, μ, n', hμ, hn', h.eq_of_disc φ hn hn' ▸ h0⟩

/-- The points of the last pair of tori have torsion for the second basepoint. -/
theorem isTorsion_right {θ : SymmetricProductSpace S d}
    (hθ : θ ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (γ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ) {μ n : ℤ}
    (hμ : IsMaslovIndex (range ∘ b) (range ∘ c) γ μ)
    (hn : IsClassMultiplicity (range ∘ b) (range ∘ c) z γ n) : μ = 2 * n := by
  have hT := h.isTwoHandleTriple.1.1
  obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity (p := w)
    (fun k hk => hT.2.2.1.2.2.2 (mem_iUnion.2 ⟨k, hk⟩))
    (fun k hk => hT.2.2.2.1.2.2.2 (mem_iUnion.2 ⟨k, hk⟩)) γ
  rw [← h.eq_of_disc γ hm hn]
  exact h.isTorsion θ hθ γ μ m hμ hm

/-- **The domain of the zero surgery** has the longitude once in its boundary, for both
basepoints. -/
theorem exists_hasPeriodicBoundary :
    ∃ ja jc, HasPeriodicBoundary a b c w P ja 0 jc ∧ HasPeriodicBoundary a b c z P ja 0 jc ∧
      jc j = 1 := by
  have hT := h.isTwoHandleTriple.1.1
  have hP := h.isPeriodicDomain
  have ha := hT.2.1.isCurveFamily
  have hc := hT.2.2.2.1.isCurveFamily
  have hac := hT.2.2.2.2.2.1.crosses
  choose ja hja using exists_hasJump_of_isPeriodicDomain ha hc hac hP
  choose jc hjc using exists_hasJump_of_isPeriodicDomain hc ha (MOV.crosses_symm hac)
    (isPeriodicDomain_swap hP)
  have hreg := DomainBoundary.eq_on_regions_of_isPeriodicDomain hP
  have hsub : offTriple a b c ⊆ (circleSet a ∪ circleSet c)ᶜ := fun p hp h' =>
    hp (h'.elim (fun h' => Or.inl (Or.inl h')) Or.inr)
  have key : ∀ {y}, P y = 0 → HasPeriodicBoundary a b c y P ja 0 jc := fun hy =>
    ⟨fun p hp q hq => hreg p (hsub hp) q (connectedComponentIn_mono _ hsub hq), hy,
      fun k => hasCircleJump_of_forall_hasJump fun θ hθ => hja k θ fun h' => hθ (.inl (.inr h')),
      fun k => hasCircleJump_of_forall_hasJump fun θ hθ =>
        hasJump_zero_of_isPeriodicDomain ha hc hP (b k) (fun h' => hθ (.inl (.inl h')))
          fun h' => hθ (.inl (.inr h')),
      fun k => hasCircleJump_of_forall_hasJump fun θ hθ => hjc k θ fun h' => hθ (.inl (.inl h'))⟩
  have hw : P w = 0 := hP.2.1 w rfl
  have hz : z ∉ circleSet a ∪ circleSet c := fun h' =>
    h'.elim h.isTwoHandleTriple.2.1.2.1.2.2.2 h.isTwoHandleTriple.2.1.2.2.2.1.2.2.2
  refine ⟨ja, jc, key hw, key ((hreg z hz w h.mem_connectedComponentIn).symm.trans hw), ?_⟩
  obtain ⟨s, hs, -⟩ := exists_notMem_otherCircles hc (T := circleSet a) (by
    rw [inter_comm]
    exact finite_curves_inter ha hc hac) j
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨r, h1, h2⟩ := ((h.hasCircleJump _ hs).and (hjc j θ fun h' => hs (.inl h'))).exists
  simp only [sidePoint, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h2
  exact h2.symm.trans h1

/-- **The loops of the first pair** have one multiplicity at the two basepoints: no triply periodic
domain has the meridian in its boundary. -/
theorem eq_of_loop {x : SymmetricProductSpace S d}
    (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) {n n' : ℤ}
    (hn : IsClassMultiplicity (range ∘ a) (range ∘ b) w γ n)
    (hn' : IsClassMultiplicity (range ∘ a) (range ∘ b) z γ n') : n = n' := by
  have hT := h.isTwoHandleTriple.1.1
  have hTz := h.isTwoHandleTriple.2.1
  have := hT.1.compactSpace
  have hb := hT.2.2.1.isCurveFamily
  obtain ⟨ja, jc, hP, -, hj⟩ := h.exists_hasPeriodicBoundary
  obtain ⟨f, hf⟩ := exists_isDomain γ
  obtain ⟨ra, rb, hR⟩ := FurtherNotions.ChernSquare.exists_hasPeriodicBoundary_of_loop (b := c) (z := w)
    hT.2.1.isCurveFamily hb hf
  have hR' := hasPeriodicBoundary_comm₂₃ hR
  have h0 := eq_zero_of_longitude h.isTwoHandleTriple.1 h.ncard_eq_one hP
    (by rw [hj]; exact one_ne_zero) hR'
  have key := h.apply_eq hR'.1 fun θ hθ => by
    have h1 := hR'.2.2.2.1 i (Circle.exp θ) fun h' => h'.elim hθ fun h' => by
      obtain ⟨k, hk, h'⟩ := mem_iUnion₂.1 h'
      exact disjoint_left.1 (hb.disjoint hk) h' (mem_range_self _)
    rw [h0] at h1
    filter_upwards [h1] with r hr
    simpa only [sidePoint, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hr
  rw [(hf w (fun h' => h'.elim hT.2.1.2.2.2 hT.2.2.1.2.2.2) n).1 hn,
    (hf z (fun h' => h'.elim hTz.2.1.2.2.2 hTz.2.2.1.2.2.2) n').1 hn']
  exact sub_left_inj.1 key

/-- The discs of the zero surgery have one multiplicity at the two basepoints. -/
theorem eq_of_disc_last {y y' : SymmetricProductSpace S d}
    (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) y y') {n n' : ℤ}
    (hn : IsClassMultiplicity (range ∘ a) (range ∘ c) w γ n)
    (hn' : IsClassMultiplicity (range ∘ a) (range ∘ c) z γ n') : n = n' := by
  have hT := h.isTwoHandleTriple.1.1
  have hTz := h.isTwoHandleTriple.2.1
  have := hT.1.compactSpace
  obtain ⟨f, hf⟩ := exists_isDomain γ
  have hz : z ∈ offCurves (range ∘ a) (range ∘ c) := fun h' =>
    h'.elim hTz.2.1.2.2.2 hTz.2.2.2.1.2.2.2
  rw [(hf w (fun h' => h'.elim hT.2.1.2.2.2 hT.2.2.2.1.2.2.2) n).1 hn, (hf z hz n').1 hn']
  exact hf.eq_of_mem_connectedComponentIn
    (fun k => (isCompact_range (hT.2.1.isCurveFamily.continuous k)).isClosed)
    (fun k => (isCompact_range (hT.2.2.2.1.isCurveFamily.continuous k)).isClosed) hz
    h.mem_connectedComponentIn

end IsZeroSurgeryTriple

end FurtherNotions.KnotFloer

end
