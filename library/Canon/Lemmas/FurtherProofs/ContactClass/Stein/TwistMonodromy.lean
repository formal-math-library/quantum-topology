/-
The monodromy of an open book with a cut trivialisation.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.TurningFlow
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.TwistField

/-!
# The monodromy of an open book with a cut trivialisation

The pages of an open book with a cut trivialisation can be turned smoothly so that the monodromy is
the product of the twists of the annuli of the cuts.

## Main results

* `FurtherProofs.ContactClass.IsCutTrivialisation.exists_hasPositiveMonodromy`
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- A map whose differential vanishes along an integral curve is constant on it. -/
theorem eq_of_mfderiv_eq_zero {R : (x : M) → TangentSpace (𝓡 3) x} {x : ℝ → M}
    (hx : IsMIntegralCurve x R) {f : M → M} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, MDifferentiableAt (𝓡 3) (𝓡 3) f (x t))
    (h0 : ∀ t ∈ Icc a b, mfderiv (𝓡 3) (𝓡 3) f (x t) (R (x t)) = 0) : f (x a) = f (x b) := by
  rcases hab.eq_or_lt with rfl | hab
  · rfl
  let m := (a + b) / 2
  have hm : m ∈ Ioo a b := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have hz : ContMDiff (𝓡 3) (𝓡 3).tangent 1
      (fun y => (⟨y, 0⟩ : TangentBundle (𝓡 3) M)) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : M → Type _)
  have h1 : IsMIntegralCurveOn (f ∘ x) (fun y => (0 : TangentSpace (𝓡 3) y)) (Ioo a b) := by
    intro t ht
    have h := ((hf t (Ioo_subset_Icc_self ht)).hasMFDerivAt.comp t (hx t)).hasMFDerivWithinAt
      (s := Ioo a b)
    refine h.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    exact ((congrArg (mfderiv (𝓡 3) (𝓡 3) f (x t)) (one_smul ℝ (R (x t)))).trans
      (h0 t (Ioo_subset_Icc_self ht))).trans (smul_zero (1 : ℝ)).symm
  have h2 : IsMIntegralCurveOn (fun _ => f (x m)) (fun y => (0 : TangentSpace (𝓡 3) y))
      (Ioo a b) := by
    intro t ht
    exact (hasMFDerivAt_const (f (x m)) t).hasMFDerivWithinAt.congr_mfderiv
      (ContinuousLinearMap.ext_ring (smul_zero (1 : ℝ)).symm)
  have h3 := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hm hz h1 h2 rfl
  have h4 : EqOn (f ∘ x) (fun _ => f (x m)) (Icc a b) :=
    h3.of_subset_closure (fun t ht => ((hf t ht).continuousAt.comp
      (hx t).continuousAt).continuousWithinAt) continuousOn_const Ioo_subset_Icc_self
        (closure_Ioo hab.ne).ge
  exact (h4 (left_mem_Icc.2 hab.le)).trans (h4 (right_mem_Icc.2 hab.le)).symm

variable {n : ℕ} {κ : Type*} {o : Manifold.Orientation (𝓡 3) M} {L : Knot.Link (𝓡 3) M n}
  {π : M → ℂ} {T : Knot.Tube L} {c δ : ℝ} {θ : κ → ℝ} {U : κ → ℝ × ℂ → M} {A : κ → ℂ → M}
  {γ : κ → ℝ × ℂ → ℂ} {τ : M → M} {v R : (x : M) → TangentSpace (𝓡 3) x} {r : κ → ℝ}
  {σ : κ → ℝ × ℂ → ℂ} {x : ℝ → M}

namespace IsCutTrivialisation

/-- Between the cuts the transport is constant along the turning field. -/
theorem transport_eq (h : IsCutTrivialisation o L π T c δ θ U A γ τ v) (hr : ∀ p, r p ∈ Ioo 0 δ)
    (hR : ∀ x ∉ L.carrier, (∀ p s, |s| ≤ 3 / 4 * r p → π x ≠ Circle.exp (θ p + c * s)) →
      mfderiv (𝓡 3) (𝓡 3) τ x (R x) = 0)
    (hx : IsMIntegralCurve x R) (hxL : ∀ t, x t ∉ L.carrier) (hxπ : ∀ t, π (x t) = Circle.exp t)
    {a b : ℝ} (ha : -Real.pi ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi)
    (hfree : ∀ t ∈ Icc a b, ∀ p, c * (3 / 4 * r p) < |t - θ p|) : τ (x a) = τ (x b) := by
  have h0 : ∀ t ∈ Icc a b, ∀ p s, |s| ≤ 3 / 4 * r p → π (x t) ≠ Circle.exp (θ p + c * s) := by
    intro t ht p s hs he
    have h1 := eq_of_exp_eq (abs_le.2 ⟨ha.trans ht.1, ht.2.trans hb⟩)
      (h.abs_add_mul_lt p (hs.trans_lt (by linarith [(hr p).1, (hr p).2]))) ((hxπ t).symm.trans he)
    refine (hfree t ht p).not_ge ?_
    rw [h1, add_sub_cancel_left, abs_mul, abs_of_pos h.speed_pos]
    exact mul_le_mul_of_nonneg_left hs h.speed_pos.le
  refine eq_of_mfderiv_eq_zero hx hab (fun t ht => ?_) fun t ht => hR _ (hxL t) (h0 t ht)
  refine (h.contMDiffAt_transport (x t) (not_or.2 ⟨hxL t, ?_⟩)).mdifferentiableAt (by simp)
  rintro ⟨p, a', ha'⟩
  refine h0 t ht p 0 (by simpa using (hr p).1.le) ?_
  rw [← ha']
  exact h.angle_torus p a' 0 ⟨by simpa using h.width_pos, by simp⟩

/-- Through a cut the transport changes by the twist. -/
theorem transport_cross (h : IsCutTrivialisation o L π T c δ θ U A γ τ v) {p : κ}
    (hr : r p ∈ Ioo 0 δ) (hσ : IsTwistCoordinate (γ p) (r p) (σ p))
    (hπ : ∀ x ∉ L.carrier, ContinuousAt π x)
    (hR : ∀ x ∉ L.carrier, ∀ s, |s| < r p → π x = Circle.exp (θ p + c * s) →
        mfderiv (𝓡 3) (𝓡 3) (twistTransport (U p) (A p) (r p) (σ p) τ) x (R x) = 0)
    (hx : IsMIntegralCurve x R) (hxL : ∀ t, x t ∉ L.carrier) (hxπ : ∀ t, π (x t) = Circle.exp t) :
    annulusTwist (A p) (τ (x (θ p - c * (7 / 8 * r p)))) = τ (x (θ p + c * (7 / 8 * r p))) := by
  have hc := h.speed_pos
  have hr0 := hr.1
  have hρ : |7 / 8 * r p| < r p := by rw [abs_of_pos (by linarith)]; linarith
  have h0 : ∀ t ∈ Icc (θ p - c * (7 / 8 * r p)) (θ p + c * (7 / 8 * r p)),
      |(t - θ p) / c| < r p ∧ π (x t) = Circle.exp (θ p + c * ((t - θ p) / c)) := by
    intro t ht
    refine ⟨?_, by rw [mul_div_cancel₀ _ hc.ne', add_sub_cancel]; exact hxπ t⟩
    rw [abs_div, abs_of_pos hc, div_lt_iff₀ hc]
    have h1 : |t - θ p| ≤ c * (7 / 8 * r p) :=
      abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    nlinarith
  have h1 := eq_of_mfderiv_eq_zero hx (by nlinarith) (fun t ht =>
    (h.contMDiffAt_twistTransport hr.2.le hσ (hπ _ (hxL t)) (hxL t) (h0 t ht).1
      (h0 t ht).2).mdifferentiableAt (by simp)) fun t ht => hR _ (hxL t) _ (h0 t ht).1 (h0 t ht).2
  have h2 := h.twistTransport_of_le hr.2.le hσ (x := x (θ p - c * (7 / 8 * r p)))
    (s := -(7 / 8 * r p)) (by rwa [abs_neg]) (by rw [mul_neg, ← sub_eq_add_neg]; exact hxπ _)
      (by linarith)
  have h3 := h.annulusTwist_twistTransport hr.2.le hσ (hxL (θ p + c * (7 / 8 * r p))) hρ (hxπ _)
    (by linarith)
  rw [← h2, h1, h3]

/-- Up to an angle `t` away from the cuts the transport changes by the twists of the cuts that have
been passed. -/
theorem exists_transport_eq (h : IsCutTrivialisation o L π T c δ θ U A γ τ v)
    (hr : ∀ p, r p ∈ Ioo 0 δ) (hσ : ∀ p, IsTwistCoordinate (γ p) (r p) (σ p))
    (hπ : ∀ x ∉ L.carrier, ContinuousAt π x)
    (hR : ∀ x ∉ L.carrier, ∀ p s, |s| < r p → π x = Circle.exp (θ p + c * s) →
      mfderiv (𝓡 3) (𝓡 3) (twistTransport (U p) (A p) (r p) (σ p) τ) x (R x) = 0)
    (hR' : ∀ x ∉ L.carrier, (∀ p s, |s| ≤ 3 / 4 * r p → π x ≠ Circle.exp (θ p + c * s)) →
      mfderiv (𝓡 3) (𝓡 3) τ x (R x) = 0) (S : Finset κ) :
    ∀ t, -Real.pi ≤ t → t ≤ Real.pi → (∀ p, c * (7 / 8 * r p) ≤ |t - θ p|) →
      (∀ p, p ∈ S ↔ θ p < t) → ∃ l : List κ, ∀ x : ℝ → M, IsMIntegralCurve x R →
        (∀ t, x t ∉ L.carrier) → (∀ t, π (x t) = Circle.exp t) →
          τ (x t) = ((l.map A).map annulusTwist).foldr (· ∘ ·) id (x (-Real.pi)) := by
  classical
  have hc := h.speed_pos
  have hcr : ∀ p, 0 < c * r p ∧ c * r p < c * δ := fun p =>
    ⟨mul_pos hc (hr p).1, mul_lt_mul_of_pos_left (hr p).2 hc⟩
  refine Finset.induction_on_max_value θ S ?_ fun p S hpS hmax ih => ?_
  · intro t ht ht' hfree hS
    refine ⟨[], fun x hx hxL hxπ => ?_⟩
    have h1 : τ (x (-Real.pi)) = x (-Real.pi) := h.transport_self _ (hxL _) (by
      rw [hxπ]
      simp [Circle.coe_exp])
    refine (h.transport_eq hr hR' hx hxL hxπ le_rfl ht ht' fun t' h' p => ?_).symm.trans h1
    have h2 : t ≤ θ p := not_lt.1 fun h2 => by simpa using (hS p).2 h2
    have h3 := hfree p
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h2)] at h3
    rw [abs_sub_comm]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    linarith [h'.2, (hcr p).1]
  · intro t ht ht' hfree hS
    have hpt : θ p < t := (hS p).1 (Finset.mem_insert_self p S)
    have hsep : ∀ q ≠ p, 2 * (c * δ) ≤ |θ q - θ p| := fun q hq => h.le_abs_sub hq
    have hlt : ∀ q ∈ S, θ q ≤ θ p - 2 * (c * δ) := by
      intro q hq
      have h1 := hsep q (ne_of_mem_of_not_mem hq hpS)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hmax q hq))] at h1
      exact le_sub_comm.1 h1
    have hpt' : θ p + c * (7 / 8 * r p) ≤ t := by
      have h1 := hfree p
      rw [abs_of_pos (sub_pos.2 hpt)] at h1
      linarith
    have hπp : |θ p| + c * δ < Real.pi := h.abs_add_lt p
    have hrp := hcr p
    have hfree' : ∀ q, c * (7 / 8 * r q) ≤ |θ p - c * (7 / 8 * r p) - θ q| := by
      intro q
      rcases eq_or_ne q p with rfl | hq
      · rw [sub_sub_cancel_left, abs_neg]
        exact le_abs_self _
      · have h1 := hsep q hq
        have h2 := abs_sub_abs_le_abs_sub (θ q - θ p) (-(c * (7 / 8 * r p)))
        rw [abs_neg, abs_of_pos (by linarith : 0 < c * (7 / 8 * r p))] at h2
        rw [abs_sub_comm, show θ q - (θ p - c * (7 / 8 * r p)) =
          θ q - θ p - -(c * (7 / 8 * r p)) by ring]
        linarith [(hcr q).2]
    have hiff : ∀ q, q ∈ S ↔ θ q < θ p - c * (7 / 8 * r p) := by
      intro q
      refine ⟨fun hq => by linarith [hlt q hq], fun hq => ?_⟩
      refine (Finset.mem_insert.1 ((hS q).2 (by linarith))).resolve_left ?_
      rintro rfl
      linarith
    obtain ⟨l, hl⟩ := ih (θ p - c * (7 / 8 * r p)) (by linarith [neg_abs_le (θ p)])
      (by linarith [le_abs_self (θ p)]) hfree' hiff
    refine ⟨p :: l, fun x hx hxL hxπ => ?_⟩
    rw [List.map_cons, List.map_cons, List.foldr_cons, comp_apply, ← hl x hx hxL hxπ,
      h.transport_cross (hr p) (hσ p) hπ (fun x hx => hR x hx p) hx hxL hxπ]
    refine (h.transport_eq hr hR' hx hxL hxπ (by linarith [neg_abs_le (θ p)]) hpt' ht'
      fun t' h' q => ?_).symm
    rcases lt_or_ge (θ q) t with hq | hq
    · refine lt_of_lt_of_le ?_ (le_abs_self _)
      rcases eq_or_ne q p with rfl | hqp
      · linarith [h'.1]
      · linarith [h'.1, hlt q ((Finset.mem_insert.1 ((hS q).2 hq)).resolve_left hqp), hcr q]
    · have h3 := hfree q
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hq)] at h3
      rw [abs_sub_comm]
      refine lt_of_lt_of_le ?_ (le_abs_self _)
      linarith [h'.2, (hcr q).1]

/-- **The monodromy of an open book with a cut trivialisation.**  The pages can be turned smoothly,
by a one-parameter group that is the rotation in the tubes about the binding, so that the monodromy
is a product of positive twists. -/
theorem exists_hasPositiveMonodromy [CompactSpace M] [Finite κ]
    (h : IsCutTrivialisation o L π T c δ θ U A γ τ v)
    (hπ : ∀ x ∉ L.carrier, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x) :
    ∃ H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => H p.1 p.2) ∧
      (∀ s t x, H (s + t) x = H s (H t x)) ∧
      HeegaardFloer.IsContactDiagram.IsPageTurn L π (fun t => (H t).toHomeomorph) ∧
      (∀ i (q : ℝ × ℂ), ‖q.2‖ ≤ 1 → ∀ t : ℝ, H t (T i q) = T i (q.1, Circle.exp t * q.2)) ∧
      HasPositiveMonodromy o L π (fun t => (H t).toHomeomorph) := by
  choose r hr σ hσ using fun p => exists_twistCoordinate h.width_pos (h.contDiffOn_coord p)
    (h.coord_add p) (h.coord_I p) (h.norm_coord p)
  obtain ⟨R, hR, hRT, hRπ, hRσ, hRτ⟩ := h.exists_twistField hπ hr hσ
  obtain ⟨H, hH, hadd, hturn, htube, hHR⟩ := exists_turningFlow hR hRT
    (fun x hx => (hπ x hx).mdifferentiableAt (by simp)) hRπ
  refine ⟨H, hH, hadd, hturn, htube, ?_⟩
  have := Fintype.ofFinite κ
  have hθ : ∀ p, c * r p < Real.pi - θ p := fun p => by
    have h1 : |θ p| + c * δ < Real.pi := h.abs_add_lt p
    linarith [le_abs_self (θ p), mul_lt_mul_of_pos_left (hr p).2 h.speed_pos]
  have hcr : ∀ p, 0 < c * r p := fun p => mul_pos h.speed_pos (hr p).1
  obtain ⟨l, hl⟩ := h.exists_transport_eq hr hσ (fun x hx => (hπ x hx).continuousAt) hRσ hRτ
    Finset.univ Real.pi (neg_le_self Real.pi_pos.le) le_rfl
    (fun p => le_trans (by linarith [hθ p, hcr p]) (le_abs_self _))
    fun p => ⟨fun _ => sub_pos.1 ((hcr p).le.trans_lt (hθ p)), fun _ => Finset.mem_univ p⟩
  refine ⟨l.map A, fun B hB => ?_, fun q hq hπq => ?_⟩
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hB
    exact h.isTwistAnnulus p
  · have hoff : ∀ t, H t q ∉ L.carrier := fun t ht =>
      hq ((H t).injective (hturn.2.2.1 t _ ht) ▸ ht)
    have hang : ∀ t, π (H (t + Real.pi) q) = Circle.exp t := fun t => by
      refine (hturn.2.2.2 _ q hq).trans ?_
      rw [hπq, Circle.exp_add, Circle.coe_mul, Circle.coe_exp Real.pi, Complex.exp_pi_mul_I]
      ring
    have h1 := hl (fun t => H (t + Real.pi) q) ((hHR q).comp_add Real.pi) (fun t => hoff _) hang
    rw [neg_add_cancel, show H 0 q = q from hturn.2.1 q] at h1
    have h2 : τ (H (Real.pi + Real.pi) q) = H (Real.pi + Real.pi) q :=
      h.transport_self _ (hoff _) (by rw [hang, Circle.coe_exp, Complex.exp_pi_mul_I])
    exact (hadd _ _ q).symm.trans (h2.symm.trans h1)

end IsCutTrivialisation

end FurtherProofs.ContactClass
