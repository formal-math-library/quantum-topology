/-
Products of closed orbifolds and the circle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Winding

/-!
# Products of orbifolds and the circle

The cylinder over a closed orbifold `S` with a bundle is wound round the product of `S` and the
circle.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_agreesAt_exp`
-/

open scoped Manifold ContDiff Topology Quaternion Real
open Set Filter Function

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {S : Type*}

/-- The cylinder is wound round the product with the circle. -/
private def wind (p : ℝ × S) : S × Circle := (p.2, Circle.exp (-(2 * π * p.1)))

private theorem wind_eq_iff {p q : ℝ × S} : wind p = wind q ↔ ∃ m : ℤ, p = (q.1 + m, q.2) := by
  rw [wind, wind, Prod.ext_iff, circleExp_eq_iff]
  exact ⟨fun ⟨h1, m, hm⟩ => ⟨m, Prod.ext hm h1⟩, fun ⟨m, hm⟩ =>
    ⟨(Prod.ext_iff.1 hm).2, m, (Prod.ext_iff.1 hm).1⟩⟩

private theorem wind_add (m : ℤ) (p : ℝ × S) : wind (p.1 + m, p.2) = wind p :=
  wind_eq_iff.2 ⟨m, rfl⟩

private theorem exists_wind_eq (z : S × Circle) : ∃ p : ℝ × S, wind p = z := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective z.2
  exact ⟨(-t / (2 * π), z.1), Prod.ext rfl (by
    rw [← ht, wind, mul_div_cancel₀ _ Real.two_pi_pos.ne', neg_neg])⟩

variable [TopologicalSpace S]

/-- The cylinder between two times. -/
private theorem exists_arc [Nonempty S] (c : ℝ) :
    ∃ a : OpenPartialHomeomorph (ℝ × S) (S × Circle),
      a.source = {p | c < p.1 ∧ p.1 < c + 1} ∧ ∀ p, a p = wind p := by
  refine MetricBundle.exists_openPartialHomeomorph
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)) (fun p hp q hq h => ?_) fun p _ => ?_
  · obtain ⟨m, rfl⟩ := wind_eq_iff.1 h
    have h1 : (m : ℝ) < 1 := by linarith [hp.2, hq.1]
    have h2 : -1 < (m : ℝ) := by linarith [hp.1, hq.2]
    obtain rfl : m = 0 := by
      have h3 : m < 1 := by exact_mod_cast h1
      have h4 : -1 < m := by exact_mod_cast h2
      omega
    simp
  · have h0 : -(2 * π) ≠ 0 := by simp [Real.pi_ne_zero]
    obtain ⟨e, he, he'⟩ := (isLocalHomeomorph_circleExp.comp
      (Homeomorph.mulLeft₀ _ h0).isLocalHomeomorph) p.1
    refine ⟨(e.prod (.refl S)).trans (Homeomorph.prodComm _ _).toOpenPartialHomeomorph,
      ⟨⟨he, mem_univ _⟩, mem_univ _⟩, .of_forall fun q => Prod.ext rfl ?_⟩
    have h1 : e q.1 = Circle.exp (-(2 * π) * q.1) := (congrFun he' q.1).symm
    simpa [wind] using h1

variable [OrbifoldSpace J S] {n : ℕ} {T : MetricFrame J S n}

/-- The time may be shifted. -/
private theorem agreesAt_add (G : QuaternionBundle T) (s : ℝ) (p : ℝ × S) :
    G.cylinder.AgreesAt G.cylinder.toMetricBundle (fun p => (p.1 + s, p.2)) p := by
  refine MetricBundle.AgreesAlong.agreesAt
    (j := (Homeomorph.addRight s).toOpenPartialHomeomorph.prod (.refl S))
    ((MetricBundle.AgreesAlong.refl G.toMetricBundle).prod
      (contDiff_id.add contDiff_const).contDiffOn (contDiff_id.add contDiff_const).contDiffOn
        fun r _ => ?_) ⟨mem_univ _, mem_univ _⟩
  have h1 : HasDerivAt (fun r : ℝ => r + s) 1 r := (hasDerivAt_id r).add_const s
  exact one_pos.trans_eq h1.deriv.symm

/-- **The product** of a closed orbifold and the circle, with the bundle which comes from the first
factor. -/
theorem QuaternionBundle.exists_agreesAt_exp [J.Boundaryless] [T2Space S] [CompactSpace S]
    [Nonempty S] (G : QuaternionBundle T) :
    ∃ (_ : OrbifoldSpace (𝓘(ℝ, ℝ).prod J) (S × Circle))
      (T₀ : MetricFrame (𝓘(ℝ, ℝ).prod J) (S × Circle) (n + 1)) (F : QuaternionBundle T₀), ∀ p,
        G.cylinder.AgreesAt F.toMetricBundle (fun p => (p.2, Circle.exp (-(2 * π * p.1)))) p := by
  obtain ⟨a, ha, ha'⟩ := exists_arc (S := S) 0
  obtain ⟨b, hb, hb'⟩ := exists_arc (S := S) (1 / 2)
  have hs (p : ℝ × S) : ∃ m : ℤ, (p.1 + m, p.2) ∈ a.source ∨ (p.1 + m, p.2) ∈ b.source := by
    have h1 : p.1 + (-⌊p.1⌋ : ℤ) = Int.fract p.1 := by
      push_cast
      exact Int.self_sub_floor p.1
    rw [ha, hb]
    obtain h | h := (Int.fract_nonneg p.1).eq_or_lt
    · have h2 : p.1 + (-⌊p.1⌋ + 1 : ℤ) = 1 := by
        rw [Int.cast_add, ← add_assoc, h1, ← h, Int.cast_one, zero_add]
      exact ⟨_, .inr ⟨lt_of_lt_of_eq (by norm_num) h2.symm, h2.trans_lt (by norm_num)⟩⟩
    · exact ⟨_, .inl ⟨h.trans_eq h1.symm, h1.trans_lt (by simpa using Int.fract_lt_one p.1)⟩⟩
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨O, T₀, F, h1, h2⟩ := exists_agreesAlong_of_nonempty (F := G.cylinder) (F' := G.cylinder)
    (a := a) (a' := b) ⟨(1 / 2, s₀), ha ▸ by norm_num⟩ ⟨(1, s₀), hb ▸ by norm_num⟩
    (eq_univ_of_forall fun z => by
      obtain ⟨p, rfl⟩ := exists_wind_eq z
      obtain ⟨m, hm⟩ := hs p
      rw [← wind_add m p]
      exact hm.imp (fun h => ha' _ ▸ a.map_source h) fun h => hb' _ ▸ b.map_source h)
    (.of_forall fun x hx => by
      have h1 := a.map_target (x := b x) hx.2
      have h2 : a (a.symm (b x)) = b x := a.right_inv hx.2
      obtain ⟨m, hm⟩ := wind_eq_iff.1 ((ha' _).symm.trans (h2.trans (hb' x)))
      refine (agreesAt_add G m x).congr ?_
      have h3 : ContinuousAt (fun w : ℝ × S => (w.1 + (m : ℝ), w.2)) x := by fun_prop
      filter_upwards [h3.eventually_mem (a.open_source.mem_nhds (hm ▸ h1))] with w hw
      have h4 : b w = a (w.1 + m, w.2) := by rw [ha', hb', wind_add]
      exact (congrArg a.symm h4).trans (a.left_inv hw))
  refine ⟨O, T₀, F, fun p => ?_⟩
  obtain ⟨m, hm⟩ := hs p
  have h3 : G.cylinder.AgreesAt F.toMetricBundle wind (p.1 + m, p.2) :=
    hm.elim (fun hm => (h1.agreesAt hm).congr (.of_forall fun q => (ha' q).symm))
      fun hm => (h2.agreesAt hm).congr (.of_forall fun q => (hb' q).symm)
  exact (h3.comp (a := fun q : ℝ × S => (q.1 + (m : ℝ), q.2)) (agreesAt_add G m p)).congr
    (.of_forall fun q => (wind_add m q).symm)

end FurtherProofs.Orbifold
