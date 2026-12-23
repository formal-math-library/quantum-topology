/-
Lemmas only: which points of the cover lie over the tubes of a twisted closure.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.TwistedTubes
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.StrandTubes

/-!
# The tubes of a twisted closure in the cover

Whether a point of the cover lies over the part of given radii of the tubes of a twisted closure
does not depend on the twist: it is in the tubes about the lifted strands, or its distance from
the core, which the tube of the axis turns into a radius, is large.

## Main results

* `FloerLinks.GrigsbyNi.exists_axisTube_eq`
* `FloerLinks.GrigsbyNi.torusProj_mem_tubes_iff`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot Braid.ClosedBraid
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

/-- A point lies in parts of the tubes of a link when it is a point of one of them at some angle. -/
theorem mem_iUnion_circleTube_image_iff {m : ℕ} {L : Link (𝓡 3) SphereThree m} (T : Tube L)
    {S : Set ℂ} {x : SphereThree} :
    x ∈ ⋃ i, T.circleTube i '' (univ ×ˢ S) ↔ ∃ i θ, ∃ w ∈ S, T i (θ, w) = x := by
  simp only [mem_iUnion, mem_image, mem_prod, mem_univ, true_and]
  exact exists_congr fun i => ⟨fun ⟨⟨z, w⟩, hw, h⟩ => ⟨_, w, hw, h⟩,
    fun ⟨θ, w, hw, h⟩ => ⟨(Circle.exp θ, w), hw, (T.circleTube_exp i θ w).trans h⟩⟩

/-- The norm of a squeezed point. -/
theorem norm_radialShrink_eq {s : ℝ} (hs : 0 ≤ s) (w : ℂ) :
    ‖radialShrink s w‖ = ‖w‖ / √(1 + s * ‖w‖ ^ 2) := by
  rw [show radialShrink s w = (√(1 + s * Complex.normSq w))⁻¹ • w from rfl, norm_smul,
    Complex.normSq_eq_norm_sq, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]

/-- **A point of the cover outside radius `√s / A` lies over the tube of the axis**, at the radius
`1 / √(A² r² - s)`; the angle of the disc is its height, that of the axis its twisted argument. -/
theorem exists_axisTube_eq (A s : ℝ) (hA : 0 < A) (hs : 0 ≤ s) (a : ℤ) {p : ℂ × ℝ}
    (hp : √s < A * ‖p.1‖) :
    ∃ (θ : ℝ) (w : ℂ), ‖w‖ = (√(A ^ 2 * ‖p.1‖ ^ 2 - s))⁻¹ ∧ w ≠ 0 ∧
      axisTube A s hA hs 0 (θ, w) = torusProj a p ∧
      w / (‖w‖ : ℂ) = Circle.exp (2 * π * p.2) ∧
      (Circle.exp θ : ℂ) = Circle.exp (2 * π * (a * p.2)) * (p.1 / (‖p.1‖ : ℂ)) := by
  have hz : 0 < ‖p.1‖ := pos_of_mul_pos_right ((Real.sqrt_nonneg s).trans_lt hp) hA.le
  have hq : 0 < A ^ 2 * ‖p.1‖ ^ 2 - s := by
    nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg s]
  set r := (√(A ^ 2 * ‖p.1‖ ^ 2 - s))⁻¹
  have hr : 0 < r := inv_pos.2 (Real.sqrt_pos.2 hq)
  set w : ℂ := (r : ℂ) * (Circle.exp (2 * π * p.2) : ℂ)
  have hw : ‖w‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; exact hr.ne')
  have hdir : w / (‖w‖ : ℂ) = Circle.exp (2 * π * p.2) := by
    rw [hw, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]
  set θ := p.1.arg + 2 * π * (a * p.2)
  have he : (Circle.exp θ : ℂ) = Circle.exp (2 * π * (a * p.2)) * (p.1 / (‖p.1‖ : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I p.1
    have hz' : (‖p.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz.ne'
    rw [show p.1 / (‖p.1‖ : ℂ) = (Circle.exp p.1.arg : ℂ) by
      rw [Circle.coe_exp, div_eq_iff hz', mul_comm, h], ← Circle.coe_mul, ← Circle.exp_add, add_comm]
  refine ⟨θ, w, hw, hw0, ?_, hdir, he⟩
  have hn : (A * ‖radialShrink s w‖)⁻¹ = ‖p.1‖ := by
    have hr2 : r ^ 2 = (A ^ 2 * ‖p.1‖ ^ 2 - s)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hq.le]
    have h1 : 1 + s * r ^ 2 = (A * ‖p.1‖ * r) ^ 2 := by
      rw [mul_pow, hr2]
      field_simp
      ring
    rw [norm_radialShrink_eq hs, hw, h1, Real.sqrt_sq (by positivity)]
    field_simp
  rw [axisTube_eq_torusProj A s hA hs θ hw0 (t := p.2) hdir.symm, hn, ← Circle.coe_exp, he,
    mul_left_comm, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hz.ne')]
  refine (?_ : torusProj 0 (twistCover a p) = _)
  rw [torusProj_twistCover, add_zero]

variable {n : ℕ} {E : StrandFamily n} {ρ : ℝ} {τ : Fin (numCycles E.next) → ℝ × ℂ → ℂ × ℝ}

/-- Tubes of lifted strands in all heights are the tubes of the single strands. -/
theorem IsStrandTube.exists_iff {c : Fin (numCycles E.next) → ℤ}
    {tube : Fin n → ℝ × ℂ → ℂ × ℝ} (h : IsStrandTube E τ c tube) (hτ : IsLiftedTube E ρ τ)
    {S : Set ℝ} {p : ℂ × ℝ} :
    (∃ (j : Fin (numCycles E.next)) (θ : ℝ) (w : ℂ) (l : ℤ), ‖w‖ ∈ S ∧
        p = ((τ j (θ, w)).1, (τ j (θ, w)).2 + l)) ↔
      ∃ i, ∃ q : ℝ × ℂ, ‖q.2‖ ∈ S ∧ tube i q = p := by
  constructor
  · rintro ⟨j, θ, w, l, hw, rfl⟩
    obtain ⟨i, s, v, hv, he⟩ := h.exists_strand j θ w
    have key : ∀ (l : ℤ) (i : Fin n), ∃ i', tube i' (s + l, v) =
        ((tube i (s, v)).1, (tube i (s, v)).2 + l) := by
      intro l
      induction l using Int.induction_on with
      | zero => exact fun i => ⟨i, by simp⟩
      | succ k ih =>
        intro i
        obtain ⟨i', hi⟩ := ih i
        refine ⟨E.next.symm i', ?_⟩
        rw [show s + ((k + 1 : ℤ) : ℝ) = s + ((k : ℤ) : ℝ) + 1 by push_cast; ring, h.add_one hτ,
          Equiv.apply_symm_apply, hi]
        push_cast
        simp [add_assoc]
      | pred k ih =>
        intro i
        obtain ⟨i', hi⟩ := ih i
        refine ⟨E.next i', ?_⟩
        have h1 := h.add_one hτ i' (s + ((-(k : ℤ) - 1 : ℤ) : ℝ)) v
        rw [show s + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = s + ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring,
          hi] at h1
        refine Prod.ext (congrArg Prod.fst h1).symm ?_
        have h2 := congrArg Prod.snd h1
        simp only at h2 ⊢
        push_cast at h2 ⊢
        linarith
    obtain ⟨i', hi⟩ := key l i
    exact ⟨i', (s + l, v), by rw [hv]; exact hw, by rw [hi, he]⟩
  · rintro ⟨i, ⟨s, w⟩, hw, rfl⟩
    obtain ⟨j, e, -, ht⟩ := h.exists_eq i
    refine ⟨j, _, _, -e, ?_, (ht s w).trans (Prod.ext rfl (by push_cast; ring))⟩
    rwa [norm_mul, Circle.norm_coe, one_mul]

/-- **Where the cover of twist `a` meets the parts of radii `S` of the tubes of the twisted
closure.**  The answer does not depend on the twist. -/
theorem torusProj_mem_tubes_iff {A s : ℝ} (hA : 0 < A) (hs : 0 ≤ s) {a : ℤ} {rev : Bool}
    {L : Link (𝓡 3) SphereThree (numCycles E.next + 1)} (hL : IsTwistedClosure E a rev L)
    (T : Tube L) (hT0 : ∀ θ w, T 0 (θ, w) =
      axisTube A s hA hs 0 (bif rev then Tube.halfTurn (θ, w) else (θ, w)))
    (hTs : ∀ j p, T j.succ p = torusProj a (τ j p)) {S : Set ℝ} (p : ℂ × ℝ) :
    torusProj a p ∈ (⋃ i, T.circleTube i '' (univ ×ˢ {w : ℂ | ‖w‖ ∈ S})) ↔
      (∃ (j : Fin (numCycles E.next)) (θ : ℝ) (w : ℂ) (l : ℤ), ‖w‖ ∈ S ∧
          p = ((τ j (θ, w)).1, (τ j (θ, w)).2 + l)) ∨
        (√s < A * ‖p.1‖ ∧ (√(A ^ 2 * ‖p.1‖ ^ 2 - s))⁻¹ ∈ S) := by
  rw [mem_iUnion_circleTube_image_iff]
  constructor
  · rintro ⟨i, θ, w, hw, h⟩
    revert h
    refine Fin.cases (fun h => Or.inr ?_) (fun j h => Or.inl ?_) i
    · rw [hT0] at h
      obtain ⟨θ', w', hw', hax⟩ : ∃ θ' w', ‖w'‖ = ‖w‖ ∧
          axisTube A s hA hs 0 (θ', w') = torusProj a p := by
        cases rev
        · exact ⟨θ, w, rfl, h⟩
        · exact ⟨_, _, Complex.norm_conj w, by simpa [Tube.halfTurn_apply] using h⟩
      have hp : √s < A * ‖p.1‖ := lt_of_not_ge fun hle =>
        axisTube_ne_torusProj A s hA hs a (θ', w') hle hax
      obtain ⟨θ'', w'', hn, -, hax', -⟩ := exists_axisTube_eq A s hA hs a hp
      obtain ⟨hww, -⟩ := ((axisTube A s hA hs).injective (i := 0) (j := 0)
        (hax.trans hax'.symm)).2
      refine ⟨hp, ?_⟩
      rw [← hn, ← hww, hw']
      exact hw
    · rw [hTs] at h
      obtain ⟨l, hl⟩ := (torusProj_eq_iff a).1 h
      exact ⟨j, θ, w, l, hw, hl⟩
  · rintro (⟨j, θ, w, l, hw, rfl⟩ | ⟨hp, hr⟩)
    · exact ⟨j.succ, θ, w, hw, by rw [hTs, torusProj_add_int]⟩
    · obtain ⟨θ, w, hn, -, hax, -⟩ := exists_axisTube_eq A s hA hs a hp
      cases rev
      · exact ⟨0, θ, w, show ‖w‖ ∈ S by rwa [hn], by rw [hT0]; exact hax⟩
      · refine ⟨0, -θ, (starRingEnd ℂ) w, show ‖(starRingEnd ℂ) w‖ ∈ S by
          rwa [Complex.norm_conj, hn], ?_⟩
        rw [hT0]
        simpa [Tube.halfTurn_apply] using hax

end FloerLinks.GrigsbyNi

end
