/-
The angles of a map to the circle form a connected cover of a set on which the map has no lift.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.ConnectedRim

/-!
# The cover of angles

The angles of the values of a map to the circle form a cover of its source.  It is connected over a
connected set on which the map has no lift and takes the value one in a connected set: crossing this
set once raises the angle by one turn, and a part of the cover that is not reached in this way would
give a lift.

## Main results

* `FurtherTheorems.ZeroSurgery.isPreconnected_angles`
-/

noncomputable section

open Set Filter Function Topology
open scoped Real

namespace FurtherTheorems.ZeroSurgery

/-- **The cover of angles.**  Over a connected set on which a map to the circle has no lift and
takes the value one in a connected set, the points with an angle of the value form a connected
set. -/
theorem isPreconnected_angles {X : Type*} [TopologicalSpace X] {E : Set X} {f : X → ℂ}
    (hf : ContinuousOn f E) (h1 : ∀ x ∈ E, ‖f x‖ = 1) (hE : IsPreconnected E)
    (hone : IsPreconnected {x | x ∈ E ∧ f x = 1})
    (hl : ¬ ∃ θ : X → ℝ, ContinuousOn θ E ∧ ∀ x ∈ E, (Circle.exp (θ x) : ℂ) = f x) :
    IsPreconnected {p : X × ℝ | p.1 ∈ E ∧ (Circle.exp p.2 : ℂ) = f p.1} := by
  rintro U V hU hV hcov ⟨p, hp, hpU⟩ ⟨q, hq, hqV⟩
  by_contra hne
  have hloc (c : X × ℝ) (hc : c.1 ∈ E ∧ (Circle.exp c.2 : ℂ) = f c.1) :
      ∀ᶠ c' in 𝓝[{p : X × ℝ | p.1 ∈ E ∧ (Circle.exp p.2 : ℂ) = f p.1}] c, c' ∈ U ↔ c ∈ U := by
    by_cases hcU : c ∈ U
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hcU)] with c' h
      exact iff_of_true h hcU
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds ((hcov hc).resolve_left hcU)),
        self_mem_nhdsWithin] with c' h hc'
      exact iff_of_false (fun h' => hne ⟨c', hc', h', h⟩) hcU
  -- along an angle that is continuous at a point the part does not change
  have halong {x : X} (hx : x ∈ E) {g : X → ℝ} (hg : ContinuousWithinAt g E x)
      (hgf : ∀ y ∈ E, (Circle.exp (g y) : ℂ) = f y) :
      ∀ᶠ y in 𝓝[E] x, (y, g y) ∈ U ↔ (x, g x) ∈ U := by
    have ht : Tendsto (fun y => (y, g y)) (𝓝[E] x)
        (𝓝[{p : X × ℝ | p.1 ∈ E ∧ (Circle.exp p.2 : ℂ) = f p.1}] (x, g x)) :=
      (continuousWithinAt_id.prodMk hg).tendsto_nhdsWithin fun y hy => ⟨hy, hgf y hy⟩
    exact ht.eventually (hloc (x, g x) ⟨hx, hgf x hx⟩)
  have hexp (z : ℂ) (hz : ‖z‖ = 1) : (Circle.exp z.arg : ℂ) = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul] at this
  have hslit (z : ℂ) (hz : ‖z‖ = 1) (h : z ≠ -1) : z ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h' => h ?_, fun h0 => by simp [h0] at hz⟩
    rw [← hexp z hz, h', Circle.coe_exp, Complex.exp_pi_mul_I]
  have hturn (t : ℝ) (n : ℤ) : Circle.exp (t + n * (2 * π)) = Circle.exp t :=
    Circle.exp_eq_exp.2 ⟨n, rfl⟩
  -- two angles: one is continuous off the value one, the other one near it
  set a : X → ℝ := fun y => (-f y).arg + π
  have ha (y : X) (hy : y ∈ E) : (Circle.exp (a y) : ℂ) = f y := by
    rw [Circle.exp_add, Circle.coe_mul, hexp (-f y) (by rw [norm_neg, h1 y hy]), Circle.coe_exp,
      Complex.exp_pi_mul_I, neg_mul_neg, mul_one]
  have hac {x : X} (hx : x ∈ E) (h : f x ≠ 1) : ContinuousWithinAt a E x :=
    ((Complex.continuousAt_arg (hslit _ (by rw [norm_neg, h1 x hx])
      fun h' => h (neg_injective h'))).comp_continuousWithinAt (f := fun y => -f y)
        (hf x hx).neg).add_const π
  have hA {x : X} (hx : x ∈ E) (h : f x ≠ 1) (n : ℤ) :
      ∀ᶠ y in 𝓝[E] x, (y, a y + n * (2 * π)) ∈ U ↔ (x, a x + n * (2 * π)) ∈ U :=
    halong hx ((hac hx h).add_const _) fun y hy => by rw [hturn, ha y hy]
  have hB {x : X} (hx : x ∈ E) (h : f x = 1) (n : ℤ) :
      ∀ᶠ y in 𝓝[E] x, (y, (f y).arg + n * (2 * π)) ∈ U ↔ (x, n * (2 * π)) ∈ U := by
    have := halong hx (g := fun y => (f y).arg + n * (2 * π))
      (((Complex.continuousAt_arg (by simp [h])).comp_continuousWithinAt (hf x hx)).add_const _)
      fun y hy => by rw [hturn, hexp _ (h1 y hy)]
    simpa only [h, Complex.arg_one, zero_add] using this
  obtain ⟨z, hz, hz1⟩ : ∃ z ∈ E, f z = 1 := by
    by_contra! hno
    exact hl ⟨a, fun x hx => hac hx (hno x hx), ha⟩
  have hconst (n : ℤ) {x : X} (hx : x ∈ E) (h : f x = 1) :
      (x, (n * (2 * π) : ℝ)) ∈ U ↔ (z, (n * (2 * π) : ℝ)) ∈ U := by
    refine hone.induction₂ (fun x y => (x, (n * (2 * π) : ℝ)) ∈ U ↔ (y, (n * (2 * π) : ℝ)) ∈ U)
      (fun x hx => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) ⟨hx, h⟩
      ⟨hz, hz1⟩
    filter_upwards [(hB hx.1 hx.2 n).filter_mono (nhdsWithin_mono x fun y hy => hy.1),
      self_mem_nhdsWithin] with y hy hy'
    rw [← hy, hy'.2, Complex.arg_one, zero_add]
  -- the part on the two sides of the value one
  have hside {x : X} (hx : x ∈ E) (h : f x = 1) (n : ℤ) : ∀ᶠ y in 𝓝[E] x,
      (0 < (f y).im → ((y, a y + n * (2 * π)) ∈ U ↔ (z, (n * (2 * π) : ℝ)) ∈ U)) ∧
      (¬ 0 < (f y).im →
        ((y, a y + n * (2 * π)) ∈ U ↔ (z, ((n + 1 : ℤ) * (2 * π) : ℝ)) ∈ U)) := by
    filter_upwards [hB hx h n, hB hx h (n + 1), self_mem_nhdsWithin,
      (Complex.continuous_re.continuousAt.comp_continuousWithinAt (hf x hx)).eventually
        (lt_mem_nhds (show 0 < (f x).re by simp [h]))] with y hy hy' hyE (hre : 0 < (f y).re)
    rw [hconst n hx h] at hy
    rw [hconst (n + 1) hx h] at hy'
    refine ⟨fun him => ?_, fun him => ?_⟩
    · rw [← hy]
      simp only [a]
      rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos him, sub_add_cancel]
    · rw [← hy']
      simp only [a]
      have : (-f y).arg = (f y).arg + π := by
        rcases (not_lt.1 him).lt_or_eq with h' | h'
        · exact Complex.arg_neg_eq_arg_add_pi_of_im_neg h'
        · have : f y = (f y).re := Complex.ext rfl (by simp [h'])
          rw [this, Complex.arg_ofReal_of_nonneg hre.le, ← Complex.ofReal_neg,
            Complex.arg_ofReal_of_neg (neg_lt_zero.2 hre), zero_add]
      rw [this, show (f y).arg + π + π + n * (2 * π) = (f y).arg + (n + 1 : ℤ) * (2 * π) by
        push_cast; ring]
  have hstep (n : ℤ) : (z, (n * (2 * π) : ℝ)) ∈ U ↔ (z, ((n + 1 : ℤ) * (2 * π) : ℝ)) ∈ U := by
    by_contra hn
    refine hl ?_
    by_cases hzU : (z, (n * (2 * π) : ℝ)) ∈ U
    · have hzU' : (z, ((n + 1 : ℤ) * (2 * π) : ℝ)) ∉ U := fun h => hn (iff_of_true hzU h)
      refine exists_lift_of_cut (W := {y | (y, a y + n * (2 * π)) ∈ U}) hf h1
        (fun x hx h => hA hx h n) fun x hx h => ?_
      filter_upwards [hside hx h n] with y hy
      by_cases him : 0 < (f y).im
      · exact iff_of_true ((hy.1 him).2 hzU) him
      · exact iff_of_false (fun h' => hzU' ((hy.2 him).1 h')) him
    · have hzU' : (z, ((n + 1 : ℤ) * (2 * π) : ℝ)) ∈ U :=
        by_contra fun h => hn (iff_of_false hzU h)
      refine exists_lift_of_cut (W := {y | (y, a y + n * (2 * π)) ∉ U}) hf h1
        (fun x hx h => (hA hx h n).mono fun y hy => not_congr hy) fun x hx h => ?_
      filter_upwards [hside hx h n] with y hy
      by_cases him : 0 < (f y).im
      · exact iff_of_true (fun h' => hzU ((hy.1 him).1 h')) him
      · exact iff_of_false (fun h' => h' ((hy.2 him).2 hzU')) him
  have hall (n : ℤ) : (z, (n * (2 * π) : ℝ)) ∈ U ↔ (z, (0 : ℝ)) ∈ U := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => exact (hstep n).symm.trans ih
    | pred n ih =>
      have := hstep (-n - 1)
      rw [sub_add_cancel] at this
      exact this.trans ih
  -- so the part is the same everywhere
  have hmem (c : X × ℝ) (hc : c.1 ∈ E) (hc' : (Circle.exp c.2 : ℂ) = f c.1) :
      c ∈ U ↔ (z, (0 : ℝ)) ∈ U := by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.ext (hc'.trans (ha _ hc).symm))
    have hc2 : c = (c.1, a c.1 + n * (2 * π)) := Prod.ext rfl hn
    rw [hc2]
    have hW := hE.induction₂ (fun x y => (x, a x + n * (2 * π)) ∈ U ↔ (y, a y + n * (2 * π)) ∈ U)
      (fun x hx => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hc hz
    · rw [hW, ← hall (n + 1)]
      simp only [a, hz1, Complex.arg_neg_one]
      rw [show π + π + n * (2 * π) = (n + 1 : ℤ) * (2 * π) by push_cast; ring]
    · by_cases h : f x = 1
      · have key := hside hx h n
        have hself := key.self_of_nhdsWithin hx
        filter_upwards [key] with y hy
        have hy' (y : X) (hy : (0 < (f y).im → ((y, a y + n * (2 * π)) ∈ U ↔
            (z, (n * (2 * π) : ℝ)) ∈ U)) ∧ (¬ 0 < (f y).im → ((y, a y + n * (2 * π)) ∈ U ↔
              (z, ((n + 1 : ℤ) * (2 * π) : ℝ)) ∈ U))) :
            (y, a y + n * (2 * π)) ∈ U ↔ (z, (0 : ℝ)) ∈ U := by
          by_cases him : 0 < (f y).im
          · exact (hy.1 him).trans (hall n)
          · exact (hy.2 him).trans (hall (n + 1))
        rw [hy' x hself, hy' y hy]
      · exact (hA hx h n).mono fun y hy => hy.symm
  exact hne ⟨q, hq, (hmem q hq.1 hq.2).2 ((hmem p hp.1 hp.2).1 hpU), hqV⟩

end FurtherTheorems.ZeroSurgery
