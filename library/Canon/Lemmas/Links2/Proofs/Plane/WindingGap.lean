/-
The winding of one plane path against another and the degree of a loop about zero.
-/
import Canon.Lemmas.BraidGroup.LoopDegree
import Canon.Other.Proofs.Lemmas.Topology.WindingGap

/-!
# The winding of one plane path against another

`Canon.HasWindingGap` compares two nowhere vanishing paths with common ends.  Their ratio is a loop
at one in the plane without zero, and the gap is the degree `BraidGroup.loopDegree` of that loop.

## Main results

* `Published2.Links.Plane.hasWindingGap_iff`: the gap of two paths is the degree of their ratio.
* `Published2.Links.Plane.loopDegree_eq_iff`: the degree of a loop is its gap to a constant path.
-/

noncomputable section

open Set Complex unitInterval

namespace Published2.Links.Plane

/-- A loop at `w` in the plane without zero has degree `n` in the official sense if and only if it
makes `n` turns about zero more than the constant path at `w` in the sense of the proofs. -/
theorem loopDegree_eq_iff {w : {z : ℂ // z ≠ 0}} (γ : Path w w) (n : ℤ) :
    BraidGroup.loopDegree w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        Multiplicative.ofAdd n ↔
      Canon.HasWindingGap (fun _ => w) (fun t => γ.extend t) 0 1 n := by
  have key : ∀ m : ℤ, Canon.HasWindingGap (fun _ => w) (fun t => γ.extend t) 0 1 m →
      BraidGroup.loopDegree w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        Multiplicative.ofAdd m := by
    rintro m ⟨ℓ, hℓ, e, h0, h1⟩
    have hc : Continuous fun s : I => ℓ s + log w := hℓ.domRestrict.add continuous_const
    refine BraidGroup.loopDegree_eq_ofAdd_of_exp_lift γ ⟨_, hc⟩ (fun s => ?_) m ?_
    · have := e s s.2
      simp only [Path.extend_apply _ s.2] at this
      rwa [ContinuousMap.coe_mk, exp_add, exp_log w.2]
    · simp only [ContinuousMap.coe_mk, Icc.coe_one, Icc.coe_zero, h0, h1]
      ring
  refine ⟨fun h => ?_, key n⟩
  obtain ⟨m, hm⟩ := Canon.exists_hasWindingGap (f := fun _ => (w : ℂ))
    (g := fun t => (γ.extend t : ℂ)) zero_le_one continuousOn_const
    (by fun_prop) (fun _ _ => w.2) (fun t _ => (γ.extend t).2) (by simp) (by simp)
  rwa [show n = m from Multiplicative.ofAdd.injective (h.symm.trans (key m hm))]

variable {f g : ℝ → ℂ} {a b : ℝ}

/-- The point of `[a, b]` at the proportion `s`. -/
theorem proportion_mem (hab : a ≤ b) (s : I) : a + s * (b - a) ∈ Icc a b :=
  ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩

/-- The ratio of two nowhere vanishing paths with common ends, a loop at one. -/
def ratioLoop (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf0 : ∀ t ∈ Icc a b, f t ≠ 0) (hg0 : ∀ t ∈ Icc a b, g t ≠ 0) (ha : f a = g a)
    (hb : f b = g b) : Path (⟨1, one_ne_zero⟩ : {z : ℂ // z ≠ 0}) ⟨1, one_ne_zero⟩ where
  toFun s := ⟨g (a + s * (b - a)) / f (a + s * (b - a)),
    div_ne_zero (hg0 _ (proportion_mem hab s)) (hf0 _ (proportion_mem hab s))⟩
  continuous_toFun := by
    have h : Continuous fun s : I => a + s * (b - a) := by fun_prop
    exact ((hg.comp_continuous h (proportion_mem hab)).div (hf.comp_continuous h
      (proportion_mem hab)) fun s => hf0 _ (proportion_mem hab s)).subtype_mk _
  source' := Subtype.ext <| by simp [ha, hg0 a (left_mem_Icc.2 hab)]
  target' := Subtype.ext <| by simp [hb, hg0 b (right_mem_Icc.2 hab)]

/-- For nowhere vanishing paths `f` and `g` on `[a, b]` with common ends, `g` makes `n` turns about
zero more than `f` in the sense of the proofs if and only if the loop `g / f` has degree `n` in the
official sense. -/
theorem hasWindingGap_iff (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hf0 : ∀ t ∈ Icc a b, f t ≠ 0) (hg0 : ∀ t ∈ Icc a b, g t ≠ 0)
    (ha : f a = g a) (hb : f b = g b) (n : ℤ) :
    Canon.HasWindingGap f g a b n ↔ BraidGroup.loopDegree _ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (ratioLoop hab.le hf hg hf0 hg0 ha hb))) =
        Multiplicative.ofAdd n := by
  rw [loopDegree_eq_iff]
  constructor
  · rintro ⟨ℓ, hℓ, e, h0, h1⟩
    refine ⟨fun s => ℓ (a + s * (b - a)), hℓ.comp (by fun_prop) fun s hs =>
      proportion_mem hab.le ⟨s, hs⟩, fun s hs => ?_, by simpa using h0, by simpa using h1⟩
    have h := proportion_mem hab.le ⟨s, hs⟩
    simp only [mul_one, Path.extend_apply _ hs]
    exact eq_div_of_mul_eq (hf0 _ h) (e _ h)
  · rintro ⟨ℓ, hℓ, e, h0, h1⟩
    have hm : ∀ t ∈ Icc a b, (t - a) / (b - a) ∈ I := fun t ht =>
      ⟨div_nonneg (sub_nonneg.2 ht.1) (sub_pos.2 hab).le,
        (div_le_one (sub_pos.2 hab)).2 (sub_le_sub_right ht.2 a)⟩
    refine ⟨fun t => ℓ ((t - a) / (b - a)), hℓ.comp (by fun_prop) hm, fun t ht => ?_, by
      simpa using h0, by simpa [div_self (sub_pos.2 hab).ne'] using h1⟩
    have h := e _ (hm t ht)
    simp only [mul_one, Path.extend_apply _ (hm t ht)] at h
    have ht' : a + (t - a) / (b - a) * (b - a) = t := by
      rw [div_mul_cancel₀ _ (sub_pos.2 hab).ne']; ring
    change exp _ = g (a + (t - a) / (b - a) * (b - a)) / f (a + (t - a) / (b - a) * (b - a)) at h
    rw [ht'] at h
    rw [h, div_mul_cancel₀ _ (hf0 t ht)]

end Published2.Links.Plane

end
