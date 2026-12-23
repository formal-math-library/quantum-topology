/-
Push-off links of a framed link with several copies of every component: existence, and isotopy
along an isotopy of framed links.
-/
import Canon.Lemmas.Knot.PushoffCable

/-!
# Push-offs of the components of a framed link

Let every component of a framed link be given several copies, numbered on each component.  For a
small step `ε` the push-offs of the copy with the number `l` at the level `(l + 1) ε` along the
field form a link, and an isotopy of framed links carries it along.

## Main results

* `Knot.FramedLink.exists_pos_pushoffFamily`: these links exist for small steps.
* `Knot.FramedLink.IsotopicB.exists_pos_isotopic_pushoffFamily`: those of isotopic framed links
  are isotopic.
-/

open scoped Manifold ContDiff

namespace Knot

namespace FramedLink

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n M : ℕ}

/-- The levels `(l + 1) ε` of a step `0 < ε ≤ ε₁ / (N + 1)` with `l < N` have absolute value at
most `ε₁`. -/
theorem abs_step_mul_num_le {ε ε₁ : ℝ} {N l : ℕ} (hε : 0 < ε) (hle : ε ≤ ε₁ / (N + 1))
    (hl : l < N) : |ε * ((l : ℝ) + 1)| ≤ ε₁ :=
  abs_step_mul_le hε hle ⟨l, hl⟩

/-- Two numbers at the same level are equal. -/
theorem eq_of_step_mul_num_eq {ε : ℝ} (hε : ε ≠ 0) {l l' : ℕ}
    (h : ε * ((l : ℝ) + 1) = ε * ((l' : ℝ) + 1)) : l = l' := by
  exact_mod_cast add_right_cancel (mul_left_cancel₀ hε h)

/-- For every small step `ε > 0` the push-offs of a framed link at the levels given by the numbers
of the copies form a link. -/
theorem exists_pos_pushoffFamily (K : FramedLink F n) (own : Fin M → Fin n) (num : Fin M → ℕ)
    (hinj : ∀ a b, own a = own b → num a = num b → a = b) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ C : Link 𝓘(ℝ, F) F M,
      ∀ a t, C a t = K.toFun (own a) t + (ε * ((num a : ℝ) + 1)) • K.framing (own a) t := by
  have hc : ∀ i, ContDiff ℝ 1 (K.toFun i) := fun i =>
    (K.toLink.contDiff i).of_le (by exact_mod_cast le_top)
  have hv : ∀ i, ContDiff ℝ 1 (K.framing i) := fun i =>
    (K.contDiff_framing i).of_le (by exact_mod_cast le_top)
  obtain ⟨ε₁, hε₁, hband, hind⟩ := NormalBand.exists_pos_band (c := K.toFun) (v := K.framing)
    Real.two_pi_pos hc hv (fun i => K.toLink.periodic i) (fun i => K.periodic_framing i)
    (fun i j s t h => K.toLink.injective h)
    (fun i t => (LinearIndependent.pair_iff' (K.toLink.deriv_ne_zero i t)).2
      fun a h => K.not_tangent i t a h.symm)
  have hN : ∀ a, num a < Finset.univ.sup num + 1 := fun a =>
    Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a))
  refine ⟨ε₁ / ((Finset.univ.sup num + 1 : ℕ) + 1), by positivity, fun ε hε hle => ?_⟩
  have hlev : ∀ a, |ε * ((num a : ℝ) + 1)| ≤ ε₁ := fun a => abs_step_mul_num_le hε hle (hN a)
  refine ⟨Link.ofContDiff
    (fun a t => K.toFun (own a) t + (ε * ((num a : ℝ) + 1)) • K.framing (own a) t)
    (fun a => (K.toLink.contDiff _).add ((K.contDiff_framing _).const_smul _)) ?_ ?_ ?_,
    fun a t => rfl⟩
  · intro a t
    show K.toFun (own a) (t + 2 * Real.pi) + _ • K.framing (own a) (t + 2 * Real.pi) = _
    rw [K.toLink.periodic _ t, K.periodic_framing _ t]
  · intro a t
    rw [deriv_add_const_smul_field (K.toLink.contDiff _) (K.contDiff_framing _)]
    simpa using (hind (own a) t _ (hlev a)).ne_zero 0
  · intro a b s t h
    obtain ⟨hi, hl, hk⟩ := hband _ _ s t _ _ (hlev a) (hlev b) h
    exact ⟨hinj a b hi (eq_of_step_mul_num_eq hε.ne' hl), hk⟩

/-- **Push-offs of isotopic framed links are isotopic.**  For every small step `ε > 0` the links
of push-offs of two isotopic framed links at the same levels are isotopic. -/
theorem IsotopicB.exists_pos_isotopic_pushoffFamily {K K' : FramedLink F n} (h : K.IsotopicB K')
    (own : Fin M → Fin n) (num : Fin M → ℕ)
    (hinj : ∀ a b, own a = own b → num a = num b → a = b) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ C C' : Link 𝓘(ℝ, F) F M,
      (∀ a t, C a t = K.toFun (own a) t + (ε * ((num a : ℝ) + 1)) • K.framing (own a) t) →
      (∀ a t, C' a t = K'.toFun (own a) t + (ε * ((num a : ℝ) + 1)) • K'.framing (own a) t) →
      C.IsotopicB C' := by
  obtain ⟨G, hG1, hG2, rfl, rfl⟩ := h
  have hc : ∀ i, ContDiff ℝ 1 fun p : ℝ × ℝ => (G p.1).toFun i p.2 := fun i =>
    (hG1 i).of_le (by exact_mod_cast le_top)
  have hv : ∀ i, ContDiff ℝ 1 fun p : ℝ × ℝ => (G p.1).framing i p.2 := fun i =>
    (hG2 i).of_le (by exact_mod_cast le_top)
  obtain ⟨ε₁, hε₁, hband⟩ := NormalBand.exists_pos_band_family
    (c := fun u i => (G u).toFun i) (v := fun u i => (G u).framing i) Real.two_pi_pos hc hv
    (fun u i => (G u).toLink.periodic i) (fun u i => (G u).periodic_framing i)
    (fun u _ i j s t h => (G u).toLink.injective h)
    (fun u _ i t => (LinearIndependent.pair_iff' ((G u).toLink.deriv_ne_zero i t)).2
      fun a h => (G u).not_tangent i t a h.symm)
  have hN : ∀ a, num a < Finset.univ.sup num + 1 := fun a =>
    Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a))
  refine ⟨ε₁ / ((Finset.univ.sup num + 1 : ℕ) + 1), by positivity,
    fun ε hε hle C C' hC hC' => ?_⟩
  have hlev : ∀ a, |ε * ((num a : ℝ) + 1)| ≤ ε₁ := fun a => abs_step_mul_num_le hε hle (hN a)
  refine Link.isotopic_of_curveFamily C C'
    (fun u a t => (G u).toFun (own a) t + (ε * ((num a : ℝ) + 1)) • (G u).framing (own a) t)
    (fun a => (hG1 _).add ((hG2 _).const_smul _)) ?_ ?_ ?_ (fun a t => (hC a t).symm)
    (fun a t => (hC' a t).symm)
  · intro u _ a t
    show (G u).toFun (own a) (t + 2 * Real.pi) + _ • (G u).framing (own a) (t + 2 * Real.pi) = _
    rw [(G u).toLink.periodic _ t, (G u).periodic_framing _ t]
  · intro u hu a t
    rw [deriv_add_const_smul_field ((G u).toLink.contDiff _) ((G u).contDiff_framing _)]
    simpa using ((hband u hu).2 (own a) t _ (hlev a)).ne_zero 0
  · intro u hu a b s t h
    obtain ⟨hi, hl, hk⟩ := (hband u hu).1 _ _ s t _ _ (hlev a) (hlev b) h
    exact ⟨hinj a b hi (eq_of_step_mul_num_eq hε.ne' hl), hk⟩

end FramedLink

end Knot
