/-
The transfer linking number of two closed curves on a surface with edge.
-/
import Canon.Lemmas.Knot.CurlTranslate
import Canon.Lemmas.Knot.GaussFormula
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.GordonLitherland.NormalAlong

/-!
# The transfer linking number exists and is unique

For smooth closed curves `a`, `b` of a compact surface with edge, `lk (a, τ b)` is an integer:
if the normal comes back with the same sign the two push-offs are each run twice, and if it comes
back with the opposite sign they are one curve with the parameter shifted by half a period.

## Main results

* `Knot.exists_eventually_curveLinkingNumber_normal`: one push-off has a constant linking number.
* `Knot.exists_isTransferLinkingNumber`: existence.
* `Knot.IsTransferLinkingNumber.unique`: uniqueness.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Knot

variable {F C : Set (EuclideanSpace ℝ (Fin 3))} {a b ν : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The opposite of a normal field along a curve is one. -/
theorem IsTransferLinkingNumber.IsNormalAlong.neg
    (h : IsTransferLinkingNumber.IsNormalAlong F b ν) :
    IsTransferLinkingNumber.IsNormalAlong F b (-ν) :=
  ⟨h.1.neg, fun t => ⟨by simp [(h.2 t).1], fun w hw => by simp [(h.2 t).2 w hw]⟩⟩

/-- The linking number with a short push-off along a normal does not depend on its length. -/
theorem exists_eventually_curveLinkingNumber_normal (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (ha : ContDiff ℝ ∞ a) (hpa : Function.Periodic a (2 * Real.pi)) (haF : ∀ t, a t ∈ F)
    (hb : ContDiff ℝ ∞ b) (hpb : Function.Periodic b (2 * Real.pi)) (hbF : ∀ t, b t ∈ F)
    (hν : IsTransferLinkingNumber.IsNormalAlong F b ν) :
    ∃ (δ : ℝ) (k : ℤ), 0 < δ ∧ ∀ ε ∈ Ioo 0 δ,
      (∀ t u, a u ≠ b t + ε • ν t) ∧
        linkingIntegral a (fun t => b (2 * t) + ε • ν (2 * t)) = 4 * Real.pi * k := by
  obtain ⟨δ, hδ, hoff⟩ := exists_pos_forall_add_smul_normal_notMem hF hint hedge
  have hne : ∀ ε ∈ Ioo 0 δ, ∀ t u, a u ≠ b t + ε • ν t := fun ε hε t u h =>
    hoff (b t) (hbF t) (ν t) (hν.2 t) ε hε (h ▸ haF u)
  have hsm : ∀ ε : ℝ, ContDiff ℝ ∞ fun t => b (2 * t) + ε • ν (2 * t) := fun ε =>
    (hb.comp (contDiff_const.mul contDiff_id)).add
      ((hν.1.comp (contDiff_const.mul contDiff_id)).const_smul ε)
  have hper : ∀ ε : ℝ, Function.Periodic (fun t => b (2 * t) + ε • ν (2 * t)) (2 * Real.pi) :=
    fun ε t => by
    have e1 : b (2 * (t + 2 * Real.pi)) = b (2 * t) := by
      rw [mul_add, show (2 : ℝ) * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring, ← add_assoc,
        hpb, hpb]
    simp only [e1, show ν (2 * (t + 2 * Real.pi)) = ν (2 * t) from
      hν.periodic_double hint hedge hbF hpb t]
  have hhalf : δ / 2 ∈ Ioo (0 : ℝ) δ := ⟨by linarith, by linarith⟩
  obtain ⟨k, hk⟩ := exists_int_linkingIntegral (ha.of_le ENat.LEInfty.out)
    ((hsm (δ / 2)).of_le ENat.LEInfty.out) hpa (hper (δ / 2))
    fun s t => hne _ hhalf (2 * t) s
  refine ⟨δ, k, hδ, fun ε hε => ⟨hne ε hε, ?_⟩⟩
  have hmem : ∀ u : ℝ, ε + Real.smoothTransition u * (δ / 2 - ε) ∈ Ioo (0 : ℝ) δ := fun u => by
    have h1 := Real.smoothTransition.nonneg u
    have h2 := Real.smoothTransition.le_one u
    constructor <;> nlinarith [hε.1, hε.2]
  have key := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => a s)
    (g₂ := fun u t => b (2 * t) + (ε + Real.smoothTransition u * (δ / 2 - ε)) • ν (2 * t))
    ((ha.comp contDiff_snd).of_le ENat.LEInfty.out)
    (((hb.comp (contDiff_const.mul contDiff_snd)).add
      ((contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        contDiff_const)).smul (hν.1.comp (contDiff_const.mul contDiff_snd)))).of_le
          ENat.LEInfty.out)
    (fun _ => hpa) (fun u => hper _) (fun u s t => hne _ (hmem u) (2 * t) s) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, add_zero, one_mul,
    add_sub_cancel] at key
  rw [key, hk]

/-- Every two closed curves of a compact surface with edge have a transfer linking number. -/
theorem exists_isTransferLinkingNumber (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (ha : ContDiff ℝ ∞ a) (hpa : Function.Periodic a (2 * Real.pi)) (haF : ∀ t, a t ∈ F)
    (hb : ContDiff ℝ ∞ b) (hpb : Function.Periodic b (2 * Real.pi)) (hbF : ∀ t, b t ∈ F) :
    ∃ m, IsTransferLinkingNumber F a b m := by
  obtain ⟨ν, hν⟩ := exists_isNormalAlong hint hedge hb hbF
  obtain ⟨δ₁, k₁, hδ₁, h₁⟩ :=
    exists_eventually_curveLinkingNumber_normal hF hint hedge ha hpa haF hb hpb hbF hν
  obtain ⟨δ₂, k₂, hδ₂, h₂⟩ :=
    exists_eventually_curveLinkingNumber_normal hF hint hedge ha hpa haF hb hpb hbF hν.neg
  have hev : ∀ ε ∈ Ioo 0 (min δ₁ δ₂),
      curveLinkingNumber a (fun t => b (2 * t) + ε • ν (2 * t)) = k₁ ∧
        curveLinkingNumber a (fun t => b (2 * t) - ε • ν (2 * t)) = k₂ := fun ε hε => by
    simp only [mem_Ioo, lt_min_iff] at hε
    refine ⟨Link.curveLinkingNumber_eq_of_linkingIntegral_eq (h₁ ε ⟨hε.1, hε.2.1⟩).2,
      Link.curveLinkingNumber_eq_of_linkingIntegral_eq ?_⟩
    have := (h₂ ε ⟨hε.1, hε.2.2⟩).2
    simpa [sub_eq_add_neg] using this
  have heven : ∃ m, k₁ + k₂ = 2 * m := by
    set ε := min δ₁ δ₂ / 2 with hεdef
    have hε : ε ∈ Ioo 0 (min δ₁ δ₂) := ⟨by positivity, half_lt_self (lt_min hδ₁ hδ₂)⟩
    simp only [mem_Ioo, lt_min_iff] at hε
    obtain ⟨hne₁, hI₁⟩ := h₁ ε ⟨hε.1, hε.2.1⟩
    obtain ⟨hne₂, hI₂⟩ := h₂ ε ⟨hε.1, hε.2.2⟩
    have h' : IsTransferLinkingNumber.IsNormalAlong F b fun t => ν (t + 2 * Real.pi) :=
      ⟨hν.1.comp (contDiff_id.add contDiff_const), fun t => by
        simpa [hpb t] using hν.2 (t + 2 * Real.pi)⟩
    rcases hν.eq_or_eq_neg hint hedge hbF h' with h | h
    · -- both push-offs are closed after one period, so each is run twice
      have hc : ∀ μ : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ μ →
          Function.Periodic μ (2 * Real.pi) → (∀ t u, a u ≠ b t + ε • μ t) →
          ∃ j : ℤ, linkingIntegral a (fun t => b (2 * t) + ε • μ (2 * t)) =
            4 * Real.pi * ((2 * j : ℤ) : ℝ) := fun μ hμ hpμ hne => by
        have hc1 : ContDiff ℝ 1 fun t => b t + ε • μ t :=
          ((hb.add (hμ.const_smul ε))).of_le ENat.LEInfty.out
        have hc2 : Function.Periodic (fun t => b t + ε • μ t) (2 * Real.pi) := fun t => by
          simp only [hpb t, hpμ t]
        obtain ⟨j, hj⟩ := exists_int_linkingIntegral (ha.of_le ENat.LEInfty.out) hc1 hpa hc2
          fun s t => hne t s
        refine ⟨j, ?_⟩
        have := linkingIntegral_comp_int_mul_right (ha.of_le ENat.LEInfty.out) hc1 hc2
          (fun s t => hne t s) 2
        push_cast at this ⊢
        rw [this, hj]
        ring
      obtain ⟨j₁, hj₁⟩ := hc ν hν.1 (fun t => congrFun h t) hne₁
      obtain ⟨j₂, hj₂⟩ := hc (-ν) hν.1.neg (fun t => by simp [congrFun h t]) hne₂
      rw [hI₁] at hj₁
      rw [hI₂] at hj₂
      have e₁ : k₁ = 2 * j₁ := by
        exact_mod_cast mul_left_cancel₀ (by positivity : (4 * Real.pi) ≠ 0) hj₁
      have e₂ : k₂ = 2 * j₂ := by
        exact_mod_cast mul_left_cancel₀ (by positivity : (4 * Real.pi) ≠ 0) hj₂
      exact ⟨j₁ + j₂, by rw [e₁, e₂]; ring⟩
    · -- the two push-offs differ by half a period
      have e : (fun t => b (2 * t) + ε • (-ν) (2 * t)) =
          fun t => (fun t => b (2 * t) + ε • ν (2 * t)) (t + Real.pi) := by
        funext t
        have e2 : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
        simp only [e2, hpb (2 * t), congrFun h (2 * t)]
      have hper : Function.Periodic (fun t => b (2 * t) + ε • ν (2 * t)) (2 * Real.pi) :=
        fun t => by
        have e1 : b (2 * (t + 2 * Real.pi)) = b (2 * t) := by
          rw [mul_add, show (2 : ℝ) * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
            ← add_assoc, hpb, hpb]
        simp only [e1, show ν (2 * (t + 2 * Real.pi)) = ν (2 * t) from
          hν.periodic_double hint hedge hbF hpb t]
      have hshift := linkingIntegral_comp_add hpa hper 0 Real.pi
      simp only [add_zero] at hshift
      rw [e, hshift, hI₁] at hI₂
      have e' : k₁ = k₂ := by
        exact_mod_cast mul_left_cancel₀ (by positivity : (4 * Real.pi) ≠ 0) hI₂
      exact ⟨k₁, by rw [← e']; ring⟩
  obtain ⟨m, hm⟩ := heven
  refine ⟨m, ν, hν, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₁ hδ₂)] with ε hε
  rw [(hev ε hε).1, (hev ε hε).2, hm]

/-- The transfer linking number is unique. -/
theorem IsTransferLinkingNumber.unique (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) (hbF : ∀ t, b t ∈ F) {m m' : ℤ}
    (h : IsTransferLinkingNumber F a b m) (h' : IsTransferLinkingNumber F a b m') : m' = m := by
  obtain ⟨ν, hν, hm⟩ := h
  obtain ⟨ν', hν', hm'⟩ := h'
  obtain ⟨ε, h1, h2⟩ := (hm.and hm').exists
  rcases hν.eq_or_eq_neg hint hedge hbF hν' with rfl | rfl
  · omega
  · simp only [Pi.neg_apply, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg] at h2
    omega

end Knot
