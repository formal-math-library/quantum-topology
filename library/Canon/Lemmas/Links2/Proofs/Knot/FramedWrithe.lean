import Canon.Lemmas.Homfly.Writhe.Basic
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.Knot.GaussFormula
import Canon.Lemmas.Knot.LinkingJump
import Canon.Published2.FramedLinkWrithe.Basic

/-!
# The writhe of a framed link

The proofs define the writhe of disjoint closed curves of period `1` with nowhere tangent fields.
Such families are the framed links in `ℝ³` with the parameter divided by `2π`, and their writhe is
the official one.

## Main results

* `Published2.Links.FramedWrithe.isFramed_iff`: such families are the framed links.
* `Published2.Links.FramedWrithe.sideCurve_eq`: the curves pushed along the fields.
* `Published2.Links.FramedWrithe.bandLinking_eq`: the sum of the Gauss linking integrals of the
  pushed curves is `4π` times the linking number of two push-offs of the link.
* `Published2.Links.FramedWrithe.writhe_eq`: the two writhes agree.
-/

noncomputable section

namespace Published2.Links.FramedWrithe

open Filter Function Homfly.Writhe Set
open scoped ContDiff Real Topology

variable {m n : ℕ}

/-- The curves `γᵢ` run with `2π` times the speed. -/
def quick (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  γ i (2 * π * t)

variable (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n)

/-- The components of a framed link, run with period `1`, are framed by its field. -/
theorem isFramed : IsFramed (quick L.toFun) (quick L.framing) := by
  have hp : (2 * π) ≠ 0 := by positivity
  have hper : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 3)}, Periodic f (2 * π) →
      Periodic (fun t => f (2 * π * t)) 1 := fun {f} hf t => by
    simpa [mul_add] using hf (2 * π * t)
  refine ⟨fun i => (L.contDiff i).comp (contDiff_const.mul contDiff_id),
    fun i => (L.contDiff_framing i).comp (contDiff_const.mul contDiff_id),
    fun i => hper (L.periodic i), fun i => hper (L.periodic_framing i), fun i j s t h => ?_,
    fun i t => ?_⟩
  · obtain ⟨hij, k, hk⟩ := L.injective' i j _ _ h
    exact ⟨hij, k, mul_left_cancel₀ hp (by linarith)⟩
  · have hd : deriv (quick L.toFun i) t = (2 * π) • deriv (L.toFun i) (2 * π * t) :=
      deriv_comp_mul_left (2 * π) (L.toFun i) t
    rw [hd, LinearIndependent.pair_iff' (smul_ne_zero hp (L.deriv_ne_zero i _))]
    exact fun a h => L.not_tangent i (2 * π * t) (a * (2 * π)) (h.symm.trans (smul_smul _ _ _))

/-- Disjoint closed curves of period `1` with nowhere tangent fields are the components and the
field of exactly one framed link, run with `2π` times the speed. -/
theorem isFramed_iff {c v : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsFramed c v ↔ ∃! L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n,
      quick L.toFun = c ∧ quick L.framing = v := by
  have hp : (2 * π) ≠ 0 := by positivity
  have hslow : ∀ {f g : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}, quick f = g → ∀ i t,
      f i t = g i ((2 * π)⁻¹ * t) := by
    rintro f _ rfl i t
    exact congrArg (f i) (mul_inv_cancel_left₀ hp t).symm
  refine ⟨fun h => ?_, fun ⟨L, hL, _⟩ => hL.1 ▸ hL.2 ▸ isFramed L⟩
  have hper : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 3)}, Periodic f 1 →
      Periodic (fun t => f ((2 * π)⁻¹ * t)) (2 * π) := fun {f} hf t => by
    simp only [mul_add, inv_mul_cancel₀ hp, hf _]
  have hd : ∀ i t, deriv (fun t => c i ((2 * π)⁻¹ * t)) t =
      (2 * π)⁻¹ • deriv (c i) ((2 * π)⁻¹ * t) := fun i t => deriv_comp_mul_left _ (c i) t
  have hc : ∀ i t, deriv (c i) t ≠ 0 := fun i t => (h.indep i t).ne_zero 0
  refine ⟨.ofContDiff (fun i t => c i ((2 * π)⁻¹ * t)) (fun i t => v i ((2 * π)⁻¹ * t))
    (fun i => (h.contDiff i).comp (contDiff_const.mul contDiff_id)) (fun i => hper (h.periodic i))
    (fun i t => ?_) (fun i j s t e => ?_)
    (fun i => (h.contDiff_field i).comp (contDiff_const.mul contDiff_id))
    (fun i => hper (h.periodic_field i)) (fun i t a e => ?_), ⟨?_, ?_⟩, fun L' hL' => ?_⟩
  · rw [hd]
    exact smul_ne_zero (inv_ne_zero hp) (hc i _)
  · obtain ⟨hij, k, hk⟩ := h.inj i j _ _ e
    refine ⟨hij, k, ?_⟩
    rw [← hk]
    field_simp
  · rw [hd, smul_smul] at e
    exact (LinearIndependent.pair_iff' (hc i _)).1 (h.indep i _) _ e.symm
  · exact funext fun i => funext fun t => congrArg (c i) (inv_mul_cancel_left₀ hp t)
  · exact funext fun i => funext fun t => congrArg (v i) (inv_mul_cancel_left₀ hp t)
  · exact Knot.FramedLink.ext' (hslow hL'.1) (hslow hL'.2)

/-- The curves pushed along the fields are the push-offs of the framed link. -/
theorem sideCurve_eq (a : ℝ) (i : Fin n) (t : ℝ) :
    sideCurve (quick L.toFun) (quick L.framing) a i t =
      Knot.coords3 (quick (FramedLinkWrithe.pushOff L a) i t) :=
  rfl

/-- The sum of the Gauss linking integrals of all components of two disjoint links is `4π` times
their linking number. -/
theorem sum_linkingIntegral_eq {A : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}
    {B : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (hA : ∀ i, ContDiff ℝ 1 (A i))
    (hB : ∀ j, ContDiff ℝ 1 (B j)) (pA : ∀ i, Periodic (A i) (2 * π))
    (pB : ∀ j, Periodic (B j) (2 * π)) (hne : ∀ i j s t, A i s ≠ B j t) :
    ∑ i, ∑ j, Knot.linkingIntegral (A i) (B j) =
      4 * π * FramedLinkWrithe.linkingNumber A B := by
  simp only [FramedLinkWrithe.linkingNumber, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨k, hk⟩ := Knot.exists_int_linkingIntegral (hA i) (hB j) (pA i) (pB j) (hne i j)
  rw [Knot.lk, Knot.integral_det_eq_linkingIntegral, hk, mul_div_cancel_left₀ _ (by positivity),
    round_intCast]

/-- The sum of the Gauss linking integrals of the curves pushed along the fields is that of the
push-offs of the framed link. -/
theorem bandLinking_eq_sum (ε : ℝ) :
    bandLinking (quick L.toFun) (quick L.framing) ε = ∑ i, ∑ j, Knot.linkingIntegral
      (FramedLinkWrithe.pushOff L (-ε) i) (FramedLinkWrithe.pushOff L ε j) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Knot.linkingIntegral,
    ← GaussLinking.gaussLinking_comp_mul_left Real.two_pi_pos.ne' (2 * π),
    div_self Real.two_pi_pos.ne']
  rfl

/-- The push-offs are smooth. -/
theorem contDiff_pushOff (a : ℝ) (i : Fin n) : ContDiff ℝ ∞ (FramedLinkWrithe.pushOff L a i) :=
  (L.contDiff i).add ((L.contDiff_framing i).const_smul a)

/-- The push-offs are closed curves. -/
theorem periodic_pushOff (a : ℝ) (i : Fin n) :
    Periodic (FramedLinkWrithe.pushOff L a i) (2 * π) := fun t =>
  congrArg₂ (fun x y => x + a • y) (L.periodic i t) (L.periodic_framing i t)

/-- Push-offs by different small amounts are disjoint. -/
theorem exists_pos_pushOff_ne : ∃ ε₀ > 0, ∀ a b, |a| ≤ ε₀ → |b| ≤ ε₀ → a ≠ b → ∀ i j s t,
    FramedLinkWrithe.pushOff L a i s ≠ FramedLinkWrithe.pushOff L b j t := by
  obtain ⟨ε₀, hε₀, h⟩ := (isFramed L).exists_pos_sideCurve_ne
  refine ⟨ε₀, hε₀, fun a b ha hb hab i j s t e =>
    h a b ha hb hab i j ((2 * π)⁻¹ * s) ((2 * π)⁻¹ * t) ?_⟩
  rw [sideCurve_eq, sideCurve_eq, quick, quick, mul_inv_cancel_left₀ Real.two_pi_pos.ne',
    mul_inv_cancel_left₀ Real.two_pi_pos.ne', e]

/-- For small `ε > 0` the sum of the Gauss linking integrals of the curves pushed by `-ε` and by
`ε` along the fields is `4π` times the linking number of the push-offs of the framed link. -/
theorem bandLinking_eq : ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
    bandLinking (quick L.toFun) (quick L.framing) ε = 4 * π * FramedLinkWrithe.linkingNumber
      (FramedLinkWrithe.pushOff L (-ε)) (FramedLinkWrithe.pushOff L ε) := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_pos_pushOff_ne L
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  rw [bandLinking_eq_sum]
  exact sum_linkingIntegral_eq (fun i => (contDiff_pushOff L _ i).of_le (by norm_cast))
    (fun i => (contDiff_pushOff L _ i).of_le (by norm_cast)) (periodic_pushOff L _)
    (periodic_pushOff L _) (h _ _ (by rw [abs_neg, abs_of_pos hε.1]; exact hε.2)
      (by rw [abs_of_pos hε.1]; exact hε.2) (by linarith [hε.1]))

/-- The writhe of the components of a framed link with its field is the writhe of the link. -/
theorem writhe_eq : writhe (quick L.toFun) (quick L.framing) = FramedLinkWrithe.writhe L := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_pos_pushOff_ne L
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), writhe (quick L.toFun) (quick L.framing) =
      FramedLinkWrithe.linkingNumber L.toFun (FramedLinkWrithe.pushOff L ε) := by
    filter_upwards [(isFramed L).eventually_bandLinking, Ioc_mem_nhdsGT hε₀] with ε hε hmem
    have hε' : |ε| ≤ ε₀ := by rw [abs_of_pos hmem.1]; exact hmem.2
    have h0 : FramedLinkWrithe.pushOff L 0 = L.toFun :=
      funext fun i => funext fun t => by simp [FramedLinkWrithe.pushOff, Knot.FramedLink.pushoff]
    have hsum := sum_linkingIntegral_eq (fun i => (L.contDiff i).of_le (by norm_cast))
      (fun i => (contDiff_pushOff L ε i).of_le (by norm_cast)) L.periodic (periodic_pushOff L ε)
      (h0 ▸ h 0 ε (by simpa using hε₀.le) hε' hmem.1.ne)
    rw [bandLinking_eq_sum] at hε
    have he : ∀ i j, Knot.linkingIntegral (FramedLinkWrithe.pushOff L (-ε) i)
        (FramedLinkWrithe.pushOff L ε j) =
        Knot.linkingIntegral (L.toFun i) (FramedLinkWrithe.pushOff L ε j) := fun i j => by
      rw [← h0]
      refine Knot.linkingIntegral_eq_of_disjoint_on_uIcc
        (g₁ := fun u => FramedLinkWrithe.pushOff L u i)
        (g₂ := fun _ => FramedLinkWrithe.pushOff L ε j) ?_
        (((contDiff_pushOff L ε j).of_le (by norm_cast)).comp contDiff_snd)
        (fun u => periodic_pushOff L u i) (fun _ => periodic_pushOff L ε j) fun u hu => ?_
      · exact (((L.contDiff i).of_le (by norm_cast)).comp contDiff_snd).add
          (contDiff_fst.smul (((L.contDiff_framing i).of_le (by norm_cast)).comp contDiff_snd))
      · rw [uIcc_of_le (by linarith [hmem.1])] at hu
        exact h u ε (abs_le.2 ⟨by linarith [hu.1, hmem.2], by linarith [hu.2]⟩) hε'
          (by linarith [hu.2, hmem.1]) i j
    simp only [he] at hε
    have : 4 * π * (writhe (quick L.toFun) (quick L.framing) : ℝ) = 4 * π *
        (FramedLinkWrithe.linkingNumber L.toFun (FramedLinkWrithe.pushOff L ε) : ℝ) :=
      hε.symm.trans hsum
    exact_mod_cast mul_left_cancel₀ (by positivity) this
  exact (tendsto_const_nhds.congr' key).limUnder_eq.symm

end Published2.Links.FramedWrithe
