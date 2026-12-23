/-
The value of a family of bands of three-space and its invariance.
-/
import Canon.Lemmas.Homfly.PlaneValue.Basic
import Canon.Lemmas.Homfly.PlaneValue.SplitCircle
import Canon.Lemmas.Homfly.SpaceValue.Band
import Canon.Lemmas.Homfly.Writhe.Chart
import Canon.Lemmas.Homfly.Writhe.Circle
import Canon.Lemmas.Homfly.FramedSkein.AnnulusDegree
import Canon.Lemmas.Homfly.FramedSkein.LinkingFunctional
import Canon.Lemmas.Skein.CoreLink
import Canon.Lemmas.Skein.TwistLinking

/-!
# The value of a family of bands

The value of a family of bands of three-space is `v⁻¹` to the power of the writhe of the cores
times the HOMFLY value of their link.  It is kept by renumbering, by exchanging edges, by slides
and by isotopies, a twist of the framing multiplies it by `v⁻¹` and a flat circle in a cube beside
the bands by `(v⁻¹ - v) / z`.

## Main definitions

* `Homfly.SpaceValue.value v hz b hb`: the value.

## Main results

* `Homfly.SpaceValue.value_eq_of_isotopic`, `Homfly.SpaceValue.value_update`,
  `Homfly.SpaceValue.mul_value_snoc`: the invariance and the two relations.
-/

noncomputable section

namespace Homfly

open Set Function Filter Skein
open scoped ContDiff Manifold Topology Real

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

namespace SpaceValue

variable {n n' : ℕ} {b : Fin n → ℝ × ℝ → R3}

/-- Bands with some of them run backwards or with edges exchanged form a family of bands. -/
theorem isBandFamily_flip (hb : IsBandFamily 𝓘(ℝ, R3) b) {σ τ : Fin n → ℝ}
    (hσ : ∀ i, |σ i| = 1) (hτ : ∀ i, |τ i| = 1) :
    IsBandFamily 𝓘(ℝ, R3) fun i p => b i (σ i * p.1, τ i * p.2) := by
  have hb0 := isBandFamily_iff_fderiv.1 hb
  refine isBandFamily_iff_fderiv.2 ⟨fun i => (hb0.1 i).comp
    ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)),
    fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' h => ?_⟩
  · have hper := fun k : ℤ => apply_add_int_of_periodic (hb0.2.1 i) k (σ i * s) (τ i * t)
    rcases (abs_eq zero_le_one).1 (hσ i) with h | h
    · simpa [h] using hper 1
    · simpa [h, mul_add, add_comm] using hper (-1)
  · set A : ℝ × ℝ →L[ℝ] ℝ × ℝ := (σ i • ContinuousLinearMap.id ℝ ℝ).prodMap
      (τ i • ContinuousLinearMap.id ℝ ℝ) with hA
    have hAeq : (fun p : ℝ × ℝ => b i (σ i * p.1, τ i * p.2)) = b i ∘ A := by
      funext p; simp [hA, Prod.map]
    have hd := (((hb0.1 i).differentiable (by simp)) (σ i * s, τ i * t)).hasFDerivAt
    have hAp : A (s, t) = (σ i * s, τ i * t) := by simp [hA]
    rw [hAeq, fderiv_comp (s, t) ((hb0.1 i).differentiable (by simp) _) A.differentiableAt,
      A.fderiv, hAp, ContinuousLinearMap.coe_comp]
    refine (hb0.2.2.1 i _ _ (by rwa [abs_mul, hτ, one_mul])).comp fun x y hxy => ?_
    have hσ0 : σ i ≠ 0 := fun h => by simpa [h] using hσ i
    have hτ0 : τ i ≠ 0 := fun h => by simpa [h] using hτ i
    simpa [hA, Prod.ext_iff, hσ0, hτ0] using hxy
  · obtain ⟨hij, htt, k, hk⟩ := hb0.2.2.2 i j _ _ _ _
      (by rwa [abs_mul, hτ, one_mul]) (by rwa [abs_mul, hτ, one_mul]) h
    subst hij
    refine ⟨rfl, mul_left_cancel₀ (fun h => by simpa [h] using hτ i) htt, ?_⟩
    rcases (abs_eq zero_le_one).1 (hσ i) with h1 | h1 <;> rw [h1] at hk
    · exact ⟨k, by linarith⟩
    · exact ⟨-k, by push_cast; linarith⟩

variable {R : Type*} [CommRing R] (v : Rˣ) {z : R} (hz : IsUnit z)

/-- The value of a family of bands. -/
def value (b : Fin n → ℝ × ℝ → R3) (hb : IsBandFamily 𝓘(ℝ, R3) b) : R :=
  ((v⁻¹ ^ Writhe.writhe (core b) (side b) : Rˣ) : R) * linkValue v hz (isFramed_band hb).link

/-- The value only depends on the total linking integral and on the value of the link. -/
theorem value_congr {b' : Fin n' → ℝ × ℝ → R3} (hb : IsBandFamily 𝓘(ℝ, R3) b)
    (hb' : IsBandFamily 𝓘(ℝ, R3) b') (h : totalLinkingIntegral b = totalLinkingIntegral b')
    (hl : linkValue v hz (isFramed_band hb).link = linkValue v hz (isFramed_band hb').link) :
    value v hz b hb = value v hz b' hb' := by
  rw [totalLinkingIntegral_eq_writhe hb, totalLinkingIntegral_eq_writhe hb'] at h
  rw [value, value, hl, show Writhe.writhe (core b) (side b) = Writhe.writhe (core b') (side b') by
    exact_mod_cast mul_left_cancel₀ (by positivity) h]

/-- The link of the cores is the link of the framed link of the bands. -/
theorem link_eq_ofBands (hb : IsBandFamily 𝓘(ℝ, R3) b) :
    (isFramed_band hb).link = (Knot.FramedLink.ofBands b hb).toLink :=
  Knot.Link.ext fun _ _ => rfl

/-- Renumbering and exchanging edges keep the value. -/
theorem value_reindex_flip {b' : Fin n' → ℝ × ℝ → R3} (hb' : IsBandFamily 𝓘(ℝ, R3) b')
    (σ : Fin n ≃ Fin n') {e : Fin n → ℝ} (he : ∀ i, |e i| = 1)
    (hb : IsBandFamily 𝓘(ℝ, R3) fun i (p : ℝ × ℝ) => b' (σ i) (p.1, e i * p.2)) :
    value v hz _ hb = value v hz b' hb' := by
  refine value_congr v hz hb hb' (totalLinkingIntegral_reindex_flip hb' σ he) ?_
  obtain ⟨hn, hq⟩ := (isFramed_band hb).exists_equivalent_link (isFramed_band hb') (fun i t =>
    ⟨σ i, t, by simp [core], 1, one_pos, by
      rw [one_smul]
      congr 1
      funext s
      simp [core]⟩) fun j s => ⟨σ.symm j, s, by simp [core]⟩
  exact linkValue_eq_of_equivalent v hz hn hq

/-- Isotopic framed oriented links have one value. -/
theorem value_eq_of_isotopic {L L' : OrientedFramedLink 𝓘(ℝ, R3) R3} (h : L.Isotopic L') :
    value v hz L.2.1 L.2.2 = value v hz L'.2.1 L'.2.2 := by
  induction h with
  | rel L L' h =>
    obtain ⟨F, σ, e, hF, hfam, he, h0, h1⟩ := h
    have h1' : F 1 = fun i (p : ℝ × ℝ) => L'.2.1 (σ i) (p.1, e i * p.2) :=
      funext fun i => funext fun p => h1 i p.1 p.2
    have hb1 := hfam 1 (by simp)
    have hcast : ∀ {m} {c c' : Fin m → ℝ × ℝ → R3} (hc : IsBandFamily 𝓘(ℝ, R3) c)
        (hc' : IsBandFamily 𝓘(ℝ, R3) c'), c = c' → value v hz c hc = value v hz c' hc' := by
      rintro m c c' hc hc' rfl
      rfl
    refine (hcast L.2.2 (hfam 0 (by simp)) h0.symm).trans (Eq.trans (value_congr v hz _ hb1
      (totalLinkingIntegral_eq_of_family hF hfam) (linkValue_eq_of_equivalent v hz rfl ?_)) ?_)
    · have := (isotopic_ofBands_of_family F hF hfam).equivalent
      rwa [← link_eq_ofBands, ← link_eq_ofBands] at this
    · exact (hcast hb1 (h1' ▸ hb1) h1').trans (value_reindex_flip v hz L'.2.2 σ he _)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A slide carries bands to bands. -/
theorem isBandFamily_slide (hb : IsBandFamily 𝓘(ℝ, R3) b) {J : R3 → R3}
    (hJ : BallStandard.IsSlide J) : IsBandFamily 𝓘(ℝ, R3) fun i p => J (b i p) := by
  have hb0 := isBandFamily_iff_fderiv.1 hb
  refine isBandFamily_iff_fderiv.2 ⟨fun i => hJ.1.comp (hb0.1 i),
    fun i s t => congrArg J (hb0.2.1 i s t), fun i s t ht => ?_,
    fun i j s t s' t' ht ht' h => hb0.2.2.2 i j s t s' t' ht ht' (hJ.2.1 h)⟩
  rw [show (fun p => J (b i p)) = J ∘ b i from rfl,
    fderiv_comp (s, t) (hJ.1.differentiable (by simp) _) ((hb0.1 i).differentiable (by simp) _)]
  exact (fderiv_injective_of_isSlide hJ _).comp (hb0.2.2.1 i s t ht)

/-- A slide keeps the value. -/
theorem value_slide (hb : IsBandFamily 𝓘(ℝ, R3) b) {J : R3 → R3}
    (hJ : BallStandard.IsSlide J) :
    value v hz _ (isBandFamily_slide hb hJ) = value v hz b hb := by
  have hside : side (fun i p => J (b i p)) =
      fun i t => fderiv ℝ J (core b i t) (side b i t) := funext fun i => funext fun t => by
    show fderiv ℝ (J ∘ b i) (t, 0) (0, 1) = _
    rw [fderiv_comp (t, 0) (hJ.1.differentiable (by simp) _)
      ((hb.contDiff i).differentiable (by simp) _)]
    rfl
  have hl : linkValue v hz (isFramed_band hb).link =
      linkValue v hz (isFramed_band (isBandFamily_slide hb hJ)).link :=
    linkValue_eq_of_equivalent v hz rfl (hJ.2.2.2.2 _ _ _ fun _ _ => rfl).equivalent
  have hw : Writhe.writhe (core fun i p => J (b i p)) (side fun i p => J (b i p)) =
      Writhe.writhe (core b) (side b) := by
    rw [hside]
    exact Writhe.writhe_slide (isFramed_band hb) hJ
  rw [value, value, hl, hw]

/-- **A positive twist multiplies the value by `v⁻¹`.** -/
theorem value_update (hb : IsBandFamily 𝓘(ℝ, R3) b) {k : Fin n} {c : ℝ × ℝ → R3}
    (hc : IsBandFamily 𝓘(ℝ, R3) (Function.update b k c))
    (h : IsFramingTwistAt (Manifold.Orientation.euclidean 3) b k c) :
    value v hz _ hc = (↑v⁻¹ : R) * value v hz b hb := by
  have hT := totalLinkingIntegral_update_of_isFramingTwistAt h
  rw [totalLinkingIntegral_eq_writhe hb, totalLinkingIntegral_eq_writhe hc] at hT
  have hw : Writhe.writhe (core (Function.update b k c)) (side (Function.update b k c)) =
      1 + Writhe.writhe (core b) (side b) := by
    have h1 : (4 * Real.pi) * (Writhe.writhe (core (Function.update b k c))
        (side (Function.update b k c)) : ℝ) =
        (4 * Real.pi) * ((1 + Writhe.writhe (core b) (side b) : ℤ) : ℝ) := by
      rw [hT]; push_cast; ring
    exact_mod_cast mul_left_cancel₀ (by positivity) h1
  obtain ⟨ρ, hρ, hρc⟩ := h.2.2.1
  have hk : ∀ s, core (Function.update b k c) k s = core b k (ρ s) := fun s => by
    simp [core, hρc]
  obtain ⟨hn, hq⟩ := (isFramed_band hc).exists_equivalent_link (isFramed_band hb) (fun i t => by
    rcases eq_or_ne i k with rfl | hik
    · exact ⟨i, ρ t, hk t, (isFramed_band hc).exists_pos_smul_deriv (isFramed_band hb) one_pos
        (hρ.strictMonoOn _) fun u _ => (hk u).symm⟩
    · have hi : core (Function.update b k c) i = core b i := funext fun s => by
        simp [core, Function.update_of_ne hik]
      exact ⟨i, t, by rw [hi], 1, one_pos, by rw [hi, one_smul]⟩) fun j s => by
    rcases eq_or_ne j k with rfl | hjk
    · obtain ⟨θ, hθ, hθ1, hθc⟩ := hb.exists_core_reparam hc hρ hρc
      have hsurj : Surjective θ := by
        have hZ : ∀ m : ℤ, θ m = θ 0 + m := by
          intro m
          induction m using Int.induction_on with
          | zero => simp
          | succ m ih => push_cast at *; rw [hθ1, ih]; ring
          | pred m ih =>
            have := hθ1 ((-(m : ℤ) - 1 : ℤ) : ℝ)
            push_cast at *
            rw [show -(m : ℝ) - 1 + 1 = -(m : ℝ) by ring, ih] at this
            linarith
        intro y
        obtain ⟨x, -, hx⟩ := intermediate_value_Icc (f := θ)
          (show ((⌊y - θ 0⌋ : ℤ) : ℝ) ≤ ((⌊y - θ 0⌋ + 1 : ℤ) : ℝ) by push_cast; linarith)
          hθ.continuousOn (show y ∈ Icc (θ _) (θ _) by
            rw [hZ, hZ]; push_cast
            constructor <;> linarith [Int.floor_le (y - θ 0), Int.lt_floor_add_one (y - θ 0)])
        exact ⟨x, hx⟩
      obtain ⟨t, rfl⟩ := hsurj s
      exact ⟨j, t, by simp [core, hθc]⟩
    · exact ⟨j, s, by simp [core, Function.update_of_ne hjk]⟩
  rw [value, value, hw, linkValue_eq_of_equivalent v hz hn hq, zpow_add, zpow_one, Units.val_mul,
    mul_assoc]

/-- Framed curves that miss the cube, with a horizontal circle about the axis in it framed by a
combination of the radial and the vertical field, are framed. -/
theorem isFramed_snoc {c w : Fin n → ℝ → R3} (h : Writhe.IsFramed c w)
    (hout : ∀ i t, c i t ∉ standardBall) {r α β : ℝ} (hr : 0 < r) (hr3 : r ≤ 3)
    (hαβ : α ≠ 0 ∨ β ≠ 0) :
    Writhe.IsFramed (Fin.snoc c fun t => r • Writhe.circleCurve t)
      (Fin.snoc w fun t => α • Writhe.circleCurve t + β • vertical) := by
  have hO : ContDiff ℝ ∞ Writhe.circleCurve :=
    (Knot.unknot.contDiff 0).comp (contDiff_const.mul contDiff_id)
  have hp : Periodic Writhe.circleCurve 1 := fun u => by simp [Writhe.circleCurve_eq, mul_add]
  have hmem : ∀ u, r • Writhe.circleCurve u ∈ standardBall := fun u k => by
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr, Writhe.circleCurve_eq]
    fin_cases k <;>
      simp <;> nlinarith [Real.abs_cos_le_one (2 * π * u), Real.abs_sin_le_one (2 * π * u),
        abs_nonneg (Real.cos (2 * π * u)), abs_nonneg (Real.sin (2 * π * u))]
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j s t e => ?_, fun i t => ?_⟩
  · induction i using Fin.lastCases <;>
      simp [hO.const_smul r, h.contDiff]
  · induction i using Fin.lastCases <;>
      simp [(hO.const_smul α).add contDiff_const, h.contDiff_field]
  · induction i using Fin.lastCases
    · intro u
      simp [hp u]
    · simpa using h.periodic _
  · induction i using Fin.lastCases
    · intro u
      simp [hp u]
    · simpa using h.periodic_field _
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last] at e
        obtain ⟨-, k, hk⟩ := Knot.unknot.injective (smul_right_injective R3 hr.ne' e)
        exact ⟨rfl, k, mul_left_cancel₀ (Real.two_pi_pos.ne') (by linarith)⟩
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at e
        exact absurd (e ▸ hmem s) (hout j t)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at e
        exact absurd (e ▸ hmem t) (hout i s)
      | cast j =>
        simp only [Fin.snoc_castSucc] at e
        obtain ⟨rfl, hk⟩ := h.inj i j s t e
        exact ⟨rfl, hk⟩
  · induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      rw [show deriv (fun t => r • Writhe.circleCurve t) t = r • deriv Writhe.circleCurve t from
        ((hO.differentiable (by simp) t).hasDerivAt.const_smul r).deriv, Writhe.deriv_circleCurve,
        show deriv (Knot.unknot 0) (2 * π * t) = _ from (Knot.hasDerivAt_unknotCurve _).deriv,
        Writhe.circleCurve_eq, LinearIndependent.pair_iff]
      intro a b hab
      have h0 := congrArg (fun p : R3 => p 0) hab
      have h1 := congrArg (fun p : R3 => p 1) hab
      have h2 := congrArg (fun p : R3 => p 2) hab
      simp [vertical] at h0 h1 h2
      have hsc := Real.sin_sq_add_cos_sq (2 * π * t)
      have hrπ : r * (2 * π) ≠ 0 := by positivity
      have e1 : a * (r * (2 * π)) = 0 := by
        linear_combination (-Real.sin (2 * π * t)) * h0 + Real.cos (2 * π * t) * h1 -
          a * (r * (2 * π)) * hsc
      have e2 : b * α = 0 := by
        linear_combination Real.cos (2 * π * t) * h0 + Real.sin (2 * π * t) * h1 - b * α * hsc
      refine ⟨(mul_eq_zero.1 e1).resolve_right hrπ, ?_⟩
      rcases hαβ with hα | hβ
      · exact (mul_eq_zero.1 e2).resolve_right hα
      · exact h2.resolve_right hβ
    | cast i => simpa using h.indep i t

/-- **A flat circle in the standard cube beside the bands.** -/
theorem mul_value_snoc (hb : IsBandFamily 𝓘(ℝ, R3) b) (hout : ∀ i t, core b i t ∉ standardBall)
    {b' : Fin (n + 1) → ℝ × ℝ → R3} (hb' : IsBandFamily 𝓘(ℝ, R3) b')
    (hc : ∀ i t, core b' i.castSucc t = core b i t ∧ side b' i.castSucc t = side b i t)
    {r α : ℝ} (hr : 0 < r) (hr3 : r ≤ 3) (hα : 0 < α)
    (hlast : ∀ t, core b' (Fin.last n) t = r • Writhe.circleCurve t ∧
      side b' (Fin.last n) t = α • Writhe.circleCurve t) :
    z * value v hz b' hb' = ((↑v⁻¹ : R) - v) * value v hz b hb := by
  have hf := isFramed_band hb
  set C : ℝ → Fin (n + 1) → ℝ → R3 := fun u =>
    Fin.snoc (core b) fun t => ((1 - u) * r + u) • Writhe.circleCurve t with hC
  set V : ℝ → Fin (n + 1) → ℝ → R3 := fun u =>
    Fin.snoc (side b) fun t => ((1 - u) * α) • Writhe.circleCurve t + u • vertical with hV
  have hO : ContDiff ℝ ∞ Writhe.circleCurve :=
    (Knot.unknot.contDiff 0).comp (contDiff_const.mul contDiff_id)
  have hfr : ∀ u ∈ Icc (0 : ℝ) 1, Writhe.IsFramed (C u) (V u) := fun u hu =>
    isFramed_snoc hf hout (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1, hu.2])
      (by rcases eq_or_lt_of_le hu.1 with h | h
          · exact Or.inl (by rw [← h]; linarith)
          · exact Or.inr h.ne')
  have hCs : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => C p.1 i p.2 := fun i => by
    induction i using Fin.lastCases with
    | last =>
      simp only [hC, Fin.snoc_last]
      exact (((contDiff_const.sub contDiff_fst).mul contDiff_const).add contDiff_fst).smul
        (hO.comp contDiff_snd)
    | cast i => simpa [hC, Function.comp_def] using (hf.contDiff i).comp contDiff_snd
  have hVs : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => V p.1 i p.2 := fun i => by
    induction i using Fin.lastCases with
    | last =>
      simp only [hV, Fin.snoc_last]
      exact (((contDiff_const.sub contDiff_fst).mul contDiff_const).smul
        (hO.comp contDiff_snd)).add (contDiff_fst.smul contDiff_const)
    | cast i => simpa [hV, Function.comp_def] using (hf.contDiff_field i).comp contDiff_snd
  have e0 : C 0 = core b' ∧ V 0 = side b' := by
    constructor <;> funext i t <;> induction i using Fin.lastCases <;>
      simp [hC, hV, hc, hlast]
  have e1 : C 1 = Fin.snoc (core b) Writhe.circleCurve ∧
      V 1 = Fin.snoc (side b) fun _ => vertical := by
    constructor <;> funext i t <;> induction i using Fin.lastCases <;> simp [hC, hV]
  have hw : Writhe.writhe (core b') (side b') = Writhe.writhe (core b) (side b) := by
    rw [← e0.1, ← e0.2, Writhe.writhe_eq_of_family hCs hVs hfr, e1.1, e1.2,
      Writhe.writhe_snoc_circle hf hout]
  have h1 := hfr 1 (by simp)
  have hiso : (isFramed_band hb').link.IsotopicB h1.link := by
    refine Knot.Link.isotopic_of_curveFamily _ _ (fun u i t => C u i (t / (2 * π)))
      (fun i => (hCs i).comp
        (f := fun p : ℝ × ℝ => (p.1, p.2 / (2 * π)))
            (contDiff_fst.prodMk (contDiff_snd.div_const _)))
      (fun u hu i => (hfr u hu).link.periodic i)
      (fun u hu i t => (hfr u hu).link.deriv_ne_zero i t)
      (fun u hu i j s t h => (hfr u hu).link.injective h) (fun i t => ?_) fun i t => rfl
    show C 0 i _ = core b' i _
    rw [e0.1]
  have hl := linkValue_insert_circle v hz hf.link h1.link (fun i t => ?_) (fun t => ?_)
    fun i t => hout i _
  · rw [value, value, hw, linkValue_eq_of_equivalent v hz rfl hiso.equivalent]
    linear_combination ((v⁻¹ ^ Writhe.writhe (core b) (side b) : Rˣ) : R) * hl
  · rw [h1.link_apply, hf.link_apply, e1.1, Fin.snoc_castSucc]
  · rw [h1.link_apply, e1.1, Fin.snoc_last, Writhe.circleCurve,
      mul_div_cancel₀ t Real.two_pi_pos.ne']

end SpaceValue

end Homfly
