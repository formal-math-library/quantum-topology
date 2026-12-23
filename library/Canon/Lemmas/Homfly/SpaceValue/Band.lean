/-
The cores of bands of three-space as framed curves.
-/
import Canon.Lemmas.Homfly.Writhe.EquivalentLink
import Canon.Lemmas.Homfly.Writhe.Normal
import Canon.Lemmas.Skein.Framing
import Canon.Lemmas.Skein.BandGerm

/-!
# The cores of bands as framed curves

A family of bands of three-space gives framed closed curves: the cores, with the derivatives
across the bands.  Their writhe is the total linking integral of the bands over `4π`.

## Main definitions

* `Homfly.SpaceValue.core b`, `Homfly.SpaceValue.side b`: the curves and the fields.

## Main results

* `Homfly.SpaceValue.isFramed_band`: they are framed curves.
* `Homfly.SpaceValue.totalLinkingIntegral_eq_writhe`: the writhe.
* `Homfly.Writhe.IsFramed.exists_pos_smul_deriv`: curves run along increasingly have the same
  direction.
-/

noncomputable section

namespace Homfly

open Set Function Filter Skein GaussLinking
open Knot (coords3 coords3_injective)
open scoped ContDiff Manifold Topology

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A curve that is run along increasingly near a parameter by another curve is, near it, a
continuous increasing reparametrisation of that curve, in the same direction. -/
theorem Writhe.IsFramed.exists_local_lift {n m : ℕ} {c N : Fin n → ℝ → R3}
    {c' N' : Fin m → ℝ → R3} (h : Writhe.IsFramed c N) (h' : Writhe.IsFramed c' N') {i : Fin n}
    {j : Fin m} {s ε : ℝ} (hε : 0 < ε) {ρ : ℝ → ℝ}
    (hρ : StrictMonoOn ρ (Ioo (s - ε) (s + ε)))
    (he : ∀ u ∈ Ioo (s - ε) (s + ε), c' j (ρ u) = c i u) :
    ∃ δ > 0, ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioo (s - δ) (s + δ)) ∧
      StrictMonoOn θ (Ioo (s - δ) (s + δ)) ∧ (∀ u ∈ Ioo (s - δ) (s + δ), c i u = c' j (θ u)) ∧
      ∃ p > (0 : ℝ), deriv (c i) s = p • deriv (c' j) (θ s) := by
  set w : ℝ → ℝ := fun u => s + ε / 2 * Real.sin u with hw
  have hwc : ContDiff ℝ ∞ w := contDiff_const.add (contDiff_const.mul Real.contDiff_sin)
  have hwmem : ∀ u, w u ∈ Ioo (s - ε) (s + ε) := fun u => by
    have := abs_le.1 (Real.abs_sin_le_one u)
    constructor <;> simp only [hw] <;> nlinarith
  have hw0 : w 0 = s := by simp [hw]
  have hwd : HasDerivAt w (ε / 2) 0 := by
    simpa [hw] using ((Real.hasDerivAt_sin 0).const_mul (ε / 2)).const_add s
  set γ : ℝ → R3 := fun u => c i (w u) with hγdef
  have hγ : ContDiff ℝ ∞ γ := (h.contDiff i).comp hwc
  obtain ⟨j', θ, hθ, hl⟩ := h'.exists_lift (γ := γ) hγ fun u =>
    ⟨j, ρ (w u), (he _ (hwmem u)).symm⟩
  obtain ⟨hj, -⟩ := h'.inj j' j (θ 0) (ρ (w 0)) ((hl 0).symm.trans (he _ (hwmem 0)).symm)
  subst hj
  have hint : ∀ u, ∃ k : ℤ, ρ (w u) = θ u + k := fun u => by
    obtain ⟨-, k, hk⟩ := h'.inj j' j' (ρ (w u)) (θ u) ((he _ (hwmem u)).trans (hl u))
    exact ⟨k, by linarith⟩
  have hγd : deriv γ 0 = (ε / 2) • deriv (c i) s := by
    refine HasDerivAt.deriv ?_
    have := (((h.contDiff i).differentiable (by simp)) (w 0)).hasDerivAt.scomp 0 hwd
    rw [hw0] at this
    exact this
  have heq := (h'.deriv_lift hθ hl 0).symm.trans hγd
  have hd0 : deriv θ 0 ≠ 0 := fun h0 => by
    rw [h0, zero_smul] at heq
    exact smul_ne_zero (half_pos hε).ne' (h.deriv_ne i s) heq.symm
  have hpos : 0 < deriv θ 0 := lt_of_le_of_ne (le_of_not_gt fun hneg => by
    have hev : ∀ᶠ u in 𝓝 (0 : ℝ), deriv θ u < 0 ∧ |u| < 1 :=
      (((hθ.continuous_deriv (by simp)).continuousAt.eventually_lt continuousAt_const hneg)).and
        (continuous_abs.continuousAt.eventually_lt continuousAt_const (by simp))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hin : ∀ u ∈ Icc (0 : ℝ) (δ / 2), deriv θ u < 0 ∧ |u| < 1 := fun u hu => hball (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; linarith [hu.2])
    have hanti : StrictAntiOn θ (Icc 0 (δ / 2)) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) hθ.continuous.continuousOn fun u hu =>
        (hin u (interior_subset hu)).1
    choose k hk using hint
    have hmono : StrictMonoOn k (Icc 0 (δ / 2)) := fun u hu v hv huv => by
      have hsin : Real.sin u < Real.sin v := by
        refine Real.strictMonoOn_sin ?_ ?_ huv <;> constructor <;>
          linarith [Real.pi_gt_three, abs_lt.1 (hin u hu).2, abs_lt.1 (hin v hv).2]
      have h1 := hρ (hwmem u) (hwmem v) (by simp only [hw]; nlinarith)
      rw [hk u, hk v] at h1
      exact_mod_cast show (k u : ℝ) < k v by linarith [hanti hu hv huv]
    have hcount : (Icc (0 : ℝ) (δ / 2)).Countable :=
      MapsTo.countable_of_injOn (mapsTo_univ k _) hmono.injOn countable_univ
    linarith [Cardinal.Real.Icc_countable_iff.1 hcount]) hd0.symm
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (((hθ.continuous_deriv (by simp)).continuousAt (x := 0)).eventually (lt_mem_nhds hpos))
  have hmono : StrictMonoOn θ (Ioo (-δ) δ) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) hθ.continuous.continuousOn fun u hu => hball (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact (interior_subset (s := Ioo (-δ) δ) hu))
  set A : ℝ → ℝ := fun u => Real.arcsin (2 / ε * (u - s)) with hA
  have hAc : Continuous A := Real.continuous_arcsin.comp (by fun_prop)
  have hev : ∀ᶠ u in 𝓝 s, A u ∈ Ioo (-δ) δ ∧ |2 / ε * (u - s)| < 1 := by
    have hA0 : A s = 0 := by simp [hA]
    refine (hAc.continuousAt.eventually (hA0.symm ▸ Ioo_mem_nhds (by linarith) hδ)).and ?_
    exact ((continuous_const.mul (continuous_id.sub continuous_const)).abs.tendsto' s 0
      (by simp)).eventually (gt_mem_nhds one_pos)
  obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem : ∀ u ∈ Ioo (s - η) (s + η), A u ∈ Ioo (-δ) δ ∧ |2 / ε * (u - s)| < 1 := fun u hu =>
    hηball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  refine ⟨η, hη, fun u => θ (A u), (hθ.continuous.comp hAc).continuousOn,
    fun u hu v hv huv => hmono (hmem u hu).1 (hmem v hv).1 ?_, fun u hu => ?_,
    deriv θ 0 / (ε / 2), div_pos hpos (half_pos hε), ?_⟩
  · refine Real.strictMonoOn_arcsin (abs_le.1 (hmem u hu).2.le) (abs_le.1 (hmem v hv).2.le) ?_
    exact mul_lt_mul_of_pos_left (by linarith) (div_pos two_pos hε)
  · have hwA : w (A u) = u := by
      simp only [hw, hA, Real.sin_arcsin (abs_le.1 (hmem u hu).2.le).1
        (abs_le.1 (hmem u hu).2.le).2]
      field_simp
      ring
    rw [← hl, hγdef]
    exact congrArg (c i) hwA.symm
  · show deriv (c i) s = (deriv θ 0 / (ε / 2)) • deriv (c' j') (θ (A s))
    rw [show A s = 0 by simp [hA], div_eq_inv_mul, mul_smul, heq, smul_smul,
      inv_mul_cancel₀ (half_pos hε).ne', one_smul]

/-- A curve that is run along increasingly near a parameter by another curve has a positive
multiple of its velocity. -/
theorem Writhe.IsFramed.exists_pos_smul_deriv {n m : ℕ} {c N : Fin n → ℝ → R3}
    {c' N' : Fin m → ℝ → R3} (h : Writhe.IsFramed c N) (h' : Writhe.IsFramed c' N') {i : Fin n}
    {j : Fin m} {s ε : ℝ} (hε : 0 < ε) {ρ : ℝ → ℝ}
    (hρ : StrictMonoOn ρ (Ioo (s - ε) (s + ε)))
    (he : ∀ u ∈ Ioo (s - ε) (s + ε), c' j (ρ u) = c i u) :
    ∃ p > (0 : ℝ), deriv (c i) s = p • deriv (c' j) (ρ s) := by
  obtain ⟨δ, hδ, θ, -, -, hl, hd⟩ := h.exists_local_lift h' hε hρ he
  have hs : ∀ {r : ℝ}, 0 < r → s ∈ Ioo (s - r) (s + r) := fun hr =>
    ⟨by linarith, by linarith⟩
  rw [(h'.eq_of_eq ((he s (hs hε)).trans (hl s (hs hδ)))).2.1]
  exact hd

namespace SpaceValue

variable {n : ℕ} {b : Fin n → ℝ × ℝ → R3}

/-- The cores of a family of bands. -/
def core (b : Fin n → ℝ × ℝ → R3) (i : Fin n) (t : ℝ) : R3 :=
  b i (t, 0)

/-- The derivatives across the bands along the cores. -/
def side (b : Fin n → ℝ × ℝ → R3) (i : Fin n) (t : ℝ) : R3 :=
  fderiv ℝ (b i) (t, 0) (0, 1)

/-- The velocity of a core. -/
theorem deriv_core (hb : IsBandFamily 𝓘(ℝ, R3) b) (i : Fin n) (t : ℝ) :
    deriv (core b i) t = fderiv ℝ (b i) (t, 0) (1, 0) :=
  (((hb.contDiff i).differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ)))).deriv

/-- The field is the derivative across the band. -/
theorem hasDerivAt_side (hb : IsBandFamily 𝓘(ℝ, R3) b) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun a => b i (t, a)) (side b i t) 0 :=
  ((hb.contDiff i).differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id' (0 : ℝ)))

/-- **The cores of bands are framed curves.** -/
theorem isFramed_band (hb : IsBandFamily 𝓘(ℝ, R3) b) : Writhe.IsFramed (core b) (side b) := by
  have hb0 := isBandFamily_iff_fderiv.1 hb
  refine ⟨fun i => (hb.contDiff i).comp (contDiff_id.prodMk contDiff_const), fun i => ?_,
    fun i t => hb0.2.1 i t 0, fun i t => ?_, fun i j s t e => ?_, fun i t => ?_⟩
  · exact (((hb.contDiff i).fderiv_right (m := ∞) (by simp)).comp
      (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
  · have hf : (fun p : ℝ × ℝ => b i (p + (1, 0))) = b i := funext fun p => by
      obtain ⟨x, y⟩ := p
      simpa using hb0.2.1 i x y
    have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := b i) (x := (t, 0)) ((1 : ℝ), (0 : ℝ))
    rw [hf] at h1
    simp only [Prod.mk_add_mk, add_zero] at h1
    simp only [side, h1]
  · obtain ⟨hij, -, k, hk⟩ := hb0.2.2.2 i j s 0 t 0 (by simp) (by simp) e
    exact ⟨hij, -k, by push_cast; linarith⟩
  · rw [LinearIndependent.pair_iff, deriv_core hb]
    intro x y hxy
    have := hb0.2.2.1 i t 0 (by simp) (a₁ := (x, y)) (a₂ := 0) (by
      rw [map_zero, ← hxy, side, ← map_smul, ← map_smul, ← map_add]
      simp)
    exact Prod.mk_eq_zero.1 this

/-- The edges at small levels link like the pushed cores. -/
theorem exists_pos_gaussLinking_edge (hb : IsBandFamily 𝓘(ℝ, R3) b) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ i j,
      gaussLinking 1 (Writhe.sideCurve (core b) (side b) (-ε) i)
          (Writhe.sideCurve (core b) (side b) ε j) =
        gaussLinking 1 (edgeCurve b i (-1)) (edgeCurve b j 1) := by
  have hf := isFramed_band hb
  set F : Fin n → ℝ × ℝ × ℝ → R3 := fun i p =>
    (1 - p.1) • b i (p.2.1, p.2.2) + p.1 • (core b i p.2.1 + p.2.2 • side b i p.2.1) with hF
  have hFc : ∀ i, ContDiff ℝ 2 (F i) := fun i => by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => b i (p.2.1, p.2.2) :=
      (hb.contDiff i).comp contDiff_snd
    have hc := (hf.contDiff i).comp (contDiff_fst.comp (contDiff_snd :
      ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ × ℝ → ℝ × ℝ)))
    have hs := (hf.contDiff_field i).comp (contDiff_fst.comp (contDiff_snd :
      ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ × ℝ → ℝ × ℝ)))
    exact (((contDiff_const.sub contDiff_fst).smul h1).add (contDiff_fst.smul
      (hc.add ((contDiff_snd.comp contDiff_snd).smul hs)))).of_le ENat.LEInfty.out
  have hper : ∀ i u t a, F i (u, t + 1, a) = F i (u, t, a) := fun i u t a => by
    simp only [hF, hb.2.1, hf.periodic i t, hf.periodic_field i t]
  have hcen : ∀ i u t, F i (u, t, 0) = core b i t := fun i u t => by
    simp [hF, core, ← add_smul]
  obtain ⟨ε₀, hε₀, hne⟩ := Writhe.exists_pos_forall_band_eq F
    (fun i => (hFc i).of_le (by norm_cast)) hper
    (fun u _ i j s t e => hf.inj i j s t (by rwa [hcen, hcen] at e))
    (fun u _ i t => by
      have e1 : (fun t' => F i (u, t', 0)) = core b i := funext fun t' => hcen i u t'
      have e2 : deriv (fun a => F i (u, t, a)) 0 = side b i t := by
        refine HasDerivAt.deriv ?_
        have := ((hasDerivAt_side hb i t).const_smul (1 - u)).add
          ((((hasDerivAt_id' (0 : ℝ)).smul_const (side b i t)).const_add (core b i t)).const_smul u)
        simpa [hF, ← add_smul, Pi.add_def, Pi.smul_def, smul_add] using this
      rw [e1, e2]
      exact hf.indep i t)
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, fun ε hε i j => ?_⟩
  have he0 : |ε| ≤ ε₀ := by rw [abs_of_pos hε.1]; exact hε.2.trans (min_le_left _ _)
  have hjoint : ∀ a k, ContDiff ℝ 2 fun p : ℝ × ℝ => coords3 (F k (p.1, p.2, a)) := fun a k =>
    coords3.contDiff.comp ((hFc k).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
  have h1 := gaussLinking_eq_of_disjoint_on_uIcc (T := 1)
    (c₁ := fun u s => coords3 (F i (u, s, -ε))) (c₂ := fun u t => coords3 (F j (u, t, ε)))
    (hjoint _ i) (hjoint _ j) (fun u s => congrArg coords3 (hper i u s _))
    (fun u t => congrArg coords3 (hper j u t _)) (u := 1) (u' := 0) fun u hu s t e => by
      rw [uIcc_of_ge zero_le_one] at hu
      have := (hne u hu i j s t (-ε) ε (by rwa [abs_neg]) he0 (coords3_injective e)).2.1
      linarith [hε.1]
  have h2 := gaussLinking_eq_of_disjoint_on_uIcc (T := 1)
    (c₁ := fun r s => edgeCurve b i (-r) s) (c₂ := fun r t => edgeCurve b j r t)
    ((hb.contDiff_edgeCurve i ENat.LEInfty.out).comp (contDiff_fst.neg.prodMk contDiff_snd))
    (hb.contDiff_edgeCurve j ENat.LEInfty.out) (fun r s => hb.edgeCurve_add_one i _ s)
    (fun r s => hb.edgeCurve_add_one j r s) (u := ε) (u' := 1) fun r hr s t => by
      rw [uIcc_of_le (hε.2.trans (min_le_right _ _))] at hr
      have hr0 : 0 < r := hε.1.trans_le hr.1
      exact hb.edgeCurve_ne (by rw [abs_neg, abs_of_pos hr0]; exact hr.2)
        (by rw [abs_of_pos hr0]; exact hr.2) (Or.inr (by linarith)) s t
  refine Eq.trans ?_ (h1.trans (Eq.trans ?_ h2))
  · congr 1 <;> funext s <;> simp [hF, Writhe.sideCurve]
  · congr 1 <;> funext s <;> simp [hF, edgeCurve]

/-- **The total linking integral is `4π` times the writhe of the cores.** -/
theorem totalLinkingIntegral_eq_writhe (hb : IsBandFamily 𝓘(ℝ, R3) b) :
    totalLinkingIntegral b = 4 * Real.pi * Writhe.writhe (core b) (side b) := by
  obtain ⟨ε₀, hε₀, hgauss⟩ := exists_pos_gaussLinking_edge hb
  obtain ⟨ε, h1, h2⟩ :=
    ((isFramed_band hb).eventually_bandLinking.and (Ioc_mem_nhdsGT hε₀)).exists
  rw [← h1, Writhe.bandLinking, totalLinkingIntegral, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hgauss ε h2 i j]
  exact gaussLinking_symm zero_le_one
    (hb.contDiff_edgeCurve_apply j 1 ENat.LEInfty.out)
    (hb.contDiff_edgeCurve_apply i (-1) ENat.LEInfty.out)
    fun s t => hb.edgeCurve_ne (by simp) (by simp) (Or.inr (by norm_num)) s t

end SpaceValue

end Homfly
