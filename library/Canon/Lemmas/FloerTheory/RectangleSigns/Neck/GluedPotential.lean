/-
Potentials of two triangles glued to potentials of rectangles.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleFrameChange
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.Transport
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.NormalSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndPotentials
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric

/-!
# Glued potentials

Potentials on two triangles that are constant near the corners glue to potentials on the rectangles
of height `2 T`: the first below the middle of the neck, the second moved up by `2 T` above it.
They are turned at the two ends and at the two punctures with the ends of the pieces, and the
patchings of the necks commute with them up to every error.

## Main definitions

* `FloerTheory.RectangleSigns.gluedPotential`: the glued potential.

## Main results

* `FloerTheory.RectangleSigns.isTurnedEnd_mulI`: the ends of a potential for the structure `i`.
* `FloerTheory.RectangleSigns.exists_isPatched_gluedPotential`: patched with one bound.
* `FloerTheory.RectangleSigns.isGluedPotential_gluedPotential`: the glued potentials.
-/

open scoped ComplexConjugate
open MeasureTheory Set Filter Topology SingularInstanton FloerAnalysis FloerAnalysis.Punctured
open FloerAnalysis.Orientation Complex
open FarFloer.Signs (Patching TriangleW TriangleE IsTrianglePotential IsTriangleModelSign
  IsTriangleStaticPotential SignFunction triangleModelMap sideRate sideRate_spec sideCoordinate
  sideCoordinate_spec mem_puncturedStrip_iff scaleBy_mulI_apply)
open FarFloer.ContactIndependence (cornerDerivative)
open scoped Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- The potential `S₁` below the height `T` and `S₂`, moved up by `2 T`, above it. -/
def gluedPotential (T : ℝ) (S₁ S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  if x.2 ≤ T then S₁ x else S₂ (x.1, x.2 - 2 * T)

/-- The standard form tames `i` and the real vectors are isotropic for it after any rotation. -/
theorem standardForm_rotated (φ : Fin d → ℝ) (s : ℝ) :
    ∀ v w : Fin d → ℂ, (∀ k, (v k).im = 0) → (∀ k, (w k).im = 0) →
      standardForm d (TR.endRotation φ s v) (TR.endRotation φ s w) = 0 := by
  intro v w hv hw
  have h : ∀ v w, standardForm d v w = ∑ k, inner ℝ (Complex.I * v k) (w k) := fun v w => by
    simp [standardForm]
  rw [h]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp [TR.endRotation_apply, Complex.inner, hv k, hw k, Complex.mul_re, Complex.mul_im]
  ring

/-- The real vectors are isotropic for the standard form. -/
theorem standardForm_real {v w : Fin d → ℂ} (hv : ∀ k, (v k).im = 0) (hw : ∀ k, (w k).im = 0) :
    standardForm d v w = 0 := by
  simpa [TR.endRotation_apply] using standardForm_rotated (fun _ => 0) 0 v w hv hw

/-- **An end of a potential for the structure `i`.** -/
theorem isTurnedEnd_mulI {l : Filter ℝ} {φ : Fin d → ℝ}
    {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto A ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 (diagI φ))) :
    IsTurnedEnd l φ (fun _ => Gauge.mulI d) A fun _ => Gauge.mulI d where
  tamed := ⟨fun _ _ _ _ _ v => by simp [smul_smul], fun _ _ _ _ => rfl, fun _ _ _ _ _ =>
    ⟨standardForm d, fun v hv => ⟨(isTamingForm_standardForm d).pos v hv,
      by simpa using (isTamingForm_standardForm d).pos v hv⟩,
      fun _ u w hu hw => standardForm_real hu hw⟩⟩
  smooth := contDiffOn_const
  turned _ _ := by
    refine ⟨standardForm d, (isTamingForm_standardForm d).skew, fun v w hv hw =>
      ⟨standardForm_real hv hw, standardForm_rotated φ 1 v w hv hw⟩, fun s _ v hv => ?_⟩
    have e : TR.endRotation φ s (Complex.I • TR.endRotation φ (-s) v) = Complex.I • v := by
      rw [TR.endRotation_smul_I]
      congr 1
      simpa using TR.endRotation_neg_apply φ (-s) v
    show 0 < standardForm d v (TR.endRotation φ s (Gauge.mulI d (TR.endRotation φ (-s) v)))
    rw [Gauge.mulI_apply, e]
    exact (isTamingForm_standardForm d).pos v hv
  tendsto _ _ _ _ := tendsto_const_nhds
  tendsto_fderiv _ _ _ _ := by simp only [fderivWithin_fun_const]; exact tendsto_const_nhds
  tendsto_term := hA

/-- The exponential of the coordinate is small early on. -/
theorem norm_cexp_neg_lt_one {w : ℝ × ℝ} (hw : w.2 < 0) :
    ‖cexp (-(π * I * equivRealProdCLM.symm w))‖ < 1 := by
  rw [norm_cexp_neg]
  exact Real.exp_lt_one_iff.2 (mul_neg_of_pos_of_neg Real.pi_pos hw)

/-- **The factor at a puncture** is the conjugate of the rate of its coordinate. -/
theorem cornerPullTerm_mulI_apply (c : ℝ) (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    {w : ℝ × ℝ} (hw : w.2 < 0) (v : Fin d → ℂ) :
    cornerPullTerm c (fun _ => Gauge.mulI d) B w v =
      conj (cornerRate w) • B (holoMap (cornerInv c) w) v := by
  have hu : cexp (-(π * I * equivRealProdCLM.symm w)) ≠ 1 := fun h => by
    have := norm_cexp_neg_lt_one hw
    rw [h, norm_one] at this
    exact lt_irrefl _ this
  have hd : (cornerDeriv c (equivRealProdCLM.symm (holoMap (cornerInv c) w)))⁻¹ = cornerRate w := by
    rw [holoMap, ContinuousLinearEquiv.symm_apply_apply, cornerDeriv, cornerExp_cornerInv hu,
      cornerRate, inv_div, sub_sub_cancel]
  rw [cornerPullTerm, hd, ContinuousLinearMap.comp_apply, cornerFactor_apply]
  ext k
  simp [Complex.ext_iff, sub_eq_add_neg]

/-- The point of a puncture is that of the origin moved to it. -/
theorem holoMap_cornerInv_eq (c : ℝ) (w : ℝ × ℝ) :
    holoMap (cornerInv c) w =
      ((holoMap (cornerInv 0) w).1, (holoMap (cornerInv 0) w).2 + c) := by
  simp [holoMap, cornerInv, equivRealProdCLM_apply, add_comm]

variable {a b m c e : Fin d → ℝ} {R : ℝ}
  {S S₁ S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **The end at a puncture of a static potential.**  A term that near the puncture is a potential
that is static at its middle corner, moved there, tends to the end of that corner. -/
theorem tendsto_cornerPullTerm {a b m : Fin d → ℝ}
    (hS : IsTriangleStaticPotential a b m R S) {c : ℝ}
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : ∀ p : ℝ × ℝ, ‖p‖ < 1 → B (p.1, p.2 + c) = S p) (s : ℝ) :
    Tendsto (cornerPullTerm c (fun _ => Gauge.mulI d) B) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ atBot)
      (𝓝 (diagI b)) := by
  obtain ⟨R₀, hR₀⟩ :=
    FarFloer.ContactIndependence.exists_forall_norm_cornerPoint_lt (zero_lt_one (α := ℝ))
  have hev : ∀ᶠ w : ℝ × ℝ in (𝓝[Icc (0 : ℝ) 1] s) ×ˢ atBot,
      w.1 ∈ Icc (0 : ℝ) 1 ∧ w.2 < 0 ∧ w.2 ≤ -R ∧ w.2 ≤ -R₀ :=
    (tendsto_fst.eventually eventually_mem_nhdsWithin).and
      (tendsto_snd.eventually ((eventually_lt_atBot 0).and
        ((eventually_le_atBot (-R)).and (eventually_le_atBot (-R₀)))))
  have heq : ∀ᶠ w : ℝ × ℝ in (𝓝[Icc (0 : ℝ) 1] s) ×ˢ atBot,
      conj (sideRate w) • diagI b = cornerPullTerm c (fun _ => Gauge.mulI d) B w := by
    filter_upwards [hev] with w hw
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨hq, hle, hcp, -⟩ := sideCoordinate_spec (y := w) ⟨hw.1, mem_univ _⟩ hw.2.1
    have hq0 : (holoMap sideCoordinate w).2 < 0 := hle.trans_lt hw.2.1
    have hst : FarFloer.Signs.cornerPotential S (holoMap sideCoordinate w) = diagI b :=
      (hS.2 _ _).2.2 hq.1 (hle.trans hw.2.2.1)
    have hne : conj (cornerDerivative (holoMap sideCoordinate w)) ≠ 0 := by
      simpa using FarFloer.Signs.cornerDerivative_ne_zero hq0
    have hsmall : ‖holoMap (cornerInv 0) w‖ < 1 := by
      rw [← hcp]
      exact hR₀ _ (hle.trans hw.2.2.2)
    rw [cornerPullTerm_mulI_apply c B hw.2.1, holoMap_cornerInv_eq c w, hB _ hsmall, smul_apply,
      ← hst, ← (sideRate_spec hw.2.1).2.2, ← hcp, FarFloer.Signs.cornerPotential,
      ContinuousLinearMap.comp_apply, scaleBy_mulI_apply, smul_smul, map_mul, mul_comm]
  have hexp : Tendsto (fun w : ℝ × ℝ => Real.exp (π * w.2)) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ atBot)
      (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_id.const_mul_atBot Real.pi_pos).comp tendsto_snd)
  have hrate : Tendsto sideRate ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ atBot) (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_ hexp)
    filter_upwards [hev] with w hw
    simpa using (sideRate_spec hw.2.1).2.1
  simpa using (((continuous_conj.tendsto 1).comp hrate).smul_const (diagI b)).congr' heq

/-- **A potential that is one of two triangles, the second moved by `2 T`, is one of the rectangle
of height `2 T`.** -/
theorem isRectanglePotential_of_pieces {T R' t₀ t₁ : ℝ} {m' : Fin d → ℝ}
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS₁ : IsTrianglePotential a b m S₁)
    (h₁ : IsTriangleStaticPotential a b m R S₁) (hS₂ : IsTrianglePotential m' c e S₂)
    (h₂ : IsTriangleStaticPotential m' c e R' S₂) (ht₁ : 1 ≤ t₁) (ht₀ : t₀ ≤ 2 * T - 1)
    (ht : t₀ < t₁) (hT : 0 < T) (g₁ : ∀ x : ℝ × ℝ, x.2 ≤ t₁ → B x = S₁ x)
    (g₂ : ∀ x : ℝ × ℝ, t₀ ≤ x.2 → B x = S₂ (x.1, x.2 - 2 * T)) :
    IsRectanglePotential (2 * T) ![a, b, c, e] B := by
  have hh0 : (2 * T) ≠ 0 := by linarith [h₁.1, h₂.1, h₁.1, h₂.1]
  refine
    { sq := fun _ _ _ _ v => by simp [smul_smul]
      start := fun _ => rfl
      tamed := fun _ _ _ _ => ⟨standardForm d, fun v hv => ⟨(isTamingForm_standardForm d).pos v hv,
        by simpa using (isTamingForm_standardForm d).pos v hv⟩,
        fun _ u w hu hw => standardForm_real hu hw⟩
      contDiffOn := contDiffOn_const
      continuousOn_term := ?_
      top := ⟨_, isTurnedEnd_mulI fun s _ => ?_⟩
      bot := ⟨_, isTurnedEnd_mulI fun s _ => ?_⟩
      corner := fun k => ⟨_, isTurnedEnd_mulI fun s _ => ?_⟩ }
  · intro x hx
    obtain ⟨hxs, hxc⟩ := mem_puncturedStrip_iff.1 hx
    rcases lt_or_ge x.2 t₁ with h | h
    · have hmem : ∀ y ∈ puncturedStrip ({0, 2 * T} : Finset ℝ), y ∈ FarFloer.ContactIndependence.triangleStrip := fun y hy => by
        obtain ⟨hys, hyc⟩ := mem_puncturedStrip_iff.1 hy
        exact ⟨hys, hyc 0 (by simp)⟩
      refine ((hS₁.contDiffOn.continuousOn x (hmem x hx)).mono hmem).congr_of_eventuallyEq ?_
        (g₁ _ h.le)
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_snd continuous_const).mem_nhds h)] with y hy
      exact g₁ _ (le_of_lt hy)
    · have hmap : MapsTo (fun y : ℝ × ℝ => (y.1, y.2 - 2 * T))
          (puncturedStrip ({0, 2 * T} : Finset ℝ))
          FarFloer.ContactIndependence.triangleStrip := fun y hy => by
        obtain ⟨hys, hyc⟩ := mem_puncturedStrip_iff.1 hy
        refine ⟨⟨hys.1, mem_univ _⟩, fun h0 => hyc (2 * T) (by simp) ?_⟩
        simp only [mem_singleton_iff, Prod.mk_eq_zero] at h0
        exact Prod.ext h0.1 (sub_eq_zero.1 h0.2)
      refine ((hS₂.contDiffOn.continuousOn _ (hmap hx)).comp
        (f := fun y : ℝ × ℝ => (y.1, y.2 - 2 * T)) (by fun_prop) hmap).congr_of_eventuallyEq ?_
        (g₂ _ (by linarith [h₁.1, h₂.1]))
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const continuous_snd).mem_nhds
          (show t₀ < x.2 by linarith [h₁.1, h₂.1]))] with y hy
      exact g₂ _ (le_of_lt hy)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_snd.eventually (eventually_ge_atTop (2 * T + R'))] with y hy
    rw [g₂ _ (by linarith [h₁.1, h₂.1]),
      (h₂.2 _ _).2.1 (by linarith [h₁.1, h₂.1] : R' ≤ y.2 - 2 * T)]
    rfl
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_snd.eventually (eventually_le_atBot (-R))] with y hy
    rw [g₁ _ (by linarith [h₁.1, h₂.1])]
    exact ((h₁.2 y.1 y.2).1 hy).symm
  · rcases Finset.mem_insert.1 k.2 with hk | hk
    · rw [show cornerEnds (2 * T) ![a, b, c, e] k = b by simp [cornerEnds, hk]]
      exact tendsto_cornerPullTerm h₁ (fun p hp => by
        rw [hk, add_zero]
        exact g₁ _
          (by linarith [h₁.1, h₂.1, (le_abs_self p.2).trans (norm_snd_le p)])) s
    · have hk' : (k : ℝ) = 2 * T := Finset.mem_singleton.1 hk
      rw [show cornerEnds (2 * T) ![a, b, c, e] k = c by simp [cornerEnds, hk', hh0]]
      exact tendsto_cornerPullTerm h₂ (fun p hp => by
        rw [hk', g₂ _
          (by linarith [h₁.1, h₂.1, (neg_le_abs p.2).trans (norm_snd_le p)] : t₀ ≤ p.2 + 2 * T)]
        simp) s

section Glue

variable {T : ℝ} (h₁ : IsTriangleStaticPotential a b m R S₁)
  (h₂ : IsTriangleStaticPotential m c e R S₂) (hT : 2 * R + 2 ≤ T)
include h₁ h₂ hT

/-- Where the first piece is seen the glued potential is its potential. -/
theorem gluedPotential_eq_first {x : ℝ × ℝ} (hx : x.2 ≤ 3 * T / 2) :
    gluedPotential T S₁ S₂ x = S₁ x := by
  unfold gluedPotential
  split_ifs with h
  · rfl
  · have := h₁.1
    rw [(h₂.2 _ _).1 (by linarith : x.2 - 2 * T ≤ -R), (h₁.2 _ _).2.1 (by linarith : R ≤ x.2)]

/-- Where the second piece is seen the glued potential is its potential, moved. -/
theorem gluedPotential_eq_second {x : ℝ × ℝ} (hx : T / 2 ≤ x.2) :
    gluedPotential T S₁ S₂ x = S₂ (x.1, x.2 - 2 * T) := by
  unfold gluedPotential
  split_ifs with h
  · have := h₁.1
    rw [(h₂.2 _ _).1 (by linarith : x.2 - 2 * T ≤ -R), (h₁.2 _ _).2.1 (by linarith : R ≤ x.2)]
  · rfl

/-- **The glued potential is one of the rectangle of height `2 T`.** -/
theorem isRectanglePotential_gluedPotential (hS₁ : IsTrianglePotential a b m S₁)
    (hS₂ : IsTrianglePotential m c e S₂) :
    IsRectanglePotential (2 * T) ![a, b, c, e] (gluedPotential T S₁ S₂) :=
  isRectanglePotential_of_pieces (t₀ := T / 2) (t₁ := 3 * T / 2) hS₁ h₁ hS₂ h₂
    (by linarith [h₁.1]) (by linarith [h₁.1]) (by linarith [h₁.1]) (by linarith [h₁.1])
    (fun _ => gluedPotential_eq_first h₁ h₂ hT) fun _ => gluedPotential_eq_second h₁ h₂ hT

end Glue

/-- **Glued potentials are patched with one bound** for all potentials of the pieces: up to a
multiple of the inverse of the length of the neck. -/
theorem exists_isPatched_gluedPotential (d : ℕ) : ∃ C K : ℝ, 1 ≤ C ∧
    ∀ {a b m c e : Fin d → ℝ} {R : ℝ} {S₁ S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      IsTrianglePotential a b m S₁ → IsTrianglePotential m c e S₂ →
      IsTriangleStaticPotential a b m R S₁ → IsTriangleStaticPotential m c e R S₂ →
      ∀ T : NeckLength, 2 * R + 2 ≤ T → (trianglePatching d T).IsPatched
        (rectangleModelMap (neckHeight_le T) (gluedPotential (T : ℝ) S₁ S₂))
        (triangleModelMap d S₁) (triangleModelMap d S₂) C (K / T) := by
  obtain ⟨C, K, hC, -, hP⟩ := exists_isPatched_neckPatching d (4 : ℝ≥0∞)
    (C := fun _ => ({0} : Finset ℝ)) (fun _ => isSpaced_zero) (zero_le_one (α := ℝ))
  refine ⟨C, K, hC, fun {a b m c e R S₁ S₂} hS₁ hS₂ h₁ h₂ T hT => ?_⟩
  exact hP (T : ℝ) (isLongNeck_neckLength T) (isSpaced_pair (neckHeight_le T))
    (gluePunctures_triangles (T : ℝ)) (fun _ => Gauge.mulI d) (gluedPotential (T : ℝ) S₁ S₂)
    (fun _ _ => Gauge.mulI d) (fun k => bif k then S₂ else S₁)
    (rectangleModelMap (neckHeight_le T) (gluedPotential (T : ℝ) S₁ S₂))
    (fun k => bif k then triangleModelMap d S₂ else triangleModelMap d S₁)
    (isLeadMap_rectangleModelMap (isRectanglePotential_gluedPotential h₁ h₂ hT hS₁ hS₂))
    (fun k => by
      cases k
      · exact FarFloer.Signs.coeFn_triangleModelMap hS₁
      · exact FarFloer.Signs.coeFn_triangleModelMap hS₂)
    (fun x _ v => ⟨by simp [norm_smul], fun _ => by simp [norm_smul]⟩)
    (fun k x _ hk => ⟨rfl, by
      cases k
      · rw [gluedPotential_eq_first h₁ h₂ hT (show x.2 ≤ 3 * (T : ℝ) / 2 from hk)]
        simp [glueShift, moveTime]
      · rw [gluedPotential_eq_second h₁ h₂ hT (show (T : ℝ) / 2 ≤ x.2 from hk)]
        simp [glueShift, moveTime]⟩)

/-- **The glued potentials.**  They are patched from the potentials of the pieces up to every
error. -/
theorem isGluedPotential_gluedPotential (hS₁ : IsTrianglePotential a b m S₁)
    (hS₂ : IsTrianglePotential m c e S₂) (h₁ : IsTriangleStaticPotential a b m R S₁)
    (h₂ : IsTriangleStaticPotential m c e R S₂) :
    IsGluedPotential a b c e S₁ S₂ fun T => gluedPotential (T : ℝ) S₁ S₂ := by
  obtain ⟨C, K, -, hP⟩ := exists_isPatched_gluedPotential d
  refine ⟨(tendsto_neckLength.eventually_ge_atTop (2 * R + 2)).mono fun T hT =>
    isRectanglePotential_gluedPotential h₁ h₂ hT hS₁ hS₂, C, fun ε hε => ?_⟩
  filter_upwards [tendsto_neckLength.eventually_ge_atTop (2 * R + 2),
    tendsto_neckLength.eventually_ge_atTop (K / ε)] with T hT hTε
  refine (hP hS₁ hS₂ h₁ h₂ T hT).mono ?_
  have hT0 : (0 : ℝ) < T := (isLongNeck_neckLength T).pos
  rw [div_le_iff₀ hε] at hTε
  rw [div_le_iff₀ hT0]
  linarith

end FloerTheory.RectangleSigns

end
