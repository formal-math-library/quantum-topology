/-
The equation of maps near a given map as a quasilinear equation.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Ambient
import Canon.Lemmas.FloerAnalysis.REG.EquationCalculus
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.UniformTerms
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Reparametrise
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.SmoothSections

/-!
# The equation near a map is quasilinear

The coefficients of the equation of maps near a given one have uniformly bounded derivatives where
the covector has size one, and they commute with the scalings of the covectors.  So along any map
that is bounded in the cylindrical metric they are those of a quasilinear map between weighted
spaces of sections, with bounds that depend on the size of the map only.

## Main definitions

* `KnotContact.bothTerms`: the two coefficients as one function of all their arguments.
* `KnotContact.pointData`: the values of a map and of its derivatives at the scale.

## Main result

* `KnotContact.IsRetraction.exists_coefficients`
-/

open MeasureTheory Set Metric Topology Filter
open scoped ContDiff RealInnerProductSpace ENNReal

noncomputable section

namespace KnotContact

open Compactness (Target IsFamily IsLagrangianCone IsCurve relDist fibreScaling)
open ScaledHalfPlane (IsMarking IsWeight area scale sections jet)
open FloerAnalysis (GLUB.Coefficients)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase}

/-- The two coefficients of the equation as one function of all their arguments. -/
def bothTerms (N : Phase → Phase) (J : Phase → Phase →L[ℝ] Phase)
    (a : (Phase × Phase × Phase) × ℂ × Vec) : (Vec →L[ℝ] Vec) × Vec :=
  (leadTerm N J a.1.1 a.2.1 a.2.2, lowTerm N J a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2)

/-- The arguments of the coefficients with the covectors scaled by `c`. -/
def scaleTerms (c : ℝ) (a : (Phase × Phase × Phase) × ℂ × Vec) :
    (Phase × Phase × Phase) × ℂ × Vec :=
  ((scaleFibre c a.1.1, scaleFibre c a.1.2.1, scaleFibre c a.1.2.2), a.2)

theorem contDiff_scaleTerms (c : ℝ) : ContDiff ℝ ∞ (scaleTerms c) := by
  unfold scaleTerms scaleFibre
  fun_prop

/-- The arguments near which the coefficients are smooth. -/
def pointDomain (R ρ : ℝ) : Set ((Phase × Phase × Phase) × ℂ × Vec) :=
  {a | a.1.1.2 ≠ 0 ∧ ‖a.1.1.1‖ < R ∧ ‖scaleFibre ‖a.1.1.2‖⁻¹ a.1.2.1‖ < R ∧
    ‖scaleFibre ‖a.1.1.2‖⁻¹ a.1.2.2‖ < R ∧ ‖a.2.1‖ < R ∧ ‖a.2.2‖ < ρ}

/-- The arguments with covectors of size near one. -/
def unitDomain (R ρ : ℝ) : Set ((Phase × Phase × Phase) × ℂ × Vec) :=
  {a | 1 / 2 < ‖a.1.1.2‖ ∧ ‖a.1.1.2‖ < 2 ∧ ‖a.1.1.1‖ < R ∧ ‖a.1.2.1‖ < R ∧ ‖a.1.2.2‖ < R ∧
    ‖a.2.1‖ < R ∧ ‖a.2.2‖ < ρ}

theorem isOpen_unitDomain (R ρ : ℝ) : IsOpen (unitDomain R ρ) := by
  refine IsOpen.and (isOpen_lt ?_ ?_) (.and (isOpen_lt ?_ ?_) (.and (isOpen_lt ?_ ?_)
    (.and (isOpen_lt ?_ ?_) (.and (isOpen_lt ?_ ?_) (.and (isOpen_lt ?_ ?_)
      (isOpen_lt ?_ ?_)))))) <;> fun_prop

/-- The coefficients are those of the scaled structure at the scaled arguments. -/
theorem terms_scaleTerms {T : Target} (hN : IsRetraction L N)
    (hT : ContDiffOn ℝ ∞ T.acs {x | x.2 ≠ 0}) {c : ℝ} (hc : 0 < c)
    {a : (Phase × Phase × Phase) × ℂ × Vec} (ha : a.1.1.2 ≠ 0)
    (hv : (a.1.1 + complexFrame (T.scale c).acs a.1.1 a.2.2).2 ≠ 0) :
    bothTerms N T.acs (scaleTerms c a) = bothTerms N (T.scale c).acs a := by
  obtain ⟨h1, h2⟩ := terms_scaleFibre (X := a.1.2.1) (Y := a.1.2.2) (τ := a.2.1) hN hT hc ha hv
  exact Prod.ext h1 h2

theorem scaleTerms_inv {c : ℝ} (hc : c ≠ 0) (a : (Phase × Phase × Phase) × ℂ × Vec) :
    scaleTerms c (scaleTerms c⁻¹ a) = a := by
  have h : ∀ x : Phase, scaleFibre c (scaleFibre c⁻¹ x) = x := fun x => by
    rw [scaleFibre_scaleFibre, mul_inv_cancel₀ hc]
    simp [scaleFibre]
  simp only [scaleTerms, h]

/-- The coefficients are uniformly smooth and commute with the scalings. -/
theorem IsRetraction.exists_terms (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hN : IsRetraction L N) (R : ℝ) : ∃ ρ > 0,
      FloerAnalysis.HasUniformDerivBounds ⊤ (fun T : 𝒯 => bothTerms N T.1.acs) (unitDomain R ρ) ∧
      ∀ T ∈ 𝒯, ∀ a : (Phase × Phase × Phase) × ℂ × Vec, a.1.1.2 ≠ 0 → ‖a.1.1.1‖ ≤ R →
        ‖a.2.2‖ ≤ ρ → ∀ c > 0,
          bothTerms N T.acs (scaleTerms c a) = bothTerms N (T.scale c).acs a := by
  obtain ⟨ρ, hρ, h⟩ := hN.exists_hasUniformDerivBounds h𝒯 R
  obtain ⟨ρ', hρ', C, -, h'⟩ := hN.exists_chart h𝒯 hL R
  refine ⟨min ρ ρ', lt_min hρ hρ', h.mono (fun a ha => ?_) (isOpen_unitDomain _ _).uniqueDiffOn
    (isOpen_unitDomain R ρ).uniqueDiffOn, fun T hT a ha haR hav c hc =>
      terms_scaleTerms hN (h𝒯.contDiffOn_acs T hT) hc ha
        ((h' _ (h𝒯.scale_mem T hT c hc) a.1.1 ha haR).1 a.2.2 (hav.trans (min_le_right _ _))).1⟩
  exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.trans_le (min_le_left _ _)⟩

/-- Scaled arguments have covectors of size one. -/
theorem scaleTerms_mem_unitDomain {R ρ : ℝ} {a : (Phase × Phase × Phase) × ℂ × Vec}
    (ha : a ∈ pointDomain R ρ) : scaleTerms ‖a.1.1.2‖⁻¹ a ∈ unitDomain R ρ := by
  have h1 : ‖(scaleFibre ‖a.1.1.2‖⁻¹ a.1.1).2‖ = 1 := by
    rw [scaleFibre, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ha.1)]
  exact ⟨(by norm_num : (1 / 2 : ℝ) < 1).trans_eq h1.symm, h1.trans_lt one_lt_two, ha.2⟩

/-- The coefficients are smooth. -/
theorem contDiffAt_terms {R ρ : ℝ} (h𝒯 : IsFamily 𝒯)
    (h : FloerAnalysis.HasUniformDerivBounds ⊤ (fun T : 𝒯 => bothTerms N T.1.acs) (unitDomain R ρ))
    (hs : ∀ T ∈ 𝒯, ∀ a : (Phase × Phase × Phase) × ℂ × Vec, a.1.1.2 ≠ 0 → ‖a.1.1.1‖ ≤ R →
      ‖a.2.2‖ ≤ ρ → ∀ c > 0, bothTerms N T.acs (scaleTerms c a) = bothTerms N (T.scale c).acs a)
    {T : Target} (hT : T ∈ 𝒯) {a : (Phase × Phase × Phase) × ℂ × Vec} (ha : a ∈ pointDomain R ρ) :
    ContDiffAt ℝ ∞ (bothTerms N T.acs) a := by
  set c := ‖a.1.1.2‖
  have hc : 0 < c := norm_pos_iff.2 ha.1
  have h1 : ContDiffAt ℝ ∞ (fun b => bothTerms N (T.scale c).acs (scaleTerms c⁻¹ b)) a :=
    ((h.1 ⟨_, h𝒯.scale_mem T hT c hc⟩).contDiffAt ((isOpen_unitDomain R ρ).mem_nhds
      (scaleTerms_mem_unitDomain ha))).comp a (contDiff_scaleTerms c⁻¹).contDiffAt
  refine h1.congr_of_eventuallyEq ?_
  have e1 : ∀ᶠ b : (Phase × Phase × Phase) × ℂ × Vec in 𝓝 a, b.1.1.2 ≠ 0 :=
    (by fun_prop : Continuous fun b : (Phase × Phase × Phase) × ℂ × Vec => b.1.1.2).continuousAt
      |>.eventually_ne ha.1
  have e2 : ∀ᶠ b : (Phase × Phase × Phase) × ℂ × Vec in 𝓝 a, ‖b.1.1.1‖ < R :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ha.2.1
  have e3 : ∀ᶠ b : (Phase × Phase × Phase) × ℂ × Vec in 𝓝 a, ‖b.2.2‖ < ρ :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ha.2.2.2.2.2
  filter_upwards [e1, e2, e3] with b h1 h2 h3
  rw [← hs T hT (scaleTerms c⁻¹ b) (smul_ne_zero (inv_ne_zero hc.ne') h1) h2.le h3.le c hc,
    scaleTerms_inv hc.ne']

/-- Bounds for functions of two variables with uniformly bounded derivatives, as functions of the
second one. -/
theorem _root_.FloerAnalysis.HasUniformDerivBounds.exists_slice_bounds {ι E V G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ι → E × V → G} {D : Set (E × V)}
    (h : FloerAnalysis.HasUniformDerivBounds ⊤ f D) (hD : IsOpen D) {t : Set V} (ht : IsOpen t)
    (hc : Convex ℝ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, (∀ b ∈ t, (x, b) ∈ D) → ∀ b ∈ t,
      DifferentiableAt ℝ (fun b => f i (x, b)) b ∧ ‖f i (x, b)‖ ≤ C ∧
      ‖fderiv ℝ (fun b => f i (x, b)) b‖ ≤ C ∧
      ∀ b' ∈ t, ‖f i (x, b') - f i (x, b)‖ ≤ C * ‖b' - b‖ ∧
        ‖fderiv ℝ (fun b => f i (x, b)) b' - fderiv ℝ (fun b => f i (x, b)) b‖ ≤ C * ‖b' - b‖ := by
  let κ := {i : ι × E // ∀ b ∈ t, (i.2, b) ∈ D}
  have h1 := (h.comp_index fun i : κ => i.1.1).comp_affine hD.uniqueDiffOn ht.uniqueDiffOn
    (fun _ => ContinuousLinearMap.inr ℝ E V) (fun i => (i.1.2, 0)) (fun _ =>
      ContinuousLinearMap.norm_inr_le_one ..) fun i b hb => by simpa using i.2 b hb
  obtain ⟨C, hC, hb⟩ := h1.exists_bounds_two ht.uniqueDiffOn ht hc subset_rfl
  refine ⟨C, hC, fun i x hx b hbt => ?_⟩
  simpa using hb ⟨(i, x), hx⟩ b hbt

/-- Bounds for the coefficients as functions of the complex structure of the domain and of the
value. -/
theorem exists_terms_bounds {R ρ : ℝ}
    (h : FloerAnalysis.HasUniformDerivBounds ⊤ (fun T : 𝒯 => bothTerms N T.1.acs)
      (unitDomain R ρ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ 𝒯, ∀ x : Phase × Phase × Phase,
      (∀ b ∈ ball (0 : ℂ) R ×ˢ ball (0 : Vec) ρ, (x, b) ∈ unitDomain R ρ) →
        ∀ b ∈ ball (0 : ℂ) R ×ˢ ball (0 : Vec) ρ,
          DifferentiableAt ℝ (fun b => bothTerms N T.acs (x, b)) b ∧
          ‖bothTerms N T.acs (x, b)‖ ≤ C ∧
          ‖fderiv ℝ (fun b => bothTerms N T.acs (x, b)) b‖ ≤ C ∧
          ∀ b' ∈ ball (0 : ℂ) R ×ˢ ball (0 : Vec) ρ,
            ‖bothTerms N T.acs (x, b') - bothTerms N T.acs (x, b)‖ ≤ C * ‖b' - b‖ ∧
            ‖fderiv ℝ (fun b => bothTerms N T.acs (x, b)) b' -
              fderiv ℝ (fun b => bothTerms N T.acs (x, b)) b‖ ≤ C * ‖b' - b‖ := by
  obtain ⟨C, hC, hb⟩ := h.exists_slice_bounds (isOpen_unitDomain R ρ)
    (isOpen_ball.prod isOpen_ball) ((convex_ball (0 : ℂ) R).prod (convex_ball (0 : Vec) ρ))
  exact ⟨C, hC, fun T hT => hb ⟨T, hT⟩⟩

/-- A composition of maps with bounded first derivatives, Lipschitz first derivatives. -/
theorem bounds_comp {E V G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G}
    {t : Set E} {C : ℝ} (hF : ∀ b ∈ t, DifferentiableAt ℝ F b ∧ ‖fderiv ℝ F b‖ ≤ C ∧
      ∀ b' ∈ t, ‖fderiv ℝ F b' - fderiv ℝ F b‖ ≤ C * ‖b' - b‖)
    {e : V → E} {s : Set V} {D : ℝ} (he : ∀ p ∈ s, e p ∈ t ∧ DifferentiableAt ℝ e p ∧
      ‖fderiv ℝ e p‖ ≤ D ∧ ∀ p' ∈ s, ‖e p' - e p‖ ≤ D * ‖p' - p‖ ∧
        ‖fderiv ℝ e p' - fderiv ℝ e p‖ ≤ D * ‖p' - p‖) :
    ∀ p ∈ s, DifferentiableAt ℝ (fun p => F (e p)) p ∧
      fderiv ℝ (fun p => F (e p)) p = (fderiv ℝ F (e p)).comp (fderiv ℝ e p) ∧
      ‖fderiv ℝ (fun p => F (e p)) p‖ ≤ C * D ∧ ∀ p' ∈ s,
        ‖fderiv ℝ (fun p => F (e p)) p' - fderiv ℝ (fun p => F (e p)) p‖ ≤
          (C * D * D + C * D) * ‖p' - p‖ := by
  have hfd : ∀ p ∈ s, HasFDerivAt (fun p => F (e p)) ((fderiv ℝ F (e p)).comp (fderiv ℝ e p)) p :=
    fun p hp => (hF _ (he p hp).1).1.hasFDerivAt.comp p (he p hp).2.1.hasFDerivAt
  intro p hp
  obtain ⟨hpt, hpd, hpD, hpl⟩ := he p hp
  obtain ⟨-, hC, hCl⟩ := hF _ hpt
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hpD
  refine ⟨(hfd p hp).differentiableAt, (hfd p hp).fderiv, ?_, fun p' hp' => ?_⟩
  · rw [(hfd p hp).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hC hpD (norm_nonneg _) hC0)
  · rw [(hfd p hp).fderiv, (hfd p' hp').fderiv]
    have h : (fderiv ℝ F (e p')).comp (fderiv ℝ e p') - (fderiv ℝ F (e p)).comp (fderiv ℝ e p) =
        (fderiv ℝ F (e p') - fderiv ℝ F (e p)).comp (fderiv ℝ e p') +
          (fderiv ℝ F (e p)).comp (fderiv ℝ e p' - fderiv ℝ e p) := by
      simp [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    rw [h]
    calc _ ≤ C * (D * ‖p' - p‖) * D + C * (D * ‖p' - p‖) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ?_ (he p' hp').2.2.1
              (norm_nonneg _) (by positivity))
            exact (hCl _ (he p' hp').1).trans (by gcongr; exact (hpl p' hp').1)
          · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hC (hpl p' hp').2
              (norm_nonneg _) hC0)
      _ = _ := by ring

/-- Bounds for the map that sends a vector and an unknown to the complex structure at the unknown
and to the vector. -/
theorem bounds_swap {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {τ : U → ℂ} {C : ℝ}
    (hs : ContDiffOn ℝ ∞ τ (ball 0 1)) (h1 : ∀ q ∈ ball (0 : U) 1, ‖fderiv ℝ τ q‖ ≤ C)
    (h2 : ∀ q ∈ ball (0 : U) 1, ‖fderiv ℝ (fderiv ℝ τ) q‖ ≤ C) :
    ∀ p ∈ ball (0 : E × U) 1, DifferentiableAt ℝ (fun p : E × U => (τ p.2, p.1)) p ∧
      ‖fderiv ℝ (fun p : E × U => (τ p.2, p.1)) p‖ ≤ max C 1 ∧ ∀ p' ∈ ball (0 : E × U) 1,
        ‖((τ p'.2, p'.1) : ℂ × E) - (τ p.2, p.1)‖ ≤ max C 1 * ‖p' - p‖ ∧
        ‖fderiv ℝ (fun p : E × U => (τ p.2, p.1)) p' - fderiv ℝ (fun p : E × U => (τ p.2, p.1)) p‖ ≤
          max C 1 * ‖p' - p‖ := by
  have hmem : ∀ p ∈ ball (0 : E × U) 1, p.2 ∈ ball (0 : U) 1 := fun p hp =>
    mem_ball_zero_iff.2 ((norm_snd_le p).trans_lt (mem_ball_zero_iff.1 hp))
  have hd : ∀ q ∈ ball (0 : U) 1, ContDiffAt ℝ ∞ τ q := fun q hq =>
    hs.contDiffAt (isOpen_ball.mem_nhds hq)
  have hf : ∀ p ∈ ball (0 : E × U) 1, HasFDerivAt (fun p : E × U => (τ p.2, p.1))
      (((fderiv ℝ τ p.2).comp (ContinuousLinearMap.snd ℝ E U)).prod
        (ContinuousLinearMap.fst ℝ E U)) p := fun p hp =>
    ((((hd _ (hmem p hp)).differentiableAt (by simp)).hasFDerivAt).comp p hasFDerivAt_snd).prodMk
      hasFDerivAt_fst
  have hprod : ∀ (A : U →L[ℝ] ℂ) (B : E × U →L[ℝ] E) (c : ℝ), ‖A‖ ≤ c → ‖B‖ ≤ c →
      ‖(A.comp (ContinuousLinearMap.snd ℝ E U)).prod B‖ ≤ c := fun A B c hA hB => by
    rw [ContinuousLinearMap.opNorm_prod]
    refine max_le ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) hB
    exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ E U)).trans hA
  intro p hp
  refine ⟨(hf p hp).differentiableAt, ?_, fun p' hp' => ⟨?_, ?_⟩⟩
  · rw [(hf p hp).fderiv]
    exact hprod _ _ _ ((h1 _ (hmem p hp)).trans (le_max_left _ _))
      ((ContinuousLinearMap.norm_fst_le ℝ E U).trans (le_max_right _ _))
  · have hτ : ‖τ p'.2 - τ p.2‖ ≤ C * ‖p'.2 - p.2‖ :=
      (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le
        (fun q hq => (hd q hq).differentiableAt (by simp)) h1 (hmem p hp) (hmem p' hp')
    refine max_le (hτ.trans ?_) ?_
    · exact mul_le_mul (le_max_left _ _) (norm_snd_le (p' - p)) (norm_nonneg _) (by positivity)
    · exact (norm_fst_le (p' - p)).trans
        (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))
  · have hτ : ‖fderiv ℝ τ p'.2 - fderiv ℝ τ p.2‖ ≤ C * ‖p'.2 - p.2‖ :=
      (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le
        (fun q hq => ((hd q hq).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
        h2 (hmem p hp) (hmem p' hp')
    rw [(hf p hp).fderiv, (hf p' hp').fderiv]
    have h : ((fderiv ℝ τ p'.2).comp (ContinuousLinearMap.snd ℝ E U)).prod
          (ContinuousLinearMap.fst ℝ E U) - ((fderiv ℝ τ p.2).comp
            (ContinuousLinearMap.snd ℝ E U)).prod (ContinuousLinearMap.fst ℝ E U) =
        ((fderiv ℝ τ p'.2 - fderiv ℝ τ p.2).comp (ContinuousLinearMap.snd ℝ E U)).prod 0 := by
      ext <;> simp
    rw [h]
    refine hprod _ _ _ (hτ.trans ?_) (by simp)
    exact mul_le_mul (le_max_left _ _) (norm_snd_le (p' - p)) (norm_nonneg _) (by positivity)

/-- The arguments of the coefficients along a map. -/
def pointData (X : Finset ℂ) (u : ℂ → Phase) (z : ℂ) : Phase × Phase × Phase :=
  (u z, scale X z • fderivWithin ℝ u upperHalf z 1,
    scale X z • fderivWithin ℝ u upperHalf z Complex.I)

theorem norm_scaleFibre_smul_le {X : Finset ℂ} {u : ℂ → Phase} {z : ℂ} {C : ℝ}
    (h : scale X z * Compactness.gradientSize upperHalf u z ≤ C) {a : ℂ} (ha : ‖a‖ = 1) :
    ‖scaleFibre ‖(u z).2‖⁻¹ (scale X z • fderivWithin ℝ u upperHalf z a)‖ ≤ C := by
  refine le_trans ?_ h
  have hs : 0 ≤ scale X z := inv_nonneg.2 (Real.sqrt_nonneg _)
  set D := fderivWithin ℝ u upperHalf z
  have h1 : ‖(D a).1‖ ≤ ‖(ContinuousLinearMap.fst ℝ Space Space).comp D‖ := by
    simpa [ha] using ((ContinuousLinearMap.fst ℝ Space Space).comp D).le_opNorm a
  have h2 : ‖(D a).2‖ ≤ ‖(ContinuousLinearMap.snd ℝ Space Space).comp D‖ := by
    simpa [ha] using ((ContinuousLinearMap.snd ℝ Space Space).comp D).le_opNorm a
  refine max_le ?_ ?_
  · rw [scaleFibre, Prod.smul_fst, norm_smul, Real.norm_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (h1.trans (le_add_of_nonneg_right (by positivity))) hs
  · rw [scaleFibre, Prod.smul_snd, smul_comm, norm_smul, norm_smul, Real.norm_of_nonneg hs,
      norm_inv, norm_norm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans
      (le_add_of_nonneg_left (norm_nonneg _))) hs

variable {X : Finset ℂ} {u : ℂ → Phase} {C : ℝ}

/-- Along a bounded map the coefficients are smooth. -/
theorem IsBoundedMap.mem_pointDomain (hu : IsBoundedMap L X C u) {z : ℂ} (hz : z ∈ upperHalf \ X)
    {R ρ : ℝ} (hR : C < R) {b : ℂ × Vec} (hb : b ∈ ball (0 : ℂ) R ×ˢ ball (0 : Vec) ρ) :
    (pointData X u z, b) ∈ pointDomain R ρ :=
  ⟨hu.fibre_ne_zero z hz, (hu.norm_le z hz).trans_lt hR,
    (norm_scaleFibre_smul_le (hu.gradient_le z hz) (by simp)).trans_lt hR,
    (norm_scaleFibre_smul_le (hu.gradient_le z hz) (by simp)).trans_lt hR,
    mem_ball_zero_iff.1 hb.1, mem_ball_zero_iff.1 hb.2⟩

theorem IsBoundedMap.continuousOn_pointData (hX : IsMarking X) (hu : IsBoundedMap L X C u) :
    ContinuousOn (pointData X u) (upperHalf \ X) :=
  have h := ScaledHalfPlane.continuousOn_fderivWithin hu.contDiffOn
  hu.contDiffOn.continuousOn.prodMk
    (((ScaledHalfPlane.continuousOn_scale hX).smul (h.clm_apply continuousOn_const)).prodMk
      ((ScaledHalfPlane.continuousOn_scale hX).smul (h.clm_apply continuousOn_const)))

/-- A function that is continuous off the marked points, composed with a measurable one. -/
theorem aestronglyMeasurable_comp_area {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup G] {w : ℂ → ℝ} {f : ℂ × V → G} {r : ℝ}
    (hf : ContinuousOn f ((upperHalf \ X) ×ˢ closedBall 0 r)) {x : ℂ → V}
    (hx : AEStronglyMeasurable x (area X w)) (hm : ∀ᵐ z ∂area X w, x z ∈ closedBall (0 : V) r) :
    AEStronglyMeasurable (fun z => f (z, x z)) (area X w) := by
  borelize V
  have := FiniteDimensional.proper ℝ V
  have hg : AEMeasurable (fun z => (z, x z)) (area X w) := aemeasurable_id.prodMk hx.aemeasurable
  have hS : MeasurableSet ((upperHalf \ X) ×ˢ closedBall (0 : V) r) :=
    (ScaledHalfPlane.measurableSet_upperHalf.diff X.finite_toSet.measurableSet).prod
      measurableSet_closedBall
  have h := hf.aestronglyMeasurable (μ := (area X w).map fun z => (z, x z)) hS
  have hm' : ∀ᵐ q ∂(area X w).map fun z => (z, x z), q ∈ (upperHalf \ X) ×ˢ closedBall (0 : V) r :=
    (ae_map_iff hg hS).2 ((ScaledHalfPlane.ae_mem_area X w).and hm)
  rw [Measure.restrict_eq_self_of_ae_mem hm'] at h
  exact h.comp_aemeasurable hg

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {τ : ℂ → U → ℂ} {T : Target}

/-- The coefficients at any arguments are those at arguments with a covector of size one. -/
theorem exists_unit_terms {R ρ : ℝ} (h𝒯 : IsFamily 𝒯)
    (hs : ∀ T ∈ 𝒯, ∀ a : (Phase × Phase × Phase) × ℂ × Vec, a.1.1.2 ≠ 0 → ‖a.1.1.1‖ ≤ R →
      ‖a.2.2‖ ≤ ρ → ∀ c > 0, bothTerms N T.acs (scaleTerms c a) = bothTerms N (T.scale c).acs a)
    (hT : T ∈ 𝒯) {y : Phase × Phase × Phase} (hy : y.1.2 ≠ 0) {t : Set (ℂ × Vec)}
    (hyt : ∀ b ∈ t, (y, b) ∈ pointDomain R ρ) : ∃ T' ∈ 𝒯, ∃ x : Phase × Phase × Phase,
      (∀ b ∈ t, (x, b) ∈ unitDomain R ρ) ∧
        ∀ b ∈ t, bothTerms N T.acs (y, b) = bothTerms N T'.acs (x, b) := by
  have hc : 0 < ‖y.1.2‖ := norm_pos_iff.2 hy
  have hm : ∀ b ∈ t, scaleTerms ‖y.1.2‖⁻¹ (y, b) ∈ unitDomain R ρ := fun b hb =>
    scaleTerms_mem_unitDomain (a := (y, b)) (hyt b hb)
  refine ⟨_, h𝒯.scale_mem T hT _ hc, (scaleTerms ‖y.1.2‖⁻¹ (y, 0)).1, hm, fun b hb => ?_⟩
  have h := hs T hT (scaleTerms ‖y.1.2‖⁻¹ (y, b))
      (norm_pos_iff.1 (one_half_pos.trans (hm b hb).1)) (hm b hb).2.2.1.le
      (hm b hb).2.2.2.2.2.2.le _ hc
  rw [scaleTerms_inv hc.ne'] at h
  exact h

theorem IsTwist.contDiffOn_slice (hτ : IsTwist X C τ) {z : ℂ} (hz : z ∈ upperHalf \ X) :
    ContDiffOn ℝ ∞ (τ z) (ball 0 1) :=
  hτ.contDiffOn.comp (f := fun q => (z, q)) (by fun_prop) fun _ hq => ⟨hz, hq⟩

/-- Bounds for the coefficients along a map as functions of the value and of the unknown that moves
the complex structure of the domain. -/
theorem terms_bounds {R ρ C₁ : ℝ} (h𝒯 : IsFamily 𝒯)
    (hs : ∀ T ∈ 𝒯, ∀ a : (Phase × Phase × Phase) × ℂ × Vec, a.1.1.2 ≠ 0 → ‖a.1.1.1‖ ≤ R →
      ‖a.2.2‖ ≤ ρ → ∀ c > 0, bothTerms N T.acs (scaleTerms c a) = bothTerms N (T.scale c).acs a)
    (hb : ∀ T ∈ 𝒯, ∀ x : Phase × Phase × Phase,
      (∀ b ∈ ball (0 : ℂ) R ×ˢ ball (0 : Vec) ρ, (x, b) ∈ unitDomain R ρ) →
        ∀ b ∈ ball (0 : ℂ) R ×ˢ ball (0 : Vec) ρ,
          DifferentiableAt ℝ (fun b => bothTerms N T.acs (x, b)) b ∧
          ‖bothTerms N T.acs (x, b)‖ ≤ C₁ ∧
          ‖fderiv ℝ (fun b => bothTerms N T.acs (x, b)) b‖ ≤ C₁ ∧
          ∀ b' ∈ ball (0 : ℂ) R ×ˢ ball (0 : Vec) ρ,
            ‖bothTerms N T.acs (x, b') - bothTerms N T.acs (x, b)‖ ≤ C₁ * ‖b' - b‖ ∧
            ‖fderiv ℝ (fun b => bothTerms N T.acs (x, b)) b' -
              fderiv ℝ (fun b => bothTerms N T.acs (x, b)) b‖ ≤ C₁ * ‖b' - b‖)
    (hT : T ∈ 𝒯) {y : Phase × Phase × Phase} (hy : y.1.2 ≠ 0)
    (hyt : ∀ b ∈ ball (0 : ℂ) R ×ˢ ball (0 : Vec) ρ, (y, b) ∈ pointDomain R ρ) (hCR : C < R)
    (hτ : IsTwist X C τ) {z : ℂ} (hz : z ∈ upperHalf \ X) : ∀ p ∈ ball (0 : Vec × U) (min ρ 1),
      DifferentiableAt ℝ (fun p : Vec × U => bothTerms N T.acs (y, τ z p.2, p.1)) p ∧
      ‖bothTerms N T.acs (y, τ z p.2, p.1)‖ ≤ C₁ ∧
      ‖fderiv ℝ (fun p : Vec × U => bothTerms N T.acs (y, τ z p.2, p.1)) p‖ ≤
        C₁ * max C 1 ∧ ∀ p' ∈ ball (0 : Vec × U) (min ρ 1),
          ‖fderiv ℝ (fun p : Vec × U => bothTerms N T.acs (y, τ z p.2, p.1)) p' -
            fderiv ℝ (fun p : Vec × U => bothTerms N T.acs (y, τ z p.2, p.1)) p‖ ≤
              (C₁ * max C 1 * max C 1 + C₁ * max C 1) * ‖p' - p‖ := by
  obtain ⟨T', hT', x, hx, hyx⟩ := exists_unit_terms h𝒯 hs hT hy hyt
  have hF := hb T' hT' x hx
  have hsub : ball (0 : Vec × U) (min ρ 1) ⊆ ball 0 1 := ball_subset_ball (min_le_right _ _)
  have hmem : ∀ p ∈ ball (0 : Vec × U) (min ρ 1),
      (τ z p.2, p.1) ∈ ball (0 : ℂ) R ×ˢ ball (0 : Vec) ρ := fun p hp => by
    have hp' := mem_ball_zero_iff.1 hp
    exact ⟨mem_ball_zero_iff.2 ((hτ.norm_le z hz _ (mem_ball_zero_iff.2
      ((norm_snd_le p).trans_lt (hp'.trans_le (min_le_right _ _))))).trans_lt hCR),
      mem_ball_zero_iff.2 ((norm_fst_le p).trans_lt (hp'.trans_le (min_le_left _ _)))⟩
  have hsw := bounds_swap (E := Vec) (hτ.contDiffOn_slice hz) (hτ.norm_fderiv_le z hz)
    (hτ.norm_fderiv_fderiv_le z hz)
  have hcomp := bounds_comp (F := fun b => bothTerms N T'.acs (x, b))
    (t := ball (0 : ℂ) R ×ˢ ball (0 : Vec) ρ) (C := C₁)
    (fun b hb => ⟨(hF b hb).1, (hF b hb).2.2.1, fun b' hb' => ((hF b hb).2.2.2 b' hb').2⟩)
    (e := fun p : Vec × U => (τ z p.2, p.1)) (s := ball 0 (min ρ 1)) (D := max C 1)
    fun p hp => ⟨hmem p hp, (hsw p (hsub hp)).1, (hsw p (hsub hp)).2.1,
      fun p' hp' => (hsw p (hsub hp)).2.2 p' (hsub hp')⟩
  have heq : ∀ p ∈ ball (0 : Vec × U) (min ρ 1),
      (fun p : Vec × U => bothTerms N T.acs (y, τ z p.2, p.1)) =ᶠ[𝓝 p]
        fun p => bothTerms N T'.acs (x, τ z p.2, p.1) := fun p hp =>
    eventually_of_mem (isOpen_ball.mem_nhds hp) fun p' hp' => hyx _ (hmem p' hp')
  intro p hp
  obtain ⟨h1, -, h3, h4⟩ := hcomp p hp
  refine ⟨h1.congr_of_eventuallyEq (heq p hp), ?_, ?_, fun p' hp' => ?_⟩
  · rw [hyx _ (hmem p hp)]
    exact (hF _ (hmem p hp)).2.1
  · rw [(heq p hp).fderiv_eq]
    exact h3
  · rw [(heq p hp).fderiv_eq, (heq p' hp').fderiv_eq]
    exact h4 p' hp'

theorem IsTwist.continuousOn_fderiv (hτ : IsTwist X C τ) :
    ContinuousOn (fun a : ℂ × U => fderiv ℝ (τ a.1) a.2) ((upperHalf \ X) ×ˢ ball 0 1) := by
  have hS : UniqueDiffOn ℝ ((upperHalf \ X) ×ˢ ball (0 : U) 1) :=
    (ScaledHalfPlane.uniqueDiffOn_upperHalf.inter X.finite_toSet.isClosed.isOpen_compl).prod
      isOpen_ball.uniqueDiffOn
  refine ((hτ.contDiffOn.continuousOn_fderivWithin hS (by simp)).clm_comp
    (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℂ U))).congr fun a ha => ?_
  have h := HasFDerivWithinAt.comp (g := fun a : ℂ × U => τ a.1 a.2) (f := fun q => (a.1, q)) a.2
    (hτ.contDiffOn.differentiableOn (by simp) a ha).hasFDerivWithinAt
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) a.1 a.2).hasFDerivWithinAt
    (s := ball 0 1) fun q hq => ⟨ha.1, hq⟩
  exact (h.hasFDerivAt (isOpen_ball.mem_nhds ha.2)).fderiv

/-- The coefficients along a map are continuous. -/
theorem continuousOn_terms {R ρ : ℝ}
    (hd : ∀ a ∈ pointDomain R ρ, ContDiffAt ℝ ∞ (bothTerms N T.acs) a)
    {α : ℂ → Phase × Phase × Phase} (hα : ContinuousOn α (upperHalf \ X))
    (hαt : ∀ z ∈ upperHalf \ X, ∀ b ∈ ball (0 : ℂ) R ×ˢ ball (0 : Vec) ρ,
      (α z, b) ∈ pointDomain R ρ) (hCR : C < R) (hτ : IsTwist X C τ) :
    ContinuousOn (fun a : ℂ × Vec × U => bothTerms N T.acs (α a.1, τ a.1 a.2.2, a.2.1))
      ((upperHalf \ X) ×ˢ ball 0 (min ρ 1)) ∧
    ContinuousOn (fun a : ℂ × Vec × U =>
        fderiv ℝ (fun p : Vec × U => bothTerms N T.acs (α a.1, τ a.1 p.2, p.1)) a.2)
      ((upperHalf \ X) ×ˢ ball 0 (min ρ 1)) := by
  set S : Set (ℂ × Vec × U) := (upperHalf \ X) ×ˢ ball 0 (min ρ 1)
  have hmem : ∀ a ∈ S, a.2.2 ∈ ball (0 : U) 1 ∧ a.2.1 ∈ ball (0 : Vec) ρ := fun a ha =>
    have hp := mem_ball_zero_iff.1 ha.2
    ⟨mem_ball_zero_iff.2 ((norm_snd_le a.2).trans_lt (hp.trans_le (min_le_right _ _))),
      mem_ball_zero_iff.2 ((norm_fst_le a.2).trans_lt (hp.trans_le (min_le_left _ _)))⟩
  have hS : MapsTo (fun a : ℂ × Vec × U => (a.1, a.2.2)) S ((upperHalf \ X) ×ˢ ball 0 1) :=
    fun a ha => ⟨ha.1, (hmem a ha).1⟩
  have hβ : ContinuousOn (fun a : ℂ × Vec × U => (α a.1, τ a.1 a.2.2, a.2.1)) S :=
    (hα.comp continuousOn_fst fun a ha => ha.1).prodMk
      ((hτ.contDiffOn.continuousOn.comp (by fun_prop) hS).prodMk (by fun_prop))
  have hβt : ∀ a ∈ S, (α a.1, τ a.1 a.2.2, a.2.1) ∈ pointDomain R ρ := fun a ha =>
    hαt _ ha.1 _ ⟨mem_ball_zero_iff.2 ((hτ.norm_le _ ha.1 _ (hmem a ha).1).trans_lt hCR),
      (hmem a ha).2⟩
  have hτd : ContinuousOn (fun a : ℂ × Vec × U => fderiv ℝ (τ a.1) a.2.2) S :=
    hτ.continuousOn_fderiv.comp (by fun_prop) hS
  have hTd : ContinuousOn (fun a : ℂ × Vec × U =>
      fderiv ℝ (bothTerms N T.acs) (α a.1, τ a.1 a.2.2, a.2.1)) S := fun a ha =>
    ContinuousAt.comp_continuousWithinAt (g := fderiv ℝ (bothTerms N T.acs))
      (f := fun a : ℂ × Vec × U => (α a.1, τ a.1 a.2.2, a.2.1))
      ((hd _ (hβt a ha)).fderiv_right (m := ∞) (by simp)).continuousAt (hβ a ha)
  refine ⟨fun a ha => ContinuousAt.comp_continuousWithinAt (g := bothTerms N T.acs)
    (f := fun a : ℂ × Vec × U => (α a.1, τ a.1 a.2.2, a.2.1)) (hd _ (hβt a ha)).continuousAt
      (hβ a ha), ?_⟩
  let E : (U →L[ℝ] ℂ) → Vec × U →L[ℝ] (Phase × Phase × Phase) × ℂ × Vec := fun A =>
    (ContinuousLinearMap.inr ℝ (Phase × Phase × Phase) (ℂ × Vec)).comp
      ((ContinuousLinearMap.inl ℝ ℂ Vec).comp (A.comp (ContinuousLinearMap.snd ℝ Vec U)) +
        (ContinuousLinearMap.inr ℝ ℂ Vec).comp (ContinuousLinearMap.fst ℝ Vec U))
  have hE : ContinuousOn (fun a : ℂ × Vec × U => E (fderiv ℝ (τ a.1) a.2.2)) S :=
    continuousOn_const.clm_comp ((continuousOn_const.clm_comp
      (hτd.clm_comp continuousOn_const)).add continuousOn_const)
  refine (hTd.clm_comp hE).congr fun a ha => HasFDerivAt.fderiv ?_
  have h1 : HasFDerivAt (τ a.1) (fderiv ℝ (τ a.1) a.2.2) a.2.2 :=
    (((hτ.contDiffOn_slice ha.1).contDiffAt (isOpen_ball.mem_nhds (hmem a ha).1)).differentiableAt
      (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun p : Vec × U => (α a.1, τ a.1 p.2, p.1))
      (E (fderiv ℝ (τ a.1) a.2.2)) a.2 := by
    refine ((hasFDerivAt_const (α a.1) a.2).prodMk
      ((h1.comp a.2 hasFDerivAt_snd).prodMk hasFDerivAt_fst)).congr_fderiv ?_
    ext <;> simp [E]
  exact HasFDerivAt.comp (g := bothTerms N T.acs) a.2
    ((hd _ (hβt a ha)).differentiableAt (by simp)).hasFDerivAt h2

/-- **Coefficients** from a function of the points and of the values with bounds for two
derivatives. -/
theorem exists_coefficients_of_bounds {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] {w : ℂ → ℝ}
    {g : ℂ → V → F} {r r' M K : ℝ} (hr : 0 < r) (hr' : r < r') (hM : 0 ≤ M)
    (hg : ∀ z ∈ upperHalf \ X, ∀ p ∈ ball (0 : V) r', DifferentiableAt ℝ (g z) p ∧ ‖g z p‖ ≤ M ∧
      ‖fderiv ℝ (g z) p‖ ≤ M ∧ ∀ p' ∈ ball (0 : V) r',
        ‖fderiv ℝ (g z) p' - fderiv ℝ (g z) p‖ ≤ M * ‖p' - p‖)
    (hc : ContinuousOn (fun a : ℂ × V => g a.1 a.2) ((upperHalf \ X) ×ˢ ball 0 r'))
    (hc' : ContinuousOn (fun a : ℂ × V => fderiv ℝ (g a.1) a.2) ((upperHalf \ X) ×ˢ ball 0 r'))
    (A : F →L[ℝ] V →L[ℝ] V) (B : F →L[ℝ] V) (hA : ‖A‖ ≤ K) (hB : ‖B‖ ≤ K)
    (hLp : MemLp (fun z => B (g z 0)) 4 (area X w)) :
    ∃ c : GLUB.Coefficients (area X w) 4 V, c.radius = r ∧ c.bound = K * M ∧
      (∀ z v, c.a z v = A (g z v)) ∧ ∀ z v, c.b z v = B (g z v) := by
  have hK : 0 ≤ K := (norm_nonneg A).trans hA
  have hsub : closedBall (0 : V) r ⊆ ball 0 r' := closedBall_subset_ball hr'
  have hae := ScaledHalfPlane.ae_mem_area X w
  have hcl : ∀ {G : Type _} [NormedAddCommGroup G] [NormedSpace ℝ G] (P : F →L[ℝ] G),
      ContinuousOn (fun a : ℂ × V => P (g a.1 a.2)) ((upperHalf \ X) ×ˢ closedBall 0 r) ∧
      ContinuousOn (fun a : ℂ × V => P.comp (fderiv ℝ (g a.1) a.2))
        ((upperHalf \ X) ×ˢ closedBall 0 r) := fun P =>
    ⟨(P.continuous.comp_continuousOn hc).mono (prod_mono_right hsub),
      (continuousOn_const.clm_comp hc').mono (prod_mono_right hsub)⟩
  refine ⟨{
    a := fun z v => A (g z v)
    b := fun z v => B (g z v)
    Da := fun z v => A.comp (fderiv ℝ (g z) v)
    Db := fun z v => B.comp (fderiv ℝ (g z) v)
    radius := r
    bound := K * M
    radius_pos := hr
    bound_nonneg := by positivity
    ae_hasFDeriv_a := hae.mono fun z hz v hv => (A.hasFDerivAt.comp v
      (hg z hz v (hsub hv)).1.hasFDerivAt).hasFDerivWithinAt
    ae_hasFDeriv_b := hae.mono fun z hz v hv => (B.hasFDerivAt.comp v
      (hg z hz v (hsub hv)).1.hasFDerivAt).hasFDerivWithinAt
    ae_bound := hae.mono fun z hz v hv => ?_
    ae_lipschitz := hae.mono fun z hz v hv v' hv' => ?_
    aestronglyMeasurable_comp := fun x hx hm => ?_
    memLp_b_zero := hLp }, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · obtain ⟨-, h1, h2, -⟩ := hg z hz v (hsub hv)
    exact ⟨(A.le_opNorm _).trans (mul_le_mul hA h1 (norm_nonneg _) hK),
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hA h2 (norm_nonneg _) hK),
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hB h2 (norm_nonneg _) hK)⟩
  · have h := (hg z hz v' (hsub hv')).2.2.2 v (hsub hv)
    constructor
    · rw [← ContinuousLinearMap.comp_sub, mul_assoc]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hA h (norm_nonneg _) hK)
    · rw [← ContinuousLinearMap.comp_sub, mul_assoc]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hB h (norm_nonneg _) hK)
  · exact ⟨aestronglyMeasurable_comp_area (f := fun a : ℂ × V => A (g a.1 a.2)) (hcl A).1 hx hm,
      aestronglyMeasurable_comp_area (f := fun a : ℂ × V => B (g a.1 a.2)) (hcl B).1 hx hm,
      aestronglyMeasurable_comp_area (f := fun a : ℂ × V => A.comp (fderiv ℝ (g a.1) a.2))
        (hcl A).2 hx hm,
      aestronglyMeasurable_comp_area (f := fun a : ℂ × V => B.comp (fderiv ℝ (g a.1) a.2))
        (hcl B).2 hx hm⟩

/-- **The equation near a map is quasilinear**, with bounds that depend on the size of the map and
of its derivative only. -/
theorem IsRetraction.exists_coefficients (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hN : IsRetraction L N) (C : ℝ) (U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] :
    ∃ ρ > 0, ∃ M : ℝ, ∀ T ∈ 𝒯, ∀ (X : Finset ℂ) (w : ℂ → ℝ) (u : ℂ → Phase) (τ : ℂ → U → ℂ),
      IsMarking X → IsWeight X C w → IsBoundedMap L X C u → IsTwist X C τ →
      MemLp (fun z => lowTerm N T.acs (u z) (scale X z • fderivWithin ℝ u upperHalf z 1)
        (scale X z • fderivWithin ℝ u upperHalf z Complex.I) (τ z 0) 0) 4 (area X w) →
      ∃ c : GLUB.Coefficients (area X w) 4 (Vec × U), c.radius = ρ ∧ c.bound = M ∧
        IsEquation N T.acs X u τ c := by
  obtain ⟨ρ, hρ, hd, hs⟩ := hN.exists_terms h𝒯 hL (|C| + 1)
  obtain ⟨C₁, hC₁, hb⟩ := exists_terms_bounds hd
  have hCR : C < |C| + 1 := (le_abs_self C).trans_lt (lt_add_one _)
  let A : (Vec →L[ℝ] Vec) × Vec →L[ℝ] Vec × U →L[ℝ] Vec × U :=
    (ContinuousLinearMap.prodMapL ℝ Vec Vec U U).comp ((ContinuousLinearMap.fst ℝ _ _).prod 0)
  let B : (Vec →L[ℝ] Vec) × Vec →L[ℝ] Vec × U :=
    (ContinuousLinearMap.inl ℝ Vec U).comp (ContinuousLinearMap.snd ℝ _ _)
  have hr : 0 < min ρ 1 := lt_min hρ one_pos
  set D := max C 1
  have hD : 0 ≤ D := zero_le_one.trans (le_max_right _ _)
  have hM : 0 ≤ C₁ + C₁ * D + C₁ * D * D := by positivity
  refine ⟨min ρ 1 / 2, half_pos hr, max ‖A‖ ‖B‖ * (C₁ + C₁ * D + C₁ * D * D),
    fun T hT X w u τ hX hw hu hτ hm => ?_⟩
  have hmem : ∀ z ∈ upperHalf \ X, ∀ b ∈ ball (0 : ℂ) (|C| + 1) ×ˢ ball (0 : Vec) ρ,
      (pointData X u z, b) ∈ pointDomain (|C| + 1) ρ := fun z hz b hb =>
    hu.mem_pointDomain hz hCR hb
  obtain ⟨hc, hc'⟩ := continuousOn_terms (fun a ha => contDiffAt_terms h𝒯 hd hs hT ha)
    (hu.continuousOn_pointData hX) hmem hCR hτ
  have hg := fun z hz => terms_bounds h𝒯 hs hb hT (hu.fibre_ne_zero z hz) (hmem z hz) hCR hτ hz
  have h1 : C₁ ≤ C₁ + C₁ * D + C₁ * D * D := by
    rw [add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have h2 : C₁ * D ≤ C₁ + C₁ * D + C₁ * D * D := by
    rw [add_right_comm]
    exact le_add_of_nonneg_left (by positivity)
  have h3 : C₁ * D * D + C₁ * D ≤ C₁ + C₁ * D + C₁ * D * D := by
    rw [add_comm, add_assoc]
    exact le_add_of_nonneg_left hC₁
  obtain ⟨c, hcr, hcM, hca, hcb⟩ := exists_coefficients_of_bounds (w := w)
    (g := fun z (p : Vec × U) => bothTerms N T.acs (pointData X u z, τ z p.2, p.1)) (half_pos hr)
    (half_lt_self hr) hM (fun z hz p hp => ⟨(hg z hz p hp).1, (hg z hz p hp).2.1.trans h1,
      (hg z hz p hp).2.2.1.trans h2, fun p' hp' => ((hg z hz p hp).2.2.2 p' hp').trans
        (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))⟩) hc hc' A B (le_max_left _ _)
    (le_max_right _ _) ((ContinuousLinearMap.inl ℝ Vec U).comp_memLp' hm)
  exact ⟨c, hcr, hcM, fun z _ v _ => hca z v, fun z _ v _ => hcb z v⟩

end KnotContact
