/-
The sign of the translates of the hyperboloid plane.
-/
import Canon.Lemmas.FloerApplications.Taubes.PlaneComplexBorders
import Canon.Lemmas.FloerApplications.Taubes.PlaneReadings
import Canon.Lemmas.FloerApplications.Taubes.PlaneStandard

/-!
# The sign of the plane

For the data of the circle every translate of the plane has the sign minus one.  One border, the
first coordinate at the origin, frames every operator of the family.  At the first it agrees with
translation; at the other it is opposite to the framing of the end, since the kernel there keeps a
positive real part out to the switch, and a complex framing does not change the sign, since its
bordered solutions tend to those of the Cauchy-Riemann equation.

## Main results

* `FarFloer.Taubes.HyperboloidPlane.hasCurrentSign_translate`: the sign.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter EmbeddedContact EmbeddedContact.Hyperboloid
open Manifold3.RadialForm (Space3)
open SingularInstanton (Border relSign TransportSign)

noncomputable section

namespace FarFloer.Taubes.HyperboloidPlane

open PlaneChart

/-- A decaying section decays exponentially on the cylinder. -/
theorem IsPlaneSection.exists_exp_decay {h : ℂ → ℂ} (hh : IsPlaneSection h) :
    ∃ c > 0, ∃ C : ℝ, ∀ s t, ‖h (phase (-s) (-t))‖ ≤ C * Real.exp (-c * s) := by
  obtain ⟨-, δ, hδ, C, hC⟩ := hh
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0)
    simpa [size_zero] using this
  refine ⟨δ * (2 * Real.pi), by positivity, C, fun s t => (hC _).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0)⟩
  nlinarith [le_log_size s t]

/-- **Solutions that vanish at the reading** tend to those of the Cauchy-Riemann equation. -/
theorem exists_solution_close {ℓ c κ : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c) (hκ : 0 < κ) : ∃ K : ℝ,
    ∀ {β : ℂ → ℝ} {R C s t : ℝ} {h h' k : ℂ → ℂ}, IsFarSwitch β R ℓ → IsPlaneSection h →
      IsPlaneSection h' → IsPlaneSection k → (k 0).re = 1 →
      (∀ w, switchedEquation β k w = 0) → (∀ w, ‖k w‖ ≤ 2) → R - ℓ ≤ s →
      κ ≤ (k (phase (-s) (-t))).re →
      (∀ w, switchedEquation β h w = switchedEquation (fun _ => 1) h' w) →
      (h (phase (-s) (-t))).re = 0 →
      (∀ s t, ‖h' (phase (-s) (-t))‖ ≤ C * Real.exp (-c * s)) →
      ∀ w, ‖h w - h' w‖ ≤ K * (C * Real.exp (-(c / 2) * (R - ℓ))) := by
  obtain ⟨K, hK, hKb⟩ := exists_response_bound hℓ hc
  refine ⟨(K + 1) / κ * 2 + K,
    fun {β R C s t h h' k} hβ hh hh' hk hk0 hkeq hk2 hs hκk heq h0 hC w => ?_⟩
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 0)
  set E := C * Real.exp (-(c / 2) * (R - ℓ))
  set r := (h 0).re - (h' 0).re
  have hb := hKb hβ hh hh' hk hk0 hkeq heq hC
  set x := phase (-s) (-t)
  have hx : ‖h' x‖ ≤ E := (hC s t).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
    have := sub_nonneg.2 hβ.length_le
    nlinarith)) hC0)
  have hr : |r| * κ ≤ (K + 1) * E := by
    have e := (Complex.abs_re_le_norm _).trans (hb x)
    simp only [Complex.sub_re, Complex.re_ofReal_mul, h0] at e
    have e2 := (Complex.abs_re_le_norm _).trans hx
    have e3 : |r * (k x).re| ≤ (K + 1) * E := by
      obtain ⟨a, b⟩ := abs_le.1 e
      obtain ⟨a', b'⟩ := abs_le.1 e2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos (hκ.trans_le hκk)] at e3
    exact (mul_le_mul_of_nonneg_left hκk (abs_nonneg r)).trans e3
  have e : h w - h' w = (h w - h' w - (r : ℂ) * k w) + (r : ℂ) * k w := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (add_le_add (hb w) (mul_le_mul_of_nonneg_left (hk2 w) (abs_nonneg r))).trans ?_
  have : |r| ≤ (K + 1) / κ * E := by rw [div_mul_eq_mul_div, le_div_iff₀ hκ]; exact hr
  nlinarith

/-- The translate has one component. -/
@[reducible] def componentUnique (c : ℝ) : Unique ↥(translate c planeCurrent).support where
  default := ⟨(fun q : ℝ × Space3 => (q.1 + c, q.2)) '' range planeFun, by
    simp [translate, planeCurrent]⟩
  uniq k := by
    have h := k.2
    simp only [translate, planeCurrent, Finsupp.mapDomain_single] at h
    exact Subtype.ext (Finset.mem_singleton.1 (Finsupp.support_single_subset h))

section Family

variable {ι : Type} [Unique ι] {u : ι → Parametrisation Space3} [∀ k, CompactSpace (u k).Domain]
  [∀ k, T2Space (u k).Domain] [∀ k, IsManifold 𝓘(ℂ) ω (u k).Domain]
  (P : ∀ k, PlaneChart (u k)) {p : (u default).Domain} {lab : EndLabels u}

/-- The operators of the family at the time `T`. -/
abbrev familyOperator (lab : EndLabels u) (T r : ℝ) : SectionAlong u → FormAlong u :=
  normalOperator form adaptedStructure u (lab.switchFunction T r)

omit [∀ k, CompactSpace (u k).Domain] in
/-- Translation at the origin. -/
theorem relSign_translation_origin {β : (k : ι) → (u k).Domain → ℝ}
    (hβ : ∀ w, β default ((P default).point w) = 0) {b : Border (SectionAlong u) (FormAlong u)}
    (hb : b.IsFraming (normalOperator form adaptedStructure u β)
      (normalSections form adaptedStructure u) (normalTargets form adaptedStructure u)
      (normalForms u))
    (hG : (originBorder P).IsFraming (normalOperator form adaptedStructure u β)
      (normalSections form adaptedStructure u) (normalTargets form adaptedStructure u)
      (normalForms u))
    (hm : b.m = 0 ∧ b.n = 1) (hpos : IsPositiveOnTranslation form adaptedStructure u b) :
    relSign (normalOperator form adaptedStructure u β) (normalSections form adaptedStructure u)
      (normalTargets form adaptedStructure u) (normalForms u) b (originBorder P) = 1 := by
  have hk := isPlaneSection_translationCoefficient
  have hD : normalOperator form adaptedStructure u β (sectionOf P translationCoefficient) = 0 := by
    rw [normalOperator_eq_switched P β hk, show switchedEquation
      (fun w => β default ((P default).point w)) translationCoefficient = fun _ => 0 from
        funext fun w => by simp [switchedEquation, hβ, planeEquation_translationCoefficient],
      formOf_zero]
  have hk1 : sectionOf P translationCoefficient ≠ 0 := fun h0 => by
    have := congrFun (sectionOf_injective P (h0.trans (sectionOf_zero P).symm)) 0
    simp [translationCoefficient, size_zero] at this
  rw [IsPositiveOnTranslation, translationField_eq P] at hpos
  let i₀ : Fin b.n := ⟨0, by omega⟩
  refine (relSign_one_equation (U0 := sectionSpace P) (T0 := targetSpace P)
    (isLinearMap_normalOperator P β) hb hG hm ⟨rfl, rfl⟩ (sectionOf_mem P hk) hD hk1 i₀
    (0 : Fin 1)).trans ?_
  rw [originBorder_Q P, sign_pos]
  · rfl
  refine mul_pos (hpos i₀) (mul_pos (normalScale_pos 0) ?_)
  rw [translationCoefficient, Complex.ofReal_re, size_zero]
  positivity

include P

/-- **No choices give another sign than minus one.** -/
theorem eq_neg_one_of_carriesWithSign (hp : (u default).punctures = {p})
    (hσ : lab.sign default p = 1) {b cb : Border (SectionAlong u) (FormAlong u)}
    (hb : IsTranslationBorder form adaptedStructure u b)
    (hc : IsComplexNormalFraming form adaptedStructure u cb) {σ : ℤ} (hσu : σ ≠ 0)
    (hglue : lab.CarriesWithSign Hyperbolic.orientationData [] [⟨default, p⟩] b cb σ) : σ = -1 := by
  classical
  obtain ⟨T₀, hT⟩ := hglue
  obtain ⟨hbm, hbn, hbf, hbpos⟩ := hb
  obtain ⟨A, ψ, Q, M, rfl, hA, hdet⟩ := exists_det_pos P hc
  obtain ⟨-, -, -, -, -, -, -, hcf⟩ := hc
  choose f hf hψ using fun j : Fin A => (mem_normalTargets_iff P (ψ j)).1 (hcf.1 j)
  choose h' hh' hh'eq using fun j => exists_dbar_solution (hf j)
  choose δ hδ C hC using fun j => (hh' j).exists_exp_decay
  have hlim : ∀ i, ∃ l : ℂ →L[ℝ] ℝ, ∃ w, ∀ h, Q (sectionOf P h) i = l (h w) := fun i => by
    obtain ⟨k, z, hz, l, hl⟩ := hcf.2.1 i
    refine ⟨l.comp (normalFrame ((P k).coord z)), (P k).coord z, fun h => ?_⟩
    refine (congrFun hl _).trans ?_
    rw [sectionOf_of_mem P h hz]
    rfl
  choose l x hl using hlim
  obtain ⟨d, ℓ, K, T₁, hℓ, hswitch⟩ := (P default).exists_endSwitch hp
  obtain ⟨K₂, -, hker⟩ := exists_kernel_close hℓ
  set κ := Real.exp (-(2 * Real.pi * ℓ)) / 2
  have hκ : 0 < κ := by positivity
  choose K₃ hclose using fun j => exists_solution_close hℓ (hδ j) hκ
  -- the bounds tend to zero
  have htend : Tendsto (fun T => fun i j =>
      ‖l i‖ * (K₃ j * (C j * Real.exp (-(δ j / 2) * (T + d - ℓ))))) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    simp only [Pi.zero_apply]
    have h1 : Tendsto (fun T => -(δ j / 2) * (T + d - ℓ)) atTop atBot :=
      (tendsto_atTop_add_const_right _ _
        (tendsto_atTop_add_const_right _ _ tendsto_id)).const_mul_atTop_of_neg
        (by linarith [hδ j])
    simpa using
      (((Real.tendsto_exp_atBot.comp h1).const_mul (C j)).const_mul (K₃ j)).const_mul ‖l i‖
  have hεlim : Tendsto (fun T => K₂ * (K * Real.exp (-(2 * Real.pi * T)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => -(2 * Real.pi * T)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop Real.two_pi_pos)
    simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul K).const_mul K₂
  set N : Matrix (Fin A) (Fin A) ℝ := M - Matrix.of fun i j => Q (sectionOf P (h' j)) i
  have hN : 0 < N.det := hdet h' hh' fun j => by rw [funext (hh'eq j), ← hψ]
  obtain ⟨η, hη, hball⟩ : ∃ η > 0, ∀ N' : Matrix (Fin A) (Fin A) ℝ,
      (∀ i j, |N' i j - N i j| < η) → 0 < N'.det := by
    have hcont : Continuous fun N' : Fin A → Fin A → ℝ => (Matrix.of N').det :=
      continuous_id.matrix_det
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1
      (hcont.continuousAt.eventually (lt_mem_nhds (show 0 < (Matrix.of (N : Fin A → Fin A → ℝ)).det
        from hN)))
    exact ⟨η, hη, fun N' hN' => h ((dist_pi_lt_iff hη).2 fun i =>
      (dist_pi_lt_iff hη).2 fun j => hN' i j)⟩
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (((hεlim.eventually (gt_mem_nhds (lt_min hκ one_pos))).and
    ((eventually_all.2 fun i => eventually_all.2 fun j =>
      ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 htend i) j).eventually (gt_mem_nhds hη))))).and
    (eventually_ge_atTop (max T₀ T₁)))
  obtain ⟨⟨hεT, hclT⟩, hTT⟩ := hT₂ T₂ le_rfl
  set T := T₂
  obtain ⟨hfar, ⟨β', hβ', hrad, hnear⟩, hsite⟩ := hswitch T ((le_max_right _ _).trans hTT)
  obtain ⟨hz, s, t, hw, hs, hs'⟩ := hsite (-lab.turn default p)
  set e : Σ k, (u k).Domain := ⟨default, p⟩
  have htr := hT T ((le_max_left _ _).trans hTT)
  have hsw : ∀ r w, lab.switchFunction T r default ((P default).point w) =
      r * (P default).endSwitch p T w := fun r w => switchFunction_point P hp hσ r w
  have hswr : ∀ r ∈ Icc (0 : ℝ) 1, IsSwitch
      (fun w => lab.switchFunction T r default ((P default).point w)) (T + d) := fun r hr => by
    simp only [hsw]
    exact hfar.toIsSwitch.const_mul hr.1 hr.2
  have htr' : TransportSign (familyOperator lab T) (sectionSpace P : Set (SectionAlong u))
      (targetSpace P : Set (FormAlong u)) (normalForms u) b
      (Border.append (⟨A, A, ψ, Q, M⟩ : Border (SectionAlong u) (FormAlong u))
        (⟨0, 1, Fin.elim0, endForm lab e T, 0⟩ : Border (SectionAlong u) (FormAlong u))) σ := by
    rw [← endBorder_eq lab e T]
    exact htr
  obtain ⟨-, hfr⟩ := exists_framing_of_transportSign htr' hσu
  have hG : ∀ r ∈ Icc (0 : ℝ) 1, (originBorder P).IsFraming (familyOperator lab T r)
      (normalSections form adaptedStructure u) (normalTargets form adaptedStructure u)
      (normalForms u) := fun r hr => by
    obtain ⟨g, hg, hgi⟩ := hfr r hr
    exact isFraming_originBorder_of_framing P _ (hswr r hr) hg (by omega)
  have hlin := fun r (_ : r ∈ Icc (0 : ℝ) 1) =>
    isLinearMap_normalOperator P (lab.switchFunction T r)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set D := familyOperator lab T 1
  have hσeq := transportSign_eq_mul hlin htr' hσu (by show 1 + b.m = b.n + 0; omega) hG
  have hσ' := hσu
  rw [hσeq, mul_ne_zero_iff] at hσ'
  have hb0 := (SingularInstanton.isFraming_of_relSign_ne_zero hσ'.1).1
  have hcE := (SingularInstanton.isFraming_of_relSign_ne_zero hσ'.2).2.1
  have h1σ : relSign (familyOperator lab T 0) (sectionSpace P : Set (SectionAlong u))
      (targetSpace P : Set (FormAlong u)) (normalForms u) b (originBorder P) = 1 :=
    relSign_translation_origin P (β := lab.switchFunction T 0) (fun w => by simp [hsw]) hb0
      (hG 0 h01) ⟨hbm, hbn⟩ hbpos
  rw [hσeq, h1σ, one_mul]
  -- the other end
  have hβ1 : (fun w => lab.switchFunction T 1 default ((P default).point w)) =
      (P default).endSwitch p T := funext fun w => by rw [hsw, one_mul]
  obtain ⟨k, hk, hk0, hkeq⟩ := exists_kernel_of_framing P _ (hG 1 h11)
  rw [hβ1] at hkeq
  obtain ⟨hkle, hkge⟩ := hker hfar hβ' hrad hnear hk hk0 hkeq
  have hkκ : κ ≤ (k (phase (-s) (-t))).re := by
    have := hkge s t hs'
    have := (lt_min_iff.1 hεT).1
    simp only [κ] at *
    linarith
  have hk2 : ∀ w, ‖k w‖ ≤ 2 := fun w => by
    have := hkle w
    have := (lt_min_iff.1 hεT).2
    linarith
  obtain ⟨hE, hGE⟩ := relSign_origin_end P (lab := lab) (T := T) (e := e)
    (β := lab.switchFunction T 1) hσ hz (cylinderPoint_ne_zero s t) hw.symm (hG 1 h11)
    (fun h hh h0 heq => (hswr 1 h11).eq_zero hh h0 heq) hk hk0 (by rw [hβ1]; exact hkeq)
    (hκ.trans_le hkκ)
  refine (SingularInstanton.relSign_mul (U0 := sectionSpace P) (T0 := targetSpace P) (hlin 1 h11)
    (hG 1 h11) hE hcE rfl (by show 1 + (A + 0) = (A + 1) + 0; omega)).symm.trans ?_
  refine (congrArg₂ (· * ·) hGE ((SingularInstanton.relSign_comm (U0 := sectionSpace P)
    (T0 := targetSpace P) (hlin 1 h11)).trans ((relSign_append_equation (hlin 1 h11) hA hE
      hcE).trans ?_))).trans (mul_one (-1 : ℤ))
  rw [sign_pos]
  · rfl
  refine hball _ fun i j => ?_
  set sol := Border.solve D (sectionSpace P : Set (SectionAlong u)) Fin.elim0 (endForm lab e T)
    (0 : Matrix (Fin 1) (Fin 0) ℝ) (ψ j, 0)
  obtain ⟨hsol, hsoleq⟩ : sol.1 ∈ sectionSpace P ∧ Border.extend D Fin.elim0 (endForm lab e T)
      (0 : Matrix (Fin 1) (Fin 0) ℝ) sol = (ψ j, 0) :=
    Border.solve_spec (hE.2.2.2.2 _ (hcf.1 j) 0).exists
  obtain ⟨h, hh, he⟩ := (mem_sectionSpace P).1 hsol
  have h1 := congrArg Prod.fst hsoleq
  have h2 := congrFun (congrArg Prod.snd hsoleq) 0
  simp [Border.extend, he, D, normalOperator_eq_switched P _ hh] at h1 h2
  rw [hψ j, hβ1] at h1
  have heq : ∀ w, switchedEquation ((P default).endSwitch p T) h w =
      switchedEquation (fun _ => 1) (h' j) w := fun w => by
    rw [congrFun (formOf_injective P h1) w, hh'eq]
  have h0 : (h (phase (-s) (-t))).re = 0 := by
    rw [endForm_sectionOf P (lab := lab) (e := e) (T := T) hσ hz (cylinderPoint_ne_zero s t)
      hw.symm] at h2
    exact (mul_eq_zero.1 h2).resolve_left
      (neg_ne_zero.2 (div_pos (normalScale_pos _) (Real.sqrt_pos.2 two_pos)).ne')
  have hd := hclose j hfar hh (hh' j) hk hk0 hkeq hk2 hs hkκ heq h0 (hC j) (x i)
  have hcl := hclT i j
  simp only [Matrix.sub_apply, Matrix.of_apply, N]
  rw [show Q sol.1 i = Q (sectionOf P h) i by rw [he], hl, hl, sub_sub_sub_cancel_left, ← map_sub,
    ← Real.norm_eq_abs]
  refine lt_of_le_of_lt
    (((l i).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) hcl
  rw [norm_sub_rev]
  exact hd

omit [∀ k, CompactSpace (u k).Domain] in
/-- Positivity of the border at the origin on translation. -/
theorem isTranslationBorder_origin :
    IsTranslationBorder form adaptedStructure u (originBorder P) := by
  refine ⟨rfl, rfl, isFraming_originBorder_of_radial P 0
    ⟨contDiff_const, fun _ => ⟨le_rfl, zero_le_one⟩, le_rfl, fun _ _ _ => rfl⟩ fun _ _ => rfl,
    fun i => ?_⟩
  rw [translationField_eq P, originBorder_Q P]
  refine mul_pos (normalScale_pos 0) ?_
  rw [translationCoefficient, Complex.ofReal_re, size_zero]
  positivity

/-- **The switches that depend on the modulus transport with the sign minus one.** -/
theorem carriesWithSign_neg_one (hp : (u default).punctures = {p})
    (hσ : lab.sign default p = 1)
    (hstd : ∀ s t, (P default).point (phase (-s) (-t)) ∈ (chartAt ℂ p).source ∧
      (endCoordinate (u default) p 1 ((P default).point (phase (-s) (-t)))).re = s) :
    lab.CarriesWithSign Hyperbolic.orientationData [] [⟨default, p⟩] (originBorder P)
      (⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ : Border (SectionAlong u) (FormAlong u)) (-1) := by
  classical
  obtain ⟨d, ℓ, K, T₁, -, hswitch⟩ := (P default).exists_endSwitch hp
  refine ⟨T₁, fun T hT => ?_⟩
  obtain ⟨hfar, -, hsite⟩ := hswitch T hT
  obtain ⟨hz, s, t, hw, -, -⟩ := hsite (-lab.turn default p)
  set e : Σ k, (u k).Domain := ⟨default, p⟩
  have hsw : ∀ r w, lab.switchFunction T r default ((P default).point w) =
      r * (P default).endSwitch p T w := fun r w => switchFunction_point P hp hσ r w
  have hswr : ∀ r ∈ Icc (0 : ℝ) 1, IsSwitch
      (fun w => lab.switchFunction T r default ((P default).point w)) (T + d) := fun r hr => by
    simp only [hsw]
    exact hfar.toIsSwitch.const_mul hr.1 hr.2
  have hrad : ∀ r s t, lab.switchFunction T r default ((P default).point (phase (-s) (-t))) =
      lab.switchFunction T r default ((P default).point (phase (-s) 0)) := fun r s t => by
    have h0 := hstd s 0
    rw [neg_zero] at h0
    simp [hsw, PlaneChart.endSwitch, (hstd s t).1, (hstd s t).2, h0.1, h0.2]
  have hG : ∀ r ∈ Icc (0 : ℝ) 1, (originBorder P).IsFraming (familyOperator lab T r)
      (normalSections form adaptedStructure u) (normalTargets form adaptedStructure u)
      (normalForms u) := fun r hr =>
    isFraming_originBorder_of_radial P _ (hswr r hr) (hrad r)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hlin : ∀ r ∈ Icc (0 : ℝ) 1, SingularInstanton.IsLinearOn (familyOperator lab T r)
      (sectionSpace P : Set (SectionAlong u)) (targetSpace P : Set (FormAlong u)) := fun r _ =>
    ⟨⟨sectionSpace P, rfl, isLinearMap_normalOperator P _⟩, targetSpace P, rfl⟩
  -- the solutions move continuously
  have hcont : ∀ g ∈ targetSpace P, ∀ y : Fin (originBorder P).n → ℝ,
      ContinuousOn (fun r => (Border.solve (familyOperator lab T r)
        (sectionSpace P : Set (SectionAlong u)) (originBorder P).ψ
        (originBorder P).Q (originBorder P).M (g, y)).2) (Icc 0 1) ∧
      ∀ q ∈ normalForms u, ContinuousOn (fun r => q (Border.solve (familyOperator lab T r)
        (sectionSpace P : Set (SectionAlong u)) (originBorder P).ψ (originBorder P).Q
        (originBorder P).M (g, y)).1) (Icc 0 1) := by
    intro g hg y
    obtain ⟨f, hf, rfl⟩ := (mem_targetSpace P).1 hg
    have hex : ∀ r : Icc (0 : ℝ) 1, ∃ h, IsPlaneSection h ∧ (h 0).re = y 0 / normalScale 0 ∧
        ∀ w, switchedEquation
          (fun w => lab.switchFunction T r.1 default ((P default).point w)) h w = f w :=
      fun r => (hswr _ r.2).exists_solution (hrad _) hf _
    choose h hh h0 heq using hex
    have hsol : ∀ r : Icc (0 : ℝ) 1, Border.solve (familyOperator lab T r.1)
        (sectionSpace P : Set (SectionAlong u)) (originBorder P).ψ (originBorder P).Q
        (originBorder P).M (formOf P f, y) = (sectionOf P (h r), Fin.elim0) := fun r =>
      Border.solve_eq ((hG _ r.2).2.2.2.2 _ hg y) ⟨sectionOf_mem P (hh r),
        (extend_originBorder_iff P _ (hh r) _ y).2 ⟨heq r, by
          rw [h0 r]; field_simp [(normalScale_pos 0).ne']⟩⟩
    refine ⟨(continuousOn_const (c := (Fin.elim0 : Fin 0 → ℝ))).congr fun r hr =>
      congrArg Prod.snd (hsol ⟨r, hr⟩), ?_⟩
    rintro q ⟨k, z, hzi, φ, rfl⟩
    obtain ⟨K', hK', hb⟩ := exists_continuity_bound hfar.nonneg
    have hval : ∀ x : ℂ, Continuous fun r : Icc (0 : ℝ) 1 => h r x := fun x => by
      refine continuous_iff_continuousAt.2 fun r₀ => ?_
      obtain ⟨-, δ, hδ, C, hC⟩ := hh r₀
      have hA : ∀ w, ‖h r₀ w‖ ≤ |C| := fun w => (hC w).trans
        ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
          (mul_le_of_le_one_right (abs_nonneg C) (Real.exp_le_one_iff.2 (by
            nlinarith [log_size_nonneg w]))))
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
        (fun r => hb (hswr _ r.2) (hswr _ r₀.2) (hh r) (hh r₀) ((h0 r).trans (h0 r₀).symm)
          (fun w => (heq r w).trans (heq r₀ w).symm) (ε := |r.1 - r₀.1|) (fun w => by
            rw [hsw, hsw, ← sub_mul, abs_mul]
            refine mul_le_of_le_one_right (abs_nonneg _) ?_
            obtain ⟨a, b⟩ := hfar.mem w
            rwa [abs_of_nonneg a]) hA x) ?_)
      have hc : Continuous fun r : Icc (0 : ℝ) 1 => K' * (|r.1 - r₀.1| * |C|) :=
        continuous_const.mul (((continuous_subtype_val.sub continuous_const).abs).mul
          continuous_const)
      simpa using hc.tendsto r₀
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    refine (φ.continuous.comp ((normalFrame ((P k).coord z)).continuous.comp
      (hval ((P k).coord z)))).congr fun r => ?_
    simp only [Function.comp_apply, Set.domRestrict_apply, hsol r, sectionOf_of_mem P (h r) hzi,
      normalFrame_apply]
  have htr := transportSign_of_framing (f0 := originBorder P)
    (f1 := Border.append (⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ :
      Border (SectionAlong u) (FormAlong u)) (lab.endBorder Hyperbolic.orientationData e T))
    hlin hG hcont
  -- the values at the two ends
  obtain ⟨k, hk, hk0, hkeq⟩ := exists_kernel_of_framing P _ (hG 1 h11)
  obtain ⟨k', hk', hk'eq, hk'0, hk'pos, -⟩ := (hswr 1 h11).exists_kernel (hrad 1)
  have hke : k = fun w => ((k' 0).re⁻¹ : ℂ) * k' w := by
    set r := (k' 0).re⁻¹
    have := (hswr 1 h11).eq_zero (hk.combination hk' (-r)) (by
      simp [r, hk0]; field_simp; ring) fun w => by
      rw [switchedEquation_combination _ (hk.1.differentiable (by simp))
        (hk'.1.differentiable (by simp)), hkeq, hk'eq]
      simp
    funext w
    have hw := congrFun this w
    simp [r] at hw ⊢
    linear_combination hw
  have hkpos : 0 < (k (phase (-s) (-t))).re := by
    rw [hke, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    exact mul_pos (inv_pos.2 hk'0) (hk'pos _ (cylinderPoint_ne_zero s t))
  obtain ⟨hE, hGE⟩ := relSign_origin_end P (lab := lab) (T := T) (e := e)
    (β := lab.switchFunction T 1) hσ hz (cylinderPoint_ne_zero s t) hw.symm (hG 1 h11)
    (fun _ hh h0 heq => (hswr 1 h11).eq_zero hh h0 heq) hk hk0 hkeq hkpos
  have hap : Border.append (⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ :
      Border (SectionAlong u) (FormAlong u)) (lab.endBorder Hyperbolic.orientationData e T) =
      (⟨0, 1, Fin.elim0, endForm lab e T, 0⟩ : Border (SectionAlong u) (FormAlong u)) := by
    rw [endBorder_eq]
    refine congrArg (fun z => (⟨0, 1, z⟩ : Border (SectionAlong u) (FormAlong u)))
      (Prod.ext (funext fun j => j.elim0) (Prod.ext (funext fun η => funext fun i => ?_)
        (Matrix.ext fun i j => j.elim0)))
    exact (congrFun (Fin.append_left_nil (fun j : Fin 0 => j.elim0) (endForm lab e T η) rfl)
      i).trans
      (congrArg (endForm lab e T η) (Subsingleton.elim (α := Fin 1) _ i))
  rw [hap] at htr
  show TransportSign (familyOperator lab T) (sectionSpace P : Set (SectionAlong u))
    (targetSpace P : Set (FormAlong u)) (normalForms u) (originBorder P)
    (Border.append (⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ :
      Border (SectionAlong u) (FormAlong u)) (lab.endBorder Hyperbolic.orientationData e T)) (-1)
  rw [hap]
  have h0 : relSign (familyOperator lab T 0) (sectionSpace P : Set (SectionAlong u))
      (targetSpace P : Set (FormAlong u)) (normalForms u) (originBorder P) (originBorder P) = 1 :=
    relSign_translation_origin P (β := lab.switchFunction T 0) (fun w => by simp [hsw]) (hG 0 h01)
      (hG 0 h01) ⟨rfl, rfl⟩ (isTranslationBorder_origin P).2.2.2
  exact (congrArg₂ (· * ·) h0 hGE).trans (one_mul (-1 : ℤ)) ▸ htr

end Family

/-- An end at the circle, covered once, can be matched with the parametrisation of the data. -/
theorem exists_turn {v : Parametrisation Space3} {q : v.Domain}
    (h : v.IsEnd form q 1 (range circle) 1) :
    ∃ τ : ℝ, ∀ W ∈ 𝓝ˢ (diagonal Space3), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      ((v.map (v.endPoint q 1 (r, t))).2, circle (2 * Real.pi * (t + τ))) ∈ W := by
  obtain ⟨-, γ, T, c, hγ, hran, -, hW⟩ := h
  obtain ⟨a, ha⟩ : γ 0 ∈ range circle := hran ▸ mem_range_self 0
  have he : ∀ x, γ x = circle (x + a) := fun x => by
    have e : γ = fun t => flow t (γ 0) :=
      Manifold3.Reeb.trajectory_eq isContactForm_form isReebFlow_flow hγ.2.1
        (isReebFlow_flow.2.2 (γ 0)) (t₀ := 0) (isReebFlow_flow.2.1 (γ 0)).symm
    rw [e, ← ha]
    exact flow_circle x a
  have hper : Function.Periodic γ (2 * Real.pi) := fun x => by
    rw [he, he, show x + 2 * Real.pi + a = x + a + 2 * Real.pi by ring]
    exact isReebOrbit_circle.2.2.1 _
  have hper' : Function.Periodic circle T := fun x => by
    have h1 := hγ.2.2.1 (x - a)
    rw [he, he, sub_add_eq_add_sub, sub_add_cancel, sub_add_cancel] at h1
    exact h1
  have hT : T = 2 * Real.pi := by
    rcases lt_trichotomy T (2 * Real.pi) with hlt | heq | hgt
    · exact absurd (isReebOrbit_circle.2.2.2 ⟨hγ.1.le, hlt⟩ ⟨le_rfl, Real.two_pi_pos⟩ hper'.eq)
        hγ.1.ne'
    · exact heq
    · exact absurd (hγ.2.2.2 ⟨Real.two_pi_pos.le, hgt⟩ ⟨le_rfl, hγ.1⟩ hper.eq) Real.two_pi_pos.ne'
  refine ⟨(c + a) / (2 * Real.pi), fun W hWn => (hW W hWn).mono fun r hr t => ?_⟩
  have h1 := hr t
  rw [he, hT, Nat.cast_one, one_mul, show c + 2 * Real.pi * t + a =
    2 * Real.pi * (t + (c + a) / (2 * Real.pi)) by field_simp; ring] at h1
  exact h1

/-- **The sign of the translates of the plane** for the data of the circle is minus one. -/
theorem hasCurrentSign_translate (c : ℝ) :
    HasCurrentSign Hyperbolic.orientationData (Finsupp.single (range circle) 1) 0
      (translate c planeCurrent) (-1) := by
  classical
  let inst := componentUnique c
  refine ⟨isGivenSign_iff.2 ⟨isUnit_one.neg, ?_⟩, fun σ hgiven => ?_⟩
  · obtain ⟨u, hu, himm, hstd⟩ := exists_standard_parametrisation c
    have : ∀ k, CompactSpace (u k).Domain := fun k => (hu.isCurve k).1
    have : ∀ k, T2Space (u k).Domain := fun k => (hu.isCurve k).2.1
    have : ∀ k, IsManifold 𝓘(ℂ) ω (u k).Domain := fun k => (hu.isCurve k).2.2.2.1
    choose P p hp hend using fun k => exists_planeChart_of_parametrises hu k
    obtain ⟨τ, hτ⟩ := exists_turn (hend default)
    let lab : EndLabels u := fun _ _ => (1, range circle, 1, τ)
    have hmem : ∀ {e : Σ k, (u k).Domain}, e.2 ∈ (u e.1).punctures → e = ⟨default, p default⟩ := by
      rintro ⟨k, z⟩ hz
      obtain rfl := Unique.eq_default k
      obtain rfl : z = p default := Finset.mem_singleton.1 (hp default ▸ hz)
      rfl
    refine ⟨u, hu, himm, lab, [], [⟨default, p default⟩], originBorder (fun k => (P k).some),
      ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩, ⟨fun k z hz => ?_,
        ⟨List.nodup_nil, fun e => ⟨fun h => (List.not_mem_nil h).elim, fun h => ?_⟩,
          List.Pairwise.nil⟩,
        ⟨List.nodup_singleton _, fun e => ⟨fun h => ?_, fun h => ?_⟩, List.pairwise_singleton _ _⟩⟩,
      isTranslationBorder_origin _, isComplexNormalFraming_empty (fun k => (P k).some),
      carriesWithSign_neg_one _ (hp default) rfl fun s t => ?_⟩
    · obtain rfl := Unique.eq_default k
      obtain rfl : z = p default := Finset.mem_singleton.1 (hp default ▸ hz)
      refine ⟨hend default, fun φ hφ x hx W hW => (hτ W hW).mono fun r hr t => ?_⟩
      obtain rfl : x = circle 0 := (Option.some_injective _ hx).symm
      rw [eq_flow hφ, flow_circle]
      simpa [lab, EndLabels.cover, EndLabels.turn, EndLabels.sign, EndLabels.orbit,
        Hyperbolic.orientationData] using hr t
    · exact absurd h.2 (by decide : (1 : ℤˣ) ≠ -1)
    · obtain rfl := List.mem_singleton.1 h
      exact ⟨hp default ▸ Finset.mem_singleton_self _, rfl⟩
    · exact List.mem_singleton.2 (hmem h.1)
    · exact hstd default (p default) (hp default ▸ Finset.mem_singleton_self _) _ s t
  · obtain ⟨hσ, u, hu, himm, lab, neg, pos, b, cb, ⟨hlab, hneg, hpos⟩, hb, hc, hglue⟩ :=
      isGivenSign_iff.1 hgiven
    have : ∀ k, CompactSpace (u k).Domain := fun k => (hu.isCurve k).1
    have : ∀ k, T2Space (u k).Domain := fun k => (hu.isCurve k).2.1
    have : ∀ k, IsManifold 𝓘(ℂ) ω (u k).Domain := fun k => (hu.isCurve k).2.2.2.1
    choose P p hp hend using fun k => exists_planeChart_of_parametrises hu k
    have hsign : ∀ e : Σ k, (u k).Domain, e.2 ∈ (u e.1).punctures →
        lab.sign e.1 e.2 = 1 ∧ e = ⟨default, p default⟩ := by
      rintro ⟨k, z⟩ hz
      obtain rfl := Unique.eq_default k
      obtain rfl : z = p default := Finset.mem_singleton.1 (hp default ▸ hz)
      exact ⟨(hlab _ _ hz).1.sign_unique (hend default), rfl⟩
    have hs := (hsign ⟨default, p default⟩ (hp default ▸ Finset.mem_singleton_self _)).1
    obtain rfl : neg = [] := List.eq_nil_iff_forall_not_mem.2 fun e he => by
      obtain ⟨h1, h2⟩ := (hneg.2.1 e).1 he
      exact absurd ((hsign e h1).1.symm.trans h2) (by decide)
    obtain rfl : pos = [⟨default, p default⟩] := by
      have hin := (hpos.2.1 ⟨default, p default⟩).2 ⟨hp default ▸ Finset.mem_singleton_self _, hs⟩
      refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup hpos.1 (List.nodup_singleton _)).2
        fun e => ⟨fun he => List.mem_singleton.2 (hsign e ((hpos.2.1 e).1 he).1).2, fun he => ?_⟩)
      exact List.mem_singleton.1 he ▸ hin
    exact eq_neg_one_of_carriesWithSign (fun k => (P k).some) (hp default) hs hb hc hσ.ne_zero hglue

end FarFloer.Taubes.HyperboloidPlane

end
