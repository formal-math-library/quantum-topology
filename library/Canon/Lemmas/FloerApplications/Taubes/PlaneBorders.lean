/-
The equation at the origin as a framing along the hyperboloid plane.
-/
import Canon.Lemmas.FloerApplications.Taubes.FramingAlgebra
import Canon.Lemmas.FloerApplications.Taubes.PlaneFields
import Canon.Lemmas.FloerApplications.Taubes.PlaneTransport

/-!
# The border at the origin

Along a translate of the plane the first coordinate at the origin frames the deformed operator
whenever some border of the same index does, and whenever the switch is radial.  The complex linear
part is bijective, so the empty border frames it.

## Main results

* `FarFloer.Taubes.HyperboloidPlane.originBorder`: the border.
* `FarFloer.Taubes.HyperboloidPlane.isFraming_originBorder_of_framing`,
  `isFraming_originBorder_of_radial`: when it is a framing.
* `FarFloer.Taubes.HyperboloidPlane.isFraming_empty`: the empty border.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter EmbeddedContact EmbeddedContact.Hyperboloid
open Manifold3.RadialForm (Space3)
open SingularInstanton (Border relSign)

noncomputable section

namespace FarFloer.Taubes.HyperboloidPlane

open PlaneChart

/-- Targets form a space. -/
theorem IsPlaneTarget.combination {f g : ℂ → ℂ} (hf : IsPlaneTarget f) (hg : IsPlaneTarget g)
    (r : ℝ) : IsPlaneTarget fun w => f w + (r : ℂ) * g w := by
  obtain ⟨hs, δ, hδ, C, hC⟩ := hf
  obtain ⟨ks, ε, hε, D, hD⟩ := hg
  refine ⟨hs.add (contDiff_const.mul ks), min δ ε, lt_min hδ hε, |C| + |r| * |D|, fun w => ?_⟩
  have h1 : ∀ {a c : ℝ}, min δ ε ≤ a → c * Real.exp (-a * Real.log (size w)) / size w ≤
      |c| * Real.exp (-min δ ε * Real.log (size w)) / size w := fun {a c} ha =>
    div_le_div_of_nonneg_right (mul_le_mul (le_abs_self c) (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (neg_le_neg ha) (log_size_nonneg w))) (Real.exp_pos _).le
        (abs_nonneg c)) (size_pos w).le
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, add_mul, add_div, mul_assoc |r|,
    mul_div_assoc |r|]
  exact add_le_add ((hC w).trans (h1 (min_le_left _ _)))
    (mul_le_mul_of_nonneg_left ((hD w).trans (h1 (min_le_right _ _))) (abs_nonneg r))

theorem isPlaneSection_zero : IsPlaneSection fun _ => 0 :=
  ⟨contDiff_const, 1, one_pos, 0, fun w => by simp⟩

theorem isPlaneTarget_zero : IsPlaneTarget fun _ => 0 :=
  ⟨contDiff_const, 1, one_pos, 0, fun w => by simp⟩

theorem switchedEquation_zero (β : ℂ → ℝ) (w : ℂ) :
    switchedEquation β (fun _ => 0) w = 0 := by
  simp [switchedEquation, planeEquation]

theorem switchedEquation_smul (β : ℂ → ℝ) {h : ℂ → ℂ} (hh : Differentiable ℝ h) (r : ℝ) (w : ℂ) :
    switchedEquation β (fun x => (r : ℂ) * h x) w = (r : ℂ) * switchedEquation β h w := by
  simpa [switchedEquation_zero] using
    switchedEquation_combination β (differentiable_const (0 : ℂ)) hh r w

theorem IsPlaneSection.const_mul {h : ℂ → ℂ} (hh : IsPlaneSection h) (r : ℝ) :
    IsPlaneSection fun w => (r : ℂ) * h w := by
  simpa using isPlaneSection_zero.combination hh r

variable {ι : Type} {u : ι → Parametrisation Space3} (P : ∀ k, PlaneChart (u k))

theorem sectionOf_zero : sectionOf P (fun _ => (0 : ℂ)) = 0 := by
  simpa using sectionOf_smul P 0 fun _ => (0 : ℂ)

theorem formOf_zero : formOf P (fun _ => (0 : ℂ)) = 0 := by
  rw [← zero_smul ℝ (formOf P fun _ => (0 : ℂ)), ← formOf_smul]
  simp

variable [Unique ι]

/-- The first coordinate at the origin. -/
abbrev originBorder : Border (SectionAlong u) (FormAlong u) :=
  ⟨0, 1, Fin.elim0, fun η _ => (η default ((P default).point 0)).1, 0⟩

theorem originBorder_Q (h : ℂ → ℂ) (i : Fin (originBorder P).n) :
    (originBorder P).Q (sectionOf P h) i = normalScale 0 * (h 0).re := by
  show (sectionOf P h default ((P default).point 0)).1 = _
  rw [sectionOf_of_mem P h ((P default).point_mem 0), (P default).coord_point]
  simp [planeVector, normal₁, normal₂, size_zero]

theorem mem_normalForms_originBorder (i : Fin (originBorder P).n) :
    (fun η => (originBorder P).Q η i) ∈ normalForms u :=
  ⟨default, (P default).point 0, (P default).point_mem 0,
    ContinuousLinearMap.fst ℝ ℝ Space3, rfl⟩

/-- The deformed operator in the coordinate. -/
theorem normalOperator_eq_switched [∀ k, T2Space (u k).Domain]
    (β : (k : ι) → (u k).Domain → ℝ) {h : ℂ → ℂ} (hh : IsPlaneSection h) :
    normalOperator form adaptedStructure u β (sectionOf P h) =
      formOf P (switchedEquation (fun w => β default ((P default).point w)) h) :=
  normalOperator_sectionOf P β (hh.1.differentiable (by simp))

variable [∀ k, T2Space (u k).Domain]

/-- The admitted sections as a space. -/
def sectionSpace : Submodule ℝ (SectionAlong u) where
  carrier := normalSections form adaptedStructure u
  add_mem' {a b} ha hb := by
    obtain ⟨h, hh, rfl⟩ := (mem_normalSections_iff P a).1 ha
    obtain ⟨k, hk, rfl⟩ := (mem_normalSections_iff P b).1 hb
    exact (mem_normalSections_iff P _).2
      ⟨_, hh.combination hk 1, by simp [← sectionOf_add]⟩
  zero_mem' := (mem_normalSections_iff P _).2 ⟨_, isPlaneSection_zero, (sectionOf_zero P).symm⟩
  smul_mem' c a ha := by
    obtain ⟨h, hh, rfl⟩ := (mem_normalSections_iff P a).1 ha
    exact (mem_normalSections_iff P _).2 ⟨_, isPlaneSection_zero.combination hh c,
      by simp [← sectionOf_smul]⟩

theorem mem_sectionSpace {η : SectionAlong u} :
    η ∈ sectionSpace P ↔ ∃ h, IsPlaneSection h ∧ η = sectionOf P h :=
  mem_normalSections_iff P η

theorem sectionOf_mem {h : ℂ → ℂ} (hh : IsPlaneSection h) : sectionOf P h ∈ sectionSpace P :=
  (mem_sectionSpace P).2 ⟨h, hh, rfl⟩

variable [∀ k, IsManifold 𝓘(ℂ) ω (u k).Domain]

/-- The admitted forms as a space. -/
def targetSpace : Submodule ℝ (FormAlong u) where
  carrier := normalTargets form adaptedStructure u
  add_mem' {a b} ha hb := by
    obtain ⟨f, hf, rfl⟩ := (mem_normalTargets_iff P a).1 ha
    obtain ⟨g, hg, rfl⟩ := (mem_normalTargets_iff P b).1 hb
    exact (mem_normalTargets_iff P _).2 ⟨_, hf.combination hg 1, by simp [← formOf_add]⟩
  zero_mem' := (mem_normalTargets_iff P _).2 ⟨_, isPlaneTarget_zero, (formOf_zero P).symm⟩
  smul_mem' c a ha := by
    obtain ⟨f, hf, rfl⟩ := (mem_normalTargets_iff P a).1 ha
    exact (mem_normalTargets_iff P _).2 ⟨_, isPlaneTarget_zero.combination hf c,
      by simp [← formOf_smul]⟩

theorem mem_targetSpace {g : FormAlong u} :
    g ∈ targetSpace P ↔ ∃ f, IsPlaneTarget f ∧ g = formOf P f :=
  mem_normalTargets_iff P g

omit [∀ k, IsManifold 𝓘(ℂ) ω (u k).Domain] in
theorem isLinearMap_normalOperator (β : (k : ι) → (u k).Domain → ℝ) :
    IsLinearMap ℝ fun η : sectionSpace P => normalOperator form adaptedStructure u β η := by
  constructor
  · rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨h, hh, rfl⟩ := (mem_sectionSpace P).1 ha
    obtain ⟨k, hk, rfl⟩ := (mem_sectionSpace P).1 hb
    show normalOperator _ _ u β (sectionOf P h + sectionOf P k) =
      normalOperator _ _ u β (sectionOf P h) + normalOperator _ _ u β (sectionOf P k)
    rw [← sectionOf_add, show (fun w => h w + k w) = fun w => h w + ((1 : ℝ) : ℂ) * k w by simp,
      normalOperator_eq_switched P β (hh.combination hk 1), normalOperator_eq_switched P β hh,
      normalOperator_eq_switched P β hk, ← formOf_add]
    refine congrArg _ (funext fun w => ?_)
    rw [switchedEquation_combination _ (hh.1.differentiable (by simp))
      (hk.1.differentiable (by simp))]
    simp
  · rintro c ⟨a, ha⟩
    obtain ⟨h, hh, rfl⟩ := (mem_sectionSpace P).1 ha
    show normalOperator _ _ u β (c • sectionOf P h) = c • normalOperator _ _ u β (sectionOf P h)
    rw [← sectionOf_smul, normalOperator_eq_switched P β (hh.const_mul c),
      normalOperator_eq_switched P β hh, ← formOf_smul]
    exact congrArg _ (funext fun w =>
      switchedEquation_smul _ (hh.1.differentiable (by simp)) c w)

omit [∀ k, IsManifold 𝓘(ℂ) ω (u k).Domain] in
/-- The bordered equation at the origin. -/
theorem extend_originBorder_iff (β : (k : ι) → (u k).Domain → ℝ) {h f : ℂ → ℂ}
    (hh : IsPlaneSection h) (p : Fin 0 → ℝ) (y : Fin 1 → ℝ) :
    Border.extend (normalOperator form adaptedStructure u β) (originBorder P).ψ (originBorder P).Q
        (originBorder P).M (sectionOf P h, p) = (formOf P f, y) ↔
      (∀ w, switchedEquation (fun w => β default ((P default).point w)) h w = f w) ∧
        normalScale 0 * (h 0).re = y 0 := by
  have h0 : ∑ j, p j • (originBorder P).ψ j = 0 := Finset.sum_eq_zero fun j _ => j.elim0
  have h1 : (originBorder P).M.mulVec p = 0 := funext fun i => by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun j _ => j.elim0
  simp only [Border.extend, h0, h1, add_zero, Prod.mk.injEq,
    normalOperator_eq_switched P β hh]
  refine and_congr ⟨fun e w => congrFun (formOf_injective P e) w, fun e => congrArg _ (funext e)⟩
    ⟨fun e => (originBorder_Q P h _).symm.trans (congrFun e 0), fun e => funext fun i => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact (originBorder_Q P h _).trans e

/-- Existence and uniqueness give the framing. -/
theorem isFraming_originBorder (β : (k : ι) → (u k).Domain → ℝ)
    (huniq : ∀ h, IsPlaneSection h → (h 0).re = 0 →
      (∀ w, switchedEquation (fun w => β default ((P default).point w)) h w = 0) → h = 0)
    (hex : ∀ f, IsPlaneTarget f → ∀ y : ℝ, ∃ h, IsPlaneSection h ∧ (h 0).re = y ∧
      ∀ w, switchedEquation (fun w => β default ((P default).point w)) h w = f w) :
    (originBorder P).IsFraming (normalOperator form adaptedStructure u β)
      (normalSections form adaptedStructure u) (normalTargets form adaptedStructure u)
      (normalForms u) := by
  refine ⟨fun j => j.elim0, mem_normalForms_originBorder P, fun a _ b _ => funext fun i => rfl,
    fun c a _ => funext fun i => rfl, fun g hg y => ?_⟩
  obtain ⟨f, hf, rfl⟩ := (mem_normalTargets_iff P g).1 hg
  obtain ⟨h, hh, h0, heq⟩ := hex f hf (y 0 / normalScale 0)
  have hs := (normalScale_pos 0).ne'
  refine ⟨(sectionOf P h, Fin.elim0), ⟨sectionOf_mem P hh,
    (extend_originBorder_iff P β hh _ y).2 ⟨heq, by rw [h0]; field_simp⟩⟩, fun x hx => ?_⟩
  obtain ⟨k, hk, e⟩ := (mem_normalSections_iff P x.1).1 hx.1
  obtain ⟨a, p⟩ := x
  subst e
  obtain ⟨keq, k0⟩ := (extend_originBorder_iff P β hk p y).1 hx.2
  have := huniq _ (hh.sub hk) (by
    simp only [Complex.sub_re, h0, ← k0]
    field_simp
    ring) fun w => by rw [switchedEquation_sub _ hh hk, heq, keq, sub_self]
  refine Prod.ext ?_ (funext fun j => j.elim0)
  show sectionOf P k = sectionOf P h
  exact congrArg _ (funext fun w => (sub_eq_zero.1 (congrFun this w)).symm)

/-- A radial switch is framed by the equation at the origin. -/
theorem isFraming_originBorder_of_radial (β : (k : ι) → (u k).Domain → ℝ) {R : ℝ}
    (hb : IsSwitch (fun w => β default ((P default).point w)) R)
    (hrad : ∀ s t, β default ((P default).point (phase (-s) (-t))) =
      β default ((P default).point (phase (-s) 0))) :
    (originBorder P).IsFraming (normalOperator form adaptedStructure u β)
      (normalSections form adaptedStructure u) (normalTargets form adaptedStructure u)
      (normalForms u) :=
  isFraming_originBorder P β (fun _ hh h0 heq => hb.eq_zero hh h0 heq)
    fun _ hf y => hb.exists_solution hrad hf y

/-- A switch whose operator has a framing of index one is framed by the equation at the origin. -/
theorem isFraming_originBorder_of_framing (β : (k : ι) → (u k).Domain → ℝ) {R : ℝ}
    (hb : IsSwitch (fun w => β default ((P default).point w)) R)
    {g : Border (SectionAlong u) (FormAlong u)}
    (hg : g.IsFraming (normalOperator form adaptedStructure u β)
      (normalSections form adaptedStructure u) (normalTargets form adaptedStructure u)
      (normalForms u)) (hidx : g.n = g.m + 1) :
    (originBorder P).IsFraming (normalOperator form adaptedStructure u β)
      (normalSections form adaptedStructure u) (normalTargets form adaptedStructure u)
      (normalForms u) := by
  refine isFraming_of_injective (U0 := sectionSpace P) (T0 := targetSpace P)
    (isLinearMap_normalOperator P β) hg ?_ (fun j => j.elim0) (mem_normalForms_originBorder P)
    (fun a _ b _ => funext fun i => rfl) (fun c a _ => funext fun i => rfl) fun x hx he => ?_
  · show 1 + g.m = g.n + 0
    omega
  obtain ⟨h, hh, e⟩ := (mem_sectionSpace P).1 hx
  obtain ⟨a, p⟩ := x
  subst e
  obtain ⟨heq, h0⟩ := (extend_originBorder_iff P β hh p 0).1 (he.trans (by rw [formOf_zero P]; rfl))
  have := hb.eq_zero hh ((mul_eq_zero.1 h0).resolve_left (normalScale_pos 0).ne') heq
  subst this
  exact Prod.ext (sectionOf_zero P) (funext fun j => j.elim0)

/-- The kernel that a framing at the origin gives. -/
theorem exists_kernel_of_framing (β : (k : ι) → (u k).Domain → ℝ)
    (hG : (originBorder P).IsFraming (normalOperator form adaptedStructure u β)
      (normalSections form adaptedStructure u) (normalTargets form adaptedStructure u)
      (normalForms u)) :
    ∃ k, IsPlaneSection k ∧ (k 0).re = 1 ∧
      ∀ w, switchedEquation (fun w => β default ((P default).point w)) k w = 0 := by
  obtain ⟨⟨a, p⟩, ⟨ha, he⟩, -⟩ := hG.2.2.2.2 _ ((mem_normalTargets_iff P _).2
    ⟨_, isPlaneTarget_zero, rfl⟩) fun _ => normalScale 0
  obtain ⟨k, hk, rfl⟩ := (mem_normalSections_iff P a).1 ha
  obtain ⟨keq, k0⟩ := (extend_originBorder_iff P β hk p _).1 he
  exact ⟨k, hk, mul_left_cancel₀ (normalScale_pos 0).ne' (k0.trans (mul_one _).symm), keq⟩

/-! ### The complex linear part -/

/-- Multiplication by `i` commutes with the Cauchy-Riemann equation. -/
theorem switchedEquation_one_I {h : ℂ → ℂ} (hh : Differentiable ℝ h) (w : ℂ) :
    switchedEquation (fun _ => 1) (fun x => Complex.I * h x) w =
      Complex.I * switchedEquation (fun _ => 1) h w := by
  have e : fderiv ℝ (fun x => Complex.I * h x) w = Complex.I • fderiv ℝ h w :=
    ((hh w).hasFDerivAt.const_mul _).fderiv
  rw [switchedEquation_one, switchedEquation_one, e]
  simp only [smul_apply, smul_eq_mul]
  ring

include P

/-- The empty border frames the complex linear part. -/
theorem isFraming_empty :
    Border.IsFraming
      (⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ : Border (SectionAlong u) (FormAlong u))
      (normalOperator form adaptedStructure u 1) (normalSections form adaptedStructure u)
      (normalTargets form adaptedStructure u) (normalForms u) := by
  refine ⟨fun j => j.elim0, fun i => i.elim0, fun a _ b _ => funext fun i => i.elim0,
    fun c a _ => funext fun i => i.elim0, fun g hg y => ?_⟩
  obtain ⟨f, hf, rfl⟩ := (mem_normalTargets_iff P g).1 hg
  obtain ⟨h, hh, heq⟩ := exists_dbar_solution hf
  have e : ∀ k, IsPlaneSection k → ∀ p : Fin 0 → ℝ,
      Border.extend (normalOperator form adaptedStructure u 1)
        (Fin.elim0 : Fin 0 → FormAlong u) (fun _ => Fin.elim0) (0 : Matrix (Fin 0) (Fin 0) ℝ)
        (sectionOf P k, p) = (formOf P f, y) ↔
          ∀ w, switchedEquation (fun _ => 1) k w = f w := fun k hk p => by
    simp only [Border.extend, normalOperator_eq_switched P 1 hk, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, Prod.mk.injEq]
    exact ⟨fun e w => congrFun (formOf_injective P e.1) w,
      fun e => ⟨congrArg _ (funext e), funext fun i => i.elim0⟩⟩
  refine ⟨(sectionOf P h, Fin.elim0), ⟨sectionOf_mem P hh, (e h hh _).2 heq⟩, ?_⟩
  rintro ⟨a, p⟩ ⟨ha, hx⟩
  obtain ⟨k, hk, rfl⟩ := (mem_normalSections_iff P a).1 ha
  have := eq_zero_of_dbar (hh.sub hk) fun w => by
    rw [switchedEquation_sub _ hh hk, heq, (e k hk p).1 hx w, sub_self]
  exact Prod.ext (congrArg (sectionOf P) (funext fun w => (sub_eq_zero.1 (congrFun this w)).symm))
    (funext fun j => j.elim0)

end FarFloer.Taubes.HyperboloidPlane

end
