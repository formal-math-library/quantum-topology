/-
Equations of surfaces in the product of the line and the 3-sphere.
-/
import Canon.InstantonFloer.Cobordism
import Canon.Lemmas.InstantonFloer.LeftInvariant
import Canon.Lemmas.InstantonFloer.SubmersionZeros

/-!
# Equations of surfaces in `ℝ × S³`

The tangent plane of a surface `S` at one of its points is the kernel of the differential of an
equation of `S`, and does not depend on the equation.  If a smooth field `J` of endomorphisms with
square `-1` carries the tangent planes of `S` into themselves, then `S` has near each of its points
an equation whose differential is complex linear for `J` at the points of `S`.

## Main results

* `surfaceDeriv_eq_fderiv`, `contDiffOn_surfaceDeriv`: derivatives along the frame.
* `IsSurfaceFunctionOn.surfaceDeriv_eq_zero`: tangent planes.
* `IsSurface.isAlmostComplex`: surfaces that are complex curves.
* `exists_surfaceFunction_complex`: an equation whose differential is complex linear.
-/

open scoped Quaternion ContDiff Topology ComplexConjugate
open Set Filter Matrix

noncomputable section

namespace SingularInstanton

/-- The radial projection of `ℝ × ℍ` to `ℝ × S³`. -/
def toCylinder (p : ℝ × ℍ[ℝ]) : ℝ × ℍ[ℝ] := (p.1, ‖p.2‖⁻¹ • p.2)

/-- The points over the set `U` of points of `ℝ × S³`. -/
def overCylinder (U : Set (ℝ × ℍ[ℝ])) : Set (ℝ × ℍ[ℝ]) := {p | p.2 ≠ 0 ∧ toCylinder p ∈ U}

theorem toCylinder_of_norm_eq_one {p : ℝ × ℍ[ℝ]} (hp : ‖p.2‖ = 1) : toCylinder p = p := by
  simp [toCylinder, hp]

theorem norm_toCylinder {p : ℝ × ℍ[ℝ]} (hp : p.2 ≠ 0) : ‖(toCylinder p).2‖ = 1 :=
  norm_inv_norm_smul hp

theorem contDiffOn_toCylinder : ContDiffOn ℝ ∞ toCylinder {p | p.2 ≠ 0} := fun p hp =>
  (contDiffAt_fst.prodMk ((contDiffAt_inv_norm_smul hp).comp p contDiffAt_snd)).contDiffWithinAt

theorem isOpen_overCylinder {U : Set (ℝ × ℍ[ℝ])} (hU : IsOpen U) : IsOpen (overCylinder U) :=
  contDiffOn_toCylinder.continuousOn.isOpen_inter_preimage
    (isOpen_ne.preimage continuous_snd) hU

theorem toCylinder_mem {U : Set (ℝ × ℍ[ℝ])} {p : ℝ × ℍ[ℝ]} (hp : p ∈ overCylinder U) :
    toCylinder p ∈ overCylinder U := by
  have h := norm_toCylinder hp.1
  refine ⟨fun h0 => by simp [h0] at h, ?_⟩
  rw [toCylinder_of_norm_eq_one h]
  exact hp.2

/-- The vector at a point of `ℝ × ℍ` with given components. -/
def ofComponents (p : ℝ × ℍ[ℝ]) (c : Fin 4 → ℝ) : ℝ × ℍ[ℝ] :=
  (c 0, ∑ k : Fin 3, c k.succ • (p.2 * imUnit k))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative along the frame from the extension that is constant on rays. -/
theorem surfaceDeriv_eq_fderiv {f : ℝ → ℍ[ℝ] → F} {p : ℝ × ℍ[ℝ]} (hp : ‖p.2‖ = 1)
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℍ[ℝ] => f q.1 (‖q.2‖⁻¹ • q.2)) p) (c : Fin 4 → ℝ) :
    surfaceDeriv f p c =
      fderiv ℝ (fun q : ℝ × ℍ[ℝ] => f q.1 (‖q.2‖⁻¹ • q.2)) p (ofComponents p c) := by
  set g := fun q : ℝ × ℍ[ℝ] => f q.1 (‖q.2‖⁻¹ • q.2)
  have h1 : HasDerivAt (fun s => f s p.2) (fderiv ℝ g p (1, 0)) p.1 := by
    refine (HasFDerivAt.comp_hasDerivAt p.1 (l := g) hf.hasFDerivAt
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).congr_of_eventuallyEq
        (.of_forall fun s => ?_)
    simp [g, hp]
  have h2 (a : Fin 3) : frameDeriv a (f p.1) p.2 = fderiv ℝ g p (0, p.2 * imUnit a) := by
    rw [← frameDeriv_radial a (f p.1) hp]
    exact frameDeriv_eq_of_hasFDerivAt a
      (HasFDerivAt.comp p.2 (g := g) hf.hasFDerivAt (hasFDerivAt_prodMk_right _ _))
  have h3 : ofComponents p c =
      c 0 • ((1, 0) : ℝ × ℍ[ℝ]) + ∑ a : Fin 3, c a.succ • ((0, p.2 * imUnit a) : ℝ × ℍ[ℝ]) := by
    refine Prod.ext ?_ ?_ <;> simp [ofComponents, Prod.fst_sum, Prod.snd_sum]
  rw [surfaceDeriv, h1.deriv, h3]
  simp only [h2, map_add, map_smul, map_sum]

/-- Derivatives of smooth functions along smooth vector fields are smooth. -/
theorem contDiffOn_surfaceDeriv {U : Set (ℝ × ℍ[ℝ])} (hU : IsOpen U) {f : ℝ → ℍ[ℝ] → F}
    (hf : ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => f q.1 (‖q.2‖⁻¹ • q.2)) (overCylinder U))
    {c : ℝ × ℍ[ℝ] → Fin 4 → ℝ} (hc : ContDiffOn ℝ ∞ c (overCylinder U)) :
    ContDiffOn ℝ ∞ (fun p => surfaceDeriv f (toCylinder p) (c p)) (overCylinder U) := by
  have hO := isOpen_overCylinder hU
  have h1 := hf.fderiv_of_isOpen hO (m := ∞) (by simp)
  have hN : ContDiffOn ℝ ∞ toCylinder (overCylinder U) :=
    contDiffOn_toCylinder.mono fun p hp => hp.1
  have h2 : ContDiffOn ℝ ∞ (fun p => ofComponents (toCylinder p) (c p)) (overCylinder U) := by
    have h3 (μ : Fin 4) : ContDiffOn ℝ ∞ (fun p => c p μ) (overCylinder U) :=
      contDiffOn_pi.1 hc μ
    exact (h3 0).prodMk (ContDiffOn.sum fun k _ =>
      (h3 k.succ).smul ((contDiff_snd.comp_contDiffOn hN).mul contDiffOn_const))
  refine ((h1.comp hN fun p hp => toCylinder_mem hp).clm_apply h2).congr fun p hp => ?_
  exact surfaceDeriv_eq_fderiv (norm_toCylinder hp.1)
    ((hf.differentiableOn (by simp)).differentiableAt (hO.mem_nhds (toCylinder_mem hp))) _

/-- **The tangent plane of a surface** does not depend on the equation. -/
theorem IsSurfaceFunctionOn.surfaceDeriv_eq_zero {S U U' : Set (ℝ × ℍ[ℝ])} {ζ ζ' : ℝ → ℍ[ℝ] → ℂ}
    (hζ : IsSurfaceFunctionOn S U ζ) (hζ' : IsSurfaceFunctionOn S U' ζ') {p : ℝ × ℍ[ℝ]}
    (hp : ‖p.2‖ = 1) (hS : p ∈ S) (hU : p ∈ U) (hU' : p ∈ U') {c : Fin 4 → ℝ}
    (h : surfaceDeriv ζ p c = 0) : surfaceDeriv ζ' p c = 0 := by
  have hp0 : toCylinder p = p := toCylinder_of_norm_eq_one hp
  have hp2 : p.2 ≠ 0 := fun h0 => by simp [h0] at hp
  have ho := (isOpen_overCylinder hζ.1).mem_nhds (⟨hp2, by rwa [hp0]⟩ : p ∈ overCylinder U)
  have ho' := (isOpen_overCylinder hζ'.1).mem_nhds (⟨hp2, by rwa [hp0]⟩ : p ∈ overCylinder U')
  have hg := hζ.2.1.contDiffAt ho
  have hE := hζ'.2.1.contDiffAt ho'
  have hg1 := hg.differentiableAt (by simp)
  have hE1 := hE.differentiableAt (by simp)
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have e (f : ℝ → ℍ[ℝ] → ℂ) : f p.1 (‖p.2‖⁻¹ • p.2) = f p.1 p.2 := by
    rw [hp, _root_.inv_one, one_smul]
  have h0 : ζ p.1 p.2 = 0 := (hζ.2.2.1 p.1 p.2 hp hU).2 hS
  have h0' : ζ' p.1 p.2 = 0 := (hζ'.2.2.1 p.1 p.2 hp hU').2 hS
  obtain ⟨C, -, hC⟩ := exists_norm_sub_le_of_zeros (hg.of_le h2) (hE.of_le h2)
    (fun z => by
      obtain ⟨d, hd⟩ := hζ.2.2.2 p ⟨hS, hU⟩ z
      exact ⟨_, (surfaceDeriv_eq_fderiv hp hg1 d).symm.trans hd⟩) ((e ζ).trans h0) (by
      filter_upwards [ho, ho'] with q hq hq' hz
      have h1 := norm_toCylinder hq.1
      exact (hζ'.2.2.1 _ _ h1 hq'.2).2 ((hζ.2.2.1 _ _ h1 hq.2).1 hz))
  obtain ⟨O, hO, hCO⟩ := eventually_smallSets.1 hC
  rw [surfaceDeriv_eq_fderiv hp hg1] at h
  rw [surfaceDeriv_eq_fderiv hp hE1]
  set v := ofComponents p c
  have hl : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hd {f : ℝ × ℍ[ℝ] → ℂ} (hf : DifferentiableAt ℝ f p) :
      HasDerivAt (fun s : ℝ => f (p + s • v)) (fderiv ℝ f p v) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (l := f) 0 ?_ hl
    simpa using hf.hasFDerivAt
  have h3 := hd hg1
  rw [h, hasDerivAt_iff_isLittleO] at h3
  refine (hd hE1).unique (hasDerivAt_iff_isLittleO.2 ?_)
  simp only [zero_smul, add_zero, smul_zero, sub_zero, e, h0, h0'] at h3 ⊢
  refine Asymptotics.IsBigO.trans_isLittleO (.of_bound C ?_) h3
  filter_upwards [hl.continuousAt.preimage_mem_nhds (by simpa using hO)] with s hs
  exact (hCO O subset_rfl _ hs _ hs).1

/-- **A surface is a complex curve** of a smooth almost complex structure if near each of its points
it has an equation whose tangent plane there is carried into itself. -/
theorem IsSurface.isAlmostComplex {S : Set (ℝ × ℍ[ℝ])} {J : Gram4} (hS : IsSurface S)
    (hJ : ∀ μ ν, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => J p.1 (‖p.2‖⁻¹ • p.2) μ ν) {p | p.2 ≠ 0})
    (hsq : ∀ t x, ‖x‖ = 1 → J t x * J t x = -1) (hpos : ∀ t x, ‖x‖ = 1 → IsPositive (J t x))
    (h : ∀ p ∈ S, ∃ U ζ, p ∈ U ∧ IsSurfaceFunctionOn S U ζ ∧ ∀ c : Fin 4 → ℝ,
      surfaceDeriv ζ p c = 0 → surfaceDeriv ζ p ((J p.1 p.2).mulVec c) = 0) :
    IsAlmostComplex S J := by
  refine ⟨hS, hJ, hsq, hpos, fun U ζ hζ p ⟨hp, hpU⟩ c hc => ?_⟩
  obtain ⟨U', ζ', hU', hζ', h'⟩ := h p hp
  exact hζ'.surfaceDeriv_eq_zero hζ (hS.1 p hp) hp hU' hpU
    (h' c (hζ.surfaceDeriv_eq_zero hζ' (hS.1 p hp) hp hpU hU' hc))

/-- The real linear map of the plane that carries `ε` to `1` and `δ` to `i`. -/
def planeMap (ε δ : ℂ) : ℂ →L[ℝ] ℂ :=
  ((2 * (conj ε * δ).im : ℝ) : ℂ)⁻¹ • ((conj ε + Complex.I * conj δ) • ContinuousLinearMap.id ℝ ℂ -
    (ε + Complex.I * δ) • (Complex.conjCLE : ℂ →L[ℝ] ℂ))

theorem planeMap_apply (ε δ z : ℂ) : planeMap ε δ z = ((2 * (conj ε * δ).im : ℝ) : ℂ)⁻¹ *
    ((conj ε + Complex.I * conj δ) * z - (ε + Complex.I * δ) * conj z) := rfl

/-- The value at a combination. -/
theorem planeMap_add {ε δ : ℂ} (h : (conj ε * δ).im ≠ 0) (r s : ℝ) :
    planeMap ε δ (r • ε + s • δ) = r + s * Complex.I := by
  have h1 : ((2 * (conj ε * δ).im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero h
  rw [planeMap_apply, inv_mul_eq_iff_eq_mul₀ h1]
  apply Complex.ext <;> simp <;> ring

/-- Each number is the combination that its value gives. -/
theorem planeMap_eq {ε δ : ℂ} (h : (conj ε * δ).im ≠ 0) (z : ℂ) :
    (planeMap ε δ z).re • ε + (planeMap ε δ z).im • δ = z := by
  obtain ⟨r, s, rfl⟩ : ∃ r s : ℝ, r • ε + s • δ = z := by
    refine ⟨(conj z * δ).im / (conj ε * δ).im, (conj ε * z).im / (conj ε * δ).im, ?_⟩
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;>
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h] <;> ring
  rw [planeMap_add h]
  simp

/-- The map of the plane depends smoothly on the two numbers. -/
theorem contDiffAt_planeMap {q : ℂ × ℂ} (h : (conj q.1 * q.2).im ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => planeMap q.1 q.2) q := by
  have hc : ContDiff ℝ ∞ (fun z : ℂ => conj z) := Complex.conjCLE.contDiff
  have hi : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have ho : ContDiff ℝ ∞ (fun r : ℝ => (r : ℂ)) := Complex.ofRealCLM.contDiff
  have h1 : ContDiff ℝ ∞ fun q : ℂ × ℂ => conj q.1 := hc.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun q : ℂ × ℂ => conj q.2 := hc.comp contDiff_snd
  have h3 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ((2 * (conj q.1 * q.2).im : ℝ) : ℂ)⁻¹) q :=
    ContDiffAt.inv (ho.comp (contDiff_const.mul (hi.comp (h1.mul contDiff_snd)))).contDiffAt
      (by exact_mod_cast mul_ne_zero two_ne_zero h)
  exact h3.smul (((h1.add (contDiff_const.mul h2)).smul contDiff_const).sub
    ((contDiff_fst.add (contDiff_const.mul contDiff_snd)).smul contDiff_const)).contDiffAt

theorem surfaceDeriv_add_right (f : ℝ → ℍ[ℝ] → F) (p : ℝ × ℍ[ℝ]) (c d : Fin 4 → ℝ) :
    surfaceDeriv f p (c + d) = surfaceDeriv f p c + surfaceDeriv f p d := by
  simp only [surfaceDeriv, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

theorem surfaceDeriv_smul_right (f : ℝ → ℍ[ℝ] → F) (p : ℝ × ℍ[ℝ]) (r : ℝ) (c : Fin 4 → ℝ) :
    surfaceDeriv f p (r • c) = r • surfaceDeriv f p c := by
  simp only [surfaceDeriv, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, smul_add]

/-- The derivative of the image of a function under moving linear maps, at a zero. -/
theorem surfaceDeriv_clm_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {ζ : ℝ → ℍ[ℝ] → V} {T : ℝ × ℍ[ℝ] → V →L[ℝ] W}
    {p : ℝ × ℍ[ℝ]} (hp : ‖p.2‖ = 1)
    (hζ : DifferentiableAt ℝ (fun q : ℝ × ℍ[ℝ] => ζ q.1 (‖q.2‖⁻¹ • q.2)) p)
    (hT : DifferentiableAt ℝ (fun q => T (toCylinder q)) p) (h0 : ζ p.1 p.2 = 0) (c : Fin 4 → ℝ) :
    surfaceDeriv (fun t x => T (t, x) (ζ t x)) p c = T p (surfaceDeriv ζ p c) := by
  have h1 := hT.hasFDerivAt.clm_apply hζ.hasFDerivAt
  have h2 : ζ p.1 (‖p.2‖⁻¹ • p.2) = 0 := by rw [hp, _root_.inv_one, one_smul, h0]
  rw [surfaceDeriv_eq_fderiv hp hζ, surfaceDeriv_eq_fderiv hp h1.differentiableAt]
  refine (DFunLike.congr_fun h1.fderiv _).trans ?_
  simp [h2, toCylinder_of_norm_eq_one hp]

/-- The image of an equation of a surface under moving invertible maps of the plane is an equation.
-/
theorem IsSurfaceFunctionOn.clm_apply {S U U' : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ}
    (hζ : IsSurfaceFunctionOn S U ζ) (hS : ∀ p ∈ S, ‖p.2‖ = 1) (hU' : IsOpen U')
    (hUU' : U' ⊆ overCylinder U) {T : ℝ × ℍ[ℝ] → ℂ →L[ℝ] ℂ}
    (hT : ContDiffOn ℝ ∞ (fun q => T (toCylinder q)) U')
    (h : ∀ p ∈ U', ‖p.2‖ = 1 → Function.Bijective (T p)) :
    IsSurfaceFunctionOn S U' fun t x => T (t, x) (ζ t x) := by
  have hO := isOpen_overCylinder hζ.1
  have hN : ContDiffOn ℝ ∞ toCylinder (overCylinder U') :=
    contDiffOn_toCylinder.mono fun p hp => hp.1
  have hT' : ContDiffOn ℝ ∞ (fun q => T (toCylinder q)) (overCylinder U') :=
    (hT.comp hN fun p hp => hp.2).congr fun p hp => by
      rw [Function.comp_apply, toCylinder_of_norm_eq_one (norm_toCylinder hp.1)]
  have hmem {p : ℝ × ℍ[ℝ]} (hp : ‖p.2‖ = 1) (hpU : p ∈ U') : p ∈ U := by
    have h1 := (hUU' hpU).2
    rwa [toCylinder_of_norm_eq_one hp] at h1
  have hζ' : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => ζ p.1 (‖p.2‖⁻¹ • p.2)) (overCylinder U') :=
    hζ.2.1.mono fun p hp => ⟨hp.1, hmem (norm_toCylinder hp.1) hp.2⟩
  refine ⟨hU', hT'.clm_apply hζ', fun t x hx hxU => ?_, fun p hp z => ?_⟩
  · rw [← hζ.2.2.1 t x hx (hmem (p := (t, x)) hx hxU)]
    exact (h _ hxU hx).1.eq_iff' (map_zero _)
  · have hp1 := hS p hp.1
    have hpU := hmem hp1 hp.2
    have h1 : p ∈ overCylinder U' :=
      ⟨fun h0 => by simp [h0] at hp1, by rw [toCylinder_of_norm_eq_one hp1]; exact hp.2⟩
    have ho := (isOpen_overCylinder hU').mem_nhds h1
    obtain ⟨y, rfl⟩ := (h p hp.2 hp1).2 z
    obtain ⟨c, rfl⟩ := hζ.2.2.2 p ⟨hp.1, hpU⟩ y
    exact ⟨c, surfaceDeriv_clm_apply hp1 ((hζ'.differentiableOn (by simp)).differentiableAt ho)
      ((hT'.differentiableOn (by simp)).differentiableAt ho)
        ((hζ.2.2.1 p.1 p.2 hp1 hpU).2 hp.1) c⟩

/-- The map of the plane is invertible. -/
theorem bijective_planeMap {ε δ : ℂ} (h : (conj ε * δ).im ≠ 0) :
    Function.Bijective (planeMap ε δ) :=
  ⟨fun z w hzw => by rw [← planeMap_eq h z, hzw, planeMap_eq h],
    fun z => ⟨z.re • ε + z.im • δ, by rw [planeMap_add h, Complex.re_add_im]⟩⟩

/-- An equation whose differential is complex linear, from two functions that turn the plane. -/
private theorem exists_surfaceFunction_of_planeMap {S U : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ}
    {J : Gram4} (hζ : IsSurfaceFunctionOn S U ζ) (hS : ∀ p ∈ S, ‖p.2‖ = 1) {ε δ : ℝ × ℍ[ℝ] → ℂ}
    (hε : ContDiffOn ℝ ∞ (fun p => ε (toCylinder p)) (overCylinder U))
    (hδ : ContDiffOn ℝ ∞ (fun p => δ (toCylinder p)) (overCylinder U))
    (h : ∀ p ∈ S ∩ U, (conj (ε p) * δ p).im ≠ 0 → ∀ c,
      planeMap (ε p) (δ p) (surfaceDeriv ζ p ((J p.1 p.2).mulVec c)) =
        Complex.I * planeMap (ε p) (δ p) (surfaceDeriv ζ p c))
    {p₀ : ℝ × ℍ[ℝ]} (hp₀ : p₀ ∈ S ∩ U) (h0 : (conj (ε p₀) * δ p₀).im ≠ 0) :
    ∃ (U' : Set (ℝ × ℍ[ℝ])) (ζ' : ℝ → ℍ[ℝ] → ℂ), p₀ ∈ U' ∧ IsSurfaceFunctionOn S U' ζ' ∧
      ∀ p ∈ S ∩ U', ∀ c,
        surfaceDeriv ζ' p ((J p.1 p.2).mulVec c) = Complex.I * surfaceDeriv ζ' p c := by
  have hO := isOpen_overCylinder hζ.1
  obtain ⟨U', hU', hU'e⟩ : ∃ U' : Set (ℝ × ℍ[ℝ]), IsOpen U' ∧ ∀ p, p ∈ U' ↔
      p ∈ overCylinder U ∧ (conj (ε (toCylinder p)) * δ (toCylinder p)).im ≠ 0 :=
    ⟨_, ContinuousOn.isOpen_inter_preimage (Complex.continuous_im.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn hε.continuousOn).mul hδ.continuousOn)) hO
        isOpen_compl_singleton, fun p => Iff.rfl⟩
  have hUU' : U' ⊆ overCylinder U := fun p hp => ((hU'e p).1 hp).1
  have hT : ContDiffOn ℝ ∞ (fun p => planeMap (ε (toCylinder p)) (δ (toCylinder p))) U' :=
    fun p hp => by
      have h1 := contDiffAt_planeMap (q := (ε (toCylinder p), δ (toCylinder p))) ((hU'e p).1 hp).2
      exact h1.comp_contDiffWithinAt p ((hε.prodMk hδ).mono hUU' p hp)
  have hmem {p : ℝ × ℍ[ℝ]} (hp : ‖p.2‖ = 1) (hpU : p ∈ U') :
      p ∈ overCylinder U ∧ p ∈ U ∧ (conj (ε p) * δ p).im ≠ 0 := by
    have h1 : toCylinder p = p := toCylinder_of_norm_eq_one hp
    have h2 := (hU'e p).1 hpU
    have h3 := h2.1.2
    rw [h1] at h2 h3
    exact ⟨h2.1, h3, h2.2⟩
  have hp1 := hS p₀ hp₀.1
  have hp0 : toCylinder p₀ = p₀ := toCylinder_of_norm_eq_one hp1
  refine ⟨U', fun t x => planeMap (ε (t, x)) (δ (t, x)) (ζ t x),
    (hU'e p₀).2 ⟨⟨fun h0 => by simp [h0] at hp1, by rw [hp0]; exact hp₀.2⟩, by rwa [hp0]⟩,
    hζ.clm_apply hS hU' hUU' (T := fun p => planeMap (ε p) (δ p)) hT
      fun p hp hp1 => bijective_planeMap (hmem hp1 hp).2.2, fun p hp c => ?_⟩
  have hp1 := hS p hp.1
  obtain ⟨h1, h2, h3⟩ := hmem hp1 hp.2
  have hd (c : Fin 4 → ℝ) := surfaceDeriv_clm_apply (T := fun p => planeMap (ε p) (δ p)) hp1
    ((hζ.2.1.differentiableOn (by simp)).differentiableAt (hO.mem_nhds h1))
    ((hT.differentiableOn (by simp)).differentiableAt (hU'.mem_nhds hp.2))
    ((hζ.2.2.1 p.1 p.2 hp1 h2).2 hp.1) c
  rw [hd, hd]
  exact h p ⟨hp.1, h2⟩ h3 c

/-- **An equation of an almost complex curve** whose differential is complex linear on the curve. -/
theorem exists_surfaceFunction_complex {S U : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ} {J : Gram4}
    (hζ : IsSurfaceFunctionOn S U ζ) (hS : ∀ p ∈ S, ‖p.2‖ = 1)
    (hJ : ∀ μ ν, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => J p.1 (‖p.2‖⁻¹ • p.2) μ ν) {p | p.2 ≠ 0})
    (hsq : ∀ t x, ‖x‖ = 1 → J t x * J t x = -1)
    (hT : ∀ p ∈ S ∩ U, ∀ c, surfaceDeriv ζ p c = 0 → surfaceDeriv ζ p ((J p.1 p.2).mulVec c) = 0)
    {p₀ : ℝ × ℍ[ℝ]} (hp₀ : p₀ ∈ S ∩ U) :
    ∃ (U' : Set (ℝ × ℍ[ℝ])) (ζ' : ℝ → ℍ[ℝ] → ℂ), p₀ ∈ U' ∧ IsSurfaceFunctionOn S U' ζ' ∧
      ∀ p ∈ S ∩ U', ∀ c,
        surfaceDeriv ζ' p ((J p.1 p.2).mulVec c) = Complex.I * surfaceDeriv ζ' p c := by
  obtain ⟨c₁, hc₁⟩ := hζ.2.2.2 p₀ hp₀ 1
  have hJJ (p : ℝ × ℍ[ℝ]) (hp : ‖p.2‖ = 1) (c : Fin 4 → ℝ) :
      (J p.1 p.2).mulVec ((J p.1 p.2).mulVec c) = (-1 : ℝ) • c := by
    rw [mulVec_mulVec, hsq _ _ hp, neg_mulVec, one_mulVec, neg_one_smul]
  have hJc {p : ℝ × ℍ[ℝ]} (hp : p ∈ S ∩ U) {c : Fin 4 → ℝ} {r s : ℝ}
      (hc : r • surfaceDeriv ζ p c₁ + s • surfaceDeriv ζ p ((J p.1 p.2).mulVec c₁) =
        surfaceDeriv ζ p c) : surfaceDeriv ζ p ((J p.1 p.2).mulVec c) =
          r • surfaceDeriv ζ p ((J p.1 p.2).mulVec c₁) - s • surfaceDeriv ζ p c₁ := by
    have h1 := hT p hp (c + (-r) • c₁ + (-s) • (J p.1 p.2).mulVec c₁) (by
      simp only [surfaceDeriv_add_right, surfaceDeriv_smul_right]
      rw [← hc, neg_smul, neg_smul]
      abel)
    rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, hJJ p (hS p hp.1)] at h1
    simp only [surfaceDeriv_add_right, surfaceDeriv_smul_right] at h1
    rw [neg_smul, neg_smul, neg_one_smul, smul_neg, neg_neg] at h1
    linear_combination (exp := 1) h1
  have hO := isOpen_overCylinder hζ.1
  have hε : ContDiffOn ℝ ∞ (fun p => surfaceDeriv ζ (toCylinder p) c₁) (overCylinder U) :=
    contDiffOn_surfaceDeriv hζ.1 hζ.2.1 contDiffOn_const
  have hδ : ContDiffOn ℝ ∞ (fun p => surfaceDeriv ζ (toCylinder p)
      ((J (toCylinder p).1 (toCylinder p).2).mulVec c₁)) (overCylinder U) := by
    refine contDiffOn_surfaceDeriv hζ.1 hζ.2.1 (contDiffOn_pi.2 fun μ => ?_)
    simp only [mulVec, dotProduct]
    exact ContDiffOn.sum fun ν _ => ((hJ μ ν).mono fun p hp => hp.1).mul contDiffOn_const
  refine exists_surfaceFunction_of_planeMap hζ hS (ε := fun p => surfaceDeriv ζ p c₁)
    (δ := fun p => surfaceDeriv ζ p ((J p.1 p.2).mulVec c₁)) hε hδ (fun p hp hne c => ?_) hp₀
    fun h0 => ?_
  · rw [hJc hp (planeMap_eq hne (surfaceDeriv ζ p c)), sub_eq_neg_add, ← neg_smul, planeMap_add hne]
    apply Complex.ext <;> simp
  · have h1 : surfaceDeriv ζ p₀ ((J p₀.1 p₀.2).mulVec c₁) =
        ((surfaceDeriv ζ p₀ ((J p₀.1 p₀.2).mulVec c₁)).re : ℂ) := by
      rw [hc₁, map_one, one_mul] at h0
      exact Complex.ext rfl (by simpa using h0)
    generalize (surfaceDeriv ζ p₀ ((J p₀.1 p₀.2).mulVec c₁)).re = r at h1
    have h2 := hT p₀ hp₀ ((J p₀.1 p₀.2).mulVec c₁ + (-r) • c₁) (by
      rw [surfaceDeriv_add_right, surfaceDeriv_smul_right, h1, hc₁]
      simp)
    rw [mulVec_add, mulVec_smul, hJJ p₀ (hS p₀ hp₀.1), surfaceDeriv_add_right,
      surfaceDeriv_smul_right, surfaceDeriv_smul_right, h1, hc₁] at h2
    have h3 := congrArg Complex.re h2
    simp at h3
    nlinarith

/-- Near a point off the surface the constant `1` is an equation. -/
theorem IsSurface.exists_isSurfaceFunctionOn_one {S : Set (ℝ × ℍ[ℝ])} (hS : IsSurface S) {t : ℝ}
    {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (h : (t, x) ∉ S) :
    ∃ U, (t, x) ∈ U ∧ S ∩ U = ∅ ∧ IsSurfaceFunctionOn S U fun _ _ => 1 := by
  obtain ⟨U, ζ, hU, hζ⟩ := hS.2 t x hx
  have hcyl {p : ℝ × ℍ[ℝ]} (hp : ‖p.2‖ = 1) : toCylinder p = p := toCylinder_of_norm_eq_one hp
  obtain ⟨V, hV, hVe⟩ : ∃ V : Set (ℝ × ℍ[ℝ]), IsOpen V ∧ ∀ p, p ∈ V ↔
      p ∈ overCylinder U ∧ ζ p.1 (‖p.2‖⁻¹ • p.2) ≠ 0 :=
    ⟨_, hζ.2.1.continuousOn.isOpen_inter_preimage (isOpen_overCylinder hζ.1)
      isOpen_compl_singleton, fun p => Iff.rfl⟩
  have hSV : S ∩ V = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun p ⟨hp, hpV⟩ => ?_
    have hp1 := hS.1 p hp
    have h1 := (hVe p).1 hpV
    have h2 := h1.1.2
    rw [hcyl hp1] at h2
    rw [hp1, _root_.inv_one, one_smul] at h1
    exact h1.2 ((hζ.2.2.1 p.1 p.2 hp1 h2).2 hp)
  refine ⟨V, (hVe _).2 ⟨⟨fun h0 => by simp [show x = 0 from h0] at hx, ?_⟩, ?_⟩, hSV, hV,
    contDiffOn_const, fun t x hx hxV => ?_, fun p hp => ?_⟩
  · rwa [hcyl hx]
  · show ζ t (‖x‖⁻¹ • x) ≠ 0
    rw [hx, _root_.inv_one, one_smul]
    exact fun h0 => h ((hζ.2.2.1 t x hx hU).1 h0)
  · exact iff_of_false one_ne_zero fun h1 => hSV.subset ⟨h1, hxV⟩
  · simp [hSV] at hp

end SingularInstanton
