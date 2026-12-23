/-
Connections over `ℝ × S³` pushed forward by maps that move every point of the sphere by its own
time.
-/
import Canon.InstantonFloer.FamilyCount
import Canon.Lemmas.InstantonFloer.CylinderData
import Canon.Lemmas.InstantonFloer.Gauge

/-!
# Shears of `ℝ × S³`

A function `h` on the sphere gives the shear `(t, x) ↦ (t + h x, x)` of `ℝ × S³`.  The curvature and
the holonomies of a connection that is pushed forward by it are the pushed forward ones, so a model
connection of singular bundle data is carried to one for the surface that is carried along.

## Main results

* `curvatureElectric_slide`, `curvatureForm_slide`: the curvature.
* `holonomyCylinder_slide`: the holonomies.
* `isSmoothSection_slide`: smooth connections stay smooth.
* `IsSurfaceFunctionOn.shear`: the equations of surfaces.
* `IsSingularModelAlong.shear`: model connections of singular bundle data.
-/

open Set Filter Topology SingularInstanton TranslationFamily
open scoped Quaternion ContDiff

noncomputable section

namespace FurtherProofs.SingularCobordism

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → ℍ[ℝ] → F} {h : ℍ[ℝ] → ℝ}
  {D : ℝ × ℍ[ℝ] →L[ℝ] F} {t : ℝ} {x : ℍ[ℝ]} {A : PairPath}

/-! ### Derivatives -/

/-- A function on `ℝ × S³` along a curve. -/
theorem hasDerivAt_comp_sphereCurve {s₀ u₀ : ℝ} {r : ℝ → ℝ} {γ : ℝ → ℍ[ℝ]} {r' : ℝ} {γ' : ℍ[ℝ]}
    (hf : HasFDerivAt (fun q : ℝ × ℍ[ℝ] => f q.1 (‖q.2‖⁻¹ • q.2)) D (s₀, x))
    (hr : HasDerivAt r r' u₀) (hγ : HasDerivAt γ γ' u₀) (hn : ∀ u, ‖γ u‖ = 1) (h1 : r u₀ = s₀)
    (h2 : γ u₀ = x) : HasDerivAt (fun u => f (r u) (γ u)) (D (r', γ')) u₀ := by
  subst h1 h2
  refine (HasFDerivAt.comp_hasDerivAt u₀ hf (hr.prodMk hγ)).congr_of_eventuallyEq
    (.of_forall fun u => ?_)
  simp only [Function.comp_apply, hn, inv_one, one_smul]

/-- The derivative in the time. -/
theorem deriv_time_eq {s₀ : ℝ} (hx : ‖x‖ = 1)
    (hf : HasFDerivAt (fun q : ℝ × ℍ[ℝ] => f q.1 (‖q.2‖⁻¹ • q.2)) D (s₀, x)) :
    deriv (fun s => f s x) s₀ = D (1, 0) :=
  (hasDerivAt_comp_sphereCurve hf (hasDerivAt_id s₀) (hasDerivAt_const s₀ x) (fun _ => hx) rfl
    rfl).deriv

/-- The derivative along the frame of a function that is pulled back by a shear. -/
theorem frameDeriv_shear (hx : ‖x‖ = 1) (hh : DifferentiableAt ℝ h x)
    (hf : HasFDerivAt (fun q : ℝ × ℍ[ℝ] => f q.1 (‖q.2‖⁻¹ • q.2)) D (t - h x, x)) (k : Fin 3) :
    frameDeriv k (fun y => f (t - h y) y) x = D (-frameDeriv k h x, x * imUnit k) := by
  have h1 := hasDerivAt_comp_frameCurve k hh.hasFDerivAt
  rw [frameDeriv_eq_of_hasFDerivAt k hh.hasFDerivAt]
  refine (hasDerivAt_comp_sphereCurve hf (h1.const_sub t) (hasDerivAt_frameCurve x (imUnit k))
    (fun u => ?_) ?_ (frameCurve_zero x _)).deriv
  · rw [norm_frameCurve, hx]
  · rw [frameCurve_zero]

/-- The derivative along the frame. -/
theorem frameDeriv_slice {s₀ : ℝ} (hx : ‖x‖ = 1)
    (hf : HasFDerivAt (fun q : ℝ × ℍ[ℝ] => f q.1 (‖q.2‖⁻¹ • q.2)) D (s₀, x)) (k : Fin 3) :
    frameDeriv k (f s₀) x = D (0, x * imUnit k) := by
  have := frameDeriv_shear (h := fun _ => 0) (t := s₀) hx (differentiableAt_const _)
    (by simpa using hf) k
  simpa [frameDeriv_const] using this

/-! ### Curvature -/

/-- The time derivative and the derivatives along the frame of a function at a point. -/
theorem clm_prod_eq (D : ℝ × ℍ[ℝ] →L[ℝ] F) (r : ℝ) (v : ℍ[ℝ]) :
    D (r, v) = r • D (1, 0) + D (0, v) := by
  rw [← map_smul, ← map_add]
  simp

section Curvature

variable (hx : ‖x‖ = 1)
  (hc : DifferentiableAt ℝ (fun q : ℝ × ℍ[ℝ] => (A q.1).1 (‖q.2‖⁻¹ • q.2)) (t - h x, x))
  (hB : ∀ k, DifferentiableAt ℝ (fun q : ℝ × ℍ[ℝ] => (A q.1).2 k (‖q.2‖⁻¹ • q.2)) (t - h x, x))

include hx hc hB

/-- **The electric part of the curvature** is carried along. -/
theorem curvatureElectric_slide (hh : DifferentiableAt ℝ h x) (k : Fin 3) :
    curvatureElectric (slide h A) t k x = curvatureElectric A (t - h x) k x := by
  have h1 : deriv (fun s => (slide h A s).2 k x) t = deriv (fun s => (A s).2 k x) (t - h x) -
      frameDeriv k h x • deriv (fun s => (A s).1 x) (t - h x) := by
    have e1 := hasDerivAt_comp_sphereCurve (f := fun s => (A s).2 k) (hB k).hasFDerivAt
      ((hasDerivAt_id t).sub_const (h x)) (hasDerivAt_const t x) (fun _ => hx) rfl rfl
    have e2 := hasDerivAt_comp_sphereCurve (f := fun s => (A s).1) hc.hasFDerivAt
      ((hasDerivAt_id t).sub_const (h x)) (hasDerivAt_const t x) (fun _ => hx) rfl rfl
    rw [deriv_time_eq (f := fun s => (A s).2 k) hx (hB k).hasFDerivAt,
      deriv_time_eq (f := fun s => (A s).1) hx hc.hasFDerivAt]
    exact (e1.sub (e2.const_smul (frameDeriv k h x))).deriv
  have h2 : frameDeriv k (slide h A t).1 x = frameDeriv k (A (t - h x)).1 x -
      frameDeriv k h x • deriv (fun s => (A s).1 x) (t - h x) := by
    rw [deriv_time_eq (f := fun s => (A s).1) hx hc.hasFDerivAt,
      frameDeriv_slice (f := fun s => (A s).1) hx hc.hasFDerivAt]
    refine (frameDeriv_shear (f := fun s => (A s).1) hx hh hc.hasFDerivAt k).trans ?_
    rw [clm_prod_eq]
    module
  simp only [curvatureElectric, SingularInstanton.covDeriv, h1, h2]
  have h3 : ⁅(slide h A t).2 k x, (slide h A t).1 x⁆ =
      ⁅(A (t - h x)).2 k x, (A (t - h x)).1 x⁆ := by
    simp only [slide, Ring.lie_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    abel
  rw [h3]
  abel

/-- **The magnetic part of the curvature** of the connection pushed forward by a shear. -/
theorem curvatureForm_slide (hh : ContDiffAt ℝ 2 h x) (a : Fin 3) :
    curvatureForm (slide h A t).2 a x = curvatureForm (A (t - h x)).2 a x +
      (frameDeriv (a + 2) h x • curvatureElectric A (t - h x) (a + 1) x -
        frameDeriv (a + 1) h x • curvatureElectric A (t - h x) (a + 2) x) := by
  have hd := hh.differentiableAt (by norm_num)
  have h1 (i j : Fin 3) : frameDeriv i ((slide h A t).2 j) x =
      frameDeriv i ((A (t - h x)).2 j) x -
        frameDeriv i h x • deriv (fun s => (A s).2 j x) (t - h x) -
        (frameDeriv i (frameDeriv j h) x • (A (t - h x)).1 x + frameDeriv j h x •
          (frameDeriv i (A (t - h x)).1 x -
            frameDeriv i h x • deriv (fun s => (A s).1 x) (t - h x))) := by
    have hj := (hasFDerivAt_fderiv_apply_mul hh (imUnit j)).congr_of_eventuallyEq
      (frameDeriv_eventuallyEq j hh)
    have hr := (hasDerivAt_comp_frameCurve i hd.hasFDerivAt).const_sub t
    have hn (u : ℝ) : ‖x * (Real.cos u • (1 : ℍ[ℝ]) + Real.sin u • imUnit i)‖ = 1 := by
      rw [norm_frameCurve, hx]
    have e0 := frameCurve_zero x (imUnit i)
    have e1 := hasDerivAt_comp_sphereCurve (f := fun s => (A s).2 j) (hB j).hasFDerivAt hr
      (hasDerivAt_frameCurve x (imUnit i)) hn (by rw [e0]) e0
    have e2 := hasDerivAt_comp_sphereCurve (f := fun s => (A s).1) hc.hasFDerivAt hr
      (hasDerivAt_frameCurve x (imUnit i)) hn (by rw [e0]) e0
    have e3 := hasDerivAt_comp_frameCurve i hj
    refine (e1.sub (e3.smul e2)).deriv.trans ?_
    rw [e0, ← frameDeriv_eq_of_hasFDerivAt i hj, ← frameDeriv_eq_of_hasFDerivAt i hd.hasFDerivAt,
      deriv_time_eq (f := fun s => (A s).2 j) hx (hB j).hasFDerivAt,
      deriv_time_eq (f := fun s => (A s).1) hx hc.hasFDerivAt,
      frameDeriv_slice (f := fun s => (A s).2 j) hx (hB j).hasFDerivAt,
      frameDeriv_slice (f := fun s => (A s).1) hx hc.hasFDerivAt]
    simp only [clm_prod_eq _ (-frameDeriv i h x)]
    module
  simp only [curvatureForm, h1, curvatureElectric, SingularInstanton.covDeriv]
  have h2 : frameDeriv (a + 1) (frameDeriv (a + 2) h) x =
      frameDeriv (a + 2) (frameDeriv (a + 1) h) x + 2 * frameDeriv a h x :=
    (sub_eq_iff_eq_add'.1 (frameDeriv_comm hh a))
  have h3 (b b' c : ℍ[ℝ]) (r r' : ℝ) : ⁅b - r • c, b' - r' • c⁆ =
      ⁅b, b'⁆ - r' • ⁅b, c⁆ + r • ⁅b', c⁆ := by
    simp only [Ring.lie_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    module
  simp only [slide, h3, h2]
  module

end Curvature

/-! ### Smoothness -/

/-- The shear, backwards, on the points off the line `ℝ × {0}`: it moves the rays. -/
theorem contDiffOn_shear (hh : ContDiff ℝ ∞ h) : ContDiffOn ℝ ∞
    (fun p : ℝ × ℍ[ℝ] => (p.1 - h (‖p.2‖⁻¹ • p.2), p.2)) {p | p.2 ≠ 0} := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => ‖p.2‖⁻¹ • p.2) {p | p.2 ≠ 0} := fun p hp =>
    ((contDiffAt_snd.norm ℝ hp).inv (norm_ne_zero_iff.2 hp)).smul contDiffAt_snd
      |>.contDiffWithinAt
  exact (contDiffOn_fst.sub (hh.comp_contDiffOn h1)).prodMk contDiffOn_snd

/-- The derivatives of a smooth function along the frame are smooth. -/
theorem contDiffOn_frameDeriv (hh : ContDiff ℝ ∞ h) (k : Fin 3) : ContDiffOn ℝ ∞
    (fun p : ℝ × ℍ[ℝ] => frameDeriv k h (‖p.2‖⁻¹ • p.2)) {p | p.2 ≠ 0} := by
  have e (x : ℍ[ℝ]) : frameDeriv k h x = fderiv ℝ h x (x * imUnit k) :=
    frameDeriv_eq_of_hasFDerivAt k (hh.differentiable (by simp) x).hasFDerivAt
  simp only [e]
  have hn : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => ‖p.2‖⁻¹ • p.2) {p | p.2 ≠ 0} := fun p hp =>
    ((contDiffAt_snd.norm ℝ hp).inv (norm_ne_zero_iff.2 hp)).smul contDiffAt_snd
      |>.contDiffWithinAt
  exact ((hh.fderiv_right (m := ∞) (by simp)).comp_contDiffOn hn).clm_apply
    (hn.mul contDiffOn_const)

/-- A connection that is pushed forward by a smooth shear is smooth. -/
theorem isSmoothSection_slide {W : ℝ → Set ℍ[ℝ]} (hW : ∀ t, ∀ x ∈ W t, ‖x‖ = 1)
    (hA : IsSmoothSection W fun t => restrict (W t) (A t)) (hh : ContDiff ℝ ∞ h) :
    IsSmoothSection (fun t => {x | x ∈ W (t - h x)})
      fun t => restrict {x | x ∈ W (t - h x)} (slide h A t) := by
  have hmaps : MapsTo (fun p : ℝ × ℍ[ℝ] => (p.1 - h (‖p.2‖⁻¹ • p.2), p.2))
      {p | ‖p.2‖⁻¹ • p.2 ∈ {x | x ∈ W (p.1 - h x)}} {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1} := fun p hp => hp
  have h0 : {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ {x | x ∈ W (p.1 - h x)}} ⊆ {p | p.2 ≠ 0} :=
    fun p hp hp0 => by simpa [hp0] using hW _ _ hp
  have h1 := hA.1.comp ((contDiffOn_shear hh).mono h0) hmaps
  have h2 (k : Fin 3) := (hA.2.1 k).comp ((contDiffOn_shear hh).mono h0) hmaps
  have h3 := contDiffOn_frameDeriv hh
  have hr {V : Set ℍ[ℝ]} {u : Pair} {y : ℍ[ℝ]} (hy : y ∈ V) :
      (SingularInstanton.restrict V u).1 y = u.1 y ∧
        ∀ k, (SingularInstanton.restrict V u).2 k y = u.2 k y :=
    ⟨indicator_of_mem hy _, fun _ => indicator_of_mem hy _⟩
  refine ⟨h1.congr fun p hp => ?_, fun k => ((h2 k).sub (((h3 k).mono h0).smul h1)).congr
    fun p hp => ?_, fun t x => ?_⟩
  · exact (hr hp).1.trans (hr (V := W _) hp).1.symm
  · refine ((hr hp).2 k).trans (congrArg₂ (· - ·) ((hr (V := W _) hp).2 k).symm
      (congrArg (_ • ·) (hr (V := W _) hp).1.symm))
  · by_cases hx : x ∈ W (t - h x)
    · have e := hA.2.2 (t - h x) x
      rw [(hr hx).1] at e
      simp only [(hr hx).2] at e
      rw [(hr (V := {x | x ∈ W (t - h x)}) hx).1]
      simp only [(hr (V := {x | x ∈ W (t - h x)}) hx).2]
      refine ⟨e.1, fun h => absurd hx h, fun k => ⟨?_, fun h => absurd hx h⟩⟩
      simp only [slide, Quaternion.re_sub, Quaternion.re_smul, e.1, (e.2.2 k).1, smul_zero,
        sub_zero]
    · have e1 : (SingularInstanton.restrict {x | x ∈ W (t - h x)} (slide h A t)).1 x = 0 :=
        indicator_of_notMem hx _
      have e2 (k : Fin 3) :
          (SingularInstanton.restrict {x | x ∈ W (t - h x)} (slide h A t)).2 k x = 0 :=
        indicator_of_notMem hx _
      simp [e1, e2]

/-! ### Surfaces -/

/-- The image of the set `S` under the shear of `h`. -/
def shearSet (h : ℍ[ℝ] → ℝ) (S : Set (ℝ × ℍ[ℝ])) : Set (ℝ × ℍ[ℝ]) :=
  {p | (p.1 - h p.2, p.2) ∈ S}

/-- The shear of an equation of a surface. -/
theorem _root_.SingularInstanton.IsSurfaceFunctionOn.shear {S U : Set (ℝ × ℍ[ℝ])}
    {ζ : ℝ → ℍ[ℝ] → ℂ} (hζ : IsSurfaceFunctionOn S U ζ) (hS : ∀ p ∈ S, ‖p.2‖ = 1)
    (hh : ContDiff ℝ ∞ h) :
    IsSurfaceFunctionOn (shearSet h S) (shearSet h U) fun t x => ζ (t - h x) x := by
  have hc := hh.continuous
  refine ⟨hζ.1.preimage (by fun_prop : Continuous fun p : ℝ × ℍ[ℝ] => (p.1 - h p.2, p.2)),
    hζ.2.1.comp ((contDiffOn_shear hh).mono fun p hp => hp.1) fun p hp => hp,
    fun t x hx hp => hζ.2.2.1 _ x hx hp, ?_⟩
  rintro ⟨t, x⟩ ⟨hp, hU⟩ z
  have hx : ‖x‖ = 1 := hS _ hp
  have hD := (hζ.hasFDerivAt hx hU).1
  obtain ⟨w, rfl⟩ := hζ.2.2.2 _ ⟨hp, hU⟩ z
  have h1 : deriv (fun s => ζ (s - h x) x) t = deriv (fun s => ζ s x) (t - h x) :=
    deriv_comp_sub_const (f := fun s => ζ s x) ..
  refine ⟨Fin.cons (w 0 + ∑ k : Fin 3, w k.succ * frameDeriv k h x) fun k => w k.succ, ?_⟩
  simp only [surfaceDeriv, h1, Fin.cons_zero, Fin.cons_succ,
    frameDeriv_shear hx (hh.differentiable (by simp) x) hD, frameDeriv_slice hx hD,
    clm_prod_eq _ (-frameDeriv _ h x), deriv_time_eq hx hD, Fin.sum_univ_three]
  module

/-! ### Holonomy -/

/-- The connection pushed forward by a shear has on the image of a curve the value that the
connection has on the curve. -/
theorem alongCurveCylinder_slide {γ : ℝ → ℝ × ℍ[ℝ]} {s : ℝ} (hh : DifferentiableAt ℝ h (γ s).2)
    (hγ : DifferentiableAt ℝ γ s) (h1 : ∀ s, ‖(γ s).2‖ = 1) (A : PairPath) :
    alongCurveCylinder (slide h A) (fun s => ((γ s).1 + h (γ s).2, (γ s).2)) s =
      alongCurveCylinder A γ s := by
  have hd := (hγ.fst.hasDerivAt.add
    (hasDerivAt_comp_curve (c := fun s => (γ s).2) h1 hh hγ.snd)).deriv
  simp only [alongCurveCylinder, slide, alongCurve, add_sub_cancel_right]
  rw [show deriv (fun s => (γ s).1 + h (γ s).2) s = _ from hd]
  module

/-- The holonomy of a connection that is pushed forward by a shear. -/
theorem holonomyCylinder_slide {γ : ℝ → ℝ × ℍ[ℝ]} (hh : Differentiable ℝ h)
    (hγ : Differentiable ℝ γ) (h1 : ∀ s, ‖(γ s).2‖ = 1) (A : PairPath) :
    holonomyCylinder (slide h A) (fun s => ((γ s).1 + h (γ s).2, (γ s).2)) =
      holonomyCylinder A γ := by
  have e : IsTransportCylinder (slide h A) (fun s => ((γ s).1 + h (γ s).2, (γ s).2)) =
      IsTransportCylinder A γ := by
    funext T u
    simp only [IsTransportCylinder, alongCurveCylinder_slide (hh _) (hγ _) h1]
  rw [holonomyCylinder, e, holonomyCylinder]

/-! ### Model connections -/

section Model

variable {S R : Set (ℝ × ℍ[ℝ])}

/-- A surface is closed. -/
theorem _root_.SingularInstanton.IsSurface.isClosed {S : Set (ℝ × ℍ[ℝ])} (h : IsSurface S) :
    IsClosed S := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_)
  by_cases h1 : ‖p.2‖ = 1
  · obtain ⟨U, ζ, hU, hζ⟩ := h.2 p.1 p.2 h1
    have hp0 : p.2 ≠ 0 := fun e => by simp [e] at h1
    have hc : ContinuousAt (fun q : ℝ × ℍ[ℝ] => (q.1, ‖q.2‖⁻¹ • q.2)) p :=
      continuousAt_fst.prodMk ((continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.2 hp0)).smul
        continuousAt_snd)
    have hpU : (p.1, ‖p.2‖⁻¹ • p.2) ∈ U := by rwa [h1, inv_one, one_smul]
    have hn : {q : ℝ × ℍ[ℝ] | q.2 ≠ 0 ∧ (q.1, ‖q.2‖⁻¹ • q.2) ∈ U} ∈ 𝓝 p :=
      (continuousAt_snd.eventually_ne hp0).and (hc (hζ.1.mem_nhds hpU))
    have h0 : ζ p.1 (‖p.2‖⁻¹ • p.2) ≠ 0 := fun e => hp (by
      rw [h1, inv_one, one_smul] at e
      exact (hζ.2.2.1 p.1 p.2 h1 hU).1 e)
    filter_upwards [hn, (hζ.2.1.contDiffAt hn).continuousAt.eventually_ne h0] with q hq hq0 hqS
    have hq1 := h.1 q hqS
    rw [hq1, inv_one, one_smul] at hq0
    have hqU := hq.2
    rw [hq1, inv_one, one_smul] at hqU
    exact hq0 ((hζ.2.2.1 q.1 q.2 hq1 hqU).2 hqS)
  · filter_upwards [continuousAt_snd.norm.eventually_ne h1] with q hq hqS using hq (h.1 q hqS)

/-- The projection to `ℝ × S³` is continuous at the points of the sphere. -/
theorem tendsto_prodMk_normalize (hx : ‖x‖ = 1) (t : ℝ) :
    Tendsto (fun q : ℝ × ℍ[ℝ] => (q.1, ‖q.2‖⁻¹ • q.2)) (𝓝 (t, x)) (𝓝 (t, x)) := by
  have hx0 : x ≠ 0 := fun h0 => by simp [h0] at hx
  have hc : ContinuousAt (fun q : ℝ × ℍ[ℝ] => (q.1, ‖q.2‖⁻¹ • q.2)) (t, x) :=
    continuousAt_fst.prodMk ((continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.2 hx0)).smul
      continuousAt_snd)
  simpa [ContinuousAt, hx] using hc

/-- The complement of closed sets is open. -/
theorem eventually_mem_sliceComplement (hS : IsClosed S) (hR : IsClosed R)
    (hx : x ∈ sliceComplement S R t) :
    ∀ᶠ q : ℝ × ℍ[ℝ] in 𝓝 (t, x), ‖q.2‖⁻¹ • q.2 ∈ sliceComplement S R q.1 := by
  have hx0 : x ≠ 0 := fun h0 => by simpa [h0] using hx.1
  have hc := tendsto_prodMk_normalize hx.1 t
  filter_upwards [hc.eventually (hS.isOpen_compl.mem_nhds hx.2.1),
    hc.eventually (hR.isOpen_compl.mem_nhds hx.2.2), continuousAt_snd.eventually_ne hx0]
    with q h1 h2 h3
  exact ⟨norm_smul_inv_norm h3, h1, h2⟩

/-- A smooth connection is differentiable at the points of the complement. -/
theorem differentiableAt_of_isSmoothSection {W : ℝ → Set ℍ[ℝ]}
    (hA : IsSmoothSection W fun t => SingularInstanton.restrict (W t) (A t))
    (hW : ∀ᶠ q : ℝ × ℍ[ℝ] in 𝓝 (t, x), ‖q.2‖⁻¹ • q.2 ∈ W q.1) :
    DifferentiableAt ℝ (fun q : ℝ × ℍ[ℝ] => (A q.1).1 (‖q.2‖⁻¹ • q.2)) (t, x) ∧
      ∀ k, DifferentiableAt ℝ (fun q : ℝ × ℍ[ℝ] => (A q.1).2 k (‖q.2‖⁻¹ • q.2)) (t, x) := by
  refine ⟨((hA.1.contDiffAt hW).differentiableAt (by simp)).congr_of_eventuallyEq ?_, fun k =>
    (((hA.2.1 k).contDiffAt hW).differentiableAt (by simp)).congr_of_eventuallyEq ?_⟩
  · filter_upwards [hW] with q hq using (indicator_of_mem hq (A q.1).1).symm
  · filter_upwards [hW] with q hq using (indicator_of_mem hq ((A q.1).2 k)).symm

/-- **A model connection that is pushed forward by a shear** is a model connection along the image
of the surface and the sheet. -/
theorem _root_.SingularInstanton.IsSingularModelAlong.shear (hA : IsSingularModelAlong S R A)
    (hS : IsClosed S) (hR : IsClosed R) (hn : ∀ p ∈ S ∪ R, ‖p.2‖ = 1) (hh : ContDiff ℝ ∞ h) :
    IsSingularModelAlong (shearSet h S) (shearSet h R) (slide h A) := by
  have hd := hh.differentiable (by simp)
  refine ⟨isSmoothSection_slide (fun t x hx => hx.1) hA.1 hh, fun p hp => ?_, fun δ hδ h1 => ?_⟩
  · obtain ⟨U, n, E, β, hU, hpU, hn', hEβ, hF⟩ := hA.2.1 (p.1 - h p.2, p.2) hp
    have hs {T : Set (ℝ × ℍ[ℝ])} (hT : T ⊆ {q | q.2 ≠ 0}) := (contDiffOn_shear hh).mono hT
    have h0 : {q : ℝ × ℍ[ℝ] | q.2 ≠ 0 ∧ (q.1, ‖q.2‖⁻¹ • q.2) ∈ shearSet h U} ⊆ {q | q.2 ≠ 0} :=
      fun q hq => hq.1
    have hE (k : Fin 3) := (hEβ k).1.comp (hs h0) fun q hq => hq
    have hβ (k : Fin 3) := (hEβ k).2.comp (hs h0) fun q hq => hq
    have hhk (k : Fin 3) := (contDiffOn_frameDeriv hh k).mono h0
    have hc := hh.continuous
    refine ⟨shearSet h U, fun t x => n (t - h x) x, fun k t x => E k (t - h x) x,
      fun a t x => β a (t - h x) x + (frameDeriv (a + 2) h x * E (a + 1) (t - h x) x -
        frameDeriv (a + 1) h x * E (a + 2) (t - h x) x),
      hU.preimage (by fun_prop : Continuous fun p : ℝ × ℍ[ℝ] => (p.1 - h p.2, p.2)), hpU,
      hn'.comp (hs fun q hq hq0 => by simpa [hq0] using hq.2.1) fun q hq => hq, fun k => ⟨hE k,
        (hβ k).add (((hhk _).mul (hE _)).sub ((hhk _).mul (hE _)))⟩, fun t x hx hxU => ?_⟩
    have hxs : x ∈ sliceComplement S R (t - h x) := hx
    have hx1 : ‖x‖ = 1 := hx.1
    have hW := eventually_mem_sliceComplement hS hR hxs
    obtain ⟨hcA, hBA⟩ := differentiableAt_of_isSmoothSection hA.1 hW
    obtain ⟨hre, hn1, hcurv, hpar⟩ := hF _ x hxs hxU
    have hEl (k : Fin 3) : curvatureElectric (slide h A) t k x = E k (t - h x) x • n (t - h x) x :=
      (curvatureElectric_slide hx1 hcA hBA (hd x) k).trans (hcurv k).1
    refine ⟨hre, hn1, fun k => ⟨hEl k, ?_⟩, fun hne => ?_⟩
    · rw [curvatureForm_slide hx1 hcA hBA (hh.of_le ENat.LEInfty.out).contDiffAt k, (hcurv k).2,
        (hcurv _).1, (hcurv _).1]
      module
    · have hnd : DifferentiableAt ℝ (fun q : ℝ × ℍ[ℝ] => n q.1 (‖q.2‖⁻¹ • q.2)) (t - h x, x) := by
        refine (hn'.contDiffAt ?_).differentiableAt (by simp)
        filter_upwards [hW, (tendsto_prodMk_normalize hx1 _).eventually (hU.mem_nhds hxU)]
          with q h1 h2 using ⟨h2, h1⟩
      obtain ⟨hp1, hp2⟩ := hpar (by
        by_contra hz
        push Not at hz
        obtain ⟨k, hk⟩ := hne
        simp [hz] at hk)
      have e1 : deriv (fun s => n (s - h x) x) t = deriv (fun s => n s x) (t - h x) :=
        deriv_comp_sub_const (f := fun s => n s x) ..
      refine ⟨by rw [e1]; exact hp1, fun k => ?_⟩
      have e2 := hp2 k
      rw [SingularInstanton.covDeriv] at e2 ⊢
      rw [frameDeriv_slice hx1 hnd.hasFDerivAt] at e2
      rw [deriv_time_eq hx1 hnd.hasFDerivAt] at hp1
      have e3 : ⁅(slide h A t).2 k x, n (t - h x) x⁆ = ⁅(A (t - h x)).2 k x, n (t - h x) x⁆ -
          frameDeriv k h x • ⁅(A (t - h x)).1 x, n (t - h x) x⁆ := by
        simp only [slide, Ring.lie_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
        module
      rw [frameDeriv_shear hx1 (hd x) hnd.hasFDerivAt, clm_prod_eq, e3,
        eq_neg_of_add_eq_zero_left e2, eq_neg_of_add_eq_zero_left hp1]
      module
  · have hΨ : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => (p.1 - h p.2, p.2) := by fun_prop
    have hΦ : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => (p.1 + h p.2, p.2) := by fun_prop
    obtain ⟨h2, h3⟩ := hA.2.2 (fun y => ((δ y).1 - h (δ y).2, (δ y).2)) (hΨ.comp hδ)
      fun y hy => h1 y hy
    have hhol : ∀ᶠ r : ℝ in 𝓝[>] 0, holonomyCylinder A (fun s =>
        ((δ (r • !₂[Real.cos s, Real.sin s])).1 - h (δ (r • !₂[Real.cos s, Real.sin s])).2,
          (δ (r • !₂[Real.cos s, Real.sin s])).2)) =
        holonomyCylinder (slide h A) fun s => δ (r • !₂[Real.cos s, Real.sin s]) := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
      have hnorm (s : ℝ) : ‖r • !₂[Real.cos s, Real.sin s]‖ ≤ 1 := by
        rw [norm_smul, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [abs_of_pos hr.1, hr.2.le]
      have hcirc : Differentiable ℝ fun s : ℝ => r • !₂[Real.cos s, Real.sin s] := by
        refine (differentiable_euclidean.2 fun i => ?_).const_smul r
        fin_cases i
        · exact Real.differentiable_cos
        · exact Real.differentiable_sin
      have e := holonomyCylinder_slide (A := A) hd
        (((hΨ.comp hδ).differentiable (by simp)).comp hcirc) fun s => (h1 _ (hnorm s)).1
      simpa only [Function.comp_def, sub_add_cancel, Prod.mk.eta] using e.symm
    refine ⟨fun h0 htr => (h2 h0 fun V ζ hV hζ => ?_).congr' ?_,
      fun h0 h0' htr => (h3 h0 h0' fun φ hφ hφ0 hφR hφi => ?_).congr' hhol⟩
    · have e := htr _ _ hV (hζ.shear (fun p hp => hn p (Or.inl hp)) hh)
      have e' : (fun y => ζ ((δ y).1 - h (‖(δ y).2‖⁻¹ • (δ y).2)) (‖(δ y).2‖⁻¹ • (δ y).2)) =ᶠ[𝓝 0]
          fun y => ζ ((δ y).1 - h (δ y).2) (‖(δ y).2‖⁻¹ • (δ y).2) := by
        filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) one_pos] with y hy
        rw [(h1 y (by simpa using hy)).1, inv_one, one_smul]
      exact e'.fderiv_eq (𝕜 := ℝ) ▸ e
    · filter_upwards [hhol] with r hr using congrArg _ hr
    · have hΦd := hΦ.differentiable (by simp)
      have hΨd := hΨ.differentiable (by simp)
      set T := fderiv ℝ (fun p : ℝ × ℍ[ℝ] => (p.1 + h p.2, p.2)) (φ 0)
      have hT : Function.Injective T := by
        have e : HasFDerivAt (fun p : ℝ × ℍ[ℝ] => p) ((fderiv ℝ (fun p : ℝ × ℍ[ℝ] =>
            (p.1 - h p.2, p.2)) ((φ 0).1 + h (φ 0).2, (φ 0).2)).comp T) (φ 0) := by
          simpa only [Function.comp_def, add_sub_cancel_right, Prod.mk.eta] using
            HasFDerivAt.comp (g := fun p : ℝ × ℍ[ℝ] => (p.1 - h p.2, p.2)) (φ 0)
              (hΨd _).hasFDerivAt (hΦd (φ 0)).hasFDerivAt
        refine Function.Injective.of_comp (f := fderiv ℝ (fun p : ℝ × ℍ[ℝ] => (p.1 - h p.2, p.2))
          ((φ 0).1 + h (φ 0).2, (φ 0).2)) ?_
        rw [← ContinuousLinearMap.coe_comp, e.unique (hasFDerivAt_id _)]
        exact Function.injective_id
      have e1 : HasFDerivAt (fun v => ((φ v).1 + h (φ v).2, (φ v).2)) (T.comp (fderiv ℝ φ 0)) 0 :=
        HasFDerivAt.comp (g := fun p : ℝ × ℍ[ℝ] => (p.1 + h p.2, p.2)) 0 (hΦd _).hasFDerivAt
          (hφ.differentiable (by simp) 0).hasFDerivAt
      have e2 : HasFDerivAt δ (T.comp (fderiv ℝ (fun y => ((δ y).1 - h (δ y).2, (δ y).2)) 0))
          0 := by
        have e := HasFDerivAt.comp (g := fun p : ℝ × ℍ[ℝ] => (p.1 + h p.2, p.2)) 0
          (hΦd ((δ 0).1 - h (δ 0).2, (δ 0).2)).hasFDerivAt
          ((hΨ.comp hδ).differentiable (by simp) 0).hasFDerivAt
        rw [← hφ0] at e
        simpa only [Function.comp_def, sub_add_cancel, Prod.mk.eta] using e
      have e := htr (fun v => ((φ v).1 + h (φ v).2, (φ v).2)) (hΦ.comp hφ) ?_ ?_ ?_
      · rw [e1.fderiv, e2.fderiv] at e
        refine Function.Injective.of_comp (f := T) ?_
        simpa only [Function.comp_def, map_add, ContinuousLinearMap.comp_apply] using e
      · simp only [hφ0, sub_add_cancel, Prod.mk.eta]
      · filter_upwards [hφR] with v hv
        simpa only [shearSet, mem_ofPred_eq, add_sub_cancel_right, Prod.mk.eta] using hv
      · rw [e1.fderiv]
        exact hT.comp hφi

end Model

end FurtherProofs.SingularCobordism
