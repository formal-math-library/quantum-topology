/-
Homomorphisms with poles that change a family of flat bundles in a given way at the marked point.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Coordinates.FlatFamily
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.GluingFamily

/-!
# The linearised gluing equation

A family of homomorphisms with poles glues the bundles over a chart of the moduli space.  Its
derivative at the marked point can be prescribed: there are a direction of the parameters, a
homomorphism with poles and a holomorphic matrix on the disc that give it together.

## Main result

* `LaszloRoute.exists_tangent_section`
-/

noncomputable section

open Complex Filter Set Topology Metric FlatConnection QuantumRep.SUn
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups Matrix.Norms.L2Operator

namespace LaszloRoute

section Param

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℂ V] {F : E → ℂ → V} {x₀ : E} {z : ℂ}

/-- The derivative in a direction of the parameters of a smooth family of holomorphic functions is
holomorphic. -/
theorem differentiableAt_fderiv_param (hF : ContDiffAt ℝ ∞ (fun q : E × ℂ => F q.1 q.2) (x₀, z))
    {y : E} (hd : ∀ᶠ τ in 𝓝 (0 : ℝ), DifferentiableAt ℂ (F (x₀ + τ • y)) z) :
    DifferentiableAt ℂ (fun w => fderiv ℝ (fun x => F x w) x₀ y) z := by
  have h0 : ContDiffAt ℝ 2 (fun q : E × ℂ => F q.1 q.2) (x₀ + (0 : ℝ) • y, z) := by
    simpa using hF.of_le (by norm_cast)
  have h1 : ContDiffAt ℝ 2 (fun q : ℝ × ℂ => F (x₀ + q.1 • y) q.2) (0, z) :=
    h0.comp (g := fun q : E × ℂ => F q.1 q.2) (f := fun q : ℝ × ℂ => (x₀ + q.1 • y, q.2)) (0, z)
      (by fun_prop)
  refine (LaszloHitchin.differentiableAt_deriv_param h1 hd).congr_of_eventuallyEq ?_
  have hr : ContinuousAt (fun w : ℂ => (x₀, w)) z := by fun_prop
  filter_upwards [hr.eventually ((hF.of_le (m := 1) (by norm_cast)).eventually (by simp))] with w hw
  have h3 : DifferentiableAt ℝ (fun x => F x w) x₀ :=
    (hw.differentiableAt one_ne_zero).comp x₀ (f := fun x => (x, w)) (by fun_prop)
  exact h3.lineDeriv_eq_fderiv.symm

end Param

variable {g N : ℕ} [NeZero N] {d : ZMod N} {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {t₀ : T} {c : ModuliChart g N d}
  {u₀ : EuclideanSpace ℝ (Fin (moduliDim g N))} {r : ℝ} {n : ℕ}
  {U : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ}
  {F G : T × ChartParam g N → ℂ → Matrix (Fin N) (Fin N) ℂ}

/-- The linearised gluing equation. -/
theorem exists_tangent_section (hg : 2 ≤ g) (hh : IsTeichmullerPoint (h t₀))
    (hr : IsMarkedDisc (mirrorHom (h t₀)) r) (hu : u₀ ∈ c.target)
    (hF : IsPolarHomFamily (t₀, u₀, (0 : Fin g × Fin 2 → ℝ)) (fun x => mirrorHom (h x.1)) U
      (fun x => chartValue c x.2) r n F G)
    {B w P e : ℂ → Matrix (Fin N) (Fin N) ℂ} (hB : DifferentiableOn ℂ B (ball 0 r))
    (hBu : ∀ s ∈ ball (0 : ℂ) r, IsUnit (B s))
    (hBF : ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 → B s = F (t₀, u₀, 0) (I + s) * w s)
    (hw : ∀ s ≠ 0, DifferentiableAt ℂ w s) (hP : DifferentiableOn ℂ P (ball 0 r))
    (hPw : ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 → w s * P s = s ^ n • 1)
    (he : DifferentiableOn ℂ e (ball 0 r)) :
    ∃ (y : ChartParam g N) (S gS β : ℂ → Matrix (Fin N) (Fin N) ℂ),
      IsPolarHom (mirrorHom (h t₀)) U (chartValue c (u₀, 0)) r n S gS ∧
      DifferentiableOn ℂ β (ball 0 r) ∧ ∀ s ∈ ball (0 : ℂ) r,
        gS s + fderiv ℝ (fun x => G x s) (t₀, u₀, 0) (0, y) - β s * P s = e s := by
  set x₀ : T × ChartParam g N := (t₀, u₀, 0) with hx₀
  -- smoothness of the family
  have hFx : ∀ z ∈ offMarked (mirrorHom (h t₀)), DifferentiableAt ℝ (fun x => F x z) x₀ :=
    fun z hz => ((hF.contDiffAt z hz).differentiableAt (by simp)).comp x₀ (f := fun x => (x, z))
      (by fun_prop)
  have hev := hF.eventually
  -- the function with the given pole
  let E : ℂ → Matrix (Fin N) (Fin N) ℂ := fun s => (s ^ n)⁻¹ • (e s * w s * Ring.inverse (B s))
  have hE : DifferentiableOn ℂ E (ball 0 r \ {0}) := fun s hs => by
    have hb := isOpen_ball.mem_nhds hs.1
    exact (((differentiableAt_id.pow n).inv (pow_ne_zero n hs.2)).smul
      (((he.differentiableAt hb).mul (hw s hs.2)).mul
        ((hB.differentiableAt hb).inverse (hBu s hs.1)))).differentiableWithinAt
  obtain ⟨y, α, β', hα, hαe, hβ', hαβ⟩ := exists_pole_of_deformation hg hh hr hu hE
  have hl0 : Tendsto (fun τ : ℝ => x₀ + τ • ((0 : T), y)) (𝓝 0) (𝓝 x₀) := by
    have h1 : Continuous fun τ : ℝ => x₀ + τ • ((0 : T), y) := by fun_prop
    simpa using h1.tendsto 0
  have hl1 : ∀ τ : ℝ, (x₀ + τ • ((0 : T), y)).1 = t₀ := fun τ => by simp [hx₀]
  have hev' := hl0.eventually hev
  have hl : HasDerivAt (fun τ : ℝ => x₀ + τ • ((0 : T), y)) (0, y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : T), y)).const_add x₀
  have hl2 : HasDerivAt (fun τ : ℝ => ((u₀, 0) : ChartParam g N) + τ • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add ((u₀, 0) : ChartParam g N)
  -- the derivative of the family under the group
  set DF : ℂ → Matrix (Fin N) (Fin N) ℂ := fun z => fderiv ℝ (fun q => F q z) x₀ (0, y) with hDF
  have hgen : ∀ x, ∀ z ∈ offMarked (mirrorHom (h t₀)),
      DF (moebius (mirrorHom (h t₀) (PresentedGroup.of x)) z) * U x =
        fderiv ℝ (fun y => chartValue c y x) (u₀, 0) y * F x₀ z +
        chartValue c (u₀, 0) x * DF z := fun x z hz => by
    have h1 := ((hFx _ (moebius_mem_offMarked (PresentedGroup.of x) hz)
      ).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).mul_const (U x)
    have h2 := (hFx z hz).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    have h3 := ((contDiffAt_chartValue hu 0 x).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl2 (by simp)
    have h4 := h1.unique ((h3.mul h2).congr_of_eventuallyEq (by
      filter_upwards [hev'] with τ hτ
      have h5 := hτ.apply_moebius x z ((hl1 τ).symm ▸ hz)
      rw [hl1] at h5
      exact h5))
    have e1 : x₀ + (0 : ℝ) • ((0 : T), y) = x₀ := by rw [zero_smul, add_zero]
    have e2 : ((u₀, 0) : ChartParam g N) + (0 : ℝ) • y = (u₀, 0) := by rw [zero_smul, add_zero]
    simpa only [Function.comp_apply, e1, e2] using h4
  set S : ℂ → Matrix (Fin N) (Fin N) ℂ := fun z => α z * F x₀ z - DF z with hS
  have hF0 := hev.self_of_nhds
  refine ⟨y, S, fun s => e s + β' s * B s * P s - fderiv ℝ (fun x => G x s) x₀ (0, y),
    fun s => β' s * B s, ⟨fun z hz => ?_, fun x z hz => ?_, ?_, fun s hs h0 => ?_⟩, hβ'.mul hB,
    fun s hs => by beta_reduce; abel⟩
  · refine ((hα z hz).mul (hF0.differentiableAt z hz)).sub
      (differentiableAt_fderiv_param (hF.contDiffAt z hz) ?_)
    filter_upwards [hev'] with τ hτ
    exact hτ.differentiableAt z ((hl1 τ).symm ▸ hz)
  · have h1 : star (chartValue c (u₀, 0) x) * chartValue c (u₀, 0) x = 1 :=
      Matrix.mem_unitaryGroup_iff'.1 (chartValue_mem_unitaryGroup c _ x)
    rw [hS]
    beta_reduce
    rw [sub_mul, mul_assoc, hF0.apply_moebius x z hz, hαe x z hz, hgen x z hz, add_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (star _), h1, one_mul, mul_sub]
    abel
  · refine ((he.add ((hβ'.mul hB).mul hP)).sub fun s hs => ?_)
    refine (differentiableAt_fderiv_param (hF.contDiffAt_disc s hs) ?_).differentiableWithinAt
    filter_upwards [hev'] with τ hτ
    exact hτ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hs)
  · have hI : I + s ∈ offMarked (mirrorHom (h t₀)) :=
      hr.sdiff_subset ⟨by simpa using hs, by simpa using h0⟩
    have h1 : fderiv ℝ (fun x => G x s) x₀ (0, y) = s ^ n • DF (I + s) := by
      have h2 : (fun x => G x s) =ᶠ[𝓝 x₀] fun x => s ^ n • F x (I + s) :=
        hev.mono fun x hx => hx.eq_smul s hs h0
      rw [h2.fderiv_eq, fderiv_fun_const_smul (hFx _ hI)]
      rfl
    have h2 : s ^ n • F x₀ (I + s) = B s * P s := by
      rw [hBF s hs h0, mul_assoc, hPw s hs h0, mul_smul_comm, mul_one]
    have h3 : w s * Ring.inverse (B s) * F x₀ (I + s) = 1 := by
      have h3 := Ring.mul_inverse_cancel _ (hBu s hs)
      nth_rw 1 [hBF s hs h0] at h3
      rw [mul_assoc] at h3
      exact mul_eq_one_comm.1 h3
    have h4 : s ^ n • (E s * F x₀ (I + s)) = e s := by
      simp only [E]
      rw [smul_mul_assoc, smul_smul, mul_inv_cancel₀ (pow_ne_zero n h0), one_smul, mul_assoc (e s),
        mul_assoc (e s), h3, mul_one]
    rw [hS]
    beta_reduce
    rw [hαβ s hs h0, h1, add_mul, smul_sub, smul_add, h4, ← mul_smul_comm, h2, mul_assoc]

end LaszloRoute

end
