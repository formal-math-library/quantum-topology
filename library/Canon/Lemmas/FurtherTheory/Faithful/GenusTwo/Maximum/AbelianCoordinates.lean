/-
The determinants of the Szegő kernel along the families at abelian representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.AbelianFamily
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.HiggsField
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.ImmersionModuli
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.ImmersionReducible
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Separation

/-!
# The Szegő coordinates at an abelian representation of genus two

The classes near a reducible class that is not central are those of a family with six parameters:
four angles, along which the class stays reducible, and two heights, whose common sign does not
change the class.  So the coordinates of the moduli space by the determinants of the Szegő kernel
are stationary in the heights.  They are an immersion in the angles, since the values of the Szegő
kernel determine the velocity of a curve of reducible classes.

## Main result

* `FurtherTheory.Faithful.exists_hasFDerivAt_szegoCoordinates`: the derivative of the coordinates
  along the family.
-/

open Complex FlatConnection LowDimensionalTopology.TwistedHodge QuantumRep.SUn Filter Metric Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups Matrix.Norms.L2Operator Quaternion

noncomputable section

namespace FurtherTheory.Faithful

/-- The derivative of a function in a direction in which it is even vanishes. -/
theorem apply_eq_zero_of_even {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F : E → V} {F' : E →L[ℝ] V} (hF : HasFDerivAt F F' 0)
    {e : E} (h : ∀ᶠ s : ℝ in 𝓝 0, F (s • -e) = F (s • e)) : F' e = 0 := by
  have h1 : ∀ e : E, HasDerivAt (fun s : ℝ => F (s • e)) (F' e) 0 := fun e =>
    hF.comp_hasDerivAt_of_eq 0 (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const e)
      (zero_smul ℝ e).symm
  have h2 := (h1 e).unique ((h1 (-e)).congr_of_eventuallyEq (h.mono fun s hs => hs.symm))
  rw [map_neg] at h2
  have := IsAddTorsionFree.of_isTorsionFree ℝ V
  exact self_eq_neg.1 h2

/-- The matrix entries of a family of representations are smooth when its quadruples are. -/
theorem Tip.contDiffAt_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → Tip.Rep} {y : E} (h : ContDiffAt ℝ ∞ (fun y => Tip.quad (G y)) y) :
    ContDiffAt ℝ ∞ (fun y => entries (G y)) y := by
  refine contDiffAt_pi.2 fun x => contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
  have h1 : (fun y => entries (G y) x i j) = fun y =>
      (LinearMap.toContinuousLinearMap ((Matrix.entryLinearMap ℝ ℂ i j).comp
        Quaternion.toMatrix.toLinearMap)) (Tip.quad (G y) x) := funext fun y => by
    rw [entries, ← Tip.toMatrix_quat]
    rfl
  rw [h1]
  exact (ContinuousLinearMap.contDiff _).contDiffAt.comp y (contDiffAt_pi.1 h x)

variable {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}

/-- The matrices of a smooth curve of representations are smooth. -/
theorem contDiffAt_surfaceHom_val {γ : ℝ → Tip.Rep} {t : ℝ}
    (hγ : ContDiffAt ℝ ∞ (fun t => entries (γ t)) t) (δ : RelatorGroup 2) :
    ContDiffAt ℝ ∞ (fun t => (surfaceHom (γ t) δ).1) t := contDiffAt_of_entries fun i k => by
  obtain ⟨F, hF, h⟩ := exists_contDiff_surfaceHom δ i k
  simp only [h]
  exact hF.contDiffAt.comp t hγ

/-- The Szegő kernels of a smooth curve of representations are smooth. -/
theorem contDiffAt_szegoKernel_curve (hh : IsTeichmullerPoint h) {γ : ℝ → Tip.Rep}
    (hγ : ContDiffAt ℝ ∞ (fun t => entries (γ t)) 0)
    (h0 : HasNoSpinor (markingHom h) (surfaceHom (γ 0))) :
    (∀ᶠ t in 𝓝 0, IsSzegoKernel (markingHom h) (surfaceHom (γ t))
      (szegoKernel (markingHom h) (surfaceHom (γ t)))) ∧
      ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, (∀ γ, moebius (markingHom h γ) w ≠ z) →
        ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℂ =>
          szegoKernel (markingHom h) (surfaceHom (γ p.1)) p.2.1 p.2.2) (0, z, w) := by
  have hpc := isProperCocompact_markingHom le_rfl hh
  have hfree := eq_one_of_moebius_markingHom le_rfl hh
  have hF : IsSpinorFamily univ (0 : ℝ) (fun _ => markingHom h) fun t => surfaceHom (γ t) := by
    refine ⟨mem_univ _, hpc, fun γ i k => ⟨fun _ => _, contDiffAt_const, fun _ _ => rfl⟩,
      fun δ i k => ?_⟩
    obtain ⟨F, hF, h⟩ := exists_contDiff_surfaceHom δ i k
    exact ⟨fun t => F (entries (γ t)), hF.contDiffAt.comp 0 hγ, fun t _ => h _⟩
  have hS : ∀ᶠ t in 𝓝 (0 : ℝ), IsSzegoKernel (markingHom h) (surfaceHom (γ t))
      (szegoKernel (markingHom h) (surfaceHom (γ t))) := by
    have := hF.eventually_hasNoSpinor h0
    rw [nhdsWithin_univ] at this
    exact this.mono fun t ht => ht.isSzegoKernel hpc hfree
  refine ⟨hS, fun z hz w hw hn => contDiffAt_of_entries fun i k => ?_⟩
  exact (hF.isSmoothWithin_szegoKernel hfree h0 (by rwa [nhdsWithin_univ]) hz hw hn i k).contDiffAt
    (by simp)

section Family

variable {c s ε : Fin 2 × Fin 2 → ℝ} {hε : ∀ x, ε x * ε x = 1} {x₀ : Fin 2 × Fin 2} {r : ℝ}
  {G : Tip.AbelianCoord → Tip.Rep} (hr : 0 < r)
  (hG : ∀ y ∈ ball (0 : Tip.AbelianCoord) r, Tip.IsRegularCoord c s y ∧
    Tip.IsSlit (Tip.abelianFamily c s y) ∧
      Tip.quad (G y) = Tip.shift hε x₀ (Tip.toRep (Tip.abelianFamily c s y)))
include hG

/-- The representations of the family are smooth in the parameters. -/
theorem Tip.contDiffAt_quad_abelianRep {y : Tip.AbelianCoord} (hy : y ∈ ball 0 r) :
    ContDiffAt ℝ ∞ (fun y => Tip.quad (G y)) y := by
  obtain ⟨h1, h2, -⟩ := hG y hy
  refine ((Tip.shift hε x₀).contDiff.contDiffAt.comp y
    ((Tip.contDiffAt_toRep h2).comp y (Tip.contDiffAt_abelianFamily h1))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz using (hG z hz).2.2

/-- Changing the sign of the last two parameters does not change the class. -/
theorem Tip.mk_abelianRep_neg {t : Fin 2 × Fin 2 → ℝ} {η : Fin 2 → ℝ}
    (h1 : (t, η) ∈ ball (0 : Tip.AbelianCoord) r) (h2 : (t, -η) ∈ ball (0 : Tip.AbelianCoord) r) :
    (Quotient.mk'' (G (t, -η)) : SpecialUnitaryModuli 2 2 0) = Quotient.mk'' (G (t, η)) := by
  have hk : ‖Tip.flat (0, 1, 0)‖ = 1 := (Tip.norm_flat_eq_one_iff _).2 (by simp)
  refine (Tip.mk_eq_iff.2 ⟨_, hk, ?_⟩).symm
  rw [(hG _ h1).2.2, (hG _ h2).2.2, ← (Tip.isSymmetry_shift hε x₀).conjQuad,
    ← Tip.toRep_conjQuad hk, Tip.abelianFamily_neg]

/-- The reducible representations of the family. -/
theorem Tip.quad_abelianRep_zero {t : Fin 2 × Fin 2 → ℝ}
    (h1 : (t, 0) ∈ ball (0 : Tip.AbelianCoord) r) :
    Tip.quad (G (t, 0)) = Tip.shift hε x₀ (Tip.abelianFamily c s (t, 0)) := by
  obtain ⟨-, h2, h3⟩ := hG _ h1
  rw [h3, (Tip.isCommuting_of_eq_zero rfl).toRep_eq h2]

/-- **Three values of the determinant of the Szegő kernel are an immersion of the reducible
representations of the family.** -/
theorem eq_zero_of_hasDerivAt_szegoDet (hh : IsTeichmullerPoint h) {x : Fin 3 → ℂ}
    {m : Fin 3 → ℂ → ℂ} (hx : Szego.IsTriple (markingHom h) x m)
    (hcs : ∀ x, c x ^ 2 + s x ^ 2 = 1) (hs : 0 < s (0, 0)) (hr : 0 < r)
    (hD : Quotient.mk'' (G 0) ∉ spinorLocus h) {t : Fin 2 × Fin 2 → ℝ}
    (hv : ∀ k, HasDerivAt (fun u : ℝ =>
      szegoDet h (x (k + 1)) (x (k + 2)) (Quotient.mk'' (G (u • (t, 0))))) 0 0) : t = 0 := by
  have hpc := isProperCocompact_markingHom le_rfl hh
  have hfree := eq_one_of_moebius_markingHom le_rfl hh
  set γ : ℝ → Tip.Rep := fun u => G (u • (t, 0)) with hγdef
  have hγ0 : γ 0 = G 0 := congrArg G (zero_smul ℝ _)
  have hline : ContDiff ℝ ∞ fun u : ℝ => u • ((t, 0) : Tip.AbelianCoord) := by fun_prop
  have hγq : ContDiffAt ℝ ∞ (fun u => Tip.quad (γ u)) 0 :=
    ContDiffAt.comp (g := fun y => Tip.quad (G y)) 0
      (Tip.contDiffAt_quad_abelianRep hG (by simpa using hr)) hline.contDiffAt
  have hγ := Tip.contDiffAt_entries hγq
  -- the quadruples of the curve
  have hq : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x, Tip.quad (γ u) x =
      ε x • Tip.abelianFamily c s (u • t, 0) (x + x₀) := by
    have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), u • ((t, 0) : Tip.AbelianCoord) ∈ ball 0 r :=
      hline.continuous.continuousAt.eventually_mem (isOpen_ball.mem_nhds (by simpa using hr))
    filter_upwards [h1] with u hu x
    rw [Prod.smul_mk, smul_zero] at hu
    simp only [hγdef, Prod.smul_mk, smul_zero]
    rw [Tip.quad_abelianRep_zero hG hu, Tip.shift_apply]
  have hflat : ∀ (u : ℝ) x, ∃ a b, Tip.abelianFamily c s (u • t, 0) x = Tip.flat (a, b, 0) :=
    fun u x => ⟨_, _, by
      have h1 : Tip.heights c s (u • t, 0) x = 0 := by
        obtain ⟨i, j⟩ := x
        fin_cases i <;> fin_cases j <;> simp [Tip.heights, Tip.secondHeight]
      rw [Tip.abelianFamily, h1, Tip.arcPoint]⟩
  -- they commute with one matrix
  obtain ⟨U, hU⟩ := Tip.exists_quat_eq ((Tip.norm_flat_eq_one_iff (0, 1, 0)).2 (by simp))
  have hcomm : ∀ᶠ u in 𝓝 0, ∀ δ, (surfaceHom (γ u) δ).1 * U.1 = U.1 * (surfaceHom (γ u) δ).1 := by
    filter_upwards [hq] with u hu δ
    have h1 : (MulAut.conj U).toMonoidHom.comp (surfaceHom (γ u)) = surfaceHom (γ u) :=
      PresentedGroup.ext fun x => by
        refine Tip.quat_injective ?_
        have h2 : Commute (Tip.quat U) (Tip.quad (γ u) x) := by
          obtain ⟨a, b, hab⟩ := hflat u (x + x₀)
          rw [hU, hu, hab, ← map_smul]
          exact (Tip.commute_flat_iff _ _).2 (by simp)
        change Tip.quat (U * surfaceHom (γ u) (PresentedGroup.of x) * U⁻¹) =
          Tip.quat (surfaceHom (γ u) (PresentedGroup.of x))
        rw [surfaceHom_of, map_mul, map_mul, Tip.quat_inv]
        change Tip.quat U * Tip.quad (γ u) x * star (Tip.quat U) = Tip.quad (γ u) x
        rw [h2.eq, mul_assoc, Tip.mul_star_of_norm (Tip.norm_quat U), mul_one]
    have h3 : U * surfaceHom (γ u) δ * U⁻¹ = surfaceHom (γ u) δ := DFunLike.congr_fun h1 δ
    exact congrArg Subtype.val (mul_inv_eq_iff_eq_mul.1 h3).symm
  have hU0 : U.1.trace = 0 := by
    rw [← Tip.toMatrix_quat, hU, Quaternion.toMatrix_apply, Matrix.trace_fin_two]
    simp
  have hU1 : U.1.det ≠ 0 := by
    rw [(Matrix.mem_specialUnitaryGroup_iff.1 U.2).2]
    exact one_ne_zero
  -- the curve does not begin at a central representation
  have hc : ∃ δ, ∀ a : ℂ, (surfaceHom (γ 0) δ).1 ≠ a • 1 := by
    refine ⟨PresentedGroup.of x₀, fun a ha => ?_⟩
    rw [surfaceHom_of] at ha
    have h1 : (Tip.quad (γ 0) x₀).imI = 0 := by
      have h2 : Quaternion.toMatrix (Tip.quad (γ 0) x₀) = a • 1 := (Tip.toMatrix_quat _).trans ha
      have h3 := congrFun (congrFun h2 0) 0
      have h4 := congrFun (congrFun h2 1) 1
      simp only [Quaternion.toMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h3 h4
      have h5 := congrArg Complex.im (h3.trans h4.symm)
      simp at h5
      linarith
    have h2 : x₀ + x₀ = 0 := by
      have := Tip.add_add_self 0 x₀
      rwa [zero_add] at this
    rw [hq.self_of_nhds, zero_smul, h2, Prod.mk_zero_zero, Tip.abelianFamily_zero] at h1
    simp only [Quaternion.imI_smul, Tip.imI_flat, smul_eq_mul, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · simpa [h1] using hε x₀
    · exact hs.ne' h1
  obtain ⟨hS, hSs⟩ := contDiffAt_szegoKernel_curve hh hγ (mk_notMem_spinorLocus.1 (hγ0 ▸ hD))
  have h1 := Szego.deriv_eq_zero_of_values hpc hfree (finrank_differentials hpc) hS hSs
    (fun δ => (contDiffAt_surfaceHom_val hγ δ).differentiableAt (by simp)) hU0 hU1 hcomm hc hx
    fun k => (hv k).congr_of_eventuallyEq (hS.mono fun u hu =>
      (szegoDet_mk le_rfl hh hu (hx.mem _) (hx.mem _)).symm)
  -- so the quadruples are stationary, and with them the angles
  have h2 : ∀ x, HasDerivAt (fun u => Tip.quad (γ u) x) 0 0 := fun x => by
    have h3 := ((contDiffAt_surfaceHom_val hγ (PresentedGroup.of x)).differentiableAt
      (by simp)).hasDerivAt
    rw [h1] at h3
    simp only [surfaceHom_of] at h3
    exact (Quaternion.ofMatrixCLM.hasFDerivAt.comp_hasDerivAt 0 h3).congr_deriv (map_zero _)
  funext x
  let ℓ : ℍ[ℝ] →ₗ[ℝ] ℝ :=
    { toFun := fun q => ε (x + x₀) * (q.imI * c x - q.re * s x)
      map_add' := fun p q => by simp; ring
      map_smul' := fun a q => by simp; ring }
  have h3 : HasDerivAt (fun u => ℓ (Tip.quad (γ u) (x + x₀))) 0 0 :=
    ((LinearMap.toContinuousLinearMap ℓ).hasFDerivAt.comp_hasDerivAt 0 (h2 _)).congr_deriv
      (map_zero ℓ)
  have h4 : HasDerivAt (fun u : ℝ => u * t x) (t x) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (t x)
  refine h4.unique (h3.congr_of_eventuallyEq ?_)
  filter_upwards [hq] with u hu
  have h5 : ℓ (Tip.quad (γ u) (x + x₀)) = ε (x + x₀) * (ε (x + x₀) *
      ((Tip.abelianFamily c s (u • t, 0) x).imI * c x -
        (Tip.abelianFamily c s (u • t, 0) x).re * s x)) := by
    rw [hu, Tip.add_add_self]
    simp [ℓ]
  rw [h5, ← mul_assoc, hε, one_mul]
  simp only [Tip.abelianFamily, Tip.arcPoint, Tip.side, Tip.re_flat, Tip.imI_flat, Pi.smul_apply,
    smul_eq_mul]
  linear_combination (-(u * t x)) * hcs x

/-- **The coordinates by the determinants of the Szegő kernel along the family**: the derivative
vanishes in the directions that leave the reducible classes, and is injective on the others. -/
theorem exists_hasFDerivAt_szegoCoordinates (hh : IsTeichmullerPoint h) {x : Fin 3 → ℂ}
    {m : Fin 3 → ℂ → ℂ} (hx : Szego.IsTriple (markingHom h) x m)
    (hcs : ∀ x, c x ^ 2 + s x ^ 2 = 1) (hs : 0 < s (0, 0)) (hr : 0 < r)
    (hD : Quotient.mk'' (G 0) ∉ spinorLocus h) :
    ∃ F' : Tip.AbelianCoord →L[ℝ] (Fin 4 → ℂ),
      HasFDerivAt (fun y => szegoCoordinates h x (Quotient.mk'' (G y))) F' 0 ∧
        (∀ y, F' y 0 = 0) ∧ (∀ η, F' (0, η) = 0) ∧ ∀ t, F' (t, 0) = 0 → t = 0 := by
  have hne : ∀ k : Fin 3, k + 2 ≠ k + 1 := by decide
  have h1 : ∀ k, DifferentiableAt ℝ (fun y =>
      szegoDet h (x (k + 1)) (x (k + 2)) (Quotient.mk'' (G y))) 0 := fun k =>
    ((isEntrySmoothAt_szegoDet (T := ℝ) (h := fun _ => h) (t := 0) le_rfl (fun _ => hh)
      (fun _ _ _ => contDiffAt_const) hD (hx.mem _) (hx.mem _)
      fun γ => hx.moebius_ne (hne k) γ).comp (τ := fun _ => 0) contDiffAt_const
        (Tip.contDiffAt_entries (Tip.contDiffAt_quad_abelianRep hG (mem_ball_self hr)))
      ).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun y => szegoCoordinates h x (Quotient.mk'' (G y))) 0 := by
    refine differentiableAt_pi.2 fun i => ?_
    cases i using Fin.cases with
    | zero => exact differentiableAt_const 1
    | succ k => exact conjCLE.differentiableAt.comp 0 (h1 k)
  refine ⟨_, h2.hasFDerivAt, fun y => ?_, fun η => ?_, fun t ht => ?_⟩
  · have h3 := hasFDerivAt_pi'.1 h2.hasFDerivAt 0
    exact DFunLike.congr_fun (h3.unique (hasFDerivAt_const 1 0)) y
  · refine apply_eq_zero_of_even h2.hasFDerivAt ?_
    have h3 : ∀ η : Fin 2 → ℝ, ∀ᶠ u : ℝ in 𝓝 0, (0, u • η) ∈ ball (0 : Tip.AbelianCoord) r :=
      fun η => ContinuousAt.eventually_mem (by fun_prop) (isOpen_ball.mem_nhds (by simpa using hr))
    filter_upwards [h3 η, h3 (-η)] with u h4 h5
    rw [smul_neg] at h5
    simp only [Prod.smul_mk, Prod.neg_mk, smul_neg, neg_zero, smul_zero]
    rw [Tip.mk_abelianRep_neg hG h4 h5]
  · refine eq_zero_of_hasDerivAt_szegoDet hG hh hx hcs hs hr hD fun k => ?_
    have h3 : HasDerivAt (fun u : ℝ => u • ((t, 0) : Tip.AbelianCoord)) (t, 0) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const ((t, 0) : Tip.AbelianCoord)
    have h4 := hasDerivAt_pi.1 (h2.hasFDerivAt.comp_hasDerivAt_of_eq 0 h3 (zero_smul ℝ _).symm)
      k.succ
    rw [ht] at h4
    simpa [szegoCoordinates, Function.comp_def] using
      (conjCLE : ℂ ≃L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt 0 h4

end Family

end FurtherTheory.Faithful
