/-
The differentials of the ratios of sections of the prequantum line bundle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ProjectiveFrame
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Coefficient

/-!
# Differentials of ratios of sections

The covariant derivative of a section of the prequantum line bundle at a point of the circle bundle
is a covector of the moduli space.  For two sections `s` and `t` the covector `s ∇t - t ∇s` is the
differential of the ratio `t / s`, times the square of `s`.

## Main definitions and results

* `FurtherTheory.Faithful.sectionForm`: the covariant derivative as a covector.
* `FurtherTheory.Faithful.ratioForm`: the covector `s ∇t - t ∇s`.
* `FurtherTheory.Faithful.ratioForm_mul`: it is the differential of a ratio.
-/

open Complex FlatConnection QuantumRep.SUn Disproofs Topology
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- The differential at one point of a smooth family of functions is smooth in the parameter. -/
theorem contDiffAt_dComplex_param {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
    [IsManifold (𝓡 n) ∞ P] {F : V × P → ℂ} {y : V} {p : P}
    (hF : ContMDiffAt (𝓘(ℝ, V).prod (𝓡 n)) 𝓘(ℝ, ℂ) ∞ F (y, p))
    (hd : ∀ᶠ y in 𝓝 y, MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℂ) (fun q => F (y, q)) p) :
    ContDiffAt ℝ ∞ (fun y => dComplex (𝓡 n) (fun q => F (y, q)) p) y := by
  let φ := extChartAt (𝓡 n) p
  have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ φ.symm (φ p) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt
      (extChartAt_target_mem_nhds p)
  have hp : φ.symm (φ p) = p := extChartAt_to_inv p
  have h2 : ContDiffAt ℝ ∞ (fun x : V × EuclideanSpace ℝ (Fin n) => F (x.1, φ.symm x.2))
      (y, φ p) := by
    have h3 : ContMDiffAt 𝓘(ℝ, V × EuclideanSpace ℝ (Fin n)) (𝓘(ℝ, V).prod (𝓡 n)) ∞
        (fun x : V × EuclideanSpace ℝ (Fin n) => (x.1, φ.symm x.2)) (y, φ p) :=
      contDiffAt_fst.contMDiffAt.prodMk (ContMDiffAt.comp (y, φ p) (g := φ.symm) h1
        contDiffAt_snd.contMDiffAt)
    exact (ContMDiffAt.comp (y, φ p) (g := F) (by simpa only [hp] using hF) h3).contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fun w => F (y, φ.symm w)) (φ p)) y :=
    ContDiffAt.fderiv (f := fun y w => F (y, φ.symm w)) (g := fun _ => φ p) (n := ∞) h2
      contDiffAt_const (by simp)
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hd] with y' hy'
  rw [dComplex, hy'.mfderiv]
  simp [φ, fderivWithin_univ, writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- Tangent vectors of the moduli space have horizontal lifts. -/
theorem exists_horizontalLift (p : IrrTotal Q) :
    ∃ L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n + 1)),
      ∀ X, Q.dproj p (L X) = X ∧ Q.θ p (L X) = 0 := by
  obtain ⟨D, -, hDp⟩ := exists_dprojL Q p
  let θ : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℝ := Q.θ p
  have h : ⇑(D.toLinearMap.prod θ.toLinearMap) =
      fun v : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) => (Q.dproj p v, (Q.θ p v : ℝ)) :=
    funext fun v => Prod.ext (hDp v).symm rfl
  let e := LinearEquiv.ofBijective (D.toLinearMap.prod θ.toLinearMap) (h ▸ bijective_dproj_θ Q p)
  refine ⟨(e.symm.toLinearMap.comp (LinearMap.inl ℝ _ ℝ)).toContinuousLinearMap, fun X => ?_⟩
  have h1 := e.apply_symm_apply (X, 0)
  exact ⟨(hDp _).trans (congrArg Prod.fst h1), congrArg Prod.snd h1⟩

/-- The horizontal lift of the tangent vectors of the moduli space to a point of the circle
bundle. -/
def horizontalLift (p : IrrTotal Q) :
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n + 1)) :=
  (exists_horizontalLift Q p).choose

variable {Q}

/-- The covariant derivative of a section as a covector of the moduli space. -/
def sectionForm (s : IrrTotal Q → ℂ) (p : IrrTotal Q) :
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ :=
  (dComplex (𝓡 (moduliDim g n + 1)) s p).comp (horizontalLift Q p)

/-- The covector `s ∇t - t ∇s`. -/
def ratioForm (s t : IrrTotal Q → ℂ) (p : IrrTotal Q) :
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ :=
  s p • sectionForm t p - t p • sectionForm s p

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
  {s t : IrrTotal Q → ℂ} {p : IrrTotal Q}

theorem sectionForm_dproj (hs : Q.IsHolomorphicAt h hh 1 s p)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    sectionForm s p (Q.dproj p v) = Q.cov 1 s p v := by
  obtain ⟨D, -, hDp⟩ := exists_dprojL Q p
  have hL := (exists_horizontalLift Q p).choose_spec (Q.dproj p v)
  change Q.dproj p (horizontalLift Q p _) = _ ∧ Q.θ p (horizontalLift Q p _) = 0 at hL
  have h1 : Q.dproj p (v - horizontalLift Q p (Q.dproj p v)) = 0 := by
    rw [hDp, map_sub, ← hDp, ← hDp, hL.1, sub_self]
  have h2 := mfderiv_of_dproj_eq_zero hs h1
  have h3 : (Q.θ p (v - horizontalLift Q p (Q.dproj p v)) : ℝ) = Q.θ p v := by
    refine ((Q.θ p).map_sub v _).trans ?_
    rw [hL.2, sub_zero]
  have h4 : dComplex (𝓡 (moduliDim g n + 1)) s p (v - horizontalLift Q p (Q.dproj p v)) =
      -((1 : ℕ+) * Q.θ p v : ℝ) * I * s p := by
    rw [← h3]
    exact h2
  rw [map_sub] at h4
  simp only [QuantumModuli.cov, covDeriv, PNat.one_coe, Nat.cast_one, one_mul] at h4 ⊢
  change dComplex (𝓡 (moduliDim g n + 1)) s p (horizontalLift Q p (Q.dproj p v)) =
    dComplex (𝓡 (moduliDim g n + 1)) s p v + _
  linear_combination -h4

/-- The covariant derivatives of holomorphic sections are complex linear. -/
theorem sectionForm_complexStructure (hs : Q.IsHolomorphicAt h hh 1 s p)
    (X : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    sectionForm s p (Q.complexStructure h hh (Q.projIrr p) X) = I * sectionForm s p X := by
  obtain ⟨D, hD, hDp⟩ := exists_dprojL Q p
  obtain ⟨v, rfl⟩ := hD X
  obtain ⟨w, hw⟩ := hD (Q.complexStructure h hh (Q.projIrr p) (D v))
  rw [← hw, ← hDp, ← hDp, sectionForm_dproj hs, sectionForm_dproj hs]
  exact hs v w (by rw [hDp, hDp, hw])

theorem ratioForm_complexStructure (hs : Q.IsHolomorphicAt h hh 1 s p)
    (ht : Q.IsHolomorphicAt h hh 1 t p) (X : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    ratioForm s t p (Q.complexStructure h hh (Q.projIrr p) X) = I * ratioForm s t p X := by
  simp only [ratioForm, sub_apply, smul_apply, smul_eq_mul, sectionForm_complexStructure hs,
    sectionForm_complexStructure ht]
  ring

/-- **The differential of a ratio**: the covector of the products of one section with two
functions. -/
theorem ratioForm_mul {e : IrrTotal Q → ℂ} {φ χ : irreducibleModuli g n d → ℂ}
    (hs : Q.IsHolomorphicAt h hh 1 s p) (ht : Q.IsHolomorphicAt h hh 1 t p)
    (he : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) e p)
    (hφ : letI := Q.charted; MDifferentiableAt (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) φ (Q.projIrr p))
    (hχ : letI := Q.charted; MDifferentiableAt (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) χ (Q.projIrr p))
    (hsφ : s =ᶠ[𝓝 p] fun q => φ (Q.projIrr q) * e q)
    (htχ : t =ᶠ[𝓝 p] fun q => χ (Q.projIrr q) * e q) :
    letI := Q.charted
    ratioForm s t p = (e p ^ 2) • (φ (Q.projIrr p) • dComplex (𝓡 (moduliDim g n)) χ (Q.projIrr p) -
      χ (Q.projIrr p) • dComplex (𝓡 (moduliDim g n)) φ (Q.projIrr p)) := by
  let := Q.charted
  let := Q.isManifold
  have hπ : MDifferentiableAt (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) Q.projIrr p :=
    Q.contMDiff_proj.mdifferentiable (by simp) p
  have key : ∀ {s : IrrTotal Q → ℂ} {φ : irreducibleModuli g n d → ℂ},
      Q.IsHolomorphicAt h hh 1 s p → MDifferentiableAt (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) φ (Q.projIrr p) →
      (s =ᶠ[𝓝 p] fun q => φ (Q.projIrr q) * e q) → ∀ v, sectionForm s p (Q.dproj p v) =
        dComplex (𝓡 (moduliDim g n)) φ (Q.projIrr p) (Q.dproj p v) * e p +
          φ (Q.projIrr p) * Q.cov 1 e p v := fun hs hφ hsφ v =>
    (sectionForm_dproj hs v).trans ((covDeriv_congr Q.θ hsφ _ v).trans
      (covDeriv_mul_base Q.θ _ hπ hφ he v))
  obtain ⟨D, hD, hDp⟩ := exists_dprojL Q p
  refine ContinuousLinearMap.ext fun X => ?_
  obtain ⟨v, rfl⟩ := hD X
  simp only [ratioForm, sub_apply, smul_apply, smul_eq_mul, ← hDp, key hs hφ hsφ, key ht hχ htχ,
    hsφ.self_of_nhds, htχ.self_of_nhds]
  ring

section Sum

variable {ι : Type*} [Fintype ι] {s : ι → IrrTotal Q → ℂ} {p : IrrTotal Q}
    (hs : ∀ j, ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ (s j) p) (a b : ι → ℂ)

include hs

/-- The covariant derivatives of linear combinations. -/
theorem sectionForm_sum (v : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    sectionForm (fun q => ∑ j, a j * s j q) p v = ∑ j, a j * sectionForm (s j) p v := by
  let L : (ι → ℂ) →L[ℝ] ℂ := ∑ j, a j • ContinuousLinearMap.proj j
  have hL : ∀ w, L w = ∑ j, a j * w j := fun w => by simp [L, sum_apply]
  have h := dComplex_comp (F := L) hs L.differentiableAt (horizontalLift Q p v)
  simp only [hL, L.fderiv] at h
  exact h

/-- The covectors of the ratios of linear combinations. -/
theorem ratioForm_sum :
    ratioForm (fun q => ∑ j, a j * s j q) (fun q => ∑ j, b j * s j q) p =
      ∑ x : ι × ι, (a x.1 * b x.2) • ratioForm (s x.1) (s x.2) p := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ratioForm, sub_apply, smul_apply, sum_apply, smul_eq_mul, sectionForm_sum hs,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  conv_lhs => enter [2]; rw [Finset.sum_comm]
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Sum

end FurtherTheory.Faithful

end
