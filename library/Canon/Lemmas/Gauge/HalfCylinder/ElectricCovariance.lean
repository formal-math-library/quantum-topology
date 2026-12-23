/-
The electric part of the curvature on a half cylinder changes by conjugation under gauge
transformations.
-/
import Canon.Lemmas.Gauge.HalfCylinder.TemporalGauge
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Gauge covariance of the electric field

If a gauge transformation `u` carries the connection `a + φ dt` to `a' + φ' dt`, the electric field
`∂a/∂t - d_a φ` goes to its conjugate by `u`, at all times including zero.

## Main results

* `Gauge.MatrixBundle.HalfCylinderConnection.hasDerivWithinAt_fderiv_slice`: mixed derivatives
  commute up to the boundary of the half line.
* `Gauge.MatrixBundle.HalfCylinderConnection.GaugeTransformation.Carries.electricField_eq`: the
  covariance.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace Gauge.MatrixBundle.HalfCylinderConnection

/-- A derivative in time and one in space of a function smooth up to time zero commute. -/
theorem hasDerivWithinAt_fderiv_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : ℝ × E → F} {D : Set E}
    (hD : IsOpen D) (hU : ContDiffOn ℝ ∞ U (Ici 0 ×ˢ D)) {t : ℝ} (ht : 0 ≤ t) {z : E} (hz : z ∈ D)
    (v : E) :
    DifferentiableAt ℝ (fun y => derivWithin (fun s => U (s, y)) (Ici 0) t) z ∧
      HasDerivWithinAt (fun s => fderiv ℝ (fun y => U (s, y)) z v)
        (fderiv ℝ (fun y => derivWithin (fun s => U (s, y)) (Ici 0) t) z v) (Ici 0) t := by
  set S : Set (ℝ × E) := Ici 0 ×ˢ D with hS
  have hud : UniqueDiffOn ℝ S := (uniqueDiffOn_Ici 0).prod hD.uniqueDiffOn
  set dU := fderivWithin ℝ U S with hdUdef
  have hdU : DifferentiableOn ℝ dU S :=
    (hU.fderivWithin (m := ∞) hud le_rfl).differentiableOn (by simp)
  have hslice : ∀ s ∈ Ici (0 : ℝ), ∀ y ∈ D,
      HasFDerivAt (fun y' => U (s, y')) ((dU (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
    fun s hs y hy => ((((hU.differentiableOn (by simp)) (s, y) ⟨hs, hy⟩).hasFDerivWithinAt.comp y
      ((hasFDerivAt_prodMk_right s y).hasFDerivWithinAt (s := D))
      (show MapsTo (fun y' => (s, y')) D S from fun y' hy' => ⟨hs, hy'⟩)).hasFDerivAt
        (hD.mem_nhds hy))
  have htime : ∀ y ∈ D, derivWithin (fun s => U (s, y)) (Ici 0) t = dU (t, y) (1, 0) :=
    fun y hy =>
      (((hU.differentiableOn (by simp)) (t, y) ⟨ht, hy⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t
        (HasDerivWithinAt.prodMk (hasDerivWithinAt_id t (Ici 0))
          (hasDerivWithinAt_const t (Ici 0) y))
        (show MapsTo (fun s => (s, y)) (Ici 0) S from fun s hs => ⟨hs, hy⟩)).derivWithin
        (uniqueDiffOn_Ici 0 t ht)
  set B := fderivWithin ℝ dU S (t, z)
  have hB : HasFDerivWithinAt dU B S (t, z) := (hdU (t, z) ⟨ht, hz⟩).hasFDerivWithinAt
  have hsp : HasFDerivAt (fun y => dU (t, y) (1, 0))
      ((ContinuousLinearMap.apply ℝ F ((1, 0) : ℝ × E)).comp
        (B.comp (ContinuousLinearMap.inr ℝ ℝ E))) z :=
    (ContinuousLinearMap.apply ℝ F ((1, 0) : ℝ × E)).hasFDerivAt.comp z
      ((hB.comp z ((hasFDerivAt_prodMk_right t z).hasFDerivWithinAt (s := D))
        (show MapsTo (fun y => (t, y)) D S from fun y hy => ⟨ht, hy⟩)).hasFDerivAt (hD.mem_nhds hz))
  have heq : (fun y => derivWithin (fun s => U (s, y)) (Ici 0) t) =ᶠ[𝓝 z]
      fun y => dU (t, y) (1, 0) :=
    eventually_of_mem (hD.mem_nhds hz) fun y hy => htime y hy
  have hsp' := hsp.congr_of_eventuallyEq heq
  refine ⟨hsp'.differentiableAt, ?_⟩
  have htm : HasDerivWithinAt (fun s => dU (s, z) (0, v)) (B (1, 0) (0, v)) (Ici 0) t :=
    (ContinuousLinearMap.apply ℝ F ((0, v) : ℝ × E)).hasFDerivAt.comp_hasDerivWithinAt t
      (hB.comp_hasDerivWithinAt t
        (HasDerivWithinAt.prodMk (hasDerivWithinAt_id t (Ici 0))
          (hasDerivWithinAt_const t (Ici 0) z))
        (show MapsTo (fun s => (s, z)) (Ici 0) S from fun s hs => ⟨hs, hz⟩))
  have hsymm : B (1, 0) (0, v) = B (0, v) (1, 0) := by
    refine (hU (t, z) ⟨ht, hz⟩).isSymmSndFDerivWithinAt ?_ hud ?_ ⟨ht, hz⟩ (1, 0) (0, v)
    · simp only [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top
    · rw [interior_prod_eq, interior_Ici, hD.interior_eq, closure_prod_eq, closure_Ioi]
      exact ⟨ht, subset_closure hz⟩
  rw [hsp'.fderiv]
  refine (htm.congr_of_mem (fun s hs => ?_) ht).congr_deriv hsymm
  rw [(hslice s hs z hz).fderiv]
  rfl

/-- The algebra behind the covariance of the electric field. -/
theorem transformed_electric_eq {R : Type*} [Ring R] {q U a a' φ φ' u' du ddu : R}
    (hUq : U * q = 1) :
    (-(q * u' * q) * a * U + q * a' * U + q * a * u' + (-(q * u' * q) * du + q * ddu)) -
        ((-(q * du * q) * φ * U + q * φ' * U + q * φ * du + (-(q * du * q) * u' + q * ddu)) +
          ((q * a * U + q * du) * (q * φ * U + q * u') -
            (q * φ * U + q * u') * (q * a * U + q * du))) =
      q * (a' - (φ' + (a * φ - φ * a))) * U := by
  have h : ∀ y : R, U * (q * y) = y := fun y => by rw [← mul_assoc, hUq, one_mul]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, neg_mul, h]
  abel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : MatrixBundle.{w} (𝓡 3) M G}

/-- The value of the local form of a path of connections on a vector has a derivative in time up to
time zero. -/
theorem differentiableWithinAt_form_apply (A : HalfCylinderConnection P) (i : P.ι) {t : ℝ}
    (ht : 0 ≤ t) {x : M} (hx : x ∈ P.baseSet i) (v : TangentSpace (𝓡 3) x) :
    DifferentiableWithinAt ℝ (fun s => (A.spatial s).form i x ![v]) (Ici 0) t := by
  set z := extChartAt (𝓡 3) x x
  have hz : z ∈ P.chartDomain i x := ⟨mem_extChartAt_target x, by simpa [z] using hx⟩
  have hat : ContDiffWithinAt ℝ ∞ (fun s : ℝ =>
      Manifold.formInChartB (𝓡 3) x ((A.spatial s).form i) z) (Ici 0) t :=
    (A.smoothOn_spatial i x (t, z) ⟨ht, hz⟩).comp (g := fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      Manifold.formInChartB (𝓡 3) x ((A.spatial q.1).form i) q.2)
      t (contDiffWithinAt_id.prodMk contDiffWithinAt_const)
      (show MapsTo (fun s : ℝ => (s, z)) (Ici 0) (Ici 0 ×ˢ P.chartDomain i x) from
        fun s hs => ⟨hs, hz⟩)
  have key : ∀ q, q = x → ∀ η : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] 𝔸,
      (show EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] 𝔸 from η q).compContinuousLinearMap
          (tangentCoordChange (𝓡 3) x q q)
        (![v] : Fin 1 → EuclideanSpace ℝ (Fin 3)) = η x ![v] := by
    rintro q rfl η
    refine congrArg (η q) (funext fun j => ?_)
    exact (tangentCoordChange_self (mem_extChartAt_source q)).trans rfl
  refine DifferentiableWithinAt.congr ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
    𝔸 (![v] : Fin 1 → EuclideanSpace ℝ (Fin 3))).differentiableAt.comp_differentiableWithinAt t
      (hat.differentiableWithinAt (by simp))) (fun s _ => ?_) ?_
  all_goals exact (key _ (extChartAt_to_inv x) _).symm

/-- A function smooth in time and space on the half line times a member of the cover, read in a
chart. -/
theorem contDiffOn_comp_symm {f : ℝ → M → 𝔸} {i : P.ι}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, 𝔸) ∞ (fun p : ℝ × M => f p.1 p.2)
      (Ici 0 ×ˢ P.baseSet i)) (x₀ : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      f p.1 ((extChartAt (𝓡 3) x₀).symm p.2)) (Ici 0 ×ˢ P.chartDomain i x₀) :=
  contMDiffOn_iff_contDiffOn.1 (hf.comp
    (contDiff_fst.contMDiff.contMDiffOn.prodMk ((contMDiffOn_extChartAt_symm x₀).comp
      contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2.1)) fun _ hp => ⟨hp.1, hp.2.2⟩)

/-- A function smooth in time and space is differentiable on the slices. -/
theorem mdifferentiableAt_slice {f : ℝ → M → 𝔸} {i : P.ι}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, 𝔸) ∞ (fun p : ℝ × M => f p.1 p.2)
      (Ici 0 ×ˢ P.baseSet i)) {t : ℝ} (ht : 0 ≤ t) {x : M} (hx : x ∈ P.baseSet i) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, 𝔸) (f t) x :=
  (((hf.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    fun y (hy : y ∈ P.baseSet i) => ⟨ht, hy⟩).contMDiffAt
      ((P.isOpen_baseSet i).mem_nhds hx))).mdifferentiableAt (by simp)

namespace GaugeTransformation.Carries

variable [CompleteSpace 𝔸] {A A' : HalfCylinderConnection P} {u : GaugeTransformation P}

/-- **Gauge covariance of the electric field.** -/
theorem electricField_eq (h : u.Carries A A') (i : P.ι) {t : ℝ} (ht : 0 ≤ t) {x : M}
    (hx : x ∈ P.baseSet i) (v : TangentSpace (𝓡 3) x) :
    A'.electricField i t x v =
      Ring.inverse (u.toFun i t x) * A.electricField i t x v * u.toFun i t x := by
  revert v
  show ∀ v : EuclideanSpace ℝ (Fin 3), _
  intro v
  set e := extChartAt (𝓡 3) x
  set z := e x with hzdef
  set D := P.chartDomain i x with hDdef
  have hD : IsOpen D := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) (P.isOpen_baseSet i)
  have hez : e.symm z = x := extChartAt_to_inv x
  have hzD : z ∈ D := ⟨mem_extChartAt_target x, show e.symm z ∈ P.baseSet i by rwa [hez]⟩
  have hUs := contDiffOn_comp_symm (u.smoothOn i) x
  have hΦs := contDiffOn_comp_symm (A.smoothOn_temporal i) x
  -- the differentials of functions in the chart at the point
  have hread : ∀ {f : M → 𝔸}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, 𝔸) f x →
      NormedSpace.fromTangentSpace (f x) (mfderiv (𝓡 3) 𝓘(ℝ, 𝔸) f x v) =
        fderiv ℝ (f ∘ e.symm) z v := fun hf => mvfderiv_eq_fderiv hf v
  obtain ⟨hd, hmix⟩ := hasDerivWithinAt_fderiv_slice hD hUs ht hzD v
  set U := u.toFun i t x with hU
  obtain ⟨U₀, hU₀⟩ : IsUnit U := u.isUnit i t ht x hx
  set q := Ring.inverse U with hqdef
  have hq : q = ↑U₀⁻¹ := by rw [hqdef, ← hU₀, Ring.inverse_unit]
  have hinv : ∀ {g : ℝ → 𝔸} {g' : 𝔸} {s : Set ℝ} {r : ℝ}, g r = U → HasDerivWithinAt g g' s r →
      HasDerivWithinAt (fun r' => Ring.inverse (g r')) (-(q * g' * q)) s r := by
    intro g g' s r hr hg
    have h1 := (hasFDerivAt_ringInverse (𝕜 := ℝ) U₀).comp_hasDerivWithinAt_of_eq r hg
      (hU₀.trans hr.symm)
    rw [hq]
    simpa using! h1
  -- derivatives in time
  set u' := derivWithin (fun s => u.toFun i s x) (Ici 0) t
  set du := fderiv ℝ (fun y => u.toFun i t (e.symm y)) z v
  set ddu := fderiv ℝ (fun y => derivWithin (fun s => u.toFun i s (e.symm y)) (Ici 0) t) z v
  have hUt : HasDerivWithinAt (fun s => u.toFun i s x) u' (Ici 0) t := by
    have h1 : DifferentiableWithinAt ℝ (fun s => u.toFun i s (e.symm z)) (Ici 0) t :=
      ((hUs (t, z) ⟨ht, hzD⟩).comp (g := fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
        u.toFun i p.1 (e.symm p.2)) t (contDiffWithinAt_id.prodMk contDiffWithinAt_const)
        (show MapsTo (fun s : ℝ => (s, z)) (Ici 0) (Ici 0 ×ˢ D) from
          fun s hs => ⟨hs, hzD⟩)).differentiableWithinAt (by simp)
    rw [hez] at h1
    exact h1.hasDerivWithinAt
  set a := (A.spatial t).form i x ![v]
  set a' := derivWithin (fun s => (A.spatial s).form i x ![v]) (Ici 0) t
  have hat : HasDerivWithinAt (fun s => (A.spatial s).form i x ![v]) a' (Ici 0) t :=
    (differentiableWithinAt_form_apply A i ht hx v).hasDerivWithinAt
  have hform : ∀ s ∈ Ici (0 : ℝ), (A'.spatial s).form i x ![v] =
      Ring.inverse (u.toFun i s x) * (A.spatial s).form i x ![v] * u.toFun i s x +
        Ring.inverse (u.toFun i s x) * fderiv ℝ (fun y => u.toFun i s (e.symm y)) z v := by
    intro s hs
    rw [(h i s hs x hx).1 v, hread (mdifferentiableAt_slice (u.smoothOn i) hs hx)]
    rfl
  have htime : derivWithin (fun s => (A'.spatial s).form i x ![v]) (Ici 0) t =
      -(q * u' * q) * a * U + q * a' * U + q * a * u' + (-(q * u' * q) * du + q * ddu) := by
    refine ((((((hinv rfl hUt).fun_mul hat).fun_mul hUt).fun_add
      ((hinv rfl hUt).fun_mul hmix)).congr_of_mem hform ht).congr_deriv ?_).derivWithin
      (uniqueDiffOn_Ici 0 t ht)
    simp only [← hU, ← hqdef, add_mul]
    rfl
  -- derivatives along the line through the point
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun r => z + r • v with hγdef
  have hγ : HasDerivAt γ v 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hγ0 : γ 0 = z := by simp [γ]
  have hline : ∀ {f : EuclideanSpace ℝ (Fin 3) → 𝔸}, DifferentiableAt ℝ f z →
      HasDerivAt (fun r => f (γ r)) (fderiv ℝ f z v) 0 := fun hf =>
    hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ hγ0.symm
  have hslice : ∀ {f : ℝ × EuclideanSpace ℝ (Fin 3) → 𝔸}, ContDiffOn ℝ ∞ f (Ici 0 ×ˢ D) →
      DifferentiableAt ℝ (fun y => f (t, y)) z := fun hf =>
    ((hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy => ⟨ht, hy⟩).contDiffAt
      (hD.mem_nhds hzD)).differentiableAt (by simp)
  set φ := A.temporal i t x
  set φ' := fderiv ℝ (fun y => A.temporal i t (e.symm y)) z v
  have hUl := hline (hslice hUs)
  have hΦl := hline (hslice hΦs)
  have hU0 : u.toFun i t (e.symm (γ 0)) = U := by rw [hγ0, hez]
  have hqU : HasDerivAt (fun r => Ring.inverse (u.toFun i t (e.symm (γ r)))) (-(q * du * q)) 0 := by
    have h1 := hinv hU0 (hUl.hasDerivWithinAt (s := univ))
    rwa [hasDerivWithinAt_univ] at h1
  have hspace : fderiv ℝ (A'.temporal i t ∘ e.symm) z v =
      -(q * du * q) * φ * U + q * φ' * U + q * φ * du + (-(q * du * q) * u' + q * ddu) := by
    have hev : ∀ᶠ r in 𝓝 (0 : ℝ), A'.temporal i t (e.symm (γ r)) =
        Ring.inverse (u.toFun i t (e.symm (γ r))) * A.temporal i t (e.symm (γ r)) *
            u.toFun i t (e.symm (γ r)) +
          Ring.inverse (u.toFun i t (e.symm (γ r))) *
            derivWithin (fun s => u.toFun i s (e.symm (γ r))) (Ici 0) t := by
      filter_upwards [hγ.continuousAt.preimage_mem_nhds (hD.mem_nhds (by rwa [hγ0]))] with r hr
      exact (h i t ht _ hr.2).2
    have hcomb := (((hqU.fun_mul hΦl).fun_mul hUl).fun_add (hqU.fun_mul (hline hd)))
    have hA' : DifferentiableAt ℝ (A'.temporal i t ∘ e.symm) z :=
      hslice (contDiffOn_comp_symm (A'.smoothOn_temporal i) x)
    refine ((hline hA').unique ((hcomb.congr_deriv ?_).congr_of_eventuallyEq hev))
    simp only [hγ0, show (extChartAt (𝓡 3) x).symm z = x from hez, hez, ← hU, ← hqdef, add_mul]
    rfl
  -- both sides
  have hdu : NormedSpace.fromTangentSpace (u.toFun i t x)
      (mfderiv (𝓡 3) 𝓘(ℝ, 𝔸) (u.toFun i t) x v) = du :=
    hread (mdifferentiableAt_slice (u.smoothOn i) ht hx)
  show derivWithin (fun s => (A'.spatial s).form i x ![v]) (Ici 0) t -
      (NormedSpace.fromTangentSpace (A'.temporal i t x)
          (mfderiv (𝓡 3) 𝓘(ℝ, 𝔸) (A'.temporal i t) x v) +
        ((A'.spatial t).form i x ![v] * A'.temporal i t x -
          A'.temporal i t x * (A'.spatial t).form i x ![v])) =
    q * (a' - (NormedSpace.fromTangentSpace φ
        (mfderiv (𝓡 3) 𝓘(ℝ, 𝔸) (A.temporal i t) x v) + (a * φ - φ * a))) * U
  rw [htime, hread (mdifferentiableAt_slice (A'.smoothOn_temporal i) ht hx),
    hread (mdifferentiableAt_slice (A.smoothOn_temporal i) ht hx), hspace,
    (h i t ht x hx).1 v, (h i t ht x hx).2, hdu]
  exact transformed_electric_eq (by rw [hq, ← hU₀, Units.mul_inv])

end GaugeTransformation.Carries

end Gauge.MatrixBundle.HalfCylinderConnection

end
