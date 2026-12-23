import Canon.Lemmas.Geometry.Manifold.JetBundle.Vector
import Canon.Lemmas.Geometry.Manifold.NormalFormJet
import Canon.Lemmas.Geometry.Manifold.FoldJet

/-!
# Jets of maps of the plane to the plane

The strata `S[01]`, `S₂` and `S[01],0` of the jets of maps `ℝ × ℝ → ℝ²`, in the coordinates of
the jet space. On the open set of the jets whose differential has a second coordinate
`(u, w) ↦ c u + d w` that is not zero, the stratum `S[01]` is the hypersurface on which the
Jacobian determinant vanishes, and the determinant is a submersion of the jet space. The fold
stratum `S[01],0` of `J²` is the same hypersurface near a jet at which a second order quantity,
`foldQuantity`, does not vanish. The stratum `S₂` of `J¹` is the zero set of the four
coefficients of the differential.

## Main definitions

* `Manifold.PlaneJet.planeDet`: the determinant of a linear map `ℝ × ℝ → ℝ²`.
* `Manifold.PlaneJet.jetDet`: the Jacobian determinant as a function on the jet space.
* `Manifold.PlaneJet.foldQuantity`: the second order quantity that does not vanish at fold jets.
* `Manifold.PlaneJet.foldMap`, `Manifold.PlaneJet.cubicMap`: the maps `(x, y) ↦ (y², x)` and
  `(x, y) ↦ (y³, x)`.

## Main statements

* `Manifold.PlaneJet.contMDiff_jetDet`, `Manifold.PlaneJet.surjective_mfderiv_jetDet`: the
  Jacobian determinant is smooth, and a submersion where the second coordinate is not zero.
* `Manifold.PlaneJet.mem_planeStratum_zero_one_iff`,
  `Manifold.PlaneJet.mem_planeStratumTwo_zero_one_zero_iff`: the strata `S[01]` and `S[01],0` as
  the hypersurface `det = 0`.
* `Manifold.PlaneJet.thomBoardmanStratum_two_eq_preimage`: the stratum `S₂` as the zero set of a
  linear submersion to `ℝ⁴`.
* `Manifold.PlaneJet.foldQuantity_jet_foldMap`: the fold quantity of the fold is `2`.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section
namespace Manifold.PlaneJet

/-- A linear map to `ℝ^1` is onto exactly when it is not zero. -/
theorem surjective_fin_one_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] Fin 1 → ℝ) : Function.Surjective L ↔ ∃ v, L v 0 ≠ 0 := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h fun _ => 1
    exact ⟨v, by simp [hv]⟩
  · rintro ⟨v, hv⟩ z
    refine ⟨(z 0 / L v 0) • v, funext fun i => ?_⟩
    rw [Subsingleton.elim i 0, map_smul, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hv]

/-! ### Linear maps of the plane -/

/-- The Jacobian determinant of a linear map of the plane `ℝ × ℝ` to `ℝ²`, in the standard
bases. -/
def planeDet (A : ℝ × ℝ →L[ℝ] Fin 2 → ℝ) : ℝ :=
  A (1, 0) 0 * A (0, 1) 1 - A (0, 1) 0 * A (1, 0) 1

/-- A linear map of the plane in the standard basis. -/
theorem plane_apply (A : ℝ × ℝ →L[ℝ] Fin 2 → ℝ) (v : ℝ × ℝ) (i : Fin 2) :
    A v i = v.1 * A (1, 0) i + v.2 * A (0, 1) i := by
  have h : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have h2 := congrFun (congrArg A h) i
  rw [map_add, map_smul, map_smul] at h2
  simpa using h2

/-- The determinant of the linear map with the coordinates `g'` and `h'`. -/
theorem planeDet_pi (g' h' : ℝ × ℝ →L[ℝ] ℝ) :
    planeDet (ContinuousLinearMap.pi ![g', h']) =
      g' (1, 0) * h' (0, 1) - g' (0, 1) * h' (1, 0) := by
  simp [planeDet]

/-- A linear map of the plane whose second coordinate is not zero has rank `1` exactly when its
determinant vanishes. -/
theorem finrank_range_eq_one_iff_planeDet {A : ℝ × ℝ →L[ℝ] Fin 2 → ℝ}
    (h : 0 < A (1, 0) 1 ^ 2 + A (0, 1) 1 ^ 2) :
    Module.finrank ℝ (LinearMap.range (A : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ)) = 1 ↔ planeDet A = 0 := by
  have hne : (A : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ) ≠ 0 := fun h0 => by
    have h1 : A (1, 0) 1 = 0 := congrFun (LinearMap.congr_fun h0 (1, 0)) 1
    have h2 : A (0, 1) 1 = 0 := congrFun (LinearMap.congr_fun h0 (0, 1)) 1
    simp [h1, h2] at h
  have hge : 1 ≤ Module.finrank ℝ (LinearMap.range (A : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ)) :=
    Submodule.one_le_finrank_iff.2 fun hb => hne (LinearMap.range_eq_bot.1 hb)
  have h2 : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  constructor
  · intro h1
    by_contra hdet
    have hs : LinearMap.range (A : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ) = ⊤ := by
      refine LinearMap.range_eq_top.2 fun z => ⟨((A (0, 1) 1 * z 0 - A (0, 1) 0 * z 1) / planeDet A,
        (A (1, 0) 0 * z 1 - A (1, 0) 1 * z 0) / planeDet A), funext fun i => ?_⟩
      rw [ContinuousLinearMap.coe_coe, plane_apply]
      fin_cases i
      · simp only [Fin.zero_eta]
        field_simp
        unfold planeDet
        ring
      · simp only [Fin.mk_one]
        field_simp
        unfold planeDet
        ring
    rw [hs, finrank_top, h2] at h1
    omega
  · intro hdet
    have hnot : ![(1 : ℝ), 0] ∉ LinearMap.range (A : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ) := by
      rintro ⟨v, hv⟩
      have h0 := congrFun hv 0
      have h1 := congrFun hv 1
      rw [ContinuousLinearMap.coe_coe, plane_apply] at h0 h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      unfold planeDet at hdet
      have : A (1, 0) 1 ^ 2 + A (0, 1) 1 ^ 2 = 0 := by
        linear_combination (-(A (1, 0) 1 ^ 2 + A (0, 1) 1 ^ 2)) * h0 +
          (A (1, 0) 0 * A (1, 0) 1 + A (0, 1) 0 * A (0, 1) 1) * h1 +
          (v.1 * A (0, 1) 1 - v.2 * A (1, 0) 1) * hdet
      exact h.ne' this
    have hle := Submodule.finrank_le (LinearMap.range (A : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ))
    have hlt : Module.finrank ℝ (LinearMap.range (A : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ)) ≠ 2 := fun h2' =>
      hnot (Submodule.eq_top_of_finrank_eq (h2'.trans h2.symm) ▸ Submodule.mem_top)
    omega

/-- The kernel of a linear map of the plane of determinant `0` whose second coordinate
`(u, w) ↦ c u + d w` is not zero is the line spanned by `(-d, c)`. -/
theorem ker_eq_span_of_planeDet_eq_zero {A : ℝ × ℝ →L[ℝ] Fin 2 → ℝ}
    (h : 0 < A (1, 0) 1 ^ 2 + A (0, 1) 1 ^ 2) (hdet : planeDet A = 0) :
    LinearMap.ker (A : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ) =
      Submodule.span ℝ {((-A (0, 1) 1, A (1, 0) 1) : ℝ × ℝ)} := by
  unfold planeDet at hdet
  ext v
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton, ContinuousLinearMap.coe_coe]
  constructor
  · intro hv
    have h1 := congrFun hv 1
    rw [plane_apply] at h1
    simp only [Pi.zero_apply] at h1
    refine ⟨(v.2 * A (1, 0) 1 - v.1 * A (0, 1) 1) / (A (1, 0) 1 ^ 2 + A (0, 1) 1 ^ 2),
      Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_mk, smul_eq_mul]
      field_simp
      linear_combination (-A (1, 0) 1) * h1
    · simp only [Prod.smul_mk, smul_eq_mul]
      field_simp
      linear_combination (-A (0, 1) 1) * h1
  · rintro ⟨t, rfl⟩
    funext i
    rw [plane_apply]
    fin_cases i
    · simp only [Prod.smul_mk, smul_eq_mul, Fin.zero_eta, Pi.zero_apply]
      linear_combination (-t) * hdet
    · simp only [Prod.smul_mk, smul_eq_mul, Fin.mk_one, Pi.zero_apply]
      ring

/-- A vector in the image of a linear map of the plane of determinant `0` satisfies the linear
equation of that image. -/
theorem eq_of_mem_range_of_planeDet_eq_zero {A : ℝ × ℝ →L[ℝ] Fin 2 → ℝ} (hdet : planeDet A = 0)
    {z : Fin 2 → ℝ} (hz : z ∈ LinearMap.range (A : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ)) :
    (A (1, 0) 1 ^ 2 + A (0, 1) 1 ^ 2) * z 0 =
      (A (1, 0) 0 * A (1, 0) 1 + A (0, 1) 0 * A (0, 1) 1) * z 1 := by
  obtain ⟨v, rfl⟩ := hz
  unfold planeDet at hdet
  rw [ContinuousLinearMap.coe_coe, plane_apply A v 0, plane_apply A v 1]
  linear_combination (v.1 * A (0, 1) 1 - v.2 * A (1, 0) 1) * hdet

/-- A vector that satisfies the linear equation of the image of a linear map of the plane whose
second coordinate is not zero lies in that image. -/
theorem mem_range_of_eq {A : ℝ × ℝ →L[ℝ] Fin 2 → ℝ} (h : 0 < A (1, 0) 1 ^ 2 + A (0, 1) 1 ^ 2)
    {z : Fin 2 → ℝ} (hz : (A (1, 0) 1 ^ 2 + A (0, 1) 1 ^ 2) * z 0 =
      (A (1, 0) 0 * A (1, 0) 1 + A (0, 1) 0 * A (0, 1) 1) * z 1) :
    z ∈ LinearMap.range (A : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ) := by
  refine ⟨(z 1 / (A (1, 0) 1 ^ 2 + A (0, 1) 1 ^ 2)) • (A (1, 0) 1, A (0, 1) 1),
    funext fun i => ?_⟩
  rw [ContinuousLinearMap.coe_coe, plane_apply]
  fin_cases i
  · simp only [Prod.smul_mk, smul_eq_mul, Fin.zero_eta]
    field_simp
    linarith
  · simp only [Prod.smul_mk, smul_eq_mul, Fin.mk_one]
    field_simp

/-- The second coordinate of a linear map of the plane with `c² + d² > 0` is not zero. -/
theorem proj_comp_ne_zero_of_pos {A : ℝ × ℝ →L[ℝ] Fin 2 → ℝ}
    (h : 0 < A (1, 0) 1 ^ 2 + A (0, 1) 1 ^ 2) :
    (((ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).comp A : ℝ × ℝ →L[ℝ] ℝ) :
      ℝ × ℝ →ₗ[ℝ] ℝ) ≠ 0 := by
  intro h0
  have h1 : A (1, 0) 1 = 0 := LinearMap.congr_fun h0 (1, 0)
  have h2 : A (0, 1) 1 = 0 := LinearMap.congr_fun h0 (0, 1)
  simp [h1, h2] at h

/-- The derivative of a map of the plane to `ℝ²` given by its two coordinates. -/
theorem hasFDerivAt_vecTwo {g h : ℝ × ℝ → ℝ} {g' h' : ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hg : HasFDerivAt g g' p) (hh : HasFDerivAt h h' p) :
    HasFDerivAt (fun q => ![g q, h q]) (ContinuousLinearMap.pi ![g', h']) p := by
  refine hasFDerivAt_pi.2 fun i => ?_
  fin_cases i
  · exact hg
  · exact hh

/-- The Jacobian determinant of a smooth map of the plane is a smooth function. -/
theorem contDiff_planeDet_fderiv (f : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯) :
    ContDiff ℝ ∞ fun p => planeDet (fderiv ℝ f p) := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ f) := f.contMDiff.contDiff.fderiv_right (by simp)
  have h : ∀ (e : ℝ × ℝ) (i : Fin 2), ContDiff ℝ ∞ fun p => fderiv ℝ f p e i := fun e i =>
    contDiff_pi.1 (hf.clm_apply contDiff_const) i
  exact ((h (1, 0) 0).mul (h (0, 1) 1)).sub ((h (0, 1) 0).mul (h (1, 0) 1))

/-! ### Jets of maps of the plane in coordinates -/

/-- The coefficient `dσ(e)ᵢ` of the differential of a jet of a map of the plane, as a linear
function of the coordinates of the jet. -/
def modelPartial (k : ℕ) (hk : 1 ≤ k) (e : ℝ × ℝ) (i : Fin 2) :
    JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) k →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
    (JetSpace.Model.evalL k ⟨1, Nat.lt_succ_iff.2 hk⟩ fun _ => e)

/-- On the coordinates of a jet, `modelPartial` is the coefficient of its differential. -/
theorem modelPartial_vecChart (k : ℕ) (hk : 1 ≤ k) (e : ℝ × ℝ) (i : Fin 2)
    (σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) k) :
    modelPartial k hk e i (JetSpace.vecChart (ℝ × ℝ) (Fin 2 → ℝ) k σ) =
      JetSpace.differential hk σ e i := by
  rw [JetSpace.differential_eq_vecChart hk σ e]
  rfl

/-- Every linear map of the plane is the differential part of a point of the model of the jet
space. -/
theorem exists_modelPartial_eq (k : ℕ) (hk : 1 ≤ k) (A : ℝ × ℝ →L[ℝ] Fin 2 → ℝ) :
    ∃ w : JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) k, ∀ e i, modelPartial k hk e i w = A e i := by
  set F : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯ := ⟨A, A.contMDiff⟩ with hF
  refine ⟨JetSpace.vecChart (ℝ × ℝ) (Fin 2 → ℝ) k
    (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k F 0), fun e i => ?_⟩
  rw [modelPartial_vecChart, differential_jet_vec hk F 0, hF, ContMDiffMap.coeFn_mk, A.fderiv]

/-- The Jacobian determinant of a jet of a map of the plane, as a function of the coordinates of
the jet. -/
def modelDet (k : ℕ) (hk : 1 ≤ k) (q : JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) k) : ℝ :=
  modelPartial k hk (1, 0) 0 q * modelPartial k hk (0, 1) 1 q -
    modelPartial k hk (0, 1) 0 q * modelPartial k hk (1, 0) 1 q

/-- On the coordinates of a jet, `modelDet` is the determinant of its differential. -/
theorem modelDet_vecChart (k : ℕ) (hk : 1 ≤ k)
    (σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) k) :
    modelDet k hk (JetSpace.vecChart (ℝ × ℝ) (Fin 2 → ℝ) k σ) =
      planeDet (JetSpace.differential hk σ) := by
  simp only [modelDet, modelPartial_vecChart, planeDet]

/-- The derivative of the Jacobian determinant as a function of the coordinates of a jet. -/
theorem hasFDerivAt_modelDet (k : ℕ) (hk : 1 ≤ k) (q : JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) k) :
    HasFDerivAt (modelDet k hk)
      (modelPartial k hk (1, 0) 0 q • modelPartial k hk (0, 1) 1 +
        modelPartial k hk (0, 1) 1 q • modelPartial k hk (1, 0) 0 -
        (modelPartial k hk (0, 1) 0 q • modelPartial k hk (1, 0) 1 +
          modelPartial k hk (1, 0) 1 q • modelPartial k hk (0, 1) 0)) q :=
  ((modelPartial k hk (1, 0) 0).hasFDerivAt.mul (modelPartial k hk (0, 1) 1).hasFDerivAt).sub
    ((modelPartial k hk (0, 1) 0).hasFDerivAt.mul (modelPartial k hk (1, 0) 1).hasFDerivAt)

/-- The Jacobian determinant is a smooth function of the coordinates of a jet. -/
theorem contDiff_modelDet (k : ℕ) (hk : 1 ≤ k) : ContDiff ℝ ∞ (modelDet k hk) :=
  ((modelPartial k hk (1, 0) 0).contDiff.mul (modelPartial k hk (0, 1) 1).contDiff).sub
    ((modelPartial k hk (0, 1) 0).contDiff.mul (modelPartial k hk (1, 0) 1).contDiff)

/-- The Jacobian determinant of a jet of a map of the plane, as a function on the jet space with
values in `ℝ^1`. -/
def jetDet (k : ℕ) (hk : 1 ≤ k)
    (σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) k) : Fin 1 → ℝ :=
  fun _ => planeDet (JetSpace.differential hk σ)

/-- The Jacobian determinant on the jet space is `modelDet` of the coordinates of the jet. -/
theorem jetDet_eq (k : ℕ) (hk : 1 ≤ k) :
    jetDet k hk = ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm ∘ modelDet k hk) ∘
      JetSpace.vecChart (ℝ × ℝ) (Fin 2 → ℝ) k := by
  funext σ i
  simp [jetDet, modelDet_vecChart]

/-- The Jacobian determinant is a smooth function on the jet space. -/
theorem contMDiff_jetDet (k : ℕ) (hk : 1 ≤ k) :
    ContMDiff 𝓘(ℝ, JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) k) 𝓘(ℝ, Fin 1 → ℝ) ∞ (jetDet k hk) := by
  rw [jetDet_eq]
  exact JetSpace.contMDiff_comp_vecChart k
    ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.contDiff.comp (contDiff_modelDet k hk))

/-- The Jacobian determinant is a submersion of the jet space at every jet whose differential has
a second coordinate that is not zero. -/
theorem surjective_mfderiv_jetDet (k : ℕ) (hk : 1 ≤ k)
    (σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) k)
    (h : 0 < JetSpace.differential hk σ (1, 0) 1 ^ 2 + JetSpace.differential hk σ (0, 1) 1 ^ 2) :
    Function.Surjective (mfderiv 𝓘(ℝ, JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) k) 𝓘(ℝ, Fin 1 → ℝ)
      (jetDet k hk) σ) := by
  set q := JetSpace.vecChart (ℝ × ℝ) (Fin 2 → ℝ) k σ with hq
  have hd : HasMFDerivAt 𝓘(ℝ, JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) k) 𝓘(ℝ, Fin 1 → ℝ)
      (jetDet k hk) σ
      (((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm : ℝ →L[ℝ] Fin 1 → ℝ).comp
        (modelPartial k hk (1, 0) 0 q • modelPartial k hk (0, 1) 1 +
          modelPartial k hk (0, 1) 1 q • modelPartial k hk (1, 0) 0 -
          (modelPartial k hk (0, 1) 0 q • modelPartial k hk (1, 0) 1 +
            modelPartial k hk (1, 0) 1 q • modelPartial k hk (0, 1) 0))) := by
    rw [jetDet_eq]
    exact JetSpace.hasMFDerivAt_comp_vecChart k σ
      ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.hasFDerivAt.comp q
        (hasFDerivAt_modelDet k hk q))
  rw [hd.mfderiv]
  obtain ⟨w, hw⟩ := exists_modelPartial_eq k hk (ContinuousLinearMap.pi
    ![JetSpace.differential hk σ (0, 1) 1 • ContinuousLinearMap.fst ℝ ℝ ℝ -
      JetSpace.differential hk σ (1, 0) 1 • ContinuousLinearMap.snd ℝ ℝ ℝ, 0])
  have e1 : modelPartial k hk (0, 1) 1 w = 0 := by rw [hw]; simp
  have e2 : modelPartial k hk (1, 0) 0 w = JetSpace.differential hk σ (0, 1) 1 := by
    rw [hw]; simp
  have e3 : modelPartial k hk (1, 0) 1 w = 0 := by rw [hw]; simp
  have e4 : modelPartial k hk (0, 1) 0 w = -JetSpace.differential hk σ (1, 0) 1 := by
    rw [hw]; simp
  refine (surjective_fin_one_iff _).2 ⟨w, ?_⟩
  change (modelPartial k hk (1, 0) 0 q • modelPartial k hk (0, 1) 1 +
    modelPartial k hk (0, 1) 1 q • modelPartial k hk (1, 0) 0 -
    (modelPartial k hk (0, 1) 0 q • modelPartial k hk (1, 0) 1 +
      modelPartial k hk (1, 0) 1 q • modelPartial k hk (0, 1) 0)) w ≠ 0
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, e1, e2, e3, e4, hq,
    modelPartial_vecChart]
  nlinarith [h]

/-- The differential of a jet is a continuous function of the jet, coefficient by
coefficient. -/
theorem continuous_differential_apply (k : ℕ) (hk : 1 ≤ k) (e : ℝ × ℝ) (i : Fin 2) :
    Continuous fun σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) k =>
      JetSpace.differential hk σ e i := by
  have h : (fun σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) k =>
      JetSpace.differential hk σ e i) =
      modelPartial k hk e i ∘ JetSpace.vecChart (ℝ × ℝ) (Fin 2 → ℝ) k :=
    funext fun σ => (modelPartial_vecChart k hk e i σ).symm
  rw [h]
  exact (modelPartial k hk e i).continuous.comp (JetSpace.contMDiff_vecChart k).continuous

/-- The jets whose differential has a second coordinate that is not zero form an open set of the
jet space. -/
theorem isOpen_setOf_differential_pos (k : ℕ) (hk : 1 ≤ k) :
    IsOpen {σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) k |
      0 < JetSpace.differential hk σ (1, 0) 1 ^ 2 + JetSpace.differential hk σ (0, 1) 1 ^ 2} :=
  isOpen_lt continuous_const (((continuous_differential_apply k hk (1, 0) 1).pow 2).add
    ((continuous_differential_apply k hk (0, 1) 1).pow 2))

/-- The jet at `x` of a map of the plane whose second coordinate is a submersion at `x` has a
differential whose second coordinate is not zero. -/
theorem jet_mem_setOf_differential_pos (k : ℕ) (hk : 1 ≤ k)
    (f : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯) (x : ℝ × ℝ)
    (hpos : 0 < fderiv ℝ f x (1, 0) 1 ^ 2 + fderiv ℝ f x (0, 1) 1 ^ 2) :
    jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k f x ∈
      {σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) k |
        0 < JetSpace.differential hk σ (1, 0) 1 ^ 2 + JetSpace.differential hk σ (0, 1) 1 ^ 2} := by
  have h : 0 < JetSpace.differential hk (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k f x) (1, 0) 1 ^ 2 +
      JetSpace.differential hk (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k f x) (0, 1) 1 ^ 2 := by
    rw [differential_jet_vec hk f x]
    exact hpos
  exact h

/-! ### The strata near a jet whose second coordinate is a submersion -/

/-- A `1`-jet of a map of the plane whose differential has a second coordinate that is not zero
lies in the corank one stratum `S₁` exactly when its Jacobian determinant vanishes. -/
theorem mem_thomBoardmanStratum_one_iff
    {σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 1}
    (h : 0 < JetSpace.differential le_rfl σ (1, 0) 1 ^ 2 +
      JetSpace.differential le_rfl σ (0, 1) 1 ^ 2) :
    σ ∈ JetSpace.thomBoardmanStratum 1 ↔ planeDet (JetSpace.differential le_rfl σ) = 0 := by
  rw [← finrank_range_eq_one_iff_planeDet h]
  change Module.finrank ℝ (LinearMap.range (JetSpace.differential le_rfl σ :
    ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ)) + 1 = min (Module.finrank ℝ (ℝ × ℝ))
      (Module.finrank ℝ (Fin 2 → ℝ)) ↔ _
  simp

/-- A `1`-jet of a map of the plane whose differential has a second coordinate that is not zero
lies in `S[01]` exactly when its Jacobian determinant vanishes: near such a jet the stratum
`S[01]` is the hypersurface `det = 0`. -/
theorem mem_planeStratum_zero_one_iff
    {σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 1}
    (h : 0 < JetSpace.differential le_rfl σ (1, 0) 1 ^ 2 +
      JetSpace.differential le_rfl σ (0, 1) 1 ^ 2) :
    σ ∈ JetSpace.planeStratum 0 1 ↔ planeDet (JetSpace.differential le_rfl σ) = 0 := by
  have hmin : min (Module.finrank ℝ (ℝ × ℝ)) (Module.finrank ℝ ℝ) = 1 := by simp
  have h1 := mem_corankLocus_zero_of_ne_zero hmin (proj_comp_ne_zero_of_pos h)
  exact ⟨fun hσ => (mem_thomBoardmanStratum_one_iff h).1 hσ.2,
    fun hd => ⟨h1, (mem_thomBoardmanStratum_one_iff h).2 hd⟩⟩

/-- A `1`-jet of a map of the plane whose differential has a second coordinate that is not zero
does not lie in `S[11]`. -/
theorem notMem_planeStratum_one_one
    {σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 1}
    (h : 0 < JetSpace.differential le_rfl σ (1, 0) 1 ^ 2 +
      JetSpace.differential le_rfl σ (0, 1) 1 ^ 2) :
    σ ∉ JetSpace.planeStratum 1 1 := by
  rintro ⟨h1, -⟩
  have h2 : Module.finrank ℝ (LinearMap.range
      (((ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
        (JetSpace.differential le_rfl σ) : ℝ × ℝ →L[ℝ] ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ)) + 1 =
      min (Module.finrank ℝ (ℝ × ℝ)) (Module.finrank ℝ ℝ) := h1
  have h3 : Module.finrank ℝ (LinearMap.range
      (((ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
        (JetSpace.differential le_rfl σ) : ℝ × ℝ →L[ℝ] ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ)) = 0 := by
    simpa using h2
  exact proj_comp_ne_zero_of_pos h (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h3))

/-- A `1`-jet of a map of the plane lies in the stratum `S₂` exactly when its differential is
zero. -/
theorem mem_thomBoardmanStratum_two_iff
    {σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 1} :
    σ ∈ JetSpace.thomBoardmanStratum 2 ↔ JetSpace.differential le_rfl σ = 0 := by
  change Module.finrank ℝ (LinearMap.range (JetSpace.differential le_rfl σ :
    ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ)) + 2 = min (Module.finrank ℝ (ℝ × ℝ))
      (Module.finrank ℝ (Fin 2 → ℝ)) ↔ _
  have h2 : min (Module.finrank ℝ (ℝ × ℝ)) (Module.finrank ℝ (Fin 2 → ℝ)) = 2 := by simp
  rw [h2]
  constructor
  · intro h
    have h0 : Module.finrank ℝ (LinearMap.range (JetSpace.differential le_rfl σ :
        ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ)) = 0 := by omega
    exact ContinuousLinearMap.coe_injective
      (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h0))
  · intro h
    rw [h]
    simp

/-- The four coefficients of the differential, as a linear function of the coordinates of a
`1`-jet. -/
def modelEntries : JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) 1 →L[ℝ] Fin 4 → ℝ :=
  ContinuousLinearMap.pi ![modelPartial 1 le_rfl (1, 0) 0, modelPartial 1 le_rfl (0, 1) 0,
    modelPartial 1 le_rfl (1, 0) 1, modelPartial 1 le_rfl (0, 1) 1]

/-- The four coefficients of the differential take every value on the model of `J¹`. -/
theorem modelEntries_surjective : Function.Surjective modelEntries := by
  intro z
  obtain ⟨w, hw⟩ := exists_modelPartial_eq 1 le_rfl (ContinuousLinearMap.pi
    ![z 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + z 1 • ContinuousLinearMap.snd ℝ ℝ ℝ,
      z 2 • ContinuousLinearMap.fst ℝ ℝ ℝ + z 3 • ContinuousLinearMap.snd ℝ ℝ ℝ])
  refine ⟨w, funext fun i => ?_⟩
  fin_cases i <;> simp [modelEntries, hw]

/-- The stratum `S₂` of `J¹(ℝ², ℝ²)` is the zero set of the four coefficients of the
differential, a submersion of the jet space onto `ℝ⁴`: it has codimension `4`. -/
theorem thomBoardmanStratum_two_eq_preimage :
    (JetSpace.thomBoardmanStratum 2 :
      Set (JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 1)) =
      (modelEntries ∘ JetSpace.vecChart (ℝ × ℝ) (Fin 2 → ℝ) 1) ⁻¹' {0} := by
  ext σ
  rw [mem_thomBoardmanStratum_two_iff, mem_preimage, mem_singleton_iff]
  constructor
  · intro h
    funext i
    fin_cases i <;> simp [modelEntries, modelPartial_vecChart, h]
  · intro h
    refine ContinuousLinearMap.ext fun v => funext fun i => ?_
    have h0 : JetSpace.differential le_rfl σ (1, 0) 0 = 0 := by
      rw [← modelPartial_vecChart]
      exact congrFun h 0
    have h1 : JetSpace.differential le_rfl σ (0, 1) 0 = 0 := by
      rw [← modelPartial_vecChart]
      exact congrFun h 1
    have h2 : JetSpace.differential le_rfl σ (1, 0) 1 = 0 := by
      rw [← modelPartial_vecChart]
      exact congrFun h 2
    have h3 : JetSpace.differential le_rfl σ (0, 1) 1 = 0 := by
      rw [← modelPartial_vecChart]
      exact congrFun h 3
    rw [plane_apply]
    fin_cases i
    · simp [h0, h1]
    · simp [h2, h3]

/-! ### The fold stratum near a fold jet -/

/-- The second derivative of a `2`-jet is a continuous function of the jet. -/
theorem continuous_iteratedDerivative_two :
    Continuous fun σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 2 =>
      JetSpace.iteratedDerivative 2 le_rfl σ := by
  have h : (fun σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 2 =>
      JetSpace.iteratedDerivative 2 le_rfl σ) = fun σ =>
      ((JetSpace.vecChart (ℝ × ℝ) (Fin 2 → ℝ) 2 σ).2 ⟨2, Nat.lt_succ_iff.2 le_rfl⟩ :
        (ℝ × ℝ) [×2]→L[ℝ] (Fin 2 → ℝ)) :=
    funext fun σ => JetSpace.iteratedDerivative_eq_vecChart le_rfl σ
  rw [h]
  exact continuous_subtype_val.comp ((continuous_apply _).comp
    (continuous_snd.comp (JetSpace.contMDiff_vecChart 2).continuous))

/-- The vector `(-d, c)` of the plane, for a linear map `A` of the plane with second coordinate
`(u, w) ↦ c u + d w`: it spans the kernel of `A` when `A` has rank `1`. -/
def kernelVector (A : ℝ × ℝ →L[ℝ] Fin 2 → ℝ) : ℝ × ℝ := (-A (0, 1) 1, A (1, 0) 1)

/-- A function on the `2`-jets of maps of the plane that does not vanish at a jet `σ` of rank `1`
with second coordinate a submersion exactly when the second derivative of `σ` on the kernel
vector is not in the image of the differential: then `σ` is a fold jet. -/
def foldQuantity (σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 2) : ℝ :=
  (JetSpace.differential one_le_two σ (1, 0) 1 ^ 2 +
      JetSpace.differential one_le_two σ (0, 1) 1 ^ 2) *
    JetSpace.iteratedDerivative 2 le_rfl σ
      ![kernelVector (JetSpace.differential one_le_two σ),
        kernelVector (JetSpace.differential one_le_two σ)] 0 -
  (JetSpace.differential one_le_two σ (1, 0) 0 * JetSpace.differential one_le_two σ (1, 0) 1 +
      JetSpace.differential one_le_two σ (0, 1) 0 * JetSpace.differential one_le_two σ (0, 1) 1) *
    JetSpace.iteratedDerivative 2 le_rfl σ
      ![kernelVector (JetSpace.differential one_le_two σ),
        kernelVector (JetSpace.differential one_le_two σ)] 1

/-- The fold quantity is a continuous function on the space of `2`-jets. -/
theorem continuous_foldQuantity : Continuous foldQuantity := by
  have hA : ∀ (e : ℝ × ℝ) (i : Fin 2), Continuous fun σ :
      JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 2 =>
      JetSpace.differential one_le_two σ e i := continuous_differential_apply 2 one_le_two
  have hv : Continuous fun σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 2 =>
      kernelVector (JetSpace.differential one_le_two σ) :=
    (hA (0, 1) 1).neg.prodMk (hA (1, 0) 1)
  have hm : Continuous fun σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 2 =>
      ![kernelVector (JetSpace.differential one_le_two σ),
        kernelVector (JetSpace.differential one_le_two σ)] := by
    refine continuous_pi fun j => ?_
    fin_cases j
    · exact hv
    · exact hv
  have hz : ∀ i : Fin 2, Continuous fun σ :
      JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 2 =>
      JetSpace.iteratedDerivative 2 le_rfl σ
        ![kernelVector (JetSpace.differential one_le_two σ),
          kernelVector (JetSpace.differential one_le_two σ)] i := fun i =>
    (continuous_apply i).comp (continuous_iteratedDerivative_two.eval hm)
  exact ((((hA (1, 0) 1).pow 2).add ((hA (0, 1) 1).pow 2)).mul (hz 0)).sub
    ((((hA (1, 0) 0).mul (hA (1, 0) 1)).add ((hA (0, 1) 0).mul (hA (0, 1) 1))).mul (hz 1))

/-- A `2`-jet of a map of the plane whose differential has a second coordinate that is not zero,
and at which the fold quantity does not vanish, is a fold jet, in `S[01],0`, exactly when its
Jacobian determinant vanishes: near such a jet the stratum `S[01],0` is the hypersurface
`det = 0`. -/
theorem mem_planeStratumTwo_zero_one_zero_iff
    {σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 2}
    (hpos : 0 < JetSpace.differential one_le_two σ (1, 0) 1 ^ 2 +
      JetSpace.differential one_le_two σ (0, 1) 1 ^ 2) (hH : foldQuantity σ ≠ 0) :
    σ ∈ JetSpace.planeStratumTwo 0 1 0 ↔
      planeDet (JetSpace.differential one_le_two σ) = 0 := by
  have hpos' : 0 < JetSpace.differential le_rfl (JetSpace.truncate one_le_two σ) (1, 0) 1 ^ 2 +
      JetSpace.differential le_rfl (JetSpace.truncate one_le_two σ) (0, 1) 1 ^ 2 := by
    rw [differential_truncate le_rfl one_le_two σ]
    exact hpos
  have htr : JetSpace.truncate one_le_two σ ∈ JetSpace.planeStratum 0 1 ↔
      planeDet (JetSpace.differential one_le_two σ) = 0 := by
    rw [mem_planeStratum_zero_one_iff hpos', differential_truncate le_rfl one_le_two σ]
  constructor
  · intro h
    exact htr.1 h.1
  · intro hdet
    refine ⟨htr.2 hdet, ?_⟩
    obtain ⟨g, a, rfl⟩ := JetSpace.exists_jet_eq 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 σ
    rw [differential_jet_vec one_le_two g a] at hpos hdet
    refine jet_two_mem_boardmanStratum_one_zero_of_fold (by simp) g a
      (kernelVector (fderiv ℝ g a)) ?_ ?_ ?_
    · intro h0
      have h1 : fderiv ℝ g a (0, 1) 1 = 0 := by simpa [kernelVector] using congrArg Prod.fst h0
      have h2 : fderiv ℝ g a (1, 0) 1 = 0 := by simpa [kernelVector] using congrArg Prod.snd h0
      simp [h1, h2] at hpos
    · exact ker_eq_span_of_planeDet_eq_zero hpos hdet
    · intro hz
      have h1 := eq_of_mem_range_of_planeDet_eq_zero hdet hz
      apply hH
      unfold foldQuantity
      rw [differential_jet_vec one_le_two g a, iteratedDerivative_jet_vec le_rfl g a]
      linarith

/-- A `2`-jet of a map of the plane whose differential has a second coordinate that is not zero,
and at which the fold quantity does not vanish, is not a cusp jet, in `S[01],1`. -/
theorem notMem_planeStratumTwo_zero_one_one
    {σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 2}
    (hpos : 0 < JetSpace.differential one_le_two σ (1, 0) 1 ^ 2 +
      JetSpace.differential one_le_two σ (0, 1) 1 ^ 2) (hH : foldQuantity σ ≠ 0) :
    σ ∉ JetSpace.planeStratumTwo 0 1 1 := by
  intro h
  have hpos' : 0 < JetSpace.differential le_rfl (JetSpace.truncate one_le_two σ) (1, 0) 1 ^ 2 +
      JetSpace.differential le_rfl (JetSpace.truncate one_le_two σ) (0, 1) 1 ^ 2 := by
    rw [differential_truncate le_rfl one_le_two σ]
    exact hpos
  have hdet : planeDet (JetSpace.differential one_le_two σ) = 0 := by
    have := (mem_planeStratum_zero_one_iff hpos').1 h.1
    rwa [differential_truncate le_rfl one_le_two σ] at this
  exact notMem_boardmanStratum_one_one_of_mem_one_zero
    ((mem_planeStratumTwo_zero_one_zero_iff hpos hH).2 hdet).2 h.2

/-- A `2`-jet of a map of the plane whose differential has a second coordinate that is not zero
does not lie in `S[11],0` or `S[11],1`. -/
theorem notMem_planeStratumTwo_one_one
    {σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 2}
    (hpos : 0 < JetSpace.differential one_le_two σ (1, 0) 1 ^ 2 +
      JetSpace.differential one_le_two σ (0, 1) 1 ^ 2) (r : ℕ) :
    σ ∉ JetSpace.planeStratumTwo 1 1 r := by
  intro h
  refine notMem_planeStratum_one_one ?_ h.1
  rw [differential_truncate le_rfl one_le_two σ]
  exact hpos

/-! ### Two maps of the plane -/

/-- The map `(x, y) ↦ (y³, x)` of the plane. -/
def cubicMap : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯ :=
  ⟨fun p => ![p.2 ^ 3, p.1], (contDiff_pi.2 fun i => by
    fin_cases i
    · exact contDiff_snd.pow 3
    · exact contDiff_fst).contMDiff⟩

/-- The differential of the map `(x, y) ↦ (y³, x)`. -/
theorem fderiv_cubicMap (p : ℝ × ℝ) :
    fderiv ℝ cubicMap p = ContinuousLinearMap.pi
      ![(3 * p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ, ContinuousLinearMap.fst ℝ ℝ ℝ] := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.2 ^ 3)
      ((3 * p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 3
  exact (hasFDerivAt_vecTwo h1 hasFDerivAt_fst).fderiv

/-- The fold `(x, y) ↦ (y², x)` of the plane. -/
def foldMap : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯ :=
  ⟨fun p => ![p.2 ^ 2, p.1], (contDiff_pi.2 fun i => by
    fin_cases i
    · exact contDiff_snd.pow 2
    · exact contDiff_fst).contMDiff⟩

/-- The differential of the fold `(x, y) ↦ (y², x)`. -/
theorem fderiv_foldMap (p : ℝ × ℝ) :
    fderiv ℝ foldMap p = ContinuousLinearMap.pi
      ![(2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ, ContinuousLinearMap.fst ℝ ℝ ℝ] := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.2 ^ 2)
      ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2
  exact (hasFDerivAt_vecTwo h1 hasFDerivAt_fst).fderiv

/-- The bilinear map `((u, w), (u', w')) ↦ (w w', 0)`, the quadratic part of the fold. -/
def foldBilin : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] Fin 2 → ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
    (ContinuousLinearMap.pi ![ContinuousLinearMap.snd ℝ ℝ ℝ, 0] : ℝ × ℝ →L[ℝ] Fin 2 → ℝ)

/-- The values of the bilinear map `foldBilin`. -/
theorem foldBilin_apply (v w : ℝ × ℝ) : foldBilin v w = ![v.2 * w.2, 0] := by
  funext i
  fin_cases i <;> simp [foldBilin]

/-- The fold is the sum of a linear map and of the quadratic map of `foldBilin`. -/
theorem foldMap_eq (p : ℝ × ℝ) :
    foldMap p = (ContinuousLinearMap.pi ![0, ContinuousLinearMap.fst ℝ ℝ ℝ] :
      ℝ × ℝ →L[ℝ] Fin 2 → ℝ) p + foldBilin p p := by
  rw [foldBilin_apply]
  funext i
  fin_cases i
  · simp [foldMap, sq]
  · simp [foldMap]

/-- The second derivative of the fold is `((u, w), (u', w')) ↦ (2 w w', 0)`. -/
theorem iteratedDerivative_two_jet_foldMap (x v w : ℝ × ℝ) :
    JetSpace.iteratedDerivative 2 le_rfl (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 foldMap x) ![v, w] =
      ![2 * v.2 * w.2, 0] := by
  rw [iteratedDerivative_two_jet_quadratic le_rfl foldMap foldMap_eq x, foldBilin_apply,
    foldBilin_apply]
  funext i
  fin_cases i
  · simp
    ring
  · simp

/-- The fold quantity of the fold is `2` at every point. -/
theorem foldQuantity_jet_foldMap (x : ℝ × ℝ) :
    foldQuantity (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 foldMap x) = 2 := by
  unfold foldQuantity
  rw [iteratedDerivative_two_jet_foldMap, differential_jet_vec one_le_two foldMap x,
    fderiv_foldMap]
  simp [kernelVector]

/-- The `1`-jets of the fold along the line `y = 0` lie in `S[01]`. -/
theorem jet_foldMap_mem_planeStratum (t : ℝ) :
    jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 foldMap (t, 0) ∈ JetSpace.planeStratum 0 1 := by
  rw [mem_planeStratum_zero_one_iff (jet_mem_setOf_differential_pos 1 le_rfl foldMap _
    (by rw [fderiv_foldMap]; simp)), differential_jet_vec le_rfl foldMap, fderiv_foldMap,
    planeDet_pi]
  simp

/-- The `2`-jets of the fold along the line `y = 0` are fold jets, in `S[01],0`. -/
theorem jet_foldMap_mem_planeStratumTwo (t : ℝ) :
    jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 foldMap (t, 0) ∈ JetSpace.planeStratumTwo 0 1 0 := by
  rw [mem_planeStratumTwo_zero_one_zero_iff (jet_mem_setOf_differential_pos 2 one_le_two foldMap
    _ (by rw [fderiv_foldMap]; simp)) (by rw [foldQuantity_jet_foldMap]; norm_num),
    differential_jet_vec one_le_two foldMap, fderiv_foldMap, planeDet_pi]
  simp

end Manifold.PlaneJet
