/-
The odd signature operator with a coefficient form valued in endomorphisms.
-/
import Canon.Lemmas.Gauge.SpectralFlowConjugation
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The twisted odd signature operator

Let `W` be a real normed space and `Φ` a one-form on `M` whose values are endomorphisms of `W`.
With `d_Φ η = dη + Φ ∧ η`, the operator `(a, b) ↦ (⋆d_Φ a - d_Φ ⋆b, d_Φ ⋆a)` on pairs of forms
with values in `W` contains the odd signature operators of connections: there `W` is the Lie
algebra and `Φ` the adjoint action of the connection. Other coefficients are met when the two
sides of the commutator are deformed separately.

## Main results

* `Gauge.twistedExtDeriv_compForm`: covariance of `d_Φ` under a change of the coefficients.
* `Gauge.eigenspace_twistedSignature_inf_range`: eigenspaces under an intertwining embedding.
* `Gauge.eigenspace_oddSignatureOperator_eq_map`: the operator of a connection as a twisted one.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- The exterior derivative twisted by a one-form with values in endomorphisms:
`d_Φ η = dη + Φ ∧ η`. -/
def twistedExtDeriv (Φ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)) {k : ℕ}
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W) :
    (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] W :=
  Manifold.extDeriv I η + Manifold.wedgeOne I (ContinuousLinearMap.id ℝ (W →L[ℝ] W)) Φ η

/-- The values of the twisted exterior derivative. -/
theorem twistedExtDeriv_apply (Φ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)) {k : ℕ}
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W) (x : M)
    (v : Fin (k + 1) → TangentSpace I x) :
    twistedExtDeriv Φ η x v = Manifold.extDeriv I η x v +
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • Φ x ![v i] (η x (Fin.removeNth i v)) := by
  rw [twistedExtDeriv, Pi.add_apply, ContinuousAlternatingMap.add_apply, Manifold.wedgeOne_apply]
  rfl

variable (I M W) in
/-- The smooth forms of degree `k` with values in `W`, as a subspace of all forms. -/
def valuedForms (k : ℕ) : Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W) where
  carrier := {η | Manifold.IsSmoothForm I η}
  add_mem' := fun h₁ h₂ => h₁.add h₂
  zero_mem' := Manifold.isSmoothForm_zero
  smul_mem' := fun c _ h => h.const_smul c

/-- The twisted exterior derivative on smooth forms, as a linear map. -/
def twistedExtDerivLinear (Φ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)) (k : ℕ) :
    valuedForms I M W k →ₗ[ℝ] ((x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] W) where
  toFun η := twistedExtDeriv Φ η.1
  map_add' η₁ η₂ := by
    simp only [twistedExtDeriv, Submodule.coe_add, Manifold.extDeriv_add η₁.2 η₂.2,
      Manifold.wedgeOne_add_right]
    abel
  map_smul' c η := by
    simp only [twistedExtDeriv, Submodule.coe_smul, Manifold.extDeriv_smul,
      Manifold.wedgeOne_smul_right, RingHom.id_apply, smul_add]

/-- The forms `L ∘ η`, for linear maps `L x` of the values that depend on the point, depend
linearly on `η`. -/
def compForm (L : M → W →L[ℝ] W') (k : ℕ) :
    ((x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W) →ₗ[ℝ]
      ((x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W') where
  toFun η x := (L x).compContinuousAlternatingMap (η x)
  map_add' η₁ η₂ := by
    funext x
    ext v
    simp
  map_smul' c η := by
    funext x
    ext v
    simp

omit [IsManifold I ∞ M] in
/-- The values of `L ∘ η`. -/
theorem compForm_apply (L : M → W →L[ℝ] W') {k : ℕ}
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W) (x : M) (v : Fin k → TangentSpace I x) :
    compForm L k η x v = L x (η x v) :=
  rfl

omit [IsManifold I ∞ M] in
/-- A left inverse of the linear maps gives a left inverse of `η ↦ L ∘ η`. -/
theorem compForm_compForm {L : M → W →L[ℝ] W'} {P : M → W' →L[ℝ] W}
    (hPL : ∀ x w, P x (L x w) = w) {k : ℕ}
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W) : compForm P k (compForm L k η) = η := by
  funext x
  ext v
  exact hPL x _

/-- **Covariance of the twisted derivative.** If `L` turns `Φ` into `Φ'` up to its derivative,
`Φ' L + dL = L Φ`, then `d_Φ' (L ∘ η) = L ∘ d_Φ η`. -/
theorem twistedExtDeriv_compForm {L : M → W →L[ℝ] W'}
    (hL : ContMDiff I 𝓘(ℝ, W →L[ℝ] W') ∞ L)
    {Φ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    {Φ' : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W' →L[ℝ] W')}
    (hΦ : ∀ (x : M) (v : TangentSpace I x) (w : W), Φ' x ![v] (L x w) +
      (show W →L[ℝ] W' from mfderiv I 𝓘(ℝ, W →L[ℝ] W') L x v) w = L x (Φ x ![v] w))
    {k : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W}
    (hη : Manifold.IsSmoothForm I η) :
    twistedExtDeriv Φ' (compForm L k η) = compForm L (k + 1) (twistedExtDeriv Φ η) := by
  funext x
  ext v
  have h : Manifold.extDeriv I (compForm L k η) x v =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
          (show W →L[ℝ] W' from mfderiv I 𝓘(ℝ, W →L[ℝ] W') L x (v i))
            (η x (Fin.removeNth i v)) +
        L x (Manifold.extDeriv I η x v) :=
    Manifold.extDeriv_clm_comp_apply ((hL x).mdifferentiableAt (by simp))
      (hη.differentiableWithinAt x) v
  rw [twistedExtDeriv_apply, h, compForm_apply, twistedExtDeriv_apply, map_add, map_sum,
    add_right_comm, ← Finset.sum_add_distrib, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, ← smul_add, compForm_apply, ← hΦ x (v i)]
  congr 1
  exact add_comm _ _

variable [FiniteDimensional ℝ E]

/-- The domain of the twisted operator: pairs of smooth forms with smooth Hodge duals. -/
def twistedPairs (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    Submodule ℝ (((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W) ×
      ((x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] W)) :=
  ((valuedForms I M W 1).prod (valuedForms I M W 3)) ⊓
    ((valuedForms I M W 2).prod (valuedForms I M W 0)).comap
      ((Manifold.hodgeStar g o 2).prodMap (Manifold.hodgeStar g o 0))

/-- The operator `(a, b) ↦ (⋆d_Φ a - d_Φ ⋆b, d_Φ ⋆a)` on pairs of a one-form and a three-form
with values in `W`. -/
def twistedSignature (Φ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W))
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) :
    (((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W) ×
        ((x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] W)) →ₗ.[ℝ]
      (((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W) ×
        ((x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] W)) where
  domain := twistedPairs g o W
  toFun :=
    { toFun := fun p =>
        (Manifold.hodgeStar g o 1 (twistedExtDeriv Φ p.1.1) -
            twistedExtDeriv Φ (Manifold.hodgeStar g o 0 p.1.2),
          twistedExtDeriv Φ (Manifold.hodgeStar g o 2 p.1.1))
      map_add' := fun p q => by
        have h1 := (twistedExtDerivLinear Φ 1).map_add ⟨p.1.1, p.2.1.1⟩ ⟨q.1.1, q.2.1.1⟩
        have h2 := (twistedExtDerivLinear Φ 2).map_add ⟨_, p.2.2.1⟩ ⟨_, q.2.2.1⟩
        have h0 := (twistedExtDerivLinear Φ 0).map_add ⟨_, p.2.2.2⟩ ⟨_, q.2.2.2⟩
        simp only [twistedExtDerivLinear, LinearMap.coe_mk, AddHom.coe_mk,
          AddMemClass.mk_add_mk, LinearMap.prodMap_apply] at h1 h2 h0
        simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, map_add, h1, h2, h0,
          Prod.mk_add_mk]
        congr 1
        abel
      map_smul' := fun c p => by
        have h1 := (twistedExtDerivLinear Φ 1).map_smul c ⟨p.1.1, p.2.1.1⟩
        have h2 := (twistedExtDerivLinear Φ 2).map_smul c ⟨_, p.2.2.1⟩
        have h0 := (twistedExtDerivLinear Φ 0).map_smul c ⟨_, p.2.2.2⟩
        simp only [twistedExtDerivLinear, LinearMap.coe_mk, AddHom.coe_mk,
          SetLike.mk_smul_mk, LinearMap.prodMap_apply] at h1 h2 h0
        simp only [Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, map_smul, h1, h2, h0,
          RingHom.id_apply, Prod.smul_mk, smul_sub] }

variable {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {o : Manifold.Orientation I M}

/-- The Hodge star commutes with `η ↦ L ∘ η`. -/
theorem hodgeStar_compForm (L : M → W →L[ℝ] W') {k : ℕ} (l : ℕ)
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W) :
    Manifold.hodgeStar g o l (compForm L k η) = compForm L l (Manifold.hodgeStar g o l η) :=
  Manifold.hodgeStar_compContinuousAlternatingMap g o l L η

/-- Smooth changes of the coefficients keep the domain of the twisted operator. -/
theorem prodMap_compForm_mem_twistedPairs {L : M → W →L[ℝ] W'}
    (hL : ContMDiff I 𝓘(ℝ, W →L[ℝ] W') ∞ L)
    {p : ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W) ×
      ((x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] W)} (hp : p ∈ twistedPairs g o W) :
    (compForm L 1).prodMap (compForm L 3) p ∈ twistedPairs g o W' := by
  obtain ⟨⟨h1, h3⟩, h2, h0⟩ := hp
  refine ⟨⟨Manifold.IsSmoothForm.clm_comp hL h1, Manifold.IsSmoothForm.clm_comp hL h3⟩, ?_, ?_⟩
  · change Manifold.hodgeStar g o 2 (compForm L 1 p.1) ∈ valuedForms I M W' 2
    rw [hodgeStar_compForm]
    exact Manifold.IsSmoothForm.clm_comp hL h2
  · change Manifold.hodgeStar g o 0 (compForm L 3 p.2) ∈ valuedForms I M W' 0
    rw [hodgeStar_compForm]
    exact Manifold.IsSmoothForm.clm_comp hL h0

/-- The twisted operators intertwined by a change of the coefficients. -/
theorem twistedSignature_compForm {L : M → W →L[ℝ] W'}
    (hL : ContMDiff I 𝓘(ℝ, W →L[ℝ] W') ∞ L)
    {Φ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    {Φ' : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W' →L[ℝ] W')}
    (hΦ : ∀ (x : M) (v : TangentSpace I x) (w : W), Φ' x ![v] (L x w) +
      (show W →L[ℝ] W' from mfderiv I 𝓘(ℝ, W →L[ℝ] W') L x v) w = L x (Φ x ![v] w))
    (p : twistedPairs g o W) :
    (twistedSignature Φ' g o ⟨_, prodMap_compForm_mem_twistedPairs hL p.2⟩) =
      (compForm L 1).prodMap (compForm L 3) (twistedSignature Φ g o p) := by
  change (Manifold.hodgeStar g o 1 (twistedExtDeriv Φ' (compForm L 1 p.1.1)) -
        twistedExtDeriv Φ' (Manifold.hodgeStar g o 0 (compForm L 3 p.1.2)),
      twistedExtDeriv Φ' (Manifold.hodgeStar g o 2 (compForm L 1 p.1.1))) =
    (compForm L 1 (Manifold.hodgeStar g o 1 (twistedExtDeriv Φ p.1.1) -
        twistedExtDeriv Φ (Manifold.hodgeStar g o 0 p.1.2)),
      compForm L 3 (twistedExtDeriv Φ (Manifold.hodgeStar g o 2 p.1.1)))
  have h2 : Manifold.IsSmoothForm I (Manifold.hodgeStar g o 2 p.1.1) := p.2.2.1
  have h0 : Manifold.IsSmoothForm I (Manifold.hodgeStar g o 0 p.1.2) := p.2.2.2
  rw [hodgeStar_compForm, hodgeStar_compForm, twistedExtDeriv_compForm hL hΦ p.2.1.1,
    twistedExtDeriv_compForm hL hΦ h0, twistedExtDeriv_compForm hL hΦ h2,
    hodgeStar_compForm, map_sub]

/-- **Intertwined coefficients.** If `L` has a smooth left inverse and turns `Φ` into `Φ'`, the
eigenvectors of the operator of `Φ'` of the form `L ∘ p` are those with `p` an eigenvector of the
operator of `Φ`. -/
theorem eigenspace_twistedSignature_inf_range {L : M → W →L[ℝ] W'} {P : M → W' →L[ℝ] W}
    (hL : ContMDiff I 𝓘(ℝ, W →L[ℝ] W') ∞ L) (hP : ContMDiff I 𝓘(ℝ, W' →L[ℝ] W) ∞ P)
    (hPL : ∀ x w, P x (L x w) = w)
    {Φ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    {Φ' : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W' →L[ℝ] W')}
    (hΦ : ∀ (x : M) (v : TangentSpace I x) (w : W), Φ' x ![v] (L x w) +
      (show W →L[ℝ] W' from mfderiv I 𝓘(ℝ, W →L[ℝ] W') L x v) w = L x (Φ x ![v] w))
    (μ : ℝ) :
    SpectralFlow.eigenspace (twistedSignature Φ' g o) μ ⊓
        LinearMap.range ((compForm (I := I) L 1).prodMap (compForm (I := I) L 3)) =
      (SpectralFlow.eigenspace (twistedSignature Φ g o) μ).map
        ((compForm L 1).prodMap (compForm L 3)) := by
  have hinj : ∀ p, (compForm (I := I) P 1).prodMap (compForm (I := I) P 3)
      ((compForm (I := I) L 1).prodMap (compForm (I := I) L 3) p) = p := fun p =>
    Prod.ext (compForm_compForm hPL p.1) (compForm_compForm hPL p.2)
  ext q
  simp only [Submodule.mem_inf, LinearMap.mem_range, Submodule.mem_map]
  constructor
  · rintro ⟨hq, p, rfl⟩
    obtain ⟨hq, h⟩ := SpectralFlow.mem_eigenspace.mp hq
    have hp : p ∈ twistedPairs g o W := by
      have := prodMap_compForm_mem_twistedPairs hP hq
      rwa [hinj] at this
    refine ⟨p, SpectralFlow.mem_eigenspace.mpr ⟨hp, ?_⟩, rfl⟩
    have h' := twistedSignature_compForm (g := g) (o := o) hL hΦ ⟨p, hp⟩
    rw [h] at h'
    have h'' := congrArg ((compForm (I := I) P 1).prodMap (compForm (I := I) P 3)) h'
    rw [hinj, map_smul, hinj] at h''
    exact h''.symm
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hp, h⟩ := SpectralFlow.mem_eigenspace.mp hp
    refine ⟨SpectralFlow.mem_eigenspace.mpr ⟨prodMap_compForm_mem_twistedPairs hL hp, ?_⟩, p, rfl⟩
    exact (twistedSignature_compForm hL hΦ ⟨p, hp⟩).trans
      ((congrArg _ h).trans (map_smul _ μ p))

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

omit [FiniteDimensional ℝ E] in
/-- The covariant derivative of a connection is the derivative twisted by its commutator. -/
theorem twistedExtDeriv_commutator (A : Connection I M G) {k : ℕ}
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) :
    twistedExtDeriv (fun x => (commutator 𝔸).compContinuousAlternatingMap (A x)) η =
      A.covariantExtDeriv η := by
  funext x
  ext v
  rw [twistedExtDeriv_apply, Connection.covariantExtDeriv, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, Manifold.wedgeOne_apply]
  rfl

/-- **The operator of a connection as a twisted operator.** If `j` identifies `W` with the Lie
algebra and turns `Φ` into the bracket with `A`, then `j` carries the eigenspaces of the operator
twisted by `Φ` onto those of the odd signature operator of `A`. -/
theorem eigenspace_oddSignatureOperator_eq_map (A : Connection I M G) (j : W →L[ℝ] 𝔸)
    (P : 𝔸 →L[ℝ] W) (hPj : ∀ w, P (j w) = w)
    (hj : LinearMap.range (j : W →ₗ[ℝ] 𝔸) = Submodule.span ℝ (lieAlgebra G))
    {Φ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hΦ : ∀ (x : M) (v : TangentSpace I x) (w : W),
      j (Φ x ![v] w) = A x ![v] * j w - j w * A x ![v]) (μ : ℝ) :
    SpectralFlow.eigenspace (IsSpectralFlow.oddSignatureOperator A g o) μ =
      (SpectralFlow.eigenspace (twistedSignature Φ g o) μ).map
        ((compForm (fun _ : M => j) 1).prodMap (compForm (fun _ : M => j) 3)) := by
  have hcov : ∀ (x : M) (v : TangentSpace I x) (w : W),
      (commutator 𝔸).compContinuousAlternatingMap (A x) ![v] (j w) +
        (show W →L[ℝ] 𝔸 from mfderiv I 𝓘(ℝ, W →L[ℝ] 𝔸) (fun _ : M => j) x v) w =
        j (Φ x ![v] w) := fun x v w => by
    rw [hΦ, mfderiv_const]
    exact (add_zero _).trans (commutator_apply_apply _ _)
  have hfix : ∀ {k : ℕ} (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸),
      η ∈ lieAlgebraForms I M G k →
        compForm (fun _ : M => j) k (compForm (fun _ : M => P) k η) = η := fun η hη => by
    funext x
    ext v
    obtain ⟨w, hw⟩ := hj.symm.le (hη.2 x v)
    change j (P (η x v)) = η x v
    rw [← hw]
    exact congrArg j (hPj w)
  have hlie : ∀ {k : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W},
      compForm (fun _ : M => j) k η ∈ valuedForms I M 𝔸 k →
        compForm (fun _ : M => j) k η ∈ lieAlgebraForms I M G k := fun {k η} h =>
    ⟨h, fun x v => hj.le ⟨η x v, rfl⟩⟩
  rw [← eigenspace_twistedSignature_inf_range (P := fun _ => P) contMDiff_const contMDiff_const
    (fun _ => hPj) hcov]
  ext q
  simp only [Submodule.mem_inf, LinearMap.mem_range]
  constructor
  · intro hq
    obtain ⟨hq, h⟩ := SpectralFlow.mem_eigenspace.mp hq
    refine ⟨SpectralFlow.mem_eigenspace.mpr
      ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, hq.2.1.1, hq.2.2.1⟩, ?_⟩,
      ((compForm (fun _ : M => P) 1).prodMap (compForm (fun _ : M => P) 3)) q,
      Prod.ext (hfix _ hq.1.1) (hfix _ hq.1.2)⟩
    refine Eq.trans ?_ h
    change (Manifold.hodgeStar g o 1 _ - _, _) = (Manifold.hodgeStar g o 1 _ - _, _)
    rw [twistedExtDeriv_commutator, twistedExtDeriv_commutator, twistedExtDeriv_commutator]
  · rintro ⟨hq, p, rfl⟩
    obtain ⟨hq, h⟩ := SpectralFlow.mem_eigenspace.mp hq
    obtain ⟨⟨h1, h3⟩, h2, h0⟩ := hq
    have h2' : Manifold.hodgeStar g o 2 (compForm (fun _ : M => j) 1 p.1) ∈
        lieAlgebraForms I M G 2 := by
      rw [hodgeStar_compForm]
      exact hlie (by rw [← hodgeStar_compForm]; exact h2)
    have h0' : Manifold.hodgeStar g o 0 (compForm (fun _ : M => j) 3 p.2) ∈
        lieAlgebraForms I M G 0 := by
      rw [hodgeStar_compForm]
      exact hlie (by rw [← hodgeStar_compForm]; exact h0)
    refine SpectralFlow.mem_eigenspace.mpr ⟨⟨⟨hlie h1, hlie h3⟩, h2', h0'⟩, ?_⟩
    refine Eq.trans ?_ h
    change (Manifold.hodgeStar g o 1 _ - _, _) = (Manifold.hodgeStar g o 1 _ - _, _)
    rw [twistedExtDeriv_commutator, twistedExtDeriv_commutator, twistedExtDeriv_commutator]

end Gauge

end
