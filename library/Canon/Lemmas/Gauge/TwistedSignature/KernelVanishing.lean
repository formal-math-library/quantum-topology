/-
The operator of an irreducible flat SU(2) connection without first cohomology is injective.
-/
import Canon.Lemmas.Gauge.Irreducible
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.SmoothStar
import Canon.Lemmas.Gauge.TwistedSignature.Kernel
import Canon.Lemmas.Gauge.TwistedSignature.SectionRealisation
import Canon.Lemmas.Gauge.TwistedSignature.SpecialUnitary

/-!
# The kernel at an irreducible rigid flat connection

On a closed oriented three-manifold let `A` be an irreducible flat `SU(2)`-connection with
`H¹(M, d_A) = 0`. For every metric a pair `(a, b)` in the kernel of its odd signature operator
has `⋆b` parallel, hence zero, and `a` closed, hence exact and orthogonal to itself. So the
spectral flow of `A` has no correction at its end.

## Main results

* `Gauge.eigenspace_oddSignatureOperator_zero_eq_bot`
* `Gauge.eigenCount_oddSignatureOperator_zero`
-/

open MeasureTheory
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix.Norms.L2Operator

open Quaternion (ofMatrixCLM toMatrixCLM imaginaryMatrixCLM realPartCLM)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M)

/-- The twisted derivatives of the parts of a section in the kernel vanish, if the twisted
derivative squares to zero on functions. -/
theorem twistedExtDeriv_eq_zero_of_pairOp_eq_zero {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hΦ : Φ ∈ skewCoefficients (𝓡 3) M W)
    (hdd : ∀ f : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] W, Manifold.IsSmoothForm (𝓡 3) f →
      Manifold.IsSmoothForm (𝓡 3) (twistedExtDeriv Φ f) →
        twistedExtDeriv Φ (twistedExtDeriv Φ f) = 0)
    {v : (pairCharts g o W).SmoothSection} (hv : pairOp g o Φ v = 0) :
    twistedExtDeriv Φ (pairEmbed g o W v).1 = 0 ∧
      twistedExtDeriv Φ (Manifold.hodgeStar g o 0 (pairEmbed g o W v).2) = 0 := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  obtain ⟨h1, h2, -⟩ := extDeriv_eq_zero_of_apply_eq_zero (e := pairEmbed g o W)
    (T := pairOp g o Φ) finrank_euclideanSpace_fin range_pairEmbed
    (fun p _ => (pairEmbed_pairOp hΦ.1 p).symm) (isDirac_pairOp hΦ).isSymmetric
    (fun p w hp hw => sectionInner_eq_zero_of_slots volume hp hw) hdd hv
  exact ⟨h1, h2⟩

/-- A section in the kernel whose three-form is zero and whose one-form is exact is zero. -/
theorem eq_zero_of_pairOp_eq_zero {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hΦ : Φ ∈ skewCoefficients (𝓡 3) M W)
    {v : (pairCharts g o W).SmoothSection} (hv : pairOp g o Φ v = 0)
    (h3 : (pairEmbed g o W v).2 = 0) {f : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] W}
    (hfs : Manifold.IsSmoothForm (𝓡 3) f)
    (hdf : twistedExtDeriv Φ f = (pairEmbed g o W v).1) : v = 0 := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  have hrange : LinearMap.range (pairEmbed g o W) = twistedPairs g o W := range_pairEmbed
  obtain ⟨w, hw⟩ := hrange.ge ((mem_twistedPairs_iff (g := g) (o := o) (W := W)
    ((0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W), Manifold.hodgeStar g o 3 f)).2
    ⟨Manifold.isSmoothForm_zero, hasSmoothStar g o W 0 3 f hfs⟩)
  have hTw : pairOp g o Φ w = -v := pairEmbed_injective <| by
    rw [embed_apply_eq hrange (fun p _ => (pairEmbed_pairOp hΦ.1 p).symm), hw, map_neg,
      Manifold.hodgeStar_hodgeStar_function g o finrank_euclideanSpace_fin, hdf]
    refine Prod.ext ?_ ?_
    · simp [twistedExtDeriv_zero]
    · simp [twistedExtDeriv_zero, h3]
  refine inner_self_eq_zero (𝕜 := ℝ).mp ?_
  have h := (isDirac_pairOp hΦ).isSymmetric v w
  rw [hv, inner_zero_left, hTw, inner_neg_right] at h
  linarith

omit [T2Space M] [CompactSpace M] in
/-- A parallel function with values in the Lie algebra is zero, without cohomology in degree
zero. -/
theorem eq_zero_of_covariantExtDeriv_eq_zero
    {A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    (h0 : Subsingleton (A.twistedCohomology 0))
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hη : η ∈ lieAlgebraForms (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) 0)
    (hd : A.covariantExtDeriv η = 0) : η = 0 := by
  have h := (Submodule.Quotient.mk_eq_zero _).mp
    (Subsingleton.elim (α := A.twistedCohomology 0) (Submodule.Quotient.mk ⟨⟨η, hη⟩, hd⟩) 0)
  exact (Submodule.mem_bot ℝ).1 h

omit [T2Space M] [CompactSpace M] in
/-- A closed one-form with values in the Lie algebra is exact, without cohomology in degree
one. -/
theorem exists_covariantExtDeriv_eq
    {A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    (h1 : Subsingleton (A.twistedCohomology 1))
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hη : η ∈ lieAlgebraForms (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) 1)
    (hd : A.covariantExtDeriv η = 0) :
    ∃ ζ : lieAlgebraForms (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) 0,
      A.covariantExtDeriv ζ.1 = η := by
  obtain ⟨ζ, hζ⟩ := (Submodule.Quotient.mk_eq_zero _).mp
    (Subsingleton.elim (α := A.twistedCohomology 1) (Submodule.Quotient.mk ⟨⟨η, hη⟩, hd⟩) 0)
  exact ⟨ζ, hζ⟩

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The matrices of a form of imaginary quaternions. -/
theorem compForm_toMatrixCLM_eq {k : ℕ} {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℍ[ℝ]}
    (hη : compForm (fun _ : M => realPartCLM) k η = 0) :
    compForm (fun _ : M => toMatrixCLM) k η = compForm (fun _ : M => imaginaryMatrixCLM) k η := by
  funext x
  ext1 u
  have e : (η x u).re = 0 := DFunLike.congr_fun (congrFun hη x) u
  change Quaternion.toMatrix (η x u) = imaginaryMatrixCLM (η x u)
  rw [Quaternion.imaginaryMatrixCLM_apply, e, zero_smul, sub_zero]

omit [T2Space M] [CompactSpace M] in
/-- A pair in the kernel of the operator of the connection consists of the matrices of a section
with quaternion values in the kernel. -/
theorem exists_pairOp_eq_zero {A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    {y : ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ×
      ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)}
    (hy : y ∈ SpectralFlow.eigenspace (IsSpectralFlow.oddSignatureOperator A g o) 0) :
    ∃ v : (pairCharts g o ℍ[ℝ]).SmoothSection,
      pairOp g o (pairForm (quaternionForm A) (quaternionForm A)) v = 0 ∧
      compForm (fun _ : M => toMatrixCLM) 1 (pairEmbed g o ℍ[ℝ] v).1 = y.1 ∧
      compForm (fun _ : M => toMatrixCLM) 3 (pairEmbed g o ℍ[ℝ] v).2 = y.2 := by
  have hy2 : (y, 0) ∈ SpectralFlow.eigenspace (SpectralFlow.directSum
      (IsSpectralFlow.oddSignatureOperator A g o)
      (twistedSignature (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (ℝ →L[ℝ] ℝ)) g o))
      0 := SpectralFlow.mem_eigenspace_directSum.2 ⟨hy, zero_mem _⟩
  rw [eigenspace_directSum_oddSignatureOperator_eq_map] at hy2
  obtain ⟨q, hq, hsplit⟩ := Submodule.mem_map.1 hy2
  obtain ⟨hqd, hq0⟩ := SpectralFlow.mem_eigenspace.1 hq
  obtain ⟨v, rfl⟩ := range_pairEmbed.ge hqd
  refine ⟨v, pairEmbed_injective ?_, ?_, ?_⟩
  · rw [pairEmbed_pairOp (pairForm_mem_skewCoefficients quaternionForm_mem_imaginaryForms
      quaternionForm_mem_imaginaryForms).1, hq0, zero_smul, map_zero]
  · rw [compForm_toMatrixCLM_eq (η := (pairEmbed g o ℍ[ℝ] v).1)
      (congrArg (fun p => p.2.1) hsplit)]
    exact congrArg (fun p => p.1.1) hsplit
  · rw [compForm_toMatrixCLM_eq (η := (pairEmbed g o ℍ[ℝ] v).2)
      (congrArg (fun p => p.2.2) hsplit)]
    exact congrArg (fun p => p.1.2) hsplit

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- Reading the quaternions back from their matrices. -/
theorem compForm_ofMatrixCLM_toMatrixCLM {k : ℕ}
    (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℍ[ℝ]) :
    compForm (fun _ : M => ofMatrixCLM) k (compForm (fun _ : M => toMatrixCLM) k η) = η :=
  compForm_compForm (fun _ => Quaternion.ofMatrixCLM_toMatrix) η

/-- **No kernel.** The odd signature operator of an irreducible flat connection without first
cohomology is injective, for every metric. -/
theorem eigenspace_oddSignatureOperator_zero_eq_bot
    {A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)} (hA : A.IsFlat)
    (hirr : A.IsIrreducible) (h1 : Subsingleton (A.twistedCohomology 1)) :
    SpectralFlow.eigenspace (IsSpectralFlow.oddSignatureOperator A g o) 0 = ⊥ := by
  have h0 := (Connection.isIrreducible_su2_iff_subsingleton A).1 hirr
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨v, hv, ea, eb⟩ := exists_pairOp_eq_zero g o hy
  obtain ⟨⟨hya, -⟩, -, hysb'⟩ := (SpectralFlow.mem_eigenspace.1 hy).1
  have hysb : Manifold.hodgeStar g o 0 y.2 ∈
      lieAlgebraForms (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) 0 := hysb'
  have hj : ∀ (x : M) (u : TangentSpace (𝓡 3) x) (w : ℍ[ℝ]),
      toMatrixCLM (pairForm (quaternionForm A) (quaternionForm A) x ![u] w) =
        A x ![u] * toMatrixCLM w - toMatrixCLM w * A x ![u] :=
    fun x u w => by
      change Quaternion.toMatrix (pairForm (quaternionForm A) (quaternionForm A) x ![u] w) =
        A x ![u] * Quaternion.toMatrix w - Quaternion.toMatrix w * A x ![u]
      rw [pairForm_apply, map_sub, map_mul, map_mul, toMatrix_quaternionForm]
  have hΦ := pairForm_mem_skewCoefficients (quaternionForm_mem_imaginaryForms (A := A))
    (quaternionForm_mem_imaginaryForms (A := A))
  obtain ⟨hda, hdb⟩ := twistedExtDeriv_eq_zero_of_pairOp_eq_zero g o hΦ
    (fun _ hf hdf => twistedExtDeriv_twice_of_isFlat hA Quaternion.ofMatrixCLM_toMatrix hj hf hdf)
    hv
  have hmem : pairEmbed g o ℍ[ℝ] v ∈ twistedPairs g o ℍ[ℝ] := range_pairEmbed.le ⟨v, rfl⟩
  have hqas : Manifold.IsSmoothForm (𝓡 3) (pairEmbed g o ℍ[ℝ] v).1 := hmem.1.1
  have hqs : Manifold.IsSmoothForm (𝓡 3)
      (Manifold.hodgeStar g o 0 (pairEmbed g o ℍ[ℝ] v).2) := hmem.2.2
  -- the three-form is zero
  have hb' : Manifold.hodgeStar g o 0 y.2 = 0 := eq_zero_of_covariantExtDeriv_eq_zero h0 hysb
    (by rw [← eb, hodgeStar_compForm, covariantExtDeriv_compForm hj hqs, hdb, map_zero])
  have hb0 : y.2 = 0 := by
    rw [← Manifold.hodgeStar_hodgeStar_volume g o finrank_euclideanSpace_fin y.2, hb', map_zero]
  have hqb0 : (pairEmbed g o ℍ[ℝ] v).2 = 0 := by
    rw [← compForm_ofMatrixCLM_toMatrixCLM (pairEmbed g o ℍ[ℝ] v).2, eb, hb0, map_zero]
  -- the one-form is exact
  obtain ⟨ζ, hζ⟩ := exists_covariantExtDeriv_eq h1 hya
    (by rw [← ea, covariantExtDeriv_compForm hj hqas, hda, map_zero])
  have hfs : Manifold.IsSmoothForm (𝓡 3) (compForm (fun _ : M => ofMatrixCLM) 0 ζ.1) :=
    Manifold.IsSmoothForm.clm_comp contMDiff_const ζ.2.1
  have hζf : compForm (fun _ : M => toMatrixCLM) 0 (compForm (fun _ : M => ofMatrixCLM) 0 ζ.1) =
      ζ.1 := by
    funext x
    ext1 u
    obtain ⟨p, -, hp⟩ := Quaternion.exists_toMatrix_eq_of_mem_span_lieAlgebra (ζ.2.2 x u)
    change Quaternion.toMatrix (ofMatrixCLM (ζ.1 x u)) = ζ.1 x u
    rw [← hp, Quaternion.ofMatrixCLM_toMatrix]
  rw [← hζf, covariantExtDeriv_compForm hj hfs, ← ea] at hζ
  have hv0 : v = 0 := eq_zero_of_pairOp_eq_zero g o hΦ hv hqb0 hfs <| by
    rw [← compForm_ofMatrixCLM_toMatrixCLM (twistedExtDeriv _ _), hζ,
      compForm_ofMatrixCLM_toMatrixCLM]
  rw [hv0, map_zero] at ea
  exact (Submodule.mem_bot ℝ).2 (Prod.ext (ea.symm.trans (map_zero _)) hb0)

/-- Zero is not counted at an irreducible flat connection without first cohomology. -/
theorem eigenCount_oddSignatureOperator_zero
    {A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)} (hA : A.IsFlat)
    (hirr : A.IsIrreducible) (h1 : Subsingleton (A.twistedCohomology 1)) :
    SpectralFlow.eigenCount (IsSpectralFlow.oddSignatureOperator A g o) {0} = 0 := by
  rw [SpectralFlow.eigenCount, SpectralFlow.spectralSubspace, iSup_singleton,
    eigenspace_oddSignatureOperator_zero_eq_bot g o hA hirr h1, finrank_bot]

end Gauge

end
