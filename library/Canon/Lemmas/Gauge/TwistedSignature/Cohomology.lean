/-
The kernel of the odd signature operator of a flat connection is its cohomology.
-/
import Canon.AlgebraicTopology.BettiNumber
import Canon.Lemmas.Analysis.DiracSystem.Inhomogeneous
import Canon.Lemmas.Gauge.CheegerChernSimons.Basic
import Canon.Lemmas.Gauge.SU2
import Canon.Lemmas.Gauge.TrivialCohomology
import Canon.Lemmas.Gauge.TwistedSignature.KernelVanishing
import Canon.Lemmas.Gauge.TwistedSignature.MetricIndependence
import Canon.Lemmas.Manifold.DeRhamPeriods.OpenManifold
import Canon.Lemmas.SingularHomology.Betti

/-!
# The kernel of the odd signature operator of a flat connection

On a closed oriented three-manifold let `A` be a flat `SU(2)` connection. By the Hodge
decomposition every closed one-form with values in the Lie algebra is, up to an exact one, the
one-form of exactly one pair in the kernel of the odd signature operator whose three-form is zero.
So for every metric the multiplicity of the eigenvalue zero is `h⁰_A + h¹_A`, and for the trivial
connection it is `3 (1 + b¹(M))`. It does not depend on the metric, and neither does the spectral
flow modulo eight.

## Main results

* `Gauge.eigenCount_oddSignatureOperator_zero_of_isFlat`: the multiplicity of zero.
* `Gauge.eigenCount_oddSignatureOperator_trivial`: for the trivial connection.
* `Gauge.IsSpectralFlow.eq_of_isFlat`: the spectral flow for two metrics.
-/

open MeasureTheory Module
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

open Quaternion (imaginaryPart imaginaryToMatrix ofMatrixImaginary)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The Hodge decomposition in degree one.** A closed one-form is the sum of a harmonic one,
which lies in the kernel of the twisted operator, and an exact one, if the kernel and the range
of the operator add up. -/
theorem exists_harmonic_add_twistedExtDeriv {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {e : S →ₗ[ℝ] ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W) ×
      ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] W)}
    {T : End ℝ S} (he : Function.Injective e) (hrange : LinearMap.range e = twistedPairs g o W)
    (hT : ∀ v (h : e v ∈ twistedPairs g o W), twistedSignature Φ g o ⟨e v, h⟩ = e (T v))
    (hsymm : T.IsSymmetric) (horth : ∀ v w, (e v).2 = 0 → (e w).1 = 0 → ⟪v, w⟫ = 0)
    (hadd : ∀ v, ∃ p ∈ LinearMap.ker T, ∃ u, v = p + T u)
    (hdd : ∀ {k : ℕ} {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] W},
      Manifold.IsSmoothForm (𝓡 3) η → Manifold.IsSmoothForm (𝓡 3) (twistedExtDeriv Φ η) →
        twistedExtDeriv Φ (twistedExtDeriv Φ η) = 0)
    {a : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W} (ha : Manifold.IsSmoothForm (𝓡 3) a)
    (hda : twistedExtDeriv Φ a = 0) :
    ∃ v, T v = 0 ∧ (e v).2 = 0 ∧ ∃ f, Manifold.IsSmoothForm (𝓡 3) f ∧
      a = (e v).1 + twistedExtDeriv Φ f := by
  have hT' := embed_apply_eq hrange hT
  have hpair : ∀ {c : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W},
      Manifold.IsSmoothForm (𝓡 3) c → ∃ v, e v = (c, 0) := fun {c} hc =>
    hrange.ge (mk_mem_twistedPairs hc Manifold.isSmoothForm_zero (hasSmoothStar g o W _ _ c hc)
      (by rw [map_zero]; exact Manifold.isSmoothForm_zero))
  have hTpair : ∀ {v : S} {c : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W},
      e v = (c, 0) → e (T v) = (Manifold.hodgeStar g o 1 (twistedExtDeriv Φ c),
        twistedExtDeriv Φ (Manifold.hodgeStar g o 2 c)) := fun {v c} hv => by
    rw [hT', hv]
    exact Prod.ext (by simp only [map_zero, twistedExtDeriv_zero, sub_zero]) rfl
  have hd : ∀ {k : ℕ} {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] W},
      Manifold.IsSmoothForm (𝓡 3) η → Manifold.IsSmoothForm (𝓡 3) (twistedExtDeriv Φ η) :=
    fun hη => isSmoothForm_twistedExtDeriv g o hΦ hη
  obtain ⟨v, hv⟩ := hpair ha
  obtain ⟨p, hp, u, hu⟩ := hadd v
  obtain ⟨hp1, hp2, hp3⟩ := extDeriv_eq_zero_of_apply_eq_zero finrank_euclideanSpace_fin hrange
    hT hsymm horth (fun _ h h' => hdd h h') (LinearMap.mem_ker.1 hp)
  have hpm : e p ∈ twistedPairs g o W := hrange.le ⟨p, rfl⟩
  have hum : e u ∈ twistedPairs g o W := hrange.le ⟨u, rfl⟩
  have hp1s : Manifold.IsSmoothForm (𝓡 3) (e p).1 := hpm.1.1
  have hu1s : Manifold.IsSmoothForm (𝓡 3) (e u).1 := hum.1.1
  have hu2s : Manifold.IsSmoothForm (𝓡 3) (Manifold.hodgeStar g o 0 (e u).2) := hum.2.2
  -- the coexact part `c` is closed, hence zero
  set c := Manifold.hodgeStar g o 1 (twistedExtDeriv Φ (e u).1) with hc
  have hcs : Manifold.IsSmoothForm (𝓡 3) c := hasSmoothStar g o W _ _ _ (hd hu1s)
  have hsum : a = (e p).1 + (c - twistedExtDeriv Φ (Manifold.hodgeStar g o 0 (e u).2)) := by
    have h := congrArg (fun w => (e w).1) hu
    rw [hv, map_add, hT'] at h
    exact h
  have hdc : twistedExtDeriv Φ c = 0 := by
    have h' : (⟨c, hcs⟩ : valuedForms (𝓡 3) M W 1) = ⟨a, ha⟩ - ⟨_, hp1s⟩ + ⟨_, hd hu2s⟩ :=
      Subtype.ext <| by
        change c = a - (e p).1 + twistedExtDeriv Φ (Manifold.hodgeStar g o 0 (e u).2)
        rw [hsum]
        abel
    have h := congrArg (twistedExtDerivLinear Φ 1) h'
    rw [map_add, map_sub] at h
    refine h.trans ?_
    change twistedExtDeriv Φ a - twistedExtDeriv Φ _ + twistedExtDeriv Φ (twistedExtDeriv Φ _) = 0
    rw [hda, hp1, hdd hu2s (hd hu2s), sub_zero, add_zero]
  obtain ⟨x, hx⟩ := hpair hcs
  obtain ⟨u', hu'⟩ := hpair hu1s
  have hTx : T x = 0 := he <| by
    rw [hTpair hx, hdc, hc, hodgeStar_hodgeStar_two_form, hdd hu1s (hd hu1s), map_zero, map_zero]
    rfl
  have hx0 : x = 0 := by
    have h1 : ⟪x, T u'⟫ = 0 := by rw [← hsymm, hTx, inner_zero_left]
    have h2 := horth x (x - T u') (by rw [hx]) (by
      rw [map_sub, hx, hTpair hu']
      exact sub_self c)
    rw [inner_sub_right, h1, sub_zero] at h2
    exact inner_self_eq_zero (𝕜 := ℝ).mp h2
  have hc0 : c = 0 := by
    rw [hx0, map_zero] at hx
    exact (congrArg Prod.fst hx).symm
  obtain ⟨p', hp'⟩ := hpair hp1s
  have hfs : Manifold.IsSmoothForm (𝓡 3) (-Manifold.hodgeStar g o 0 (e u).2) :=
    (valuedForms (𝓡 3) M W 0).neg_mem hu2s
  have hTp : T p' = 0 := he <| by
    rw [hTpair hp', hp1, hp3, map_zero, map_zero]
    rfl
  refine ⟨p', hTp, congrArg Prod.snd hp', _, hfs, ?_⟩
  rw [hp', twistedExtDeriv_neg, hsum, hc0, zero_sub]

section Sections

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}

variable (g o) in
/-- A closed one-form is the sum of the one-form of a section in the kernel and an exact one. -/
theorem exists_pairOp_eq_zero_add_twistedExtDeriv [T2Space M] [CompactSpace M]
    (hΦ : Φ ∈ skewCoefficients (𝓡 3) M W)
    (hdd : ∀ {k : ℕ} {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] W},
      Manifold.IsSmoothForm (𝓡 3) η → Manifold.IsSmoothForm (𝓡 3) (twistedExtDeriv Φ η) →
        twistedExtDeriv Φ (twistedExtDeriv Φ η) = 0)
    {a : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W} (ha : Manifold.IsSmoothForm (𝓡 3) a)
    (hda : twistedExtDeriv Φ a = 0) :
    ∃ v, pairOp g o Φ v = 0 ∧ (pairEmbed g o W v).2 = 0 ∧ ∃ f, Manifold.IsSmoothForm (𝓡 3) f ∧
      a = (pairEmbed g o W v).1 + twistedExtDeriv Φ f := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  exact exists_harmonic_add_twistedExtDeriv hΦ.1 (e := pairEmbed g o W) (T := pairOp g o Φ)
    pairEmbed_injective range_pairEmbed (fun p _ => (pairEmbed_pairOp hΦ.1 p).symm)
    (isDirac_pairOp hΦ).isSymmetric (fun p w hp hw => sectionInner_eq_zero_of_slots volume hp hw)
    (isDirac_pairOp hΦ).exists_mem_ker_add_apply hdd ha hda

variable (g o) in
/-- The three-form of a parallel function is that of a section in the kernel. -/
theorem exists_pairOp_eq_zero_of_parallel (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)
    {f : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] W} (hf : Manifold.IsSmoothForm (𝓡 3) f)
    (hdf : twistedExtDeriv Φ f = 0) :
    ∃ v, pairOp g o Φ v = 0 ∧ pairEmbed g o W v = (0, Manifold.hodgeStar g o 3 f) := by
  have hrange : LinearMap.range (pairEmbed g o W) = twistedPairs g o W := range_pairEmbed
  obtain ⟨v, hv⟩ := hrange.ge (mk_mem_twistedPairs (g := g) (o := o)
    (a := (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W))
    (b := Manifold.hodgeStar g o 3 f) Manifold.isSmoothForm_zero (hasSmoothStar g o W _ _ _ hf)
    (by rw [map_zero]; exact Manifold.isSmoothForm_zero)
    (by rwa [Manifold.hodgeStar_hodgeStar_function g o finrank_euclideanSpace_fin]))
  refine ⟨v, pairEmbed_injective ?_, hv⟩
  refine (pairEmbed_pairOp hΦ v).trans ((twistedSignature_apply _).trans ?_)
  rw [map_zero]
  have h1 : (pairEmbed g o W v).1 = 0 := by rw [hv]
  have h2 : Manifold.hodgeStar g o 0 (pairEmbed g o W v).2 = f := by
    rw [hv, Manifold.hodgeStar_hodgeStar_function g o finrank_euclideanSpace_fin]
  refine Prod.ext ?_ ?_
  · change Manifold.hodgeStar g o 1 (twistedExtDeriv Φ (pairEmbed g o W v).1) -
      twistedExtDeriv Φ (Manifold.hodgeStar g o 0 (pairEmbed g o W v).2) = 0
    rw [h1, h2, hdf, twistedExtDeriv_zero, map_zero, sub_zero]
  · change twistedExtDeriv Φ (Manifold.hodgeStar g o 2 (pairEmbed g o W v).1) = 0
    rw [h1, map_zero, twistedExtDeriv_zero]

end Sections

variable {A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}

/-- The pairs in the kernel of the operator of a connection are the matrices of the sections of
imaginary quaternions in the kernel of the twisted operator. -/
theorem mem_eigenspace_oddSignatureOperator_zero_iff
    {y : ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ×
      ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)} :
    y ∈ SpectralFlow.eigenspace (IsSpectralFlow.oddSignatureOperator A g o) 0 ↔
      ∃ v, pairOp g o (adjointForm A) v = 0 ∧
        compForm (fun _ : M => imaginaryToMatrix) 1 (pairEmbed g o imaginaryPart v).1 = y.1 ∧
        compForm (fun _ : M => imaginaryToMatrix) 3 (pairEmbed g o imaginaryPart v).2 = y.2 := by
  rw [eigenspace_oddSignatureOperator_eq_map A imaginaryToMatrix ofMatrixImaginary
    Quaternion.ofMatrixImaginary_imaginaryToMatrix Quaternion.range_imaginaryToMatrix
    imaginaryToMatrix_adjointForm,
    eigenspace_twistedSignature_eq_map adjointForm_mem_skewCoefficients.1]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨_, hv⟩ := SpectralFlow.mem_eigenspace.1 hv
    exact ⟨v, hv.trans (zero_smul ℝ v), rfl, rfl⟩
  · rintro ⟨v, hv, h1, h2⟩
    exact ⟨_, ⟨v, SpectralFlow.mem_eigenspace.2 ⟨trivial, hv.trans (zero_smul ℝ v).symm⟩, rfl⟩,
      Prod.ext h1 h2⟩

variable [T2Space M] [CompactSpace M]

/-- In the kernel of the operator of a flat connection the one-form and the dual of the three-form
are closed. -/
theorem covariantExtDeriv_eq_zero_of_mem_eigenspace (hA : A.IsFlat)
    {y : ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ×
      ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)}
    (hy : y ∈ SpectralFlow.eigenspace (IsSpectralFlow.oddSignatureOperator A g o) 0) :
    A.covariantExtDeriv y.1 = 0 ∧ A.covariantExtDeriv (Manifold.hodgeStar g o 0 y.2) = 0 := by
  obtain ⟨v, hv, h1, h3⟩ := mem_eigenspace_oddSignatureOperator_zero_iff.1 hy
  have hdd : ∀ f : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] imaginaryPart,
      Manifold.IsSmoothForm (𝓡 3) f →
        Manifold.IsSmoothForm (𝓡 3) (twistedExtDeriv (adjointForm A) f) →
          twistedExtDeriv (adjointForm A) (twistedExtDeriv (adjointForm A) f) = 0 :=
    fun _ hf hdf => twistedExtDeriv_twice_of_isFlat hA
      Quaternion.ofMatrixImaginary_imaginaryToMatrix imaginaryToMatrix_adjointForm hf hdf
  obtain ⟨h, h'⟩ := twistedExtDeriv_eq_zero_of_pairOp_eq_zero g o adjointForm_mem_skewCoefficients
    hdd hv
  have hm : pairEmbed g o imaginaryPart v ∈ twistedPairs g o imaginaryPart :=
    range_pairEmbed.le ⟨v, rfl⟩
  have hs1 : Manifold.IsSmoothForm (𝓡 3) (pairEmbed g o imaginaryPart v).1 := hm.1.1
  have hs3 : Manifold.IsSmoothForm (𝓡 3)
      (Manifold.hodgeStar g o 0 (pairEmbed g o imaginaryPart v).2) := hm.2.2
  constructor
  · rw [← h1, covariantExtDeriv_compForm imaginaryToMatrix_adjointForm hs1, h, map_zero]
  · rw [← h3, hodgeStar_compForm, covariantExtDeriv_compForm imaginaryToMatrix_adjointForm hs3, h',
      map_zero]

variable (g o) in
/-- The classes of a pair in the kernel of the operator of a flat connection. -/
def kernelClasses (hA : A.IsFlat) :
    SpectralFlow.eigenspace (IsSpectralFlow.oddSignatureOperator A g o) 0 →ₗ[ℝ]
      A.twistedCohomology 0 × A.twistedCohomology 1 :=
  have hD := fun y : SpectralFlow.eigenspace (IsSpectralFlow.oddSignatureOperator A g o) 0 =>
    (SpectralFlow.mem_eigenspace.1 y.2).1
  LinearMap.prod
    (Submodule.mkQ _ ∘ₗ
      { toFun := fun y => ⟨⟨Manifold.hodgeStar g o 0 y.1.2, (hD y).2.2⟩,
          (covariantExtDeriv_eq_zero_of_mem_eigenspace hA y.2).2⟩
        map_add' := fun _ _ => Subtype.ext (Subtype.ext (map_add _ _ _))
        map_smul' := fun _ _ => Subtype.ext (Subtype.ext (map_smul _ _ _)) })
    (Submodule.mkQ _ ∘ₗ
      { toFun := fun y => ⟨⟨y.1.1, (hD y).1.1⟩,
          (covariantExtDeriv_eq_zero_of_mem_eigenspace hA y.2).1⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- A form with values in the Lie algebra is read back from its imaginary quaternions. -/
theorem compForm_imaginaryToMatrix_ofMatrixImaginary {k : ℕ}
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hη : ∀ x v, η x v ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ))) :
    compForm (fun _ : M => imaginaryToMatrix) k (compForm (fun _ : M => ofMatrixImaginary) k η) =
      η := by
  funext x
  ext1 v
  obtain ⟨w, hw⟩ := Quaternion.range_imaginaryToMatrix.symm.le (hη x v)
  change imaginaryToMatrix (ofMatrixImaginary (η x v)) = η x v
  rw [← hw]
  exact congrArg imaginaryToMatrix (Quaternion.ofMatrixImaginary_imaginaryToMatrix w)

/-- A pair in the kernel of the operator of a flat connection is determined by its classes. -/
theorem kernelClasses_injective (hA : A.IsFlat) : Function.Injective (kernelClasses g o hA) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨v, hv, h1, h3⟩ := mem_eigenspace_oddSignatureOperator_zero_iff.1 y.2
  have hb : Manifold.hodgeStar g o 0 y.1.2 = 0 := by
    have h := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst hy)
    exact (Submodule.mem_bot ℝ).1 h
  have hb0 : y.1.2 = 0 := by
    rw [← Manifold.hodgeStar_hodgeStar_volume g o finrank_euclideanSpace_fin y.1.2, hb, map_zero]
  obtain ⟨ζ, hζ⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.snd hy)
  have hζ' : A.covariantExtDeriv ζ.1 = y.1.1 := hζ
  have hs : Manifold.IsSmoothForm (𝓡 3) (compForm (fun _ : M => ofMatrixImaginary) 0 ζ.1) :=
    Manifold.IsSmoothForm.clm_comp contMDiff_const ζ.2.1
  have hPj : ∀ {k : ℕ} (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] imaginaryPart),
      compForm (fun _ : M => ofMatrixImaginary) k (compForm (fun _ : M => imaginaryToMatrix) k η) =
        η := fun η =>
    compForm_compForm (fun _ => Quaternion.ofMatrixImaginary_imaginaryToMatrix) η
  rw [← compForm_imaginaryToMatrix_ofMatrixImaginary ζ.2.2,
    covariantExtDeriv_compForm imaginaryToMatrix_adjointForm hs, ← h1] at hζ'
  have hv0 : v = 0 := eq_zero_of_pairOp_eq_zero g o adjointForm_mem_skewCoefficients hv
    (by rw [← hPj (pairEmbed g o imaginaryPart v).2, h3, hb0, map_zero]) hs
    (by rw [← hPj (twistedExtDeriv _ _), hζ', hPj])
  rw [hv0, map_zero] at h1
  exact Subtype.ext (Prod.ext (h1.symm.trans (map_zero _)) hb0)

omit [T2Space M] [CompactSpace M] in
/-- The imaginary quaternions of a closed form with values in the Lie algebra. -/
theorem twistedExtDeriv_ofMatrixImaginary_eq_zero {k : ℕ}
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hη : η ∈ lieAlgebraForms (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) k)
    (hdη : A.covariantExtDeriv η = 0) :
    Manifold.IsSmoothForm (𝓡 3) (compForm (fun _ : M => ofMatrixImaginary) k η) ∧
      twistedExtDeriv (adjointForm A) (compForm (fun _ : M => ofMatrixImaginary) k η) = 0 := by
  have hs : Manifold.IsSmoothForm (𝓡 3) (compForm (fun _ : M => ofMatrixImaginary) k η) :=
    Manifold.IsSmoothForm.clm_comp contMDiff_const hη.1
  refine ⟨hs, ?_⟩
  rw [← compForm_compForm (P := fun _ : M => ofMatrixImaginary)
      (fun _ => Quaternion.ofMatrixImaginary_imaginaryToMatrix) (twistedExtDeriv _ _),
    ← covariantExtDeriv_compForm imaginaryToMatrix_adjointForm hs,
    compForm_imaginaryToMatrix_ofMatrixImaginary hη.2, hdη, map_zero]

variable (g o) in
/-- A parallel function and the class of a closed one-form come from a pair in the kernel. -/
theorem exists_mem_eigenspace_oddSignatureOperator_zero (hA : A.IsFlat)
    {f : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hf : f ∈ lieAlgebraForms (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) 0)
    (hdf : A.covariantExtDeriv f = 0)
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hη : η ∈ lieAlgebraForms (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) 1)
    (hdη : A.covariantExtDeriv η = 0) :
    ∃ y ∈ SpectralFlow.eigenspace (IsSpectralFlow.oddSignatureOperator A g o) 0,
      Manifold.hodgeStar g o 0 y.2 = f ∧
      ∃ ζ ∈ lieAlgebraForms (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) 0,
        A.covariantExtDeriv ζ = η - y.1 := by
  have hΦ := adjointForm_mem_skewCoefficients (A := A)
  obtain ⟨hηs, hη0⟩ := twistedExtDeriv_ofMatrixImaginary_eq_zero hη hdη
  obtain ⟨hfs, hf0⟩ := twistedExtDeriv_ofMatrixImaginary_eq_zero hf hdf
  obtain ⟨v, hv, hv2, φ, hφ, hsum⟩ := exists_pairOp_eq_zero_add_twistedExtDeriv g o hΦ
    (fun h h' => twistedExtDeriv_twice_of_isFlat hA Quaternion.ofMatrixImaginary_imaginaryToMatrix
      imaginaryToMatrix_adjointForm h h') hηs hη0
  obtain ⟨w, hw, hwe⟩ := exists_pairOp_eq_zero_of_parallel g o hΦ.1 hfs hf0
  have h1 : (pairEmbed g o imaginaryPart (v + w)).1 = (pairEmbed g o imaginaryPart v).1 := by
    rw [map_add, Prod.fst_add, hwe, add_zero]
  have h2 : (pairEmbed g o imaginaryPart (v + w)).2 =
      Manifold.hodgeStar g o 3 (compForm (fun _ : M => ofMatrixImaginary) 0 f) := by
    rw [map_add, Prod.snd_add, hwe, hv2, zero_add]
  refine ⟨(compForm (fun _ : M => imaginaryToMatrix) 1 (pairEmbed g o imaginaryPart (v + w)).1,
    compForm (fun _ : M => imaginaryToMatrix) 3 (pairEmbed g o imaginaryPart (v + w)).2),
    mem_eigenspace_oddSignatureOperator_zero_iff.2
    ⟨v + w, by rw [map_add, hv, hw, add_zero], rfl, rfl⟩, ?_,
    compForm (fun _ : M => imaginaryToMatrix) 0 φ, ?_, ?_⟩
  · rw [h2, hodgeStar_compForm,
      Manifold.hodgeStar_hodgeStar_function g o finrank_euclideanSpace_fin,
      compForm_imaginaryToMatrix_ofMatrixImaginary hf.2]
  · exact ⟨Manifold.IsSmoothForm.clm_comp contMDiff_const hφ,
      fun x u => Quaternion.range_imaginaryToMatrix.le ⟨φ x u, rfl⟩⟩
  · rw [covariantExtDeriv_compForm imaginaryToMatrix_adjointForm hφ, h1, eq_sub_iff_add_eq',
      ← map_add, ← hsum, compForm_imaginaryToMatrix_ofMatrixImaginary hη.2]

/-- The classes of the pairs in the kernel of the operator of a flat connection are arbitrary. -/
theorem kernelClasses_surjective (hA : A.IsFlat) : Function.Surjective (kernelClasses g o hA) := by
  rintro ⟨q₀, q₁⟩
  obtain ⟨⟨f, hdf⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
  obtain ⟨⟨η, hdη⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
  obtain ⟨y, hy, hyf, ζ, hζ, hζy⟩ :=
    exists_mem_eigenspace_oddSignatureOperator_zero g o hA f.2 hdf η.2 hdη
  refine ⟨⟨y, hy⟩, Prod.ext ?_ (Eq.symm ?_)⟩
  · exact (Submodule.Quotient.eq _).2 ((Submodule.mem_bot ℝ).2 (sub_eq_zero.2 hyf))
  · exact (Submodule.Quotient.eq _).2 ⟨⟨ζ, hζ⟩, hζy⟩

variable (g o A) in
/-- The kernel of the operator of a connection has finite dimension. -/
theorem finiteDimensional_eigenspace_oddSignatureOperator_zero :
    FiniteDimensional ℝ
      (SpectralFlow.eigenspace (IsSpectralFlow.oddSignatureOperator A g o) 0) := by
  have hΦ := adjointForm_mem_skewCoefficients (A := A)
  have hker : FiniteDimensional ℝ (LinearMap.ker (pairOp g o (adjointForm A))) := by
    let _ := (pairCharts g o imaginaryPart).normedAddCommGroup volume
    let _ := (pairCharts g o imaginaryPart).innerProductSpace volume
    exact (isDirac_pairOp hΦ).finiteDimensional_ker
  rw [eigenspace_oddSignatureOperator_eq_map A imaginaryToMatrix ofMatrixImaginary
    Quaternion.ofMatrixImaginary_imaginaryToMatrix Quaternion.range_imaginaryToMatrix
    imaginaryToMatrix_adjointForm, eigenspace_twistedSignature_eq_map hΦ.1,
    SpectralFlow.eigenspace_toPMap, End.eigenspace_zero]
  infer_instance

/-- **The kernel at a flat connection is its cohomology in degrees zero and one.** For every metric
the multiplicity of the eigenvalue zero of the odd signature operator is `h⁰_A + h¹_A`. -/
theorem eigenCount_oddSignatureOperator_zero_of_isFlat (hA : A.IsFlat) :
    SpectralFlow.eigenCount (IsSpectralFlow.oddSignatureOperator A g o) {0} =
      finrank ℝ (A.twistedCohomology 0) + finrank ℝ (A.twistedCohomology 1) := by
  have := finiteDimensional_eigenspace_oddSignatureOperator_zero g o A
  let e := LinearEquiv.ofBijective (kernelClasses g o hA)
    ⟨kernelClasses_injective hA, kernelClasses_surjective hA⟩
  have : FiniteDimensional ℝ (A.twistedCohomology 0 × A.twistedCohomology 1) :=
    e.finiteDimensional
  have : FiniteDimensional ℝ (A.twistedCohomology 0) :=
    FiniteDimensional.of_surjective (LinearMap.fst ℝ _ (A.twistedCohomology 1)) Prod.fst_surjective
  have : FiniteDimensional ℝ (A.twistedCohomology 1) :=
    FiniteDimensional.of_surjective (LinearMap.snd ℝ (A.twistedCohomology 0) _) Prod.snd_surjective
  rw [SpectralFlow.eigenCount, SpectralFlow.spectralSubspace, iSup_singleton, e.finrank_eq,
    finrank_prod]

/-- The kernels of the operators of a flat connection have the same dimension for all metrics. -/
theorem hasConstantKernel_adjointForm (hA : A.IsFlat) : HasConstantKernel o (adjointForm A) :=
  fun gA gB => by
    rw [← eigenCount_oddSignatureOperator_zero_eq, ← eigenCount_oddSignatureOperator_zero_eq,
      eigenCount_oddSignatureOperator_zero_of_isFlat hA,
      eigenCount_oddSignatureOperator_zero_of_isFlat hA]

/-- **The spectral flow of a flat connection does not depend on the metric.** -/
theorem IsSpectralFlow.eq_of_isFlat {gA gB : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞
      (EuclideanSpace ℝ (Fin 3)) (fun x : M => TangentSpace (𝓡 3) x)} (hA : A.IsFlat) {i j : ZMod 8}
    (hi : IsSpectralFlow gA o A i) (hj : IsSpectralFlow gB o A j) : i = j :=
  hi.eq_of_hasConstantKernel (hasConstantKernel_adjointForm (isFlat_zero_smul A))
    (hasConstantKernel_adjointForm hA) hj

/-- **The kernel at the trivial connection** has the dimension `3 (1 + b¹(M))`. -/
theorem eigenCount_oddSignatureOperator_trivial {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) (o : Manifold.Orientation (𝓡 3) M) :
    SpectralFlow.eigenCount (IsSpectralFlow.oddSignatureOperator
      (Connection.trivial (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) g o) {0} =
        3 * (1 + (AlgebraicTopology.bettiNumber 1 M).toNat) := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  rw [eigenCount_oddSignatureOperator_zero_of_isFlat Connection.trivial_isFlat,
    finrank_twistedCohomology_trivial, finrank_twistedCohomology_trivial,
    Manifold.DeRhamPeriods.finrank_deRhamCohomology,
    Manifold.DeRhamPeriods.finrank_deRhamCohomology,
    AlgebraicTopology.bettiNumber_zero_of_pathConnectedSpace,
    span_lieAlgebra_specialUnitaryGroup_two, SU2Rep.finrank_su2, map_one]
  ring

end Gauge

end
