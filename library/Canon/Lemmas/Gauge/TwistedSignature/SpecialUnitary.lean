/-
The spectral flow modulo four of an SU(2) connection and gauge transformations.
-/
import Canon.Lemmas.Gauge.QuaternionMatrixInverse
import Canon.Lemmas.Gauge.TwistedSignature.Quaternion
import Canon.Lemmas.Gauge.ClassicalGroupTopology
import Canon.Lemmas.SpectralFlow.DirectSum

/-!
# The spectral flow modulo four does not see the gauge

With values in the quaternions the operator of an `SU(2)` connection is the sum of its operator on
imaginary quaternions and a constant scalar operator, so both have the same flow along the path
from the trivial connection. Gauge transformations keep the former flow modulo four, hence the
class of the connection modulo eight is kept modulo four.

## Main results

* `Gauge.isSegmentFlow_quaternionForm`: the flow of a connection as a quaternionic flow.
* `Gauge.IsSpectralFlow.castHom_eq_of_gaugeEquivalent`: invariance modulo four.
-/

open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Quaternion

/-- The real part, as a continuous linear map. -/
def realPartCLM : ℍ[ℝ] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => q.re
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The matrix of the imaginary part, as a continuous linear map. -/
def imaginaryMatrixCLM : ℍ[ℝ] →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  toMatrixCLM - realPartCLM.smulRight (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- The matrix of the imaginary part of a quaternion. -/
theorem imaginaryMatrixCLM_apply (q : ℍ[ℝ]) : imaginaryMatrixCLM q = toMatrix q - q.re • 1 :=
  rfl

/-- Every matrix of the Lie algebra of `SU(2)` is that of an imaginary quaternion. -/
theorem exists_toMatrix_eq_of_mem_span_lieAlgebra {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ Submodule.span ℝ (Gauge.lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ))) :
    ∃ q : ℍ[ℝ], q.re = 0 ∧ toMatrix q = X := by
  rw [Gauge.span_lieAlgebra_specialUnitaryGroup_two, SU2Rep.mem_su2_iff_exists] at hX
  obtain ⟨a, b, c, rfl⟩ := hX
  exact ⟨⟨0, a, b, c⟩, rfl, toMatrix_eq_su2Mat rfl⟩

end Quaternion

namespace Gauge

open Quaternion (ofMatrixCLM realPartCLM imaginaryMatrixCLM)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The one-form with quaternion values of an `SU(2)` connection. -/
def quaternionForm (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℍ[ℝ] :=
  compForm (fun _ : M => ofMatrixCLM) 1 A.toFun

variable {A A' : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}

/-- The matrices of the quaternion form are the values of the connection. -/
theorem toMatrix_quaternionForm (x : M) (v : Fin 1 → TangentSpace I x) :
    Quaternion.toMatrix (quaternionForm A x v) = A x v := by
  obtain ⟨q, -, hq⟩ := Quaternion.exists_toMatrix_eq_of_mem_span_lieAlgebra
    (Submodule.subset_span (A.mem_lieAlgebra' x v))
  change Quaternion.toMatrix (ofMatrixCLM (A x v)) = A x v
  rw [← hq, Quaternion.ofMatrixCLM_toMatrix]

/-- The quaternion form of a connection is imaginary. -/
theorem quaternionForm_mem_imaginaryForms : quaternionForm A ∈ imaginaryForms I M :=
  ⟨Manifold.IsSmoothForm.clm_comp contMDiff_const A.smooth', fun x v => by
    obtain ⟨q, h0, hq⟩ := Quaternion.exists_toMatrix_eq_of_mem_span_lieAlgebra
      (Submodule.subset_span (A.mem_lieAlgebra' x v))
    change (ofMatrixCLM (A x v)).re = 0
    rw [← hq, Quaternion.ofMatrixCLM_toMatrix, h0]⟩

/-- A gauge transformation of a connection gauge transforms the quaternion form. -/
theorem exists_isGaugeTransform_quaternionForm
    (γ : GaugeTransformation I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (hγ : γ.Carries A A') :
    ∃ u w : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u ∧ ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w ∧
      (∀ x, u x * w x = 1) ∧ (∀ x, w x * u x = 1) ∧
      IsGaugeTransform u w (quaternionForm A) (quaternionForm A') := by
  have hc := γ.conjugates (fun a ha => isUnit_and_inverse_mem_specialUnitaryGroup ha) hγ
  obtain ⟨u, hu⟩ : ∃ u : M → ℍ[ℝ], u = ofMatrixCLM ∘ fun x => Ring.inverse (γ x) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : M → ℍ[ℝ], w = ofMatrixCLM ∘ γ.toFun := ⟨_, rfl⟩
  have hut : ∀ x, Quaternion.toMatrix (u x) = Ring.inverse (γ x) := fun x => by
    obtain ⟨q, -, hq⟩ := exists_toMatrix_eq_of_mem_specialUnitaryGroup (γ.inverse_mem' x)
    rw [hu, Function.comp_apply, ← hq, Quaternion.ofMatrixCLM_toMatrix]
  have hwt : ∀ x, Quaternion.toMatrix (w x) = γ x := fun x => by
    obtain ⟨q, -, hq⟩ := exists_toMatrix_eq_of_mem_specialUnitaryGroup (γ.mem' x)
    rw [hw, Function.comp_apply, ← hq, Quaternion.ofMatrixCLM_toMatrix]
  have hws : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w := hw ▸ ofMatrixCLM.contMDiff.comp γ.smooth'
  refine ⟨u, w, hu ▸ ofMatrixCLM.contMDiff.comp hc.contMDiff_left, hws,
    fun x => Quaternion.toMatrix_injective ?_, fun x => Quaternion.toMatrix_injective ?_,
    fun x v => Quaternion.toMatrix_injective ?_⟩
  · rw [map_mul, map_one, hut, hwt]
    exact hc.mul_eq_one x
  · rw [map_mul, map_one, hut, hwt]
    exact hc.mul_eq_one' x
  · have hwx : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) w x := (hws x).mdifferentiableAt (by simp)
    have hd := (Quaternion.toMatrixCLM.hasMFDerivAt (x := w x)).comp x hwx.hasMFDerivAt
    have he : (Quaternion.toMatrixCLM ∘ w : M → _) = γ.toFun := funext hwt
    rw [he] at hd
    rw [map_add, map_mul, map_mul, map_mul, toMatrix_quaternionForm, toMatrix_quaternionForm,
      hut, hwt, hγ x v, hd.mfderiv]
    rfl

variable [FiniteDimensional ℝ E]
  {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {o : Manifold.Orientation I M}

/-- An eigenvector of the operator of a connection is one of the operator twisted by its
commutator with values in the Lie algebra. -/
theorem mem_eigenspace_oddSignatureOperator_iff {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {G : Submonoid 𝔸} {A : Connection I M G}
    {q : ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] 𝔸)} {μ : ℝ} :
    q ∈ SpectralFlow.eigenspace (IsSpectralFlow.oddSignatureOperator A g o) μ ↔
      q ∈ SpectralFlow.eigenspace
          (twistedSignature (fun x => (commutator 𝔸).compContinuousAlternatingMap (A x)) g o) μ ∧
        q ∈ (IsSpectralFlow.oddSignatureOperator A g o).domain := by
  simp only [SpectralFlow.mem_eigenspace]
  constructor
  · rintro ⟨hq, h⟩
    refine ⟨⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, hq.2.1.1, hq.2.2.1⟩, ?_⟩, hq⟩
    refine Eq.trans ?_ h
    change (Manifold.hodgeStar g o 1 _ - _, _) = (Manifold.hodgeStar g o 1 _ - _, _)
    rw [twistedExtDeriv_commutator, twistedExtDeriv_commutator, twistedExtDeriv_commutator]
  · rintro ⟨⟨_, h⟩, hq⟩
    refine ⟨hq, Eq.trans ?_ h⟩
    change (Manifold.hodgeStar g o 1 _ - _, _) = (Manifold.hodgeStar g o 1 _ - _, _)
    rw [twistedExtDeriv_commutator, twistedExtDeriv_commutator, twistedExtDeriv_commutator]

/-- The splitting of pairs of forms with quaternion values into their parts with values in
matrices and in reals. -/
def splitPairs : (((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℍ[ℝ]) ×
      ((x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℍ[ℝ])) →ₗ[ℝ]
    (((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ×
        ((x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) ×
      (((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) ×
        ((x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ)) :=
  ((compForm (fun _ : M => imaginaryMatrixCLM) 1).prodMap
      (compForm (fun _ : M => imaginaryMatrixCLM) 3)).prod
    ((compForm (fun _ : M => realPartCLM) 1).prodMap (compForm (fun _ : M => realPartCLM) 3))

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- The splitting is injective. -/
theorem injective_splitPairs : Function.Injective (splitPairs (I := I) (M := M)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  have key : ∀ {k : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℍ[ℝ]},
      compForm (fun _ : M => imaginaryMatrixCLM) k η = 0 →
        compForm (fun _ : M => realPartCLM) k η = 0 → η = 0 := fun {k η} h1 h2 => by
    funext x
    ext1 v
    have e1 := DFunLike.congr_fun (congrFun h1 x) v
    have e2 : (η x v).re = 0 := DFunLike.congr_fun (congrFun h2 x) v
    rw [compForm_apply, Quaternion.imaginaryMatrixCLM_apply, e2, zero_smul, sub_zero] at e1
    exact Quaternion.toMatrix_injective (e1.trans (map_zero Quaternion.toMatrix).symm)
  have h : splitPairs q = 0 := hq
  exact Prod.ext (key (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.2.1) h))
    (key (congrArg (fun p => p.1.2) h) (congrArg (fun p => p.2.2) h))

omit [FiniteDimensional ℝ E] in
/-- The bracket with the connection in quaternions. -/
theorem commutator_imaginaryMatrixCLM (x : M) (v : TangentSpace I x) (q : ℍ[ℝ]) :
    commutator (Matrix (Fin 2) (Fin 2) ℂ) (A x ![v]) (imaginaryMatrixCLM q) =
        imaginaryMatrixCLM (pairForm (quaternionForm A) (quaternionForm A) x ![v] q) ∧
      realPartCLM (pairForm (quaternionForm A) (quaternionForm A) x ![v] q) = 0 := by
  have hre : (pairForm (quaternionForm A) (quaternionForm A) x ![v] q).re = 0 := by
    rw [pairForm_apply, Quaternion.re_sub, Quaternion.re_mul, Quaternion.re_mul]
    ring
  refine ⟨?_, hre⟩
  rw [commutator_apply_apply, Quaternion.imaginaryMatrixCLM_apply,
    Quaternion.imaginaryMatrixCLM_apply, hre, zero_smul, sub_zero, pairForm_apply, map_sub,
    map_mul, map_mul, toMatrix_quaternionForm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul]
  abel

/-- Eigenvectors with quaternion values are the pairs of eigenvectors of the two parts. -/
theorem eigenspace_directSum_oddSignatureOperator_eq_map (μ : ℝ) :
    SpectralFlow.eigenspace
        (SpectralFlow.directSum (IsSpectralFlow.oddSignatureOperator A g o)
          (twistedSignature (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (ℝ →L[ℝ] ℝ)) g o)) μ =
      (SpectralFlow.eigenspace
        (twistedSignature (pairForm (quaternionForm A) (quaternionForm A)) g o) μ).map
        splitPairs := by
  set Φ := pairForm (quaternionForm A) (quaternionForm A) with hΦ
  have hI : ∀ (x : M) (v : TangentSpace I x) (q : ℍ[ℝ]),
      (commutator (Matrix (Fin 2) (Fin 2) ℂ)).compContinuousAlternatingMap (A x) ![v]
          (imaginaryMatrixCLM q) +
        (show ℍ[ℝ] →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ from
          mfderiv I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
            (fun _ : M => imaginaryMatrixCLM) x v) q =
        imaginaryMatrixCLM (Φ x ![v] q) := fun x v q => by
    rw [mfderiv_const]
    exact (add_zero _).trans (commutator_imaginaryMatrixCLM x v q).1
  have hR : ∀ (x : M) (v : TangentSpace I x) (q : ℍ[ℝ]),
      (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (ℝ →L[ℝ] ℝ)) x ![v] (realPartCLM q) +
        (show ℍ[ℝ] →L[ℝ] ℝ from
          mfderiv I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℝ) (fun _ : M => realPartCLM) x v) q =
        realPartCLM (Φ x ![v] q) := fun x v q => by
    rw [mfderiv_const]
    exact (add_zero _).trans (commutator_imaginaryMatrixCLM x v q).2.symm
  ext ⟨y, z⟩
  rw [SpectralFlow.mem_eigenspace_directSum, mem_eigenspace_oddSignatureOperator_iff,
    Submodule.mem_map]
  constructor
  · rintro ⟨⟨hy, hyd⟩, hz⟩
    obtain ⟨hy, ey⟩ := SpectralFlow.mem_eigenspace.mp hy
    obtain ⟨hz, ez⟩ := SpectralFlow.mem_eigenspace.mp hz
    let one' : ℝ →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℍ[ℝ])
    obtain ⟨q, hq⟩ : ∃ q, q = (compForm (I := I) (fun _ : M => ofMatrixCLM) 1).prodMap
          (compForm (fun _ : M => ofMatrixCLM) 3) y +
        (compForm (I := I) (fun _ : M => one') 1).prodMap (compForm (fun _ : M => one') 3) z :=
      ⟨_, rfl⟩
    have hqd : q ∈ twistedPairs g o ℍ[ℝ] := hq ▸ add_mem
      (prodMap_compForm_mem_twistedPairs contMDiff_const hy)
      (prodMap_compForm_mem_twistedPairs contMDiff_const hz)
    have key : ∀ {k : ℕ}
        (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
        (ζ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ),
        η ∈ lieAlgebraForms I M (Matrix.specialUnitaryGroup (Fin 2) ℂ) k →
        compForm (fun _ : M => imaginaryMatrixCLM) k (compForm (fun _ : M => ofMatrixCLM) k η +
            compForm (fun _ : M => one') k ζ) = η ∧
          compForm (fun _ : M => realPartCLM) k (compForm (fun _ : M => ofMatrixCLM) k η +
            compForm (fun _ : M => one') k ζ) = ζ := fun {k} η ζ hη => by
      have h : ∀ x v, imaginaryMatrixCLM (ofMatrixCLM (η x v) + ζ x v • (1 : ℍ[ℝ])) = η x v ∧
          realPartCLM (ofMatrixCLM (η x v) + ζ x v • (1 : ℍ[ℝ])) = ζ x v := fun x v => by
        obtain ⟨p, hp0, hp⟩ :=
          Quaternion.exists_toMatrix_eq_of_mem_span_lieAlgebra (hη.2 x v)
        have hre : (p + ζ x v • (1 : ℍ[ℝ])).re = ζ x v := by simp [hp0]
        rw [← hp, Quaternion.ofMatrixCLM_toMatrix]
        refine ⟨?_, hre⟩
        rw [Quaternion.imaginaryMatrixCLM_apply, hre, map_add, map_smul, map_one,
          add_sub_cancel_right]
      exact ⟨funext fun x => by ext1 v; exact (h x v).1,
        funext fun x => by ext1 v; exact (h x v).2⟩
    have hsplit : splitPairs q = (y, z) := by
      rw [hq]
      exact Prod.ext (Prod.ext (key y.1 z.1 hyd.1.1).1 (key y.2 z.2 hyd.1.2).1)
        (Prod.ext (key y.1 z.1 hyd.1.1).2 (key y.2 z.2 hyd.1.2).2)
    refine ⟨q, SpectralFlow.mem_eigenspace.mpr ⟨hqd, injective_splitPairs ?_⟩, hsplit⟩
    rw [map_smul, hsplit]
    refine Prod.ext ?_ ?_
    · refine (twistedSignature_compForm (g := g) (o := o) contMDiff_const hI
        ⟨q, hqd⟩).symm.trans ?_
      refine Eq.trans (congrArg _ (Subtype.ext ?_)) ey
      exact congrArg Prod.fst hsplit
    · refine (twistedSignature_compForm (g := g) (o := o) contMDiff_const hR
        ⟨q, hqd⟩).symm.trans ?_
      refine Eq.trans (congrArg _ (Subtype.ext ?_)) ez
      exact congrArg Prod.snd hsplit
  · rintro ⟨q, hq, h⟩
    obtain ⟨hqd, e⟩ := SpectralFlow.mem_eigenspace.mp hq
    obtain ⟨rfl, rfl⟩ : (splitPairs q).1 = y ∧ (splitPairs q).2 = z :=
      ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    have hlie : ∀ {k : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℍ[ℝ]},
        Manifold.IsSmoothForm I η → compForm (fun _ : M => imaginaryMatrixCLM) k η ∈
          lieAlgebraForms I M (Matrix.specialUnitaryGroup (Fin 2) ℂ) k := fun {k η} hη =>
      ⟨Manifold.IsSmoothForm.clm_comp contMDiff_const hη, fun x v => Submodule.subset_span (by
        change imaginaryMatrixCLM (η x v) ∈ _
        rw [Quaternion.imaginaryMatrixCLM_apply,
          show Quaternion.toMatrix (η x v) - (η x v).re • 1 =
            Quaternion.toMatrix (η x v - (η x v).re • 1) by rw [map_sub, map_smul, map_one]]
        exact Quaternion.toMatrix_mem_lieAlgebra (by simp))⟩
    refine ⟨⟨SpectralFlow.mem_eigenspace.mpr
      ⟨prodMap_compForm_mem_twistedPairs contMDiff_const hqd, ?_⟩,
      ⟨hlie hqd.1.1, hlie hqd.1.2⟩, ?_, ?_⟩, SpectralFlow.mem_eigenspace.mpr
      ⟨prodMap_compForm_mem_twistedPairs contMDiff_const hqd, ?_⟩⟩
    · exact (twistedSignature_compForm (g := g) (o := o) contMDiff_const hI ⟨q, hqd⟩).trans
        ((congrArg _ e).trans (map_smul _ μ q))
    · change Manifold.hodgeStar g o 2 (compForm (fun _ : M => imaginaryMatrixCLM) 1 q.1) ∈
        lieAlgebraForms I M _ 2
      rw [hodgeStar_compForm]
      exact hlie hqd.2.1
    · change Manifold.hodgeStar g o 0 (compForm (fun _ : M => imaginaryMatrixCLM) 3 q.2) ∈
        lieAlgebraForms I M _ 0
      rw [hodgeStar_compForm]
      exact hlie hqd.2.2
    · exact (twistedSignature_compForm (g := g) (o := o) contMDiff_const hR ⟨q, hqd⟩).trans
        ((congrArg _ e).trans (map_smul _ μ q))

variable {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [NormedAddCommGroup S']
  [InnerProductSpace ℝ S']

omit [FiniteDimensional ℝ E] in
/-- The point of the segment from zero to the coefficient of a connection is the coefficient of a
multiple of the connection. -/
theorem segment_quaternionForm (t : ℝ) :
    (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (ℍ[ℝ] →L[ℝ] ℍ[ℝ])) +
        t • (pairForm (quaternionForm A) (quaternionForm A) - 0) =
      pairForm (quaternionForm (t • A)) (quaternionForm (t • A)) := by
  rw [zero_add, sub_zero]
  funext x
  ext1 v
  refine ContinuousLinearMap.ext fun q => ?_
  change t • (quaternionForm A x v * q - q * quaternionForm A x v) =
    ofMatrixCLM (t • A x v) * q - q * ofMatrixCLM (t • A x v)
  rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  rfl

/-- The flow of quaternionic coefficients from zero to a connection is that of the operators of
the connection with a constant scalar operator added. -/
theorem IsSegmentFlow.directSum_oddSignatureOperator {n : ℤ}
    (h : IsSegmentFlow g o 0 (pairForm (quaternionForm A) (quaternionForm A)) n) :
    SpectralFlow.IsSpectralFlow (fun t : ℝ => SpectralFlow.directSum
      (IsSpectralFlow.oddSignatureOperator (t • A) g o) (twistedSignature
        (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (ℝ →L[ℝ] ℝ)) g o)) 0 1 n := by
  obtain ⟨k, t, a, h0, hk, hgap, hsum⟩ := h.isPartitionCount
  have heig : ∀ (s μ : ℝ), SpectralFlow.eigenspace (SpectralFlow.directSum
      (IsSpectralFlow.oddSignatureOperator (s • A) g o) (twistedSignature
        (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (ℝ →L[ℝ] ℝ)) g o)) μ =
      (SpectralFlow.eigenspace (twistedSignature
        (0 + s • (pairForm (quaternionForm A) (quaternionForm A) - 0)) g o) μ).map splitPairs :=
    fun s μ => by
      rw [segment_quaternionForm]
      exact eigenspace_directSum_oddSignatureOperator_eq_map μ
  refine SpectralFlow.IsPartitionCount.isSpectralFlow ⟨k, t, a, h0, hk, fun i hi =>
    ⟨(hgap i hi).1, (hgap i hi).2.of_eigenspace_eq_map splitPairs injective_splitPairs
      fun s _ μ _ => heig s μ⟩, ?_⟩
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SpectralFlow.eigenCount_eq_of_forall_eigenspace splitPairs injective_splitPairs
      fun μ _ => heig (t (i + 1)) μ,
    SpectralFlow.eigenCount_eq_of_forall_eigenspace splitPairs injective_splitPairs
      fun μ _ => heig (t i) μ]

/-- The flow of a connection is the flow of quaternionic coefficients from zero to it. -/
theorem isSegmentFlow_quaternionForm (R : RegularRealisation ℍ[ℝ] g o S)
    (R₁ : RegularRealisation ℝ g o S') {n : ℤ}
    (h : SpectralFlow.IsSpectralFlow
      (fun t : ℝ => IsSpectralFlow.oddSignatureOperator (t • A) g o) 0 1 n) :
    IsSegmentFlow g o 0 (pairForm (quaternionForm A) (quaternionForm A)) n := by
  obtain ⟨m, hm⟩ := R.exists_segmentFlow (zero_mem _)
    (pairForm_mem_skewCoefficients quaternionForm_mem_imaginaryForms
      (quaternionForm_mem_imaginaryForms (A := A)))
  obtain ⟨m₁, hm₁⟩ := R₁.exists_segmentFlow (zero_mem _) (zero_mem _)
  have h₀ : SpectralFlow.IsSpectralFlow (fun _ : ℝ => twistedSignature
      (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (ℝ →L[ℝ] ℝ)) g o) 0 1 m₁ :=
    RegularRealisation.isSpectralFlow_congr (fun t _ => by simp) hm₁
  have h₁ := h.directSum h₀
  rw [h₀.eq_zero_of_constant, add_zero] at h₁
  have := hm.directSum_oddSignatureOperator
  rwa [this.unique h₁] at hm

/-- **Gauge invariance modulo four.** Given regular realisations of the twisted operators with
quaternion and with real values, gauge equivalent `SU(2)` connections have classes of spectral
flow that agree modulo four. -/
theorem IsSpectralFlow.castHom_eq_of_gaugeEquivalent (R : RegularRealisation ℍ[ℝ] g o S)
    (R₁ : RegularRealisation ℝ g o S') (h : GaugeEquivalent A A') {i i' : ZMod 8}
    (hi : IsSpectralFlow g o A i) (hi' : IsSpectralFlow g o A' i') :
    ZMod.castHom (show 4 ∣ 8 by norm_num) (ZMod 4) i' =
      ZMod.castHom (show 4 ∣ 8 by norm_num) (ZMod 4) i := by
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨n, hn, rfl⟩ := hi
  obtain ⟨n', hn', rfl⟩ := hi'
  obtain ⟨u, w, hu, hw, huw, hwu, hc⟩ := exists_isGaugeTransform_quaternionForm γ hγ
  have hd : (4 : ℤ) ∣ n' - n := four_dvd_segmentFlow_sub R hu hw huw hwu
    quaternionForm_mem_imaginaryForms quaternionForm_mem_imaginaryForms hc
    (isSegmentFlow_quaternionForm R R₁ hn) (isSegmentFlow_quaternionForm R R₁ hn')
  rw [γ.eigenCount_oddSignatureOperator
    (fun a ha => isUnit_and_inverse_mem_specialUnitaryGroup ha) hγ g o {0}, map_intCast,
    map_intCast]
  exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 4).mpr (by
    push_cast
    simpa using hd)).symm

end Gauge

end
