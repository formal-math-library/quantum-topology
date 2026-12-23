/-
The grading without a perturbation and the spectral flow of the odd signature operators.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Poincare.SignatureHessian
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallTrivial
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.Shift
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ShiftedBridge
import Canon.Lemmas.InstantonFloer.Closed.ZeroPerturbation
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.SpectralFlow.Negation

/-!
# The grading from the spectral flow of a connection

In a frame that is orthonormal for `g` and positive for `o` the extended Hessians are the odd
signature operators of `g` and `o`, and minus those of `g` and `-o`.  So without a perturbation the
grade of a connection is its class of spectral flow, up to the kernels at the two ends: there an
eigenvalue zero counts as negative for the grade.

## Main results

* `FarTopology.InstantonClosed.isSpectralFlow_iff_isGrade`: the grade in a frame of `o`.
* `FarTopology.InstantonClosed.isSpectralFlow_neg_iff_isGrade`: the orientation opposite to the
  frame.
* `FarTopology.InstantonClosed.eigenCount_shiftedHessian_trivial`: the kernel at the trivial
  connection of a homology sphere has dimension three.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- Real multiples of a connection in a frame. -/
theorem smul_gaugeConnection (e : OrientedFrame o) {A : Form M} (hA : IsConnection A) (t : ℝ) :
    t • gaugeConnection e hA = gaugeConnection e (hA.smul t) := by
  have key : ∀ (C D : Gauge.Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      (∀ x a, C x ![e.toFun a x] = D x ![e.toFun a x]) → C = D := fun ⟨c, _, _⟩ ⟨d, _, _⟩ h => by
    obtain rfl : c = d := funext fun x => oneForm_eq_of_frame (e := e) _ _ (h x)
    rfl
  refine key _ _ fun x a => ?_
  show t • gaugeConnection e hA x ![e.toFun a x] = _
  simp

omit [T2Space M] in
/-- The eigenvectors of the unperturbed operator. -/
theorem mem_eigenspace_shiftedHessian_zero_iff {e : OrientedFrame o} (P : PerturbationFamily e)
    {A : Form M} (hA : IsConnection A) (μ : ℝ) (u : Pair M) :
    u ∈ SpectralFlow.eigenspace (shiftedHessian P P.zero 0 A) μ ↔
      IsSmoothPair u ∧ extendedHessian e A u = μ • u := by
  have h : u ∈ SpectralFlow.eigenspace (shiftedHessian P P.zero 0 A) μ ↔
      ∃ v ∈ SpectralFlow.eigenspace ((extendedHessianEnd (e := e) hA).toPMap ⊤) μ,
        toPair v = u := by
    rw [← shiftedEnd_zero P hA, ← Submodule.mem_map]
    exact iff_of_eq (congrArg (u ∈ ·) (eigenspace_shiftedHessian P (0 : P.Element) 0 hA μ))
  rw [h]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [SpectralFlow.mem_eigenspace_toPMap_iff] at hv
    exact ⟨isSmoothPair_toPair v, by rw [← toPair_extendedHessianEnd hA, hv, map_smul]⟩
  · rintro ⟨hu, hu'⟩
    refine ⟨ofPair e u hu, SpectralFlow.mem_eigenspace_toPMap_iff.2 (toPair_injective ?_),
      toPair_ofPair u hu⟩
    rw [toPair_extendedHessianEnd, map_smul, toPair_ofPair, hu']

/-- **The kernel at the trivial connection** of a homology sphere consists of the constants, so it
has dimension three. -/
theorem eigenCount_shiftedHessian_trivial (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {e : OrientedFrame o} (P : PerturbationFamily e) :
    SpectralFlow.eigenCount (shiftedHessian P P.zero 0 0) {0} = 3 := by
  have : ConnectedSpace M := hM.2.2.2.2.1
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  set c : (Fin 3 → ℝ) →ₗ[ℝ] Pair M :=
    { toFun := fun v => (fun _ => ⟨0, v 0, v 1, v 2⟩, 0)
      map_add' := fun v w => Prod.ext
        (funext fun _ => QuaternionAlgebra.ext (add_zero 0).symm rfl rfl rfl) (add_zero 0).symm
      map_smul' := fun r v => Prod.ext
        (funext fun _ => QuaternionAlgebra.ext (smul_zero r).symm rfl rfl rfl) (smul_zero r).symm }
  have hc : Function.Injective c := fun v w h => by
    have h' := congrFun (congrArg Prod.fst h) x₀
    funext k
    fin_cases k
    · exact congrArg (fun q : ℍ[ℝ] => q.imI) h'
    · exact congrArg (fun q : ℍ[ℝ] => q.imJ) h'
    · exact congrArg (fun q : ℍ[ℝ] => q.imK) h'
  have hker : SpectralFlow.eigenspace (shiftedHessian P P.zero 0 0) 0 = LinearMap.range c := by
    ext u
    rw [mem_eigenspace_shiftedHessian_zero_iff P isConnection_trivial, zero_smul,
      LinearMap.mem_range]
    constructor
    · rintro ⟨hu, h⟩
      obtain ⟨hform, hpar⟩ := (hasOnlyTrivialReducible_zero P hM).2.1 u hu <| by
        have hg : P.gradientDeriv P.zero 0 u.2 = 0 := by
          funext a x
          simp [PerturbationFamily.gradientDeriv, P.gradient_zero_eq]
        rw [hessian, h, hg, zero_add]
        rfl
      have hd : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) u.1 x = 0 := fun x =>
        ContinuousLinearMap.coe_injective ((e.isFrame.toBasisAt (mem_univ x)).ext fun k => by
          have h1 := congrFun (congrFun hpar k) x
          simp only [covDeriv, Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_self,
            add_zero] at h1
          rw [e.isFrame.toBasisAt_coe]
          exact h1)
      refine ⟨![(u.1 x₀).imI, (u.1 x₀).imJ, (u.1 x₀).imK], Prod.ext (funext fun x => ?_) hform.symm⟩
      rw [Manifold.eq_of_mfderiv_eq_zero_of_isPreconnected isOpen_univ isPreconnected_univ
        (fun y _ => (hu.1 y).mdifferentiableAt (by simp)) (fun y _ => hd y) (mem_univ x)
        (mem_univ x₀)]
      exact QuaternionAlgebra.ext (hu.2.1 x₀).symm rfl rfl rfl
    · rintro ⟨v, rfl⟩
      have hconst : ∀ q : ℍ[ℝ], extendedHessian e 0 ((fun _ => q, 0) : Pair M) = 0 := fun q =>
        Prod.ext
          (funext fun x => by
            simp [extendedHessian, covAdjoint, Pi.zero_def, Ring.lie_def,
              FarTopology.InstantonClosed.deriv_const'])
          (funext fun a => funext fun x => by
            simp [extendedHessian, covDeriv, starCovCurl, Pi.zero_def, Ring.lie_def,
              FarTopology.InstantonClosed.deriv_const'])
      exact ⟨⟨contMDiff_const, fun _ => rfl, isConnection_trivial⟩, hconst _⟩
  rw [SpectralFlow.eigenCount, SpectralFlow.spectralSubspace, iSup_singleton, hker,
    LinearMap.finrank_range_of_inj hc, Module.finrank_fin_fun]

variable {e : OrientedFrame o}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- Reversing the orientation changes the sign of the eigenvalues of the odd signature operator. -/
theorem eigenspace_oddSignatureOperator_neg
    (C : Gauge.Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (μ : ℝ) :
    SpectralFlow.eigenspace (Gauge.IsSpectralFlow.oddSignatureOperator C g (-o)) μ =
      SpectralFlow.eigenspace (Gauge.IsSpectralFlow.oddSignatureOperator C g o) (-μ) := by
  have key : ∀ (o : Manifold.Orientation (𝓡 3) M) (μ : ℝ) {q},
      q ∈ SpectralFlow.eigenspace (Gauge.IsSpectralFlow.oddSignatureOperator C g (-o)) μ →
      q ∈ SpectralFlow.eigenspace (Gauge.IsSpectralFlow.oddSignatureOperator C g o) (-μ) := by
    intro o μ q hq
    obtain ⟨hdom, h⟩ := SpectralFlow.mem_eigenspace.1 hq
    obtain ⟨h13, h2, h0⟩ := id hdom
    have hstar {k : ℕ} (l : ℕ)
        (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :
        Manifold.hodgeStar g o l η = -Manifold.hodgeStar g (-o) l η :=
      hodgeStar_eq_neg_star_neg l η
    have h2' := (C.covariantExtDerivLinear 2).map_neg ⟨_, h2⟩
    have h0' := (C.covariantExtDerivLinear 0).map_neg ⟨_, h0⟩
    simp only [Gauge.Connection.covariantExtDerivLinear, LinearMap.coe_mk, AddHom.coe_mk] at h2' h0'
    refine SpectralFlow.mem_eigenspace.2 ⟨⟨h13, ?_, ?_⟩, ?_⟩
    · show Manifold.hodgeStar g o 2 q.1 ∈ _
      rw [hstar]
      exact neg_mem h2
    · show Manifold.hodgeStar g o 0 q.2 ∈ _
      rw [hstar]
      exact neg_mem h0
    · rw [neg_smul, ← h]
      show (Manifold.hodgeStar g o 1 (C.covariantExtDeriv q.1) -
          C.covariantExtDeriv (Manifold.hodgeStar g o 0 q.2),
        C.covariantExtDeriv (Manifold.hodgeStar g o 2 q.1)) =
        -(Manifold.hodgeStar g (-o) 1 (C.covariantExtDeriv q.1) -
          C.covariantExtDeriv (Manifold.hodgeStar g (-o) 0 q.2),
        C.covariantExtDeriv (Manifold.hodgeStar g (-o) 2 q.1))
      rw [hstar 1, hstar 0, hstar 2]
      refine Prod.ext ?_ h2'
      rw [show C.covariantExtDeriv (-Manifold.hodgeStar g (-o) 0 q.2) =
        -C.covariantExtDeriv (Manifold.hodgeStar g (-o) 0 q.2) from h0']
      exact (neg_sub' _ _).symm
  refine le_antisymm (fun q hq => key o μ hq) fun q hq => ?_
  have h := key (-o) (-μ) (q := q) (by rwa [Manifold.Orientation.neg_neg])
  rwa [neg_neg] at h

omit [T2Space M] in
/-- In a positive orthonormal frame the odd signature operator is the extended Hessian. -/
theorem eigenspace_oddSignatureOperator {e : OrientedFrame (-o)}
    (hg : ∀ x i j, g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0)
    (P : PerturbationFamily e) {A : Form M} (hA : IsConnection A) (μ : ℝ) :
    SpectralFlow.eigenspace
      (Gauge.IsSpectralFlow.oddSignatureOperator (gaugeConnection e hA) g (-o)) μ =
        (SpectralFlow.eigenspace (shiftedHessian P P.zero 0 A) μ).map (signatureForms g e) := by
  refine Submodule.ext fun q => ?_
  rw [eigenspace_oddSignatureOperator_neg, mem_eigenspace_oddSignatureOperator_iff hg, neg_neg,
    Submodule.mem_map]
  refine exists_congr fun u => ?_
  rw [mem_eigenspace_shiftedHessian_zero_iff P hA, and_assoc]

/-- **Without a perturbation the grade is the class of spectral flow** of the odd signature
operators plus the dimension of the kernel at the trivial connection, where an eigenvalue zero
counts as non-negative for that class. -/
theorem isSpectralFlow_iff_isGrade
    (hg : ∀ x i j, g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0)
    (P : PerturbationFamily e) {A : Form M} (hA : IsConnection A) (i : ZMod 8) :
    Gauge.IsSpectralFlow g o (gaugeConnection e hA) i ↔
      IsGrade P P.zero A (i + SpectralFlow.eigenCount (shiftedHessian P P.zero 0 0) {0}) := by
  obtain ⟨o, rfl⟩ : ∃ o' : Manifold.Orientation (𝓡 3) M, o = -o' :=
    ⟨-o, (Manifold.Orientation.neg_neg o).symm⟩
  have hB : IsPath 0 A fun t => t • A := by
    simpa using isPath_segment (M := M) isConnection_trivial hA
  obtain ⟨m, hm⟩ := exists_isSpectralFlow_shiftedHessian P P.zero 0 hB
  have hspace := fun {C : Form M} (hC : IsConnection C) (μ : ℝ) =>
    eigenspace_oddSignatureOperator hg P hC μ
  have hflow : SpectralFlow.IsSpectralFlow (fun t : ℝ =>
      Gauge.IsSpectralFlow.oddSignatureOperator (t • gaugeConnection e hA) g (-o)) 0 1 m :=
    hm.of_eigenspace_eq_map_injective (signatureForms g e) signatureForms_injective fun t μ => by
      rw [smul_gaugeConnection e hA]
      exact hspace (hA.smul t) μ
  have hcount : SpectralFlow.eigenCount (Gauge.IsSpectralFlow.oddSignatureOperator
      (gaugeConnection e hA) g (-o)) {0} =
      SpectralFlow.eigenCount (shiftedHessian P P.zero 0 A) {0} :=
    SpectralFlow.eigenCount_eq_of_forall_eigenspace (signatureForms g e)
      signatureForms_injective fun μ _ => hspace hA μ
  rw [isGrade_iff_of_isSpectralFlow P P.zero hB hm, add_left_inj]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [hk.unique hflow, hcount, Int.cast_sub, Int.cast_natCast]
  · rintro rfl
    exact ⟨m, hflow, by rw [hcount, Int.cast_sub, Int.cast_natCast]⟩

/-- **For the orientation opposite to the frame the grade is minus the class of spectral flow**,
less the dimension of the kernel at the connection. -/
theorem isSpectralFlow_neg_iff_isGrade
    (hg : ∀ x i j, g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0)
    (P : PerturbationFamily e) {A : Form M} (hA : IsConnection A) (i : ZMod 8) :
    Gauge.IsSpectralFlow g (-o) (gaugeConnection e hA) i ↔
      IsGrade P P.zero A (-i - SpectralFlow.eigenCount (shiftedHessian P P.zero 0 A) {0}) := by
  obtain ⟨o, rfl⟩ : ∃ o' : Manifold.Orientation (𝓡 3) M, o = -o' :=
    ⟨-o, (Manifold.Orientation.neg_neg o).symm⟩
  rw [Manifold.Orientation.neg_neg]
  have hB : IsPath 0 A fun t => t • A := by
    simpa using isPath_segment (M := M) isConnection_trivial hA
  obtain ⟨m, hm⟩ := exists_isSpectralFlow_shiftedHessian P P.zero 0 hB
  have hspace : ∀ {C : Form M} (hC : IsConnection C) (μ : ℝ),
      SpectralFlow.eigenspace (Gauge.IsSpectralFlow.oddSignatureOperator
        (gaugeConnection e hC) g o) μ =
      (SpectralFlow.eigenspace (-shiftedHessian P P.zero 0 C) μ).map (signatureForms g e) :=
    fun hC μ => by
      rw [SpectralFlow.eigenspace_neg, ← eigenspace_oddSignatureOperator hg P hC,
        eigenspace_oddSignatureOperator_neg, neg_neg]
  have hflow : SpectralFlow.IsSpectralFlow (fun t : ℝ =>
      Gauge.IsSpectralFlow.oddSignatureOperator (t • gaugeConnection e hA) g o) 0 1
      (-m + SpectralFlow.eigenCount (shiftedHessian P P.zero 0 A) {0} -
        SpectralFlow.eigenCount (shiftedHessian P P.zero 0 0) {0}) := by
    have h := hm.neg_family
    simp only [one_smul, zero_smul] at h
    refine h.of_eigenspace_eq_map_injective (signatureForms g e) signatureForms_injective
      fun t μ => ?_
    rw [smul_gaugeConnection e hA]
    exact hspace (hA.smul t) μ
  have hcount : SpectralFlow.eigenCount (Gauge.IsSpectralFlow.oddSignatureOperator
      (gaugeConnection e hA) g o) {0} =
      SpectralFlow.eigenCount (shiftedHessian P P.zero 0 A) {0} :=
    (SpectralFlow.eigenCount_eq_of_forall_eigenspace (signatureForms g e)
      signatureForms_injective fun μ _ => hspace hA μ).trans
      (SpectralFlow.eigenCount_neg_singleton_zero _)
  rw [isGrade_iff_of_isSpectralFlow P P.zero hB hm]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [hk.unique hflow, hcount]
    push_cast
    ring
  · intro h
    refine ⟨_, hflow, ?_⟩
    rw [hcount]
    push_cast
    linear_combination h

/-- At a non-degenerate irreducible connection the grade is minus the class of spectral flow for the
orientation opposite to the frame. -/
theorem isGrade_neg_of_isSpectralFlow [PreconnectedSpace M]
    (hg : ∀ x i j, g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0)
    (P : PerturbationFamily e) {A : Form M} (hA : IsConnection A) (hirr : IsIrreducible e A)
    (hnd : IsNondegenerate P P.zero A) {i : ZMod 8}
    (hi : Gauge.IsSpectralFlow g (-o) (gaugeConnection e hA) i) : IsGrade P P.zero A (-i) := by
  have h := (isSpectralFlow_neg_iff_isGrade hg P hA i).1 hi
  have hbot : SpectralFlow.eigenspace (shiftedHessian P P.zero 0 A) 0 = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
    obtain ⟨hs, h0⟩ := (mem_eigenspace_shiftedHessian_zero_iff P hA 0 u).1 hu
    have hg : P.gradientDeriv P.zero A u.2 = 0 := by
      funext a x
      simp [PerturbationFamily.gradientDeriv, P.gradient_zero_eq]
    exact eq_zero_of_isNondegenerate P P.zero hirr hnd hs
      (by rw [hessian, h0, hg, zero_smul]; exact add_zero _)
  rwa [SpectralFlow.eigenCount, SpectralFlow.spectralSubspace, iSup_singleton, hbot, finrank_bot,
    Nat.cast_zero, sub_zero] at h

end FarTopology.InstantonClosed

end
