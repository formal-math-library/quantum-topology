/-
The complex structure on fields of pairs and the complex linear end of the cylinder operator.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetNorm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EigenBasis
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EndGapExists
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SectionSubmodules
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HessianEnd

/-!
# The complex linear end

The complex structure of pairs acts on the fields as a skew map `J` with `J² = -1` which commutes
with the symbol of the extended Hessian.  So the complex linear part `(L - J L J) / 2` of the
Hessian is again a solvable operator, it differs from the extended Hessian of any connection by a
bounded term, and the operator `-(L - J L J) / 2 + J` is an end with a gap of weights around every
shift which is no eigenvalue.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.pairIEnd`: the complex structure on fields.
* `FarTopology.InstantonClosed.Cylinder.complexPart J T`: the part of `T` that commutes with `J`.

## Main results

* `FarTopology.InstantonClosed.Cylinder.deformedOperator_toPair`: the deformed operator on fields.
* `FarTopology.InstantonClosed.Cylinder.solvableOperator_complexPart_hessianEnd`: solvability.
* `FarTopology.InstantonClosed.Cylinder.exists_isEndGap_complexEnd`: the complex linear end.
* `FarTopology.InstantonClosed.Cylinder.exists_gap_eigenvalues`: gaps beside zero.
-/

open Set Filter Topology Module UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

section Algebra

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {J T T' : End ℝ S}

variable (J T) in
/-- The part of an operator that commutes with a complex structure. -/
def complexPart : End ℝ S := (1 / 2 : ℝ) • (T - J ∘ₗ T ∘ₗ J)

/-- The value of the complex linear part. -/
theorem complexPart_apply (u : S) :
    complexPart J T u = (1 / 2 : ℝ) • (T u - J (T (J u))) := rfl

/-- The complex linear part commutes with the complex structure. -/
theorem complexPart_comm (hJ : ∀ u, J (J u) = -u) (u : S) :
    complexPart J T (J u) = J (complexPart J T u) := by
  simp only [complexPart_apply, hJ, map_neg, map_smul, map_sub, sub_neg_eq_add]
  abel_nf

/-- The complex linear part of a sum. -/
theorem complexPart_add : complexPart J (T + T') = complexPart J T + complexPart J T' := by
  ext u
  simp only [complexPart_apply, LinearMap.add_apply, map_add]
  module

/-- The complex linear part of a symmetric operator is symmetric. -/
theorem isSymmetric_complexPart (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) (hT : T.IsSymmetric) :
    (complexPart J T).IsSymmetric := fun u v => by
  have h : ⟪J (T (J u)), v⟫ = ⟪u, J (T (J v))⟫ := by
    rw [hJ, hT, hJ, neg_neg]
  simp only [complexPart_apply, real_inner_smul_left, inner_smul_right, inner_sub_left,
    inner_sub_right, hT u v, h]

/-- A bounded operator extends to the completion. -/
theorem exists_extension {P : End ℝ S} {C : ℝ} (hP : ∀ u, ‖P u‖ ≤ C * ‖u‖) :
    ∃ L : Completion S →L[ℝ] Completion S, ∀ u : S, L u = (P u : Completion S) :=
  ⟨(P.mkContinuous C hP).completion, fun u => by simp⟩

omit [InnerProductSpace ℝ S] in
/-- Two bounded operators on the completion that agree on the space are equal. -/
theorem eq_of_forall_coe {G : Type*} [TopologicalSpace G] [T2Space G] {f g : Completion S → G}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ u : S, f u = g u) : f = g :=
  funext fun x => Completion.induction_on x (isClosed_eq hf hg) h

/-- The extension of a symmetric operator is symmetric. -/
theorem inner_extension {P : End ℝ S} {L : Completion S →L[ℝ] Completion S}
    (hL : ∀ u : S, L u = (P u : Completion S)) (hP : P.IsSymmetric) (x y : Completion S) :
    ⟪L x, y⟫ = ⟪x, L y⟫ := by
  revert y
  refine fun y => Completion.induction_on₂ x y ?_ fun u v => ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [hL, hL, Completion.inner_coe, Completion.inner_coe, hP]

/-- Every eigenvalue of a regular operator keeps away from some interval on each side of zero. -/
theorem exists_gap_eigenvalues {K : End ℝ S} (hK : SpectralFlow.RegularOperator K) :
    ∃ γ > 0, ∀ (ν : ℝ) (u : S), K u = ν • u → u ≠ 0 → γ ≤ |ν - γ| ∧ γ ≤ |ν + γ| := by
  obtain ⟨ι, b, v, lam, hv, hlam, hfin⟩ := exists_eigenBasis hK
  obtain ⟨γ, hγ, hle⟩ := exists_gap_beside_zero hfin
  refine ⟨γ, hγ, fun ν u hu hu0 => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, ⟪v k, u⟫ ≠ 0 := by
    by_contra! h
    refine hu0 ((Completion.toComplₗᵢ (𝕜 := ℝ) (E := S)).injective ?_)
    rw [map_zero]
    have h0 : b.repr (u : Completion S) = 0 := by
      ext k
      rw [HilbertBasis.repr_apply_apply, ← hv, Completion.inner_coe, h k]
      rfl
    exact b.repr.map_eq_zero_iff.1 h0
  have hs := hK.isSymmetric (v k) u
  rw [hlam, hu, real_inner_smul_left, inner_smul_right] at hs
  rw [← mul_right_cancel₀ hk hs]
  exact hle k

/-- **The complex end over a solvable operator.**  Let `D₀`, `D₁`, `K` be symmetric, `D₁` and `K`
commuting with the complex structure, with bounded differences.  Then `-D₀` moved by a bounded
term to `-K + J` has the gap `μ` around every shift `m` from which the eigenvalues of `-K` have at
least the distance `μ`. -/
theorem exists_isEndGap_rotate_of_bounded {D₀ D₁ K : End ℝ S}
    (hK : SpectralFlow.RegularOperator K) (hD₀ : D₀.IsSymmetric) (hD₁ : D₁.IsSymmetric)
    {R C : ℝ} (hR : ∀ u, ‖(D₀ - D₁) u‖ ≤ R * ‖u‖) (hC : ∀ u, ‖(D₁ - K) u‖ ≤ C * ‖u‖)
    (hJ : ∀ u, J (J u) = -u) (hskew : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) (hnorm : ∀ u, ‖J u‖ = ‖u‖)
    (hD₁J : ∀ u, D₁ (J u) = J (D₁ u)) (hKJ : ∀ u, K (J u) = J (K u)) :
    ∃ (Bc I : Completion S →L[ℝ] Completion S), (∀ u : S, I u = (J u : Completion S)) ∧
      (∀ u : S, Bc u = ((D₀ u - K u + J u : S) : Completion S)) ∧
      ∀ μ m : ℝ, 0 < μ → (∀ (ν : ℝ) (u : S), K u = ν • u → u ≠ 0 → μ ≤ |-ν - m|) →
        IsEndGap Completion.toComplₗᵢ.toLinearMap
          (-(Completion.toComplₗᵢ.toLinearMap ∘ₗ D₀))
          (Bc - m • ContinuousLinearMap.id ℝ (Completion S)) μ := by
  obtain ⟨ι, b, v, lam, hv, hlam, hfin⟩ := exists_eigenBasis hK
  obtain ⟨I, hI⟩ := exists_extension (P := J) (C := 1) fun u => by rw [hnorm, one_mul]
  obtain ⟨Bs, hBs⟩ := exists_extension hR
  obtain ⟨B₁, hB₁⟩ := exists_extension hC
  refine ⟨Bs + B₁ + I, I, hI, fun u => ?_, fun μ m hμ hm => ?_⟩
  · rw [add_apply, add_apply, hBs, hB₁, hI, ← Completion.coe_add, ← Completion.coe_add,
      LinearMap.sub_apply, LinearMap.sub_apply]
    congr 1
    abel
  have hBss : ∀ x y, ⟪Bs x, y⟫ = ⟪x, Bs y⟫ := inner_extension hBs (hD₀.sub hD₁)
  have hB₁s : ∀ x y, ⟪B₁ x, y⟫ = ⟪x, B₁ y⟫ := inner_extension hB₁ (hD₁.sub hK.isSymmetric)
  have hII : ∀ x, I (I x) = -x :=
    congrFun (eq_of_forall_coe (by fun_prop) (by fun_prop) fun u => by
      rw [hI, hI, hJ, Completion.coe_neg])
  have hIskew : ∀ x y, ⟪I x, y⟫ = -⟪x, I y⟫ := fun x y => by
    refine Completion.induction_on₂ x y ?_ fun u w => ?_
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rw [hI, hI, Completion.inner_coe, Completion.inner_coe, hskew]
  have hB₁I : ∀ x, B₁ (I x) = I (B₁ x) :=
    congrFun (eq_of_forall_coe (by fun_prop) (by fun_prop) fun u => by
      rw [hI, hB₁, hB₁, hI, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, hD₁J, hKJ])
  set i₀ : S →ₗ[ℝ] Completion S := Completion.toComplₗᵢ.toLinearMap with hi₀
  have hi : ∀ u, i₀ u = (u : Completion S) := fun u => rfl
  have h := isEndGap_of_eigenbasis (i := i₀) (A := -(i₀ ∘ₗ D₁)) (b := b) (e := v)
    (lam := fun k => -lam k) (B₁ := B₁) hv
    (fun k => by
      rw [← hv k, hB₁, LinearMap.sub_apply, hlam k, LinearMap.neg_apply, LinearMap.comp_apply, hi,
        Completion.coe_sub, Completion.coe_smul, neg_smul]
      abel)
    (fun u w => by
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, hi, inner_neg_left, inner_neg_right,
        Completion.inner_coe, hD₁ u w])
    hB₁s
    (fun N => by
      obtain ⟨F, hF⟩ := hfin N
      exact ⟨F, fun k hk => by simpa using hF k hk⟩)
    hμ m fun k => hm _ (v k) (hlam k) fun h0 =>
      b.orthonormal.ne_zero k (by rw [← hv k, h0, Completion.coe_zero])
  have hr := h.rotate (I := I) (J := J) hII hIskew (fun u => (hI u).symm)
    (fun u => by simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, hi, hD₁J, hI])
    (fun x => by simp [hB₁I]) 1
  refine IsEndGap.absorb hBss ?_
  have hA' : -(i₀ ∘ₗ D₀) + Bs.toLinearMap ∘ₗ i₀ = -(i₀ ∘ₗ D₁) := LinearMap.ext fun u => by
    simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, hi, hBs, LinearMap.sub_apply, Completion.coe_sub]
    abel
  rw [hA']
  convert hr using 1
  rw [one_smul]
  abel

end Algebra

/-- The complex structure on four quaternions, `p ↦ (-p 1, p 0, p 3, -p 2)`. -/
def valueI : imaginaryValues →L[ℝ] imaginaryValues :=
  ((LinearMap.toContinuousLinearMap
    { toFun := fun p : PairValue => WithLp.toLp 2 (![-p 1, p 0, p 3, -p 2] : Fin 4 → ℍ[ℝ])
      map_add' := fun p q => by
        ext k : 1
        fin_cases k <;> simp [add_comm]
      map_smul' := fun c p => by
        ext k : 1
        fin_cases k <;> simp }).comp imaginaryValues.subtypeL).codRestrict imaginaryValues
    fun p k => by fin_cases k <;> simp [p.2 0, p.2 1, p.2 2, p.2 3]

/-- The value of the complex structure. -/
theorem coe_valueI (p : imaginaryValues) :
    (valueI p : PairValue) = WithLp.toLp 2 ![-p.1 1, p.1 0, p.1 3, -p.1 2] := rfl

/-- Its square is minus one. -/
@[simp]
theorem valueI_valueI (p : imaginaryValues) : valueI (valueI p) = -p :=
  Subtype.ext (by ext k : 1; fin_cases k <;> simp [coe_valueI])

/-- It is skew. -/
theorem inner_valueI (p q : imaginaryValues) : ⟪valueI p, q⟫ = -⟪p, valueI q⟫ := by
  simp only [Submodule.coe_inner, coe_valueI, PiLp.inner_apply, Fin.sum_univ_four]
  simp
  ring

/-- It keeps the norm. -/
theorem norm_valueI (p : imaginaryValues) : ‖valueI p‖ = ‖p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_valueI, valueI_valueI, inner_neg_right, neg_neg]

/-- It commutes with the symbol of the extended Hessian. -/
theorem valueI_imaginarySymbol (i : Fin 3) (p : imaginaryValues) :
    valueI (imaginarySymbol i p) = imaginarySymbol i (valueI p) := by
  refine Subtype.ext ?_
  show (valueI (imaginarySymbol i p) : PairValue) =
    InstantonFloer.Closed.hessianSymbol i (valueI p : PairValue)
  rw [coe_valueI, coe_valueI]
  ext k : 1
  fin_cases i <;> fin_cases k <;> simp [imaginarySymbol, InstantonFloer.Closed.hessianSymbol]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable (e) in
/-- The complex structure on the fields. -/
def pairIEnd : End ℝ (PairFields e) where
  toFun u := FrameFields.mk e.isFrame (fun x => valueI (u x))
    (valueI.contMDiff.comp u.contMDiff)
  map_add' u v := FrameFields.ext' (funext fun x => by simp)
  map_smul' c u := FrameFields.ext' (funext fun x => by simp)

omit [MeasurableSpace M] [BorelSpace M] in
/-- The value of the complex structure on fields. -/
@[simp]
theorem pairIEnd_apply (u : PairFields e) (x : M) : pairIEnd e u x = valueI (u x) := rfl

omit [MeasurableSpace M] [BorelSpace M] in
/-- It is the complex structure of pairs. -/
theorem toPair_pairIEnd (u : PairFields e) : toPair (pairIEnd e u) = pairI (toPair u) := by
  refine Prod.ext rfl (funext fun a => funext fun x => ?_)
  fin_cases a <;> rfl

omit [MeasurableSpace M] [BorelSpace M] in
/-- Its square is minus one. -/
@[simp]
theorem pairIEnd_pairIEnd (u : PairFields e) : pairIEnd e (pairIEnd e u) = -u :=
  toPair_injective <| by
    rw [toPair_pairIEnd, toPair_pairIEnd, map_neg]
    refine Prod.ext (by simp [pairI]) (funext fun a => ?_)
    fin_cases a <;> simp [pairI]

variable [CompactSpace M]

/-- It is skew. -/
theorem inner_pairIEnd (u v : PairFields e) : ⟪pairIEnd e u, v⟫ = -⟪u, pairIEnd e v⟫ := by
  rw [FrameFields.inner_def, FrameFields.inner_def, ← MeasureTheory.integral_neg]
  exact MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun x => inner_valueI _ _)

/-- It keeps the norm. -/
theorem norm_pairIEnd (u : PairFields e) : ‖pairIEnd e u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_pairIEnd, pairIEnd_pairIEnd, inner_neg_right, neg_neg]

/-- It is bounded in every jet norm. -/
theorem jetNorm_pairIEnd_le (m : ℕ) (u : PairFields e) :
    jetNorm e.toFun m ⇑(pairIEnd e u) ≤ jetNorm e.toFun m ⇑u := by
  refine (jetNorm_clm_le e.isFrame valueI m u.contMDiff).trans
    (mul_le_of_le_one_left (jetNorm_nonneg m _) ?_)
  exact valueI.opNorm_le_bound zero_le_one fun p => by rw [norm_valueI, one_mul]

/-- The complex linear part of the extended Hessian is a system of Dirac type. -/
theorem exists_complexPart_eq_systemApply {A : Form M} (hA : IsConnection A) :
    ∃ Y : M → imaginaryValues →L[ℝ] imaginaryValues,
      ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞ Y ∧
      ∀ u : PairFields e, ⇑(complexPart (pairIEnd e) (extendedHessianEnd hA) u) =
        systemApply imaginarySymbol Y e.toFun ⇑u := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hA
  refine ⟨fun x => ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ imaginaryValues).comp
      (Y x - valueI.comp ((Y x).comp valueI)),
    contMDiff_const.clm_comp (hY.sub (contMDiff_const.clm_comp (hY.clm_comp contMDiff_const))),
    fun u => funext fun x => ?_⟩
  have hd : ∀ i, Manifold.frameDeriv e.toFun i (fun y => valueI (u y)) x =
      valueI (Manifold.frameDeriv e.toFun i (⇑u) x) := fun i =>
    Manifold.frameDeriv_clm_apply e.toFun i valueI (u.contMDiff.mdifferentiableAt (by simp))
  have hv : (⇑(pairIEnd e u) : M → imaginaryValues) = fun y => valueI (u y) := rfl
  rw [complexPart_apply, FrameFields.coe_smul, FrameFields.coe_sub, Pi.smul_apply, Pi.sub_apply,
    pairIEnd_apply, hD, hD, hv]
  simp only [systemApply, hd, map_add, map_sum, valueI_imaginarySymbol, valueI_valueI, map_neg,
    Finset.sum_neg_distrib, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply]
  module

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- A smooth function on the compact manifold is bounded. -/
theorem exists_bound_of_contMDiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) : ∃ R, ∀ x, ‖f x‖ ≤ R :=
  let ⟨R, hR⟩ := (isCompact_range hf.continuous.norm).bddAbove
  ⟨R, fun x => hR (mem_range_self x)⟩

variable (P : PerturbationFamily e) (π : P.Element) {A : Form M} (hA : IsConnection A)

/-- The deformed operator of the Hessian on fields. -/
theorem deformedOperator_toPair (s : ℝ) (u : PairFields e) :
    deformedOperator (hessian P π A) s (toPair u) = toPair
      (-hessianEnd P π hA u +
        s • (hessianEnd P π hA u - complexPart (pairIEnd e) (hessianEnd P π hA) u) +
        s • pairIEnd e u) := by
  simp only [complexPart_apply, deformedOperator, map_add, map_neg, map_sub, map_smul,
    toPair_pairIEnd, toPair_hessianEnd]
  module

variable [T2Space M]

/-- **The complex linear part of the Hessian is solvable.** -/
theorem solvableOperator_complexPart_hessianEnd :
    SpectralFlow.SolvableOperator (complexPart (pairIEnd e) (hessianEnd P π hA)) := by
  obtain ⟨Y, hY, hD⟩ := exists_complexPart_eq_systemApply (e := e) hA
  obtain ⟨C, -, hC⟩ := exists_norm_gradientDerivEnd_le P π
  rw [hessianEnd, complexPart_add]
  refine solvableOperator_add_of_jetBounded inner_imaginarySymbol imaginarySymbol_clifford hY hD
    (isSymmetric_complexPart inner_pairIEnd (isSymmetric_extendedHessianEnd hA))
    (isSymmetric_complexPart inner_pairIEnd (isSymmetric_gradientDerivEnd P π hA))
    ⟨C, fun u => ?_⟩ (k := 2) fun n hn => ?_
  · rw [complexPart_apply, norm_smul]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hC hA u) ((norm_pairIEnd _).le.trans (hC hA _)))) (norm_nonneg _)).trans_eq ?_
    rw [norm_pairIEnd, Real.norm_eq_abs]
    norm_num
    ring
  · obtain ⟨D, hD'⟩ := exists_jetNorm_gradientDerivEnd_le P π hA hn
    refine ⟨|D|, fun u => ?_⟩
    rw [complexPart_apply, FrameFields.coe_smul, FrameFields.coe_sub]
    refine (jetNorm_const_smul (1 / 2 : ℝ) n ((FrameFields.contMDiff _).sub
      (FrameFields.contMDiff _)) e.isFrame).trans_le ?_
    refine (mul_le_mul_of_nonneg_left ((jetNorm_sub_le e.isFrame n (FrameFields.contMDiff _)
      (FrameFields.contMDiff _)).trans (add_le_add
        ((hD' u).trans (mul_le_mul_of_nonneg_right (le_abs_self D) (jetNorm_nonneg n _)))
        ((jetNorm_pairIEnd_le n _).trans ((hD' _).trans (mul_le_mul (le_abs_self D)
          (jetNorm_pairIEnd_le n u) (jetNorm_nonneg n _) (abs_nonneg D))))))
      (abs_nonneg _)).trans_eq ?_
    norm_num
    ring

omit [T2Space M] in
/-- The Hessian and the extended Hessian at another connection differ by a bounded term. -/
theorem exists_norm_hessianEnd_sub_le {A₀ : Form M} (hA₀ : IsConnection A₀) :
    ∃ C : ℝ, ∀ u : PairFields e,
      ‖hessianEnd P π hA u - extendedHessianEnd hA₀ u‖ ≤ C * ‖u‖ := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hA
  obtain ⟨Z, hZ, hZD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hA₀
  obtain ⟨C, -, hC⟩ := exists_norm_gradientDerivEnd_le P π
  obtain ⟨R, hR⟩ := exists_bound_of_contMDiff (hY.sub hZ)
  refine ⟨max R 0 + C, fun u => ?_⟩
  rw [hessianEnd, LinearMap.add_apply, add_sub_right_comm, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hC hA u))
  rw [FrameFields.norm_eq, FrameFields.norm_eq]
  refine meanNorm_le_mul e.isFrame u.contMDiff.continuous (le_max_right _ _) fun x => ?_
  rw [FrameFields.coe_sub, Pi.sub_apply, hD, hZD]
  simp only [systemApply, add_sub_add_left_eq_sub]
  rw [← sub_apply]
  exact ((Y x - Z x).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    ((hR x).trans (le_max_left _ _)) (norm_nonneg _))

omit [T2Space M] π hA in
/-- The extended Hessian and its complex linear part differ by a bounded term. -/
theorem exists_norm_extendedHessianEnd_sub_complexPart_le {A₀ : Form M} (hA₀ : IsConnection A₀) :
    ∃ R : ℝ, ∀ u : PairFields e,
      ‖((extendedHessianEnd (e := e) hA₀ -
        complexPart (pairIEnd e) (extendedHessianEnd hA₀) : End ℝ (PairFields e))) u‖ ≤
        R * ‖u‖ := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hA₀
  obtain ⟨Z, hZ, hZD⟩ := exists_complexPart_eq_systemApply (e := e) hA₀
  obtain ⟨R, hR⟩ := exists_bound_of_contMDiff (hY.sub hZ)
  refine ⟨max R 0, fun u => ?_⟩
  rw [FrameFields.norm_eq, FrameFields.norm_eq]
  refine meanNorm_le_mul e.isFrame u.contMDiff.continuous (le_max_right _ _) fun x => ?_
  rw [LinearMap.sub_apply, FrameFields.coe_sub, Pi.sub_apply, hD, hZD]
  simp only [systemApply, add_sub_add_left_eq_sub]
  rw [← sub_apply]
  exact ((Y x - Z x).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    ((hR x).trans (le_max_left _ _)) (norm_nonneg _))

omit [T2Space M] in
/-- The complex linear parts at two connections differ by a bounded term. -/
theorem exists_norm_complexPart_sub_le {A₀ : Form M} (hA₀ : IsConnection A₀) :
    ∃ C : ℝ, ∀ u : PairFields e, ‖(complexPart (pairIEnd e) (extendedHessianEnd hA₀) -
      complexPart (pairIEnd e) (hessianEnd P π hA)) u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC⟩ := exists_norm_hessianEnd_sub_le P π hA hA₀
  refine ⟨C, fun u => ?_⟩
  set J := pairIEnd e
  set d := fun w => hessianEnd P π hA w - extendedHessianEnd hA₀ w
  have h : (complexPart J (extendedHessianEnd hA₀) - complexPart J (hessianEnd P π hA)) u =
      (1 / 2 : ℝ) • (-d u + J (d (J u))) := by
    simp only [LinearMap.sub_apply, complexPart_apply, map_sub, d]
    module
  rw [h, norm_smul]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    ((norm_neg _).le.trans (hC u)) ((norm_pairIEnd _).le.trans (hC (J u)))))
    (norm_nonneg _)).trans_eq ?_
  rw [norm_pairIEnd, Real.norm_eq_abs]
  norm_num
  ring

/-- **The complex linear end.**  Against the extended Hessian at a connection `A₀` the operator
`-(L - J L J) / 2 + J` is a bounded term, and it has the gap `μ` around every shift `m` from which
the eigenvalues of `-(L - J L J) / 2` have at least the distance `μ`. -/
theorem exists_isEndGap_complexEnd {A₀ : Form M} (hA₀ : IsConnection A₀) :
    ∃ (Bc I : Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ u : PairFields e, I u = (pairIEnd e u : Completion (PairFields e))) ∧
      (∀ u : PairFields e, Bc u = ((extendedHessianEnd hA₀ u -
          complexPart (pairIEnd e) (hessianEnd P π hA) u + pairIEnd e u : PairFields e) :
        Completion (PairFields e))) ∧
      ∀ μ m : ℝ, 0 < μ →
        (∀ (ν : ℝ) (u : PairFields e),
          complexPart (pairIEnd e) (hessianEnd P π hA) u = ν • u → u ≠ 0 → μ ≤ |-ν - m|) →
        IsEndGap Completion.toComplₗᵢ.toLinearMap
          (-(Completion.toComplₗᵢ.toLinearMap ∘ₗ extendedHessianEnd hA₀)) (Bc - m •
            ContinuousLinearMap.id ℝ (Completion (PairFields e))) μ := by
  have hcomm : ∀ (T : End ℝ (PairFields e)) (u : PairFields e),
      complexPart (pairIEnd e) T (pairIEnd e u) = pairIEnd e (complexPart (pairIEnd e) T u) :=
    fun T u => complexPart_comm (J := pairIEnd e) (T := T) (fun v => pairIEnd_pairIEnd v) u
  obtain ⟨R, hR⟩ := exists_norm_extendedHessianEnd_sub_complexPart_le (e := e) hA₀
  obtain ⟨C, hC⟩ := exists_norm_complexPart_sub_le P π hA hA₀
  exact exists_isEndGap_rotate_of_bounded (J := pairIEnd e)
    (D₀ := extendedHessianEnd hA₀) (D₁ := complexPart (pairIEnd e) (extendedHessianEnd hA₀))
    (K := complexPart (pairIEnd e) (hessianEnd P π hA))
    (solvableOperator_complexPart_hessianEnd P π hA).toRegularOperator
    (isSymmetric_extendedHessianEnd hA₀)
    (isSymmetric_complexPart inner_pairIEnd (isSymmetric_extendedHessianEnd hA₀))
    hR hC pairIEnd_pairIEnd inner_pairIEnd norm_pairIEnd (hcomm _) (hcomm _)

end FarTopology.InstantonClosed.Cylinder
