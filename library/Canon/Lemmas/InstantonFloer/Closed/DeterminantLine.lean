/-
The framing which orients a critical point is an orientation of the determinant line of its
operator.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.IndexOneOrientation
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.AuxiliaryPair
import Canon.Lemmas.InstantonFloer.Closed.Fredholm.Completion
import Canon.Lemmas.InstantonFloer.Closed.Fredholm.Dense
import Canon.Lemmas.InstantonFloer.Closed.Fredholm.Equation
import Canon.Lemmas.Supplements.DeterminantLine.ExteriorPower

/-!
# Orientations of critical points and determinant lines

Orientation data hold a framing of the operator of each class of irreducible critical points.  The
operator is a linear map on the sections on which orientations are taken, with a kernel and a
cokernel of finite dimension.  Its framings up to the relative sign one are the orientations of its
determinant line.  It extends to a Fredholm operator between Sobolev spaces over the cylinder with
this determinant line.

## Main results

* `InstantonFloer.Closed.OrientationData.exists_framings_equiv_ray`: the framings are the
  orientations.
* `InstantonFloer.Closed.OrientationData.exists_isFredholm`: the Fredholm operator.
-/

open Set Module Matrix
open exteriorPower (ιMulti)
open FarTopology.InstantonClosed FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot (WeakSpaces hasRates_weightExponent)
open SingularInstanton (Border relSign)
open scoped Manifold ContDiff TensorProduct

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α : Form M}

/-- The operator of a connection keeps the sections on which orientations are taken. -/
private theorem exists_endMap (hα : IsConnection α) :
    ∃ T : orientationSubmodule e →ₗ[ℝ] orientationSubmodule e,
      ∀ u, (T u : PairPath M) = endOperator P π α u := by
  have h0 : IsConnection (0 : Form M) := isConnection_trivial
  have h1 := exists_isZeroOrderPath_endOperator P π h0 hα
  obtain ⟨K, B, -, -, hK, hD, -⟩ := h1
  refine ⟨((isLinearMap_pathOperator (fun _ => hα) _ orientationSubmodule_le_smoothPaths).mk'
    _).codRestrict _ fun u => ?_, fun _ => rfl⟩
  obtain ⟨r, hr⟩ := (mem_orientationSubmodule_iff _).1 u.2
  exact (mem_orientationSubmodule_iff _).2 ⟨r, fun η => hK.isBddPairPath_apply h0 hD
    (u := ⟨u, orientationSubmodule_le_smoothPaths u.2⟩) (hr η)⟩

/-- **The framing of a class is an orientation of the determinant line** of its operator.  On the
sections on which orientations are taken this operator is a linear map `T`.  Its framings, from
which orientation data choose one, are up to the relative sign one the orientations of the line
`⋀^p (ker T) ⊗ (⋀^q (coker T))^*`.  A framing with the vectors `ψ`, the equations `Q` and the matrix
`N` gives the orientation that it induces: the solutions `(u, x)` of `T u + ∑ xⱼ ψⱼ = 0` are a space
`W` with the exact sequence `0 → ker T → W → ℝᵐ → coker T → 0`, and `(u, x) ↦ Q u + N x` is an
isomorphism from `W` to `ℝⁿ`. -/
theorem OrientationData.exists_framings_equiv_ray (d : OrientationData P π)
    (a : IrreducibleCriticalClass P π) :
    ∃ (U : Submodule ℝ (PairPath M)) (T : U →ₗ[ℝ] U) (p q : ℕ) (_ : Basis (Fin p) ℝ T.ker)
      (_ : Basis (Fin q) ℝ (U ⧸ T.range)) (r : (Quot fun f g : {f : Border (PairPath M) (PairPath M)
          // f.IsFraming (endOperator P π (d.rep a)) U U (evalForms M)} =>
        relSign (endOperator P π (d.rep a)) U U (evalForms M) f.1 g.1 = 1) ≃
          Ray ℝ (⋀[ℝ]^p T.ker ⊗[ℝ] Dual ℝ (⋀[ℝ]^q (U ⧸ T.range)))),
      U = orientationSections e ∧ (∀ u, T u = endOperator P π (d.rep a) u) ∧
      ∀ f k φ (h : ιMulti ℝ p k ⊗ₜ φ ≠ 0), r (Quot.mk _ f) = rayOfNeZero ℝ _ h ↔
        ∃ (l : ℕ) (ψ : Fin (q + l) → U) (Q : PairPath M → Fin (p + l) → ℝ) (N X : Matrix _ _ ℝ)
          (u : Fin l → U), f.1 = ⟨q + l, p + l, fun j => ψ j, Q, N⟩ ∧
          (∀ i, T (u i) + ∑ j, X (i.natAdd q) j • ψ j = 0) ∧
          0 < X.det * (of (Fin.append (fun i => Q (k i)) fun i =>
            Q (u i) + N *ᵥ X (i.natAdd q))).det *
              φ (ιMulti ℝ q fun i => Submodule.Quotient.mk (∑ j, X (i.castAdd l) j • ψ j)) := by
  have h0 : IsConnection (d.rep a) := by
    have h := (d.representative a).2
    obtain ⟨B, hB, -⟩ := h
    rw [OrientationData.rep, ← hB]
    exact B.2.1.1
  have h1 := exists_endMap (P := P) (π := π) (e := e) h0
  obtain ⟨T, hT⟩ := h1
  have hf : (d.framing a).IsFraming (endOperator P π (d.rep a)) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M) := by
    rw [coe_orientationSubmodule]
    exact (d.orientation a).2
  have h2 := Supplements.DeterminantLine.exists_equiv_ray_exteriorPower (T := T) hT
    (Q0 := evalForms M) (fun q ⟨p, w, hq⟩ => ⟨p, -w, hq ▸ funext fun u => by
      simp [Finset.sum_neg_distrib, add_comm]⟩)
    ⟨(0, Classical.arbitrary M), 0, by simp⟩ hf
  obtain ⟨p, q, k, c, r, h2⟩ := h2
  exact ⟨_, T, p, q, k, c, r, coe_orientationSubmodule, hT, h2⟩

/-- The inequalities between the norms. -/
private theorem norm_aux {j p q S C C' : ℝ} (hj : 0 ≤ j) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hC' : 0 ≤ C') (h1 : j ≤ C * (p + q)) (h2 : p + q ≤ C * j) (h3 : S ≤ C' * (p ^ 2 + q ^ 2))
    (h4 : p ^ 2 ≤ C' * S) (h5 : q ^ 2 ≤ S) :
    j ^ 2 ≤ C ^ 2 * (3 * C' + 2) * S ∧ S ≤ C ^ 2 * (3 * C' + 2) * j ^ 2 := by
  have h6 : 0 ≤ S := (sq_nonneg q).trans h5
  have h7 := pow_le_pow_left₀ hj h1 2
  have h8 := pow_le_pow_left₀ (add_nonneg hp hq) h2 2
  rw [mul_pow] at h7 h8
  constructor
  · refine h7.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
    nlinarith [sq_nonneg (p - q), mul_nonneg hC' h6]
  · have h9 : S ≤ C' * (C ^ 2 * j ^ 2) := h3.trans (mul_le_mul_of_nonneg_left
      ((by nlinarith [mul_nonneg hp hq] : p ^ 2 + q ^ 2 ≤ (p + q) ^ 2).trans h8) hC')
    nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg j),
      mul_nonneg hC' (mul_nonneg (sq_nonneg C) (sq_nonneg j))]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- After a small weight the sections on which orientations are taken decay at both ends. -/
private theorem exp_smul_mem_sections {η : ℝ} (hη : 0 < η) {u : PairPath M}
    (hu : u ∈ orientationSubmodule e) :
    (fun t => Real.exp (weightExponent η 0 t) • u t) ∈ sections e := by
  obtain ⟨r, hr⟩ := (mem_orientationSubmodule_iff u).1 hu
  refine mem_sections_iff.2 ⟨min (η / 2) r, lt_min (half_pos hη) r.2, ?_⟩
  have h := isBddPairPath_exp_smul_of_le (a' := -min (η / 2) r + η) (b' := min (η / 2) r + 0)
    (by linarith [min_le_left (η / 2) (r : ℝ)]) (by linarith [min_le_right (η / 2) (r : ℝ)])
      (hr ⟨η / 2, half_pos hη⟩)
  simpa only [weightExponent_add, Real.exp_add, mul_smul] using h

omit [ConnectedSpace M] in
/-- The sections on which orientations are taken in Banach spaces on which a Fredholm operator
realises the operator of a connection. -/
private theorem exists_embedding {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {W : WeakSpaces (orientationSubmodule e) E F}
    {L : E →L[ℝ] F} (hα : IsConnection α) (hL : L.IsFredholm)
    (hR : W.Realises (endOperator P π α) L)
    {D : orientationSubmodule e →ₗ[ℝ] orientationSubmodule e}
    (hD : ∀ u, (D u : PairPath M) = endOperator P π α u) {η : ℝ} (hη : 0 < η)
    (hW : ∀ u, ‖W.value u‖ ^ 2 =
      l2Sq e 0 0 fun t => Real.exp (weightExponent η 0 t) • (u : PairPath M) t) :
    ∃ (J : orientationSubmodule e →ₗ[ℝ] E) (k : D.ker ≃ₗ[ℝ] L.ker)
      (c : (orientationSubmodule e ⧸ D.range) ≃ₗ[ℝ] F ⧸ L.range) (C : ℝ),
      (∀ u, W.incl (J u) = W.value u) ∧ (∀ (u : orientationSubmodule e) (v : PairPath M),
        (∀ t, v t = Real.exp (weightExponent η 0 t) • u.1 t) →
          ‖J u‖ ^ 2 ≤ C * sobolevSq e 0 0 v ∧ sobolevSq e 0 0 v ≤ C * ‖J u‖ ^ 2 ∧
            ‖W.value u‖ ^ 2 = l2Sq e 0 0 v) ∧
      (∀ u, L (J u) = W.value (D u)) ∧ (∀ u, (k u : E) = J u) ∧
        ∀ u, c (Submodule.Quotient.mk u) = Submodule.Quotient.mk (W.value u) := by
  have h0 : IsConnection (0 : Form M) := isConnection_trivial
  obtain ⟨K, B, -, -, hK, hKD, -⟩ := exists_isZeroOrderPath_endOperator P π h0 hα
  obtain ⟨J, k, c, h1, h2, h3, h4, C, hC, h5⟩ := hR.exists_embedding hL hD
  obtain ⟨C', hC', h6⟩ := exists_weighted_graph_bounds h0 (hasRates_weightExponent η 0) hK hKD
  refine ⟨J, k, c, C ^ 2 * (3 * C' + 2), h1, fun u v huv => ?_, h2, h3, h4⟩
  obtain rfl := funext huv
  obtain ⟨h7, h8⟩ := h6 u (orientationSubmodule_le_smoothPaths u.2)
    (exp_smul_mem_sections hη u.2) (by simpa only [hD] using exp_smul_mem_sections hη (D u).2)
  rw [← hD, ← hW, ← hW] at h7
  rw [← hD, ← hW] at h8
  obtain ⟨h9, h10⟩ := norm_aux (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hC' (h5 u).1
    (h5 u).2 h7 h8 ((hW u).trans_le (l2Sq_le_sobolevSq (isBddPairPath_of_mem
      (exp_smul_mem_sections hη u.2))))
  exact ⟨h9, h10, hW u⟩

/-- **The operator of a class is a Fredholm operator between Sobolev spaces.**  Let the class be
non-degenerate and let `η > 0` be small.  The sections on which orientations are taken are dense in
two Banach spaces `E` and `F`, where they have the norms of class `L²_1` and `L²` over the cylinder
after the weight which is `exp (η t)` before the time `-1` and one after the time `1`.  The operator
`D` on these sections extends to a Fredholm operator `T` from `E` to `F` with the same kernel and
cokernel.  So the line in `InstantonFloer.Closed.OrientationData.exists_framings_equiv_ray` is the
determinant line of `T`. -/
theorem OrientationData.exists_isFredholm (d : OrientationData P π)
    (a : IrreducibleCriticalClass P π) (ha : IsNondegenerate P π (d.rep a)) :
    ∃ D : orientationSubmodule e →ₗ[ℝ] orientationSubmodule e,
      (∀ u, D u = endOperator P π (d.rep a) u) ∧ ∃ η₀ > 0, ∀ η, 0 < η → η ≤ η₀ →
        ∃ (E F : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
          (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : CompleteSpace F)
          (J : orientationSubmodule e →ₗ[ℝ] E) (J' : orientationSubmodule e →ₗ[ℝ] F) (T : E →L[ℝ] F)
          (k : D.ker ≃ₗ[ℝ] T.ker) (c : (orientationSubmodule e ⧸ D.range) ≃ₗ[ℝ] F ⧸ T.range)
          (C : ℝ), DenseRange J ∧ DenseRange J' ∧
          (∀ (u : orientationSubmodule e) (v : PairPath M),
            (∀ t, v t = Real.exp (weightExponent η 0 t) • u.1 t) →
              ‖J u‖ ^ 2 ≤ C * sobolevSq e 0 0 v ∧ sobolevSq e 0 0 v ≤ C * ‖J u‖ ^ 2 ∧
                ‖J' u‖ ^ 2 = l2Sq e 0 0 v) ∧
          T.IsFredholm ∧ (∀ u, T (J u) = J' (D u)) ∧ (∀ u, (k u : E) = J u) ∧
            ∀ u, c (Submodule.Quotient.mk u) = Submodule.Quotient.mk (J' u) := by
  have hα : d.rep a ∈ criticalSet P π ∧ IsIrreducible e (d.rep a) := by
    obtain ⟨B, hB, -⟩ := (d.representative a).2
    rw [OrientationData.rep, ← hB]
    exact B.2
  have h1 := exists_endMap (P := P) (π := π) (e := e) hα.1.1
  have h2 := exists_realises_endOperator (injective_hessianEnd_of_isNondegenerate hα.1.1 hα.2 ha)
  obtain ⟨D, hD⟩ := h1
  obtain ⟨η₀, hη₀, h⟩ := h2
  refine ⟨D, hD, η₀, hη₀, fun η hη hle => ?_⟩
  have hφ := hasRates_weightExponent η 0
  have hs := isSquareSpace_orientation e hη hφ
  have h1 := h hη hφ hle
  obtain ⟨L, hL, hR⟩ := h1
  have h1 := exists_embedding hα.1.1 hL hR hD hη fun u =>
    norm_value_sq hφ.contDiff hs (exp_smul_mem_sections hη u.2)
  obtain ⟨J, k, c, C, h1, h2⟩ := h1
  have hd : DenseRange J := by
    refine (dense_compactSections hφ.contDiff hs (compactSections_le.trans
      sectionsSubmodule_le_orientationSubmodule)).mono ?_
    rintro x ⟨u, hu⟩
    exact ⟨_, WeakSpaces.incl_injective _ ((h1 _).trans hu.symm)⟩
  exact ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, J, _, L, k, c, C, hd, WeakSpaces.denseRange_value _, h2.1, hL, h2.2⟩

end InstantonFloer.Closed
