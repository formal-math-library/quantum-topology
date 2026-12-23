/-
The μ-index of the summands of a net whose bimodule of four arcs is dualizable.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleCyclic
import Canon.Lemmas.ConformalNet.Dual.CircleSplit
import Canon.Lemmas.ConformalNet.Dual.CounitImages
import Canon.Lemmas.ConformalNet.ProperlyInfinite
import Canon.Lemmas.FurtherNotions.ConformalNets.FourArcBimodule
import Canon.Lemmas.Subfactor.RepresentedInclusion
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorIndex
import Canon.Lemmas.VonNeumann.AdjunctionExpectation
import Canon.Lemmas.VonNeumann.NormalHom.Factor

/-!
# Dualizability and the μ-index

An adjoint of the bimodule of four arcs gives an expectation of the commutant of two opposite arcs
onto the algebra of the other two, with the complete inequality of Pimsner and Popa. It restricts to
the corner of an irreducible summand of the net, whose μ-index is therefore finite.

## Main results

* `FurtherNotions.ConformalNets.exists_finite_index_expectation_of_isometry`: expectations in a corner.
* `FurtherNotions.ConformalNets.isFactorB_twoArcs`: two arcs of an irreducible net give a factor.
* `FurtherNotions.ConformalNets.IsFourArcBimodule.muIndex_summand_ne_top`: the μ-index of a summand.
-/

open Set VonNeumannAlgebra ConformalNet ConformalNet.Net TopologicalSpace
open scoped InnerProductSpace

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- **An expectation of finite index for a corner.** Let `N ⊆ M` be factors on a separable space
`K`, with a non-unitary isometry in `N`, and let an isometry of `K` into `H` carry `N ⊆ M` into
`N' ⊆ M'` as a corner. If an expectation of `M'` onto `N'` satisfies the complete inequality of
Pimsner and Popa, then there is a normal expectation of `M` onto `N` of finite index. -/
theorem exists_finite_index_expectation_of_isometry {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [SeparableSpace K]
    [Nontrivial K] {N M : VonNeumannAlgebra K} (hN : N.IsFactorB) (hM : M.IsFactorB) (hNM : N ≤ M)
    {v : K →L[ℂ] K} (hvN : v ∈ N) (hv : star v * v = 1) (hv' : v * star v ≠ 1)
    {N' M' : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → H →L[ℂ] H}
    (hE : Subfactor.IsExpectation N' M' E) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ (n : ℕ) (x : Fin n → H →L[ℂ] H), (∀ i, x i ∈ M') → ∀ w : Fin n → H,
      ‖∑ i, x i (w i)‖ ^ 2 ≤ c * (∑ i, ∑ j, ⟪w i, E (star (x i) * x j) (w j)⟫_ℂ).re)
    {ι : K →L[ℂ] H} (hι : ι.adjoint ∘L ι = 1)
    (hιM : ∀ t ∈ M, ι ∘L t ∘L ι.adjoint ∈ M') (hιN : ∀ t ∈ N, ι ∘L t ∘L ι.adjoint ∈ N')
    (hιN' : ∀ t ∈ N', ι.adjoint ∘L t ∘L ι ∈ N) :
    ∃ F, Subfactor.IsExpectation N M F ∧ Subfactor.IsNormalOn M F ∧
      Subfactor.kosakiIndex N M F ≠ ⊤ := by
  let σ : M.toStarSubalgebra →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun t => ι ∘L t.1 ∘L ι.adjoint
      map_add' := fun s t => by
        show ι ∘L (s.1 + t.1) ∘L ι.adjoint = _
        rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      map_smul' := fun a t => by
        show ι ∘L (a • t.1) ∘L ι.adjoint = _
        rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
        rfl }
  have hι' : ∀ v, ι.adjoint (ι v) = v := fun v => DFunLike.congr_fun hι v
  have hmul : ∀ s t, σ (s * t) = σ s * σ t := fun s t => ContinuousLinearMap.ext fun w => by
    show ι (s.1 (t.1 (ι.adjoint w))) = ι (s.1 (ι.adjoint (ι (t.1 (ι.adjoint w)))))
    rw [hι']
  have hone : σ 1 ≠ 0 := fun h => by
    obtain ⟨w, hw⟩ := exists_ne (0 : K)
    have h' : ι (ι.adjoint (ι w)) = 0 := DFunLike.congr_fun h (ι w)
    rw [hι'] at h'
    exact hw (by rw [← hι' w, h', map_zero])
  have hnorm : ‖ι.adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    refine ι.opNorm_le_bound zero_le_one fun w => ?_
    have h : ‖ι w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        ← ContinuousLinearMap.adjoint_inner_left, hι']
    rw [one_mul, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h]
  refine Subfactor.exists_finite_index_expectation_of_rep hN hM hNM hvN hv hv' σ ?_ hmul
    (fun t => ?_) hone hE hc0 hc (fun t => hιM _ t.2) (fun t ht => hιN _ ht) fun t => ?_
  · have h := (isNormalMap_subtype M).compress ι.adjoint hnorm
    rwa [ContinuousLinearMap.adjoint_adjoint] at h
  · show ι ∘L star t.1 ∘L ι.adjoint = star (ι ∘L t.1 ∘L ι.adjoint)
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]
  · have hy := hιN' _ (hE.map_mem (hιM _ t.2))
    refine ⟨⟨_, hNM hy⟩, hy, ?_⟩
    have h := hE.map_mul_mul (hιN 1 (one_mem N)) (hιM _ t.2) (hιN 1 (one_mem N))
    have e : (ι ∘L 1 ∘L ι.adjoint) * (ι ∘L t.1 ∘L ι.adjoint) * (ι ∘L 1 ∘L ι.adjoint) =
        ι ∘L t.1 ∘L ι.adjoint := ContinuousLinearMap.ext fun w => by
      show ι (ι.adjoint (ι (t.1 (ι.adjoint (ι (ι.adjoint w)))))) = ι (t.1 (ι.adjoint w))
      rw [hι', hι']
    rw [e] at h
    exact h

variable {A : Net}

/-- The algebra of two separated arcs is a factor when the net is irreducible. -/
theorem isFactorB_twoArcs (hA : A.IsConformal) (hirr : A.IsIrreducible) (C : CircleRep A)
    {J K : Interval} (h : J.Separated K) :
    (C.twoArcs J K h.left_length h.right_length).IsFactorB := by
  intro z hz hz'
  rcases subsingleton_or_nontrivial C.space with h0 | h0
  · exact ⟨0, ContinuousLinearMap.ext fun v => Subsingleton.elim _ _⟩
  have hM : (spatialTensor (A.alg J).alg (A.alg K).alg).IsFactorB :=
    FieldTheoryResults.ConformalNets.isFactorB_spatialTensor (isFactor_iff_isFactorB.1 (hirr J))
      (isFactor_iff_isFactorB.1 (hirr K))
  let f := C.pairRep hA h (NormalStarAlgHom.id (A.alg J).alg) (NormalStarAlgHom.id (A.alg K).alg)
  have hinj := IsNormalMap.injective_of_isFactorB f (C.pairRep_normal hA h _ _) hM
  have hmem := C.mem_twoArcs_iff_exists_pairRep hA h (R := tensorAlg (A.alg J) (A.alg K))
    (NormalStarAlgHom.id (A.alg J).alg) (NormalStarAlgHom.id (A.alg K).alg)
    (NormalStarAlgHom.id (spatialTensor (A.alg J).alg (A.alg K).alg))
    Function.surjective_id Function.surjective_id Function.bijective_id
  obtain ⟨w, rfl⟩ := (hmem z).1 hz
  obtain ⟨c, hc⟩ := hM w.1 w.2 (mem_commutant_iff.2 fun g hg => by
    let g' : (tensorAlg (A.alg J) (A.alg K)).Elements := ⟨g, hg⟩
    exact congrArg Subtype.val (hinj (a₁ := g' * w) (a₂ := w * g') (by
      rw [_root_.map_mul, _root_.map_mul]
      exact mem_commutant_iff.1 hz' _ ((hmem _).2 ⟨g', rfl⟩))))
  refine ⟨c, ?_⟩
  show f w = _
  rw [show w = c • 1 from Subtype.ext hc, map_smul, _root_.map_one]

variable {C : CircleRep A} {q : FourCuts}
  {X : Bimodule (spatialTensor (A.alg q.first).alg (A.alg q.third).alg)
      (spatialTensor (A.reverse.alg q.second).alg (A.reverse.alg q.fourth).alg)}

/-- **A dualizable bimodule of four arcs makes the μ-index of an irreducible summand finite.** -/
theorem IsFourArcBimodule.muIndex_summand_ne_top (hA : A.IsConformal) (hC : C.IsVacuum)
    (hX : IsFourArcBimodule C q X) (hd : X.IsDualizable) (P : CentralFamily A)
    (hirr : P.summand.IsIrreducible) (hP : C.projAct P ≠ 0) : P.summand.muIndex ≠ ⊤ := by
  obtain ⟨U, hl, hr⟩ := hX.exists_unitary
  obtain ⟨Y, S, T, ⟨adj⟩⟩ := hd
  obtain ⟨E, c, hE, -, -, hc0, hc⟩ := adj.triangle.exists_expectation_leftImage
  have hB : P.summand.IsConformal := P.isConformal_summand hA
  have hD := hC.corner P
  have h₁ := q.separated_first_third.left_length
  have h₃ := q.separated_first_third.right_length
  have h₂ := q.separated_second_fourth.left_length
  have h₄ := q.separated_second_fourth.right_length
  -- the corner of the two algebras
  have hp := C.isStarProjection_projAct P
  have hN := C.projAct_mem_centreAlgebra P h₁ h₃
  have hN' := C.projAct_mem_centreAlgebra P h₂ h₄
  have hM : C.projAct P ∈ centreAlgebra (C.twoArcs q.second q.fourth h₂ h₄).commutant := by
    refine (mem_centreAlgebra _).2 ⟨((mem_centreAlgebra _).1 hN').2, ?_⟩
    rw [commutant_commutant]
    exact ((mem_centreAlgebra _).1 hN').1
  have eN := C.centralCorner_twoArcs P h₁ h₃ hN
  have eM : centralCorner hM = ((C.corner P).twoArcs q.second q.fourth h₂ h₄).commutant := by
    rw [centralCorner_commutant hN' hM hp, C.centralCorner_twoArcs P h₂ h₄ hN']
    rfl
  have : SeparableSpace (C.corner P).space := hD.separableSpace hB
  have : Nontrivial (C.corner P).space := by
    obtain ⟨v, hv⟩ : ∃ v, C.projAct P v ≠ 0 := by
      by_contra! h
      exact hP (ContinuousLinearMap.ext h)
    exact ⟨⟨⟨C.projAct P v, (mem_fixedSpace _).2 (by
      rw [← mul_apply_eq_comp, hp.isIdempotentElem.eq])⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  have hNf : ((C.corner P).twoArcs q.first q.third h₁ h₃).IsFactorB :=
    isFactorB_twoArcs hB hirr (C.corner P) q.separated_first_third
  have hMf : ((C.corner P).twoArcs q.second q.fourth h₂ h₄).commutant.IsFactorB := fun z hz hz' =>
    isFactorB_twoArcs hB hirr (C.corner P) q.separated_second_fourth z
      (by rwa [commutant_commutant] at hz') hz
  have hNM := (C.corner P).twoArcs_le_commutant q.ab q.bc q.cd q.da h₁ h₂ h₃ h₄
  rw [← hD.minimalIndex_fourArcs hB q.ab q.bc q.cd q.da h₁ h₂ h₃ h₄]
  suffices h : ∃ F, Subfactor.IsExpectation ((C.corner P).twoArcs q.first q.third h₁ h₃)
      ((C.corner P).twoArcs q.second q.fourth h₂ h₄).commutant F ∧
      Subfactor.IsNormalOn ((C.corner P).twoArcs q.second q.fourth h₂ h₄).commutant F ∧
      Subfactor.kosakiIndex ((C.corner P).twoArcs q.first q.third h₁ h₃)
        ((C.corner P).twoArcs q.second q.fourth h₂ h₄).commutant F ≠ ⊤ by
    obtain ⟨F, hF, hFn, hfin⟩ := h
    exact ne_top_of_le_ne_top hfin (iInf₂_le F ⟨hF, hFn⟩)
  -- the algebras of the summand are scalar or have an isometry
  have hcase : (∀ T : (C.corner P).space →L[ℂ] (C.corner P).space, ∃ c : ℂ, T = c • 1) ∨
      ∃ v : (P.summand.alg q.first).Elements, star v * v = 1 ∧ v * star v ≠ 1 := by
    refine or_iff_not_imp_right.2 fun hn T => hD.exists_eq_smul_one hirr T (fun x => ?_)
      fun x => ?_
    · obtain ⟨c, rfl⟩ := (hB.scalar_or_exists_isometry hirr upperHalf q.first).resolve_right hn x
      rw [_root_.map_smul, _root_.map_one]
      exact (Commute.one_right T).smul_right c
    · obtain ⟨c, rfl⟩ := (hB.scalar_or_exists_isometry hirr lowerHalf q.first).resolve_right hn x
      rw [_root_.map_smul, _root_.map_one]
      exact (Commute.one_right T).smul_right c
  rcases hcase with hs | ⟨v, hv, hv'⟩
  · have hMN : ((C.corner P).twoArcs q.second q.fourth h₂ h₄).commutant =
        (C.corner P).twoArcs q.first q.third h₁ h₃ := le_antisymm (fun t _ => by
      obtain ⟨c, rfl⟩ := hs t
      exact Subfactor.smul_mem_vonNeumann _ _ (one_mem _)) hNM
    rw [hMN]
    have hid : Subfactor.IsExpectation ((C.corner P).twoArcs q.first q.third h₁ h₃)
        ((C.corner P).twoArcs q.first q.third h₁ h₃) id := ⟨le_rfl, fun _ hx => hx,
      fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ h => h, fun _ _ _ _ _ _ => rfl,
      fun _ _ => rfl⟩
    refine ⟨id, hid, fun s _ _ _ x hx => by rwa [Set.image_id], ?_⟩
    rw [Subfactor.kosakiIndex_eq_quasiBasisIndex hNf hNf hid,
      (Subfactor.quasiBasisIndex_eq_one_iff hid).2 rfl]
    exact ENNReal.one_ne_top
  -- the space of the summand as a corner of that of the bimodule
  let j : (C.corner P).space →L[ℂ] C.space := (fixedSpace (C.projAct P)).subtypeL
  let ι : (C.corner P).space →L[ℂ] X.space :=
    (U.symm.toContinuousLinearEquiv : C.space →L[ℂ] X.space) ∘L j
  have hι : ι.adjoint = j.adjoint ∘L (U.toContinuousLinearEquiv : X.space →L[ℂ] C.space) := by
    rw [ContinuousLinearMap.adjoint_comp, U.symm.adjoint_eq_symm]
    rfl
  have hj : ∀ v : (C.corner P).space, j.adjoint (j v) = v := fun v => by
    show (fixedSpace (C.projAct P)).subtypeL.adjoint ((fixedSpace (C.projAct P)).subtypeL v) = v
    rw [Submodule.adjoint_subtypeL]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v
  have hconj : ∀ t : (C.corner P).space →L[ℂ] (C.corner P).space,
      U.conjStarAlgEquiv (ι ∘L t ∘L ι.adjoint) = j ∘L t ∘L j.adjoint := fun t => by
    refine ContinuousLinearMap.ext fun w => ?_
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hι]
    show U (U.symm (j (t (j.adjoint (U (U.symm w)))))) = j (t (j.adjoint w))
    rw [U.apply_symm_apply, U.apply_symm_apply]
  refine exists_finite_index_expectation_of_isometry hNf hMf hNM
    (v := (C.corner P).act q.first h₁ v)
    (subset_generated _ (Or.inl ((C.corner P).act_mem_algebra _ _ _))) ?_
    (fun h => hv' (hD.act_injective hB q.first h₁ ?_)) hE hc0.le hc (ι := ι)
    (ContinuousLinearMap.ext fun v => ?_) (fun t ht => (hr _).1 ?_) (fun t ht => (hl _).1 ?_)
    fun t ht => ?_
  · rw [← StarHomClass.map_star, ← _root_.map_mul, hv, _root_.map_one]
  · rw [_root_.map_mul, StarHomClass.map_star, h, _root_.map_one]
  · rw [hι]
    show j.adjoint (U (U.symm (j v))) = v
    rw [U.apply_symm_apply, hj]
  · rw [hconj]
    rw [← eM] at ht
    exact extend_mem hM ht hp
  · rw [hconj]
    rw [← eN] at ht
    exact extend_mem hN ht hp
  · have h := cornerHom_mem hN ⟨U.conjStarAlgEquiv t, (hl t).2 ht⟩
    rw [cornerHom_eq] at h
    rw [← eN]
    refine (congrArg (· ∈ centralCorner hN) (ContinuousLinearMap.ext fun w => ?_)).mpr h
    rw [hι]
    exact congrArg j.adjoint (U.conjStarAlgEquiv_apply_apply t (j w)).symm

end FurtherNotions.ConformalNets
