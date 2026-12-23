/-
Directions of the gauge group at solutions of the equation of anti-self-duality over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.GaugeRange
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.OtherMetrics
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.FamilyConstants
import Canon.Lemmas.FurtherProofs.Orbifold.PointIndex.FarOut
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.CovForms
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Divergence

/-!
# Directions of the gauge group over orbifolds

The covariant derivatives of sections are the directions of the gauge group.  At a solution over an
orbifold with ends, the linearised equation of anti-self-duality with gauge fixing is injective on
their closure in the space of square integrable forms, and there it takes all values whose self-dual
part vanishes.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_mem_covForms_iff`: the closure of the covariant
  derivatives does not depend on the metric.
* `FurtherProofs.Orbifold.Family.exists_mem_covForms`: the values in the direction of the gauge
  group.
* `FurtherProofs.Orbifold.Family.eq_zero_of_mem_covForms`: the linearised equation is injective in
  the direction of the gauge group.
-/

open scoped Quaternion RealInnerProductSpace NNReal
open Set MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm changeForm continuous_changeForm
  imaginaryPart isDiracSymbol_imaginarySymbol toForm toForm_changeForm toForm_imaginaryPart)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace}

namespace QuaternionBundle.IsSolution

variable {P : Perturbation F} {C : ℝ≥0} (hA : F.IsSolution P.toFun A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
  (hC : F.imaginaryForms.IsEmbedded C) {f : M → ℍ[ℝ]}

include hA hb hC

/-- Covariant derivatives are of class `L²_1`, and the self-dual part of the linearised equation
vanishes on them. -/
private theorem exists_jet_covForm (hf : F.IsTest f) : ∃ J : F.imaginaryForms.jets,
    (∀ᵐ x ∂T.volume, toForm (F.imaginaryForms.jetValue J x) = F.covForm A f x) ∧
      ∀ᵐ x ∂T.volume, ∀ i : Fin 3,
        toForm (P.sliceDeriv hA.isConnection hb hC 0 J x) i.succ = 0 := by
  have ha := hA.isConnection.covForm hf.isSmooth hf.re_eq_zero
  have hac : HasCompactSupport (F.covForm A f) := hf.hasCompactSupport.mono' fun x hx => by
    by_contra h
    exact hx (covForm_eq_zero_of_notMem_tsupport A h)
  obtain ⟨J, hJ⟩ := ha.isSmooth_imaginaryPart.exists_isJet (hac.comp_left (map_zero _))
  have h0 (x : M) : toForm (imaginaryPart (F.covForm A f x)) = F.covForm A f x :=
    toForm_imaginaryPart (ha.2 x)
  refine ⟨J, hJ.fst_ae_eq.mono fun x hx => (congrArg toForm hx).trans (h0 x), ?_⟩
  filter_upwards [P.toForm_sliceDeriv hA.isConnection hb hC hJ] with x hx i
  rw [hx]
  simp only [h0]
  exact hA.deformation_covForm_add hf i x

/-- The linearised equation and the covariant derivative are adjoint up to the sign. -/
private theorem inner_sliceDeriv (hf : F.IsTest f) {g k : Lp (ImaginaryForm 4) 2 T.volume}
    (hg : ∀ᵐ x ∂T.volume, toForm (g x) = F.covForm A f x)
    (hk : ∀ᵐ x ∂T.volume, toForm (k x) = WithLp.toLp 2 (Fin.cons (f x) 0))
    (J : F.imaginaryForms.jets) :
    ⟪P.sliceDeriv hA.isConnection hb hC 0 J, k⟫ = -⟪F.imaginaryForms.jetValue J, g⟫ := by
  refine MetricBundle.jets_induction (P := fun J => ⟪P.sliceDeriv hA.isConnection hb hC 0 J, k⟫ =
    -⟪F.imaginaryForms.jetValue J, g⟫) (isClosed_eq (by fun_prop) (by fun_prop))
    (fun J w _ hJ => ?_) J
  have ha := isConnection_toForm hJ.isSmooth
  have h1 (a : FormSpace) (v : ℍ[ℝ]) : ⟪a, WithLp.toLp 2 (Fin.cons v 0)⟫ = ⟪a 0, v⟫ := by
    simp [PiLp.inner_apply, Fin.sum_univ_succ]
  have h2 : eLpNorm (fun y => toForm (w y)) 2 T.volume ≠ ⊤ := by
    rw [eLpNorm_congr_norm_ae (ae_of_all _ fun x => toForm.norm_map (w x)),
      ← eLpNorm_congr_ae hJ.fst_ae_eq]
    exact Lp.eLpNorm_ne_top _
  have h3 := integral_inner_covForm hA.isConnection ha.1 hf.isSmooth hf.hasCompactSupport
  rw [← neg_eq_iff_eq_neg] at h3
  rw [L2.inner_def, L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) (h3.symm.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [P.toForm_sliceDeriv hA.isConnection hb hC hJ, hk,
      Perturbation.ae_majorant_ne_top (P := P) ha.1 h2] with x h4 h5 h6
    rw [← toForm.inner_map_map, h4, h5, h1, PiLp.add_apply,
      show P.deriv A (fun y => toForm (w y)) x 0 = 0 from Perturbation.apply_deriv_eq_zero
        hA.isConnection ha x (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0)
          (fun B hB => P.apply_zero x hB) h6, add_zero]
  · filter_upwards [hJ.fst_ae_eq, hg] with x h4 h5
    rw [← toForm.inner_map_map, h5]
    exact congrArg (⟪toForm ·, F.covForm A f x⟫) h4.symm

omit [T2Space M] hA hb hC in
/-- A section as a value whose self-dual part vanishes. -/
private theorem exists_value [T2Space M] (hf : F.IsTest f) : ∃ k : Lp (ImaginaryForm 4) 2 T.volume,
    ∀ᵐ x ∂T.volume, toForm (k x) = WithLp.toLp 2 (Fin.cons (f x) 0) := by
  have h1 : MemLp (fun x => imaginaryPart (WithLp.toLp 2 (Fin.cons (f x) 0) : FormSpace)) 2
      T.volume :=
    imaginaryPart.comp_memLp' <| LinearMap.toContinuousLinearMap
      ({ toFun := fun v => WithLp.toLp 2 (Fin.cons v 0)
         map_add' := fun v w => PiLp.ext (Fin.cases rfl fun _ => (add_zero 0).symm)
         map_smul' := fun c v => PiLp.ext (Fin.cases rfl fun _ => (smul_zero c).symm) } :
        ℍ[ℝ] →ₗ[ℝ] FormSpace) |>.comp_memLp' (hf.memLp 2)
  refine ⟨h1.toLp, h1.coeFn_toLp.mono fun x hx => ?_⟩
  rw [hx]
  exact toForm_imaginaryPart (Fin.cases (hf.re_eq_zero x) fun i => rfl)

/-- Values whose self-dual part vanishes are taken at limits of covariant derivatives. -/
private theorem exists_sliceDeriv_eq {τ : M → ℝ} (hτ : T.IsExhaustion τ) {R : ℝ}
    (hR : F.imaginaryForms.IsCurvatureBound R) {K : F.imaginaryForms.jets}
    (hK : ∀ᵐ x ∂T.volume, ∀ i : Fin 3,
      toForm (P.sliceDeriv hA.isConnection hb hC 0 K x) i.succ = 0) :
    ∃ J, P.sliceDeriv hA.isConnection hb hC 0 J = P.sliceDeriv hA.isConnection hb hC 0 K ∧
      F.imaginaryForms.jetValue J ∈ (F.covForms A).topologicalClosure := by
  set D := P.sliceDeriv hA.isConnection hb hC 0
  set S := (F.covForms A).topologicalClosure
  have : CompleteSpace S := (F.covForms A).isClosed_topologicalClosure.completeSpace_coe
  set u := F.imaginaryForms.jetValue K
  obtain ⟨hm, e⟩ := P.exists_sliceDeriv_eq hA.isConnection hC hb
  set B := fieldMulL T.volume _ hm + P.valueDeriv hA.isConnection hC
  have h0 : u - S.starProjection u ∈ Sᗮ := S.sub_starProjection_mem_orthogonal u
  obtain ⟨J₀, h1, h2⟩ : ∃ J₀ : F.imaginaryForms.jets,
      F.imaginaryForms.jetValue J₀ = u - S.starProjection u ∧ D J₀ = 0 := by
    have h1 := isParallelSymbol_imaginarySymbol (F := F)
    have h2 := h1.adjoint.exists_jet_of_weakSolution isDiracSymbol_imaginarySymbol.adjoint hτ hR
      (B := ContinuousLinearMap.adjoint B) (p := u - S.starProjection u) (q := 0) fun y => ?_
    · obtain ⟨J, hJ, hJ'⟩ := h2
      refine ⟨J, hJ, (DFunLike.congr_fun e J).trans (Eq.trans ?_ hJ')⟩
      simp [MetricBundle.formalAdjoint]
    · refine MetricBundle.jets_induction (P := fun y => ⟪u - S.starProjection u,
        F.imaginaryValues.formalAdjoint InstantonKnot.imaginarySymbol B y⟫ =
          ⟪(0 : Lp (ImaginaryForm 4) 2 T.volume), F.imaginaryValues.jetValue y⟫)
        (isClosed_eq (by fun_prop) (by fun_prop)) (fun y w hw hy => ?_) y
      have hf : F.IsTest fun x => toForm (w x) 0 := by
        refine ⟨(F.isParallel_values_proj.comp isParallel_toForm_values).isSmooth hy.isSmooth,
          hw.comp_left (g := fun v => toForm v 0) ?_, fun x => InstantonKnot.re_toForm _ _⟩
        simp
      obtain ⟨J, hJ, hJ'⟩ := exists_jet_covForm hA hb hC hf
      obtain ⟨k, hk⟩ := exists_value hf
      set g := F.imaginaryForms.jetValue J
      set z := F.imaginaryValues.formalAdjoint InstantonKnot.imaginarySymbol B y
      have h3 (J₁ : F.imaginaryForms.jets) (h : ∀ᵐ x ∂T.volume, ∀ i : Fin 3,
          toForm (D J₁ x) i.succ = 0) : ⟪F.imaginaryForms.jetValue J₁, z + g⟫ = 0 := by
        have h4 := inner_sliceDeriv hA hb hC hf hJ hk J₁
        rw [inner_add_right, ← h1.inner_diracOperator, ← sub_neg_eq_add, ← h4, sub_eq_zero]
        refine (congrArg (⟪· J₁, _⟫) e.symm).trans ?_
        change ⟪D J₁, _⟫ = ⟪D J₁, k⟫
        rw [L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [h, hk, hy.fst_ae_eq] with x h5 h6 h7
        rw [← toForm.inner_map_map, ← toForm.inner_map_map (D J₁ x), h6,
          show F.imaginaryValues.jetValue y x = w x from h7, PiLp.inner_apply, PiLp.inner_apply]
        refine (Fin.sum_univ_succ _).trans (Eq.trans ?_ (Fin.sum_univ_succ _).symm)
        simp only [h5, inner_zero_left]
        rfl
      have hg : g ∈ F.covForms A := ⟨_, hf, hJ⟩
      have h4 : z + g ∈ Sᗮ := by
        rw [Submodule.orthogonal_closure]
        refine (Submodule.mem_orthogonal _ _).2 fun g' ⟨f', hf', hg'⟩ => ?_
        obtain ⟨J', h5, h6⟩ := exists_jet_covForm hA hb hC hf'
        have h7 : g' = F.imaginaryForms.jetValue J' := Lp.ext <| by
          filter_upwards [hg', h5] with x h7 h8
          exact toForm.injective (h7.trans h8.symm)
        rw [h7]
        exact h3 J' h6
      have h5 : ⟪u - S.starProjection u, z + g⟫ = 0 := by
        rw [inner_sub_left, h3 K hK, Submodule.inner_right_of_mem_orthogonal
          (S.starProjection_apply_mem u) h4, sub_zero]
      rw [inner_add_right, Submodule.inner_left_of_mem_orthogonal
        (Submodule.le_topologicalClosure _ hg) h0, add_zero] at h5
      rw [h5, inner_zero_left]
  refine ⟨K - J₀, by rw [map_sub, h2, sub_zero], ?_⟩
  rw [map_sub, h1, sub_sub_cancel]
  exact S.starProjection_apply_mem u

/-- No solution of the linearised equation is a limit of covariant derivatives. -/
private theorem eq_zero_of_mem_covForms {K : F.imaginaryForms.jets}
    (hK : P.sliceDeriv hA.isConnection hb hC 0 K = 0)
    (h : F.imaginaryForms.jetValue K ∈ (F.covForms A).topologicalClosure) : K = 0 := by
  refine F.imaginaryForms.injective_jetValue (Eq.trans ?_ (map_zero _).symm)
  refine inner_self_eq_zero (𝕜 := ℝ).1 (Submodule.inner_right_of_mem_orthogonal h ?_)
  rw [Submodule.orthogonal_closure]
  refine (Submodule.mem_orthogonal _ _).2 fun g ⟨f, hf, hg⟩ => ?_
  obtain ⟨k, hk⟩ := exists_value hf
  have h1 := inner_sliceDeriv hA hb hC hf hg hk K
  rw [hK, inner_zero_left, eq_comm, neg_eq_zero, real_inner_comm] at h1
  exact h1

end QuaternionBundle.IsSolution

namespace QuaternionBundle

/-- **The closure of the covariant derivatives does not depend on the metric.** -/
theorem exists_mem_covForms_iff {G : T.Stretch} {K : Set M} (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) (F : QuaternionBundle T) (A : M → FormSpace) :
    ∃ c : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 (T.stretch G).volume,
      (∀ f, c f =ᵐ[(T.stretch G).volume] fun x => changeForm (G.toFun x) (f x)) ∧
        ∀ f, c f ∈ ((F.stretch G).covForms (G.components A)).topologicalClosure ↔
          f ∈ (F.covForms A).topologicalClosure := by
  have h1 := F.isChange_stretch hK h
  obtain ⟨C, hC⟩ := h1.exists_isJetField
  obtain ⟨C', hC'⟩ := h1.exists_isJetField_symm
  have hm {T : MetricFrame I M 4} (G : T.Stretch) :
      StronglyMeasurable fun x => changeForm (G.toFun x) :=
    continuous_changeForm.comp_stronglyMeasurable
      (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
        (G.stronglyMeasurable_apply i j).measurable).stronglyMeasurable
  obtain ⟨p, -, hp⟩ := PropertyP.exists_lpMap hC.volume_le hC.one_le (hm G).aestronglyMeasurable
    hC.norm_le
  obtain ⟨q, -, hq⟩ := PropertyP.exists_lpMap hC'.volume_le hC'.one_le
    (hm G.inv).aestronglyMeasurable hC'.norm_le
  have hac := Measure.absolutelyContinuous_of_le_smul hC.volume_le
  have hac' := Measure.absolutelyContinuous_of_le_smul hC'.volume_le
  let c : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 (T.stretch G).volume :=
    .equivOfInverse p q (fun f => Lp.ext <| by
        filter_upwards [hq (p f), hac'.ae_le (hp f)] with x h2 h3
        rw [h2, h3, h1.left_inv]) fun f => Lp.ext <| by
      filter_upwards [hp (q f), hac.ae_le (hq f)] with x h2 h3
      rw [h2, h3, h1.right_inv]
  have h2 : c ⁻¹' (F.stretch G).covForms (G.components A) = F.covForms A := by
    refine Set.ext fun f => exists_congr fun φ => and_congr
      ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩
      ((Filter.eventually_congr ((hp f).mono fun x hx => ?_)).trans
        ⟨fun h => hac'.ae_le h, fun h => hac.ae_le h⟩)
    rw [covForm_components, ← G.componentEquiv_apply]
    refine (Eq.congr_left ?_).trans (G.componentEquiv ℍ[ℝ] x).injective.eq_iff
    refine (congrArg toForm hx).trans (PiLp.ext fun i => ?_)
    rw [toForm_changeForm, G.componentEquiv_apply fun _ => toForm (f x), G.components_apply]
  exact ⟨c, hp, fun f => Set.ext_iff.1
    ((c.toHomeomorph.preimage_closure _).trans (congrArg closure h2)) f⟩

end QuaternionBundle

namespace Family

variable {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] {P : Family F Λ}
  {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ} {f : Λ → Φ} {l : Λ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ}

/-- Both assertions on the directions of the gauge group for the metric of the orbifold. -/
private theorem exists_and_eq_zero_of_eq_one (W : F.Ends N ε) (hl : ∀ x, (P.metric l).toFun x = 1)
    (hz : (P.problem fun l _ => f l).IsSolution (l, A))
    (hL : (P.problem fun l _ => f l).IsLinearization (l, A) L) :
    (∀ K, (∀ᵐ x ∂T.volume, ∀ i : Fin 3, toForm ((L (0, K)).1 x) i.succ = 0) →
      ∃ J, L (0, J) = L (0, K) ∧
        F.imaginaryForms.jetValue J ∈ (F.covForms A).topologicalClosure) ∧
      ∀ K, L (0, K) = 0 →
        F.imaginaryForms.jetValue K ∈ (F.covForms A).topologicalClosure → K = 0 := by
  obtain ⟨Q, R, hQ, -, -⟩ := P.exists_perturbation l
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hS
  obtain ⟨R', hR'⟩ := W.isEndSystem.exists_isCurvatureBound fun k =>
    (W.toEnd k).isSliceBundle_imaginaryForms
  have hs := isSolution_of_metric_eq_one hl hQ hz
  have hb := hz.isField.2
  have h1 (K : F.imaginaryForms.jets) : L (0, K) = (Q.sliceDeriv hs.isConnection hb hC 0 K, 0) :=
    Prod.ext (linearization_apply_zero hl hQ hs.isConnection hL hb hC K)
      (linearization_apply_zero_snd hL K)
  simp only [h1, Prod.mk_eq_zero, and_true, Prod.mk.injEq]
  exact ⟨fun K hK => hs.exists_sliceDeriv_eq hb hC W.isEndSystem.isExhaustion hR' hK,
    fun K h h' => hs.eq_zero_of_mem_covForms hb hC h h'⟩

/-- Both assertions on the directions of the gauge group. -/
private theorem exists_and_eq_zero (W : F.Ends N ε)
    (hz : (P.problem fun l _ => f l).IsSolution (l, A))
    (hL : (P.problem fun l _ => f l).IsLinearization (l, A) L) :
    (∀ K, (∀ᵐ x ∂T.volume, ∀ i : Fin 3, toForm ((L (0, K)).1 x) i.succ = 0) →
      ∃ J, L (0, J) = L (0, K) ∧
        F.imaginaryForms.jetValue J ∈ (F.covForms A).topologicalClosure) ∧
      ∀ K, L (0, K) = 0 →
        F.imaginaryForms.jetValue K ∈ (F.covForms A).topologicalClosure → K = 0 := by
  obtain ⟨R, hR⟩ := P.isCompact_core.bddAbove_image W.isEndSystem.contMDiff.continuous.continuousOn
  have h1 (x : M) (hx : max R 0 < W.time x) : (P.metric l).toFun x = 1 :=
    P.metric_eq_one l fun h => (hR ⟨x, h, rfl⟩).not_gt ((le_max_left _ _).trans_lt hx)
  set e := (P.problem fun l _ => f l).transferRebase P.isCompact_core fun _ => P.metric_eq_one l
  have hz' := (P.problem fun l _ => f l).transferRebase_field P.isCompact_core
    (fun _ => P.metric_eq_one l) A ▸ (e.isomorphism.isSolution_iff l A).2 hz
  have hL' := (P.problem fun l _ => f l).transferRebase_field P.isCompact_core
    (fun _ => P.metric_eq_one l) A ▸ (e.isomorphism.isLinearization_iff hz).2 hL
  have h2 (K : F.imaginaryForms.jets) : e.isomorphism.operators l L (0, e.jets K) =
      (e.values l (L (0, K)).1, (L (0, K)).2) := e.isomorphism.operators_apply l L 0 K
  obtain ⟨h3, h4⟩ := exists_and_eq_zero_of_eq_one (P := P.rebase l)
    (W.stretch (le_max_right R 0) h1) (P.rebase_metric_self l) hz' hL'
  obtain ⟨c, hc, hc'⟩ := F.exists_mem_covForms_iff P.isCompact_core (fun _ => P.metric_eq_one l) A
  have hac : (T.stretch (P.metric l)).volume ≪ T.volume := by
    rw [MetricFrame.Stretch.volume_stretch]
    exact withDensity_absolutelyContinuous _ _
  have h5 (K : F.imaginaryForms.jets) :
      (F.stretch (P.metric l)).imaginaryForms.jetValue (e.jets K) =
        c (F.imaginaryForms.jetValue K) := by
    refine MetricBundle.jets_induction
      (P := fun K => (F.stretch (P.metric l)).imaginaryForms.jetValue (e.jets K) =
        c (F.imaginaryForms.jetValue K)) (isClosed_eq (by fun_prop) (by fun_prop))
      (fun K w _ hK => Lp.ext ?_) K
    filter_upwards [((e.isJet_iff K w).2 hK).fst_ae_eq, hc (F.imaginaryForms.jetValue K),
      hac.ae_le hK.fst_ae_eq] with x h4 h5 h6
    rw [h5, show F.imaginaryForms.jetValue K x = w x from h6]
    refine h4.trans (toForm.injective (PiLp.ext fun i => ?_))
    rw [toForm_changeForm]
    exact congrArg (fun b : FormSpace => b i) ((P.metric l).coe_componentMapIn_apply w x)
  refine ⟨fun K hK => ?_, fun K h h' => e.jets.map_eq_zero_iff.1 (h4 (e.jets K) ?_
    (Set.mem_of_eq_of_mem (h5 K) ((hc' _).2 h')))⟩
  · have h6 : ∀ᵐ x ∂(T.stretch (P.metric l)).volume, ∀ i : Fin 3,
        toForm ((e.isomorphism.operators l L (0, e.jets K)).1 x) i.succ = 0 := by
      rw [h2]
      filter_upwards [e.coeFn_values l (L (0, K)).1, hac.ae_le hK] with x h6 h7 i
      exact (congrArg (fun a : FormSpace => a i.succ) h6).trans (h7 i)
    obtain ⟨J, h7, h8⟩ := h3 (e.jets K) h6
    obtain ⟨J, rfl⟩ := e.jets.surjective J
    have h9 := (h2 J).symm.trans (h7.trans (h2 K))
    rw [Prod.mk.injEq] at h9
    exact ⟨J, Prod.ext ((e.values l).injective h9.1) h9.2,
      (hc' _).1 (Set.mem_of_eq_of_mem (h5 J).symm h8)⟩
  · refine (h2 K).trans ?_
    rw [h]
    exact Prod.ext (map_zero _) rfl

/-- **The values in the direction of the gauge group**: at a solution the linearised equation takes
all square integrable values whose self-dual part vanishes at limits of covariant derivatives. -/
theorem exists_mem_covForms (W : F.Ends N ε) (hz : (P.problem fun l _ => f l).IsSolution (l, A))
    (hL : (P.problem fun l _ => f l).IsLinearization (l, A) L)
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hF : IsClosed (range fun K => L (0, K))) {v : Lp (ImaginaryForm 4) 2 T.volume}
    (hv : ∀ᵐ x ∂T.volume, ∀ i : Fin 3, toForm (v x) i.succ = 0) :
    ∃ K, L (0, K) = (v, 0) ∧ F.imaginaryForms.jetValue K ∈ (F.covForms A).topologicalClosure := by
  obtain ⟨K, hK⟩ := exists_linearization_eq W hW hz hL hF hv
  obtain ⟨J, hJ, hJ'⟩ := (exists_and_eq_zero W hz hL).1 K (by rwa [hK])
  exact ⟨J, hJ.trans hK, hJ'⟩

/-- **The linearised equation is injective in the direction of the gauge group.** -/
theorem eq_zero_of_mem_covForms (W : F.Ends N ε)
    (hz : (P.problem fun l _ => f l).IsSolution (l, A))
    (hL : (P.problem fun l _ => f l).IsLinearization (l, A) L) {K : F.imaginaryForms.jets}
    (h0 : L (0, K) = 0) (hK : F.imaginaryForms.jetValue K ∈ (F.covForms A).topologicalClosure) :
    K = 0 := (exists_and_eq_zero W hz hL).2 K h0 hK

end Family

end FurtherProofs.Orbifold
