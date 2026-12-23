/-
The numbers of solutions of a family of equations and of its image under a symmetry.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.FamilyLimit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SignSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Limits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SolutionFredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.CommonSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Path

/-!
# Signs of symmetries on the numbers of solutions

A symmetry of a four-manifold with ends moves the points of a compact set alone, and the
perturbations of a family are off this set.  The solutions of the family and of its image correspond
to each other.  The metrics and the connections are joined to their images by a path, so the signs
of the solutions differ by the sign of the symmetry.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.SignSystem.number_image`: **the numbers**.
-/

open scoped Manifold ContDiff NNReal Quaternion Topology
open Set Manifold MeasureTheory Filter
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Isomorphisms carry operators with parameters and conditions. -/
private theorem bordered_eq_carried {X Y X' Y' Λ Φ : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X']
    [NormedSpace ℝ X'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    [FiniteDimensional ℝ Φ] {L : Λ × X →L[ℝ] Y × Φ} {L' : Λ × X' →L[ℝ] Y' × Φ} {a : X ≃L[ℝ] X'}
    {b : Y ≃L[ℝ] Y'} (h : ∀ l x, L' (l, a x) = (b (L (l, x)).1, (L (l, x)).2)) :
    bordered L' = carried a b (bordered L) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 := (congrArg (fun y => L' ((Module.finBasis ℝ Λ).equivFunL.symm x.2, y))
    (a.apply_symm_apply x.1)).symm.trans (h _ _)
  exact congrArg (fun v : Y' × Φ => (v.1, (Module.finBasis ℝ Φ).equivFunL v.2)) h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- Numbers of solutions whose signs differ by a common factor. -/
private theorem number_eq_mul {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}
    {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    {P : Problem 𝒯 Λ Φ} {K : Set (Λ × (M → V))}
    {σ σ' : Λ × (M → V) → (Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) → ℤ} {s : ℤ}
    (h : ∀ z ∈ P.solutions K, ∀ L, P.IsLinearization z L → L.IsInvertible → σ' z L = s * σ z L) :
    P.number K σ' = s * P.number K σ := by
  rw [Problem.number, Problem.number, Problem.count, Problem.count, ← smul_eq_mul, smul_finsum]
  refine finsum_congr fun c => ?_
  by_cases hr : P.IsRegular c.out.1
  · obtain ⟨L, hL, hi⟩ := id hr
    rw [if_pos hr, if_pos hr, hL.linearization_eq, h _ c.out.2 L hL hi, smul_eq_mul]
  · rw [if_neg hr, if_neg hr, smul_zero]

/-- Lines of connections are continuous. -/
private theorem continuous_line {K : Set (ℝ × (M → FormSpace))} {A a : M → FormSpace}
    (h2 : MemLp a 2 T.volume) (h4 : MemLp a 4 T.volume) {θ : ℝ → ℝ} (hθ : Continuous θ)
    {f : ℝ → T.FieldSpace K} (hf : ∀ t, (f t).1 = (t, A + θ t • a)) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun s => tendsto_iff_edist_tendsto_0.2 ?_
  have h1 (t : ℝ) : edist (f t) (f s) =
      max (edist t s) (edist (θ t) (θ s) * max (eLpNorm a 2 T.volume) (eLpNorm a 4 T.volume)) := by
    have e1 : (fun x => (A + θ t • a) x - (A + θ s • a) x) = (θ t - θ s) • a := funext fun x => by
      simp [sub_smul]
    show max (edist (f t).1.1 (f s).1.1) (T.sectionDist (f t).1.2 (f s).1.2) = _
    rw [hf, hf]
    refine congrArg (max _) ((MetricFrame.sectionDist_eq (e1 ▸ (h2.const_smul _).1)).trans ?_)
    rw [e1, eLpNorm_const_smul, eLpNorm_const_smul, edist_eq_enorm_sub, mul_max]
  simp only [h1]
  have h6 : Tendsto (fun t => edist (θ t) (θ s)) (𝓝 s) (𝓝 0) :=
    tendsto_iff_edist_tendsto_0.1 (hθ.tendsto s)
  have h7 := (tendsto_iff_edist_tendsto_0.1 (continuous_id.tendsto s)).max
    (ENNReal.Tendsto.mul_const h6 (.inr (max_lt h2.2 h4.2).ne))
  simpa using h7

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The equation where two connections agree. -/
private theorem equation_eq_of_eventuallyEq {G : T.Stretch} {A B : M → FormSpace} {x : M}
    (h : A =ᶠ[𝓝 x] B) : F.theory.equation G A x = F.theory.equation G B x := by
  have h1 : G.components A =ᶠ[𝓝 x] G.components B := h.mono fun y hy => by
    rw [← G.componentMap_apply, ← G.componentMap_apply, hy]
  refine congrArg (WithLp.toLp 2) (congrArg _ (funext fun i => ?_))
  simp only [QuaternionBundle.selfDualCurvature, QuaternionBundle.curvature_congr h1]

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] {C : Set M}

/-- The linearised equation at a connection which is changed where there is no perturbation. -/
private theorem fieldOperator_eq {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {R : Family F Λ} {Q : Perturbation F} {t : Λ} (hQ : Q.toFun = R.term t)
    {A B : M → FormSpace} (hA : F.IsConnection A)
    (hB : F.theory.IsField B) (hAB : ∀ a, F.IsConnection a → Q.toFun (B + a) = Q.toFun (A + a))
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (R.problem fun _ _ => ()).IsLinearization (t, B) L)
    {D : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hD : F.IsDeformation (R.metric t) B D) {c : ℝ≥0} (hc : F.imaginaryForms.IsEmbedded c) :
    (R.problem fun _ _ => ()).fieldOperator (t, B) =
      D + Q.valueDeriv hA hc ∘L F.imaginaryForms.jetValue := by
  rw [hL.fieldOperator_eq hB]
  refine ContinuousLinearMap.ext fun J => MetricBundle.jets_induction (P := fun J =>
    (L (0, J)).1 = D J + Q.valueDeriv hA hc (F.imaginaryForms.jetValue J))
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => Lp.ext ?_) J
  have ha := QuaternionBundle.isConnection_toForm (F := F) hJ.isSmooth
  have h0 : eLpNorm (fun y => toForm (w y)) 2 T.volume ≠ ⊤ := by
    rw [eLpNorm_congr_norm_ae (ae_of_all _ fun x => toForm.norm_map (w x)),
      ← eLpNorm_congr_ae hJ.fst_ae_eq]
    exact Lp.eLpNorm_ne_top _
  filter_upwards [Family.toForm_linearization hQ hB.1 hL hJ, hD J w hJ,
    Perturbation.toForm_valueDeriv (P := Q) hA hc hJ,
    Perturbation.ae_majorant_ne_top (P := Q) ha.1 h0,
    Lp.coeFn_add (D J) (Q.valueDeriv hA hc (F.imaginaryForms.jetValue J))] with x h1 h2 h3 h4 h5
  have h6 := Perturbation.hasDerivAt_toFun hB.1 ha x h4
  simp only [hAB _ (ha.const_smul _)] at h6
  refine toForm.injective (h1.trans ?_)
  rw [h5, Pi.add_apply, map_add, h2, h3, h6.unique (Perturbation.hasDerivAt_toFun hA ha x h4)]

omit [SigmaCompactSpace M] [T2Space M] in
/-- Two families with the same metric and the same perturbation have the same linearised
equation. -/
private theorem fieldOperator_eq_of_agreesAt {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {P : Family F Λ} {P' : Family F Λ'} {l : Λ} {l' : Λ'}
    (h : P.AgreesAt l P' l') {A : M → FormSpace} (hA : F.theory.IsField A)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    {L' : Λ' × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization (l, A) L)
    (hL' : (P'.problem fun _ _ => ()).IsLinearization (l', A) L') :
    (P.problem fun _ _ => ()).fieldOperator (l, A) =
      (P'.problem fun _ _ => ()).fieldOperator (l', A) := by
  obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation l
  rw [hL.fieldOperator_eq hA, hL'.fieldOperator_eq hA]
  refine ContinuousLinearMap.ext fun J => MetricBundle.jets_induction (P := fun J =>
    (L (0, J)).1 = (L' (0, J)).1) (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ =>
      Lp.ext ?_) J
  filter_upwards [Family.toForm_linearization hQ hA.1 hL hJ,
    Family.toForm_linearization (hQ.trans h.2) hA.1 hL' hJ] with x h1 h2
  rw [← h.1] at h2
  exact toForm.injective (h1.trans h2.symm)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {x : ∀ k, (N k).CriticalClass}

/-- The linearised equation at a connection which is a solution off a compact set. -/
private theorem exists_isLinearization {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {R : Family F Λ} (hR : R.IsAdapted W)
    (hN : ∀ k, (N k).term.IsRegular) {t : Λ} (hG : ∀ y, ((R.metric t).toFun y).PosDef)
    {B : M → FormSpace} (hB : F.theory.IsField B) (hBx : B ∈ W.withLimits x) (hC : IsCompact C)
    (h0 : ∀ y ∉ C, (R.problem fun _ _ => ()).equation (t, B) y = 0) :
    ∃ L, (R.problem fun _ _ => ()).IsLinearization (t, B) L ∧ L.IsFredholm := by
  obtain ⟨Q, -, hQ, -⟩ := R.exists_perturbation t
  have h1 : (F.stretch (R.metric t)).values.IsSmooth
      ((R.problem fun _ _ => ()).equation (t, B)) := by
    have hB' := (F.isConnection_components (R.metric t)).2 hB.1
    have h2 := MetricBundle.IsSmooth.add
      ((F.stretch (R.metric t)).isSmooth_selfDualCurvature hB'.1)
      ((Q.stretch R.isCompact_core fun y hy => R.metric_eq_one t hy).isSmooth hB')
    rwa [Q.stretch_toFun, hQ] at h2
  have h2 : MemLp (fun y => ‖(R.problem fun _ _ => ()).equation (t, B) y‖) 2 T.volume :=
    h1.continuous_norm.memLp_of_hasCompactSupport
      (HasCompactSupport.intro hC fun y hy => by rw [h0 y hy, norm_zero])
  obtain ⟨A₀, r, hA₀, hA₀B, h3⟩ := hBx
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨L, hL, hf, -⟩ := W.hasDimension_of_memLp hR hN hA₀ h3 (W.exists_norm_le hA₀ h3)
    (F.imaginaryForms.isEmbedded hS) hB hA₀B hG
      (F.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const)
        ((memLp_norm_iff h1.stronglyMeasurable.aestronglyMeasurable).1 h2)
  exact ⟨L, hL, hf⟩

omit [SigmaCompactSpace M] [J.Boundaryless] [Finite κ] in
/-- The path between two connections which agree off a compact set. -/
private theorem exists_line (hC : IsCompact C) {A A' : M → FormSpace} (hA : F.theory.IsField A)
    (hA' : F.theory.IsField A') (hAA' : ∀ y ∉ C, A' y = A y) (hx : A ∈ W.withLimits x) :
    ∃ B : ℝ → M → FormSpace, B 0 = A ∧ B 1 = A' ∧ F.forms.IsSmoothFamily univ B ∧
      (∀ t, F.theory.IsField (B t)) ∧ (∀ t, ∀ y ∉ C, B t y = A y) ∧
        ∃ f : ℝ → T.FieldSpace {z : ℝ × (M → FormSpace) | z.2 ∈ W.withLimits x}, Continuous f ∧
          ∀ t, (f t).1 = (t, B t) := by
  set a : M → FormSpace := A' - A
  have ha0 (y : M) (hy : y ∉ C) : a y = 0 := sub_eq_zero.2 (hAA' y hy)
  have ha : F.forms.IsSmooth a := hA'.1.1.sub hA.1.1
  have hac : HasCompactSupport a := .intro hC ha0
  let B (t : ℝ) (y : M) : FormSpace := A y + Real.smoothTransition t • a y
  have hBs : F.forms.IsSmoothFamily univ B := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => Real.smoothTransition q.1 :=
      Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
    exact hA.1.1.isSmoothFamily.add fun k => (h1.contMDiffOn.smul
      (ha.isSmoothFamily (U := univ) k)).congr fun _ _ => map_smul _ _ _
  obtain ⟨c', hc'⟩ := hac.norm.exists_bound_of_continuous ha.continuous_norm
  have hab (t : ℝ) (y : M) : ‖Real.smoothTransition t • a y‖ ≤ c' := by
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)).trans
      ((norm_norm _).symm.trans_le (hc' y))
  have hBx (t : ℝ) : B t ∈ W.withLimits x := by
    have h1 (y : M) : B t y - A y = Real.smoothTransition t • a y := add_sub_cancel_left _ _
    obtain ⟨A₀, R, hA₀, h2, h3⟩ := hx
    refine ⟨A₀, R, hA₀, .trans (.of_isNear ⟨?_, c', fun y => (h1 y).symm ▸ hab t y⟩) h2, h3⟩
    simp only [h1]
    exact (ha.memLp 2 hac).const_smul (Real.smoothTransition t)
  refine ⟨B, funext fun y => by simp [B], funext fun y => by simp [B, a], hBs, fun t => ?_,
    fun t y hy => by simp [B, ha0 y hy], fun t => ⟨(t, B t), hBx t⟩,
      continuous_line (ha.memLp 2 hac) (ha.memLp 4 hac) Real.smoothTransition.continuous
        fun _ => rfl, fun _ => rfl⟩
  obtain ⟨c, hc⟩ := hA.2
  refine ⟨⟨hBs.isSmooth (mem_univ t), fun y i => ?_⟩, c + c', fun y =>
    (norm_add_le _ _).trans (add_le_add (hc y) (hab t y))⟩
  simp [B, a, hA.1.2 y i, hA'.1.2 y i]

/-- **The linearised equations along the path.** -/
private theorem exists_hasSymbol {Q : Perturbation F} {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] {P : Family F Λ} (hPC : P.IsOff C) (hC : IsCompact C) {l : Λ}
    {A : M → FormSpace} (hz : (P.problem fun _ _ => ()).IsSolution (l, A)) {R : Family F ℝ}
    (hR : R.IsOver W Q) (hN : ∀ k, (N k).term.IsRegular) (hRt : ∀ t, R.term t = P.term l)
    (hRG : ∀ t, ∀ y ∉ C, (R.metric t).toFun y = (P.metric l).toFun y) {B : ℝ → M → FormSpace}
    (hBs : F.forms.IsSmoothFamily univ B) (hBf : ∀ t, F.theory.IsField (B t))
    (hBC : ∀ t, ∀ y ∉ C, B t y = A y) (hBx : ∀ t, B t ∈ W.withLimits x) :
    (∀ t, ∃ L, (R.problem fun _ _ => ()).IsLinearization (t, B t) L) ∧
      Continuous (fun t => (R.problem fun _ _ => ()).fieldOperator (t, B t)) ∧
      (∀ t, IsFredholm ((R.problem fun _ _ => ()).fieldOperator (t, B t))) ∧
      ∃ b, F.imaginaryForms.IsLowerTerm b ∧ ∀ t, F.imaginaryForms.HasSymbol
        (fun y => metricSymbol ((R.metric t).toFun y)) b
          ((R.problem fun _ _ => ()).fieldOperator (t, B t)) := by
  have hA : F.theory.IsField A := hz.isField
  obtain ⟨Q₁, -, hQ₁, -⟩ := P.exists_perturbation l
  have h1 (t : ℝ) (y : M) (hy : y ∉ C) : (R.problem fun _ _ => ()).equation (t, B t) y = 0 := by
    have e1 : B t =ᶠ[𝓝 y] A := by
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hy] with z hz using hBC t z hz
    have e2 : R.term t (B t) = P.term l A :=
      (congrFun (hRt t) _).trans (hPC.term_eq (hBf t).1 hA.1 (hBC t) l)
    refine Eq.trans ?_ (congrFun hz.equation_eq_zero y)
    exact congrArg₂ (· + ·) ((equation_eq_of_eventuallyEq e1).trans
      (F.equation_congr (hA.1.1.isSmoothAt y) (hRG t y hy))) (congrFun e2 y)
  choose L hL hLf using fun t =>
    exists_isLinearization hR.isAdapted hN (hR.posDef t) (hBf t) (hBx t) hC (h1 t)
  obtain ⟨hm, D, hD, hDs, hDd⟩ := F.exists_contDiff_deformation R.isSmoothFamily_metric
    (R.isCompact_core.union hC) (fun t y hy => R.metric_eq_one t fun h => hy (.inl h)) hBs
      (fun t => (hBf t).1) hA.1 hA.2 fun t y hy => hBC t y fun h => hy (.inr h)
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hc := F.imaginaryForms.isEmbedded hS
  have h2 (t : ℝ) : (R.problem fun _ _ => ()).fieldOperator (t, B t) =
      D t + Q₁.valueDeriv hA.1 hc ∘L F.imaginaryForms.jetValue :=
    fieldOperator_eq (hQ₁.trans (hRt t).symm) hA.1 (hBf t) (fun a ha => by
      rw [hQ₁]
      exact hPC.term_eq ((hBf t).1.add ha) (hA.1.add ha) (fun y hy => by simp [hBC t y hy]) l)
        (hL t) (hDd t) hc
  refine ⟨fun t => ⟨_, hL t⟩, ?_, fun t => ?_, _, (MetricBundle.isLowerTerm_fieldMulL hm).add
    (b' := Q₁.valueDeriv hA.1 hc ∘L F.imaginaryForms.jetValue) ?_, fun t => ?_⟩
  · simp only [h2]
    exact hD.continuous.add continuous_const
  · rw [(hL t).fieldOperator_eq (hBf t)]
    exact (FloerAnalysis.isFredholm_equiv_comp (isFredholm_comp_inr (hLf t)) (.refl ℝ _)
      (ContinuousLinearEquiv.prodUnique ℝ _ Unit)).1
  · obtain ⟨r, -, -, h3⟩ := hR.isAdapted.exists_isSliceTermAfter
    exact F.imaginaryForms.isLowerTerm_comp_jetValue W.isEndSystem.contMDiff
      W.isEndSystem.isCompact_le (W.isEndSystem.isLayered_valueDeriv (Φ := W.toEnd) (R := max 1 r)
        (lt_max_of_lt_left one_pos) (fun k A hA t y ht =>
          (congrFun₂ (hQ₁.trans (hRt 0).symm) A _).trans
            (h3 0 k A hA t y ((le_max_right _ _).trans_lt ht))) hA.1 hc)
  · obtain ⟨hσ, h3⟩ := hDs t
    refine ⟨hσ, ?_⟩
    rwa [h2, ← add_assoc, add_sub_add_right_eq_sub]

/-- **The path from a solution to its image**, together with the linearised equations. -/
private theorem exists_path {Q : Perturbation F} {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] {P : Family F Λ} (hP : P.IsOver W Q) (hPC : P.IsOff C) (hC : IsCompact C)
    (hN : ∀ k, (N k).term.IsRegular) {l : Λ} {A A' : M → FormSpace}
    (hz : (P.problem fun _ _ => ()).IsSolution (l, A)) (hA' : F.theory.IsField A')
    (hAA' : ∀ y ∉ C, A' y = A y) (hx : A ∈ W.withLimits x) {P' : Family F Λ}
    (hG : ∀ y, ((P'.metric l).toFun y).PosDef)
    (hGC : ∀ y ∉ C, (P'.metric l).toFun y = (P.metric l).toFun y) (ht : P'.term l = P.term l) :
    ∃ (R : Family F ℝ) (f : ℝ → T.FieldSpace {z : ℝ × (M → FormSpace) | z.2 ∈ W.withLimits x}),
      R.IsOver W Q ∧ R.AgreesAt 0 P l ∧ R.AgreesAt 1 P' l ∧ Continuous f ∧ (f 0).1 = (0, A) ∧
      (f 1).1 = (1, A') ∧ (∀ t, ∃ L, (R.problem fun _ _ => ()).IsLinearization (f t).1 L) ∧
      Continuous (fun t => (R.problem fun _ _ => ()).fieldOperator (f t).1) ∧
      (∀ t, IsFredholm ((R.problem fun _ _ => ()).fieldOperator (f t).1)) ∧
      ∃ b, F.imaginaryForms.IsLowerTerm b ∧ ∀ t, F.imaginaryForms.HasSymbol (fun y => metricSymbol
        ((1 - Real.smoothTransition t) • (P.metric l).toFun y +
          Real.smoothTransition t • (P'.metric l).toFun y)) b
            ((R.problem fun _ _ => ()).fieldOperator (f t).1) := by
  obtain ⟨R, hR, hRG, hRt⟩ := hPC.exists_path hC hP l hG hGC
  obtain ⟨B, hB0, hB1, hBs, hBf, hBC, f, hf, hfB⟩ := exists_line hC hz.isField hA' hAA' hx
  have hBx (t : ℝ) : B t ∈ W.withLimits x := by
    have h1 := (f t).2
    rwa [mem_ofPred_eq, hfB] at h1
  have h1 := exists_hasSymbol hPC hC hz hR hN hRt (fun t y hy => by
    rw [hRG, hGC y hy, ← add_smul, sub_add_cancel, one_smul]) hBs hBf hBC hBx
  simp only [← hfB, hRG] at h1
  exact ⟨R, f, hR, ⟨MetricFrame.Stretch.ext (funext fun y => by simp [hRG]), hRt 0⟩,
    ⟨MetricFrame.Stretch.ext (funext fun y => by simp [hRG]), (hRt 1).trans ht.symm⟩, hf,
      (hfB 0).trans (by rw [hB0]), (hfB 1).trans (by rw [hB1]), h1⟩

namespace QuaternionBundle.Ends.SignSystem

variable {Q : Perturbation F} {k : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2}
  {o₀ : ∀ k, (N k).Signs} (σ : W.SignSystem Q k d o₀) {Λ : Type} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ} (hP : P.IsOver W Q) (hPC : P.IsOff C)
  (hC : IsCompact C) {r : Equiv.Perm M} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  (h : F.IsSymmetry (fun _ : Λ => r) (fun _ => U) C) {s : ℤ}
  (hs : (h.isEquivalence 0 hC).HasSign s) (hN : ∀ k, (N k).term.IsRegular)
include hs hN

/-- **The orientations at a solution and at its image** differ by the sign of the symmetry. -/
theorem isTurned_image {l : Λ} {A : M → FormSpace} (hA : A ∈ W.withLimits x)
    (hz : (P.problem fun _ _ => ()).IsSolution (l, A))
    (hA' : (h.isEquivalence 0 hC).carry A ∈ W.withLimits x)
    (hI : (h.isEquivalence 0 hC).IsImage (P.problem fun _ _ => ())
      ((P.image hPC h hC).problem fun _ _ => ()))
    (hc : ∀ y, Continuous fun l => (P.metric l).toFun y)
    (hc' : ∀ y, Continuous fun l => ((P.image hPC h hC).metric l).toFun y) :
    (σ.signs hP x).IsTurned (σ.signs (Family.IsOver.image hPC h hC hP) x)
      (⟨(l, A), hA⟩ : T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ W.withLimits x})
      (⟨(l, (h.isEquivalence 0 hC).carry A), hA'⟩ :
        T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ W.withLimits x})
      (hI.transfer hc hc').jets ((hI.transfer hc hc').values l) s := by
  set h0 := h.isEquivalence 0 hC
  have hA0 := h0.isField_carry.2 hz.isField
  obtain ⟨R, f, hR, hR0, hR1, hf, hf0, hf1, hL, hD, hDf, b, hb, hDb⟩ := exists_path hP hPC hC hN hz
    hA0 (fun y hy => (h0.carry_eq hy).trans (congrArg A (h.apply_eq 0 hy))) hA
      (P' := P.image hPC h hC) (Family.posDef_image h hC hPC l)
        (fun y hy => Family.metric_image_toFun hPC h hC hy (hP.posDef l y)) rfl
  set S := hI.transfer hc hc'
  obtain ⟨L, hL', -⟩ := exists_isLinearization hP.isAdapted hN (hP.posDef l) hz.isField hA hC
    fun y _ => congrFun hz.equation_eq_zero y
  have hL'' : ((P.image hPC h hC).problem fun _ _ => ()).IsLinearization (l, h0.carry A)
    (S.isomorphism.operators l L) := (S.isomorphism.isLinearization_pairs_iff hz).2 hL'
  have h1 (J : F.imaginaryForms.jets) :
      ((P.image hPC h hC).problem fun _ _ => ()).fieldOperator (l, h0.carry A) (S.jets J) =
        S.values l ((P.problem fun _ _ => ()).fieldOperator (l, A) J) := by
    rw [hL'.fieldOperator_eq hz.isField, hL''.fieldOperator_eq hA0]
    exact congrArg Prod.fst (S.isomorphism.operators_apply l L 0 J)
  have e0 : (R.problem fun _ _ => ()).fieldOperator (f 0).1 =
      (P.problem fun _ _ => ()).fieldOperator (l, A) := by
    obtain ⟨L₀, hL₀⟩ := hL 0
    rw [hf0] at hL₀ ⊢
    exact fieldOperator_eq_of_agreesAt hR0 hz.isField hL₀ hL'
  have e1 : (R.problem fun _ _ => ()).fieldOperator (f 1).1 =
      ((P.image hPC h hC).problem fun _ _ => ()).fieldOperator (l, h0.carry A) := by
    obtain ⟨L₁, hL₁⟩ := hL 1
    rw [hf1] at hL₁ ⊢
    exact fieldOperator_eq_of_agreesAt hR1 hA0 hL₁ hL''
  let o := (σ.signs hR x).comap hf
  obtain ⟨s', -, hs'⟩ := o.exists_isTurned o (z := 0) (z' := 1) (a := S.jets) (b := S.values l)
    (fun J => (congrArg (fun D : F.imaginaryForms.jets →L[ℝ] _ => D (S.jets J)) e1).trans
      ((h1 J).trans (congrArg (fun D : F.imaginaryForms.jets →L[ℝ] _ => S.values l (D J)) e0.symm)))
        (hDf 0)
  obtain rfl := hs (P.metric l) (hP.posDef l)
    (fun t => (R.problem fun _ _ => ()).fieldOperator (f t).1) b o S.jets (S.values l)
      (fun y => hI.value l y) s' hD hDf hb hDb hs' (hI.isMotion hc hc' l) (hI.toForm_value l)
  refine ⟨h1, fun {p q S'} hS' hSi => ?_⟩
  have h2 : (σ.signs hR x).sign (f 1) (carried S.jets (S.values l) S') =
    s' * (σ.signs hR x).sign (f 0) S' := hs'.sign_carried (hS'.trans e0.symm) hSi
  have e2 := congrArg (fun y => (σ.signs hR x).sign y S') (Subtype.ext hf0 : f 0 = ⟨(0, A), hA⟩)
  have e3 := congrArg (fun y => (σ.signs hR x).sign y (carried S.jets (S.values l) S'))
    (Subtype.ext hf1 : f 1 = ⟨(1, h0.carry A), hA'⟩)
  exact (σ.sign_eq hR _ hR1 x hA' _).symm.trans (e3.symm.trans (h2.trans (congrArg (s' * ·)
    (e2.trans (σ.sign_eq hR hP hR0 x hA _)))))

/-- The signs of regular solutions which correspond. -/
private theorem sgn_image {l : Λ} {A : M → FormSpace} (hA : A ∈ W.withLimits x)
    (hz : (P.problem fun _ _ => ()).IsSolution (l, A))
    (hA' : (h.isEquivalence 0 hC).carry A ∈ W.withLimits x)
    (hI : (h.isEquivalence 0 hC).IsImage (P.problem fun _ _ => ())
      ((P.image hPC h hC).problem fun _ _ => ()))
    (hc : ∀ y, Continuous fun l => (P.metric l).toFun y)
    (hc' : ∀ y, Continuous fun l => ((P.image hPC h hC).metric l).toFun y)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization (l, A) L) (hi : L.IsInvertible) :
    (σ.signs (Family.IsOver.image hPC h hC hP) x).sgn (l, (h.isEquivalence 0 hC).carry A)
      ((hI.transfer hc hc').isomorphism.operators l L) = s * (σ.signs hP x).sgn (l, A) L := by
  have h1 := bordered_eq_carried ((hI.transfer hc hc').isomorphism.operators_apply l L)
  have h2 := (σ.isTurned_image hP hPC hC h hs hN hA hz hA' hI hc hc').sign_carried
    ((corner_bordered L).trans (Family.fst_comp_eq_fieldOperator hL hz.isField))
      (isInvertible_bordered hi)
  have h3 := congrArg ((σ.signs (Family.IsOver.image hPC h hC hP) x).sign
    ⟨(l, (h.isEquivalence 0 hC).carry A), hA'⟩) h1
  have h4 : (σ.signs hP x).sgn (l, A) L = (σ.signs hP x).sign ⟨(l, A), hA⟩ (bordered L) :=
    dif_pos hA
  exact (dif_pos hA').trans ((h3.trans h2).trans (congrArg (s * ·) h4.symm))

/-- **The numbers of solutions of a family and of its image** differ by the sign of the symmetry. -/
theorem number_image (V : Set Λ) (x : ∀ k, (N k).CriticalClass) :
    σ.number (Family.IsOver.image hPC h hC hP) V x = s * σ.number hP V x := by
  have hI := Family.isImage hPC hC h hP.posDef (c := fun _ _ => ()) (c' := fun _ _ => ())
    fun _ _ => rfl
  have hc (y : M) : Continuous fun l => (P.metric l).toFun y :=
    continuous_matrix fun i j => (P.isSmoothFamily_metric.contDiff y i j).continuous
  have hc' (y : M) : Continuous fun l => ((P.image hPC h hC).metric l).toFun y :=
    continuous_matrix fun i j =>
      ((P.image hPC h hC).isSmoothFamily_metric.contDiff y i j).continuous
  obtain ⟨R, hR⟩ := QuaternionBundle.IsSymmetry.exists_apply_map_eq (l := 0) h hC W
  have hcond : F.theory.IsCondition fun (_ : Λ) (_ : M → FormSpace) => () :=
    F.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const
  have h1 := hI.number_eq hc hc' hR (W := W) (W' := W) (x := x) (V := V)
    (sgn := (σ.signs (Family.IsOver.image hPC h hC hP) x).sgn) fun z hz w hw h1 h2 =>
      ((σ.isCoherent (Family.IsOver.image hPC h hC hP)).isInvariant x).sgn_eq hcond hz.1.isField
        hw.1.isField hz.2.1 hw.2.1 h1 h2
  exact h1.symm.trans (number_eq_mul fun z hz L hL hi => σ.sgn_image hP hPC hC h hs hN hz.2.1 hz.1
    (((h.isEquivalence 0 hC).carry_mem_withLimits hR).2 hz.2.1) hI hc hc' hL hi)

end QuaternionBundle.Ends.SignSystem

end FurtherProofs.InstantonKnot
