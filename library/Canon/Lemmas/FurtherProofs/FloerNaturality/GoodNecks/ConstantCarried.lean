/-
A functional carried by a constant sheet of a disc on the torus side of the neck.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.CarriedTwice
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.ConstantLine
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.FullBlock
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.LineEdges
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.ModelSheets
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.TurnedLine

/-!
# Functionals carried by a constant sheet

Let one sheet of a disc of the split path be constant at the crossing of the two coordinate circles
of the torus.  The linearised equation on the motions of this sheet is the equation of holomorphic
functions, with edge values on two lines turned against each other, and is onto.  So a functional
that annihilates the range of the linearised equation is not carried by the sheet.

## Main results

* `FurtherProofs.FloerNaturality.IsSheetReading.fderiv_frameExpr_line`: the linearised equation on
  the motions of a constant sheet.
* `FurtherProofs.FloerNaturality.eq_zero_of_constantSheet`: such a functional is zero.
-/

open MeasureTheory Set Filter Topology SymmetricProductSpace HeegaardFloer Metric
open FloerAnalysis FloerAnalysis.GLUB FloerAnalysis.TR FloerAnalysis.Stab
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A functional that kills a block kills the blocks inside it. -/
theorem KillsBlock.comp {E E₁ E₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {l : Lp E p (volume.restrict strip) →L[ℝ] ℝ}
    {F : ℝ × ℝ → E₁ →L[ℝ] E} {F' : ℝ × ℝ → E₂ →L[ℝ] E} {q : ℝ × ℝ} (h : KillsBlock l F q)
    {O : Set (ℝ × ℝ)} (hO : O ∈ 𝓝 q) {B : E₂ →L[ℝ] E₁} (hF : ∀ q' ∈ O, ∀ a, F' q' a = F q' (B a)) :
    KillsBlock l F' q := by
  obtain ⟨N, hN, hl⟩ := h
  refine ⟨N ∩ O, inter_mem hN hO, fun f hf hc hs hm => ?_⟩
  have heq : (fun q => F' q (f q)) = fun q => F q (B (f q)) := funext fun q' => by
    by_cases hq' : q' ∈ tsupport f
    · exact hF q' (hs hq').2 _
    · simp only [image_eq_zero_of_notMem_tsupport hq', map_zero]
  have hm' := heq ▸ hm
  rw [MemLp.toLp_congr hm hm' (.of_forall fun q => congrFun heq q)]
  exact hl _ (B.continuous.comp hf) (hc.comp_left (map_zero B))
    ((tsupport_comp_subset (map_zero B) f).trans (hs.trans inter_subset_left)) hm'

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {m : ℕ}
  {J : EndomorphismPath 𝓘(ℝ, Fin (m + 1) → ℂ) (SymmetricProductSpace S (m + 1))}
  {φ : OpenPartialHomeomorph (SymmetricProductSpace S m) (Fin m → ℂ)}
  {ψ : OpenPartialHomeomorph S ℂ}
  {K : ℝ × (Fin m → ℂ) × ℂ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)} {p : ℝ≥0∞}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (m + 1))}
  {v : ℝ × ℝ → SymmetricProductSpace S m} {b : ℝ × ℝ → S} {O : Set (ℝ × ℝ)} [Fact (1 ≤ p)]
  {Tα Tβ : Set (SymmetricProductSpace S (m + 1))} {x y : SymmetricProductSpace S (m + 1)}
  {Φ : (ℝ × ℝ) × (Fin (m + 1) → ℂ) → SymmetricProductSpace S (m + 1)}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S (m + 1) → Fin (m + 1) → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin (m + 1) → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S (m + 1))} {ρ R : ℝ} {ξ : StripSections (m + 1) p}
  {e : S} {H : ℝ × ℝ → ℂ →L[ℝ] (Fin (m + 1) → ℂ)}

/-- The coordinate of a constant sheet as a linear automorphism of `ℂ` that commutes with `i`. -/
theorem IsSheetReading.exists_lineFrame_eq (h : IsSheetReading J (stripForm u) φ ψ K v b O)
    (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hsec : IsSectionOf Φ ρ ξ u) (he : e ∈ ψ.source)
    (hb : ∀ q ∈ O, b q = e) (hH : ∀ q ∈ O, ∀ τ : ℂ,
      fibreDeriv Φ (q, CR.rep ξ q) (H q τ) = appendDeriv (v q, e) (0, τ)) :
    ∃ B : ℂ ≃L[ℝ] ℂ, (∀ τ, B (Complex.I * τ) = Complex.I * B τ) ∧ ∀ q ∈ O, ∀ τ,
      lineFrame Ψ (tupleOf φ ψ) (fun q => (φ (v q), ψ (b q))) q τ = H q (B τ) := by
  have hψ := h.isBlockChart.mdifferentiable.2
  have ht := ψ.map_source he
  set L : ℂ →L[ℝ] ℂ := flatDeriv ψ.symm (ψ e) with hL
  refine ⟨(LinearEquiv.ofInjectiveEndo (L : ℂ →ₗ[ℝ] ℂ)
    (hψ.symm.mfderiv_bijective ht).1).toContinuousLinearEquiv, fun τ =>
      flatDeriv_symm_I_mul h.isBlockChart.point_mem ht τ, fun q hq τ => ?_⟩
  refine (hΦ.isInvertible _ (hΦ.rep_mem_source hsec (openStrip_subset_strip
    (h.isReading.subset hq)))).injective ?_
  refine (h.fibreDeriv_lineFrame hΦ hsec hq τ).trans ?_
  rw [hb q hq]
  exact (hH q hq _).symm

/-- **The linearised equation on a constant sheet** is the equation of holomorphic functions, where
the path does not depend on the coordinate of the sheet. -/
theorem IsSheetReading.fderiv_frameExpr_line (h : IsSheetReading J (stripForm u) φ ψ K v b O)
    (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hsec : IsSectionOf Φ ρ ξ u) (he : e ∈ ψ.source)
    (hb : ∀ q ∈ O, b q = e)
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ φ.target, ∀ τ ∈ ψ.target, K (s, a, τ) = K (s, a, ψ e))
    (hH : ∀ q ∈ O, ∀ τ : ℂ,
      fibreDeriv Φ (q, CR.rep ξ q) (H q τ) = appendDeriv (v q, e) (0, τ)) {q : ℝ × ℝ} (hq : q ∈ O)
    (heq : flatDeriv (E := Fin (m + 1) → ℂ) (stripForm u) q (1, 0) +
      flatPath J q.1 (stripForm u q) (flatDeriv (stripForm u) q (0, 1)) = 0)
    (hG : DifferentiableAt ℝ (frameExpr Φ J q)
      (CR.rep ξ q, fderiv ℝ (CR.rep ξ) q (1, 0), fderiv ℝ (CR.rep ξ) q (0, 1))) {g : ℝ × ℝ → ℂ}
    (hg : DifferentiableAt ℝ g q) :
    fderiv ℝ (frameExpr Φ J q)
        (CR.rep ξ q, fderiv ℝ (CR.rep ξ) q (1, 0), fderiv ℝ (CR.rep ξ) q (0, 1))
        (H q (g q), fderiv ℝ (fun q => H q (g q)) q (1, 0),
          fderiv ℝ (fun q => H q (g q)) q (0, 1)) =
      H q (fderiv ℝ g q (1, 0) + Complex.I * fderiv ℝ g q (0, 1)) := by
  obtain ⟨B, hBI, hB⟩ := h.exists_lineFrame_eq hΦ hsec he hb hH
  have hO := h.isReading.isOpen
  have hBs : ∀ τ, B.symm (Complex.I * τ) = Complex.I * B.symm τ := fun τ =>
    B.injective (by rw [hBI, B.apply_symm_apply, B.apply_symm_apply])
  have hHl : ∀ q ∈ O, ∀ τ, H q τ = readingFrame Ψ (tupleOf φ ψ) (fun q => (φ (v q), ψ (b q))) q
      (0, B.symm τ) := fun q hq τ => by
    rw [← B.apply_symm_apply τ, ← hB q hq, B.symm_apply_apply]
    rfl
  set η : ℝ × ℝ → (Fin m → ℂ) × ℂ := fun q => (0, B.symm (g q)) with hη
  have hd : HasFDerivAt η ((0 : ℝ × ℝ →L[ℝ] (Fin m → ℂ)).prod
      ((B.symm : ℂ →L[ℝ] ℂ).comp (fderiv ℝ g q))) q :=
    (hasFDerivAt_const _ q).prodMk ((B.symm : ℂ →L[ℝ] ℂ).hasFDerivAt.comp q hg.hasFDerivAt)
  have hev : (fun q => H q (g q)) =ᶠ[𝓝 q] fun q =>
      readingFrame Ψ (tupleOf φ ψ) (fun q => (φ (v q), ψ (b q))) q (η q) :=
    eventually_of_mem (hO.mem_nhds hq) fun q' hq' => hHl q' hq' _
  rw [hev.fderiv_eq, hHl q hq, hHl q hq]
  refine (h.isReading.fderiv_frameExpr hΦ hsec hq hd.differentiableAt
    (h.isReading.equation hq heq) hG).trans (congrArg _ ?_)
  have hz : (φ (v q), ψ (b q)) ∈ φ.target ×ˢ ψ.target :=
    ⟨φ.map_source (h.mem q hq).1, ψ.map_source (h.mem q hq).2.1⟩
  -- the family does not depend on the coordinate of the sheet
  have h0 : fderiv ℝ (blockPath K) (q.1, (φ (v q), ψ (b q))) (0, η q) = 0 := by
    have h1 := ((h.isReading.contDiffAt_path q hq).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasDerivAt (fun r : ℝ => (q.1, (φ (v q), ψ (b q))) + r • ((0 : ℝ), η q))
        ((0 : ℝ), η q) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), η q)).const_add
        (q.1, (φ (v q), ψ (b q)))
    have h3 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := blockPath K)
      (f := fun r : ℝ => (q.1, (φ (v q), ψ (b q))) + r • ((0 : ℝ), η q)) (by simpa using h1) h2
    refine h3.unique ((hasDerivAt_const (0 : ℝ)
      (blockPath K (q.1, (φ (v q), ψ (b q))))).congr_of_eventuallyEq ?_)
    have h4 : Tendsto (fun r : ℝ => ψ (b q) + r • B.symm (g q)) (𝓝 0) (𝓝 (ψ (b q))) := by
      have : Continuous fun r : ℝ => ψ (b q) + r • B.symm (g q) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [h4.eventually (ψ.open_target.mem_nhds hz.2)] with r hr
    have h5 : (q.1, (φ (v q), ψ (b q))) + r • ((0 : ℝ), η q) =
        (q.1, φ (v q), ψ (b q) + r • B.symm (g q)) := by simp [hη]
    have hs := Ioo_subset_Icc_self (h.isReading.subset hq).1
    rw [Function.comp_apply, h5, blockPath, blockPath, hK _ hs _ hz.1 _ hr, hK _ hs _ hz.1 _ hz.2]
  rw [h0, hd.fderiv]
  simp [blockPath, Scaling.mulI, hBs]

section Model

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {A' : AnalyticData (modelDiagram D c hc hdis)} {J' : A'.PathsOf}
  {x y : (modelDiagram D c hc hdis).Generator}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin (D.d + 1) → ℂ) → SymmetricProductSpace (ModelSurface c) (D.d + 1)}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace (ModelSurface c) (D.d + 1) → Fin (D.d + 1) → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin (D.d + 1) → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  {ρ R : ℝ} {ξ : StripSections (D.d + 1) p}
  {l : Lp (Fin (D.d + 1) → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}

/-- **No functional is carried by a constant sheet** at the crossing of the two coordinate circles
of the torus, if it annihilates the range of the linearised equation. -/
theorem eq_zero_of_constantSheet (hp : 2 < p) (hp' : p ≠ ⊤) {A : AnalyticData D}
    (hAV : ∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∉ oldCore c) →
      x ∈ A.nearDiagonal) {χ : ModelSurface c → ℝ} (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ e ∉ torusCore c, χ e = 0)
    (hχ1 : ∀ᶠ e in 𝓝 (newMap c (AngleTorus.mk 1 1)), χ e = χ (newMap c (AngleTorus.mk 1 1)))
    {J : A.PathsOf}
    (hP : J'.1 = splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J.1)
    (hu : IsDisc A' J' x y u)
    (hΦ : IsDiscChart (X := SymmetricProductSpace (ModelSurface c) (D.d + 1))
      (lowerTorus (modelDiagram D c hc hdis)) (upperTorus (modelDiagram D c hc hdis))
      x.1 y.1 Φ Ψ V W ρ R) (hsec : IsSectionOf Φ ρ ξ u)
    (hl : ∀ ξ', l (linearisation Φ (splitPath (oldPiece c) (isOpen_torusBand c)
      (disjoint_oldPiece_torusBand c) χ J.1) ξ ξ') = 0)
    (he : ∀ z, newMap c (AngleTorus.mk 1 1) ∈ points (u z)) {E : Set (ℝ × ℝ)} (hE : volume E = 0)
    (hnd : ∀ q ∈ openStrip \ E, (points (stripForm u q)).Nodup) {q : ℝ × ℝ} (hq : q ∈ openStrip \ E)
    (hcar : IsCarried Φ (CR.rep ξ) (stripForm u) l q (newMap c (AngleTorus.mk 1 1))) : l = 0 := by
  set e := newMap c (AngleTorus.mk 1 1) with hedef
  have heT : e ∈ torusSide c := mem_image_of_mem _ fun ⟨z, hz, hze⟩ =>
    (mk_notMem_torusCoord_source 1).1 (hze ▸ (torusCoordinates.coord 0).map_target
      (torusCoordinates_target.ge (closedBall_subset_ball (by norm_num) hz)))
  have hs := IsOpenStripSolution.of_isHolomorphicDisk J'.2.1 hu.1 hu.2
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) ∞
      (M' := SymmetricProductSpace (ModelSurface c) (D.d + 1)) (stripForm u) openStrip := hs.smooth
  have hmem : ∀ q, e ∈ points (stripForm u q) := fun q => by
    unfold stripForm diskExtension
    split_ifs <;> exact he _
  have hξ : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip := contDiffOn_rep hΦ hsec hs.smooth
  obtain ⟨H, hHc, ⟨C, hHC⟩, hHs, hHd, hH⟩ :=
    exists_constantLine (S := ModelSurface c) (u := u) hΦ hsec hξ he
  -- the reading near a point
  have hread : ∀ q ∈ openStrip \ E, ∃ (φ : OpenPartialHomeomorph
      (SymmetricProductSpace (ModelSurface c) D.d) (Fin D.d → ℂ))
      (ψ : OpenPartialHomeomorph (ModelSurface c) ℂ)
      (K : ℝ × (Fin D.d → ℂ) × ℂ → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) (O : Set (ℝ × ℝ))
      (v : ℝ × ℝ → SymmetricProductSpace (ModelSurface c) D.d) (b : ℝ × ℝ → ModelSurface c),
      IsSheetReading (splitPath (oldPiece c) (isOpen_torusBand c)
        (disjoint_oldPiece_torusBand c) χ J.1) (stripForm u) φ ψ K v b O ∧ q ∈ O ∧ e ∈ ψ.source ∧
      (∀ q ∈ O, b q = e) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ φ.target, ∀ τ ∈ ψ.target,
        K (s, a, τ) = K (s, a, ψ e) := by
    intro q hq
    obtain ⟨φ, ψ, K, O, v, b, hr, hqO, hbq, hK⟩ := exists_isSheetReading_of_nodup hc hAV hχ hχI
      hχ0 J hsm hq.1 (hnd q hq) (hmem q) heT
    have heψ : e ∈ ψ.source := hbq ▸ (hr.mem q hqO).2.1
    refine ⟨φ, ψ, K, O, v, b, hr, hqO, heψ, fun q' hq' => ?_, hK hχ1⟩
    obtain ⟨h1, h2, h3⟩ := hr.mem q' hq'
    have h4 := hmem q'
    rw [← h3, points_appendPoint, Multiset.mem_cons] at h4
    exact (h4.resolve_right (hr.isBlockChart.notMem _ h1 _ heψ)).symm
  generalize splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J.1 = P
    at hP hl hread
  subst hP
  have hval : ∀ {φ : OpenPartialHomeomorph
      (SymmetricProductSpace (ModelSurface c) D.d) (Fin D.d → ℂ)}
      {ψ : OpenPartialHomeomorph (ModelSurface c) ℂ}
      {K : ℝ × (Fin D.d → ℂ) × ℂ → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)} {O : Set (ℝ × ℝ)}
      {v : ℝ × ℝ → SymmetricProductSpace (ModelSurface c) D.d} {b : ℝ × ℝ → ModelSurface c},
      IsSheetReading J'.1 (stripForm u) φ ψ K v b O → (∀ q ∈ O, b q = e) → ∀ q ∈ O, ∀ τ : ℂ,
        fibreDeriv Φ (q, CR.rep ξ q) (H q τ) = appendDeriv (v q, e) (0, τ) :=
    fun hr hb q hq τ => hH q (openStrip_subset_strip (hr.isReading.subset hq)) _
      (hb q hq ▸ (hr.mem q hq).2.2) τ
  have hk : KillsBlock l H q := by
    refine killsBlock_of_turnedLine (D := modelDiagram D c hc hdis) hp hp' hu hΦ hsec hl hHc hHC
      hHs hHd (fun t => ?_) (fun t => ?_) hE (fun q hq g hg => ?_) hq.1
    · obtain ⟨x', hx'⟩ := exists_appendPoint_eq (hmem (0, t))
      exact (realVectors_of_constantLine hΦ hsec hu.1 t _ x').1 hx' (hH _ (by simp [strip]) _ hx' _)
    · obtain ⟨x', hx'⟩ := exists_appendPoint_eq (hmem (1, t))
      exact (realVectors_of_constantLine hΦ hsec hu.1 t _ x').2 hx' (hH _ (by simp [strip]) _ hx' _)
    · obtain ⟨φ, ψ, K, O, v, b, hr, hqO, heψ, hb, hK⟩ := hread q hq
      exact hr.fderiv_frameExpr_line hΦ hsec heψ hb hK (hval hr hb) hqO
        (flat_equation_of_isHolomorphicDisk J'.2.1.1 hu.2 hq.1.1)
        (hasFDerivAt_frameExpr (D := modelDiagram D c hc hdis) hΦ hsec hq.1 _).differentiableAt hg
  obtain ⟨φ, ψ, K, O, v, b, hr, hqO, heψ, hb, -⟩ := hread q hq
  obtain ⟨B, -, hB⟩ := hr.exists_lineFrame_eq hΦ hsec heψ hb (hval hr hb)
  rw [← hb q hqO] at hcar
  exact eq_zero_of_killsBlock (D := modelDiagram D c hc hdis) hp hp' hu hΦ hsec hl hq.1
    (hr.killsBlock_id hΦ hsec hqO ((hr.isCarried_iff hΦ hsec hqO).1 hcar)
      (hk.comp (hr.isReading.isOpen.mem_nhds hqO) (B := B) hB))

end Model

end FurtherProofs.FloerNaturality

end
