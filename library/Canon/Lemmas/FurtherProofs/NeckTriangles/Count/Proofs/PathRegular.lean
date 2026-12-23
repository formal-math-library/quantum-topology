/-
The regularity of the discs of a long neck with a constant part.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.CrossRegion
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.GeneratorFactor
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.PairChart
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.Equation
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.TorusDiscs
import Canon.Lemmas.FurtherProofs.NeckTriangles.MarkCutoffs

/-!
# Regular discs of a long neck

A disc of a path of a long neck that is the pair of a regular disc of the surface and a constant
crossing of the circles of the torus is regular, and so is the pair of a constant generator of the
surface and an injective holomorphic disc of the torus.

## Main results

* `FurtherProofs.NeckTriangles.IsNeckTriple.isRegularDisc_of_const_torus`: the first case.
* `FurtherProofs.NeckTriangles.IsNeckTriple.isRegularDisc_of_const_surface`: the second one.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FloerTheory.TorusTwist

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)}
  {ρ t : ℝ} {χ : AngleTorus → ℝ} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {e : C(closedBall (0 : ℂ) 1, AngleTorus)}
  {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hu : IsPairDisc Θ u e u') {i j : Fin 3} (hij : i < j) {p : ℝ≥0∞} [Fact (1 ≤ p)]
include h hu hij

/-- **A regular disc of the surface with a constant crossing of the torus** is regular. -/
theorem IsNeckTriple.isRegularDisc_of_const_torus (hρ : ρ ≤ 2 * T.radius) (hp : 2 < p) (hp' : p ≠ ⊤)
    {q : AngleTorus} (hi : q ∈ range (T.circle i)) (hj : q ∈ range (T.circle j))
    (he : ∀ z, e z = q) {x y : SymmetricProductSpace D.Surface D.d}
    (hW : IsWhitneyDisk (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x y u)
    (hreg : TR.IsRegularDisc p (J i j) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      x y u) :
    TR.IsRegularDisc p (J' i j)
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j))
      (Θ (sumTuple x q)) (Θ (sumTuple y q)) u' := by
  obtain ⟨Δ₁⟩ := (torusMultiDiagram (by norm_num) T.isTorusSystem).nonempty_multiAnalyticData
  set A := Δ₁.pairData i j hij.ne
  set g : ((torusMultiDiagram (by norm_num) T.isTorusSystem).pair i j hij.ne).Generator :=
    ⟨pointDiffeo.symm q, mem_torus_iff_pointDiffeo.2 (by rwa [pointDiffeo.apply_symm_apply]),
      mem_torus_iff_pointDiffeo.2 (by rwa [pointDiffeo.apply_symm_apply])⟩
  obtain ⟨F, hsrc, hval, hF, hF', hJF⟩ := exists_pairChart h.contMDiffOn h.contMDiffOn_symm
  have hJ : (Δ.pairData i j hij.ne).IsPath (J i j) :=
    haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    (S.regular_path i j hij).path
  have hgq : pointDiffeo g.1 = q := pointDiffeo.apply_symm_apply q
  -- the cut-off is one near the crossing
  set N := crossNbhd (3 / 2) \ markDiscs T.mark ρ
  have hN : IsOpen N := (isOpen_crossNbhd _).sdiff (isCompact_markDiscs _ _).isClosed
  have hqs : ∀ z, sumTuple (u z) q ∈ Θ.source := fun z => he z ▸ hu.mem_source z
  have hqN : q ∈ N := ⟨crossNbhd_mono (by norm_num) (h.mem_crossNbhd (hqs ⟨0, by simp⟩)), fun hm =>
    disjoint_left.1 (T.markDiscs_disjoint i)
      (image_mono (iUnion_mono fun i => closedBall_subset_closedBall hρ) hm) hi⟩
  set U := F.source ∩ {r | pointDiffeo r.2 ∈ N}
  have hU : IsOpen U :=
    F.open_source.inter (hN.preimage (pointDiffeo.continuous.comp continuous_snd))
  have hmem : ∀ z, (u z, g.1) ∈ U := fun z =>
    ⟨(hsrc _).2 (by rw [hgq]; exact hqs z), show pointDiffeo g.1 ∈ N by rwa [hgq]⟩
  have hone : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ U, ∀ (α : Fin D.d → ℂ) (τ : Fin 1 → ℂ),
      J' i j s (F r) (mfderiv ((𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ) F r
          ((α, τ) : (Fin D.d → ℂ) × (Fin 1 → ℂ))) =
        mfderiv ((𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ) F r
          ((J i j s r.1 α, Complex.I • τ) : (Fin D.d → ℂ) × (Fin 1 → ℂ)) := fun s hs r hr α τ => by
    have := hJF χ _ _ (h.structure_path i j hij s hs).intertwines r hr.1 α τ
    rw [h.cutoff_eq_one _ hr.2.1 hr.2.2, scaleToI_one_of_isPath hJ hs] at this
    exact this
  have key := isRegularDisc_prod_generator
    (D := (torusMultiDiagram (by norm_num) T.isTorusSystem).pair i j hij.ne)
    (A := A.toNearlySymmetricData) (d := D.d + 1) rfl hp hp' A.isPath_complexStructurePath g hJ.1
    hreg hF hF' (h.path i j hij).1 hU inter_subset_left
    (Tα := torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
    (Tβ := torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j))
    (hW.1 ⟨-Complex.I, by simp⟩ rfl ▸ hmem _) (hW.2.1 ⟨Complex.I, by simp⟩ rfl ▸ hmem _) hmem
    (fun r hr => ?_) (fun r hr => ?_)
    (fun s hs r hr => ⟨Scaling.mulI (Fin 1 → ℂ), hone s hs r hr⟩) (fun s hs τ => ?_) (u := u')
    fun z => ?_
  · rw [hval, hgq, hval, hgq] at key
    exact key
  · rw [hval]
    exact (h.apply_mem_torus_iff ((hsrc r).1 hr.1) i).trans (and_congr_right'
      (mem_torus_iff_pointDiffeo (γ := fun _ => range (T.circle i))).symm)
  · rw [hval]
    exact (h.apply_mem_torus_iff ((hsrc r).1 hr.1) j).trans (and_congr_right'
      (mem_torus_iff_pointDiffeo (γ := fun _ => range (T.circle j))).symm)
  · have hr : (stripForm u s, g.1) ∈ U := by
      simp only [stripForm, diskExtension]
      split_ifs <;> exact hmem _
    exact (hone s.1 hs.1 _ hr 0 τ).trans (congrArg (fun α : Fin D.d → ℂ =>
      mfderiv ((𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ) F
        (stripForm u s, g.1) ((α, Complex.I • τ) : (Fin D.d → ℂ) × (Fin 1 → ℂ)))
      (map_zero (J i j s.1 (stripForm u s))))
  · rw [hval, hgq, hu.apply, he]

/-- Along a disc of the torus scaling does not change the structures of the path. -/
theorem IsNeckTriple.scaleToI_path_eq (hρ : ρ ≤ 2 * T.radius) (he : T.IsDisc i j e) {s : ℝ × ℝ}
    (hs : s ∈ strip) (x : SymmetricProductSpace D.Surface D.d) :
    Scaling.scaleToI (χ (stripForm e s)) (Scaling.modelMap (J i j s.1 x)) = J i j s.1 x := by
  have hmem : stripForm e s ∈ crossNbhd 1 := by
    simp only [stripForm, diskExtension]
    split_ifs <;> exact h.mem_crossNbhd (hu.mem_source _)
  by_cases hm : stripForm e s ∈ markDiscs T.mark (2 * T.radius)
  · obtain ⟨⟨a, b, -, hW⟩, -⟩ := id he
    obtain ⟨σ, τ⟩ := s
    have hσ : (σ + τ * Complex.I : ℂ).re ∈ Ioo (0 : ℝ) 1 := by
      rw [show (σ + τ * Complex.I : ℂ).re = σ by simp]
      refine ⟨hs.1.1.lt_of_ne ?_, hs.1.2.lt_of_ne ?_⟩ <;> rintro rfl
      · exact disjoint_left.1 (T.markDiscs_disjoint j) hm (StripDisc.stripForm_mem_of_zero hW τ)
      · exact disjoint_left.1 (T.markDiscs_disjoint i) hm (StripDisc.stripForm_mem_of_one hW τ)
    have hz := ball_subset_closedBall (StripDisc.stripMap_mem_ball hσ)
    have hI := S.path_eq_I i j hij e he ⟨_, hz⟩
      (by rwa [stripForm, diskExtension, dif_pos hz] at hm) x
    rw [StripDisc.stripCoordinate_stripMap hσ, show (σ + τ * Complex.I : ℂ).re = σ by simp] at hI
    have hJI : Scaling.modelMap (J i j σ x) = Scaling.mulI (Fin D.d → ℂ) :=
      ContinuousLinearMap.ext hI
    exact (congrArg _ hJI).trans ((Scaling.scaleToI_mulI _).trans hJI.symm)
  · have : χ (stripForm e s) = 1 := h.cutoff_eq_one _ (crossNbhd_mono (by norm_num) hmem) fun h' =>
      hm (image_mono (iUnion_mono fun i => closedBall_subset_closedBall hρ) h')
    rw [this]
    have hJ : (Δ.pairData i j hij.ne).IsPath (J i j) :=
      haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
      (S.regular_path i j hij).path
    exact scaleToI_one_of_isPath hJ hs.1 x

/-- **A constant generator of the surface with an injective disc of the torus** is regular. -/
theorem IsNeckTriple.isRegularDisc_of_const_surface (hρ : ρ ≤ 2 * T.radius) (hp : 2 < p)
    (hp' : p ≠ ⊤) (x : D.Generator i j) (hx : ∀ z, u z = x.1) (he : T.IsDisc i j e)
    (hinj : Function.Injective e) {a b : AngleTorus}
    (hW : IsWhitneyDisk (range (T.circle i)) (range (T.circle j)) a b e) :
    TR.IsRegularDisc p (J' i j)
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j))
      (Θ (sumTuple x.1 a)) (Θ (sumTuple x.1 b)) u' := by
  obtain ⟨F, hsrc, hval, hF, hF', hJF⟩ := exists_pairChart_swap h.contMDiffOn h.contMDiffOn_symm
  have hJ : (Δ.pairData i j hij.ne).IsPath (J i j) :=
    haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    (S.regular_path i j hij).path
  set v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1) :=
    ⟨fun z => pointDiffeo.symm (e z), pointDiffeo.symm.continuous.comp e.continuous⟩
  have hreg := isRegularDisc_torusDisc T.isTorusSystem hij.ne hp hp' hW he.2 hinj (u := v)
    fun _ => rfl
  have hpv : ∀ z, pointDiffeo (v z) = e z := fun z => pointDiffeo.apply_symm_apply _
  have hmem : ∀ z, (v z, x.1) ∈ F.source := fun z =>
    (hsrc _).2 (by rw [hpv, ← hx z]; exact hu.mem_source z)
  have hcorner : ∀ {z q}, e z = q → (pointDiffeo.symm q, x.1) ∈ F.source := by
    rintro z _ rfl
    exact hmem z
  obtain ⟨Δ₁⟩ := (torusMultiDiagram (by norm_num) T.isTorusSystem).nonempty_multiAnalyticData
  have key := isRegularDisc_prod_generator (D := D.pair i j hij.ne)
    (A := (Δ.pairData i j hij.ne).toNearlySymmetricData) (d := D.d + 1) (Nat.add_comm _ _) hp hp'
    hJ x (Δ₁.pairData i j hij.ne).isPath_complexStructurePath.1 hreg hF hF' (h.path i j hij).1
    F.open_source subset_rfl
    (Tα := torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
    (Tβ := torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j))
    (hcorner (hW.1 ⟨-Complex.I, by simp⟩ rfl)) (hcorner (hW.2.1 ⟨Complex.I, by simp⟩ rfl)) hmem
    (fun r hr => ?_) (fun r hr => ?_)
    (fun s hs r hr => ⟨_, hJF χ _ _ (h.structure_path i j hij s hs).intertwines r hr⟩)
    (fun s hs τ => ?_) (u := u') fun z => ?_
  · rw [hval, pointDiffeo.apply_symm_apply, hval, pointDiffeo.apply_symm_apply] at key
    exact key
  · rw [hval]
    exact (h.apply_mem_torus_iff ((hsrc r).1 hr) i).trans (and_comm.trans (and_congr_left'
      (mem_torus_iff_pointDiffeo (γ := fun _ => range (T.circle i))).symm))
  · rw [hval]
    exact (h.apply_mem_torus_iff ((hsrc r).1 hr) j).trans (and_comm.trans (and_congr_left'
      (mem_torus_iff_pointDiffeo (γ := fun _ => range (T.circle j))).symm))
  · have hr : (stripForm v s, x.1) ∈ F.source ∧ pointDiffeo (stripForm v s) = stripForm e s := by
      simp only [stripForm, diskExtension]
      split_ifs <;> exact ⟨hmem _, hpv _⟩
    have := hJF χ _ _ (h.structure_path i j hij s.1 hs.1).intertwines _ hr.1 0 τ
    rw [hr.2, h.scaleToI_path_eq hu hij hρ he hs] at this
    exact this.trans (congrArg (fun α : Fin 1 → ℂ =>
      mfderiv ((𝓘(ℝ, Fin 1 → ℂ)).prod 𝓘(ℝ, Fin D.d → ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ) F
        (stripForm v s, x.1) ((α, J i j s.1 x.1 τ) : (Fin 1 → ℂ) × (Fin D.d → ℂ))) (smul_zero _))
  · rw [hval, hpv, hu.apply, hx]

end FurtherProofs.NeckTriangles

end
