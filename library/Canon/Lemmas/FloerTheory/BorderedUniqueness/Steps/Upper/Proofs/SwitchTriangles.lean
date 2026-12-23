/-
Lemmas only: the triangles of scaled products at small switches split.
-/
import Canon.Lemmas.FloerApplications.Based.MultiData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Proofs.LeftTimes
import Canon.Lemmas.FloerTheory.BorderedUniqueness.HasUnitCycle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.Proofs.RightIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.PairTori
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.SwitchSet
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.PushedBlock

/-!
# Triangles at small switches

In an upper step two pushed families of waves with right circles split, with the glued lower
circles, on the two parts of the glued surface.  For one compact set of times the left triangles
stay in the left core elsewhere, so a right family that is the complex structure at these times
and scaled products switching only near the switching tuples of the marks leave, to every
triangle that vanishes at the neck, a left factor of at most its index.

## Main results

* `FloerTheory.BorderedUniqueness.exists_switch_triangles`: the statement.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set hiding inclusion
open Filter Function Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 CurveFamily
open FloerAnalysis.Isotopy (bandCurve)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withTriple isDiagramFamily_lower)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- **Split triangles.**  For a compact set of times and small switches the triangles of scaled
products that vanish at the neck have left factors of at most their index. -/
theorem exists_switch_triangles {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hGL : IsLeftBands L H GB) (hn : H.genus + L.genus = (gluedBased L H).d) :
    ∃ τ > 0, ∀ v v' : ℝ, |v| < τ → |v'| < τ → v ≠ v' → (v = 0 ∨ v' = 0) →
    ∀ {Qw : Set (GluedSurface L H)} {a a' : Fin H.genus → Circle → GluedSurface L H}
      (_ : IsRightNode L H Qw a) (_ : IsRightNode L H Qw a'),
    ∀ {hd : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v a)}
      {hd' : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v' a')}
      {hx : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H GB v a)}
      {hx' : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H GB v' a')}
      {hxx : CurveFamily.Crosses (pushedWith L H GB v a) (pushedWith L H GB v' a')}
      {h3 : circleSet (gluedBased L H).lower ∩ circleSet (pushedWith L H GB v a) ∩
        circleSet (pushedWith L H GB v' a') = ∅}
      {hb : ∀ i, IsDiagramFamily (leftBased L H i) (bandCurve GB (v, 0))}
      {hc : ∀ i, IsDiagramFamily (leftBased L H i) (bandCurve GB (v', 0))}
      {hab : ∀ i, CurveFamily.Crosses (leftBased L H i).lower (bandCurve GB (v, 0))}
      {hbc : CurveFamily.Crosses (S := (gluedBased L H).Surface) (bandCurve GB (v, 0))
        (bandCurve GB (v', 0))}
      {hac : ∀ i, CurveFamily.Crosses (leftBased L H i).lower (bandCurve GB (v', 0))}
      {hl3 : ∀ i, circleSet (leftBased L H i).lower ∩ circleSet (bandCurve GB (v, 0)) ∩
        circleSet (bandCurve GB (v', 0)) = ∅}
      {hca : ∀ i, IsDiagramFamily (cappedBased L H i) a}
      {hca' : ∀ i, IsDiagramFamily (cappedBased L H i) a'}
      {hcx : ∀ i, CurveFamily.Crosses (cappedBased L H i).lower a}
      {hcx' : ∀ i, CurveFamily.Crosses (cappedBased L H i).lower a'}
      {hcxx : CurveFamily.Crosses (S := (gluedBased L H).Surface) a a'}
      {hc3 : ∀ i, circleSet (cappedBased L H i).lower ∩ circleSet a ∩ circleSet a' = ∅},
      (∀ i, (withTriple (isDiagramFamily_lower (leftBased L H i)) (hb i) (hc i) (hab i) hbc
        (hac i) (hl3 i)).IsAdmissible) →
      (∀ i, (withTriple (isDiagramFamily_lower (cappedBased L H i)) (hca i) (hca' i) (hcx i) hcxx
        (hcx' i) (hc3 i)).IsAdmissible) →
    ∃ Ω : Set ℂ, IsCompact Ω ∧ Ω ⊆ closedBall 0 1 ∧ Disjoint Ω {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0} ∧
    ∀ (M : Set (GluedSurface L H))
      (Δ : (i : Fin 2) → MultiAnalyticData (withTriple (isDiagramFamily_lower (cappedBased L H i))
        (hca i) (hca' i) (hcx i) hcxx (hcx' i) (hc3 i))) (J : Fin 3 → EndomorphismPath
          𝓘(ℝ, Fin H.genus → ℂ) (SymmetricProductSpace (gluedBased L H).Surface H.genus))
      (V : Set (SymmetricProductSpace (gluedBased L H).Surface H.genus))
      (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        fun p : (gluedBased L H).Surface => TangentSpace 𝓘(ℝ, ℂ) p)
      (T : ℝ) (KR : EndomorphismFamily 𝓘(ℝ, Fin H.genus → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
      M.Finite → gluedBasepoint L H ∈ M → Disjoint M (circleSet (lowerCircle L H) ∪
        circleSet (pushedWith L H GB v a) ∪ circleSet (pushedWith L H GB v' a')) →
      (∀ i, (Δ i).marked = M) →
      (∀ i, (Δ i).nearDiagonal = V ∧ (Δ i).metric = g) →
      (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (J k)) →
      (∀ i, IsTriangleFamily (S := (cappedBased L H i).Surface)
        (range ∘ (cappedBased L H i).lower) (range ∘ a) (range ∘ a') (Δ i).marked
        (Δ i).nearDiagonal (Δ i).metric (J 0) (J 1) (J 2) T KR) →
      (∀ z ∈ puncturedTriangle, ∀ y : SymmetricProductSpace (gluedBased L H).Surface H.genus,
        (∃ p ∈ points y, p ∉ rightCore L H) → ∀ u : Fin H.genus → ℂ,
          KR z y u = Complex.I • u) →
      (∀ z ∈ Ω ∩ puncturedTriangle, ∀ (y : SymmetricProductSpace (gluedBased L H).Surface H.genus)
        (u : Fin H.genus → ℂ), KR z y u = Complex.I • u) →
      (∀ i, HasRegularTriangles (S := (gluedBased L H).Surface)
        (range ∘ (cappedBased L H i).lower) (range ∘ a) (range ∘ a') 4 KR) →
      (∀ (i : Fin 2) (k : Fin 3) (A Bc : Fin H.genus → Circle → GluedSurface L H),
        (A, Bc) = (![((cappedBased L H i).lower, a), (a, a'), ((cappedBased L H i).lower, a')] k :
          (Fin H.genus → Circle → GluedSurface L H) × _) →
        ∀ g g', g ∈ torus (range ∘ A) ∩ torus (range ∘ Bc) →
          g' ∈ torus (range ∘ A) ∩ torus (range ∘ Bc) →
        ∀ φ : WhitneyClass (torus (range ∘ A)) (torus (range ∘ Bc)) g g',
          IsWFree (range ∘ A) (range ∘ Bc) (cappedBased L H i).w φ →
          ∀ u ∈ moduliSpace 𝓘(ℝ, Fin H.genus → ℂ) (J k) (torus (range ∘ A)) (torus (range ∘ Bc))
            g g' φ, (∃ z z', u z ≠ u z') →
          ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ A) (range ∘ Bc) φ ν) →
    ∃ Vs, IsOpen Vs ∧ switchSet L H M ⊆ Vs ∧
    ∀ χ : SymmetricProductSpace (gluedBased L H).Surface L.genus → ℝ,
      ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
      (∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → χ x = 0) → (∀ x ∉ Vs, χ x = 1) →
    ∀ (i : Fin 2) (xR yR : SymmetricProductSpace (gluedBased L H).Surface H.genus)
      (xL yL : SymmetricProductSpace (gluedBased L H).Surface L.genus),
      xR ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ a) →
      yR ∈ torus (range ∘ a) ∩ torus (range ∘ a') →
      xL ∈ torus (range ∘ leftLower L H i) ∩ torus (range ∘ bandCurve GB (v, 0)) →
      yL ∈ torus (range ∘ bandCurve GB (v, 0)) ∩ torus (range ∘ bandCurve GB (v', 0)) →
    let D := withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3
    ∀ (x : D.Generator 0 1) (y : D.Generator 1 2) (w : D.Generator 0 2) (c : D.TriClass x y w),
      x.1 = castTuple hn (gluePair (inclusion L H) (xR, xL)) →
      y.1 = castTuple hn (gluePair (inclusion L H) (yR, yL)) →
      (∀ q : D.Surface, q ∈ neckMarks L H → IsTriangleMultiplicity q c 0) →
      let F : EndomorphismFamily 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
          (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d) :=
        fun z => blockMap (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
          (disjoint_leftPart_rightPart L H) χ (KR z)
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) F c,
      ∃ (wR : SymmetricProductSpace (gluedBased L H).Surface H.genus)
        (wL : SymmetricProductSpace (gluedBased L H).Surface L.genus)
        (χL : TriangleClass (torus (range ∘ (leftBased L H i).lower))
          (torus (range ∘ bandCurve GB (v, 0))) (torus (range ∘ bandCurve GB (v', 0))) xL yL wL),
        wR ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ a') ∧
        wL ∈ torus (range ∘ leftLower L H i) ∩ torus (range ∘ bandCurve GB (v', 0)) ∧
        w.1 = castTuple hn (gluePair (inclusion L H) (wR, wL)) ∧
        (∀ q : (leftBased L H i).Surface, q ∈ leftPart L H ∪ {gluedBasepoint L H} →
          q ∉ circleSet (lowerCircle L H) ∪ circleSet (pushedWith L H GB v a) ∪
            circleSet (pushedWith L H GB v' a') → ∀ k : ℤ,
          IsTriangleMultiplicity (id q : D.Surface) c k → IsTriangleMultiplicity q χL k) ∧
        ∀ μ ν, IsTriangleIndex (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2) c μ →
          IsTriangleIndex (range ∘ (leftBased L H i).lower) (range ∘ bandCurve GB (v, 0))
            (range ∘ bandCurve GB (v', 0)) χL ν → ν ≤ μ := by
  classical
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  have : CompactSpace (SymmetricProductSpace (gluedBased L H).Surface L.genus) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : SecondCountableTopology (SymmetricProductSpace (gluedBased L H).Surface L.genus) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin L.genus → ℂ) _
  obtain ⟨C, hCc, hCI, hFC, -⟩ := exists_compact_leftOutside L H
  obtain ⟨hCU, hKW⟩ := cores_subset_parts L H
  obtain ⟨hnf, hnm⟩ := neckMarks_spec L H
  set O := left L H '' (L.endChart.symm '' closedBall 0 (1 / 2))ᶜ
  have hO : IsOpen O := (left L H).isOpen_image_of_subset_source
    (isCompact_disc L (by norm_num)).isClosed.isOpen_compl
    fun y hy => mem_left_of_notMem L H (by norm_num) hy
  have hcore : ∀ l, range (bandCurve GB 0 l) ⊆ O := fun l => by
    rw [hGL.core l]
    rintro _ ⟨t, rfl⟩
    exact ⟨_, notMem_disc L (beta_notMem L l t) (closedBall_subset_ball (by norm_num)), rfl⟩
  obtain ⟨τ, hτ, hsmall⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_bandCurve_subset hGL.bands hO hcore)
  refine ⟨τ, hτ, fun v v' hv hv' hne hzero => ?_⟩
  intro Qw a a' h h' hd hd' hx hx' hxx h3 hb hc hab hbc hac hl3 hca hca' hcx hcx' hcxx hc3
    hadmL hadmR
  have hF : ∀ u : ℝ, |u| < τ → circleSet (bandCurve GB (u, 0)) ⊆
      left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ := fun u hu =>
    (hsmall (by simpa [Prod.dist_eq] using hu)).trans
      (image_mono (compl_subset_compl.2 (image_mono ball_subset_closedBall)))
  have hβC : ∀ u : ℝ, |u| < τ → ∀ l, range (bandCurve GB (u, 0) l) ⊆ C := fun u hu l =>
    ((subset_iUnion (fun l => range (bandCurve GB (u, 0) l)) l).trans
      ((hF u hu).trans hFC)).trans interior_subset
  have hβ : ∀ u : ℝ, |u| < τ → ∀ l, range (bandCurve GB (u, 0) l) ⊆ leftCore L H :=
    fun u hu l => (hβC u hu l).trans (hCI.trans interior_subset)
  -- the times
  choose Ω hΩc hΩs hΩd hΩm using fun i => exists_compact_upperTimes
    (nonempty_multiAnalyticData (withTriple (isDiagramFamily_lower (leftBased L H i)) (hb i)
      (hc i) (hab i) hbc (hac i) (hl3 i))).some (hadmL i) hFC (hF v hv) (hF v' hv')
  refine ⟨⋃ i, Ω i, isCompact_iUnion hΩc, iUnion_subset hΩs, disjoint_iUnion_left.2 hΩd, ?_⟩
  intro M Δ J V g T KR hM hbM hMoff hΔM hΔVg hJ hfam hKRK hKRΩ hreg hdisc
  refine exists_switch_of_forall_seq (isClosed_switchSet hM)
    fun χ hχsm hχI hχC hlim => eventually_all.2 fun i => ?_
  -- the families of the block
  obtain ⟨eA, heA⟩ := exists_equiv_lower L H i
  obtain ⟨eB, heB, hB, -⟩ := exists_blockFamily hd (1 : Equiv.Perm (Fin L.genus))
  obtain ⟨eC, heC, hC, -⟩ := exists_blockFamily hd' (1 : Equiv.Perm (Fin L.genus))
  simp only [Equiv.Perm.coe_one, Function.comp_id] at heB hB heC hC
  obtain ⟨hA, -, -, -⟩ := append_spec L H i
  have hAB : Crosses (Fin.append (cappedBased L H i).lower (leftLower L H i))
      (Fin.append a (bandCurve GB (v, 0))) := fun k l s t hst => by
    have := hx (eA.symm k) (eB.symm l) s t
    rw [heA, heB, eA.apply_symm_apply, eB.apply_symm_apply] at this
    exact this hst
  have hAC : Crosses (Fin.append (cappedBased L H i).lower (leftLower L H i))
      (Fin.append a' (bandCurve GB (v', 0))) := fun k l s t hst => by
    have := hx' (eA.symm k) (eC.symm l) s t
    rw [heA, heC, eA.apply_symm_apply, eC.apply_symm_apply] at this
    exact this hst
  have hBC : Crosses (Fin.append a (bandCurve GB (v, 0)))
      (Fin.append a' (bandCurve GB (v', 0))) := fun k l s t hst => by
    have := hxx (eB.symm k) (eC.symm l) s t
    rw [heB, heC, eB.apply_symm_apply, eC.apply_symm_apply] at this
    exact this hst
  have ha := range_subset_rightCore h
  have ha' := range_subset_rightCore h'
  have hBs := circleSet_append_subset_cores L H ha (hβ v hv)
  have hCs := circleSet_append_subset_cores L H ha' (hβ v' hv')
  obtain ⟨k₀, wN, -, hwN⟩ := hnf.fin_param
  have hwNm : ∀ o, wN o ∈ neckMarks L H := fun o => hwN ▸ mem_range_self o
  -- the structures
  set Jn : ℕ → ℂ → ∀ y : SymmetricProductSpace (GluedSurface L H) (H.genus + L.genus),
      TangentSpace 𝓘(ℝ, Fin (H.genus + L.genus) → ℂ) y →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (H.genus + L.genus) → ℂ) y :=
    fun n z => castStructure (Nat.add_comm L.genus H.genus) (blockMap (S := GluedSurface L H)
      (isOpen_leftPart L H) (isOpen_rightPart L H) (disjoint_leftPart_rightPart L H) (χ n)
      (KR z)) with hJn
  have hstd : ∀ n, ∀ p ∉ leftCore L H ∪ rightCore L H, Stab.IsFamilyStandardNear (Jn n) p :=
    fun n p hp => isFamilyStandardNear_castStructure _
      ⟨(Stab.appendTuple '' coreBox (leftCore L H) (rightCore L H))ᶜ,
        (isClosed_image_coreBox (isOpen_leftPart L H) (isOpen_rightPart L H)
          (disjoint_leftPart_rightPart L H) (isCompact_cores L H).1 (isCompact_cores L H).2
          hCU hKW).isOpen_compl,
        fun q hq ⟨r, hr, he⟩ => by
          rw [← he, Stab.points_appendTuple, Multiset.mem_add] at hq
          exact hp (hq.imp (hr.1 p) (hr.2 p)),
        fun z hz q hq u => by
          let KG : EndomorphismFamily 𝓘(ℝ, Fin H.genus → ℂ)
            (SymmetricProductSpace (GluedSurface L H) H.genus) := KR
          exact blockPath_apply_of_notMem (S := GluedSurface L H) (isOpen_leftPart L H)
            (isOpen_rightPart L H) (disjoint_leftPart_rightPart L H) (J := fun _ => KG z)
            (χ := χ n) (fun _ _ => hKRK z (ball_subset_puncturedTriangle hz)) (hχC n) (s := 0)
            ⟨le_rfl, zero_le_one⟩ hq u⟩
  have hsplit : ∀ n, IsSplitTriple (inclusion L H) (leftPart L H) (cappedBased L H i).lower a a'
      (Fin.append (cappedBased L H i).lower (leftLower L H i))
      (Fin.append a (bandCurve GB (v, 0))) (Fin.append a' (bandCurve GB (v', 0)))
      (leftLower L H i) (bandCurve GB (v, 0)) (bandCurve GB (v', 0)) (Jn n) := fun n =>
    { contMDiffOn := contMDiffOn_id
      contMDiffOn_symm := contMDiffOn_id
      isOpen := isOpen_leftPart L H
      disjointU := by simpa [inclusion] using (disjoint_leftPart_rightPart L H).symm
      familiesR := ⟨(cappedBased L H i).isCurveFamily_lower, isCurveFamily_of_append hB,
        isCurveFamily_of_append hC, hcx i, hcxx, hcx' i⟩
      families := ⟨hA, hB, hC, hAB, hBC, hAC⟩
      familiesL := ⟨(leftBased L H i).isCurveFamily_lower,
        (leftBased L H i).isCurveFamily_of_isSmoothEmbedding (hb i).isSmoothEmbedding
          (hb i).disjoint,
        (leftBased L H i).isCurveFamily_of_isSmoothEmbedding (hc i).isSmoothEmbedding
          (hc i).disjoint, hab i, hbc, hac i⟩
      exists_lower := exists_isTorusBlock_append hA _ _
      exists_middle := exists_isTorusBlock_append_of_subset hB _
        (disjoint_leftPart_rightPart L H) (fun j => (ha j).trans hKW)
        fun l => (hβ v hv l).trans hCU
      exists_upper := exists_isTorusBlock_append_of_subset hC _
        (disjoint_leftPart_rightPart L H) (fun j => (ha' j).trans hKW)
        fun l => (hβ v' hv' l).trans hCU
      triangular := fun z _ q hq => exists_isProductOn_blockMap (isOpen_leftPart L H)
        (isOpen_rightPart L H) (disjoint_leftPart_rightPart L H) hq }
  have hconf : ∀ n, IsConfining (range ∘ Fin.append (cappedBased L H i).lower (leftLower L H i))
      (range ∘ Fin.append a (bandCurve GB (v, 0))) (range ∘ Fin.append a' (bandCurve GB (v', 0)))
      wN ((inclusion L H).target ∪ leftPart L H) (Jn n) := fun n => by
    have hcores : leftCore L H ∪ rightCore L H ⊆ (inclusion L H).target ∪ leftPart L H :=
      union_subset (hCU.trans subset_union_right) (hKW.trans subset_union_left)
    exact
    { isOpen := (inclusion L H).open_target.union (isOpen_leftPart L H)
      standard := fun p hp => hstd n p fun hq => hp (hcores hq)
      standard_w := fun o => hstd n _ fun hq =>
        hq.elim (hnm _ (hwNm o)).1 (hnm _ (hwNm o)).2.1
      w_off := fun o j => ⟨fun hq => (hnm _ (hwNm o)).2.2.2
          ((append_spec L H i).2.2.2 ▸ mem_iUnion.2 ⟨j, hq⟩),
        fun hq => (hBs (mem_iUnion.2 ⟨j, hq⟩)).elim (hnm _ (hwNm o)).1 (hnm _ (hwNm o)).2.1,
        fun hq => (hCs (mem_iUnion.2 ⟨j, hq⟩)).elim (hnm _ (hwNm o)).1 (hnm _ (hwNm o)).2.1⟩
      misses := fun p hp => Or.inr (Or.inl fun j hq => hp (hcores (hBs (mem_iUnion.2 ⟨j, hq⟩))))
      region := fun p hp => (eventually_mem_neckRegions L H i hBs hCs
          fun hq => hp (hcores hq)).mono fun q hq hqc => by
        obtain ⟨z, hz, hqz⟩ := hq hqc
        obtain ⟨o, rfl⟩ := hwN.ge hz
        exact ⟨o, hqz⟩ }
  -- the switching tuples
  have hoff : ∀ q : (gluedBased L H).Surface, q ∉ circleSet (lowerCircle L H) ∪
      circleSet (pushedWith L H GB v a) ∪ circleSet (pushedWith L H GB v' a') →
      (∀ o, q ∉ range ((gluedBased L H).lower o) ∧ q ∉ range (pushedWith L H GB v a o) ∧
        q ∉ range (pushedWith L H GB v' a' o)) ∧
      q ∉ ⋃ l, familySet (withTriple (isDiagramFamily_lower (leftBased L H i)) (hb i) (hc i)
        (hab i) hbc (hac i) (hl3 i)).curve l := fun q hq => by
    refine ⟨fun o => ⟨fun hm => hq (Or.inl (Or.inl (mem_iUnion.2 ⟨_, hm⟩))),
      fun hm => hq (Or.inl (Or.inr (mem_iUnion.2 ⟨o, hm⟩))),
      fun hm => hq (Or.inr (mem_iUnion.2 ⟨o, hm⟩))⟩, fun hall => ?_⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 hall
    fin_cases l
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hl
      exact hq (Or.inl (Or.inl (mem_iUnion.2 ⟨_, hj⟩)))
    · exact hq (Or.inl (Or.inr (circleSet_pushedWith.ge (Or.inl hl))))
    · exact hq (Or.inr (circleSet_pushedWith.ge (Or.inl hl)))
  have hQ : ∀ {u : ℝ}, |u| < τ →
      circleSet (bandCurve GB (u, 0)) ⊆ circleSet (lowerCircle L H) ∪
        circleSet (pushedWith L H GB v a) ∪ circleSet (pushedWith L H GB v' a') →
      IsCurveFamily (bandCurve GB (u, 0)) →
      ∀ y ∈ torus (range ∘ bandCurve GB (u, 0)), y ∉ switchSet L H M := by
    intro u hu hsub hcf y hy hm
    rcases hm with ⟨r, hr, hrM⟩ | hnd
    · obtain ⟨p, hp, rfl⟩ := hy
      obtain ⟨l, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hr
      rcases hrM with hrM | hrC
      · exact disjoint_left.1 hMoff hrM (hsub (mem_iUnion.2 ⟨l, hp l⟩))
      · exact hrC (hCI (hβC u hu l (hp l)))
    · exact hnd (nodup_points_of_mem_torus hcf hy)
  have hb₁ : circleSet (bandCurve GB (v, 0)) ⊆ circleSet (lowerCircle L H) ∪
      circleSet (pushedWith L H GB v a) ∪ circleSet (pushedWith L H GB v' a') := fun q hq =>
    Or.inl (Or.inr (circleSet_pushedWith.ge (Or.inl hq)))
  have hb₂ : circleSet (bandCurve GB (v', 0)) ⊆ circleSet (lowerCircle L H) ∪
      circleSet (pushedWith L H GB v a) ∪ circleSet (pushedWith L H GB v' a') := fun q hq =>
    Or.inr (circleSet_pushedWith.ge (Or.inl hq))
  have hcfL := (hsplit 0).familiesL
  filter_upwards [eventually_exists_leftClass (Δ i) (iR := 0) (jR := 1) (lR := 2) (p := 4)
    (wR := (cappedBased L H i).w) (P₀ := J) (KR := KR) (T := T)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (hadmR i)
    (fun o hm => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      exact (withTriple (isDiagramFamily_lower (cappedBased L H i)) (hca i) (hca' i) (hcx i) hcxx
        (hcx' i) (hc3 i)).w_notMem o l hl)
    subset_rfl (fun k => by rw [(hΔVg i).1, (hΔVg i).2]; exact hJ k) (hfam i)
    (fun y y' φ hφ u hu hne => (hdisc i 0 _ _ rfl y.1 y'.1 y.2 y'.2 φ hφ u hu hne).imp
      fun ν h => ⟨zero_le_one.trans h.1, h.2⟩)
    (fun y y' φ hφ u hu hne => (hdisc i 1 _ _ rfl y.1 y'.1 y.2 y'.2 φ hφ u hu hne).imp
      fun ν h => ⟨zero_le_one.trans h.1, h.2⟩)
    (fun y y' φ hφ u hu hne => (hdisc i 2 _ _ rfl y.1 y'.1 y.2 y'.2 φ hφ u hu hne).imp
      fun ν h => ⟨zero_le_one.trans h.1, h.2⟩)
    (Start := fun _ _ => True) (fun _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ => trivial) (fun y y' w c μ _ _ _ _ u hu => hreg i _ _ _ c u hu)
    (nonempty_multiAnalyticData (withTriple (isDiagramFamily_lower (leftBased L H i)) (hb i)
      (hc i) (hab i) hbc (hac i) (hl3 i))).some
    (iL := 0) (jL := 1) (lL := 2) (by decide) (by decide) (by decide) (hadmL i)
    (wN := wN) hsplit
    (fun o hm => (hnm _ (mem_insert (gluedBasepoint L H) _)).2.2.1 hm) hconf
    (range_subset_iff.2 fun _ => hwN.ge (mem_insert (gluedBasepoint L H) _)) hχI hχsm
    (fun n z _ q hq s _ y hy₁ hy₂ e₁ e₂ => by
      obtain rfl : y.2 = q := hy₂
      exact castStructure_blockMap (isOpen_leftPart L H) (isOpen_rightPart L H)
        (disjoint_leftPart_rightPart L H) hy₁ hq e₁ e₂)
    (C₀ := {q | ∀ r ∈ points q, r ∈ C}) (isCompact_setOf_forall_mem_points hCc).isClosed
    (Q := switchSet L H M) (isClosed_switchSet hM)
    (fun y _ => hQ hv hb₁ hcfL.2.1 _ y.2.2) (fun y _ => hQ hv hb₁ hcfL.2.1 _ y.2.1)
    (fun y _ => hQ hv' hb₂ hcfL.2.2.1 _ y.2.2) hM
    (fun r hr => (hoff r fun hq => disjoint_left.1 hMoff hr hq).2)
    (fun q hq => by
      rcases hq.2 with ⟨r, hr, hrM | hrI⟩ | hnd
      exacts [Or.inr ⟨r, hrM, hr⟩, absurd (hCI (hq.1 r hr)) hrI, Or.inl hnd])
    hlim
    (fun y y' y'' f hf hhol hout z hz hzC => by
      have hz' := ball_subset_closedBall hz
      rw [diskExtension, dif_pos hz'] at hzC
      simp only [mem_ofPred_eq, not_forall] at hzC
      obtain ⟨r, hr, hrC⟩ := hzC
      refine hKRΩ z ⟨mem_iUnion.2 ⟨i, hΩm i y y' y''.1 f hf hhol (fun t ht => (hout t _ ht).2
        (hwN.ge (mem_insert (gluedBasepoint L H) _))) ⟨z, hz'⟩
        ⟨r, hr, fun hrI => hrC (interior_subset hrI)⟩⟩, ball_subset_puncturedTriangle hz⟩)
    hn ⟨eA, fun o => congrArg range (heA o)⟩ ⟨eB, fun o => congrArg range (heB o)⟩
    ⟨eC, fun o => congrArg range (heC o)⟩] with n hn'
  intro xR yR xL yL hxR hyR hxL hyL D x y w c hxv hyv hneck F u hu
  have hpts : ∀ {d : ℕ} {f : Fin d → Circle → GluedSurface L H} {P : Set (GluedSurface L H)},
      (∀ j, range (f j) ⊆ P) → ∀ {q : SymmetricProductSpace (GluedSurface L H) d},
      q ∈ torus (range ∘ f) → ∀ r ∈ points q, r ∈ P := by
    rintro d f P hf q ⟨p, hp, rfl⟩ r hr
    obtain ⟨j, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hr
    exact hf j (hp j)
  have hfree : IsWFreeTriangle (S := (gluedBased L H).Surface) wN c := fun o m => by
    have hz := hneck _ (hwNm o)
    refine ⟨fun hm => isTriangleMultiplicity_unique (fun t => ?_) hm hz, fun hm => hm ▸ hz⟩
    exact (hoff _ fun hq => hq.elim (fun hq => hq.elim (hnm _ (hwNm o)).2.2.2 fun hq => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hq
        exact ((hconf n).w_off o (eB j)).2.1 (heB j ▸ hj : wN o ∈ range _))
      fun hq => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hq
        exact ((hconf n).w_off o (eC j)).2.2 (heC j ▸ hj : wN o ∈ range _)).1 t
  have hJF : (fun z => castStructure hn (Jn n z)) = F :=
    funext fun z => castStructure_castStructure _ _
  obtain ⟨vR, v'', χL, hwv, -, -, hmult, hind⟩ := hn' ⟨xR, hxR⟩ ⟨yR, hyR⟩ trivial
    (fun r hr => hKW (hpts ha hxR.2 r hr)) (fun r hr => hKW (hpts ha hyR.1 r hr))
    ⟨xL, hxL⟩ ⟨yL, hyL⟩ (fun r hr => hCU (hpts (hβ v hv) hxL.2 r hr))
    (fun r hr => hCU (hpts (hβ v hv) hyL.1 r hr)) x.1 y.1 w.1 c hxv hyv hfree u
    (by rw [hJF]; exact hu)
  refine ⟨vR.1, v''.1, χL, vR.2, v''.2, hwv, fun q hq hqc k hk => ?_, hind⟩
  obtain ⟨hqA, hqL⟩ := hoff q hqc
  refine hmult q ?_ hqA hqL k hk
  rcases hq with hq | hq
  · exact Or.inl fun hqR => disjoint_left.1 (disjoint_leftPart_rightPart L H) hq hqR
  · exact Or.inr (hwN.ge (mem_singleton_iff.1 hq ▸ mem_insert (gluedBasepoint L H) _))

end FloerTheory.BorderedUniqueness

end
