/-
The discs at split paths with small switches.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Generators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.BlockPathData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.AppendWinding
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.PairIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.GoodPaths
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.SwitchedPairs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Swap
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.SwitchSet
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.PushedSplit
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.Transfer
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.UpperPaths

/-!
# The discs at split paths with small switches

At a split path over a good right path the discs of the glued lower circles and a pushed family
that vanish at the neck marks are pairs of a holomorphic disc of the left side and a disc of the
capped piece of the same arc, scaled where the left disc runs through the switch.  When the switch
is small the right disc is constant or has positive index, so the pair has at least the index of
its left disc, at least one, and the multiplicities of the left disc on the left side.

## Main results

* `FloerTheory.BorderedUniqueness.exists_switch_discs`: the splitting.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Function Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open BorderedFloer BorderedFloer.Gluing Manifold3
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower)
open FloerAnalysis.Isotopy (bandCurve)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The basepoint is in neither part. -/
private theorem basepoint_notMem_parts :
    gluedBasepoint L H ∉ leftPart L H ∧ gluedBasepoint L H ∉ rightPart L H := by
  constructor
  · rintro ⟨x, hx, he⟩
    have hn := norm_neckAt (θ := 0) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    exact hx ⟨_, mem_closedBall_zero_iff.2 hn.le, ((left L H).injOn
      (mem_left_of_notMem L H (by norm_num) hx) (mem_left_of_notMem L H le_rfl fun h => by
        rw [symm_mem_disc_iff L (hn.trans_lt (by norm_num)) (by norm_num), hn] at h
        norm_num at h) he).symm⟩
  · rintro ⟨y, hy, he⟩
    rw [gluedBasepoint, neckAt_eq_right_symm L H ⟨by norm_num, by norm_num⟩] at he
    have hn := norm_neckAt (θ := -(0 : ℝ))
      (show (0 : ℝ) ≤ 1 / (16 * (1 / 4)) by norm_num)
    exact hy ⟨_, mem_closedBall_zero_iff.2 (hn.le.trans (by norm_num)), ((right L H).injOn
      (mem_right_of_notMem L H (by norm_num) hy) (mem_right_of_notMem L H le_rfl fun h => by
        rw [symm_mem_disc_iff H (hn.trans_lt (by norm_num)) (by norm_num), hn] at h
        norm_num at h) he).symm⟩

/-- A disc that avoids marks off the circles is free at them. -/
theorem isWFree_of_notMem {D : BasedDiagram} {n : ℕ} {w : Fin n → D.Surface}
    (hw : ∀ m, w m ∉ circleSet D.lower ∪ circleSet D.upper)
    {x y : SymmetricProductSpace D.Surface D.d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyDisk (TR.lowerTorus D) (TR.upperTorus D) x y u)
    (h : ∀ m z, w m ∉ points (u z)) :
    IsWFree (range ∘ D.lower) (range ∘ D.upper) w
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x y) := fun m _ =>
  ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique (fun k hk => hw m (.inl (mem_iUnion.2 ⟨k, hk⟩)))
      (fun k hk => hw m (.inr (mem_iUnion.2 ⟨k, hk⟩))) hn
      (FloerAnalysis.Stab.hasClassMultiplicity_zero_of_notMem_points hu (h m)),
    fun e => e ▸ FloerAnalysis.Stab.hasClassMultiplicity_zero_of_notMem_points hu (h m)⟩

/-- Glued pairs are unions, left first. -/
private theorem castTuple_gluePair_inclusion (hn : H.genus + L.genus = (gluedBased L H).d)
    (p : SymmetricProductSpace (GluedSurface L H) H.genus)
    (q : SymmetricProductSpace (GluedSurface L H) L.genus) :
    castTuple hn (gluePair (inclusion L H) (p, q)) = Stab.appendTuple (q, p) :=
  SymmetricProductSpace.ext ((points_castTuple hn _).trans ((points_gluePair _ _).trans
    ((show (points p).map (Cap.inclusion L H) + points q = points q + points p by
        rw [Cap.inclusion, OpenPartialHomeomorph.ofSet_apply, Multiset.map_id, add_comm]).trans
      (Stab.points_appendTuple (q, p)).symm)))

/-- The winding of a union about a point that its second part avoids is that of the first. -/
theorem hasWindingAt_appendTuple_of_avoided {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {n m : ℕ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (n + m))}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S n)}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S m)}
    (hu : ∀ z, u z = Stab.appendTuple (v z, w z)) {p : S}
    (hv : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → p ∉ points (v z))
    (hw : ∀ z, p ∉ points (w z)) {k : ℤ} (hk : HasWindingAt p v k) : HasWindingAt p u k := by
  set u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (m + n)) :=
    ⟨fun z => Stab.appendTuple (w z, v z),
      Stab.continuous_appendTuple.comp (w.continuous.prodMk v.continuous)⟩
  have key : ∀ {N : ℕ} (_ : m + n = N) (u'' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S N)),
      (∀ z, points (u'' z) = points (u' z)) → HasWindingAt p u'' k := by
    rintro _ rfl u'' h
    rw [show u'' = u' from ContinuousMap.ext fun z => SymmetricProductSpace.ext (h z)]
    exact hasWindingAt_appendTuple (fun z => rfl) hw hv hk
  exact key (Nat.add_comm m n) u fun z => by
    rw [hu z, Stab.points_appendTuple]
    exact (add_comm _ _).trans (Stab.points_appendTuple (w z, v z)).symm

/-- The index over an equal family of circles is the same. -/
private theorem isMaslovIndex_of_eq {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a c c' : Fin d → Circle → S} (e : c' = c)
    {x y : SymmetricProductSpace S d} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hW' : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ c')) x y u)
    (hW : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ c)) x y u) {μ : ℤ}
    (h : IsMaslovIndex (range ∘ a) (range ∘ c')
      (Quot.mk _ ⟨u, hW'⟩ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c')) x y) μ) :
    IsMaslovIndex (range ∘ a) (range ∘ c)
      (Quot.mk _ ⟨u, hW⟩ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) x y) μ := by
  subst e
  exact h

/-- The points of a tuple differ when those of one numbering do. -/
theorem nodup_points_mk_iff {S : Type*} [TopologicalSpace S] {n : ℕ} {r : Fin n → S} :
    (points (SymmetricProductSpace.mk r)).Nodup ↔ Injective r := by
  rw [SymmetricProductSpace.points_mk, Multiset.coe_nodup, List.nodup_ofFn]

/-- **Discs at split paths with small switches.**  The discs of the lower circles and a pushed
family that vanish at the neck split, with index at least one. -/
theorem exists_switch_discs {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hGL : IsLeftBands L H GB) {Qw : Set (GluedSurface L H)}
    {c : Fin H.genus → Circle → GluedSurface L H} (h : IsRightNode L H Qw c) {v : ℝ}
    (hv : |v| < 1 / 2) (hd : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v c))
    (hx : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H GB v c))
    (hadm : (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).IsAdmissible)
    (hn : H.genus + L.genus = (gluedBased L H).d)
    (hleft : ∀ (i : Fin 2) (g g' : SymmetricProductSpace (gluedBased L H).Surface L.genus)
      (φ : WhitneyClass (torus (range ∘ leftLower L H i)) (torus (range ∘ bandCurve GB (v, 0)))
        g g'),
      (∃ y : h.diagram.Generator, i ∈ h.diagram.occupied y) →
      g ∈ torus (range ∘ leftLower L H i) ∩ torus (range ∘ bandCurve GB (v, 0)) →
      g' ∈ torus (range ∘ leftLower L H i) ∩ torus (range ∘ bandCurve GB (v, 0)) →
      IsWFree (range ∘ leftLower L H i) (range ∘ bandCurve GB (v, 0))
        (fun _ : Fin 1 => gluedBasepoint L H) φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
        (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
        (torus (range ∘ leftLower L H i)) (torus (range ∘ bandCurve GB (v, 0))) g g' φ,
        (∃ z z', u z ≠ u z') →
        ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ leftLower L H i) (range ∘ bandCurve GB (v, 0)) φ ν)
    {M : Set (GluedSurface L H)} (hM : M.Finite)
    (hMoff : Disjoint M (circleSet (lowerCircle L H) ∪ circleSet (pushedWith L H GB v c)))
    (D : (i : Fin 2) → AnalyticData (cappedBased L h.diagram i)) :
    ∃ N ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
    ∀ J : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface H.genus),
      J ∈ N → IsGoodRight L h.diagram D J →
    ∃ Vs, IsOpen Vs ∧ switchSet L H M ⊆ Vs ∧
    ∀ χ : SymmetricProductSpace (gluedBased L H).Surface L.genus → ℝ,
      ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
      (∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → χ x = 0) → (∀ x ∉ Vs, χ x = 1) →
    let P : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d) :=
      blockPath (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
        (disjoint_leftPart_rightPart L H) χ J
    ∀ (i : Fin 2) (gR : SymmetricProductSpace (gluedBased L H).Surface H.genus)
      (gL : SymmetricProductSpace (gluedBased L H).Surface L.genus)
      (g g' : (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator)
      (φ : WhitneyClass (torus (range ∘ (gluedBased L H).lower))
        (torus (range ∘ pushedWith L H GB v c)) g.1 g'.1),
      gR ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ c) →
      gL ∈ torus (range ∘ leftLower L H i) ∩ torus (range ∘ bandCurve GB (v, 0)) →
      g.1 = castTuple hn (gluePair (inclusion L H) (gR, gL)) →
      (∀ q ∈ neckMarks L H, HasClassMultiplicity SymmetricProductSpace.mk
        (range ∘ (gluedBased L H).lower) (range ∘ pushedWith L H GB v c) q φ 0) →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) P
        (torus (range ∘ (gluedBased L H).lower)) (torus (range ∘ pushedWith L H GB v c))
        g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
      ∃ (g'R : SymmetricProductSpace (gluedBased L H).Surface H.genus)
        (g'L : SymmetricProductSpace (gluedBased L H).Surface L.genus)
        (φL : WhitneyClass (torus (range ∘ leftLower L H i)) (torus (range ∘ bandCurve GB (v, 0)))
          gL g'L) (ν μ : ℤ),
        g'R ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ c) ∧
        g'L ∈ torus (range ∘ leftLower L H i) ∩ torus (range ∘ bandCurve GB (v, 0)) ∧
        g'.1 = castTuple hn (gluePair (inclusion L H) (g'R, g'L)) ∧
        (∃ uL, uL ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
          (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
          (torus (range ∘ leftLower L H i)) (torus (range ∘ bandCurve GB (v, 0))) gL g'L φL) ∧
        IsMaslovIndex (range ∘ (gluedBased L H).lower) (range ∘ pushedWith L H GB v c) φ μ ∧
        IsMaslovIndex (range ∘ leftLower L H i) (range ∘ bandCurve GB (v, 0)) φL ν ∧
        ν ≤ μ ∧ 1 ≤ μ ∧
        ∀ q ∈ leftPart L H ∪ {gluedBasepoint L H},
          q ∉ circleSet (lowerCircle L H) ∪ circleSet (pushedWith L H GB v c) → ∀ k,
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ (gluedBased L H).lower)
            (range ∘ pushedWith L H GB v c) q φ k →
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ leftLower L H i)
            (range ∘ bandCurve GB (v, 0)) q φL k := by
  have huc : ∀ i, (cappedBased L h.diagram i).upper = c :=
    fun i => upper_cappedBased_rightDiagram h.system h.crosses i
  obtain ⟨hCU, hKW⟩ := cores_subset_parts L H
  set DL : Fin 2 → BasedDiagram := fun i => withCircles (isDiagramFamily_lower (leftBased L H i))
    (isDiagramFamily_leftPushed hd i) (crosses_leftPushed hx i) with hDL
  have hlowsub : ∀ i, circleSet (leftLower L H i) ⊆ circleSet (lowerCircle L H) := fun i =>
    iUnion_subset fun k => subset_iUnion (fun a => range (lowerCircle L H a)) _
  have hbandsub : circleSet (bandCurve GB (v, 0)) ⊆ circleSet (pushedWith L H GB v c) :=
    subset_union_left.trans circleSet_pushedWith.ge
  have hband : ∀ l, range (bandCurve GB (v, 0) l) ⊆ interior (leftCore L H) :=
    range_bandCurve_subset_interior hGL hv
  obtain ⟨C', hC'cl, hC'C, hbandC', hC'base⟩ := Cap.exists_closed_core
    (X := circleSet (bandCurve GB (v, 0)))
    (isCompact_iUnion fun l => isCompact_range ((DL 0).isCurveFamily_upper.continuous l))
    (iUnion_subset hband)
  refine ⟨univ, Filter.univ_mem, fun J _ hJ => ?_⟩
  -- the small switch of each arc
  have hC₀ : ∀ i, discValues (DL i) (complexStructurePath _) ⊆ {q | ∀ a ∈ points q, a ∈ C'} := by
    intro i q hq
    refine fun a ha => hC'cl.closure_subset (discValues_subset_of_baseRegion (D := DL i)
      (fun l => (subset_iUnion (fun l => range (bandCurve GB (v, 0) l)) l).trans hbandC')
      (fun p hp => ?_) hq a ha)
    refine closure_mono (fun r hr => ?_) ((((dense_compl_iUnion_range (DL i).isCurveFamily_lower)
      |>.inter_of_isOpen_right (dense_compl_iUnion_range (DL i).isCurveFamily_upper)
        (isClosed_iUnion_of_finite fun k => ((DL i).isClosed_circles k).2).isOpen_compl)
      ).open_subset_closure_inter hC'cl.isOpen_compl hp)
    have hr' : r ∈ (circleSet (leftLower L H i) ∪ circleSet (bandCurve GB (v, 0)))ᶜ := fun h' =>
      h'.elim hr.2.1 hr.2.2
    refine mem_iUnion.2 ⟨(0 : Fin 1), ?_⟩
    show r ∈ connectedComponentIn
      (circleSet (leftLower L H i) ∪ circleSet (bandCurve GB (v, 0)))ᶜ (gluedBasepoint L H)
    rw [← connectedComponentIn_eq (hC'base i r hr' hr.1)]
    exact mem_connectedComponentIn hr'
  have hQT : ∀ i, ∀ g : (DL i).Generator, g.1 ∉ switchSet L H M := by
    rintro i g (⟨a, ha, haM | haC⟩ | hnd)
    · obtain ⟨f, hf, hfg⟩ := g.2.2
      obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hfg.symm ▸ ha)
      exact disjoint_left.1 hMoff haM (.inr (hbandsub (mem_iUnion.2 ⟨k, hf k⟩)))
    · obtain ⟨f, hf, hfg⟩ := g.2.2
      obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hfg.symm ▸ ha)
      exact haC (hband k (hf k))
    · obtain ⟨f, hf, hfg⟩ := g.2.2
      refine hnd ?_
      refine (congrArg points hfg) ▸ nodup_points_mk_iff.2 ?_
      exact fun a b hab => by_contra fun hne =>
        disjoint_left.1 ((DL i).upper_disjoint hne) (hf a) (hab ▸ hf b)
  have hoff : ∀ i, M ⊆ offCurves (range ∘ (DL i).lower) (range ∘ (DL i).upper) := by
    exact fun i p hp h' => disjoint_left.1 hMoff hp
      (h'.imp (fun h' => hlowsub i h') fun h' => hbandsub h')
  have hQC : ∀ q ∈ {q | ∀ a ∈ points q, a ∈ C'} ∩ switchSet L H M,
    ¬ (points q).Nodup ∨ ∃ p ∈ M, p ∈ points q := by
    rintro q ⟨hqC, ⟨a, ha, haM | haC⟩ | hnd⟩
    · exact .inr ⟨a, haM, ha⟩
    · exact absurd (hC'C (hqC a ha)) haC
    · exact .inl hnd
  have hswitch := fun i => exists_isOpen_forall_eq_of_switched
    (nonempty_analyticData (DL i)).some (isAdmissible_leftPushed hd hx hadm i)
    ((isOpen_and_isClosed_setOf_points_subset (d := L.genus) C').2 hC'cl)
    (isClosed_switchSet hM) (hQT i) hM (hoff i) hQC (D i) (isAdmissible_cappedDiagram h i)
    (hJ.2 i).1 fun _ _ _ hψ _ hu hne =>
      exists_one_le_index_of_isFreeRegular (D i) (hJ.2 i).1 (hJ.2 i).2 hψ hu hne
  choose V hVo hQV hV using hswitch
  refine ⟨⋂ i, V i, isOpen_iInter_of_finite hVo, subset_iInter hQV,
    fun χ hχ hχI hχC hχV => ?_⟩
  intro P i gR gL g g' φ hgR hgL hg h0 u hu hne
  have hP : ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t : SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d,
      (∃ r ∈ points t, r ∉ leftCore L H ∪ rightCore L H) →
        ∀ a : Fin (gluedBased L H).d → ℂ, P s t a = Complex.I • a := by
    intro s hs t ht
    let J' : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (GluedSurface L H) H.genus) := J
    have hout := fun hz => blockPath_apply_of_notMem (S := GluedSurface L H) (isOpen_leftPart L H)
      (isOpen_rightPart L H) (disjoint_leftPart_rightPart L H) (C := leftCore L H)
      (K := rightCore L H) (J := J') hJ.1 hχC hs (z := t) hz
    obtain ⟨r, hr, hrn⟩ := ht
    refine hout ?_
    rintro ⟨q, hq, rfl⟩
    exact hrn ((Multiset.mem_add.1 ((Stab.points_appendTuple q).subst (motive := (r ∈ ·)) hr)).imp
      (hq.1 r) (hq.2 r))
  obtain ⟨g'L, g'R, a, b, hg'L, hg'R, hyg, hWa, hWb, hab, haU, hbW⟩ :=
    exists_discPair_pushed hd hx hGL h hv hP g'.2.2 h0 hu hgL hgR
      (hg.trans (castTuple_gluePair_inclusion hn gR gL))
  obtain ⟨-, hW, hφ, hol⟩ := hu
  obtain ⟨haol, hbsm, hbeq⟩ := isHolomorphicDisk_parts_of_blockPath (isOpen_leftPart L H)
    (isOpen_rightPart L H) (disjoint_leftPart_rightPart L H) hol hab haU hbW
  -- the indices of the parts
  have hfa := (DL i).isCurveFamily_lower
  have hfb := (DL i).isCurveFamily_upper
  have hfab : CurveFamily.Crosses (leftLower L H i) (bandCurve GB (v, 0)) := (DL i).crosses
  have hfR : IsCurveFamily c := huc i ▸ (cappedBased L h.diagram i).isCurveFamily_upper
  have hfcR := (capped_of_node h i).2.1
  obtain ⟨νL, hνL, hνLu⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hfa hfb hfab
    (Quot.mk _ ⟨a, hWa⟩ :
      WhitneyClass (torus (range ∘ leftLower L H i)) (torus (range ∘ bandCurve GB (v, 0))) gL g'L)
  obtain ⟨νR, hνR, hνRu⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    (cappedBased L H i).isCurveFamily_lower hfR hfcR
    (Quot.mk _ ⟨b, hWb⟩ :
      WhitneyClass (torus (range ∘ (cappedBased L H i).lower)) (torus (range ∘ c)) gR g'R)
  have haW : ∀ z, gluedBasepoint L H ∉ points (a z) := fun z h' =>
    basepoint_notMem_parts.1 (haU z _ h')
  have hfreeL := isWFree_of_notMem (D := DL i) (DL i).w_notMem hWa fun _ => haW
  have hWb' : IsWhitneyDisk (TR.lowerTorus (cappedBased L h.diagram i))
      (TR.upperTorus (cappedBased L h.diagram i)) gR g'R b := by
    show IsWhitneyDisk _ (torus (range ∘ (cappedBased L h.diagram i).upper)) gR g'R b
    rw [huc i]
    exact hWb
  let xR : (cappedBased L h.diagram i).Generator := ⟨gR, hgR.1, by rw [huc i]; exact hgR.2⟩
  let yR : (cappedBased L h.diagram i).Generator := ⟨g'R, hg'R.1, by rw [huc i]; exact hg'R.2⟩
  -- the right part is constant or of positive index
  have hR : (∀ z, b z = gR) ∧ νR = 0 ∨ 1 ≤ νR := by
    refine (le_or_gt 1 νR).symm.imp (fun hlt => ?_) id
    have hamem : a ∈ moduliSpace 𝓘(ℝ, Fin (DL i).d → ℂ)
        (complexStructurePath (SymmetricProductSpace (DL i).Surface (DL i).d))
        (TR.lowerTorus (DL i)) (TR.upperTorus (DL i)) gL g'L (Quot.mk _ ⟨a, hWa⟩) :=
      ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, hWa, rfl, haol⟩
    have hb : ∀ z, b z = gR := hV i χ hχ hχI
      (fun q hq => hχV q fun h' => hq (mem_iInter.1 h' i)) ⟨gL, hgL⟩ ⟨g'L, hg'L⟩ _ a hfreeL hamem
      (fun z => hC₀ i (Or.inr ⟨⟨gL, hgL⟩, ⟨g'L, hg'L⟩, _, hfreeL, a, hamem, z, rfl⟩))
      xR yR (Quot.mk _ ⟨b, hWb'⟩) b ⟨hWb', rfl⟩
      (isWFree_of_notMem (BasedDiagram.w_notMem _) hWb' fun _ z h' => basepoint_notMem_parts.2 (hbW z _ h'))
      ⟨fun z _ => hχI _, hbsm, hbeq⟩ fun μ hμ => by
        have := hνRu μ (isMaslovIndex_of_eq (huc i) hWb' hWb hμ)
        omega
    refine ⟨hb, by_contra fun h0' => ?_⟩
    obtain ⟨z, z', hzz⟩ := GLUA.exists_ne_of_isMaslovIndex
      (cappedBased L H i).isCurveFamily_lower hfR hfcR hgR hνR h0' hWb rfl
    exact hzz ((hb z).trans (hb z').symm)
  -- the left one too
  have hocc : ∃ y : h.diagram.Generator, i ∈ h.diagram.occupied y := by
    obtain ⟨G, -⟩ := exists_cappedGenerator_equiv L h.diagram i
    exact ⟨(G xR).1, (G xR).2⟩
  have hL : (∀ z, a z = gL) ∧ νL = 0 ∨ 1 ≤ νL := by
    by_cases hac : ∃ z z', a z ≠ a z'
    · obtain ⟨ν, hν1, hν⟩ := hleft i gL g'L _ hocc hgL hg'L hfreeL a
        ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, hWa, rfl, haol⟩ hac
      exact .inr (hνLu ν hν ▸ hν1)
    · push Not at hac
      refine .inl ⟨fun z => (hac z ⟨-Complex.I, by simp⟩).trans (hWa.1 _ rfl),
        by_contra fun h0' => ?_⟩
      obtain ⟨z, z', hzz⟩ := GLUA.exists_ne_of_isMaslovIndex hfa hfb hfab hgL hνL h0' hWa rfl
      exact hzz (hac z z')
  -- the index of the pair
  have hμ : IsMaslovIndex (range ∘ (gluedBased L H).lower) (range ∘ pushedWith L H GB v c) φ
      (νL + νR) := by
    have key : ∀ {x y : SymmetricProductSpace (GluedSurface L H) (L.genus + H.genus)}
        (_ : x = Stab.appendTuple (gL, gR)) (_ : y = Stab.appendTuple (g'L, g'R))
        (hW' : IsWhitneyDisk (torus (range ∘ (gluedBased L H).lower))
          (torus (range ∘ pushedWith L H GB v c)) x y u),
        IsMaslovIndex (range ∘ (gluedBased L H).lower) (range ∘ pushedWith L H GB v c)
          (Quot.mk _ ⟨u, hW'⟩ : WhitneyClass (torus (range ∘ (gluedBased L H).lower))
            (torus (range ∘ pushedWith L H GB v c)) x y) (νL + νR) := by
      rintro x y rfl rfl hW'
      exact isMaslovIndex_appendTuple (isOpen_leftPart L H) (isOpen_rightPart L H)
        (disjoint_leftPart_rightPart L H) hfa hfb hfab (cappedBased L H i).isCurveFamily_lower hfR
        hfcR ((finSumFinEquiv (m := L.genus) (n := H.genus)).symm.trans (pieceLower L H i))
        ((finSumFinEquiv (m := L.genus) (n := H.genus)).symm.trans (upperIndex L H).symm)
        (range_append_lower L H i) (fun k => congrArg range (pushedWith_append k)) hab haU hbW
        hWa hWb hW' hνL hνR
    exact hφ ▸ key (hg.trans (castTuple_gluePair_inclusion hn gR gL)) hyg hW
  refine ⟨g'R, g'L, Quot.mk _ ⟨a, hWa⟩, νL, νL + νR, hg'R, hg'L,
    hyg.trans (castTuple_gluePair_inclusion hn g'R g'L).symm,
    ⟨a, ComplexStructurePath.isAlmostComplexPath_smul_I, hWa, rfl, haol⟩, hμ, hνL, ?_, ?_, ?_⟩
  · rcases hR with ⟨-, h'⟩ | h' <;> omega
  · rcases hR with ⟨hb, hb0⟩ | hb1
    · rcases hL with ⟨ha, -⟩ | ha1
      · obtain ⟨z, z', hzz⟩ := hne
        exact absurd (by rw [hab, hab, ha, ha, hb, hb]) hzz
      · omega
    · rcases hL with ⟨-, h'⟩ | h' <;> omega
  -- the multiplicities
  intro q hq hqc k hk
  have hbq : ∀ z, q ∉ points (b z) := fun z h' => hq.elim
    (fun hq => disjoint_left.1 (disjoint_leftPart_rightPart L H) hq (hbW z q h'))
    fun hq => basepoint_notMem_parts.2 (hq ▸ hbW z q h')
  have hqa : ∀ l, q ∉ range (leftLower L H i l) := fun l h' =>
    hqc (.inl (hlowsub i (mem_iUnion.2 ⟨l, h'⟩)))
  have hqb : ∀ l, q ∉ range (bandCurve GB (v, 0) l) := fun l h' =>
    hqc (.inr (hbandsub (mem_iUnion.2 ⟨l, h'⟩)))
  have hqbd : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → q ∉ points (a z) := fun z hz h' => by
    rcases le_total 0 (z : ℂ).re with hre | hre
    · obtain ⟨f, hf, hfz⟩ := hWa.2.2.1 z hz hre
      obtain ⟨l, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hfz.symm ▸ h')
      exact hqa l (hf l)
    · obtain ⟨f, hf, hfz⟩ := hWa.2.2.2 z hz hre
      obtain ⟨l, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hfz.symm ▸ h')
      exact hqb l (hf l)
  obtain ⟨n, hn'⟩ := exists_hasWindingAt (u := a) (w := q) fun z hz p hp l hl => by
    refine hqbd ⟨z, mem_closedBall_zero_iff.2 hz.le⟩ hz ?_
    rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hz.le)] at hp
    exact hp ▸ SymmetricProductSpace.mem_points_mk.2 ⟨l, hl⟩
  have hqA : ∀ l, q ∉ range ((gluedBased L H).lower l) := fun l h' =>
    hqc (.inl (mem_iUnion.2 ⟨_, h'⟩))
  have hqB : ∀ l, q ∉ range (pushedWith L H GB v c l) := fun l h' =>
    hqc (.inr (mem_iUnion.2 ⟨l, h'⟩))
  have hku : HasWindingAt (S := (gluedBased L H).Surface) q u k :=
    (CLS.hasClassMultiplicity_iff_hasWindingAt (S := (gluedBased L H).Surface) hqA hqB hW).1
      (hφ ▸ hk)
  obtain rfl := HasWindingAt.unique (S := (gluedBased L H).Surface) hku
    (hasWindingAt_appendTuple_of_avoided (S := (gluedBased L H).Surface) hab hqbd hbq hn')
  exact (CLS.hasClassMultiplicity_iff_hasWindingAt hqa hqb hWa).2 hn'

end FloerTheory.BorderedUniqueness

end
