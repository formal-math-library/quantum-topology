/-
A chain of discs with the index of the discs of long necks.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.WindowsOnDomains
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.DualMaps
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.Proofs.NeckDiscFacts
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.ModelTurns

/-!
# The index along a sequence of long necks

Along necks of parameters and squares tending to zero, with discs of bounded area, the outer parts
tend in windows to discs of the diagram.  Products of maps to the circle that are one on the disc
of the point take the same values on a disc of the model and on its outer part, so the discs turn
as the chain of all limits does.  Hence the chain of the limits that are not constant has the same
`μ - 2 k` as the discs, for any diagram with one basepoint: no grading is used.

## Main results

* `FloerAnalysis.Stab.productMap_gluePoint`: the products on a glued tuple.
* `FloerAnalysis.Stab.StabSetup.exists_index_chain`: the chain.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery

/-- On a glued tuple the product of a map that is one at the added point and continues another one
on the others is the product of that one. -/
theorem productMap_gluePoint {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X]
    [Nonempty Y] {d : ℕ} (f : OpenPartialHomeomorph X Y) {W : C(X, Circle)} {W' : C(Y, Circle)}
    {p : SymmetricProductSpace X d × Y} (h : ∀ a ∈ points p.1, W' (f a) = W a) (h1 : W' p.2 = 1) :
    ClassExistence.productMap W' (gluePoint f p) = ClassExistence.productMap W p.1 := by
  show ((points (appendPoint (SymmetricProductSpace.map f p.1, p.2))).map W').prod =
    ((points p.1).map W).prod
  rw [points_appendPoint, Multiset.map_cons, Multiset.prod_cons, h1, one_mul, points_map,
    Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl h)

/-- **Dual maps off a disc.**  The circles of a diagram with one basepoint have dual maps that are
one on the closed disc of radius two of a coordinate away from them. -/
theorem exists_dual_circleMaps_eq_one {D : PointedDiagram} [Subsingleton (Fin D.k)] (i₀ : Fin D.k)
    (e : OpenPartialHomeomorph D.Surface ℂ) (he : e.target = ball 0 4)
    (hdis : Disjoint e.source (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)) :
    ∃ U V : Fin D.d → C(D.Surface, Circle),
      (∀ i j, Circle.degree ((U i).comp ⟨D.lower j, D.isCurveFamily_lower.continuous j⟩) =
        if j = i then 1 else 0) ∧
      (∀ i j, Circle.degree ((V i).comp ⟨D.upper j, D.isCurveFamily_upper.continuous j⟩) =
        if j = i then 1 else 0) ∧
      ∀ i, ∀ a ∈ e.source, ‖e a‖ ≤ 2 → U i a = 1 ∧ V i a = 1 := by
  obtain ⟨U₀, V₀, hU₀, hV₀⟩ := D.exists_dual_circleMaps i₀
  choose U hU1 hUout using fun i => exists_circleMap_eq_one_on_disc e he (U₀ i)
  choose V hV1 hVout using fun i => exists_circleMap_eq_one_on_disc e he (V₀ i)
  refine ⟨U, V, fun i j => ?_, fun i j => ?_, fun i a ha hle => ?_⟩
  · rw [← hU₀ i j]
    exact congrArg _ (ContinuousMap.ext fun z => hUout i _ fun h =>
      disjoint_left.1 hdis h (Or.inl (mem_iUnion.2 ⟨j, z, rfl⟩)))
  · rw [← hV₀ i j]
    exact congrArg _ (ContinuousMap.ext fun z => hVout i _ fun h =>
      disjoint_left.1 hdis h (Or.inr (mem_iUnion.2 ⟨j, z, rfl⟩)))
  · have hmem : a ∈ e.symm '' closedBall 0 2 :=
      ⟨_, mem_closedBall_zero_iff.2 hle, e.left_inv ha⟩
    exact ⟨hU1 i a hmem, hV1 i a hmem⟩

/-- At the generators the product of a continued map is that of the map. -/
theorem productMap_modelGenerator {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
    {hc : (c.coord 0).target = ball 0 4}
    {hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
    {W : C(D.Surface, Circle)} {W' : C(ModelSurface c, Circle)}
    (hold : ∀ p ∈ (oldMap c).source, W' (oldMap c p) = W p)
    (hnew : ∀ t ∈ (newMap c).source, W' (newMap c t) = 1) (g : D.Generator) :
    ClassExistence.productMap W' (modelGenerator hc hdis g).1 =
      ClassExistence.productMap W g.1 := by
  have htorus := newMap_mem_torusBand c hc (mk_notMem_torusCoord_source 1).1
  rw [coe_modelGenerator]
  refine productMap_gluePoint _ (fun a ha => hold a ?_) ?_
  · exact ((mem_piece_of_mem_torus (mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)).1
      g.2.1 htorus).1 a ha).1
  · obtain ⟨s, hs, he⟩ := htorus
    rw [← he]
    exact hnew s hs.1

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}

/-- **The index along the sequence.**  Outer parts of discs of long necks converge in windows to
a chain of non-constant solutions, the index and multiplicity of whose discs eventually add up to
those of the discs of the necks. -/
theorem StabSetup.exists_index_chain (S : StabSetup D A J) (hk1 : D.k = 1) {B : ℝ}
    {K : ℝ≥0} {χ : AngleTorus → ℝ} {O : Set (SymmetricProductSpace D.Surface D.d)}
    (hχ : ∀ e ∈ crossNbhd (3 / 2), χ e = 1) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper))
      (torus (range ∘ D.lower)) e)
    {x y : D.Generator} {k : Fin D.k → ℕ} {M : ℕ} {t δ ε : ℕ → ℝ} (hδ0 : ∀ n, 0 < δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) (U' : ∀ n, NeckDisc S B K χ O x y k M (t n) (δ n) (ε n))
    (μ : ℕ → ℤ)
    (hμ : ∀ n, IsMaslovIndex (range ∘ (modelDiagram D (U' n).c (U' n).target (U' n).disjoint).lower)
      (range ∘ (modelDiagram D (U' n).c (U' n).target (U' n).disjoint).upper) (U' n).class' (μ n)) :
    ∃ (ψ : ℕ → ℕ) (m : ℕ) (c : ℕ → Fin m → ℝ) (B' : Fin m → Set (ℝ × ℝ))
      (w : Fin m → ℝ × ℝ → SymmetricProductSpace D.Surface D.d)
      (p : Fin (m + 1) → SymmetricProductSpace D.Surface D.d),
      StrictMono ψ ∧ (∀ i j, i ≠ j → Tendsto (fun n => |c n i - c n j|) atTop atTop) ∧
      (∀ j, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
          (fun z => J z.1) univ (w j) ∧
        IsPuncturedLimit (fun n z => e ((U' (ψ n)).outer (z.1, z.2 + c n j))) 0 (B' j) (e ∘ w j) ∧
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B' j, ∃ r > 0, ∀ᶠ n in atTop, ∀ i, Disjoint (closedBall z r)
          (closedBall (((U' (ψ n)).centre i).1, ((U' (ψ n)).centre i).2 - c n j) (2 * δ (ψ n)))) ∧
      (∀ i, p i ∈ torus (range ∘ D.upper) ∩ torus (range ∘ D.lower)) ∧
      p 0 = x.1 ∧ p (Fin.last m) = y.1 ∧
      (∀ i, (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
          dist (e (w i z)) (e (p i.castSucc)) < ε) ∧
        (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
          dist (e (w i z)) (e (p i.succ)) < ε) ∧
        ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w i z ≠ p i.castSucc) ∧
      ∀ (u : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (hu : ∀ j : Fin m, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (p j.castSucc) (p j.succ) (u j)) (ν N : Fin m → ℤ),
        (∀ j, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm (u j) z = w j z) →
        (∀ j, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper)
          (Quot.mk _ ⟨u j, hu j⟩) (ν j)) →
        (∀ j, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w S.index)
          (Quot.mk _ ⟨u j, hu j⟩) (N j)) →
        ∀ᶠ n in atTop, μ (ψ n) - 2 * (k S.index : ℤ) = ∑ j, ν j - 2 * ∑ j, N j := by
  classical
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Subsingleton (Fin D.k) := Fin.subsingleton_iff_le_one.2 hk1.le
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨C₀, hC₀⟩ := exists_lintegral_outer_le S T.contMDiff
  -- dual maps that are one on the disc of the point
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_dual_circleMaps_eq_one S.index (S.coord.coord 0) S.target
    (S.disjoint.mono_right fun z hz => Or.inl hz)
  let Wf : Fin D.d ⊕ Fin D.d → C(D.Surface, Circle) := Sum.elim U V
  have hWf : ∀ i, ∀ a ∈ (S.coord.coord 0).source, ‖S.coord.coord 0 a‖ ≤ 2 → Wf i a = 1 := by
    intro i a ha hle
    rcases i with i | i
    exacts [(hUV i a ha hle).1, (hUV i a ha hle).2]
  -- their continuations to the models
  have hpow : ∀ n m, m ≠ 0 → t n ^ m ≤ 1 / 2 := fun n m hm =>
    (pow_le_of_le_one (U' n).isNeckModel.pos.le (by linarith [(U' n).isNeckModel.lt_half]) hm).trans
      (U' n).isNeckModel.lt_half.le
  choose Wm hWold hWnew using fun n (i : Fin D.d ⊕ Fin D.d) =>
    exists_model_circleMap (c := (U' n).c) (W := Wf i) fun a ha => by
      obtain ⟨h1, h2⟩ := ((U' n).isNeckModel.shrunk.mem_source a).1 ha
      exact hWf i a h1 (by linarith [hpow n 20 (by norm_num)])
  have hWinner : ∀ n i, ∀ a ∈ innerSide (U' n).c S.coord (t n ^ 3), Wm n i a = 1 := by
    rintro n i a (ha | ⟨q, ⟨hq, hqs, hqb⟩, rfl⟩)
    · rw [← (newMap (U' n).c).right_inv ha]
      exact hWnew n i _ ((newMap (U' n).c).map_target ha)
    · rw [hWold n i q hq]
      exact hWf i q hqs (by linarith [hpow n 3 (by norm_num), mem_ball_zero_iff.1 hqb])
  -- the windows
  obtain ⟨ρ, hρ, hturn⟩ := Bubble.exists_radius_eventually_turn_of_eqOn
    T.isClosedEmbedding.isEmbedding fun i => ClassExistence.productMap (d := D.d) (Wf i)
  obtain ⟨ψ, m, c, B', w, p, R, hψ, hgap, hwin, hp, hp0, hp1, hends, hgaps⟩ :=
    T.exists_window_chain_on_domains (A.isStructureFamily_const S.good.1 Unit)
      (fun i a => ⟨(), by funext z; simp⟩)
      (fun r => ⟨id, (), strictMono_id, fun q z hz z' hz' =>
        A.tendsto_chartCoeff S.good.1 q hz hz'⟩)
      (Z := fun n => (U' n).centre) (δ := fun n => 2 * δ n) (by simpa using hδ.const_mul 2)
      (r := fun _ => ()) (D := fun n => (U' n).offSquares) (v := fun n => (U' n).outer)
      (fun n z hz i => lt_of_lt_of_le (by linarith [hδ0 n] : δ n < 2 * δ n)
        (not_lt.1 fun h => hz.2 (mem_iUnion.2 ⟨i, mem_ball.2 h⟩)))
      (fun n => (U' n).isStripSolution_outer hχ) (A := (C₀ : ℝ) * ((K : ℝ) * M))
      (fun n => hC₀ hχ (hδ0 n) (U' n))
      (x := x.1) (y := y.1) ⟨x.2.2, x.2.1⟩ ⟨y.2.2, y.2.1⟩
      (fun n => (exists_forall_dist_lt T.isClosedEmbedding.continuous (U' n).tendsto_outer.1
        (U' n).tendsto_outer.2).1)
      (fun n => (exists_forall_dist_lt T.isClosedEmbedding.continuous (U' n).tendsto_outer.1
        (U' n).tendsto_outer.2).2) hρ
  -- the limits that are not constant
  let keep : Fin m → Prop := fun j =>
    ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w j z ≠ p j.castSucc
  have hconst : ∀ j, ¬ keep j → p j.castSucc = p j.succ := fun j hj => by
    refine T.isClosedEmbedding.injective (eq_of_forall_dist_le fun ε hε => ?_)
    obtain ⟨R', hR'⟩ := (hends j).2 ε hε
    have h := hR' (0, R') ⟨left_mem_Icc.2 zero_le_one, mem_Ici.2 le_rfl⟩
    rw [not_not.1 fun h => hj ⟨_, ⟨left_mem_Icc.2 zero_le_one, mem_univ R'⟩, h⟩] at h
    exact h.le
  obtain ⟨l, ι, p', hι, hp'0, hp'1, hp', hcard⟩ := Bubble.exists_subchain p keep
    (fun j => if keep j then (1 : ℕ) else 0) fun j hj => ⟨hconst j hj, if_neg hj⟩
  have hrange : ∀ j, keep j → j ∈ range ι := fun j hj => by
    have h : Finset.univ.image ι = Finset.univ.filter keep := by
      refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hp' i).1⟩
      · rw [Finset.card_image_of_injective _ hι, Finset.card_filter, ← hcard]
        simp [(fun i => (hp' i).1)]
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
    exact ⟨i, hi⟩
  refine ⟨ψ, l, fun n i => c n (ι i), fun i => B' (ι i), fun i => w (ι i), p', hψ,
    fun i j hij => ?_, fun j => ⟨(hwin (ι j)).1.choose_spec, (hwin (ι j)).2.2⟩, fun i => ?_,
    hp'0.trans hp0, hp'1.trans hp1, fun i => ⟨(hp' i).2.1.symm ▸ (hends (ι i)).1,
      (hp' i).2.2.symm ▸ (hends (ι i)).2, (hp' i).2.1.symm ▸ (hp' i).1⟩, ?_⟩
  · rcases lt_or_gt_of_ne (hι.ne hij) with h | h
    · exact tendsto_atTop_mono (fun n => le_abs_self _) (hgap _ _ h) |>.congr
        fun n => abs_sub_comm _ _
    · exact tendsto_atTop_mono (fun n => le_abs_self _) (hgap _ _ h)
  · refine Fin.cases ?_ (fun j => ?_) i
    · exact hp'0 ▸ hp 0
    · exact (hp' j).2.2 ▸ hp _
  intro u hu ν N hug hν hN
  -- the discs of all limits
  let v : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) := fun j =>
    if h : ∃ i, ι i = j then u h.choose else ContinuousMap.const _ (p j.castSucc)
  have hvι : ∀ i, v (ι i) = u i := fun i => by
    have h : ∃ i', ι i' = ι i := ⟨i, rfl⟩
    simp only [v, dif_pos h]
    rw [hι h.choose_spec]
  have hvc : ∀ j, j ∉ range ι → v j = ContinuousMap.const _ (p j.castSucc) := fun j hj =>
    dif_neg fun ⟨i, hi⟩ => hj ⟨i, hi⟩
  have hvw : ∀ j, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm (v j) z = w j z := by
    intro j z hz
    by_cases hj : j ∈ range ι
    · obtain ⟨i, rfl⟩ := hj
      rw [hvι]
      exact hug i z hz
    · rw [hvc j hj, not_not.1 fun h => hj (hrange j ⟨z, hz, h⟩)]
      simp only [stripForm, diskExtension]
      split_ifs <;> rfl
  have hvends : ∀ j, v j StripPath.bottomPoint = p j.castSucc ∧
      v j StripPath.topPoint = p j.succ := by
    intro j
    by_cases hj : j ∈ range ι
    · obtain ⟨i, rfl⟩ := hj
      rw [hvι, ← (hp' i).2.1, ← (hp' i).2.2]
      exact ⟨(hu i).1 _ rfl, (hu i).2.1 _ rfl⟩
    · rw [hvc j hj]
      exact ⟨rfl, hconst j fun h => hj (hrange j h)⟩
  let G : ℕ → Fin D.d ⊕ Fin D.d → C(closedBall (0 : ℂ) 1, Circle) := fun n i =>
    (ClassExistence.productMap (d := D.d + 1) (Wm (ψ n) i)).comp (U' (ψ n)).disc
  have hgen : ∀ n i (g : D.Generator),
      ClassExistence.productMap (Wm n i) (modelGenerator (U' n).target (U' n).disjoint g).1 =
        ClassExistence.productMap (Wf i) g.1 := fun n i g =>
    productMap_modelGenerator (hWold n i) (hWnew n i) g
  have hev := hturn (c := c) (B := B') (u := fun n => (U' (ψ n)).outer)
    (O := fun n => (U' (ψ n)).offSquares) (G := G) (v := v) (p := p) (R := R) hgap
    (fun j => (hwin j).2.2.1.finite)
    (fun j => (hwin j).2.2.1.tendsto.congr_right fun z hz => congrArg e (hvw j z hz.1).symm)
    (fun j z hz => by
      obtain ⟨r, hr, hev⟩ := (hwin j).2.2.2 z hz
      refine ⟨r, hr, hev.mono fun n hn y hy i => not_le.1 fun hle =>
        disjoint_left.1 (hn i) hy (mem_closedBall.2 ?_)⟩
      have hd : dist y (((U' (ψ n)).centre i).1, ((U' (ψ n)).centre i).2 - c n j) =
          dist (y.1, y.2 + c n j) ((U' (ψ n)).centre i) := by
        simp only [Prod.dist_eq, Real.dist_eq]
        ring_nf
      linarith [hδ0 (ψ n)])
    (fun n i z hz hoff => by
      have hG : stripForm (G n i) z =
          ClassExistence.productMap (Wm (ψ n) i) (stripForm (U' (ψ n)).disc z) := by
        simp only [stripForm, diskExtension]
        split_ifs <;> rfl
      have hy := ((U' (ψ n)).split_and_near z hz hoff).1
      obtain ⟨hsrc, hin⟩ := (mem_splitChart_source _ _ _).1 (OpenPartialHomeomorph.map_target _ hy)
      rw [hG, ← OpenPartialHomeomorph.right_inv _ hy, coe_splitChart]
      exact productMap_gluePoint _ (fun a ha => hWold _ i a (hsrc a ha).1) (hWinner _ i _ hin))
    (fun n i => ⟨by
      show ClassExistence.productMap (Wm (ψ n) i) ((U' (ψ n)).disc StripPath.bottomPoint) = _
      exact ((congrArg _ ((U' (ψ n)).mem_moduliSpace.2.1.1 _ rfl)).trans
        (hgen (ψ n) i x)).trans (congrArg _ hp0.symm),
      by
      show ClassExistence.productMap (Wm (ψ n) i) ((U' (ψ n)).disc StripPath.topPoint) = _
      exact ((congrArg _ ((U' (ψ n)).mem_moduliSpace.2.1.2.1 _ rfl)).trans
        (hgen (ψ n) i y)).trans (congrArg _ hp1.symm)⟩)
    hvends
    (hgaps.mono fun n hn j s h1 h2 r hr => ⟨fun i =>
      lt_of_lt_of_le (by linarith [hδ0 (ψ n)] : δ (ψ n) < 2 * δ (ψ n))
        ((hn j s h1 h2 r hr).1 i).le, (hn j s h1 h2 r hr).2⟩)
  -- the index of the chain
  filter_upwards [hev] with n hn
  obtain ⟨-, hW, hcls, -⟩ := id (U' (ψ n)).mem_moduliSpace
  let q : Fin (l + 1) → D.Generator := fun i => ⟨p' i, by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hp'0 ▸ ⟨(hp 0).2, (hp 0).1⟩
    · exact (hp' j).2.2 ▸ ⟨(hp _).2, (hp _).1⟩⟩
  refine index_sub_eq_of_turns (U' (ψ n)).target (U' (ψ n)).disjoint hk1 S.index
    hU hV (U' := fun i => Wm (ψ n) (Sum.inl i)) (V' := fun i => Wm (ψ n) (Sum.inr i))
    (fun i => ⟨hWold (ψ n) (Sum.inl i), hWnew (ψ n) (Sum.inl i)⟩)
    (fun i => ⟨hWold (ψ n) (Sum.inr i), hWnew (ψ n) (Sum.inr i)⟩) (x := x) (y := y) hW
    (by rw [hcls]; exact hμ _) (by rw [hcls]; exact (U' (ψ n)).isClassMultiplicity S.index)
    (p := q) (Subtype.ext (hp'0.trans hp0)) (Subtype.ext (hp'1.trans hp1)) hu hν hN ?_
  intro Wx W₀ hW₀ Θ Θ' hΘ hΘ'
  obtain ⟨i₀, rfl, rfl⟩ : ∃ i₀, Wx = Wm (ψ n) i₀ ∧ W₀ = Wf i₀ := by
    obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hW₀
    exacts [⟨Sum.inl i, h1, h2⟩, ⟨Sum.inr i, h1, h2⟩]
  let Φ : Fin m → C(closedBall (0 : ℂ) 1, ℝ) := fun j =>
    if h : ∃ i, ι i = j then Θ' h.choose
    else ContinuousMap.const _ (Complex.arg (ClassExistence.productMap (Wf i₀) (p j.castSucc)))
  have hΦι : ∀ i, Φ (ι i) = Θ' i := fun i => by
    have h : ∃ i', ι i' = ι i := ⟨i, rfl⟩
    simp only [Φ, dif_pos h]
    rw [hι h.choose_spec]
  refine (hn i₀ Θ Φ hΘ fun j z => ?_).trans (Fintype.sum_of_injective ι hι _ _ (fun j hj => ?_)
    fun i => by rw [hΦι]).symm
  · by_cases hj : j ∈ range ι
    · obtain ⟨i, rfl⟩ := hj
      rw [hΦι, hvι]
      exact hΘ' i z
    · simp only [Φ, hvc j hj, dif_neg fun h : ∃ i, ι i = j => hj h]
      exact Circle.exp_arg _
  · simp [Φ, dif_neg fun h : ∃ i, ι i = j => hj h]

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
