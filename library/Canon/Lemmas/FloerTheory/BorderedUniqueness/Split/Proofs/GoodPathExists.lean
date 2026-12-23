/-
Good paths of the capped pieces of a glued diagram exist near the complex structure.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Families
import Canon.Lemmas.FloerApplications.Based.Stab.ContainingData
import Canon.Lemmas.FloerApplications.Based.TR.Proofs.GenericRegularity
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Admissible
import Canon.Lemmas.FloerTheory.BorderedUniqueness.HasUnitCycle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.GoodPaths

/-!
# Good paths of the capped pieces

The two capped pieces of a glued diagram share their surface, so they have data with the same open
set and metric, and a path that is generic for both may be chosen as near the complex structure as
wanted.  The regions of their basepoints come close to every point outside a smaller core, so
scaling that path to the complex structure outside the right core keeps it regular for both.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.exists_marks`: marks avoiding a nowhere dense set.
* `FloerTheory.BorderedUniqueness.Cap.exists_commonData`: data with the same marks, open set and
  metric for both pieces.
* `FloerTheory.BorderedUniqueness.Cap.exists_goodPath`: good paths of families on the capped pieces
  that have only the region of the basepoint outside a smaller core.
* `FloerTheory.BorderedUniqueness.Cap.exists_isGoodRight`: good right paths near the complex
  structure.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter HeegaardFloer FloerAnalysis Manifold3 BorderedFloer BorderedFloer.Gluing
open FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower
  isDiagramFamily_upper)
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W)

/-- The points off the glued circles are dense. -/
theorem dense_compl_glued :
    Dense (circleSet (lowerCircle L H) ∪ circleSet (upperCircle L H))ᶜ := by
  rw [compl_union]
  exact (dense_compl_lower L H).inter_of_isOpen_left (dense_compl_upper L H)
    (isClosed_iUnion_of_finite fun a =>
      (isCompact_range ((lowerCircle_spec L H).1 a).contMDiff.continuous).isClosed).isOpen_compl

/-- An open set that holds the upper circles of the capped pieces, has closure inside the right
core and complement in the closure of the regions of their basepoints. -/
theorem exists_confiningSet : ∃ U : Set (GluedSurface L H), IsOpen U ∧
    closure U ⊆ interior (rightCore L H) ∧ ∀ i, (∀ k, range ((cappedBased L H i).upper k) ⊆ U) ∧
      Uᶜ ⊆ closure (cappedBased L H i).baseRegion := by
  have hcpt : ∀ ρ : ℝ, 1 / 16 < ρ → ρ < 1 →
      IsClosed (right L H '' (H.endChart.symm '' ball 0 ρ)ᶜ) := fun ρ h h1 =>
    ((H.endChart.symm.isOpen_image_of_subset_source isOpen_ball fun z hz =>
        mem_endChart_target H ((mem_ball_zero_iff.1 hz).trans h1)).isClosed_compl.isCompact
      ).image_of_continuousOn ((right L H).continuousOn.mono fun y hy =>
        mem_right_of_notMem L H le_rfl (notMem_disc_of_ball h hy)) |>.isClosed
  refine ⟨right L H '' (H.endChart.symm '' closedBall 0 (5 / 12))ᶜ,
    (right L H).isOpen_image_of_subset_source
      (isCompact_disc H (by norm_num)).isClosed.isOpen_compl
      fun y hy => mem_right_of_notMem L H (by norm_num) hy, ?_, fun i => ⟨fun k => ?_, ?_⟩⟩
  · refine (closure_minimal (image_mono (compl_subset_compl.2 (image_mono ball_subset_closedBall)))
      (hcpt _ (by norm_num) (by norm_num))).trans ?_
    rintro _ ⟨y, hy, rfl⟩
    exact right_mem_interior_rightCore L H (notMem_disc_of_ball (by norm_num) hy)
  · rintro _ ⟨s, rfl⟩
    exact ⟨_, notMem_disc H (beta_notMem H k s) (closedBall_subset_ball (by norm_num)), rfl⟩
  -- off the glued circles and the outer part of the right piece there is only the base region
  set N := (right L H '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ)ᶜ with hN
  set G := circleSet (lowerCircle L H) ∪ circleSet (upperCircle L H) with hG
  set B := cappedBased L H i
  have hsub : Gᶜ ⊆ offCurves (range ∘ B.lower) (range ∘ B.upper) := fun p hp h => hp <| by
    rcases h with h | h <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
    · exact .inl (mem_iUnion.2 ⟨cappedIndex L H i k, hk⟩)
    · exact .inr (mem_iUnion.2 ⟨Sum.inr k, hk⟩)
  have hbase : N ∩ Gᶜ ⊆ B.baseRegion := by
    rintro p ⟨hpN, hpG⟩
    rcases exists_outer_or_neck L H p with ⟨x, hx, rfl⟩ | hy | ⟨r, hr, θ, hθ, rfl⟩
    · exact mem_baseRegion_cappedBased L H i (hsub hpG) (left_notMem_interior_rightCore L H hx)
    · obtain ⟨y, hy, rfl⟩ := hy
      exact absurd ⟨y, hy, rfl⟩ hpN
    · obtain ⟨θ', hθ'⟩ := exists_neck_path L H ⟨hr.1.le, hr.2.le⟩ hθ fun h => hpG (.inl h)
      have hq := mem_baseRegion_cappedBased L H i
        (hsub (connectedComponentIn_subset _ _ hθ'))
        (left_notMem_interior_rightCore L H (halfPoint_notMem L θ'))
      have hc := connectedComponentIn_mono _ hsub hθ'
      obtain ⟨m, hm⟩ := mem_iUnion.1 hq
      refine mem_iUnion.2 ⟨m, ?_⟩
      rw [connectedComponentIn_eq hm, ← connectedComponentIn_eq hc]
      exact mem_connectedComponentIn (hsub hpG)
  intro p hp
  have hpN : p ∈ N := fun ⟨y, hy, he⟩ => hp ⟨y, notMem_disc_of_ball (by norm_num) hy, he⟩
  exact closure_mono hbase
    ((dense_compl_glued L H).open_subset_closure_inter
      (hcpt _ (by norm_num) (by norm_num)).isOpen_compl hpN)

/-- **Marks.**  Finitely many points off the glued curves extend to marks with the basepoint that
meet every region and avoid a given closed nowhere dense set without the basepoint. -/
theorem exists_marks {Q F : Set (GluedSurface L H)} (hQ : Q.Finite)
    (hQoff : Q ⊆ offCurves (range ∘ (gluedBased L H).lower) (range ∘ (gluedBased L H).upper))
    (hF : interior F = ∅) (hQF : Disjoint Q F) (hw : gluedBasepoint L H ∉ F) :
    ∃ M : Set (GluedSurface L H), M.Finite ∧ Q ⊆ M ∧ gluedBasepoint L H ∈ M ∧ Disjoint M F ∧
      M ⊆ offCurves (range ∘ (gluedBased L H).lower) (range ∘ (gluedBased L H).upper) ∧
      MeetsEveryRegion (range ∘ (gluedBased L H).lower) (range ∘ (gluedBased L H).upper) M := by
  set D := gluedBased L H with hD
  set Ω := (⋃ k, range (D.lower k) ∪ range (D.upper k))ᶜ with hΩ
  have hoff : offCurves (range ∘ D.lower) (range ∘ D.upper) = Ω := by
    rw [hΩ, iUnion_union_distrib]; rfl
  have hΩo : IsOpen Ω := (isClosed_iUnion_of_finite fun k =>
    (isCompact_range (D.lower_isSmoothEmbedding k).isEmbedding.continuous).isClosed.union
      (isCompact_range (D.upper_isSmoothEmbedding k).isEmbedding.continuous).isClosed).isOpen_compl
  have hwΩ : gluedBasepoint L H ∈ Ω := (hoff.symm.trans (offCurves_gluedBased L H)).ge
    fun h => h.elim (isPreconnected_compl_lowerCircle L H).2
      (isPreconnected_compl_upperCircle L H).2
  obtain ⟨M₀, hM₀, hwM, hoff₀, hmeet⟩ := Diag.exists_finite_meetsEveryRegion
    D.isCurveFamily_lower D.isCurveFamily_upper D.transverse (finite_singleton (gluedBasepoint L H))
    (disjoint_singleton_left.2 hwΩ)
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hpick : ∀ z : M₀, ∃ z', z' ∈ connectedComponentIn Ω z.1 ∧ z' ∉ F := fun z => by
    by_contra! h
    have := hF ▸ interior_maximal h hΩo.connectedComponentIn
      (mem_connectedComponentIn fun hz => disjoint_left.1 hoff₀ z.2 hz)
    exact this
  choose f hf hfF using hpick
  have := hM₀.to_subtype
  refine ⟨Q ∪ {gluedBasepoint L H} ∪ range f,
    (hQ.union (finite_singleton _)).union (finite_range f),
    fun z hz => .inl (.inl hz), .inl (.inr rfl),
    disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨hQF, disjoint_singleton_left.2 hw⟩,
      disjoint_left.2 (by rintro _ ⟨z, rfl⟩; exact hfF z)⟩,
    (union_subset (union_subset (hQoff.trans hoff.subset) (singleton_subset_iff.2 hwΩ))
      (by rintro _ ⟨z, rfl⟩; exact connectedComponentIn_subset _ _ (hf z))).trans hoff.ge,
    fun x hx => ?_⟩
  obtain ⟨z, hz, hzc⟩ := hmeet x hx
  exact ⟨f ⟨z, hz⟩, .inr ⟨_, rfl⟩, connectedComponentIn_eq hzc ▸ hf ⟨z, hz⟩⟩

/-- Marks of the glued diagram meet every region of a capped piece. -/
theorem meetsEveryRegion_cappedBased (i : Fin 2) {M : Set (GluedSurface L H)}
    (hM : MeetsEveryRegion (range ∘ (gluedBased L H).lower) (range ∘ (gluedBased L H).upper) M) :
    MeetsEveryRegion (range ∘ (cappedBased L H i).lower) (range ∘ (cappedBased L H i).upper) M := by
  set B := cappedBased L H i
  intro x hx
  have : LocallyConnectedSpace B.Surface := ChartedSpace.locallyConnectedSpace ℂ B.Surface
  have ho : IsClosed (⋃ k, range (B.lower k) ∪ range (B.upper k)) :=
    isClosed_iUnion_of_finite fun k =>
      (isCompact_range (B.lower_isSmoothEmbedding k).isEmbedding.continuous).isClosed.union
        (isCompact_range (B.upper_isSmoothEmbedding k).isEmbedding.continuous).isClosed
  obtain ⟨y, hy, hyG⟩ :=
    (dense_compl_glued L H).inter_open_nonempty _ ho.isOpen_compl.connectedComponentIn
    ⟨x, mem_connectedComponentIn hx⟩
  obtain ⟨z, hz, hzc⟩ := hM y (by
    rw [iUnion_union_distrib]
    exact fun h => hyG (by
      rw [← circleSet_comp (lowerCircle L H) (lowerIndex L H),
        ← circleSet_comp (upperCircle L H) (upperIndex L H)]
      exact h))
  refine ⟨z, hz, (connectedComponentIn_eq hy).ge (connectedComponentIn_mono _
    (compl_subset_compl.2 fun p hp => ?_) hzc)⟩
  obtain ⟨k, ⟨t, ht⟩ | ⟨t, ht⟩⟩ := mem_iUnion.1 hp
  · exact mem_iUnion.2 ⟨pieceLower L H i (.inr k),
      .inl ⟨t, (congrFun (lower_pieceLower L H i k) t).trans ht⟩⟩
  · exact mem_iUnion.2 ⟨pieceUpper L H (.inr k),
      .inr ⟨t, (congrFun (upper_pieceUpper L H (.inr k)) t).trans ht⟩⟩

/-- **Common data.**  For marks of the glued diagram with the basepoint the two capped pieces have
data with these marks and one open set and metric. -/
theorem exists_commonData {M : Set (GluedSurface L H)} (hMf : M.Finite)
    (hMoff : M ⊆ offCurves (range ∘ (gluedBased L H).lower) (range ∘ (gluedBased L H).upper))
    (hMw : gluedBasepoint L H ∈ M)
    (hM : MeetsEveryRegion (range ∘ (gluedBased L H).lower) (range ∘ (gluedBased L H).upper) M) :
    ∃ A : ∀ i, AnalyticData (cappedBased L H i), ∀ i, (A i).marked = M ∧
      (A i).nearDiagonal = (A 0).nearDiagonal ∧ (A i).metric = (A 0).metric := by
  replace hMoff := hMoff.trans (offCurves_gluedBased L H).subset
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  obtain ⟨g, hg⟩ := FloerAnalysis.Diag.exists_hermitianMetric (S := GluedSurface L H)
  have : CompactSpace (SymmetricProductSpace (GluedSurface L H) H.genus) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set Z : Set (SymmetricProductSpace (GluedSurface L H) H.genus) :=
    SymmetricProductSpace.mk '' ({p | ¬ Function.Injective p} ∪ {p | ∃ k, p k ∈ M}) with hZdef
  have hZ : IsClosed Z := by
    refine ((IsClosed.union ?_ ?_).isCompact.image SymmetricProductSpace.mk.continuous).isClosed
    · have h : {p : Fin H.genus → GluedSurface L H | ¬ Function.Injective p} =
          ⋃ a, ⋃ b, {p | a ≠ b ∧ p a = p b} := by
        ext p
        simp only [mem_ofPred_eq, mem_iUnion, Function.Injective]
        push Not
        exact exists_congr fun a => exists_congr fun b => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      rw [h]
      refine isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite fun b => ?_
      by_cases hab : a = b
      · simp [hab]
      · simpa [hab] using isClosed_eq (continuous_apply a) (continuous_apply b)
    · have h : {p : Fin H.genus → GluedSurface L H | ∃ k, p k ∈ M} =
          ⋃ k, (fun p : Fin H.genus → GluedSurface L H => p k) ⁻¹' M := by ext p; simp
      rw [h]
      exact isClosed_iUnion_of_finite fun k => hMf.isClosed.preimage (continuous_apply k)
  have hoff : ∀ i, Disjoint M (⋃ k, range ((cappedBased L H i).lower k) ∪
      range ((cappedBased L H i).upper k)) := fun i => disjoint_left.2 fun p hp h => by
    obtain ⟨k, h⟩ := mem_iUnion.1 h
    exact hMoff hp (h.imp (fun h => mem_iUnion.2 ⟨cappedIndex L H i k, h⟩)
      fun h => mem_iUnion.2 ⟨Sum.inr k, h⟩)
  set T : Fin 2 → Set (SymmetricProductSpace (GluedSurface L H) H.genus) := fun i =>
    torus (range ∘ (cappedBased L H i).lower) ∪
    torus (range ∘ (cappedBased L H i).upper)
  have hinj : ∀ (c : Fin H.genus → Circle → GluedSurface L H),
      Pairwise (fun a b => Disjoint (range (c a)) (range (c b))) → ∀ q : Fin H.genus → _,
      (∀ a, q a ∈ range (c a)) → Function.Injective q := fun c hc q hq a b hab =>
    by_contra fun hne => disjoint_left.1 (hc hne) (hq a) (hab ▸ hq b)
  have hZT : Z ⊆ (⋃ i, T i)ᶜ := by
    rintro _ ⟨p, hp, rfl⟩ h
    obtain ⟨i, h⟩ := mem_iUnion.1 h
    rcases h with ⟨q, hq, he⟩ | ⟨q, hq, he⟩ <;>
      obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 he
    all_goals rcases hp with hp | ⟨k, hk⟩
    · exact hp ((hinj _ (cappedBased L H i).lower_disjoint q hq).comp σ.injective)
    · exact disjoint_left.1 (hoff i) hk (mem_iUnion.2 ⟨_, .inl (hq (σ k))⟩)
    · exact hp ((hinj _ (cappedBased L H i).upper_disjoint q hq).comp σ.injective)
    · exact disjoint_left.1 (hoff i) hk (mem_iUnion.2 ⟨_, .inr (hq (σ k))⟩)
  obtain ⟨V, hV, hZV, hVT⟩ := normal_exists_closure_subset hZ
    (isClosed_iUnion_of_finite fun i =>
      FarFloer.Based.isClosed_tori (D := cappedBased L H i)).isOpen_compl hZT
  have hdis : ∀ i, Disjoint (closure V) (T i) := fun i =>
    (subset_compl_iff_disjoint_right.1 hVT).mono_right (subset_iUnion T i)
  exact ⟨fun i =>
    { marked := M
      nearDiagonal := V
      metric := g
      isData := ⟨hMf, hoff i, hV, (image_mono subset_union_left).trans hZV,
        (image_mono subset_union_right).trans hZV, (hdis i).mono_left subset_closure, hg⟩
      meetsEveryRegion := meetsEveryRegion_cappedBased L H i hM
      disjoint_closure := hdis i
      w_mem := fun _ => hMw },
    fun _ => ⟨rfl, rfl, rfl⟩⟩

variable {L H}

/-- Scaling the paths near the complex structure leaves them near it. -/
theorem setOf_scaledPath_mem {D : BasedDiagram} (A : FarFloer.Based.NearlySymmetricData D)
    {ρ : SymmetricProductSpace D.Surface D.d → ℝ}
    (hρ : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, ℝ) ∞ ρ) (hρI : ∀ x, ρ x ∈ Icc (0 : ℝ) 1)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d))) :
    {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
      A.IsPath K → Scaling.scaledPath (fun _ => ρ) K ∈ O} ∈
      𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)) := by
  refine mem_inf_principal.1 ?_
  set j : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    complexStructurePath (SymmetricProductSpace D.Surface D.d)
  set l := 𝓝[{K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
    A.IsPath K}] j
  have h := tendsto_scaledPath A hρ hρI (l := comap Subtype.val l)
    (J := fun K : {K // A.IsPath K} => K.1) (fun K => K.2) A.isPath_complexStructurePath
    (tendsto_comap.mono_right nhdsWithin_le_nhds)
  rw [scaledPath_complexStructurePath (d := D.d)] at h
  obtain ⟨t, ht, hts⟩ := mem_comap.1 (h hO)
  refine mem_of_superset (inter_mem ht (mem_inf_of_right (mem_principal_self _))) fun K hK => ?_
  exact mem_preimage.1 (@hts ⟨K, hK.2⟩ (mem_preimage.2 hK.1))

/-- **Good paths of families on the capped pieces.**  Let two admissible families have, outside a
set `U` with closure inside the right core that holds the upper circles, only the regions of the
basepoints.  For data with one open set and metric there is, as near the complex structure as
wanted, a path that is the complex structure outside the core and free regular for both. -/
theorem exists_goodPath {c : Fin 2 → Fin H.genus → Circle → GluedSurface L H}
    (hc : ∀ i, IsDiagramFamily (cappedBased L H i) (c i))
    (hcu : ∀ i, CurveFamily.Crosses (c i) (cappedBased L H i).upper)
    (hadm : ∀ i,
      (withCircles (hc i) (isDiagramFamily_upper (cappedBased L H i)) (hcu i)).IsAdmissible)
    {U : Set (GluedSurface L H)} (hUC : closure U ⊆ interior (rightCore L H))
    (hup : ∀ i k, range ((cappedBased L H i).upper k) ⊆ U)
    (hout : ∀ i, Uᶜ ⊆ closure
      (withCircles (hc i) (isDiagramFamily_upper (cappedBased L H i)) (hcu i)).baseRegion)
    (A : ∀ i, AnalyticData
      (withCircles (hc i) (isDiagramFamily_upper (cappedBased L H i)) (hcu i)))
    (hV : ∀ i, (A i).nearDiagonal = (A 0).nearDiagonal) (hg : ∀ i, (A i).metric = (A 0).metric)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus))}
    (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus))) :
    ∃ J ∈ O, (∀ s ∈ Icc (0 : ℝ) 1, ∀ z, (∃ a ∈ points z, a ∉ rightCore L H) →
        ∀ v : Fin H.genus → ℂ, J s z v = Complex.I • v) ∧
      ∀ i, (A i).IsPath J ∧
        IsFreeRegular (withCircles (hc i) (isDiagramFamily_upper (cappedBased L H i)) (hcu i)) J :=
    by
  let B : Fin 2 → BasedDiagram := fun i =>
    withCircles (hc i) (isDiagramFamily_upper (cappedBased L H i)) (hcu i)
  have isPath_iff : ∀ i (J : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
      (A i).IsPath J ↔ (A 0).IsPath J := fun i J => by
    simp only [FarFloer.Based.NearlySymmetricData.IsPath, hV i, hg i]
  have : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨ρ, O', hρ, hρI, hO', hFO, hρ1, hρ0⟩ :=
    exists_tupleCutoff (d := H.genus) (F := closure U) isClosed_closure isOpen_interior hUC
  have hregev := fun i => eventually_scaledPath_regular (A i)
    (hadm i) hp hp' hρ hρI hO' hρ1
    ((discValues_subset_of_baseRegion (D := B i) (hup i) (hout i)).trans hFO)
  -- regular paths are generic for both
  have hgen : ∀ i, (A 0).HoldsForGenericPath fun K => ∀ (x y : (B i).Generator) φ,
      ∀ v ∈ moduliSpace 𝓘(ℝ, Fin H.genus → ℂ) K (TR.lowerTorus (B i))
        (TR.upperTorus (B i)) x.1 y.1 φ,
      (∃ z z', v z ≠ v z') → TR.IsRegularDisc 4 K (TR.lowerTorus (B i))
        (TR.upperTorus (B i)) x.1 y.1 v := by
    intro i
    let P := fun (K : EndomorphismPath 𝓘(ℝ, Fin (B i).d → ℂ)
        (SymmetricProductSpace (B i).Surface (B i).d)) =>
      ∀ (x y : (B i).Generator) φ,
        ∀ v ∈ moduliSpace 𝓘(ℝ, Fin H.genus → ℂ) K (TR.lowerTorus (B i))
          (TR.upperTorus (B i)) x.1 y.1 φ,
        (∃ z z', v z ≠ v z') → TR.IsRegularDisc 4 K (TR.lowerTorus (B i))
          (TR.upperTorus (B i)) x.1 y.1 v
    have h := TR.holdsForGenericPath_regularDiscs (A := A i) hp hp'
      (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs (A i))) (P := P)
      fun K hK x y φ v ⟨_, hW, _, hhol⟩ hne => hK x y v ⟨hW, hhol⟩ hne
    obtain ⟨G, hG⟩ := h
    have key : ∀ S S' : Set (PathSpace.Family (Fin H.genus → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface H.genus)), S = S' →
        ∀ Q : _ → Prop, (∃ G : Set S, IsGδ G ∧ Dense G ∧ ∀ K ∈ G, Q K.1) →
        ∃ G : Set S', IsGδ G ∧ Dense G ∧ ∀ K ∈ G, Q K.1 := by
      rintro S _ rfl Q h
      exact h
    exact key _ _ ((A i).nearlySymmetricPaths_eq.trans ((Set.ext fun K =>
      isPath_iff i K).trans (A 0).nearlySymmetricPaths_eq.symm)) P ⟨G, hG⟩
  -- scale one of them
  set j : EndomorphismPath 𝓘(ℝ, Fin (B 0).d → ℂ)
      (SymmetricProductSpace (B 0).Surface (B 0).d) :=
    complexStructurePath (SymmetricProductSpace (B 0).Surface (B 0).d)
  have hscale := setOf_scaledPath_mem (A 0).toNearlySymmetricData hρ hρI hO
  obtain ⟨K, ⟨hKO, hKR⟩, hKpath, hKreg⟩ := (A 0).exists_generic_near_complexStructure
    ((A 0).toNearlySymmetricData.holdsForGenericPath_forall hgen)
    (inter_mem hscale (iInter_mem.2 fun i => mem_inf_principal.1 (hregev i)))
  have hR := fun i => mem_iInter.1 hKR i ((isPath_iff i K).2 hKpath)
  refine ⟨Scaling.scaledPath (fun _ => ρ) K, hKO hKpath, fun t _ x hx v => ?_,
    fun i => ⟨(hR i).1, fun x y φ μ _ hφ _ u hu hne =>
      (hR i).2 x y φ hφ u hu (hKreg i x y φ) hne⟩⟩
  obtain ⟨a, ha, haC⟩ := hx
  show Scaling.scaleToI (ρ x) (Scaling.modelMap (K t x)) v = _
  rw [hρ0 x ⟨a, ha, fun h => haC (interior_subset h)⟩, Scaling.scaleToI_zero]
  rfl

/-- **Good paths.**  For data with one open set and metric there is, as near the complex structure
as wanted, a right path good for both capped pieces, when these are admissible. -/
theorem exists_isGoodRight (hH : ∀ i, (cappedBased L H i).IsAdmissible)
    (A : ∀ i, AnalyticData (cappedBased L H i))
    (hV : ∀ i, (A i).nearDiagonal = (A 0).nearDiagonal) (hg : ∀ i, (A i).metric = (A 0).metric)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus))}
    (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus))) :
    ∃ J ∈ O, IsGoodRight L H A J := by
  obtain ⟨U, -, hUC, hU⟩ := exists_confiningSet L H
  exact exists_goodPath (c := fun i => (cappedBased L H i).lower)
    (fun i => isDiagramFamily_lower _) (fun i => (cappedBased L H i).transverse)
    hH hUC (fun i => (hU i).1) (fun i => (hU i).2)
    A hV hg hO

end FloerTheory.BorderedUniqueness.Cap

end
