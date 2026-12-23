/-
Short necks of all small sizes over a marked surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.KeptSurfaces
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NeckSurfaces
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.OfficialPath
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PlainNeck

/-!
# Short necks over a marked surface exist

When the tuples with a point in the disc are in the open set of the data, a path of the data gives
plain paths over the necks of all small sizes.  They are short necks, read on one surface, and paths
of data there.

## Main results

* `FurtherProofs.FloerNaturality.NeckPlace.IsQuiet.isPlainBase`: plain paths for quiet data.
* `FurtherProofs.FloerNaturality.exists_isNeckOver`: the short necks.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Stab SymmetricProductSpace
open FloerAnalysis.PairBlend FloerAnalysis.SymFamily FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {N : NeckPlace D} {A A' : AnalyticData D}
  {Z : MarkedSurface D.Surface}

/-- Quiet data, carried to a marked surface. -/
theorem NeckPlace.IsQuiet.marked (hA : N.IsQuiet A) {N' : NeckPlace (markedDiagram D Z)}
    (hN : IsMatched N.coord N'.coord Z.map) : N'.IsQuiet (markedData Z A) := by
  rintro x ⟨a, ha, has⟩
  obtain ⟨p, rfl⟩ := mk_surjective x
  obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
  rw [nearDiagonal_markedData]
  exact ⟨SymmetricProductSpace.mk (Z.map.symm ∘ p),
    hA _ ⟨_, mem_points_mk.2 ⟨k, rfl⟩, hN.symm.mem_source _ has⟩,
    (symmetricMap_mk _ _).trans (congrArg SymmetricProductSpace.mk
      (funext fun i => Z.map.apply_symm_apply _))⟩

section Base

variable {c : BoundaryCoordinates D.Surface 1} {l : ℝ} {hc : IsShrunkCoordinate c N.coord l}
  {B : AnalyticData (N.model hc)} {K K' : ℝ≥0}

/-- The constant of the data of a neck may be larger. -/
theorem IsNeckData.mono (h : IsNeckData N hc A K B) (hK : K ≤ K') : IsNeckData N hc A K' B where
  hasAreaBound := h.hasAreaBound.mono hK
  metric_old := h.metric_old
  norm_le e he he' he'' y hy v := (h.norm_le e he he' he'' y hy v).trans
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hK)
      ((mul_nonneg (inner_one_pos _).le (Complex.normSq_nonneg _)).trans_eq
        (inner_self_eq B.isInvariantI_metric _ _).symm))

/-- **Plain paths for quiet data**: every path of the data gives plain paths for the data of a neck
with the standard open set. -/
theorem NeckPlace.IsQuiet.isPlainBase (hA : N.IsQuiet A)
    (hB : B.nearDiagonal = neckNearDiagonal c A.nearDiagonal) {χ : AngleTorus → ℝ}
    {U : Set AngleTorus} (hχ : IsCrossingCutoff U χ) {J : D.target.Path D.d} (hJ : A.IsPath J) :
    IsPlainBase N hc A B χ J where
  isPath := hJ
  eq_I s hs x := fun ⟨a, ha, has, _⟩ => hJ.2.1 s hs x (hA x ⟨a, ha, has⟩)
  eq_I_of_mem s hs x _ e he hx := hJ.2.1 s hs x (by
    by_contra hxA
    rw [hB] at hx
    exact appendPoint_notMem_neckNearDiagonal hc.target hxA
      (fun a ha hac => hxA (hA x ⟨a, ha, ((hc.mem_source a).1 hac).1⟩))
      (not_lt.1 fun h => (hχ.mem_of_ne_zero e he).2 ((mem_torusCoordinates_source e).2 h)) hx)

end Base

/-- A surface that carries the disc of a neck to the disc of another one and agrees with the marked
surface off the disc carries the circles and basepoints of the stabilised diagrams to each other. -/
theorem NeckPlace.sewnDiffeomorph_comp {c : BoundaryCoordinates D.Surface 1} {l l' : ℝ}
    (hc : IsShrunkCoordinate c N.coord l) {N' : NeckPlace (markedDiagram D Z)}
    {c' : BoundaryCoordinates Z.Carrier 1} (hc' : IsShrunkCoordinate c' N'.coord l')
    {φ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Z.Carrier} (h : IsMatched c c' φ)
    (hφ : ∀ x ∉ (N.coord.coord 0).source, φ x = Z.map x) :
    (∀ i, sewnDiffeomorph h ∘ (N.model hc).lower i = (N'.model hc').lower i) ∧
      (∀ i, sewnDiffeomorph h ∘ (N.model hc).upper i = (N'.model hc').upper i) ∧
        ∀ m, sewnDiffeomorph h ((N.model hc).w m) = (N'.model hc').w m := by
  obtain ⟨hl, hu, hw⟩ := notMem_coord_source D N.coord N.disjoint
  have hold : ∀ x ∉ (N.coord.coord 0).source,
      sewnDiffeomorph h (oldMap c x) = oldMap c' (Z.map x) := fun x hx =>
    (sewnDiffeomorph_oldMap h (oldMap_source c ▸
      notMem_small_disc c fun h' => hx ((hc.mem_source x).1 h').1)).trans (congrArg _ (hφ x hx))
  have hnew : ∀ y ∉ (torusCoordinates.coord 0).source,
      sewnDiffeomorph h (newMap c y) = newMap c' y := fun y hy =>
    sewnDiffeomorph_newMap h (newMap_source c hc.target ▸ notMem_small_disc torusCoordinates hy)
  have key : ∀ (γ : Fin D.d → Circle → D.Surface) (δ : Circle → AngleTorus),
      (∀ i t, γ i t ∉ (N.coord.coord 0).source) →
      (∀ t, δ t ∉ (torusCoordinates.coord 0).source) → ∀ i,
      sewnDiffeomorph h ∘ modelCircles D c γ δ i =
        modelCircles (markedDiagram D Z) c' (fun i => Z.map ∘ γ i) δ i := by
    refine fun γ δ hγ hδ i => Fin.lastCases ?_ (fun i => ?_) i
    · rw [modelCircles, modelCircles, Fin.snoc_last, Fin.snoc_last]
      exact funext fun t => hnew _ (hδ t)
    · rw [modelCircles, modelCircles, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact funext fun t => hold _ (hγ i t)
  exact ⟨key D.lower torusLower hl fun t => (mk_notMem_torusCoord_source t).1,
    key D.upper torusUpper hu fun t => (mk_notMem_torusCoord_source t).2, fun m => hold _ (hw m)⟩

/-- The disc is stretched in its interior. -/
theorem stretchedSurface_map (Z : MarkedSurface D.Surface) (t : ℝ) {x : D.Surface}
    (hx : x ∉ (N.coord.coord 0).source ∨ 3 ≤ ‖N.coord.coord 0 x‖) :
    (stretchedSurface N.coord N.target Z t).map x = Z.map x :=
  congrArg Z.map ((exists_stretchFlow N.coord N.target (a := 2) (b := 3) two_pos (by norm_num)
    (by norm_num)).choose_spec.choose_spec.2.2.1 t x hx)

/-- **Short necks exist** for all small sizes, for two data at once.  They are also necks for all
larger sizes. -/
theorem exists_isNeckOver {c : BoundaryCoordinates D.Surface 1}
    {hc : IsShrunkCoordinate c N.coord (1 / 2)} (hA : N.IsQuiet A) (hA' : N.IsQuiet A')
    (hZ : N.IsKeptBy Z)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z.Carrier D.d)}
    (hJ : (markedData Z A).IsPath J) (hJ' : (markedData Z A').IsPath J)
    {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} (hP : IsTorusStructure P) :
    ∃ U ∈ 𝓝 (AngleTorus.mk 1 1), ∃ K : ℝ≥0, ∀ l ∈ Ioc (0 : ℝ) (1 / 64),
      ∃ (X : MarkedSurface (N.model hc).Surface) (Q : _),
        (∀ b ∈ Icc l (1 / 64), IsNeckOver N hc A J U K 1 P b X Q ∧
          IsNeckOver N hc A' J U K 1 P b X Q) ∧
          ∃ B : AnalyticData (N.model hc), (markedData X B).IsPath Q := by
  obtain ⟨N', hN⟩ := hZ.exists_isMatched
  obtain ⟨χ, hχ⟩ := exists_isCrossingCutoff Filter.univ_mem
  obtain ⟨K, hK⟩ := exists_isNeckData N' (markedData Z A) (hA.marked hN)
  obtain ⟨K', hK'⟩ := exists_isNeckData N' (markedData Z A') (hA'.marked hN)
  refine ⟨{e | χ e = 1}, hχ.eventually_eq_one, max K K', fun l hl => ?_⟩
  have hl' : Real.exp (-(-Real.log (2 * l))) / 2 = l := by
    rw [neg_neg, Real.exp_log (by linarith [hl.1]), mul_div_cancel_left₀ _ two_ne_zero]
  have ht : 0 ≤ -Real.log (2 * l) :=
    neg_nonneg.2 (Real.log_nonpos (by linarith [hl.1]) (by linarith [hl.2]))
  obtain ⟨c', hc', -⟩ := exists_isShrunkCoordinate N'.coord N'.target hl.1 (by linarith [hl.2])
  obtain ⟨B, -, hB, hB'⟩ := hK l c' hc' (by linarith [hl.2])
  obtain ⟨B', -, hB₁, hB₁'⟩ := hK' l c' hc' (by linarith [hl.2])
  obtain ⟨X, hX⟩ := exists_isNeckMarking c' hP
  have h := fun b (hb : b ∈ Icc l (1 / 64)) => ((hA.marked hN).isPlainBase hB hχ
    hJ).isShortNeck_plainPath hX (hB'.mono (le_max_left K K')) hb.1 (by linarith [hb.2]) hχ
      fun _ _ _ _ => rfl
  have h' := fun b (hb : b ∈ Icc l (1 / 64)) => ((hA'.marked hN).isPlainBase hB₁ hχ
    hJ').isShortNeck_plainPath hX (hB₁'.mono (le_max_right K K')) hb.1 (by linarith [hb.2]) hχ
      fun _ _ _ _ => rfl
  have hr : IsShrunkCoordinate N'.coord N'.coord 1 :=
    ⟨one_pos, le_rfl, N'.target, N'.target, fun x => ⟨fun hx => ⟨hx, by
      simpa [N'.target] using (N'.coord.coord 0).map_source hx⟩, And.left⟩, fun x _ => by simp⟩
  have hc'' : IsShrunkCoordinate c' N'.coord (Real.exp (-(-Real.log (2 * l))) / 2) := by rwa [hl']
  refine ⟨_, _, fun b hb => ⟨.mk N' hN _ ht (hl'.trans_le hb.1) hc'' N' hr hc' X B _ (h b hb),
    .mk N' hN _ ht (hl'.trans_le hb.1) hc'' N' hr hc' X B' _ (h' b hb)⟩, ?_⟩
  have hl64 := hl.2
  obtain ⟨hl, hu, hw⟩ := N.sewnDiffeomorph_comp hc hc' (hN.stretched hc ht hc'')
    fun x hx => stretchedSurface_map Z _ (.inl hx)
  obtain ⟨B₀, hB₀, -⟩ := exists_data_through (P := N.model hc) (Q := N'.model hc')
    (sewnMarking (stretchedSurface N.coord N.target Z _)
      (hN.stretched hc ht hc'')).isOrientationPreservingOn rfl
    (congrArg range (funext fun i => congrArg range (hl i)))
    (congrArg range (funext fun i => congrArg range (hu i))) (fun m => ⟨m, (hw m).symm⟩) B
  exact ⟨B₀, hB₀ X _ (h l ⟨le_rfl, hl64⟩).isPath⟩

end FurtherProofs.FloerNaturality

end
