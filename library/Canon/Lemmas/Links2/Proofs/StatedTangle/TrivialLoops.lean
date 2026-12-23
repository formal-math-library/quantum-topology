/-
Trivial loops of stated tangles: framed curves and bands.
-/
import Canon.Bridge.Proofs.Skein.Marked.TrivialLoop
import Canon.Lemmas.Links2.Proofs.StatedTangle.ClassEquiv
import Canon.Lemmas.Links2.Proofs.StatedTangle.Spectator
import Canon.Lemmas.Skein.TangleSkeinStack
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.Relations
import Canon.Published2.StatedSkein.Pictures

/-!
# Trivial loops of stated tangles

A stated tangle of framed curves with a trivial loop is represented by bands with a trivial annulus,
and the other way round.  The loop is the vertically framed circle in the middle of a column over a
plane chart, the annulus lies flat in a coordinate ball; the column, contracted by three, is such a
ball, and every coordinate ball is moved into a column by the disc theorem.

## Main definitions and results

* `Published2.Links.StatedTangle.loopBall`: the ball of a column.
* `Published2.Links.StatedTangle.exists_isTrivialLoopUnion`,
  `Published2.Links.StatedTangle.exists_isStatedTrivialLoop`: a pair for one of the relations is
  represented by a pair for the other.
* `Published2.Links.StatedTangle.isStatedTrivialLoop_iff`: up to isotopy the two relations agree.
-/

noncomputable section

open Set Function Canon Canon.Skein Skein Skein.MarkedBridge
open Canon.Skein.DiscCircle (planeCircle)
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The column over the plane chart `ψ` at the heights between `c - r` and `c + r`, contracted by
three: the standard ball goes into the column. -/
def loopBall (ψ : EuclideanSpace ℝ (Fin 2) → F) (c r : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : F × ℝ :=
  (ψ (Canon.Skein.planePoint ((1 / 3 : ℝ) • q)), c + r * StatedClosed.squeeze (q 2 / 3))

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- After the change of height the ball of a column with logarithmic heights is the ball of the
column. -/
theorem squashMap_trivialBall {U : TopologicalSpace.Opens F} (ψ : EuclideanSpace ℝ (Fin 2) → U)
    {c r : ℝ} (hr : 0 < r) (h0 : 0 ≤ c - r) (h1 : c + r ≤ 1) (q : EuclideanSpace ℝ (Fin 3)) :
    squashMap (trivialBall ψ c r q) = loopBall (Subtype.val ∘ ψ) c r q := by
  have e : ((1 / 3 : ℝ) • q) 2 = q 2 / 3 := by
    rw [PiLp.smul_apply, smul_eq_mul]
    ring
  obtain ⟨a, b⟩ := abs_lt.1 (StatedClosed.abs_squeeze_lt (q 2 / 3))
  refine Prod.ext rfl ?_
  show Real.sigmoid (Real.log _) = _
  rw [e]
  exact sigmoid_log_div ⟨by nlinarith, by nlinarith⟩

variable [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F}
  {ψ : EuclideanSpace ℝ (Fin 2) → F} {c r : ℝ}

/-- **The ball of a column is an oriented coordinate ball.** -/
theorem isOrientedBall_loopBall (hψ : IsPositivePlaneChart o ψ) (hr : 0 < r) (h0 : 0 ≤ c - r)
    (h1 : c + r ≤ 1) :
    IsOrientedBall (thickenedOrientation (Manifold.Orientation.ofOther o)) (loopBall ψ c r) := by
  let ψ' : EuclideanSpace ℝ (Fin 2) → (⊤ : TopologicalSpace.Opens F) := fun v => ⟨ψ v, trivial⟩
  have hs : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ' := (ContMDiff.subtypeVal_comp_iff _ _).1 hψ.2.1
  have hψ' : IsPositivePlaneChart (o.restrict ⊤) ψ' :=
    ⟨.of_comp _ (TopologicalSpace.Opens.isOpenEmbedding' ⊤) hψ.1, hs,
      fun p => (isPositiveFrame_restrict_iff (hs.mdifferentiableAt (by simp)) _).1 (hψ.2.2 p)⟩
  have h := TangleStack.isOrientedBall_push (isOrientedBall_trivialBall
    (Manifold.Orientation.ofOther o)
    (isVerticalChart_columnChart (Manifold.Orientation.ofOther o) hψ' hr h0 h1))
    (contDiff_sigmoid.of_le le_top) fun t => by
      rw [(Real.hasDerivAt_sigmoid t).deriv]
      exact squashSpeed_pos t
  exact (funext (squashMap_trivialBall ψ' hr h0 h1) : _ = loopBall ψ c r) ▸ h

/-- **A trivial loop beside bands along a stated tangle.**  When the bands miss the ball of a
column, the flat annulus runs along the framed circle of the column. -/
theorem exists_isBandsOf_loop {β : Canon.Skein.StatedTangle F} {T : StatedSurfaceTangle (𝓡∂ 2) F}
    (h : IsBandsOf β T) (hψ : IsPositivePlaneChart o ψ) (hr : 0 < r) (h0 : 0 ≤ c - r)
    (h1 : c + r ≤ 1) (hd : Disjoint T.1.1 (loopBall ψ c r '' standardBall)) :
    IsColumn (ψ ∘ Canon.Skein.planePoint) modelBox c (r / 5) β.support ∧ ∃ α T', IsBandsOf α T' ∧
      T'.1 = (T.1.1 ∪ loopBall ψ c r '' standardAnnulus, T.1.2) ∧
      AgreesInColumn (ψ ∘ Canon.Skein.planePoint) modelBox c (r / 5) β.support β.statedEnds
        unknotModel ∅ α := by
  obtain ⟨b, a, hp, hT, hl, ha⟩ := h
  have hball := isOrientedBall_loopBall hψ hr h0 h1
  have hc : c ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hz : |(0 : ℝ)| ≤ 1 := by simp
  -- the column misses the curves
  have hβ : ∀ x ∈ β.image, x ∈ T.1.1 := by
    rw [hT]
    rintro _ ⟨x, hx | hx, rfl⟩
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact .inl ⟨i, t, 0, hz, (hl i t).1.symm⟩
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
      exact .inr (mem_iUnion.2 ⟨j, (t, 0), ⟨ht, by norm_num, zero_le_one⟩, (ha j t ht).1.symm⟩)
  have hcol : IsColumn (ψ ∘ Canon.Skein.planePoint) modelBox c (r / 5) β.support := by
    refine ⟨by positivity, by linarith, by linarith, disjoint_left.2 ?_⟩
    rintro z hz ⟨p, hp, rfl⟩
    refine disjoint_left.1 hd (hβ _ hz) ⟨!₂[3 * p 0, 3 * p 1, 3 / 5 * p 2], fun i => ?_, ?_⟩
    · have hp' := fun i => abs_lt.1 (hp i)
      fin_cases i <;> simp only [abs_le] <;> simp
      exacts [⟨by linarith [(hp' 0).1], by linarith [(hp' 0).2]⟩,
        ⟨by linarith [(hp' 1).1], by linarith [(hp' 1).2]⟩,
        ⟨by linarith [(hp' 2).1], by linarith [(hp' 2).2]⟩]
    · refine Prod.ext (congrArg ψ ?_) ?_
      · ext i
        fin_cases i <;> simp [Canon.Skein.planePoint]
      · have hp2 : |p 2 / 5| < 1 / 4 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
          linarith [hp 2]
        show c + r * StatedClosed.squeeze (3 / 5 * p 2 / 3) = c + r / 5 * p 2
        rw [show 3 / 5 * p 2 / 3 = p 2 / 5 by ring, StatedClosed.squeeze_eq_self hp2]
        ring
  refine ⟨hcol, ?_⟩
  -- the loop
  set γ := unknotLoop ψ c (r / 5)
  have hγ : range γ = columnPiece (ψ ∘ Canon.Skein.planePoint) c (r / 5) (unknotModel ∩ modelBox) :=
    range_unknotLoop ψ c (r / 5)
  have hα := β.isTangle_withLoop
    (isFramedLinkBand_unknotLoop hψ.isPlaneChartMap c (k := r / 5) (by positivity)) (fun _ => hc)
    (fun t => hψ.isPlaneChartMap.isInteriorPoint _) fun t ht => by
      obtain ⟨p, ⟨-, hp⟩, e⟩ := hγ.le ⟨t, rfl⟩
      exact hcol.2.2.2.notMem_of_mem_left ht ⟨p, hp, congrArg Bundle.TotalSpace.proj e⟩
  obtain ⟨hs, he⟩ := β.support_withLoop hα
  -- the annulus
  set g : Fin 1 → ℝ × ℝ → F × ℝ := fun _ q => loopBall ψ c r (tiltedBand 0 q)
  have hg : IsBandFamily thickeningModel g := SkeinModule.isBandFamily_comp_tiltedBand hball 0
  have hgset : bandSet g = loopBall ψ c r '' standardAnnulus := by
    rw [Skein.bandSet_comp (loopBall ψ c r) fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  have hp' := hp.append_closed hg (by
    rw [hgset, show bandSystemSet b a = T.1.1 by rw [hT]]
    exact hd.mono_right (image_mono standardAnnulus_subset_standardBall))
  refine ⟨Canon.Skein.StatedTangle.ofStrands (β.withLoop γ) hα β.state,
    StatedTangle.ofParam hp' fun j b => β.state (j, b), ⟨_, _, hp', rfl, ?_, ha⟩, ?_,
    hs.trans (congrArg _ hγ), he.trans (by simp [columnEnds])⟩
  · refine Fin.addCases (fun i t => ?_) fun i t => ?_
    · show Follows (Fin.append β.loop (fun _ => γ) (Fin.castAdd 1 i) t) _ _ _
      rw [Fin.append_left, Fin.append_left]
      exact hl i t
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      show Follows (Fin.append β.loop (fun _ => γ) (Fin.natAdd _ 0) t) _ _ _
      rw [Fin.append_right, Fin.append_right]
      have hflat : ∀ q, g 0 q = ((g 0 q).1, c) := fun q => Prod.ext rfl (by
        show c + r * StatedClosed.squeeze (tiltedBand 0 q 2 / 3) = c
        simp [tiltedBand, StatedClosed.squeeze_eq_self (x := 0) (by norm_num)])
      have hsnd : ∀ v : ℝ × ℝ,
          ((mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (g 0) (t, 0) v : Vec3)).2 = 0 := fun v => by
        have hX : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ fun q => (g 0 q).1 :=
          contMDiff_fst.comp (hg.1 0)
        rw [show g 0 = fun q => ((g 0 q).1, c) from funext hflat,
          mfderiv_prodMk (hX.mdifferentiableAt (by simp)) mdifferentiableAt_const, mfderiv_const]
        rfl
      refine ⟨?_, fun x y e => absurd (congrArg Prod.snd e) ?_⟩
      · show (ψ (planeCircle t), c) = g 0 (t, 0)
        rw [hflat]
        refine Prod.ext (congrArg ψ ?_) rfl
        ext i
        fin_cases i <;>
          simp [Canon.Skein.planePoint, planeCircle, tiltedBand, Canon.planePoint] <;> ring
      · have hv₁ : (loopVel (g 0) (t, 0)).2 = 0 := hsnd (1, 0)
        have hv₂ : (loopAcross (g 0) (t, 0)).2 = 0 := hsnd (0, 1)
        rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, hv₁, hv₂, smul_zero, smul_zero, add_zero]
        exact (by positivity : r / 5 ≠ 0)
  · rw [StatedTangle.ofParam_val, bandSystemSet_append_closed, hgset, hT]

/-- A tangle of bands is isotopic to the tangle after the change of height. -/
theorem exists_isotopicB_squash (T : StatedSurfaceTangle (𝓡∂ 2) F) :
    ∃ T' : StatedSurfaceTangle (𝓡∂ 2) F, StatedTangle.IsotopicB T T' ∧
      T'.1 = (squashMap '' T.1.1, fun l => squashMap '' T.1.2 l) := by
  obtain ⟨n, m, b, a, σ, hp, hB, he⟩ := T.2
  have hs : ContDiff ℝ ∞ Real.sigmoid := contDiff_sigmoid.of_le le_top
  have hd : ∀ t, 0 < deriv Real.sigmoid t := fun t => by
    rw [(Real.hasDerivAt_sigmoid t).deriv]
    exact squashSpeed_pos t
  have e : (StatedTangle.ofParam (TangleStack.isTangleParam_push hp hs hd) σ).1 =
      (squashMap '' T.1.1, fun l => squashMap '' T.1.2 l) := by
    rw [StatedTangle.ofParam_val, hB, he, TangleStack.bandSystemSet_comp]
    exact Prod.ext rfl (funext fun l => TangleStack.bandEnds_comp _ a σ l)
  exact ⟨_, StatedTangle.isotopicB_of_heightChange hs hd e, e⟩

variable [T2Space F] (o)

/-- **A trivial loop of framed curves is a trivial loop of bands.** -/
theorem exists_isTrivialLoopUnion {β α : Canon.Skein.StatedTangle F}
    (h : IsStatedTrivialLoop o β α) : ∃ T T' : StatedSurfaceTangle (𝓡∂ 2) F,
      Represents β T ∧ Represents α T' ∧
        StatedTangle.IsTrivialLoopUnion (Manifold.Orientation.ofOther o) T T' := by
  obtain ⟨ψ, c, r, hψ, hK, hs, he⟩ := h
  obtain ⟨hr, h0, h1, hd⟩ := hK
  set ψ' : EuclideanSpace ℝ (Fin 2) → F := fun v => ψ (0 + (1 / 2 : ℝ) • v)
  have hψ' : IsPositivePlaneChart o ψ' := isPositivePlaneChart_subChart hψ 0 (by norm_num)
  have hball := isOrientedBall_loopBall hψ' hr h0 h1
  have hsub : loopBall ψ' c r '' standardBall ⊆
      column (ψ ∘ Canon.Skein.planePoint) c r '' modelBox := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨!₂[q 0 / 6, q 1 / 6, StatedClosed.squeeze (q 2 / 3)], fun i => ?_,
      Prod.ext (congrArg ψ ?_) rfl⟩
    · have hq' : ∀ i, |q i / 6| < 1 := fun i => by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        linarith [hq i]
      fin_cases i
      exacts [hq' 0, hq' 1, StatedClosed.abs_squeeze_lt _]
    · ext i
      fin_cases i <;> simp [Canon.Skein.planePoint] <;> ring
  obtain ⟨T, hT, hTK⟩ := exists_isBandsOf_off o β
    (isCompact_standardBall.image hball.1.continuous).isClosed (hd.mono_right hsub)
  obtain ⟨-, α', T', hα', hT', hs', he'⟩ := exists_isBandsOf_loop hT hψ' hr h0 h1 hTK
  have hi : α.IsIsotopic α' := isIsotopic_subColumn (w := 0) (z := 0) (η := 1 / 2) (k := 1 / 5) hψ
    ⟨hr, h0, h1, hd⟩ (by norm_num) (by norm_num) (fun i => by norm_num) (by simp) hs
    (he.trans (by simp [columnEnds])) (by
      rw [hs', mul_zero, add_zero, mul_one_div]) (he'.trans (by simp [columnEnds]))
  exact ⟨T, T', ⟨β, T, .refl _, hT, .refl _⟩, ⟨α', T', hi, hα', .refl _⟩, loopBall ψ' c r, hball,
    hTK.symm, by rw [hT'], by rw [hT']⟩

/-- **A trivial loop of bands is a trivial loop of framed curves.** -/
theorem exists_isStatedTrivialLoop {T T' : StatedSurfaceTangle (𝓡∂ 2) F}
    (h : StatedTangle.IsTrivialLoopUnion (Manifold.Orientation.ofOther o) T T') :
    ∃ β α : Canon.Skein.StatedTangle F, Represents β T ∧ Represents α T' ∧
      IsStatedTrivialLoop o β α := by
  obtain ⟨φ, hφ, hdis, hB, hE⟩ := h
  obtain ⟨ψ, c, r, Ψ, hψ, hr, h0, h1, -, hΨs, hΨb, hΨ0, ⟨C, -, hCi, hfix⟩, hΨ⟩ :=
    exists_isotopy_ball_column (Manifold.Orientation.ofOther o) ⊤ (subset_univ _)
      (isOrientedBall_comp_cubeMap hφ)
  have hΨ' : EqOn (Ψ 1 ∘ φ) (trivialBall ψ c r) standardBall := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := exists_mem_smul_cubeMap hq
    rw [comp_apply, hΨ p hp, trivialBall, smul_smul]
    norm_num
  have hmove : IsInteriorDiffeotopy thickeningModel Ψ :=
    ⟨hΨs, funext hΨ0, fun u _ => (hΨb u).1.1, fun u _ x => ((hΨb u).2 x).1, fun u _ x hx => by
      have hC : ∀ y ∈ C, thickeningModel.IsInteriorPoint y := fun y hy =>
        Height.mem_interior_prod_real_iff.2 (hCi y hy)
      exact ⟨hC x (by_contra fun h => hx (hfix u x h)), hC _ (by_contra fun h => hx
        ((hΨb u).1.1 (hfix u _ h)))⟩⟩
  have hψ' : IsPositivePlaneChart o (Subtype.val ∘ ψ) := IsPositivePlaneChart.pushOpens hψ
  set χ := loopBall (Subtype.val ∘ ψ) c r
  have hball := isOrientedBall_loopBall hψ' hr h0 h1
  have hχ : ∀ {s : Set (EuclideanSpace ℝ (Fin 3))}, s ⊆ standardBall →
      squashMap '' (Ψ 1 '' (φ '' s)) = χ '' s := fun hs => by
    rw [← image_comp (Ψ 1), (hΨ'.mono hs).image_eq, image_image]
    exact image_congr fun q _ => squashMap_trivialBall ψ hr h0 h1 q
  -- the tangles moved, with heights between `0` and `1`
  obtain ⟨T₁, i₁, hT₁, hE₁⟩ := T.exists_isotopicB_image hmove
  obtain ⟨T₁', i₁', hT₁', hE₁'⟩ := T'.exists_isotopicB_image hmove
  obtain ⟨T₂, i₂, hT₂⟩ := exists_isotopicB_squash T₁
  obtain ⟨T₂', i₂', hT₂'⟩ := exists_isotopicB_squash T₁'
  have hann := standardAnnulus_subset_standardBall
  have hset : T₂'.1 = (T₂.1.1 ∪ χ '' standardAnnulus, T₂.1.2) := by
    rw [hT₂', hT₂, hT₁', hB, image_union, image_union, hχ hann, hT₁, hE₁', hE, hE₁]
  have hTK : Disjoint T₂.1.1 (χ '' standardBall) := by
    rw [hT₂, hT₁, ← hχ Subset.rfl]
    exact (disjoint_image_iff injective_squashMap).2
      ((disjoint_image_iff (hΨb 1).1.1).2 hdis.symm)
  obtain ⟨β, T₃, hβ, hT₃, hrel⟩ := exists_isBandsOf_rel
    (isCompact_standardBall.image hball.1.continuous).isClosed hTK (by
      rw [hT₂]
      rintro _ ⟨p, -, rfl⟩
      exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩)
  obtain ⟨hcol, α, T₃', hα, hT₃', hagree⟩ := exists_isBandsOf_loop hβ hψ' hr h0 h1 hT₃
  -- closed bands in the ball beside the tangles
  have key : ∀ {k : ℕ} {g : Fin k → ℝ × ℝ → F × ℝ}, IsBandFamily thickeningModel g →
      bandSet g ⊆ χ '' standardBall → ∀ U U' : StatedSurfaceTangle (𝓡∂ 2) F,
      U.1 = (T₂.1.1 ∪ bandSet g, T₂.1.2) → U'.1 = (T₃.1.1 ∪ bandSet g, T₃.1.2) →
      StatedTangle.IsotopicB U U' := fun {k g} hg hgK U U' hU hU' => by
    have e := bandSystemSet_fin_zero_right g fun j : Fin 0 => j.elim0
    obtain ⟨W, hW, i⟩ := hrel g (fun j => j.elim0) (fun j => j.elim0)
      (isTangleParam_of_isBandFamily hg _) (e.le.trans hgK) (fun q hq hqb => by
        obtain ⟨i, s, t, ht, rfl⟩ := e.le hq
        exact absurd (TangleStack.mem_boundary_prod_real_iff.2 hqb)
          ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hg.2.2.2.2 i s t ht))) U
      (by rw [hU, e]; simp [bandEnds_fin_zero])
    rwa [show U' = W from Subtype.ext (by rw [hU', hW, e]; simp [bandEnds_fin_zero])]
  have i₃ : StatedTangle.IsotopicB T₂ T₃ := key (g := fun i : Fin 0 => i.elim0)
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    (by rw [bandSet_fin_zero]; exact empty_subset _) T₂ T₃ (by rw [bandSet_fin_zero, union_empty])
    (by rw [bandSet_fin_zero, union_empty])
  have hg := SkeinModule.isBandFamily_comp_tiltedBand hball 0
  have hgset : bandSet (fun _ : Fin 1 => fun q => χ (tiltedBand 0 q)) = χ '' standardAnnulus := by
    rw [Skein.bandSet_comp χ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  have i₃' : StatedTangle.IsotopicB T₂' T₃' := key hg (hgset.le.trans (image_mono hann)) T₂' T₃'
    (by rw [hset, hgset]) (by rw [hT₃', hgset])
  exact ⟨β, α, ⟨β, T₃, .refl _, hβ, (i₁.trans (i₂.trans i₃)).symm⟩,
    ⟨α, T₃', .refl _, hα, (i₁'.trans (i₂'.trans i₃')).symm⟩, _, c, r / 5, hψ', hcol, hagree⟩

/-- **Trivial loops of stated tangles.**  Up to isotopy, the stated tangle `α` of framed curves is
`β` with a trivial loop added exactly when, in the official sense, the bands which represent `α` are
those which represent `β` with a trivial loop added. -/
theorem isStatedTrivialLoop_iff {β α : Canon.Skein.StatedTangle F} :
    (∃ β' α', β.IsIsotopic β' ∧ α.IsIsotopic α' ∧ IsStatedTrivialLoop o β' α') ↔
      ∃ T T', Represents β T ∧ Represents α T' ∧
        StatedSkein.IsTrivialLoopUnion (Manifold.Orientation.ofOther o) T T' := by
  constructor
  · rintro ⟨β', α', hβ, hα, h⟩
    obtain ⟨T, T', hT, hT', h'⟩ := exists_isTrivialLoopUnion o h
    exact ⟨T, T', hT.of_isotopic hβ (.refl _), hT'.of_isotopic hα (.refl _), h'⟩
  · rintro ⟨T, T', hT, hT', h⟩
    obtain ⟨β', α', hβ, hα, h'⟩ := exists_isStatedTrivialLoop o h
    exact ⟨β', α', (hT.isIsotopic_iff o hβ).2 (.refl _), (hT'.isIsotopic_iff o hα).2 (.refl _), h'⟩

end Published2.Links.StatedTangle
