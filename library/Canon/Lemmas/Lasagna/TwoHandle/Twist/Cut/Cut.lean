/-
The cut of the tube.
-/
import Canon.Lemmas.Lasagna.Cutting.Remove
import Canon.Lemmas.Lasagna.TwoHandle.CutValue
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Bases
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Match
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Outside
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Tubes

/-!
# The cut law

The ball of the cut carries the model of the tube into either base with the tube and the two
discs into the base itself; so the value of the base with the tube is one combination of the
values of the base with a ball on each side, and the ends of the cut identify the two bases.

## Main results

* `Lasagna.TwistModel.exists_cutBalls`: the two balls.
* `Lasagna.TwistModel.exists_cut`: the two bases with the tube, cut.
* `Lasagna.TwistModel.cutLaw`: the law.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k k' : (Fin m → ℕ) × (Fin m → ℕ)} {a : Strand k} {Φ : ℂ → ℂ} {ε : ℝ}
  {b : Ball (Manifold.Orientation.euclidean 4)}
  (hb : b.toFun = sheetMap T a.1 a.direction Φ ∘ cutCoord ε ∘ cutBend ∘ modelInv)

include hb

/-- Where the ball lies. -/
theorem cutBall_mem {e : EuclideanSpace ℝ (Fin 4)} (he : e ∈ closedBall 0 1) :
    ∃ P : ℂ × ℂ, b.toFun e = sheetMap T a.1 a.direction Φ P ∧ 1 < ‖P.1‖ ∧ ‖P.1‖ < 3 / 2 ∧
      3 / 4 < bump P.1 ∧ P.2.re = 4 / 3 * e 0 - 1 / 2 := by
  obtain ⟨p, rfl⟩ : ∃ p, modelCoord p = e := ⟨modelInv e, modelCoord_modelInv e⟩
  have hlt := norm_cutBend_lt (norm_le_of_modelCoord (mem_closedBall_zero_iff.1 he))
  obtain ⟨h1, h2⟩ := cutSlice_mem (y := ((cutBend p).1, 0)) (hlt.trans (by norm_num))
  refine ⟨_, cutBall_apply hb p, h1, h2, three_quarters_lt_bump (y := ((cutBend p).1, 0)) hlt, ?_⟩
  rw [(modelCoord_apply p).1]
  rfl

theorem cutBall_norm {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ b.image) :
    1 / 2 < ‖x‖ ∧ ‖x‖ < 1 := by
  obtain ⟨e, he, rfl⟩ := hx
  obtain ⟨P, hP, h1, h2, -⟩ := cutBall_mem hb he
  rw [hP, norm_sheetMap a.direction_eq (by linarith)]
  constructor <;> linarith

/-- The ball meets a base in the two discs. -/
theorem base_inter_image {B : Slice → ℝ} (hB : IsCutBase B) (hΦ : IsPairChart a Φ)
    (hε : ε = 1 ∨ ε = -1) (p n : ℤ) :
    (⋃ j, (cutPieces a Φ B (cutBaseField Φ p n) j).points T) ∩ b.image =
      b.toFun '' modelSheet capProfile 0 :=
  (matchesModel_base hB).inter_image hb hΦ (by rcases hε with rfl | rfl <;> norm_num) _

/-- **The balls on the two sides.** -/
theorem exists_cutBalls (hΦ : IsPairChart a Φ) (hε : ε = 1 ∨ ε = -1)
    (P : Bool → Ball (Manifold.Orientation.euclidean 4))
    (hPb : ∀ β, (P β).image ⊆ Metric.ball 0 1)
    (hside : ∀ β, (P β).image ⊆ {y | if β then 0 < y 0 else y 0 < 0})
    (hflat : ∀ β, (P β).image ∩ modelSheet capProfile 0 = (P β).toFun '' flatDisc) :
    ∃ c : Bool → Ball (Manifold.Orientation.euclidean 4),
      (∀ β, (c β).toFun = b.toFun ∘ (P β).toFun) ∧ IsCutBalls T a Φ c := by
  obtain ⟨U, hU, hcU, hs, hinj, hor, hint⟩ := b.exists_open'
  choose c hc using fun β => Ball.exists_comp hU hs hinj hor hint (P β)
    ((hPb β).trans (ball_subset_closedBall.trans hcU))
  have him : ∀ β, (c β).image = b.toFun '' (P β).image := fun β => by
    rw [Ball.image, hc, image_comp]; rfl
  refine ⟨c, hc, fun β => ⟨?_, ?_⟩⟩
  · rw [him]
    rintro _ ⟨e, he, rfl⟩
    have he1 := mem_closedBall_zero_iff.1 (ball_subset_closedBall (hPb β he))
    obtain ⟨q, hq, h1, h2, h3, h4⟩ := cutBall_mem hb (mem_closedBall_zero_iff.2 he1)
    obtain ⟨h5, h6⟩ := abs_le.1 ((Real.norm_eq_abs _).symm.trans_le
      ((PiLp.norm_apply_le e 0).trans he1))
    refine ⟨q, ⟨h1, h2, h3, by linarith, by linarith, ?_⟩, hq.symm⟩
    have := hside β he
    cases β <;> simp only [mem_ofPred_eq, Bool.false_eq_true, if_false, if_true] at this ⊢ <;>
      linarith
  · rw [him, hc, image_comp]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨e, he, rfl⟩, _, ⟨q, ⟨hq, hlane⟩, rfl⟩, hx⟩
      refine mem_image_of_mem _ ((hflat β).le ⟨he, ?_⟩)
      have heI : e ∈ closedBall 0 1 := ball_subset_closedBall (hPb β he)
      have hband := mem_band_of_bump_ne_zero (show bump q.1 ≠ 0 by linarith)
      have hw : q ∈ window bornFn := by
        refine ⟨?_, windowFun_nonneg_iff.2 ⟨?_, ?_⟩⟩
        · rw [isCutBase_bornFn.eq_cubic q (by linarith), hlane]
          cases β <;> norm_num [sideLane]
        · nlinarith [hband.1, norm_nonneg q.1]
        · nlinarith [hband.2, norm_nonneg q.1]
      obtain ⟨e', he', hee⟩ := (base_inter_image hb isCutBase_bornFn hΦ hε 0 0).le
        ⟨mem_iUnion.2 ⟨none, _, ⟨q, hw, rfl⟩, hx⟩, mem_image_of_mem _ heI⟩
      obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := id he'
      exact hinj (hcU (mem_closedBall_zero_iff.2 hy.2)) (hcU heI) hee ▸ he'
    · intro x hx
      obtain ⟨e, he, rfl⟩ := hx
      have he' := (hflat β).ge he
      refine ⟨mem_image_of_mem _ he'.1, ?_⟩
      obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := he'.2
      have hfix := (matchesModel_base isCutBase_bornFn).fixed y hy
      obtain ⟨hy1, -⟩ := window_bounds hy hfix
      refine ⟨_, ⟨cutSlice y, ⟨three_quarters_lt_bump hy1, ?_⟩, rfl⟩, ?_⟩
      · have hy0 : y.2 ^ 2 = 9 / 64 := sq_eq_of_profile_eq_one isNeckProfile_capProfile
          (by have := hy.1; rw [modelFn, zero_mul, sub_zero] at this; linarith)
        have hs' := hside β he'.1
        have hx0 : modelCoord (lift y) 0 = y.2 := by rw [(modelCoord_apply _).1]; simp [lift_apply]
        show 4 / 3 * y.2 - 1 / 2 = sideLane β
        cases β <;>
          simp only [mem_ofPred_eq, hx0, Bool.false_eq_true, if_false, if_true, sideLane]
            at hs' ⊢ <;>
          nlinarith
      · rw [cutBall_apply hb, cutBend_lift, bendSlice_eq_self hfix, cutCoord_lift]

/-- **The two bases with the tube, cut.**  One combination of labels of the two balls gives the
value of every base with the tube from that of the base with the balls. -/
theorem exists_cut (hΦ : IsPairChart a Φ) (hε : ε = 1 ∨ ε = -1) (hcut : ModelCut A)
    {θ : Bool → ℝ} (hθ : HasSideAngles θ (cutVec Φ ε)) (p n : ℤ) :
    ∃ (c : Bool → Ball (Manifold.Orientation.euclidean 4)) (l : ℕ) (r : Fin l → R)
      (δ : Fin l → Bool → ℤ × ℤ) (z : ∀ i β, A.space roundUnknot (δ i β)),
      IsCutBalls T a Φ c ∧ ∀ {B : Slice → ℝ}, IsCutBase B →
        ∀ {k' : (Fin m → ℕ) × (Fin m → ℕ)}
          (D DB : Diagram (fun _ : Unit => cable T k) (cable T k')),
          IsPieces T (cutPieces a Φ (sheetOver B tubeProfile 1) (cutField Φ ε θ p n)) D →
          IsPieces T (cutPieces a Φ B (cutBaseField Φ p n)) DB →
          ∃ D₂ : Diagram (Sum.elim (fun _ : Bool => roundUnknot) fun _ : Unit => cable T k)
              (cable T k'),
            IsCutDiagram T a Φ B p n c D₂ ∧ ∀ (d : ℤ × ℤ) (v : A.space (cable T k) d),
              letI := sumOrder Bool Unit
              cabledValue A D (fun _ => d) (fun _ => v) =
                ∑ i, r i • cabledValue A D₂ (Sum.elim (δ i) fun _ => d) (fun j => match j with
                  | .inl β => z i β
                  | .inr _ => v) := by
  obtain ⟨K, W, P, hWc, hWf, hWn, hside, hflat, hPc, hPf, hPn, l, r, δ, z, hval⟩ := hcut θ _ hθ
  obtain ⟨c, hc, hballs⟩ := exists_cutBalls hb hΦ hε P.ball P.image_subset' hside hflat
  refine ⟨c, l, r, δ, z, hballs, fun {B} hB {k'} D DB hD hDB => ?_⟩
  obtain ⟨U, hU, hcU, hs, hinj, -⟩ := b.exists_open'
  have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hBm := matchesModel_base hB
  have hTm := matchesModel_tube B
  have hb1 : b.image ⊆ Metric.ball 0 1 := fun x hx =>
    mem_ball_zero_iff.2 (cutBall_norm hb hx).2
  have hhalf : ∀ {φ : Ball (Manifold.Orientation.euclidean 4)}, IsHalfBall φ →
      Disjoint φ.image b.image := fun {φ} hφ => by
    refine disjoint_left.2 ?_
    rintro _ ⟨e, he, rfl⟩ hx
    have h := (cutBall_norm hb hx).1
    rw [hφ e he, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
    have := mem_closedBall_zero_iff.1 he
    linarith
  have hmI : modelSheet capProfile 0 ⊆ closedBall 0 1 := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact mem_closedBall_zero_iff.2 hy.2
  have hPI : ∀ β, (P.ball β).image ⊆ closedBall 0 1 := fun β =>
    (P.image_subset' β).trans ball_subset_closedBall
  have hmem : ∀ {s : Set (EuclideanSpace ℝ (Fin 4))} {e}, s ⊆ closedBall 0 1 →
      e ∈ closedBall 0 1 → b.toFun e ∈ b.toFun '' s → e ∈ s := fun hs he ⟨e', he', hee⟩ =>
    hinj (hcU (hs he')) (hcU he) hee ▸ he'
  have hopen : ∀ {e : EuclideanSpace ℝ (Fin 4)}, e ∈ closedBall 0 1 →
      (b.toFun e ∈ ⋃ β, (c β).toFun '' Metric.ball 0 1 ↔
        e ∈ ⋃ β, (P.ball β).toFun '' Metric.ball 0 1) := fun {e} he => by
    simp only [mem_iUnion, hc, image_comp]
    exact exists_congr fun β => ⟨hmem ((image_mono ball_subset_closedBall).trans (hPI β)) he,
      mem_image_of_mem _⟩
  have hsub : (⋃ β, (c β).toFun '' Metric.ball 0 1) ⊆ b.toFun '' Metric.ball 0 1 :=
    iUnion_subset fun β => by
      rw [hc, image_comp]
      exact image_mono ((image_mono ball_subset_closedBall).trans (P.image_subset' β))
  -- what the ball carries to the base
  have hcB : DB.surface.carrier ∩ b.image = b.toFun '' modelSheet capProfile 0 := by
    rw [hDB.2.1]; exact base_inter_image hb hB hΦ hε p n
  have hfB : ∀ Q ∈ P.surface.frames,
      Prod.map (tangentMap (𝓡 4) (𝓡 4) b.toFun) (tangentMap (𝓡 4) (𝓡 4) b.toFun) Q ∈
        DB.surface.frames := fun Q hQ =>
    hDB.2.2.1 ▸ hBm.map_frames_subset hb hΦ _ (mem_image_of_mem _ (hPf.le hQ).1)
  have hnB : ∀ u ∈ P.surface.normal,
      tangentMap (𝓡 4) (𝓡 4) b.toFun u ∈ DB.surface.normal := fun u hu =>
    hDB.2.2.2 ▸ map_normal_subset (F := B) hb hΦ (S := modelWindow capProfile 0) hBm.fixed
      (fun y hy => ⟨(window_bounds hy (hBm.fixed y hy)).1,
        (hBm.zero_iff y (window_bounds hy (hBm.fixed y hy)).1
          (window_bounds hy (hBm.fixed y hy)).2).2 hy.1⟩)
      (cutBaseField Φ p n) (fun y => ((0 : ℂ), cutVec Φ ε (decide (0 < y.2))) +
        rimShift (cutVec Φ ε) y) (fun y hy => cutBaseField_cutSlice hε hy)
      (mem_image_of_mem _ (hPn.le hu).1)
  have hX : ∀ β, DB.surface.Crosses (c β) roundUnknot := fun β => by
    refine (P.crosses' β).comp hU hs ((hPI β).trans hcU) (hc β) (fun s => ?_)
      (fun Q hQ _ => hfB Q hQ) fun u hu _ => hnB u hu
    have hsI : (P.ball β).sphereMap s ∈ (P.ball β).image :=
      mem_image_of_mem _ (sphere_subset_closedBall s.2)
    refine ⟨fun h => hPc.ge ⟨hmem hmI (hPI β hsI)
      (hcB.le ⟨h, mem_image_of_mem _ (hPI β hsI)⟩), fun hu => ?_⟩,
      fun h => (hcB.ge (mem_image_of_mem _ (hPc.le h).1)).1⟩
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 hu
    rcases eq_or_ne γ β with rfl | hne
    · exact Ball.sphereMap_notMem_image_ball _ s hγ
    · exact disjoint_left.1 (P.disjoint' hne) (image_mono ball_subset_closedBall hγ) hsI
  have hcI : ∀ β, (c β).image ⊆ b.image := fun β => by
    rw [Ball.image, hc, image_comp]; exact image_mono (hPI β)
  obtain ⟨D₂, hl, hr, hc₂, hf₂, hn₂⟩ := DB.exists_removeBalls c
    (fun β => (hcI β).trans hb1) (disjoint_left.2 fun x hx hx' => by
      rw [Ball.image, hc, image_comp] at hx hx'
      obtain ⟨e, he, rfl⟩ := hx
      exact disjoint_left.1 (P.disjoint' (show true ≠ false by decide)) he
        (hmem (hPI false) (hPI true he) hx'))
    (fun β => (hhalf hDB.1).mono_right (hcI β)) hX
  refine ⟨D₂, ⟨hr ▸ hDB.1, hl, by rw [hc₂, hDB.2.1], by rw [hf₂, hDB.2.2.1],
    by rw [hn₂, hDB.2.2.2]⟩, fun d v => ?_⟩
  let _ := sumOrder Bool Unit
  obtain ⟨hoc, hof, hon⟩ := cutPieces_outside (θ := θ) (p := p) (n := n) hb hB hε
  refine (cabledValue_eq_sum_of_cut W P D D₂ b hb1 (fun _ => hhalf hD.1) ?_ ?_ ?_ ?_ ?_ ?_
    (fun β e _ => by rw [hl, hc]; rfl) (fun _ e he => ?_) ?_ ?_ ?_ r δ z hval (fun _ => d)
    fun _ => v).trans (Finset.sum_congr rfl fun i _ =>
      congrArg _ (congrArg (cabledValue A D₂ _) (funext fun j => by cases j <;> rfl)))
  · rw [hD.2.1, hTm.inter_image hb hΦ hεne, hWc]
  · rw [hD.2.2.1, hWf]; exact hTm.map_frames_subset hb hΦ _
  · rw [hD.2.2.2, hWn]
    exact map_normal_subset hb hΦ hTm.fixed
      (fun y hy => ⟨(window_bounds hy (hTm.fixed y hy)).1,
        (hTm.zero_iff y (window_bounds hy (hTm.fixed y hy)).1
          (window_bounds hy (hTm.fixed y hy)).2).2 hy.1⟩)
      _ (fun y => modelField θ (cutVec Φ ε) y + rimShift (cutVec Φ ε) y)
      fun y hy => cutField_cutSlice hy
  · rw [hc₂, show (DB.surface.carrier \ ⋃ β, (c β).toFun '' Metric.ball 0 1) ∩ b.image =
        (DB.surface.carrier ∩ b.image) \ ⋃ β, (c β).toFun '' Metric.ball 0 1 from
      Set.ext fun x => and_right_comm, hcB, hPc]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨e, ⟨he, hu⟩, rfl⟩
      exact ⟨mem_image_of_mem _ he, fun h => hu ((hopen (hmI he)).1 h)⟩
    · rintro _ ⟨⟨e, he, rfl⟩, hu⟩
      exact mem_image_of_mem _ ⟨he, fun h => hu ((hopen (hmI he)).2 h)⟩
  · rintro _ ⟨Q, hQ, rfl⟩
    exact hf₂ ▸ ⟨hfB Q hQ, fun h => (hPf.le hQ).2 ((hopen (P.carrier_subset'
      (P.surface.proj_mem_carrier_of_mem_frames hQ).1)).1 h)⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact hn₂ ▸ ⟨hnB u hu, fun h => (hPn.le hu).2 ((hopen (P.carrier_subset'
      (P.surface.proj_mem_carrier_of_mem_normal hu))).1 h)⟩
  · rw [hr, hDB.1 e he, hD.1 e he]
  · rw [hc₂, Set.sdiff_sdiff, union_eq_self_of_subset_left hsub, hD.2.1, hDB.2.1, hoc]
  · rw [hf₂, hD.2.2.1, hof, hDB.2.2.1]
    exact Set.ext fun x => ⟨fun h => ⟨⟨h.1, fun hu => h.2 (hsub hu)⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  · rw [hn₂, hD.2.2.2, hon, hDB.2.2.2]
    exact Set.ext fun x => ⟨fun h => ⟨⟨h.1, fun hu => h.2 (hsub hu)⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

omit hb in
/-- **The cut law.** -/
theorem cutLaw (hcut : ModelCut A) (hends : CutEnds A T) (htube : TubeStep A T)
    (hfinger : FingerStep A T) : CutLaw A T := by
  intro k a Φ hΦ
  obtain ⟨ε, hε, b, hb⟩ := exists_cutBall T hΦ
  obtain ⟨κ, htube⟩ := htube k a Φ hΦ ε hε
  obtain ⟨σ, hσ, hfinger⟩ := hfinger k a Φ hΦ
  refine ⟨κ, σ, hσ, fun p q r D E hD hE d v => ?_⟩
  obtain ⟨θ, hθ, htube⟩ := htube p q r
  obtain ⟨D', hD'⟩ := exists_bornTube (T := T) hΦ hε hθ p q
  obtain ⟨G, hG⟩ := exists_fingerTube (T := T) hΦ hε hθ p q
  obtain ⟨DB, hDB⟩ := exists_bornBase (T := T) hΦ p q
  obtain ⟨GB, hGB⟩ := exists_fingerBase (T := T) hΦ p q
  obtain ⟨c, l, w, δ, z, hc, hcutB⟩ := exists_cut hb hΦ hε hcut hθ p q
  obtain ⟨D₂, hD₂, eD⟩ := hcutB isCutBase_bornFn D' DB hD' hDB
  obtain ⟨G₂, hG₂, eG⟩ := hcutB isCutBase_fingerFn G GB hG hGB
  rw [htube D D' hD hD' d v, ← hfinger ε hε θ hθ p q G E hG hE d v, eD d v, eG d v]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (hends k a Φ hΦ p q c hc D₂ G₂ hD₂ hG₂ _ _)

end Lasagna.TwistModel

end
