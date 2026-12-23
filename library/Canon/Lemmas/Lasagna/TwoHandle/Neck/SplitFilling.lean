/-
The neck of a fold replaced by the split diagram.
-/
import Canon.Lemmas.Lasagna.Cutting.ImageFrames
import Canon.Lemmas.Lasagna.Cutting.Insertion
import Canon.Lemmas.Lasagna.TwoHandle.FramesAt
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Chart
import Canon.Lemmas.Lasagna.TwoHandle.Neck.ChartBalls
import Canon.Lemmas.Lasagna.TwoHandle.Neck.SplitNeck

/-!
# The neck of a fold replaced by the split diagram

In the chart of the model a filling with a fold box crosses the unit sphere along the link of the
waist, so it is the insertion of the inside into a filling with the unit ball as an input ball.
Inserting the split diagram instead gives a filling with a split neck.

## Main results

* `Lasagna.FoldModel.exists_crosses_waistSphere`: the smaller sphere is crossed by the waist.
* `Lasagna.HandleChart.IsFoldBox.exists_splitNeck`: the two insertions.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Module

noncomputable section

namespace Lasagna

namespace FoldModel

open FoldProfile

local instance : Fact (finrank ℝ Space = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

theorem waistRadius_pos : 0 < waistRadius := by linarith [waistRadius_bounds.1]

/-- On the surface the sphere of radius `waistRadius` is the two seams. -/
theorem norm_eq_waistRadius_iff {x : Space} (h : x ∈ surface) :
    ‖x‖ = waistRadius ↔ |x 0| = seam := by
  obtain ⟨s1, s2⟩ := seam_bounds
  refine ⟨fun e => le_antisymm ((norm_le_waistRadius_iff h).1 e.le)
    ((mem_shell_iff h).1 ⟨e.ge, e ▸ by linarith [waistRadius_bounds.2]⟩).1, fun e => ?_⟩
  exact le_antisymm ((norm_le_waistRadius_iff h).2 e.le)
    ((mem_shell_iff h).2 ⟨e.ge, by rw [e]; linarith⟩).1

/-- A surface of the model containing the waist crosses the sphere of radius `waistRadius`
along some link. -/
theorem exists_crosses_waistSphere (T : Surface (𝓡 4) Space) (hT : T.carrier ⊆ surface)
    (hin : ∀ x ∈ surface, ‖x‖ ≤ 1 → x ∈ T.carrier)
    (hfr : ∀ q ∈ orientedFrames, q.1.proj ∈ T.carrier → q ∈ T.frames)
    (hn : T.normal = framing '' T.carrier) :
    ∃ K, T.Crosses (Ball.affine (0 : Space) waistRadius waistRadius_pos) K := by
  obtain ⟨s1, s2⟩ := seam_bounds
  have hw := waistRadius_pos
  have hw2 := waistRadius_sq
  let C : AxisCircles 2 :=
    { height := ![seam / waistRadius, -(seam / waistRadius)]
      radius := fun _ => (2 * seam - 1) / waistRadius
      sense := ![-1, 1]
      field := fun _ => fieldLength / waistRadius
      radius_pos' := fun _ => div_pos (by linarith) hw
      sense_eq' := fun i => by fin_cases i <;> simp
      field_ne' := fun _ => (div_pos fieldLength_pos hw).ne'
      sq_add_sq' := fun i => by
        fin_cases i <;> simp <;> rw [div_pow, div_pow, ← add_div, ← hw2, div_self (by positivity)]
      height_injective' := fun i j h => by
        have : 0 < seam / waistRadius := div_pos (by linarith) hw
        fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> linarith }
  have h0 : ∀ i t, ((0 : Space) + waistRadius • C.point i t) 0 =
      if (![true, false] : Fin 2 → Bool) i then seam else -seam := fun i t => by
    fin_cases i <;> simp [C, AxisCircles.point] <;> field_simp
  refine ⟨C.link, crosses_affine C T hfr hn waistRadius_pos (c := 0) ⟨rfl, rfl⟩ ![true, false] hT
    (fun i t => ?_) (fun i => by fin_cases i <;> simp [C]) (fun i => ?_) (fun i t => ?_) ?_⟩
  · rw [h0]
    fin_cases i <;> simp <;> constructor <;> linarith
  · simp only [C]
    field_simp
  · simp [PiLp.inner_apply, Fin.sum_univ_four, AxisCircles.point, C]
    have hh : 0 < seam / waistRadius := div_pos (by linarith) hw
    have hr : 0 < (2 * seam - 1) / waistRadius := div_pos (by linarith) hw
    have hrw : seam = waistRadius * (seam / waistRadius) := by field_simp
    fin_cases i <;> simp [splitCentre] <;>
      nlinarith [mul_nonneg hw.le (sq_nonneg ((2 * seam - 1) / waistRadius * Real.cos t)),
        mul_nonneg hw.le (sq_nonneg ((2 * seam - 1) / waistRadius * Real.sin t)),
        mul_pos hh (show 0 < waistRadius * (seam / waistRadius) - 1 / 2 by linarith)]
  · ext x
    constructor
    · rintro ⟨hx, hxs⟩
      rw [mem_sphere_zero_iff_norm] at hxs
      have hxsur := hT hx
      have hseam := (norm_eq_waistRadius_iff hxsur).1 hxs
      obtain ⟨i, hi⟩ : ∃ i : Fin 2, x 0 = if (![true, false] : Fin 2 → Bool) i then seam else -seam := by
        rcases abs_cases (x 0) with ⟨e, -⟩ | ⟨e, -⟩
        · exact ⟨0, by simp; linarith⟩
        · exact ⟨1, by simp; linarith⟩
      obtain ⟨t, ht⟩ := C.exists_point_eq i (x := waistRadius⁻¹ • x)
        (by fin_cases i <;> simp [C] at hi ⊢ <;> rw [hi] <;> ring)
        (by simp [hxsur.1])
        (by
          have hr := hxsur.2
          rw [radiusSq_straight (by rw [hseam]; linarith) (by rw [hseam]; linarith), hseam] at hr
          simp [C, div_eq_mul_inv]
          linear_combination waistRadius⁻¹ ^ 2 * hr)
      exact ⟨i, t, by rw [← ht, smul_smul, mul_inv_cancel₀ hw.ne', one_smul, zero_add]⟩
    · rintro ⟨i, t, rfl⟩
      have hn1 : ‖C.point i t‖ = 1 := by
        nlinarith [C.norm_sq_point i t, norm_nonneg (C.point i t)]
      have hnorm : ‖(0 : Space) + waistRadius • C.point i t‖ = waistRadius := by
        rw [zero_add, norm_smul, hn1, mul_one, Real.norm_of_nonneg hw.le]
      have habs : |((0 : Space) + waistRadius • C.point i t) 0| = seam := by
        rw [h0]
        fin_cases i <;> simp [abs_of_pos (show 0 < seam by linarith)]
      have hsur : (0 : Space) + waistRadius • C.point i t ∈ surface := by
        refine ⟨by simp [AxisCircles.point], ?_⟩
        rw [radiusSq_straight (by rw [habs]; linarith) (by rw [habs]; linarith), habs]
        simp [C, AxisCircles.point]
        field_simp
        linear_combination (2 * seam - 1) ^ 2 * Real.cos_sq_add_sin_sq (C.sense i * t)
      exact ⟨hin _ hsur (by rw [hnorm]; linarith [waistRadius_bounds.2]),
        mem_sphere_zero_iff_norm.2 hnorm⟩

end FoldModel

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

namespace HandleChart

open FoldModel

variable {H : HandleChart o g η T} {ι : Type} [Finite ι] {Ls : ι → SphereLink}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} {i : Fin m}
  {pos : ℝ → ℂ} {K : FoldModel.Space → ℂ × ℂ}

/-- **The neck replaced by the split diagram.**  A filling with a fold box is an insertion into a
filling with the unit ball of the model as input ball; inserting the split diagram into it gives a
filling with a split neck. -/
theorem IsFoldBox.exists_splitNeck (h : H.IsFoldBox i F pos 60 60 K) :
    ∃ (F₀ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
        (Sum.elim (fun z : Fin 0 => (z.elim0 : SphereLink)) Ls))
      (D : Diagram (fun z : Fin 0 => (z.elim0 : SphereLink)) neckLink)
      (F₂ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun j : Option ι => j.elim neckLink Ls)
      (E : Diagram sideLink neckLink)
      (F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (Sum.elim sideLink Ls)),
      F₀.reindex (Equiv.emptySum (Fin 0) ι).symm = F ∧
        IsInsertion D F₂.ball F₂.surface F₀.ball F₀.surface ∧ E.IsSplit ∧
        IsInsertion E F₂.ball F₂.surface F'.ball F'.surface ∧
        (F₂.ball none).image = (H i ∘ K ∘ unstretchMap) '' closedBall 0 1 ∧
        (∀ j, F₂.ball (some j) = F.ball j) ∧ F₂.surface.frames ⊆ F.surface.frames ∧
        IsSplitNeck (H i ∘ K ∘ unstretchMap) (unstretchMap ⁻¹' ball 0 60) F' ∧
        (∀ j, F'.ball (.inr j) = F.ball j) ∧ F'.surface.frames ⊆ F.surface.frames := by
  classical
  obtain ⟨hU, h4, hqs, hqi, hpt, hqf, hqn⟩ := h.modelChart
  set U : Set FoldModel.Space := unstretchMap ⁻¹' ball 0 60
  set q : FoldModel.Space → W := H i ∘ K ∘ unstretchMap with hq
  have hqo : ∀ x ∈ U, (Manifold.Orientation.euclidean 4).PreservesAt o q x := fun x hx =>
    (hpt x hx).1
  have hqint : ∀ x ∈ U, (𝓡∂ 4).IsInteriorPoint (q x) := fun x hx => (hpt x hx).2.1
  have hqB : ∀ x ∈ U, ∀ j, q x ∉ (F.ball j).image := fun x hx => (hpt x hx).2.2.1
  have hqc : ∀ x ∈ U, q x ∈ F.surface.carrier ↔ x ∈ surface := fun x hx => (hpt x hx).2.2.2.1
  have h1U : closedBall (0 : FoldModel.Space) 1 ⊆ U :=
    (closedBall_subset_closedBall (by norm_num)).trans h4
  obtain ⟨s1, s2⟩ := seam_bounds
  obtain ⟨w1, w2⟩ := waistRadius_bounds
  have hrange : ∀ {B : Ball (Manifold.Orientation.euclidean 4)} (p : sphere (0 : FoldModel.Space) 1),
      B.sphereMap p ∈ B.image := fun {B} p => mem_image_of_mem _ (sphere_subset_closedBall p.2)
  -- the two model diagrams
  obtain ⟨Dw, hDc, hDf, hDn⟩ := exists_waistDiagram
  obtain ⟨E, hE, hEb, hEc, hEf, hEn⟩ := exists_splitDiagram
  have hDfr : ∀ Q ∈ Dw.surface.frames,
      Prod.map (tangentMap (𝓡 4) (𝓡∂ 4) q) (tangentMap (𝓡 4) (𝓡∂ 4) q) Q ∈ F.surface.frames :=
    fun Q hQ => hqf Q (hDf.le hQ).1 (closedBall_subset_closedBall (by norm_num) (hDf.le hQ).2)
  have hDnr : ∀ v ∈ Dw.surface.normal, tangentMap (𝓡 4) (𝓡∂ 4) q v ∈ F.surface.normal :=
    fun v hv => by
      rw [hDn] at hv
      obtain ⟨x, hx, rfl⟩ := hv
      exact hqn x (hDc.le hx).1 (mem_closedBall_zero_iff.2 (by linarith [(hDc.le hx).2]))
  have hstd : Ball.standard.toFun = (id : FoldModel.Space → FoldModel.Space) := rfl
  have hstdI : Ball.standard.image = closedBall (0 : FoldModel.Space) 1 := by
    simp [Ball.image, hstd]
  -- the unit ball
  obtain ⟨b₁, hb₁⟩ := Ball.exists_comp hU hqs hqi hqo hqint Ball.standard (hstdI.le.trans h1U)
  have hb₁i : b₁.image = q '' closedBall 0 1 := by
    rw [Ball.image, hb₁, image_comp]
    exact congrArg _ hstdI
  have hb₁o : b₁.toFun '' ball 0 1 = q '' ball 0 1 := by rw [hb₁, hstd, comp_id]
  have hK₁ : F.surface.Crosses b₁ neckLink :=
    Dw.crosses_standard'.comp hU hqs (hstdI.le.trans h1U) hb₁
      (fun p => by
        rw [hqc _ (h1U (hstdI.le (hrange p))), hDc, mem_ofPred_eq]
        exact ⟨fun hp => ⟨hp, (norm_eq_of_mem_sphere p).le⟩, fun hp => hp.1⟩)
      (fun Q hQ _ => hDfr Q hQ) fun v hv _ => hDnr v hv
  let e : Fin 0 ⊕ ι ≃ ι := Equiv.emptySum (Fin 0) ι
  let F₀ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
      (Sum.elim (fun z : Fin 0 => (z.elim0 : SphereLink)) Ls) :=
    { ball := fun j => F.ball (e j)
      surface := F.surface
      disjoint' := fun _ _ hne => F.disjoint' (e.injective.ne hne)
      inter_image' := fun j => match j with
        | .inl z => z.elim0
        | .inr j => F.inter_image' j
      crosses' := fun j => match j with
        | .inl z => z.elim0
        | .inr j => F.crosses' j
      inter_boundary' := F.inter_boundary'
      crosses_boundary' := F.crosses_boundary'
      framing_boundary' := F.framing_boundary'
      boundary_eq' := by
        rw [F.boundary_eq']
        congr 1
        ext x
        simp only [mem_iUnion]
        refine ⟨fun ⟨j, hj⟩ => ⟨.inr j, hj⟩, fun ⟨j, hj⟩ => ?_⟩
        match j with
        | .inl z => exact z.elim0
        | .inr j => exact ⟨j, hj⟩ }
  have hempty : ∀ {b : Ball o}, ∀ x ∈ (OrientedFramedLink.empty (𝓡∂ 4) W).carrier, x ∉ b.image :=
    fun x hx => absurd hx (by simp [OrientedFramedLink.empty, OrientedFramedLink.carrier])
  have hdisj : ∀ {b : Ball o}, b.image ⊆ q '' U → ∀ j, Disjoint (F.ball j).image b.image :=
    fun hb j => disjoint_left.2 fun x hx hxb => by
      obtain ⟨y, hy, rfl⟩ := hb hxb
      exact hqB y hy j hx
  obtain ⟨D, F₂, hins, hF₂n, hF₂s, hF₂c, hF₂f, hF₂nr, -⟩ := F₀.exists_insertion_of_crosses b₁
    neckLink hempty (fun z => z.elim0) (fun j => hdisj (hb₁i.le.trans (image_mono h1U)) j) hK₁
  -- the smaller ball
  obtain ⟨Kw, hKw⟩ := exists_crosses_waistSphere Dw.surface (fun x hx => (hDc.le hx).1)
    (fun x hx hx1 => hDc.ge ⟨hx, hx1⟩)
    (fun Q hQ hQx => hDf.ge ⟨hQ, mem_closedBall_zero_iff.2 (hDc.le hQx).2⟩) hDn
  have hBwi : (Ball.affine (0 : FoldModel.Space) waistRadius waistRadius_pos).image =
      closedBall 0 waistRadius := Ball.image_affine 0 waistRadius_pos
  have hBwU : closedBall (0 : FoldModel.Space) waistRadius ⊆ U :=
    (closedBall_subset_closedBall (by linarith)).trans h1U
  obtain ⟨bw, hbw⟩ := Ball.exists_comp hU hqs hqi hqo hqint
    (Ball.affine (0 : FoldModel.Space) waistRadius waistRadius_pos) (hBwi.le.trans hBwU)
  have hbwi : bw.image = q '' closedBall 0 waistRadius := by
    rw [Ball.image, hbw, image_comp]
    exact congrArg _ hBwi
  have hbwo : bw.toFun '' ball 0 1 = q '' ball 0 waistRadius := by
    rw [hbw, image_comp]
    congr 1
    ext x
    simp only [mem_image, Ball.affine, zero_add, mem_ball_zero_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg waistRadius_pos.le]
      calc waistRadius * ‖p‖ < waistRadius * 1 := mul_lt_mul_of_pos_left hp waistRadius_pos
        _ = waistRadius := mul_one _
    · intro hx
      refine ⟨waistRadius⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ waistRadius_pos.ne',
        one_smul]⟩
      rw [norm_smul, norm_inv, Real.norm_of_nonneg waistRadius_pos.le,
        inv_mul_lt_iff₀ waistRadius_pos, mul_one]
      exact hx
  have hKw' : F.surface.Crosses bw Kw := hKw.comp hU hqs (hBwi.le.trans hBwU) hbw
    (fun p => by
      have hp : ‖(Ball.affine (0 : FoldModel.Space) waistRadius waistRadius_pos).sphereMap p‖ ≤
          waistRadius := mem_closedBall_zero_iff.1 (hBwi.le (hrange p))
      rw [hqc _ (hBwU (mem_closedBall_zero_iff.2 hp)), hDc, mem_ofPred_eq]
      exact ⟨fun h' => ⟨h', by linarith⟩, fun h' => h'.1⟩)
    (fun Q hQ _ => hDfr Q hQ) fun v hv _ => hDnr v hv
  obtain ⟨-, Fw, -, hFwn, hFws, hFwc, hFwf, hFwnr, -⟩ := F₀.exists_insertion_of_crosses bw Kw
    hempty (fun z => z.elim0) (fun j => hdisj (hbwi.le.trans (image_mono hBwU)) j) hKw'
  -- the side balls
  have hEbi : ∀ b, (E.ball b).image ⊆ closedBall (0 : FoldModel.Space) 1 := fun b =>
    (E.image_subset' b).trans ball_subset_closedBall
  choose bs hbs using fun b =>
    Ball.exists_comp hU hqs hqi hqo hqint (E.ball b) ((hEbi b).trans h1U)
  have hbsi : ∀ b, (bs b).image = q '' (E.ball b).image := fun b => by
    rw [Ball.image, hbs, image_comp]
    rfl
  have hEfr : ∀ Q ∈ E.surface.frames,
      Prod.map (tangentMap (𝓡 4) (𝓡∂ 4) q) (tangentMap (𝓡 4) (𝓡∂ 4) q) Q ∈ F.surface.frames :=
    fun Q hQ => hqf Q (hEf.le hQ).1
      (mem_closedBall_zero_iff.2 (by linarith [(hEf.le hQ).2.2]))
  have hEnr : ∀ v ∈ E.surface.normal, tangentMap (𝓡 4) (𝓡∂ 4) q v ∈ F.surface.normal :=
    fun v hv => by
      rw [hEn] at hv
      obtain ⟨x, hx, rfl⟩ := hv
      exact hqn x (hEc.le hx).1 (mem_closedBall_zero_iff.2 (by linarith [(hEc.le hx).2.2]))
  -- the surface beyond the seams
  have hFw : ∀ x ∈ U, q x ∈ Fw.surface.carrier ↔ x ∈ surface ∧ waistRadius ≤ ‖x‖ := fun x hx => by
    rw [hFwc, hbwo, mem_sdiff]
    change q x ∈ F.surface.carrier ∧ _ ↔ _
    rw [hqc x hx]
    refine and_congr_right fun _ => ⟨fun hn => not_lt.1 fun hlt =>
      hn (mem_image_of_mem q (mem_ball_zero_iff.2 hlt)), ?_⟩
    rintro hle ⟨y, hy, e⟩
    rw [hqi (hBwU (ball_subset_closedBall hy)) hx e, mem_ball_zero_iff] at hy
    linarith
  have hside : ∀ b, ∀ x ∈ (E.ball b).image,
      q x ∈ Fw.surface.carrier ↔ x ∈ E.surface.carrier := fun b x hx => by
    have hx1 := mem_closedBall_zero_iff.1 (hEbi b hx)
    rw [hFw x (h1U (hEbi b hx)), hEc]
    exact ⟨fun h' => ⟨h'.1, h'.2, hx1⟩, fun h' => ⟨h'.1, h'.2.1⟩⟩
  have hcr : ∀ b, Fw.surface.Crosses (bs b) (sideLink b) := fun b => by
    refine (E.crosses' b).comp hU hqs ((hEbi b).trans h1U) (hbs b)
      (fun p => hside b _ (hrange p)) (fun Q hQ _ => ?_) fun v hv _ => ?_
    · refine hFwf.ge ⟨hEfr Q hQ, fun hx => ?_⟩
      rw [hbwo] at hx
      obtain ⟨y, hy, e⟩ := hx
      have hQs := (hEf.le hQ).2
      rw [hqi (hBwU (ball_subset_closedBall hy)) (h1U (mem_closedBall_zero_iff.2 hQs.2)) e,
        mem_ball_zero_iff] at hy
      linarith [hQs.1]
    · refine hFwnr.ge ⟨hEnr v hv, fun hx => ?_⟩
      rw [hbwo] at hx
      obtain ⟨y, hy, e⟩ := hx
      have hvs : v.proj ∈ shell := (hEc.le (E.surface.proj_mem_carrier_of_mem_normal hv)).2
      rw [hqi (hBwU (ball_subset_closedBall hy)) (h1U (mem_closedBall_zero_iff.2 hvs.2)) e,
        mem_ball_zero_iff] at hy
      linarith [hvs.1]
  -- the new filling
  let ballF : Bool ⊕ ι → Ball o := Sum.elim bs F.ball
  have hmeet : bw.sphereMap '' Kw.carrier = ⋃ b, (bs b).sphereMap '' (sideLink b).carrier := by
    refine hKw'.1.symm.trans (Subset.antisymm ?_ (iUnion_subset fun b => ?_))
    · rintro _ ⟨hxc, p, rfl⟩
      set y := (Ball.affine (0 : FoldModel.Space) waistRadius waistRadius_pos).sphereMap p
      have hy : bw.sphereMap p = q y := congrFun hbw p
      have hyn : ‖y‖ = waistRadius := by
        simp [y, Ball.sphereMap, Ball.affine, norm_smul, norm_eq_of_mem_sphere p,
          abs_of_pos waistRadius_pos]
      rw [hy] at hxc ⊢
      have hys := (hqc y (hBwU (mem_closedBall_zero_iff.2 hyn.le))).1 hxc
      have hseam := (norm_eq_waistRadius_iff hys).1 hyn
      obtain ⟨b, hb⟩ : ∃ b : Bool, y 0 = if b then seam else -seam := by
        rcases abs_cases (y 0) with ⟨e', -⟩ | ⟨e', -⟩
        · exact ⟨true, by simp; linarith⟩
        · exact ⟨false, by simp; linarith⟩
      have hyE : y ∈ E.surface.carrier ∩ (E.ball b).image := by
        refine ⟨hEc.ge ⟨hys, hyn.ge, by linarith⟩, ?_⟩
        rw [hEb, Ball.image_affine, mem_closedBall_iff_norm]
        exact (dist_splitCentre_le_iff hys hseam.ge b).2 hb
      rw [E.inter_image' b] at hyE
      obtain ⟨s, hs, hse⟩ := hyE
      refine mem_iUnion.2 ⟨b, s, hs, ?_⟩
      show (bs b).toFun s = q y
      rw [hbs, ← hse]
      rfl
    · rintro _ ⟨s, hs, rfl⟩
      set y := (E.ball b).sphereMap s
      have hy : (bs b).sphereMap s = q y := congrFun (hbs b) s
      have hyE : y ∈ E.surface.carrier ∩ (E.ball b).image :=
        (E.inter_image' b).ge (mem_image_of_mem _ hs)
      obtain ⟨hys, hysh⟩ := hEc.le hyE.1
      have hb := (dist_splitCentre_le_iff hys ((mem_shell_iff hys).1 hysh).1 b).1 (by
        have := hyE.2
        rwa [hEb, Ball.image_affine, mem_closedBall_iff_norm] at this)
      have hyn : ‖y‖ = waistRadius := (norm_eq_waistRadius_iff hys).2 (by
        rw [hb]; cases b <;> simp [abs_of_pos (show 0 < seam by linarith)])
      refine ⟨hy ▸ (hqc y (h1U (hEbi b hyE.2))).2 hys, ?_⟩
      refine ⟨⟨waistRadius⁻¹ • y, by
        rw [mem_sphere_zero_iff_norm, norm_smul, hyn, norm_inv,
          Real.norm_of_nonneg waistRadius_pos.le, inv_mul_cancel₀ waistRadius_pos.ne']⟩, ?_⟩
      rw [hy, Ball.sphereMap, hbw]
      simp [Ball.affine, smul_smul, waistRadius_pos.ne']
  have hbF : ∀ j, ballF (.inr j) = F.ball j := fun j => rfl
  let F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (Sum.elim sideLink Ls) :=
    { ball := ballF
      surface := Fw.surface
      disjoint' := fun j k hjk => match j, k with
        | .inl b, .inl b' => by
          show Disjoint (bs b).image (bs b').image
          rw [hbsi, hbsi]
          refine disjoint_left.2 ?_
          rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', e'⟩
          rw [hqi (h1U (hEbi b' hy')) (h1U (hEbi b hy)) e'] at hy'
          exact disjoint_left.1 (E.disjoint' fun e'' => hjk (congrArg Sum.inl e'')) hy hy'
        | .inl b, .inr k => (hdisj ((hbsi b).le.trans (image_mono ((hEbi b).trans h1U))) k).symm
        | .inr j, .inl b => hdisj ((hbsi b).le.trans (image_mono ((hEbi b).trans h1U))) j
        | .inr j, .inr k => F.disjoint' fun e'' => hjk (congrArg Sum.inr e'')
      inter_image' := fun j => match j with
        | .inl b => by
          show Fw.surface.carrier ∩ (bs b).image = (bs b).sphereMap '' (sideLink b).carrier
          rw [show (bs b).sphereMap = q ∘ (E.ball b).sphereMap from
            funext fun p => congrFun (hbs b) p, image_comp, ← E.inter_image' b, hbsi]
          ext x
          constructor
          · rintro ⟨hx, y, hy, rfl⟩
            exact ⟨y, ⟨(hside b y hy).1 hx, hy⟩, rfl⟩
          · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
            exact ⟨(hside b y hy2).2 hy1, mem_image_of_mem q hy2⟩
        | .inr j => (hFws j ▸ Fw.inter_image' (some j) :
            Fw.surface.carrier ∩ (F.ball j).image = (F.ball j).sphereMap '' (Ls j).carrier)
      crosses' := fun j => match j with
        | .inl b => hcr b
        | .inr j => (hFws j ▸ Fw.crosses' (some j) : Fw.surface.Crosses (F.ball j) (Ls j))
      inter_boundary' := Fw.inter_boundary'
      crosses_boundary' := Fw.crosses_boundary'
      framing_boundary' := Fw.framing_boundary'
      boundary_eq' := by
        rw [Fw.boundary_eq']
        congr 1
        ext x
        simp only [mem_iUnion]
        constructor
        · rintro ⟨_ | j, hj⟩
          · rw [hFwn] at hj
            obtain ⟨b, hb⟩ := mem_iUnion.1 (hmeet.le hj)
            exact ⟨.inl b, hb⟩
          · rw [hFws] at hj
            exact ⟨.inr j, hj⟩
        · rintro ⟨b | j, hj⟩
          · refine ⟨none, ?_⟩
            rw [hFwn]
            exact hmeet.ge (mem_iUnion.2 ⟨b, hj⟩)
          · refine ⟨some j, ?_⟩
            rw [hFws]
            exact hj }
  have hball1 : ball (0 : FoldModel.Space) 1 ⊆ U := ball_subset_closedBall.trans h1U
  have hwball : ball (0 : FoldModel.Space) waistRadius ⊆ ball 0 1 := ball_subset_ball (by linarith)
  refine ⟨F₀, D, F₂, E, F', rfl, hins, hE, ⟨fun b p hp => ?_, fun j p _ => ?_, ?_, ?_, ?_⟩,
    by rw [hF₂n, hb₁i], fun j => hF₂s j, fun Q hQ => (hF₂f.le hQ).1,
    ⟨hU, h4, hqs, hqi, hqo, hqint, fun b p _ => ?_, fun x hx j => hqB x hx j, fun x hx => ?_,
      fun Q hQ hQ4 hQs => ?_, fun x hx hx4 hxs => ?_⟩, hbF, fun Q hQ => (hFwf.le hQ).1⟩
  · show (bs b).toFun p = _
    rw [hF₂n, hbs, hb₁]
    rfl
  · show (F.ball j).toFun p = _
    rw [hF₂s]
    rfl
  · show Fw.surface.carrier = F₂.surface.carrier ∪ (F₂.ball none).toFun '' E.surface.carrier
    rw [hF₂n, hb₁, hstd, comp_id, hFwc, hF₂c, hb₁o, hbwo, hEc]
    refine Subset.antisymm (fun x hx => ?_) (union_subset (fun x hx => ⟨hx.1, fun hx' => hx.2
      (image_mono hwball hx')⟩) ?_)
    · by_cases hx' : x ∈ q '' ball 0 1
      · obtain ⟨y, hy, rfl⟩ := hx'
        exact Or.inr ⟨y, ⟨(hqc y (hball1 hy)).1 hx.1, not_lt.1 fun hlt =>
          hx.2 (mem_image_of_mem q (mem_ball_zero_iff.2 hlt)), (mem_ball_zero_iff.1 hy).le⟩, rfl⟩
      · exact Or.inl ⟨hx.1, hx'⟩
    · rintro _ ⟨y, ⟨hys, hy1, hy2⟩, rfl⟩
      have hyU := h1U (mem_closedBall_zero_iff.2 hy2)
      refine ⟨(hqc y hyU).2 hys, ?_⟩
      rintro ⟨z, hz, e'⟩
      rw [hqi (hBwU (ball_subset_closedBall hz)) hyU e', mem_ball_zero_iff] at hz
      linarith
  · show Fw.surface.frames = F₂.surface.frames ∪ _
    rw [hF₂n, hb₁, hstd, comp_id]
    refine Subset.antisymm (fun Q hQ => ?_) (union_subset (fun Q hQ => ?_) ?_)
    · obtain ⟨hQF, hQw⟩ := hFwf.le hQ
      by_cases hQ1 : Q.1.proj ∈ q '' ball 0 1
      · refine Or.inr (E.surface.mem_frames_image F.surface
          (image_subset_iff.2 hEfr) hQF ?_)
        obtain ⟨y, hy, e'⟩ := hQ1
        refine ⟨y, hEc.ge ⟨(hqc y (hball1 hy)).1 (e' ▸
          (F.surface.proj_mem_carrier_of_mem_frames hQF).1), not_lt.1 fun hlt => hQw ?_,
          (mem_ball_zero_iff.1 hy).le⟩, e'⟩
        rw [hbwo, ← e']
        exact mem_image_of_mem q (mem_ball_zero_iff.2 hlt)
      · exact Or.inl (hF₂f.ge ⟨hQF, by rwa [hb₁o]⟩)
    · obtain ⟨hQF, hQ1⟩ := hF₂f.le hQ
      refine hFwf.ge ⟨hQF, fun hx => hQ1 ?_⟩
      rw [hbwo] at hx
      rw [hb₁o]
      exact image_mono hwball hx
    · rintro _ ⟨Q, hQ, rfl⟩
      refine hFwf.ge ⟨hEfr Q hQ, fun hx => ?_⟩
      rw [hbwo] at hx
      obtain ⟨y, hy, e'⟩ := hx
      rw [hqi (hBwU (ball_subset_closedBall hy))
        (h1U (mem_closedBall_zero_iff.2 (hEf.le hQ).2.2)) e', mem_ball_zero_iff] at hy
      linarith [(hEf.le hQ).2.1]
  · show Fw.surface.normal = F₂.surface.normal ∪ _
    rw [hF₂n, hb₁, hstd, comp_id]
    refine Subset.antisymm (fun v hv => ?_) (union_subset (fun v hv => ?_) ?_)
    · obtain ⟨hvF, hvw⟩ := hFwnr.le hv
      by_cases hv1 : v.proj ∈ q '' ball 0 1
      · refine Or.inr (E.surface.mem_normal_image F.surface
          (image_subset_iff.2 hEnr) hvF ?_)
        obtain ⟨y, hy, e'⟩ := hv1
        refine ⟨y, hEc.ge ⟨(hqc y (hball1 hy)).1 (e' ▸
          F.surface.proj_mem_carrier_of_mem_normal hvF), not_lt.1 fun hlt => hvw ?_,
          (mem_ball_zero_iff.1 hy).le⟩, e'⟩
        rw [hbwo, ← e']
        exact mem_image_of_mem q (mem_ball_zero_iff.2 hlt)
      · exact Or.inl (hF₂nr.ge ⟨hvF, by rwa [hb₁o]⟩)
    · obtain ⟨hvF, hv1⟩ := hF₂nr.le hv
      refine hFwnr.ge ⟨hvF, fun hx => hv1 ?_⟩
      rw [hbwo] at hx
      rw [hb₁o]
      exact image_mono hwball hx
    · rintro _ ⟨v, hv, rfl⟩
      refine hFwnr.ge ⟨hEnr v hv, fun hx => ?_⟩
      rw [hbwo] at hx
      obtain ⟨y, hy, e'⟩ := hx
      have hvs : v.proj ∈ shell := (hEc.le (E.surface.proj_mem_carrier_of_mem_normal hv)).2
      rw [hqi (hBwU (ball_subset_closedBall hy))
        (h1U (mem_closedBall_zero_iff.2 hvs.2)) e', mem_ball_zero_iff] at hy
      linarith [hvs.1]
  · show (bs b).toFun p = _
    rw [hbs, hEb]
    rfl
  · show q x ∈ Fw.surface.carrier ↔ _
    rw [hFw x hx]
    refine and_congr_right fun hxs => ⟨fun hw => not_lt.1 fun hlt => ?_, fun hs => not_lt.1
      fun hlt => ?_⟩
    · rcases hw.eq_or_lt with e' | e'
      · linarith [(norm_eq_waistRadius_iff hxs).1 e'.symm]
      · linarith [(norm_le_waistRadius_iff hxs).2 hlt.le]
    · have := (norm_le_waistRadius_iff hxs).1 hlt.le
      linarith [(norm_eq_waistRadius_iff hxs).2 (le_antisymm this hs)]
  · refine hFwf.ge ⟨hqf Q hQ hQ4, ?_⟩
    rw [hbwo]
    rintro ⟨y, hy, e'⟩
    have hQF := (F.surface.proj_mem_carrier_of_mem_frames (hqf Q hQ hQ4)).1
    have e'' : y = Q.1.proj := hqi (hBwU (ball_subset_closedBall hy)) (h4 hQ4) e'
    have hys : Q.1.proj ∈ surface := (hqc _ (h4 hQ4)).1 hQF
    rw [e'', mem_ball_zero_iff] at hy
    have := (norm_le_waistRadius_iff hys).1 hy.le
    linarith [(norm_eq_waistRadius_iff hys).2 (le_antisymm this hQs)]
  · refine hFwnr.ge ⟨hqn x hx hx4, ?_⟩
    rw [hbwo]
    rintro ⟨y, hy, e'⟩
    have e'' : y = x := hqi (hBwU (ball_subset_closedBall hy)) (h4 hx4) e'
    rw [e'', mem_ball_zero_iff] at hy
    have := (norm_le_waistRadius_iff hx).1 hy.le
    linarith [(norm_eq_waistRadius_iff hx).2 (le_antisymm this hxs)]

end HandleChart

end Lasagna

end
