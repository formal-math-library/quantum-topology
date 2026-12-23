/-
The tube of the model with its waist replaced by two balls.
-/
import Canon.Lemmas.Lasagna.Cutting.Diagram
import Canon.Lemmas.Lasagna.TwoHandle.Neck.SplitFilling
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.ModelWaist
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.ModelRegions

/-!
# The split tube

In the closed ball of radius `1/4` the tube with a vertical field is the scaled model surface of a
fold.  Without the waist it is a diagram with the two scaled balls of a split diagram as input
balls: the insertion of a split diagram into the tube cut along that ball.

## Main results

* `Lasagna.TwistModel.exists_splitTube`: this diagram and the two insertions.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Module

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet FoldModel

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- A crossing scaled to the ball of radius `1/4`. -/
theorem crosses_quarter {T S : Surface (𝓡 4) Space}
    {B b : Ball (Manifold.Orientation.euclidean 4)} {K : SphereLink} (hT : T.Crosses B K)
    (hb : b.toFun = (fun x : Space => (1 / 4 : ℝ) • x) ∘ B.toFun)
    (hS : ∀ p, (1 / 4 : ℝ) • B.sphereMap p ∈ S.carrier ↔ B.sphereMap p ∈ T.carrier)
    (hfr : ∀ Q ∈ T.frames, Q.1.proj ∈ range B.sphereMap →
      Prod.map (tangentMap (𝓡 4) (𝓡 4) fun x : Space => (1 / 4 : ℝ) • x)
        (tangentMap (𝓡 4) (𝓡 4) fun x : Space => (1 / 4 : ℝ) • x) Q ∈ S.frames)
    (hn : ∀ v ∈ T.normal, v.proj ∈ range B.sphereMap →
      tangentMap (𝓡 4) (𝓡 4) (fun x : Space => (1 / 4 : ℝ) • x) v ∈ S.normal) :
    S.Crosses b K := by
  set q := fun x : Space => (1 / 4 : ℝ) • x
  have hq : ∀ x, MDifferentiableAt (𝓡 4) (𝓡 4) q x := fun x =>
    ((differentiableAt_id.const_smul (1 / 4 : ℝ))).mdifferentiableAt
  have hsm : b.sphereMap = q ∘ B.sphereMap := funext fun p => congrFun hb p
  have htan : ∀ v, tangentMap (𝓡 3) (𝓡 4) b.sphereMap v =
      tangentMap (𝓡 4) (𝓡 4) q (tangentMap (𝓡 3) (𝓡 4) B.sphereMap v) := fun v => by
    rw [hsm, tangentMap_comp_at v (hq _) (B.mdifferentiableAt_sphereMap v.proj)]
  refine ⟨?_, fun v hv => ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, p, rfl⟩
      rw [hsm] at hx ⊢
      obtain ⟨p', hp', e⟩ := hT.1.le ⟨(hS p).1 hx, mem_range_self p⟩
      exact ⟨p', hp', congrArg q e⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨?_, mem_range_self p⟩
      rw [hsm]
      exact (hS p).2 (hT.1.ge (mem_image_of_mem _ hp)).1
  · obtain ⟨a, ha, hf⟩ := hT.2.1 v hv
    refine ⟨a, ha, ?_⟩
    have h := hfr _ hf ⟨v.proj, rfl⟩
    rw [htan, hb]
    convert h using 1
    refine Prod.ext ?_ rfl
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    exact mfderiv_comp_apply (v.proj : Space) (hq _)
      (B.mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2)) a
  · rintro _ ⟨v, hv, rfl⟩
    rw [htan]
    exact hn _ (hT.2.2 (mem_image_of_mem _ hv)) ⟨v.proj, rfl⟩

/-- The ball around the waist. -/
def waistBall : Ball (Manifold.Orientation.euclidean 4) := Ball.affine 0 (1 / 4) (by norm_num)

/-- The scaled balls of a split diagram. -/
def smallBall (b : Bool) : Ball (Manifold.Orientation.euclidean 4) :=
  Ball.affine ((1 / 4 : ℝ) • splitCentre b) (1 / 16) (by norm_num)

theorem waistBall_toFun : waistBall.toFun = fun x : Space => (1 / 4 : ℝ) • x :=
  funext fun _ => zero_add _

theorem waistBall_image : waistBall.image = closedBall 0 (1 / 4) :=
  Ball.image_affine 0 (by norm_num)

/-- **The split tube.**  Cut along the ball around the waist, the tube is a diagram without balls
inserted into a diagram; inserting a split diagram instead gives the diagram with the two small
balls whose surface is the tube off the waist. -/
theorem exists_splitTube {θ : Bool → ℝ} {v : Bool → ℂ} {K : SphereLink}
    (W : Diagram (fun e : Empty => (e.elim : SphereLink)) K)
    (hWc : W.surface.carrier = modelSheet tubeProfile 1)
    (hWf : W.surface.frames = modelFrames tubeProfile 1)
    (hWn : W.surface.normal = (fun q => (⟨modelCoord (lift q),
      modelCoord (waistField θ v 1 1 q)⟩ : TangentBundle (𝓡 4) Space)) ''
        modelWindow tubeProfile 1) :
    ∃ (D₁ : Diagram (fun e : Empty => (e.elim : SphereLink)) neckLink)
      (D₂ : Diagram (fun i : Option Empty => i.elim neckLink fun e => e.elim) K)
      (E : Diagram sideLink neckLink)
      (W' : Diagram (Sum.elim sideLink fun e : Empty => (e.elim : SphereLink)) K),
      IsInsertion D₁ D₂.ball D₂.surface (Sum.elim (fun e : Empty => e.elim) W.ball) W.surface ∧
      E.IsSplit ∧ IsInsertion E D₂.ball D₂.surface W'.ball W'.surface ∧
      (∀ b, EqOn (W'.ball (.inl b)).toFun (smallBall b).toFun (closedBall 0 1)) ∧
      W'.surface.carrier = modelSheet tubeProfile 1 \ ball 0 (waistRadius / 4) ∧
      W'.surface.frames =
        {p | p ∈ modelFrames tubeProfile 1 ∧ p.1.proj ∉ ball 0 (waistRadius / 4)} ∧
      W'.surface.normal = {x | x ∈ W.surface.normal ∧ x.proj ∉ ball 0 (waistRadius / 4)} := by
  obtain ⟨w1, w2⟩ := waistRadius_bounds
  set s := fun x : Space => (1 / 4 : ℝ) • x with hs
  have hsi : Injective s := smul_right_injective Space (by norm_num)
  have hsd : ∀ x, mfderiv (𝓡 4) (𝓡 4) s x = ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ Space) :=
    fun x => by
      rw [mfderiv_eq_fderiv]
      exact ((hasFDerivAt_id x).const_smul (1 / 4 : ℝ)).fderiv
  have hnorm : ∀ x, ‖s x‖ = ‖x‖ / 4 := fun x => by
    rw [hs, norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
  obtain ⟨Dw, hDc, hDf, hDn⟩ := exists_waistDiagram
  have hin : W.surface.carrier ∩ closedBall 0 (1 / 4) = s '' Dw.surface.carrier := by
    rw [hWc, hDc]; exact modelSheet_inter_waistBall
  have hfin : {p | p ∈ W.surface.frames ∧ p.1.proj ∈ closedBall 0 (1 / 4)} =
      Prod.map (tangentMap (𝓡 4) (𝓡 4) s) (tangentMap (𝓡 4) (𝓡 4) s) '' Dw.surface.frames := by
    rw [hWf, hDf]; exact modelFrames_inter_waistBall
  have hmemb : ∀ x, s x ∈ closedBall (0 : Space) (1 / 4) ↔ ‖x‖ ≤ 1 := fun x => by
    rw [mem_closedBall_zero_iff, hnorm]
    constructor <;> intro h <;> linarith
  have hcar : ∀ x, ‖x‖ ≤ 1 → (s x ∈ W.surface.carrier ↔ x ∈ Dw.surface.carrier) := fun x hx => by
    constructor
    · intro h
      obtain ⟨y, hy, e⟩ := hin.le ⟨h, (hmemb x).2 hx⟩
      exact hsi e ▸ hy
    · exact fun h => (hin.ge (mem_image_of_mem s h)).1
  have hfr : ∀ Q ∈ Dw.surface.frames,
      Prod.map (tangentMap (𝓡 4) (𝓡 4) s) (tangentMap (𝓡 4) (𝓡 4) s) Q ∈ W.surface.frames :=
    fun Q hQ => (hfin.ge (mem_image_of_mem _ hQ)).1
  have hnor : ∀ x ∈ Dw.surface.normal, tangentMap (𝓡 4) (𝓡 4) s x ∈ W.surface.normal := by
    intro x hx
    rw [hDn] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hy1 : ‖y‖ ≤ 1 := (hDc.le hy).2
    have hyW := (hcar y hy1).2 hy
    rw [hWc] at hyW
    obtain ⟨_, ⟨q, hq, rfl⟩, e⟩ := hyW
    rw [hWn]
    refine ⟨q, hq, ?_⟩
    have hu : ‖q.1‖ ^ 2 ≤ 1 / 16 := by
      have h := norm_sq_modelCoord (lift q)
      rw [e, hnorm, lift_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
      nlinarith [norm_nonneg y, sq_nonneg q.2]
    refine Bundle.TotalSpace.ext e (heq_of_eq ?_)
    show modelCoord (waistField θ v 1 1 q) =
      mfderiv (𝓡 4) (𝓡 4) s y (fieldLength • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
    rw [waistField_one hu, hsd]
    show _ = (1 / 4 : ℝ) • fieldLength • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)
    rw [map_smul, smul_smul,
      show modelCoord normalVec = EuclideanSpace.single (3 : Fin 4) (1 : ℝ) by
        ext i
        fin_cases i <;> simp [modelCoord, normalVec]]
    congr 1
    ring
  -- the two cuts
  have hX₀ : W.surface.Crosses waistBall neckLink :=
    crosses_quarter Dw.crosses_standard' waistBall_toFun
      (fun p => hcar _ (norm_eq_of_mem_sphere p).le) (fun Q hQ _ => hfr Q hQ)
      fun x hx _ => hnor x hx
  obtain ⟨Kw, hKw⟩ := exists_crosses_waistSphere Dw.surface (fun x hx => (hDc.le hx).1)
    (fun x hx hx1 => hDc.ge ⟨hx, hx1⟩)
    (fun Q hQ hQx => hDf.ge ⟨hQ, mem_closedBall_zero_iff.2 (hDc.le hQx).2⟩) hDn
  set Bw := Ball.affine (0 : Space) (waistRadius / 4) (by linarith) with hBw
  have hBwf : Bw.toFun = s ∘ (Ball.affine (0 : Space) waistRadius waistRadius_pos).toFun :=
    funext fun x => by
      simp only [hBw, hs, Ball.affine, comp_apply, zero_add, smul_smul]
      congr 1
      ring
  have hXw : W.surface.Crosses Bw Kw := crosses_quarter hKw hBwf
    (fun p => hcar _ (by
      simp [Ball.sphereMap, Ball.affine, norm_smul, norm_eq_of_mem_sphere p,
        abs_of_pos waistRadius_pos]
      linarith))
    (fun Q hQ _ => hfr Q hQ) fun x hx _ => hnor x hx
  have hwI : waistBall.image ⊆ ball 0 1 := by
    rw [waistBall_image]; exact closedBall_subset_ball (by norm_num)
  have hBwI : Bw.image = closedBall 0 (waistRadius / 4) := Ball.image_affine 0 _
  obtain ⟨D₁, D₂, hins, hD₂n, -, hD₂c, hD₂f, hD₂nr, -⟩ :=
    W.exists_insertion_of_crosses_outer waistBall neckLink hwI (fun e => e.elim) hX₀
  obtain ⟨-, Fw, -, hFn, -, hFc, hFf, hFnr, -⟩ := W.exists_insertion_of_crosses_outer Bw Kw
    (by rw [hBwI]; exact closedBall_subset_ball (by linarith)) (fun e => e.elim) hXw
  have hBwo : Bw.toFun '' ball 0 1 = ball 0 (waistRadius / 4) := by
    ext x
    simp only [hBw, mem_image, Ball.affine, zero_add, mem_ball_zero_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith
    · intro hx
      refine ⟨(waistRadius / 4)⁻¹ • x, ?_, by
        rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]⟩
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith), inv_mul_lt_iff₀ (by linarith),
        mul_one]
      exact hx
  rw [hBwo] at hFc hFf hFnr
  -- the split diagram in the ball
  obtain ⟨E, hE, hEb, hEc, hEf, hEn⟩ := exists_splitDiagram
  have hshell : ∀ x, x ∈ shell ↔ waistRadius ≤ ‖x‖ ∧ ‖x‖ ≤ 1 := fun x => Iff.rfl
  have hEimg : ∀ b, (E.ball b).image ⊆ closedBall (0 : Space) 1 := fun b =>
    (E.image_subset' b).trans ball_subset_closedBall
  have hsmall : ∀ b, (smallBall b).toFun = s ∘ (E.ball b).toFun := fun b => funext fun x => by
    simp only [hEb, smallBall, hs, Ball.affine, comp_apply, smul_add, smul_smul]
    norm_num
  have hsimg : ∀ b, (smallBall b).image = s '' (E.ball b).image := fun b => by
    rw [Ball.image, hsmall, image_comp]; rfl
  have hFin : ∀ x, ‖x‖ ≤ 1 → (s x ∈ Fw.surface.carrier ↔ x ∈ E.surface.carrier) := fun x hx => by
    rw [hFc, mem_sdiff, hcar x hx, hDc, hEc, mem_ball_zero_iff, hnorm, not_lt, mem_inter_iff,
      hshell]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, by linarith, hx⟩
    · rintro ⟨h1, h2, -⟩; exact ⟨⟨h1, hx⟩, by linarith⟩
  have hEfr : ∀ Q ∈ E.surface.frames,
      Prod.map (tangentMap (𝓡 4) (𝓡 4) s) (tangentMap (𝓡 4) (𝓡 4) s) Q ∈ Fw.surface.frames := by
    intro Q hQ
    obtain ⟨hQo, hQs⟩ := hEf.le hQ
    refine hFf.ge ⟨hfr Q (hDf.ge ⟨hQo, mem_closedBall_zero_iff.2 hQs.2⟩), ?_⟩
    show s Q.1.proj ∉ ball 0 (waistRadius / 4)
    rw [mem_ball_zero_iff, hnorm, not_lt]
    linarith [hQs.1]
  have hEnr : ∀ x ∈ E.surface.normal, tangentMap (𝓡 4) (𝓡 4) s x ∈ Fw.surface.normal := by
    intro x hx
    have hxc := hEc.le (E.surface.proj_mem_carrier_of_mem_normal hx)
    rw [hEn] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine hFnr.ge ⟨hnor _ (hDn.ge ⟨y, hDc.ge ⟨hxc.1, hxc.2.2⟩, rfl⟩), ?_⟩
    show s y ∉ ball 0 (waistRadius / 4)
    rw [mem_ball_zero_iff, hnorm, not_lt]
    linarith [show waistRadius ≤ ‖y‖ from hxc.2.1]
  have hXs : ∀ b, Fw.surface.Crosses (smallBall b) (sideLink b) := fun b =>
    crosses_quarter (E.crosses' b) (hsmall b)
      (fun p => hFin _ (mem_closedBall_zero_iff.1 (hEimg b
        (mem_image_of_mem _ (sphere_subset_closedBall p.2)))))
      (fun Q hQ _ => hEfr Q hQ) fun x hx _ => hEnr x hx
  have hmeet : Bw.sphereMap '' Kw.carrier =
      ⋃ b, (smallBall b).sphereMap '' (sideLink b).carrier := by
    have hsm : ∀ b, (smallBall b).sphereMap = s ∘ (E.ball b).sphereMap := fun b =>
      funext fun p => congrFun (hsmall b) p
    have hsm' : Bw.sphereMap =
        s ∘ (Ball.affine (0 : Space) waistRadius waistRadius_pos).sphereMap :=
      funext fun p => congrFun hBwf p
    simp only [hsm, hsm', image_comp, ← image_iUnion]
    congr 1
    rw [← hKw.1]
    simp only [← E.inter_image']
    have hr : range (Ball.affine (0 : Space) waistRadius waistRadius_pos).sphereMap =
        sphere 0 waistRadius := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        simp [Ball.sphereMap, Ball.affine, norm_smul, norm_eq_of_mem_sphere p,
          abs_of_pos waistRadius_pos]
      · intro hx
        rw [mem_sphere_zero_iff_norm] at hx
        refine ⟨⟨waistRadius⁻¹ • x, ?_⟩, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, hx, norm_inv,
            Real.norm_of_nonneg waistRadius_pos.le, inv_mul_cancel₀ waistRadius_pos.ne']
        · simp [Ball.sphereMap, Ball.affine, smul_smul, waistRadius_pos.ne']
    rw [hr, hDc, hEc]
    ext x
    simp only [mem_inter_iff, mem_iUnion, mem_sphere_zero_iff_norm, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hx, hx1⟩, hw⟩
      have hseam := (norm_eq_waistRadius_iff hx).1 hw
      obtain ⟨b, hb⟩ : ∃ b : Bool, x 0 = if b then seam else -seam := by
        rcases abs_cases (x 0) with ⟨e', -⟩ | ⟨e', -⟩
        · exact ⟨true, by simp; linarith⟩
        · exact ⟨false, by simp; linarith⟩
      refine ⟨b, ⟨hx, hw.ge, hx1⟩, ?_⟩
      rw [hEb, Ball.image_affine, mem_closedBall_iff_norm]
      exact (dist_splitCentre_le_iff hx hseam.ge b).2 hb
    · rintro ⟨b, ⟨hx, hxs⟩, hb⟩
      rw [hEb, Ball.image_affine, mem_closedBall_iff_norm] at hb
      have hb' := (dist_splitCentre_le_iff hx ((mem_shell_iff hx).1 hxs).1 b).1 hb
      have : |x 0| = seam := by
        rw [hb']
        cases b <;> simp [abs_of_pos (show 0 < seam by linarith [seam_bounds.1])]
      exact ⟨⟨hx, hxs.2⟩, (norm_eq_waistRadius_iff hx).2 this⟩
  let W₂ : Diagram (fun b : Bool => sideLink b) K :=
    { ball := smallBall
      surface := Fw.surface
      disjoint' := fun b b' h => by
        show Disjoint (smallBall b).image (smallBall b').image
        rw [hsimg, hsimg]
        exact (disjoint_image_iff hsi).2 (E.disjoint' h)
      inter_image' := fun b => by
        rw [hsimg, show (smallBall b).sphereMap = s ∘ (E.ball b).sphereMap from
          funext fun p => congrFun (hsmall b) p, image_comp, ← E.inter_image' b]
        ext x
        constructor
        · rintro ⟨hx, y, hy, rfl⟩
          exact ⟨y, ⟨(hFin y (mem_closedBall_zero_iff.1 (hEimg b hy))).1 hx, hy⟩, rfl⟩
        · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
          exact ⟨(hFin y (mem_closedBall_zero_iff.1 (hEimg b hy2))).2 hy1,
            mem_image_of_mem s hy2⟩
      crosses' := hXs
      image_subset' := fun b => by
        rw [hsimg]
        rintro _ ⟨y, hy, rfl⟩
        rw [mem_ball_zero_iff, hnorm]
        linarith [mem_closedBall_zero_iff.1 (hEimg b hy)]
      carrier_subset' := Fw.carrier_subset'
      crosses_standard' := Fw.crosses_standard'
      boundary_eq' := by
        rw [Fw.boundary_eq', ← hmeet]
        refine congrArg (_ ∪ ·) (Subset.antisymm (iUnion_subset fun i => ?_) ?_)
        · cases i with
          | none => rw [hFn]; rfl
          | some e => exact e.elim
        · exact fun x hx => mem_iUnion.2 ⟨none, by rw [hFn]; exact hx⟩ }
  obtain ⟨W', hW'b, hW'S⟩ := W₂.exists_relabel (Equiv.sumEmpty Bool Empty)
    (L' := Sum.elim sideLink fun e : Empty => e.elim) fun i => match i with
      | .inl _ => rfl
      | .inr e => e.elim
  have hW'l : ∀ b, W'.ball (.inl b) = smallBall b := fun b => hW'b (.inl b)
  have hwo : waistBall.toFun '' ball 0 1 = ball 0 (1 / 4) := by
    rw [waistBall_toFun]
    ext x
    simp only [mem_image, mem_ball_zero_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      show ‖s p‖ < 1 / 4
      rw [hnorm]; linarith
    · intro hx
      refine ⟨(4 : ℝ) • x, ?_, by simp [smul_smul]⟩
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  obtain ⟨E', D₂', hins', hD₂'n, -, hD₂'c, hD₂'f, hD₂'nr, hE'c, -⟩ :=
    W'.exists_insertion_of_crosses waistBall neckLink hwI
      (fun b => by
        rw [hW'l, hsimg, hwo]
        rintro _ ⟨y, hy, rfl⟩
        rw [mem_ball_zero_iff, hnorm]
        linarith [mem_ball_zero_iff.1 (E.image_subset' b hy)])
      (fun e => e.elim)
      (by
        rw [hW'S]
        exact crosses_quarter E.crosses_standard' waistBall_toFun
          (fun p => hFin _ (norm_eq_of_mem_sphere p).le) (fun Q hQ _ => hEfr Q hQ)
          fun x hx _ => hEnr x hx)
  -- the part outside is the same for both
  have hsub : ball (0 : Space) (waistRadius / 4) ⊆ ball 0 (1 / 4) :=
    ball_subset_ball (by linarith)
  have hback : ∀ {α : Type} (P : α → Prop) (π : α → Space),
      {a | (P a ∧ π a ∉ ball (0 : Space) (waistRadius / 4)) ∧ π a ∉ ball (0 : Space) (1 / 4)} =
        {a | P a ∧ π a ∉ ball (0 : Space) (1 / 4)} := fun P π => by
    ext a
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h' => h.2 (hsub h')⟩, h.2⟩⟩
  have hsame : D₂'.surface.carrier = D₂.surface.carrier ∧
      D₂'.surface.frames = D₂.surface.frames ∧ D₂'.surface.normal = D₂.surface.normal := by
    rw [hD₂'c, hD₂c, hD₂'f, hD₂f, hD₂'nr, hD₂nr, hW'S, hwo]
    refine ⟨?_, ?_, ?_⟩
    · show Fw.surface.carrier \ _ = _
      rw [hFc]
      exact hback (· ∈ W.surface.carrier) id
    · show {q | q ∈ Fw.surface.frames ∧ _} = _
      rw [hFf]
      exact hback (· ∈ W.surface.frames) (·.1.proj)
    · show {x | x ∈ Fw.surface.normal ∧ _} = _
      rw [hFnr]
      exact hback (· ∈ W.surface.normal) (·.proj)
  have hball : D₂'.ball = D₂.ball := funext fun i => match i with
    | none => hD₂'n.trans hD₂n.symm
    | some e => e.elim
  refine ⟨D₁, D₂, E', W', hins, ⟨fun b p hp => ?_, hE.2.1, ?_⟩, ?_,
    fun b p _ => by rw [hW'l], ?_, ?_, ?_⟩
  · have h := hins'.1 b p hp
    rw [hD₂'n, hW'l, hsmall, waistBall_toFun] at h
    exact (hsi h).symm.trans (hE.1 b p hp)
  · refine Eq.trans ?_ hE.2.2
    refine image_injective.2 hsi ?_
    rw [hW'S] at hE'c
    rw [waistBall_toFun] at hE'c
    rw [hE'c, waistBall_image]
    ext x
    constructor
    · rintro ⟨hx, hxb⟩
      refine ⟨(4 : ℝ) • x, ?_, by simp [hs, smul_smul]⟩
      have hx4 : s ((4 : ℝ) • x) = x := by simp [hs, smul_smul]
      exact (hFin _ ((hmemb _).1 (by rw [hx4]; exact hxb))).1 (by rw [hx4]; exact hx)
    · rintro ⟨y, hy, rfl⟩
      have hy1 : ‖y‖ ≤ 1 := (hEc.le hy).2.2
      exact ⟨(hFin y hy1).2 hy, (hmemb y).2 hy1⟩
  · obtain ⟨h1, h2, h3⟩ := hins'
    rw [hball] at h1 h2 h3
    refine ⟨h1, h2, ?_⟩
    unfold Surface.IsUnionAlong at h3 ⊢
    rwa [hsame.1, hsame.2.1, hsame.2.2] at h3
  · rw [hW'S]; show Fw.surface.carrier = _; rw [hFc, hWc]
  · rw [hW'S]; show Fw.surface.frames = _; rw [hFf, hWf]
  · rw [hW'S]; exact hFnr

end Lasagna.TwistModel

end
