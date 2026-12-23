/-
Split diagrams onto a union of links in the two hemispheres.
-/
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.SphereSquare.Dots.SurfaceUnion
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Lasagna.Twist.Base.Cylinder
import Canon.Lemmas.Lasagna.Twist.Base.SplitCentre
import Canon.Lemmas.Lasagna.UnitBall.Image
import Canon.Lemmas.Lasagna.UnitBall.Split
import Canon.Lemmas.Lasagna.UnitBall.StraightFrames

/-!
# Split diagrams onto a given union

Let `L b` be the link `K b` seen from the centre of the ball `b` of a split diagram.  If `L b`
lies in the hemisphere of that side, the stretched cylinders over the two links form a split
diagram from `L` to the union of the `K b`.

## Main results

* `Lasagna.exists_isSplit_of_cylinders`: the diagram.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Set Bundle

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The three-sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

/-- The differential of a composite with the stretch. -/
theorem tangentMap_stretchFrom_comp {c : E4} (hc : ‖c‖ < 1) {φ g : S3 → E4}
    (hφ : ContMDiff (𝓡 3) (𝓡 4) ∞ φ) (hne : ∀ q, φ q ≠ 0) (hg : stretchFrom c ∘ φ = g)
    (v : TangentBundle (𝓡 3) S3) :
    tangentMap (𝓡 4) (𝓡 4) (stretchFrom c) (tangentMap (𝓡 3) (𝓡 4) φ v) =
      tangentMap (𝓡 3) (𝓡 4) g v := by
  rw [← hg, tangentMap_comp_at (g := stretchFrom c) v
    ((contDiffAt_stretchFrom hc (hne _)).contMDiffAt.mdifferentiableAt (by simp))
    ((hφ v.proj).mdifferentiableAt (by simp))]

/-- **The split diagram of two stretched cylinders.** -/
theorem exists_isSplit_of_cylinders {K L : Bool → SphereLink}
    {h : Bool → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hh : ∀ b (q : S3),
      (h b q : E4) = ‖(q : E4) - splitCentre b‖⁻¹ • ((q : E4) - splitCentre b))
    (hL : ∀ b, (K b).IsMappedTo (h b) (L b))
    (hemi : ∀ b, ∀ p ∈ (L b).carrier, InSplitHemisphere b p)
    (D : ∀ b, Diagram (fun _ : Unit => L b) (L b))
    (hball : ∀ b, ∀ q ∈ closedBall (0 : E4) 1, ((D b).ball ()).toFun q = (1 / 2 : ℝ) • q)
    (hcar : ∀ b, (D b).surface.carrier = (L b).cone (1 / 2)) {M : SphereLink}
    (htan : M.tangents = (K true).tangents ∪ (K false).tangents)
    (hfra : M.framing = (K true).framing ∪ (K false).framing) :
    ∃ E : Diagram L M, E.IsSplit := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hc : ∀ b, ‖splitCentre b‖ ≤ 1 / 2 := fun b => (norm_splitCentre b).le
  have hc1 : ∀ b, ‖splitCentre b‖ < 1 := fun b => norm_lt_one_of_le_half (hc b)
  let f : Bool → E4 → E4 := fun b => stretchFrom (splitCentre b)
  let U : Set E4 := {x | 9 / 20 < ‖x‖}
  -- the stretch undoes the change of centre
  have hq : ∀ b (q : S3), f b (h b q : E4) = (q : E4) := fun b q => by
    have hne : (q : E4) - splitCentre b ≠ 0 := fun e => by
      have := hc b
      rw [← sub_eq_zero.1 e, norm_eq_of_mem_sphere] at this
      linarith
    have hR := eq_reach (hc1 b) (norm_eq_of_mem_sphere (h b q)) (norm_pos_iff.2 hne)
      (by rw [hh, smul_inv_smul₀ (norm_ne_zero_iff.2 hne), add_sub_cancel, norm_eq_of_mem_sphere])
    show stretchFrom _ _ = _
    rw [stretchFrom_of_norm_eq_one _ (norm_eq_of_mem_sphere (h b q)), ← hR, hh,
      smul_inv_smul₀ (norm_ne_zero_iff.2 hne), add_sub_cancel]
  have hcone : ∀ b, (D b).surface.carrier ⊆ U := fun b x hx => by
    rw [hcar] at hx
    obtain ⟨p, -, t, ht, rfl⟩ := hx
    show 9 / 20 < ‖t • (p : E4)‖
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith [ht.1])]
    linarith [ht.1]
  have hS : ∀ b, ∃ S : Surface (𝓡 4) E4, S.carrier = f b '' (D b).surface.carrier ∧
      S.boundary = f b '' (D b).surface.boundary ∧
      S.frames = Prod.map (tangentMap (𝓡 4) (𝓡 4) (f b)) (tangentMap (𝓡 4) (𝓡 4) (f b)) ''
        (D b).surface.frames ∧
      S.normal = tangentMap (𝓡 4) (𝓡 4) (f b) '' (D b).surface.normal := by
    intro b
    have hsm : ∀ x ∈ U, ContMDiffAt (𝓡 4) (𝓡 4) ∞ (f b) x := fun x hx =>
      (contDiffAt_stretchFrom (hc1 b)
        (norm_pos_iff.1 (show (0 : ℝ) < ‖x‖ from lt_trans (by norm_num) hx))).contMDiffAt
    have hu : UniqueMDiffOn (𝓡 4) U := isOpen_stretchDomain.uniqueMDiffOn
    have hw : ∀ x : TangentBundle (𝓡 4) E4, x.proj ∈ U →
        tangentMapWithin (𝓡 4) (𝓡 4) (f b) U x = tangentMap (𝓡 4) (𝓡 4) (f b) x := fun x hx =>
      tangentMapWithin_eq_tangentMap (hu _ hx) ((hsm _ hx).mdifferentiableAt (by simp))
    obtain ⟨S, h1, h2, h3, h4⟩ := (D b).surface.exists_image (f := f b) hu (hcone b)
      (fun x hx => (hsm x hx).contMDiffWithinAt) ((injOn_stretchFrom (hc b)).mono (hcone b))
      fun x hx => by
        rw [mfderivWithin_eq_mfderiv (hu _ (hcone b hx))
          ((hsm _ (hcone b hx)).mdifferentiableAt (by simp))]
        exact injective_mfderiv_stretchFrom (hc b) (hcone b hx)
    refine ⟨S, h1, h2, h3.trans (image_congr fun w hw' => ?_), h4.trans (image_congr fun w hw' => ?_)⟩
    · have hm := (D b).surface.proj_mem_carrier_of_mem_frames hw'
      exact Prod.ext (hw _ (hcone b hm.1)) (hw _ (hcone b hm.2))
    · exact hw _ (hcone b ((D b).surface.proj_mem_carrier_of_mem_normal hw'))
  choose S hSc hSb hSf hSn using hS
  -- the carriers are the rays
  have hray : ∀ b, (S b).carrier = {x | ∃ p ∈ (L b).carrier, x ∈ splitRay b p} := fun b => by
    rw [hSc, hcar]
    ext x
    constructor
    · rintro ⟨_, ⟨p, hp, t, ht, rfl⟩, rfl⟩
      have hn := norm_eq_of_mem_sphere p
      have hR := half_le_reach (hc b) hn
      have e : f b (t • (p : E4)) = splitCentre b +
          (1 / 4 + (2 * t - 1) * (reach (splitCentre b) p - 1 / 4)) • (p : E4) :=
        stretchFrom_smul _ (by linarith [ht.1]) hn
      rw [e]
      refine ⟨p, hp, norm_add_smul_le (hc1 b) hn ?_ ?_, _, ?_, rfl⟩ <;>
        nlinarith [ht.1, ht.2]
    · rintro ⟨p, hp, hx, s, hs, rfl⟩
      have hn := norm_eq_of_mem_sphere p
      have hR := half_le_reach (hc b) hn
      have hsR := le_reach (hc1 b) hn hx
      set d := reach (splitCentre b) (p : E4) - 1 / 4 with hd
      refine ⟨((1 + (s - 1 / 4) / d) / 2) • (p : E4), ⟨p, hp, _, ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · have : 0 ≤ (s - 1 / 4) / d := div_nonneg (by linarith) (by linarith)
        linarith
      · have : (s - 1 / 4) / d ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        linarith
      · show stretchFrom _ _ = _
        have hd0 : 0 < d := by linarith
        have : 0 ≤ (s - 1 / 4) / d := div_nonneg (by linarith) hd0.le
        rw [stretchFrom_smul _ (by linarith) hn, ← hd]
        congr 2
        field_simp
        ring
  have hside : ∀ b, ∀ x ∈ (S b).carrier, InSplitHemisphere b x := fun b x hx => by
    rw [hray] at hx
    obtain ⟨p, hp, hx⟩ := hx
    exact inSplitHemisphere_of_mem_splitRay (hemi b p hp) hx
  obtain ⟨T, hTc, hTb, hTf, hTn⟩ := Surface.exists_union (S true) (S false)
    (disjoint_left.2 fun x h1 h2 =>
      Bool.noConfusion (eq_of_inSplitHemisphere (hside _ x h1) (hside _ x h2)))
  have hmemT : ∀ x, x ∈ T.carrier ↔ ∃ b, ∃ p ∈ (L b).carrier, x ∈ splitRay b p := fun x => by
    rw [hTc, mem_union, hray, hray, Bool.exists_bool]
    exact or_comm
  have hsubf : ∀ b, (S b).frames ⊆ T.frames ∧ (S b).normal ⊆ T.normal := fun b => by
    rw [hTf, hTn]
    cases b
    exacts [⟨subset_union_right, subset_union_right⟩, ⟨subset_union_left, subset_union_left⟩]
  let B : Bool → Ball (Manifold.Orientation.euclidean 4) := fun b =>
    Ball.affine (splitCentre b) (1 / 4) (by norm_num)
  have hBi : ∀ b, ∀ x ∈ (B b).image, InSplitHemisphere b x := by
    rintro b _ ⟨q, hq, rfl⟩
    exact inSplitHemisphere_of_mem_ball (mem_closedBall_zero_iff.1 hq)
  -- the cylinders near their two ends
  have hhalf : ∀ b (q : S3), f b ((1 / 2 : ℝ) • (q : E4)) = (B b).sphereMap q := fun b q =>
    stretchFrom_half_smul _ (norm_eq_of_mem_sphere q)
  have hφ : ContMDiff (𝓡 3) (𝓡 4) ∞ fun q : S3 => (1 / 2 : ℝ) • (q : E4) :=
    (contDiff_const_smul (1 / 2 : ℝ)).contMDiff.comp (contMDiff_coe_sphere (m := ∞))
  have hφ0 : ∀ q : S3, (1 / 2 : ℝ) • (q : E4) ≠ 0 := fun q =>
    smul_ne_zero (by norm_num) (ne_zero_of_mem_unit_sphere q)
  have hinner : ∀ b (v : TangentBundle (𝓡 3) S3),
      tangentMap (𝓡 4) (𝓡 4) (f b)
          (tangentMap (𝓡 3) (𝓡 4) (fun q : S3 => (1 / 2 : ℝ) • (q : E4)) v) =
        tangentMap (𝓡 3) (𝓡 4) (B b).sphereMap v := fun b v =>
    tangentMap_stretchFrom_comp (hc1 b) hφ hφ0 (funext (hhalf b)) v
  have houter : ∀ b (w : TangentBundle (𝓡 3) S3),
      tangentMap (𝓡 4) (𝓡 4) (f b) (tangentMap (𝓡 3) (𝓡 4) (fun q : S3 => (q : E4))
          (tangentMap (𝓡 3) (𝓡 3) (h b) w)) =
        tangentMap (𝓡 3) (𝓡 4) Ball.standard.sphereMap w := fun b w => by
    have e := tangentMap_comp_at (I' := 𝓡 3) (I'' := 𝓡 4) (g := fun q : S3 => (q : E4))
      (f := h b) w
      ((contMDiff_coe_sphere (m := ∞) (n := 3) _).mdifferentiableAt (by simp))
      ((h b).mdifferentiable (by simp) _)
    rw [← e]
    exact tangentMap_stretchFrom_comp (hc1 b) ((contMDiff_coe_sphere (m := ∞)).comp (h b).contMDiff)
      (fun q => ne_zero_of_mem_unit_sphere (h b q)) (funext (hq b)) w
  have hsphere : ∀ b, ((D b).ball ()).sphereMap = fun q : S3 => (1 / 2 : ℝ) • (q : E4) := fun b =>
    funext fun q => hball b q (sphere_subset_closedBall q.2)
  have hframe : ∀ b, ∀ v ∈ (L b).tangents, ∀ t ∈ Icc (1 / 2 : ℝ) 1,
      ((⟨t • (v.proj : E4), (v.proj : E4)⟩ : TangentBundle (𝓡 4) E4),
        (⟨t • (v.proj : E4), t • sphereVec v⟩ : TangentBundle (𝓡 4) E4)) ∈
          (D b).surface.frames := fun b v hv t ht => by
    refine (((D b).frames_inter_of_carrier_inter (by norm_num) (by norm_num) ?_).symm.subset
      ⟨v, hv, t, ht, 1, 0, 0, t, by linarith [ht.1], by simp⟩).1
    rw [hcar]
    refine inter_eq_left.2 fun x hx => ?_
    obtain ⟨p, -, s, hs, rfl⟩ := hx
    show (1 / 2 : ℝ) ≤ ‖s • (p : E4)‖
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith [hs.1])]
    exact hs.1
  -- the two crossings
  have hcross : ∀ b, ∀ v ∈ (L b).tangents, ∃ a : E4, 0 < ⟪a, (v.proj : E4)⟫ ∧
      ((⟨(B b).toFun v.proj, mfderiv (𝓡 4) (𝓡 4) (B b).toFun v.proj a⟩ :
        TangentBundle (𝓡 4) E4), tangentMap (𝓡 3) (𝓡 4) (B b).sphereMap v) ∈ T.frames := by
    intro b v hv
    have hn := norm_eq_of_mem_sphere v.proj
    set d := reach (splitCentre b) (v.proj : E4) - 1 / 4
    have hd : 0 < d := sub_pos.2 (lt_of_lt_of_le (by norm_num) (half_le_reach (hc b) hn))
    refine ⟨(8 * d) • (v.proj : E4), ?_, (hsubf b).1 ((hSf b).symm.subset
      ⟨_, hframe b v hv (1 / 2) ⟨le_rfl, by norm_num⟩, Prod.ext ?_ ?_⟩)⟩
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
      linarith
    · refine (tangentMap_stretchFrom_radial (hc1 b) (by norm_num) hn).trans
        (TotalSpace.ext (stretchFrom_half_smul _ hn) (heq_of_eq ?_))
      have hder : HasFDerivAt (fun x : E4 => splitCentre b + (1 / 4 : ℝ) • x)
          ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ E4) (v.proj : E4) :=
        ((hasFDerivAt_id (𝕜 := ℝ) (v.proj : E4)).const_smul (1 / 4 : ℝ)).const_add _
      refine Eq.trans ?_ (DFunLike.congr_fun hder.hasMFDerivAt.mfderiv
        ((8 * d) • (v.proj : E4))).symm
      show (2 * d) • (v.proj : E4) = (1 / 4 : ℝ) • (8 * d) • (v.proj : E4)
      rw [smul_smul]
      ring_nf
    · show tangentMap (𝓡 4) (𝓡 4) (f b) _ = _
      refine Eq.trans (congrArg _ ?_) (hinner b v)
      rw [show (fun q : S3 => (1 / 2 : ℝ) • (q : E4)) =
          (fun x : E4 => (1 / 2 : ℝ) • x) ∘ fun q : S3 => (q : E4) from rfl,
        tangentMap_comp_at (g := fun x : E4 => (1 / 2 : ℝ) • x)
        (f := fun q : S3 => (q : E4)) v
        ((contDiff_const_smul (1 / 2 : ℝ)).contMDiff.mdifferentiableAt (n := ∞) (by simp))
        ((contMDiff_coe_sphere (m := ∞) v.proj).mdifferentiableAt (by simp)),
        tangentMap_smul_apply]
      rfl
  have hcross1 : ∀ b, ∀ v ∈ (K b).tangents, ∃ a : E4, 0 < ⟪a, (v.proj : E4)⟫ ∧
      ((⟨Ball.standard.toFun v.proj,
          mfderiv (𝓡 4) (𝓡 4) Ball.standard.toFun v.proj a⟩ : TangentBundle (𝓡 4) E4),
        tangentMap (𝓡 3) (𝓡 4) Ball.standard.sphereMap v) ∈ T.frames := by
    intro b v hv
    let u := tangentMap (𝓡 3) (𝓡 3) (h b) v
    have hu : u ∈ (L b).tangents := (hL b).1 ▸ mem_image_of_mem _ hv
    have hn := norm_eq_of_mem_sphere (h b v.proj)
    set d := reach (splitCentre b) (h b v.proj : E4) - 1 / 4
    have hd : 0 < d := sub_pos.2 (lt_of_lt_of_le (by norm_num) (half_le_reach (hc b) hn))
    refine ⟨(2 * d) • (h b v.proj : E4), ?_, (hsubf b).1 ((hSf b).symm.subset
      ⟨_, hframe b u hu 1 ⟨by norm_num, le_rfl⟩, Prod.ext ?_ ?_⟩)⟩
    · rw [real_inner_smul_left, ← hq b v.proj]
      refine mul_pos (by linarith) ?_
      show 0 < ⟪_, stretchFrom _ _⟫
      rw [stretchFrom_of_norm_eq_one _ hn]
      exact inner_add_reach_smul_pos (hc1 b) hn
    · refine (tangentMap_stretchFrom_radial (hc1 b) one_pos hn).trans
        (TotalSpace.ext ?_ (heq_of_eq ?_))
      · show f b ((1 : ℝ) • (h b v.proj : E4)) = (v.proj : E4)
        rw [one_smul]
        exact hq b v.proj
      · show (2 * d) • (h b v.proj : E4) =
          mfderiv (𝓡 4) (𝓡 4) (id : E4 → E4) (v.proj : E4) ((2 * d) • (h b v.proj : E4))
        rw [mfderiv_id]
        rfl
    · show tangentMap (𝓡 4) (𝓡 4) (f b) _ = _
      refine Eq.trans (congrArg _ ?_) (houter b v)
      exact TotalSpace.ext (one_smul ℝ _) (heq_of_eq (one_smul ℝ _))
  have hMcar : M.carrier = (K true).carrier ∪ (K false).carrier := by
    show TotalSpace.proj '' M.tangents = _
    rw [htan, image_union]
    rfl
  let E : Diagram L M :=
    { ball := B
      surface := T
      disjoint' := fun a b hab => disjoint_left.2 fun x h1 h2 =>
        hab (eq_of_inSplitHemisphere (hBi a x h1) (hBi b x h2))
      inter_image' := fun i => by
        refine Subset.antisymm (fun x hx => ?_) ?_
        · obtain ⟨hxT, q, hq', rfl⟩ := hx
          obtain ⟨b, p, hp, hpx⟩ := (hmemT _).1 hxT
          obtain rfl := eq_of_inSplitHemisphere (inSplitHemisphere_of_mem_splitRay (hemi b p hp) hpx)
            (hBi i _ (mem_image_of_mem _ hq'))
          obtain ⟨-, t, ht, e⟩ := hpx
          have e' : (1 / 4 : ℝ) • q = t • (p : E4) := add_left_cancel e
          have ht' : t = 1 / 4 := by
            have := congrArg norm e'
            rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, mul_one,
              Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num),
              Real.norm_of_nonneg (show (0 : ℝ) ≤ t by linarith)] at this
            linarith [mem_closedBall_zero_iff.1 hq']
          refine ⟨p, hp, ?_⟩
          show splitCentre b + (1 / 4 : ℝ) • (p : E4) = splitCentre b + (1 / 4 : ℝ) • q
          rw [e', ht']
        · rintro _ ⟨p, hp, rfl⟩
          exact ⟨(hmemT _).2 ⟨i, p, hp, (norm_add_smul_le (hc1 i) (norm_eq_of_mem_sphere p)
              (by norm_num) (by linarith [half_le_reach (hc i) (norm_eq_of_mem_sphere p)]) :
              ‖splitCentre i + (1 / 4 : ℝ) • (p : E4)‖ ≤ 1), 1 / 4, le_rfl, rfl⟩,
            mem_image_of_mem _ (sphere_subset_closedBall p.2)⟩
      crosses' := fun i => ⟨?inner, hcross i, ?ifra⟩
      image_subset' := fun i => by
        rintro _ ⟨q, hq', rfl⟩
        rw [mem_ball_zero_iff]
        refine lt_of_le_of_lt (norm_add_le _ _) ?_
        rw [norm_smul, norm_splitCentre, Real.norm_of_nonneg (by norm_num)]
        linarith [mem_closedBall_zero_iff.1 hq']
      carrier_subset' := fun x hx => by
        obtain ⟨b, p, -, hpx⟩ := (hmemT x).1 hx
        exact mem_closedBall_zero_iff.2 hpx.1
      crosses_standard' := ⟨?outer, fun v hv => ?otan, ?ofra⟩
      boundary_eq' := ?bd }
  case inner =>
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx, q, rfl⟩
      obtain ⟨b, p, hp, hpx⟩ := (hmemT _).1 hx
      obtain rfl := eq_of_inSplitHemisphere (inSplitHemisphere_of_mem_splitRay (hemi b p hp) hpx)
        (hBi i _ (mem_image_of_mem _ (sphere_subset_closedBall q.2)))
      obtain ⟨-, t, ht, e⟩ := hpx
      have e' : (1 / 4 : ℝ) • (q : E4) = t • (p : E4) := add_left_cancel e
      have ht' : t = 1 / 4 := by
        have := congrArg norm e'
        rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
          Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num),
              Real.norm_of_nonneg (show (0 : ℝ) ≤ t by linarith)] at this
        exact this.symm
      refine ⟨p, hp, ?_⟩
      show splitCentre b + (1 / 4 : ℝ) • (p : E4) = splitCentre b + (1 / 4 : ℝ) • (q : E4)
      rw [e', ht']
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(hmemT _).2 ⟨i, p, hp, (norm_add_smul_le (hc1 i) (norm_eq_of_mem_sphere p)
        (by norm_num) (by linarith [half_le_reach (hc i) (norm_eq_of_mem_sphere p)]) :
        ‖splitCentre i + (1 / 4 : ℝ) • (p : E4)‖ ≤ 1), 1 / 4, le_rfl, rfl⟩, mem_range_self p⟩
  case ifra =>
    rintro _ ⟨w, hw, rfl⟩
    refine (hsubf i).2 ((hSn i).symm.subset ⟨_, ((D i).crosses' ()).2.2 ⟨w, hw, rfl⟩, ?_⟩)
    rw [hsphere]
    exact hinner i w
  case outer =>
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx, q, rfl⟩
      obtain ⟨b, p, hp, hpx, t, ht, e⟩ := (hmemT _).1 hx
      have e1 : (Ball.standard.sphereMap q : E4) = (q : E4) := rfl
      rw [e1] at e ⊢
      have hn := norm_eq_of_mem_sphere p
      have htR : t = reach (splitCentre b) p :=
        eq_reach (hc1 b) hn (by linarith) (by rw [← e, norm_eq_of_mem_sphere])
      rw [OrientedFramedLink.carrier_eq_image (hL b)] at hp
      obtain ⟨q', hq', rfl⟩ := hp
      refine ⟨q', ?_, ?_⟩
      · rw [hMcar]
        cases b
        exacts [Or.inr hq', Or.inl hq']
      · show (q' : E4) = (q : E4)
        rw [e, htR, ← stretchFrom_of_norm_eq_one _ hn]
        exact (hq b q').symm
    · rintro _ ⟨q, hq', rfl⟩
      rw [hMcar] at hq'
      refine ⟨?_, mem_range_self q⟩
      obtain ⟨b, hb⟩ : ∃ b, q ∈ (K b).carrier := by
        rcases hq' with hh' | hh'
        exacts [⟨true, hh'⟩, ⟨false, hh'⟩]
      have hp : h b q ∈ (L b).carrier :=
        OrientedFramedLink.carrier_eq_image (hL b) ▸ mem_image_of_mem _ hb
      have hn := norm_eq_of_mem_sphere (h b q)
      refine (hmemT _).2 ⟨b, h b q, hp, (norm_eq_of_mem_sphere q).le,
        reach (splitCentre b) (h b q : E4), by linarith [half_le_reach (hc b) hn], ?_⟩
      rw [← stretchFrom_of_norm_eq_one _ hn]
      exact (hq b q).symm
  case otan =>
    rw [htan] at hv
    rcases hv with hv | hv
    exacts [hcross1 true v hv, hcross1 false v hv]
  case ofra =>
    rintro _ ⟨w, hw, rfl⟩
    rw [hfra] at hw
    obtain ⟨b, hb⟩ : ∃ b, w ∈ (K b).framing := by
      rcases hw with hh' | hh'
      exacts [⟨true, hh'⟩, ⟨false, hh'⟩]
    refine (hsubf b).2 ((hSn b).symm.subset ⟨_, (D b).crosses_standard'.2.2
      ⟨_, (hL b).2 ▸ mem_image_of_mem _ hb, rfl⟩, houter b w⟩)
  case bd =>
    have e : ∀ b, (S b).boundary = Ball.standard.sphereMap '' (K b).carrier ∪
        (B b).sphereMap '' (L b).carrier := fun b => by
      rw [hSb, (D b).boundary_eq', image_union]
      refine congrArg₂ (· ∪ ·) ?_ ?_
      · rw [image_image, OrientedFramedLink.carrier_eq_image (hL b), image_image]
        exact image_congr fun q _ => hq b q
      · rw [image_iUnion]
        show (⋃ _ : Unit, f b '' (((D b).ball ()).sphereMap '' (L b).carrier)) = _
        rw [iUnion_const]
        rw [image_image, hsphere]
        exact image_congr fun q _ => hhalf b q
    rw [hTb, e, e, hMcar, image_union]
    ext x
    simp only [mem_union, mem_iUnion, Bool.exists_bool]
    tauto
  refine ⟨E, fun b p _ => rfl, hemi, Set.ext hmemT⟩

end Lasagna

end
