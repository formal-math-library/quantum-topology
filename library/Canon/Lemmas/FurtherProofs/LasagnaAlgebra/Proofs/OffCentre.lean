/-
The two sides of a straight split diagram are carried from radial diagrams.
-/
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.StandardCarry
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.GlTwo.Reading.ShellSphere
import Canon.Lemmas.Lasagna.SphereSquare.Dots.SurfaceUnion
import Canon.Lemmas.Lasagna.SurfaceOrientation
import Canon.Lemmas.Lasagna.Twist.Base.SplitCentre
import Canon.Lemmas.Lasagna.UnitBall.ImageDiagram
import Canon.Lemmas.Lasagna.UnitBall.Radial
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.SidePush
import Canon.Models.LasagnaBall.Radial

/-!
# The sides of a straight split diagram

The surface of a straight split diagram on either side of the hyperplane `x₀ = 0` is, with the
inner ball of that side, a diagram from the link of that ball to itself; it is the image of a
radial diagram under a push to that side, so its standard value is the identity.

* `FurtherProofs.LasagnaAlgebra.exists_pushedDiagram`: the pushed radial diagram.
* `FurtherProofs.LasagnaAlgebra.exists_sideDiagram`: **the diagram of one side.**
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Metric Function Lasagna Lasagna.GlTwo FloerLinks
open scoped Pointwise

noncomputable section

namespace FurtherProofs.LasagnaAlgebra

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The three-sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

/-- On the closed ball the differential of a parametrisation is that of any map that agrees with
it there. -/
theorem mfderiv_toFun_eq (φ : Ball (Manifold.Orientation.euclidean 4)) {g : E4 → E4} {p : E4}
    (hp : p ∈ closedBall (0 : E4) 1) (hg : DifferentiableAt ℝ g p)
    (he : EqOn φ.toFun g (closedBall 0 1)) :
    mfderiv (𝓡 4) (𝓡 4) φ.toFun p = fderiv ℝ g p := by
  have hd : DifferentiableAt ℝ φ.toFun p :=
    mdifferentiableAt_iff_differentiableAt.1 (φ.mdifferentiableAt_toFun hp)
  have hu : UniqueDiffWithinAt ℝ (closedBall (0 : E4) 1) p :=
    uniqueDiffWithinAt_convex (convex_closedBall _ _)
      ⟨0, interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self one_pos)⟩
      (subset_closure hp)
  rw [mfderiv_eq_fderiv, ← fderivWithin_eq_fderiv hu hd, ← fderivWithin_eq_fderiv hu hg]
  exact fderivWithin_congr' he hp

/-- The differential of an affine parametrisation at a point of the sphere. -/
theorem mfderiv_toFun_affine (φ : Ball (Manifold.Orientation.euclidean 4)) {c : E4} {r : ℝ}
    (he : ∀ p ∈ closedBall (0 : E4) 1, φ.toFun p = c + r • p) (p : S3) (a : E4) :
    mfderiv (𝓡 4) (𝓡 4) φ.toFun (p : E4) a = r • a := by
  have hg : HasFDerivAt (fun q : E4 => c + r • q) (r • ContinuousLinearMap.id ℝ E4) (p : E4) :=
    ((hasFDerivAt_id (p : E4)).const_smul r).const_add c
  rw [mfderiv_toFun_eq φ (sphere_subset_closedBall p.2) hg.differentiableAt he, hg.fderiv]
  rfl

/-- A tangent vector of the sphere seen through an affine parametrisation. -/
theorem tangentMap_sphereMap_affine (φ : Ball (Manifold.Orientation.euclidean 4)) {c : E4} {r : ℝ}
    (he : ∀ p ∈ closedBall (0 : E4) 1, φ.toFun p = c + r • p) (v : TangentBundle (𝓡 3) S3) :
    (tangentMap (𝓡 3) (𝓡 4) φ.sphereMap v).2 = r • sphereVec v := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have e : tangentMap (𝓡 3) (𝓡 4) φ.sphereMap v =
      tangentMap (𝓡 4) (𝓡 4) φ.toFun (tangentMap (𝓡 3) (𝓡 4) (fun q : S3 => (q : E4)) v) :=
    tangentMap_comp_at v (φ.mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2))
      ((contMDiff_coe_sphere (m := ∞) v.proj).mdifferentiableAt (by simp))
  rw [e]
  exact mfderiv_toFun_affine φ he v.proj _

/-- The image of the open ball under an affine parametrisation. -/
theorem image_ball_affine (φ : Ball (Manifold.Orientation.euclidean 4)) {c : E4}
    (he : ∀ p ∈ closedBall (0 : E4) 1, φ.toFun p = c + (1 / 4 : ℝ) • p) :
    φ.toFun '' ball 0 1 = ball c (1 / 4) ∧ φ.image = closedBall c (1 / 4) := by
  refine ⟨?_, ?_⟩
  · rw [image_congr fun p hp => he p (ball_subset_closedBall hp),
      show (fun p : E4 => c + (1 / 4 : ℝ) • p) '' ball 0 1 = c +ᵥ (1 / 4 : ℝ) • ball (0 : E4) 1 by
        rw [← image_vadd, ← image_smul, image_image]; rfl,
      smul_unitBall (by norm_num : (1 / 4 : ℝ) ≠ 0), vadd_ball, vadd_eq_add, add_zero,
      Real.norm_of_nonneg (by norm_num)]
  · rw [Ball.image, image_congr he,
      show (fun p : E4 => c + (1 / 4 : ℝ) • p) '' closedBall 0 1 =
          c +ᵥ (1 / 4 : ℝ) • closedBall (0 : E4) 1 by
        rw [← image_vadd, ← image_smul, image_image]; rfl,
      smul_unitClosedBall_of_nonneg (by norm_num), vadd_closedBall, vadd_eq_add, add_zero]

/-- **A radial diagram pushed to one side**: its ball may be any one that is affine on the closed
ball, its surface is made of straight segments and the push carries the radial diagram to it. -/
theorem exists_pushedDiagram (K : SphereLink) {c : E4} (hc : ‖c‖ ≤ 1 / 2)
    (φ : Ball (Manifold.Orientation.euclidean 4))
    (hφ : ∀ p ∈ closedBall (0 : E4) 1, φ.toFun p = c + (1 / 4 : ℝ) • p) :
    ∃ (R D : Lasagna.Diagram (fun _ : Unit => K) K) (f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4),
      R.IsRadial ∧ D.ball () = φ ∧
      D.surface.carrier = {x | ∃ p ∈ K.carrier,
        x ∈ segment ℝ (c + (1 / 4 : ℝ) • (p : E4)) (p : E4)} ∧
      Carries f (Equiv.refl Unit) (fun _ => Diffeomorph.refl (𝓡 3) S3 ∞)
        (Diffeomorph.refl (𝓡 3) S3 ∞) R D := by
  obtain ⟨F, hF, h0, hfix, hcl, hout, hin, hdir⟩ := exists_sidePush hc
  obtain ⟨R, hR, hRb⟩ := Lasagna.Diagram.exists_isRadial K (r := (1 : ℝ) / 4) (by norm_num)
    (by norm_num)
  have hRb' : ∀ p ∈ closedBall (0 : E4) 1, (R.ball ()).toFun p = 0 + (1 / 4 : ℝ) • p :=
    fun p hp => by rw [zero_add, hRb p hp]
  have hd : ∀ t x, DifferentiableAt ℝ (F t) x := fun t x =>
    (contMDiff_iff_contDiff.1 (F t).contMDiff).differentiable (by simp) x
  have hiso : IsBallIsotopy fun t => ⇑(F t) :=
    ⟨hF, h0, fun t x hx => hfix t x (mem_sphere_zero_iff_norm.1 hx),
      fun t => ⟨fun x hx => mem_closedBall_zero_iff.2 ((hcl t x).2 (mem_closedBall_zero_iff.1 hx)),
        (F t).injective.injOn, fun y hy => ⟨(F t).symm y, mem_closedBall_zero_iff.2
          ((hcl t _).1 (by rw [(F t).apply_symm_apply]; exact mem_closedBall_zero_iff.1 hy)),
          (F t).apply_symm_apply y⟩⟩,
      fun t x _ => by
        have h := ((F t).mfderivToContinuousLinearEquiv (by simp) x).bijective
        rw [← mfderiv_eq_fderiv]
        exact h⟩
  obtain ⟨D', ⟨hb, hcar, hfr, -⟩, -⟩ := hiso.exists_image_diagram 1 R
  have hquarter : ∀ p : S3, F 1 ((1 / 4 : ℝ) • (p : E4)) = c + (1 / 4 : ℝ) • (p : E4) := fun p => by
    have hn : ‖(1 / 4 : ℝ) • (p : E4)‖ = 1 / 4 := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by norm_num)]
    rw [hout _ hn.ge, hn]
    module
  have hsph : ∀ p, (D'.ball ()).sphereMap p = φ.sphereMap p := fun p => by
    show (D'.ball ()).toFun p = φ.toFun p
    rw [hb () p (sphere_subset_closedBall p.2), hRb _ (sphere_subset_closedBall p.2),
      hφ _ (sphere_subset_closedBall p.2), hquarter]
  have hsph' : (D'.ball ()).sphereMap = φ.sphereMap := funext hsph
  have himg : F 1 '' (R.ball ()).toFun '' ball 0 1 = φ.toFun '' ball 0 1 := by
    rw [(image_ball_affine _ hRb').1, (image_ball_affine _ hφ).1]
    ext y
    rw [mem_ball, dist_eq_norm]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hin x).2 (mem_ball_zero_iff.1 hx)
    · intro hy
      exact ⟨(F 1).symm y, mem_ball_zero_iff.2 ((hin _).1 (by rwa [(F 1).apply_symm_apply])),
        (F 1).apply_symm_apply y⟩
  have himg' : φ.image = (D'.ball ()).image := by
    have e : ∀ ψ : Ball (Manifold.Orientation.euclidean 4),
        ψ.image = ψ.toFun '' ball 0 1 ∪ range ψ.sphereMap := fun ψ => by
      rw [Ball.image, ← ball_union_sphere, image_union]
      congr 1
      exact (range_comp ψ.toFun Subtype.val).trans (by rw [Subtype.range_coe]) |>.symm
    rw [e, e, hsph', ← himg, image_image]
    exact congrArg (· ∪ _) (image_congr fun p hp => (hb () p (ball_subset_closedBall hp)).symm)
  let D : Lasagna.Diagram (fun _ : Unit => K) K :=
    { ball := fun _ => φ
      surface := D'.surface
      disjoint' := fun i j h => absurd (Subsingleton.elim i j) h
      inter_image' := fun _ => by rw [himg', ← hsph']; exact D'.inter_image' ()
      crosses' := fun _ => by
        obtain ⟨h1, h2, h3⟩ := D'.crosses' ()
        refine ⟨by rw [← hsph']; exact h1, fun v hv => ?_, by rw [← hsph']; exact h3⟩
        obtain ⟨a, ha, hq⟩ := h2 v hv
        set p : S3 := v.proj
        set x : E4 := (1 / 4 : ℝ) • (p : E4)
        have hx : ‖x‖ = 1 / 4 := by
          rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by norm_num)]
        set w : E4 := fderiv ℝ (F 1) x ((1 / 4 : ℝ) • a)
        have hw : (mfderiv (𝓡 4) (𝓡 4) (D'.ball ()).toFun (p : E4) a : E4) = w := by
          have hg : HasFDerivAt (fun q : E4 => F 1 ((1 / 4 : ℝ) • q))
              ((fderiv ℝ (F 1) x).comp ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ E4)) (p : E4) :=
            (hd 1 x).hasFDerivAt.comp (p : E4) ((hasFDerivAt_id (p : E4)).const_smul (1 / 4 : ℝ))
          rw [mfderiv_toFun_eq _ (sphere_subset_closedBall p.2) hg.differentiableAt
            fun q hq => by rw [hb () q hq, hRb q hq], hg.fderiv]
          rfl
        have hpos : 0 < ⟪x, w⟫ := hdir x _ hx (by
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]
          positivity)
        refine ⟨(4 : ℝ) • w, ?_, ?_⟩
        · rw [real_inner_smul_left, real_inner_comm]
          rw [real_inner_smul_left] at hpos
          linarith
        · have e : (mfderiv (𝓡 4) (𝓡 4) φ.toFun (p : E4) ((4 : ℝ) • w) : E4) =
              mfderiv (𝓡 4) (𝓡 4) (D'.ball ()).toFun (p : E4) a := by
            rw [mfderiv_toFun_affine φ hφ, hw, smul_smul,
              show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_smul]
          convert hq using 2
          · exact Bundle.TotalSpace.ext (hsph v.proj).symm (heq_of_eq e)
          · rw [hsph']
      image_subset' := fun _ => by rw [himg']; exact D'.image_subset' ()
      carrier_subset' := D'.carrier_subset'
      crosses_standard' := D'.crosses_standard'
      boundary_eq' := by
        rw [D'.boundary_eq']
        exact congrArg (_ ∪ ·) (iUnion_congr fun u => by rw [← hsph']) }
  refine ⟨R, D, F 1, hR, rfl, ?_, ⟨hcar, hfr, fun x => det_fderiv_pos_of_motion hF h0 1 x,
    (hiso.bijOn 1).image_eq, fun _ => himg, fun _ p => ((hb () p
      (sphere_subset_closedBall p.2)).symm).trans (hsph p),
    fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, fun _ => by simp,
    fun p => hfix 1 _ (norm_eq_of_mem_sphere p),
    Manifold.Orientation.preserves_diffeomorph_refl _, by simp⟩⟩
  obtain ⟨r, hr0, -, hrb, hRc, -⟩ := hR
  obtain rfl : r = 1 / 4 := by
    have hm : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ closedBall (0 : E4) 1 := by simp
    have h := congrArg (fun v : E4 => v 0) ((hrb _ hm).symm.trans (hRb _ hm))
    simpa using h
  have key : ∀ (p : S3) (t : ℝ), t ∈ Icc (1 / 4 : ℝ) 1 → F 1 (t • (p : E4)) =
      (4 / 3 * (1 - t)) • (c + (1 / 4 : ℝ) • (p : E4)) + (4 / 3 * (t - 1 / 4)) • (p : E4) :=
    fun p t ht => by
      have hn : ‖t • (p : E4)‖ = t := by
        rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith [ht.1])]
      rw [hout _ (by linarith [ht.1]), hn]
      module
  show D'.surface.carrier = _
  rw [← hcar, hRc]
  ext y
  constructor
  · rintro ⟨_, ⟨p, hp, t, ht, rfl⟩, rfl⟩
    exact ⟨p, hp, 4 / 3 * (1 - t), 4 / 3 * (t - 1 / 4), by linarith [ht.2], by linarith [ht.1],
      by ring, (key p t ht).symm⟩
  · rintro ⟨p, hp, α, β, hα, hβ, hsum, rfl⟩
    refine ⟨(1 / 4 + 3 / 4 * β) • (p : E4), ⟨p, hp, _, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · linarith
    · linarith
    · rw [key p _ ⟨by linarith, by linarith⟩]
      congr 1 <;> congr 1 <;> linarith

variable {L : Bool → SphereLink} {T : SphereLink}

/-- **The diagram of one side** of a straight split diagram: it has the ball and the oriented
surface of that side and, for theories in which radial diagrams do, the identity as its value. -/
theorem exists_sideDiagram (E : Lasagna.Diagram L T)
    (hball : ∀ b, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (E.ball b).toFun p = splitCentre b + (1 / 4 : ℝ) • p)
    (hside : ∀ b, ∀ p ∈ (L b).carrier, InSplitHemisphere b p)
    (hcar : E.surface.carrier = {x | ∃ b, ∃ p ∈ (L b).carrier,
      x ∈ segment ℝ (splitCentre b + (1 / 4 : ℝ) • (p : EuclideanSpace ℝ (Fin 4)))
        (p : EuclideanSpace ℝ (Fin 4))}) (b : Bool) :
    ∃ D : Lasagna.Diagram (fun _ : Unit => L b) (L b), D.ball () = E.ball b ∧
      D.surface.carrier = {x ∈ E.surface.carrier | InSplitHemisphere b x} ∧
      D.surface.frames = {q ∈ E.surface.frames | InSplitHemisphere b q.1.proj} ∧
      ∀ {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A)
        (Bp : LasagnaMachine.BallProduct A),
        (∀ {K : SphereLink} (R : Lasagna.Diagram (fun _ : Unit => K) K), R.IsRadial →
          ∀ (h : ℤ) (x : B.space (mirrorRound K) h),
            LasagnaMachine.standardValue R B Bp (Fintype.sum_unique fun _ : Unit => h)
              (fun _ => x) = x) →
        ∀ (h : ℤ) (x : B.space (mirrorRound (L b)) h),
          LasagnaMachine.standardValue D B Bp (Fintype.sum_unique fun _ : Unit => h)
            (fun _ => x) = x := by
  choose R D f hR hDb hDc hf using fun i : Bool =>
    exists_pushedDiagram (L i) (norm_splitCentre i).le (E.ball i) (hball i)
  have hpos : ∀ i, ∀ x ∈ (D i).surface.carrier, InSplitHemisphere i x := fun i x hx => by
    rw [hDc] at hx
    obtain ⟨p, hp, hx⟩ := hx
    refine (convex_halfSpace_gt (innerₛₗ ℝ (splitCentre i)).isLinear 0).segment_subset ?_ ?_ hx
    · exact inSplitHemisphere_add_smul (hside i p hp) (by norm_num)
    · exact hside i p hp
  obtain ⟨U, hUc, -, hUf, -⟩ := Surface.exists_union (D true).surface (D false).surface
    (disjoint_left.2 fun x h1 h2 =>
      Bool.noConfusion (eq_of_inSplitHemisphere (hpos _ x h1) (hpos _ x h2)))
  have hmem : ∀ x, x ∈ U.carrier ↔ ∃ i, x ∈ (D i).surface.carrier := fun x => by
    rw [hUc, mem_union, Bool.exists_bool]
    exact or_comm
  have hEc : U.carrier = E.surface.carrier := Set.ext fun x => by
    rw [hmem, hcar]
    simp only [hDc, mem_ofPred_eq]
  have hU : U.frames = E.surface.frames := by
    refine Surface.frames_eq_of_side hEc fun x hx => ?_
    obtain ⟨i, hxi⟩ := (hmem x).1 hx
    rw [hDc] at hxi
    obtain ⟨p, hp, hxp⟩ := hxi
    obtain ⟨v, hv, rfl⟩ := id hp
    obtain ⟨a, ha, hq⟩ := ((D i).crosses' ()).2.1 v hv
    obtain ⟨a', ha', hq'⟩ := (E.crosses' i).2.1 v hv
    rw [hDb] at hq
    refine ⟨segment ℝ _ _, fun y hy => (hmem y).2 ⟨i, by rw [hDc]; exact ⟨v.proj, hp, hy⟩⟩,
      (convex_segment _ _).isPreconnected, hxp,
      (⟨(E.ball i).toFun (v.proj : E4), mfderiv (𝓡 4) (𝓡 4) (E.ball i).toFun (v.proj : E4) a⟩,
        tangentMap (𝓡 3) (𝓡 4) (E.ball i).sphereMap v), ?_, _, hq', rfl, ?_,
      innerₛₗ ℝ (v.proj : E4), ?_, ?_, ?_⟩
    · rw [hUf]
      cases i
      exacts [.inr hq, .inl hq]
    · show (E.ball i).toFun (v.proj : E4) ∈ _
      rw [hball i _ (sphere_subset_closedBall v.proj.2)]
      exact left_mem_segment ℝ _ _
    · show ⟪(v.proj : E4), (tangentMap (𝓡 3) (𝓡 4) (E.ball i).sphereMap v).2⟫ = 0
      rw [tangentMap_sphereMap_affine _ (hball i), real_inner_smul_right, inner_sphereVec,
        mul_zero]
    all_goals
      show 0 < ⟪(v.proj : E4), mfderiv (𝓡 4) (𝓡 4) (E.ball i).toFun (v.proj : E4) _⟫
      rw [mfderiv_toFun_affine _ (hball i), real_inner_smul_right, real_inner_comm]
      positivity
  refine ⟨D b, hDb b, ?_, ?_, fun {k} _ {A} B Bp hrad h x => ?_⟩
  · ext x
    rw [mem_sep_iff, ← hEc, hmem]
    exact ⟨fun hx => ⟨⟨b, hx⟩, hpos b x hx⟩,
      fun ⟨⟨i, hi⟩, hb⟩ => eq_of_inSplitHemisphere (hpos i x hi) hb ▸ hi⟩
  · ext q
    rw [mem_sep_iff, ← hU, hUf]
    have hs : ∀ i, q ∈ (D i).surface.frames → InSplitHemisphere i q.1.proj := fun i hq =>
      hpos i _ ((D i).surface.proj_mem_carrier_of_mem_frames hq).1
    constructor
    · intro hq
      refine ⟨?_, hs b hq⟩
      cases b
      exacts [.inr hq, .inl hq]
    · rintro ⟨hq | hq, hb⟩ <;> obtain rfl := eq_of_inSplitHemisphere (hs _ hq) hb <;> exact hq
  · have hr : RoundLink.IsImage (mirrorConj (Diffeomorph.refl (𝓡 3) S3 ∞))
        (mirrorRound (L b)) (mirrorRound (L b)) :=
      RoundLink.isImage_refl (fun y => by rw [mirrorConj_refl]; rfl) _
    have ht : B.transport (mirrorConj (Diffeomorph.refl (𝓡 3) S3 ∞))
        (preserves_mirrorConj (Manifold.Orientation.preserves_diffeomorph_refl _)) _ _ hr h x
          = x := by
      simp only [mirrorConj_refl]
      exact B.transport_refl' _ _ _ _ _
    have key := LasagnaMachine.standardValue_carries B Bp (hf b) (fun _ => hr) hr
      (h' := fun _ => h) (Fintype.sum_unique fun _ : Unit => h)
      (Fintype.sum_unique fun _ : Unit => h) (fun _ => x) (fun _ => x) fun _ => ht.symm
    rw [key, hrad (R b) (hR b) h x, ht]
    simp [koszulSign_refl]

end FurtherProofs.LasagnaAlgebra

end
