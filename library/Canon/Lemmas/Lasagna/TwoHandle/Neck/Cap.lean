/-
The split ball on the side of the tip, reparametrised in a filling.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Patch
import Canon.Lemmas.Lasagna.TwoHandle.Neck.CapBall
import Canon.Lemmas.Lasagna.TwoHandle.Neck.SplitNeck
import Canon.Lemmas.Lasagna.UnitBall.BallCongr
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# The tip with its cap

In a filling with a split neck the ball on the side of the tip may be parametrised so that its
flat disc continues the tip; its link is then the round unknot.

## Main definitions and results

* `Lasagna.FoldModel.cappedLinks`, `Lasagna.FoldModel.cappedEquiv`,
  `Lasagna.FoldModel.cappedChange`: the links, the numbering and the changes of spheres.
* `Lasagna.FoldModel.IsSplitNeck.exists_capped`: the filling.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Module

noncomputable section

namespace Lasagna.FoldModel

local instance : Fact (finrank ℝ Space = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W} {ι : Type} [Finite ι]
  {Ls : ι → SphereLink}

/-- The links of a split neck with the cap: the round unknot, the link of the other side, the
others. -/
abbrev cappedLinks (Ls : ι → SphereLink) : Option (Unit ⊕ ι) → SphereLink :=
  fun i => i.elim roundUnknot (Sum.elim (fun _ => sideLink false) Ls)

/-- The numbering of the balls. -/
def cappedEquiv : Option (Unit ⊕ ι) ≃ Bool ⊕ ι where
  toFun i := i.elim (.inl true) (Sum.elim (fun _ => .inl false) .inr)
  invFun := Sum.elim (fun b => if b then none else some (.inl ())) fun j => some (.inr j)
  left_inv i := by rcases i with _ | _ | j <;> simp
  right_inv i := by rcases i with (_ | _) | j <;> simp

/-- The changes of the spheres. -/
def cappedChange : Option (Unit ⊕ ι) →
    (sphere (0 : Space) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : Space) 1) :=
  fun i => i.elim capSphere fun _ => Diffeomorph.refl _ _ ∞

/-- An outward vector of the split ball is one of the capped one. -/
private theorem IsSplitNeck.exists_outward {q : Space → W} {U : Set Space}
    {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (Sum.elim sideLink Ls)}
    (h : IsSplitNeck q U F) (p : sphere (0 : Space) 1) {a : Space}
    (ha : 0 < inner ℝ a (capSphere p : Space)) :
    ∃ a' : Space, 0 < inner ℝ a' (p : Space) ∧
      tangentMap (𝓡 4) (𝓡∂ 4) (q ∘ capBall.toFun) ⟨(p : Space), a'⟩ =
        tangentMap (𝓡 4) (𝓡∂ 4) (F.ball (.inl true)).toFun ⟨(capSphere p : Space), a⟩ := by
  have hp : ‖(p : Space)‖ < 103 / 100 := by rw [norm_eq_of_mem_sphere p]; norm_num
  have hbij : Function.Bijective (fderiv ℝ capMap p) :=
    (LinearMap.equivOfDetNeZero (fderiv ℝ capMap p : Space →ₗ[ℝ] Space)
      (det_fderiv_capMap_pos hp).ne').bijective
  obtain ⟨a', ha'⟩ := hbij.2 ((1 / 4 : ℝ) • a)
  refine ⟨a', inner_fderiv_capMap_pos p ?_, ?_⟩
  · rw [ha', smul_smul]
    norm_num
    exact ha
  have hg : (capSphere p : Space) ∈ closedBall (0 : Space) 1 :=
    sphere_subset_closedBall (capSphere p).2
  have hU' : splitCentre true + (1 / 4 : ℝ) • (capSphere p : Space) ∈ U :=
    h.closedBall_subset (mem_closedBall_zero_iff.2 (by
      have h1 := norm_add_le (splitCentre true) ((1 / 4 : ℝ) • (capSphere p : Space))
      have h2 : ‖splitCentre true‖ = 1 / 2 := by simp [splitCentre]
      rw [norm_smul, norm_eq_of_mem_sphere, h2] at h1
      norm_num at h1
      linarith))
  have hcp : capBall.toFun p = splitCentre true + (1 / 4 : ℝ) • (capSphere p : Space) :=
    sphereMap_capBall p
  have hqd : MDifferentiableAt (𝓡 4) (𝓡∂ 4) q
      (splitCentre true + (1 / 4 : ℝ) • (capSphere p : Space)) :=
    (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hU')).mdifferentiableAt (by simp)
  have hA : HasFDerivAt (fun z : Space => splitCentre true + (1 / 4 : ℝ) • z)
      ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ Space) (capSphere p : Space) :=
    ((hasFDerivAt_id _).const_smul (1 / 4 : ℝ)).const_add _
  rw [tangentMap_eq_of_eqOn_closedBall (f := (F.ball (.inl true)).toFun)
    (g := q ∘ fun z : Space => splitCentre true + (1 / 4 : ℝ) • z)
    (v := (⟨(capSphere p : Space), a⟩ : TangentBundle (𝓡 4) Space))
    (fun z hz => h.ball_eq true z hz) hg ((F.ball (.inl true)).mdifferentiableAt_toFun hg)
    (hqd.comp (capSphere p : Space) (f := fun z : Space => splitCentre true + (1 / 4 : ℝ) • z)
      hA.differentiableAt.mdifferentiableAt)]
  rw [tangentMap_comp_at (⟨(p : Space), a'⟩ : TangentBundle (𝓡 4) Space)
      (hcp.symm ▸ hqd : MDifferentiableAt (𝓡 4) (𝓡∂ 4) q (capBall.toFun p))
      ((contDiffAt_capMap hp).differentiableAt (by simp)).mdifferentiableAt,
    tangentMap_comp_at (⟨(capSphere p : Space), a⟩ : TangentBundle (𝓡 4) Space) hqd
      hA.differentiableAt.mdifferentiableAt]
  congr 1
  simp only [tangentMap, mfderiv_eq_fderiv]
  refine Bundle.TotalSpace.ext hcp (heq_of_eq ?_)
  show fderiv ℝ capMap p a' = fderiv ℝ _ (capSphere p : Space) a
  rw [ha', hA.fderiv]
  rfl

/-- The capped ball in the filling. -/
private theorem IsSplitNeck.exists_ball {q : Space → W} {U : Set Space}
    {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (Sum.elim sideLink Ls)}
    (h : IsSplitNeck q U F) :
    ∃ b : Ball o, b.toFun = q ∘ capBall.toFun ∧ b.image = (F.ball (.inl true)).image ∧
      (∀ p, b.sphereMap p = (F.ball (.inl true)).sphereMap (capSphere p)) ∧
      b.sphereMap '' roundUnknot.carrier =
        (F.ball (.inl true)).sphereMap '' (sideLink true).carrier ∧
      F.surface.Crosses b roundUnknot := by
  have hcU : closedBall (splitCentre true) (1 / 4) ⊆ U := fun x hx =>
    h.closedBall_subset (mem_closedBall_zero_iff.2 (by
      have hs : ‖splitCentre true‖ = 1 / 2 := by simp [splitCentre]
      have := norm_le_norm_add_norm_sub' x (splitCentre true)
      linarith [mem_closedBall_iff_norm.1 hx]))
  have hmem : ∀ p ∈ closedBall (0 : Space) 1, capMap p ∈ U := fun p hp =>
    hcU (image_capBall ▸ mem_image_of_mem _ hp)
  have hqd : ∀ x ∈ U, MDifferentiableAt (𝓡 4) (𝓡∂ 4) q x := fun x hx =>
    (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hV : IsOpen (ball (0 : Space) (103 / 100) ∩ capMap ⁻¹' U) :=
    ContinuousOn.isOpen_inter_preimage
      (fun y hy => (contDiffAt_capMap (mem_ball_zero_iff.1 hy)).continuousAt.continuousWithinAt)
      isOpen_ball h.isOpen
  let b : Ball o :=
    { toFun := q ∘ capBall.toFun
      exists_open' := ⟨_, hV, fun p hp =>
        ⟨mem_closedBall_zero_iff.1 hp |>.trans_lt (by norm_num) |> mem_ball_zero_iff.2, hmem p hp⟩,
        h.contMDiffOn.comp
          (fun y hy => (contDiffAt_capMap (mem_ball_zero_iff.1 hy.1)).contMDiffAt.contMDiffWithinAt)
          fun y hy => hy.2,
        fun y hy y' hy' e => injOn_capMap hy.1 hy'.1 (h.injOn hy.2 hy'.2 e),
        fun y hy => (h.preservesAt _ hy.2).comp
          (Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2
            ((det_fderiv_capMap_pos (mem_ball_zero_iff.1 hy.1)).trans_eq
              (Manifold.Orientation.basisFun_det_apply_single
                (fderiv ℝ capMap y : Space →ₗ[ℝ] Space)).symm))
          (hqd _ hy.2)
          ((contDiffAt_capMap (mem_ball_zero_iff.1 hy.1)).differentiableAt
            (by simp)).mdifferentiableAt,
        fun y hy => h.isInteriorPoint _ hy.2⟩ }
  have hball : ∀ p ∈ closedBall (0 : Space) 1,
      (F.ball (.inl true)).toFun p = q (splitCentre true + (1 / 4 : ℝ) • p) := h.ball_eq true
  have himg : b.image = (F.ball (.inl true)).image := by
    have e : (fun p : Space => splitCentre true + (1 / 4 : ℝ) • p) '' closedBall 0 1 =
        capMap '' closedBall 0 1 := by
      refine Eq.trans ?_ image_capBall.symm
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        simpa [norm_smul] using hz
      · intro hx
        rw [mem_closedBall_iff_norm] at hx
        refine ⟨(4 : ℝ) • (x - splitCentre true), mem_closedBall_zero_iff.2 ?_, ?_⟩
        · rw [norm_smul]; norm_num; linarith
        · simp [smul_smul]
    show (q ∘ capMap) '' _ = _
    rw [image_comp, ← e, image_image]
    exact image_congr fun p hp => (hball p hp).symm
  have hsph : ∀ p, b.sphereMap p = (F.ball (.inl true)).sphereMap (capSphere p) := fun p => by
    show q (capBall.sphereMap p) = _
    rw [sphereMap_capBall]
    exact (hball _ (sphere_subset_closedBall (capSphere p).2)).symm
  have hfun : b.sphereMap = (F.ball (.inl true)).sphereMap ∘ capSphere := funext hsph
  have htan : ∀ v, tangentMap (𝓡 3) (𝓡∂ 4) b.sphereMap v =
      tangentMap (𝓡 3) (𝓡∂ 4) (F.ball (.inl true)).sphereMap
        (tangentMap (𝓡 3) (𝓡 3) capSphere v) := fun v => by
    rw [hfun]
    exact tangentMap_comp_at v ((F.ball (.inl true)).mdifferentiableAt_sphereMap _)
      (capSphere.mdifferentiable (by simp) _)
  obtain ⟨hL1, hL2⟩ := isMappedTo_capSphere
  have hcar : (fun p => capSphere p) '' roundUnknot.carrier = (sideLink true).carrier := by
    show _ '' (_ '' roundUnknot.tangents) = _ '' (sideLink true).tangents
    rw [← hL1, image_image, image_image]
    rfl
  have hcimg : b.sphereMap '' roundUnknot.carrier =
      (F.ball (.inl true)).sphereMap '' (sideLink true).carrier := by
    rw [hfun, image_comp, hcar]
  refine ⟨b, rfl, himg, hsph, hcimg, ?_⟩
  obtain ⟨c1, c2, c3⟩ := F.crosses' (.inl true)
  refine ⟨?_, fun v hv => ?_, ?_⟩
  · rw [hcimg, hfun, range_comp,
      show range (capSphere : sphere (0 : Space) 1 → sphere (0 : Space) 1) = univ from
        capSphere.surjective.range_eq, image_univ]
    exact c1
  · obtain ⟨a, ha, hfr⟩ := c2 (tangentMap (𝓡 3) (𝓡 3) capSphere v)
      (show _ ∈ (sideLink true).tangents from hL1 ▸ mem_image_of_mem _ hv)
    obtain ⟨a', ha', he⟩ := h.exists_outward v.proj (a := a) ha
    refine ⟨a', ha', ?_⟩
    rw [htan]
    convert hfr using 2
    exact he
  · rintro _ ⟨v, hv, rfl⟩
    rw [htan]
    exact c3 (mem_image_of_mem _
      (show _ ∈ (sideLink true).framing from hL2 ▸ mem_image_of_mem _ hv))

/-- **The tip capped**: the same filling with the ball of the tip parametrised so that its flat
disc completes the tip. -/
theorem IsSplitNeck.exists_capped {q : Space → W} {U : Set Space}
    {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (Sum.elim sideLink Ls)}
    (h : IsSplitNeck q U F) :
    ∃ F₁ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (cappedLinks Ls),
      F₁.surface = F.surface ∧ (F₁.ball none).toFun = q ∘ capBall.toFun ∧
      (∀ j, F₁.ball (some j) = F.ball (cappedEquiv (some j))) ∧
      IsCarriedTo (Diffeomorph.refl (𝓡∂ 4) W ∞) cappedEquiv cappedChange F₁.ball (cappedLinks Ls)
        F₁.surface F.ball (Sum.elim sideLink Ls) F.surface := by
  obtain ⟨b, hbf, himg, hsph, hcimg, hcr⟩ := h.exists_ball
  let balls : Option (Unit ⊕ ι) → Ball o := fun i => i.elim b fun j => F.ball (cappedEquiv (some j))
  have hballs : ∀ i, (balls i).image = (F.ball (cappedEquiv i)).image := by
    rintro (_ | j)
    · exact himg
    · rfl
  have hside : ∀ j, cappedLinks Ls (some j) = Sum.elim sideLink Ls (cappedEquiv (some j)) := by
    rintro (_ | _) <;> rfl
  have himgs : ∀ i, (balls i).sphereMap '' (cappedLinks Ls i).carrier =
      (F.ball (cappedEquiv i)).sphereMap '' (Sum.elim sideLink Ls (cappedEquiv i)).carrier := by
    rintro (_ | j)
    · exact hcimg
    · rw [hside j]; rfl
  let F₁ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (cappedLinks Ls) :=
    { ball := balls
      surface := F.surface
      disjoint' := fun i j hij => by
        show Disjoint (balls i).image (balls j).image
        rw [hballs, hballs]
        exact F.disjoint' (cappedEquiv.injective.ne hij)
      inter_image' := fun i => by
        rw [hballs, himgs]
        exact F.inter_image' (cappedEquiv i)
      crosses' := by
        rintro (_ | j)
        swap
        · rw [hside j]; exact F.crosses' (cappedEquiv (some j))
        exact hcr
      inter_boundary' := F.inter_boundary'
      crosses_boundary' := F.crosses_boundary'
      framing_boundary' := F.framing_boundary'
      boundary_eq' := by
        rw [F.boundary_eq']
        exact congrArg _ ((iUnion_congr himgs).trans (cappedEquiv.surjective.iUnion_comp fun i =>
          (F.ball i).sphereMap '' (Sum.elim sideLink Ls i).carrier)).symm }
  refine ⟨F₁, rfl, hbf, fun j => rfl, ?_, ?_, ?_, fun i => ?_, fun i p => ?_, fun i => ?_,
    fun i => ?_⟩
  · simp [F₁]
  · simp [F₁, tangentMap_id]
  · simp [F₁, tangentMap_id]
  · rw [Diffeomorph.coe_refl, image_id]; exact hballs i
  · rcases i with _ | j
    · exact hsph p
    · rfl
  · rcases i with _ | j
    · exact preserves_capSphere
    · exact Manifold.Orientation.preserves_diffeomorph_refl _
  · rcases i with _ | j
    · exact isMappedTo_capSphere
    · show (cappedLinks Ls (some j)).IsMappedTo _ _
      rw [hside j]
      simp [cappedChange, OrientedFramedLink.IsMappedTo, Diffeomorph.coe_refl, tangentMap_id]

end Lasagna.FoldModel

end
