/-
Lifts to the infinite cyclic covering of the exterior of the thin tori.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.FundamentalGroup.SideCount
import Canon.Lemmas.Knot.AlexanderOne.OpenBall
import Canon.Lemmas.Knot.AlexanderOne.Proofs.CurveData
import Canon.Lemmas.Knot.AlexanderOne.Proofs.DiscAssembly
import Canon.Lemmas.Knot.AlexanderOne.Proofs.ExteriorData
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# Lifts to the covering of the exterior

The crossings of the trace of the pushed surface count the paths of the complement, and pulled
back to the exterior of the thin tori give a transport whose covering is simply connected with
deck group `ℤ`.  A map lifts by a potential; an integer function gives one when it is locally
constant off the trace and, near it, a constant less the side along the normal of the surface.

## Main definitions

* `Knot.AlexanderOne.CutData.toPushed`: the inclusion of the exterior.

## Main results

* `Knot.AlexanderOne.CutData.exists_exteriorTransport`: the transport and its covering.
* `Knot.AlexanderOne.CutData.exists_potential_width`: potentials from sides along the normal.
-/

open Set Metric Topology TopManifold Multiplicative
open scoped Manifold ContinuousMap
open TopManifold.Compression (Coords)
open Knot.AlexanderOne.Rim (IsRim exterior)
open VanKampen (IsSideTransport collarSide)

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace Knot.AlexanderOne.CutData

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (D : CutData K)
  {ρ : Fin D.genus → OpenPartialHomeomorph Coords (EuclideanSpace ℝ (Fin 4))}

/-- The trace of the pushed surface. -/
def surfaceTrace : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  pushTrace (stereoInv '' D.surface) D.depth

/-- The complement of the trace in the complement of the pushed surface. -/
def offTrace : Set ↥(D.pushedᶜ) := Subtype.val ⁻¹' (D.surfaceTrace)ᶜ

/-- The collar of the trace of the pushed surface. -/
def sideCollar :
    pushBase (stereoInv '' D.surface) D.knot.toSphere.carrier D.depth × ℝ → ↥(D.pushedᶜ) :=
  pushCollar D.isPushDepth D.isSideCollar

/-- The inclusion of the exterior in the complement of the pushed surface. -/
def toPushed : C(exterior D.ballCompl ρ, ↥(D.pushedᶜ)) where
  toFun y := ⟨⟨y, mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 y.2.1.1).le⟩,
    (D.coe_mem_ballCompl_iff
      (p := ⟨y, mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 y.2.1.1).le⟩)
      (mem_ball_zero_iff.1 y.2.1.1)).1 y.2.1⟩
  continuous_toFun := by fun_prop

/-- The inclusion does not move points. -/
theorem coe_toPushed (y : exterior D.ballCompl ρ) :
    ((D.toPushed y).1 : EuclideanSpace ℝ (Fin 4)) = y :=
  rfl

variable (hρ : ∀ k, IsRim (ρ k) D.ballCompl)
  (hd : Pairwise fun i j => Disjoint (ρ i).target (ρ j).target)

include hρ hd

/-- The inclusion is a homotopy equivalence. -/
theorem exists_homotopyEquiv_toPushed :
    ∃ e : exterior D.ballCompl ρ ≃ₕ ↥(D.pushedᶜ), e.toFun = D.toPushed := by
  obtain ⟨e, he⟩ := Rim.nonempty_homotopyEquiv_exterior hρ hd
  obtain ⟨e', he'⟩ := exists_homotopyEquiv_openBall D.isPushDepth
    (isCompact_stereoInv_image D.isSeifert) D.knot.toSphere.isClosed_carrier
    ⟨_, mem_iUnion.2 ⟨0, 0, rfl⟩⟩
  refine ⟨e.trans (D.ballComplHomeomorph.symm.toHomotopyEquiv.trans e'),
    ContinuousMap.ext fun y => Subtype.ext (Subtype.ext ?_)⟩
  exact (congrArg Subtype.val (he' (D.ballComplHomeomorph.symm (e y)))).trans (he y)

/-- Every transport of the exterior gives a covering. -/
theorem isQuotientCoveringMap_exterior {G : Type*} [Group G]
    (τ : PathTransport (exterior D.ballCompl ρ) G) :
    IsQuotientCoveringMap (PathTransport.Cover.base : τ.Cover → _) G := by
  let _ := Manifold.SubdomainChart.chartedSpace
    (Rim.exists_subdomainChart hρ hd D.isOpen_ballCompl)
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 4)
    (exterior D.ballCompl ρ)
  exact PathTransport.Cover.isQuotientCoveringMap_base
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 4) (exterior D.ballCompl ρ))

/-- **The transport of the exterior**: the count of crossings of the trace, with simply connected
covering. -/
theorem exists_exteriorTransport :
    ∃ τ : PathTransport ↥(D.pushedᶜ) (Multiplicative ℤ),
      IsSideTransport D.sideCollar D.offTrace τ ∧
        SimplyConnectedSpace (τ.comap (D.toPushed (ρ := ρ))).Cover := by
  have hG := isCompact_stereoInv_image D.isSeifert
  have hc := isPathConnected_stereoInv_image_diff D.isSeifert
  have := pathConnectedSpace_pushBase D.isPushDepth hc
  obtain ⟨τ, hτ, hinj, hsurj⟩ := VanKampen.exists_isSideTransport
    (isOpenEmbedding_pushCollar D.isPushDepth D.isSideCollar)
    ((isClosed_pushTrace D.isPushDepth hG).isOpen_compl.preimage continuous_subtype_val)
    (compl_preimage_pushTrace_compl D.isPushDepth D.isSideCollar)
    (isSimplyConnected_preimage_pushTrace_compl D.isPushDepth)
  obtain ⟨e, he⟩ := D.exists_homotopyEquiv_toPushed hρ hd
  obtain ⟨hi, hs⟩ := τ.bijective_loops_comap e hinj hsurj
  rw [he] at hi hs
  have := D.pathConnectedSpace_ballCompl
  have := Rim.pathConnectedSpace_exterior hρ hd
  let _ := Manifold.SubdomainChart.chartedSpace
    (Rim.exists_subdomainChart hρ hd D.isOpen_ballCompl)
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 4)
    (exterior D.ballCompl ρ)
  obtain ⟨x⟩ := PathConnectedSpace.nonempty (X := exterior D.ballCompl ρ)
  exact ⟨τ, hτ, PathTransport.Cover.simplyConnectedSpace_of_loops
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 4) (exterior D.ballCompl ρ))
    (hi x) (hs x)⟩

omit hρ hd

/-- Near a compact part of the surface off the knot short segments along the normal run in the
collar, to the side of their sign. -/
theorem exists_side_width {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : IsCompact A)
    (hAF : A ⊆ D.surface \ D.knot.carrier) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x (_ : x ∈ A) (hx : stereoInv x ∈
        stereoInv '' D.surface \ D.knot.toSphere.carrier) (r : ℝ), |r| ≤ δ →
      ∃ s, (0 < r ↔ 0 < s) ∧
        D.collar (⟨stereoInv x, hx⟩, s) = stereoInv (x + r • D.normal x) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => hx.elim⟩
  obtain ⟨-, -, -, hν, hunit, -⟩ := D.isOriented
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have : Nonempty A := hne.to_subtype
  have hmem : ∀ x : A, stereoInv (x : EuclideanSpace ℝ (Fin 3)) ∈
      stereoInv '' D.surface \ D.knot.toSphere.carrier := fun x =>
    ⟨mem_image_of_mem _ (hAF x.2).1, fun h => (hAF x.2).2 (by
      rwa [Link.toSphere, Link.carrier_map, stereoInv_injective.mem_set_image] at h)⟩
  let col : A × ℝ → EuclideanSpace ℝ (Fin 4) := fun q => D.collar (⟨_, hmem q.1⟩, q.2)
  let amount : A × ℝ → ℝ := fun q =>
    inner ℝ (stereoProj (col q) - q.1) (D.normal q.1)
  have hspec : ∀ q : A × ℝ, (0 < amount q ↔ 0 < q.2) ∧ (amount q = 0 ↔ q.2 = 0) ∧
      D.collar (⟨_, hmem q.1⟩, q.2) = stereoInv (q.1 + amount q • D.normal q.1) := by
    intro q
    obtain ⟨x, r, -, hx, hr, hr0, he⟩ := D.collar_eq ⟨_, hmem q.1⟩ q.2
    obtain rfl : x = q.1 := stereoInv_injective hx
    have : amount q = r := by
      simp only [amount, col, he, stereoProj_stereoInv, add_sub_cancel_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hunit _ (hAF q.1.2).1]
      ring
    rw [this]
    exact ⟨hr, hr0, he⟩
  have hcont : Continuous amount := by
    have hcol : Continuous col := continuous_subtype_val.comp
      (D.isSideCollar.isOpenEmbedding.continuous.comp
        (((continuous_stereoInv.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
          fun q => hmem q.1).prodMk continuous_snd))
    refine Continuous.inner (Continuous.sub ?_ (by fun_prop))
      (hν.continuous.comp (continuous_subtype_val.comp continuous_fst))
    refine continuous_iff_continuousAt.2 fun q => ?_
    refine ContinuousAt.comp_of_eq (g := stereoProj) ?_ hcol.continuousAt rfl
    have hq : col q = stereoInv (q.1 + amount q • D.normal q.1) :=
      congrArg Subtype.val (hspec q).2.2
    rw [hq]
    exact (differentiableAt_stereoProj (stereoInv_apply_three_ne_one _)).continuousAt
  obtain ⟨x₁, -, h1⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    ((hcont.comp (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))).continuousOn)
  obtain ⟨x₂, -, h2⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    ((hcont.comp (continuous_id.prodMk (continuous_const (y := (-1 : ℝ))))).continuousOn)
  have hp : 0 < amount (x₁, 1) := (hspec (x₁, 1)).1.2 one_pos
  have hn : amount (x₂, -1) < 0 := by
    refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) fun h => ?_
    · exact absurd ((hspec (x₂, -1)).1.1 h) (by norm_num)
    · exact absurd ((hspec (x₂, -1)).2.1.1 h) (by norm_num)
  refine ⟨min (amount (x₁, 1)) (-amount (x₂, -1)), lt_min hp (neg_pos.2 hn),
    fun x hx hx' r hr => ?_⟩
  obtain ⟨hr1, hr2⟩ := abs_le.1 hr
  have hlo : amount (⟨x, hx⟩, -1) ≤ r := by
    have := h2 (mem_univ (⟨x, hx⟩ : A))
    simp only [mem_ofPred_eq, Function.comp_apply, id_eq] at this
    linarith [min_le_right (amount (x₁, 1)) (-amount (x₂, -1))]
  have hhi : r ≤ amount (⟨x, hx⟩, 1) := by
    have := h1 (mem_univ (⟨x, hx⟩ : A))
    simp only [mem_ofPred_eq, Function.comp_apply, id_eq] at this
    linarith [min_le_left (amount (x₁, 1)) (-amount (x₂, -1))]
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
    (hcont.comp (continuous_const.prodMk continuous_id)).continuousOn
    (show r ∈ Icc _ _ from ⟨hlo, hhi⟩)
  obtain ⟨hsr, -, he⟩ := hspec (⟨x, hx⟩, s)
  change amount (⟨x, hx⟩, s) = r at hs
  rw [hs] at hsr he
  exact ⟨s, hsr, he⟩

/-- **Potentials from sides along the normal.**  Near a compact part `A` of the surface off the
knot: a function on a space mapped to the exterior gives a potential when it is locally constant
off the trace and, near it, a constant less the side of the amount along the normal. -/
theorem exists_potential_width {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : IsCompact A)
    (hAF : A ⊆ D.surface \ D.knot.carrier) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {τ : PathTransport ↥(D.pushedᶜ) (Multiplicative ℤ)},
      IsSideTransport D.sideCollar D.offTrace τ →
      ∀ {ρ : Fin D.genus → OpenPartialHomeomorph Coords (EuclideanSpace ℝ (Fin 4))} {S : Type}
        [TopologicalSpace S] {f : S → exterior D.ballCompl ρ} (hf : Continuous f) {n : S → ℤ},
      (∀ a, ∃ V ∈ 𝓝 a,
        (∀ a' ∈ V, (f a' : EuclideanSpace ℝ (Fin 4)) ∉ Subtype.val '' D.surfaceTrace ∧
          n a' = n a) ∨
        ∃ c : ℤ, ∀ a' ∈ V, ∃ x ∈ A, ∃ r R : ℝ, |r| ≤ δ ∧ 1 - D.depth (stereoInv x) < R ∧
          (f a' : EuclideanSpace ℝ (Fin 4)) = depthPoint (x + r • D.normal x, R) ∧
          n a' = c - collarSide r) →
      ∀ {a a' : S} (α : Path a a'),
        (τ.comap D.toPushed).toFun (α.map hf) = (ofAdd (n a))⁻¹ * ofAdd (n a') := by
  obtain ⟨δ, hδ, hside⟩ := D.exists_side_width hA hAF
  refine ⟨δ, hδ, fun {τ} hτ {ρ S} _ {f} hf {n} hn {a a'} α => ?_⟩
  refine Eq.trans ?_ (hτ.map_eq_of_sides (isOpenEmbedding_pushCollar D.isPushDepth D.isSideCollar)
    (D.toPushed.continuous.comp hf) (fun b => ?_) α)
  · rfl
  · obtain ⟨V, hV, h | ⟨c, hc⟩⟩ := hn b
    · exact ⟨V, hV, Or.inl fun b' hb' =>
        ⟨fun h' => (h b' hb').1 ⟨_, h', rfl⟩, (h b' hb').2⟩⟩
    refine ⟨V, hV, Or.inr ⟨c, fun b' hb' => ?_⟩⟩
    obtain ⟨x, hxA, r, R, hr, hR, hfx, hnb⟩ := hc b' hb'
    have hxm : stereoInv x ∈ stereoInv '' D.surface \ D.knot.toSphere.carrier :=
      ⟨mem_image_of_mem _ (hAF hxA).1, fun h => (hAF hxA).2 (by
        rwa [Link.toSphere, Link.carrier_map, stereoInv_injective.mem_set_image] at h)⟩
    obtain ⟨s, hs, hcs⟩ := hside x hxA hxm r hr
    have hlt : D.depth (stereoInv x) < 1 := D.isPushDepth.lt_one _ hxm.1
    have hR1 : R < 1 := by
      have h := mem_ball_zero_iff.1 (f b').2.1.1
      rwa [hfx, depthPoint, norm_smul_sphere (by linarith)] at h
    refine ⟨(⟨(⟨stereoInv x, hxm⟩, 1 - R), ⟨by linarith, by linarith⟩⟩, s),
      Subtype.ext (Subtype.ext ?_), hnb.trans ?_⟩
    · refine (coe_pushCollar D.isPushDepth D.isSideCollar _).trans ?_
      rw [Function.comp_apply, coe_toPushed, hfx, depthPoint, sub_sub_cancel, hcs]
    · simp only [collarSide, hs]

end Knot.AlexanderOne.CutData
