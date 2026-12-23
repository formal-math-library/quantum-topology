/-
Families of cocompact groups of Moebius transformations are uniformly properly discontinuous.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Trivialisation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Uniform proper discontinuity

An equivariant local diffeomorphism of the half-plane between two cocompact properly discontinuous
actions of a group is proper, so it is a bijection.  For a continuous family of actions with such
maps near the identity, only finitely many elements move a compact set to meet another one, the
same for all parameters near a given one.

## Main definitions

* `FurtherTheory.Faithful.IsActionTrivialisation`: families of actions with such maps.

## Main results

* `FurtherTheory.Faithful.bijOn_of_equivariant`: an equivariant local diffeomorphism is bijective.
* `FurtherTheory.Faithful.IsActionTrivialisation.exists_finset`: uniform proper discontinuity.
* `FurtherTheory.Faithful.IsActionTrivialisation.exists_isCompact`: uniform cocompactness.
* `FurtherTheory.Faithful.exists_isActionTrivialisation`: smooth families of marked surfaces.
-/

open Complex Set Filter Topology Metric LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- A local homeomorphism of the upper half-plane that pulls compact sets back to compact sets is
bijective. -/
theorem bijective_of_isLocalHomeomorph {f : UpperHalfPlane → UpperHalfPlane}
    (hf : IsLocalHomeomorph f) (hp : ∀ K, IsCompact K → IsCompact (f ⁻¹' K)) :
    Function.Bijective f := by
  have hcl : IsClosedMap f := (isProperMap_iff_isCompact_preimage.2
    ⟨hf.continuous, hp⟩).isClosedMap
  have hfin : ∀ x ∈ univ, (f ⁻¹' {x}).Finite := fun x _ =>
    (hp _ isCompact_singleton).finite (.of_openPartialHomeomorph f subset_rfl fun e _ => by
      obtain ⟨φ, h, e'⟩ := hf e
      exact ⟨φ, h, e'.symm⟩)
  have hc : IsCoveringMap f := isCoveringMap_iff_isCoveringMapOn_univ.2
    (hcl.isCoveringMapOn_of_isLocalHomeomorphOn hfin
      ((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hf).mono (subset_univ _)))
  obtain ⟨φ, hφ, -⟩ := hc.exists_homeomorph_of_simplyConnected
    (Homeomorph.refl UpperHalfPlane).isCoveringMap UpperHalfPlane.I _ rfl
  have e : f = φ := hφ.symm
  exact e ▸ φ.bijective

/-- A map of class `C¹` with non-vanishing Jacobian on the half-plane is a local homeomorphism. -/
theorem isLocalHomeomorphOn_of_det_ne_zero {w : ℂ → ℂ} (hw : ContDiffOn ℝ 1 w upperHalfPlaneSet)
    (hdet : ∀ z ∈ upperHalfPlaneSet, (fderiv ℝ w z).det ≠ 0) :
    IsLocalHomeomorphOn w upperHalfPlaneSet := fun z hz => by
  have hc := hw.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have hd : HasFDerivAt w (((fderiv ℝ w z).toContinuousLinearEquivOfDetNeZero (hdet z hz) :
      ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) z := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hc.differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨hc.toOpenPartialHomeomorph w hd one_ne_zero,
    hc.mem_toOpenPartialHomeomorph_source hd one_ne_zero, rfl⟩

variable {Γ : Type*} [Group Γ]

/-- A local diffeomorphism of the half-plane that is equivariant for two cocompact properly
discontinuous actions is bijective. -/
theorem bijOn_of_equivariant {ι ι' : Γ →* SL(2, ℝ)} (h : IsProperCocompact ι)
    (h' : IsProperCocompact ι') {w : ℂ → ℂ} (hw : ContDiffOn ℝ 1 w upperHalfPlaneSet)
    (hmem : MapsTo w upperHalfPlaneSet upperHalfPlaneSet)
    (hdet : ∀ z ∈ upperHalfPlaneSet, (fderiv ℝ w z).det ≠ 0)
    (heq : ∀ γ, ∀ z ∈ upperHalfPlaneSet, w (moebius (ι γ) z) = moebius (ι' γ) (w z)) :
    BijOn w upperHalfPlaneSet upperHalfPlaneSet := by
  have hU := isOpen_upperHalfPlaneSet
  let f : UpperHalfPlane → UpperHalfPlane := fun z => ⟨w z, hmem z.im_pos⟩
  have hfc : ∀ z : UpperHalfPlane, (f z : ℂ) = w z := fun z => rfl
  have hcont : Continuous f := UpperHalfPlane.isEmbedding_coe.continuous_iff.2
    (hw.continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun z => z.im_pos)
  have hwl := isLocalHomeomorphOn_of_det_ne_zero hw hdet
  have hcoe := UpperHalfPlane.isOpenEmbedding_coe.isLocalHomeomorph
  have hloc : IsLocalHomeomorph f := by
    refine IsLocalHomeomorph.of_comp (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 ?_) hcoe
      hcont
    exact hwl.comp hcoe.isLocalHomeomorphOn fun z _ => z.im_pos
  obtain ⟨K₀, hK₀, hK₀U, hcov⟩ := h.2
  have hpre : ∀ K, IsCompact K → IsCompact (f ⁻¹' K) := fun K hK => by
    obtain ⟨S, hS⟩ := h'.exists_finset (hK.image UpperHalfPlane.continuous_coe)
      (image_subset_iff.2 fun z _ => z.im_pos) (hK₀.image_of_continuousOn
        (hw.continuousOn.mono hK₀U)) ((image_mono hK₀U).trans hmem.image_subset)
    have hT : IsCompact (⋃ γ ∈ S, moebius (ι γ⁻¹) '' K₀) := S.isCompact_biUnion fun γ _ =>
      hK₀.image_of_continuousOn ((contDiffOn_moebius _).continuousOn.mono hK₀U)
    refine (UpperHalfPlane.isEmbedding_coe.isInducing.isCompact_preimage' hT
      (iUnion₂_subset fun γ _ => ?_)).of_isClosed_subset (hK.isClosed.preimage hcont)
      fun z hz => ?_
    · rw [UpperHalfPlane.range_coe]
      exact image_subset_iff.2 fun z hz => moebius_mem _ (hK₀U hz)
    · obtain ⟨γ, hγ⟩ := hcov z z.im_pos
      refine mem_iUnion₂.2 ⟨γ, hS (w z) ⟨f z, hz, rfl⟩ γ ?_, _, hγ, ?_⟩
      · exact ⟨_, hγ, heq γ z z.im_pos⟩
      · rw [map_inv, moebius_inv_moebius _ z.im_pos]
  have hbij := bijective_of_isLocalHomeomorph hloc hpre
  refine ⟨hmem, fun x hx y hy e => ?_, fun y hy => ?_⟩
  · exact congrArg UpperHalfPlane.coe (hbij.1 (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩)
      (UpperHalfPlane.ext e))
  · obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
    exact ⟨x, x.im_pos, congrArg UpperHalfPlane.coe hx⟩

/-- An open map near the identity on a closed disc has the centre in its image. -/
theorem mem_image_closedBall {f : ℂ → ℂ} {y : ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn f (closedBall y r)) (ho : IsOpen (f '' ball y r))
    (hd : ∀ x ∈ closedBall y r, dist (f x) x < r / 2) : y ∈ f '' closedBall y r := by
  refine image_mono ball_subset_closedBall ?_
  have hC : IsOpen (f '' closedBall y r)ᶜ :=
    ((isCompact_closedBall y r).image_of_continuousOn hc).isClosed.isOpen_compl
  refine (convex_ball y (r / 2)).isPreconnected.subset_left_of_subset_union ho hC
    (disjoint_compl_right_iff_subset.2 (image_mono ball_subset_closedBall)) (fun b hb => ?_)
    ⟨f y, hd y (mem_closedBall_self hr.le), mem_image_of_mem f (mem_ball_self hr)⟩
    (mem_ball_self (half_pos hr))
  refine or_iff_not_imp_right.2 fun h => ?_
  obtain ⟨x, hx, rfl⟩ := not_not.1 h
  refine mem_image_of_mem f ?_
  have h1 := dist_triangle_left x y (f x)
  have h2 := hd x hx
  rw [mem_ball] at hb ⊢
  linarith

section Family

variable {N : Type*} [TopologicalSpace N] {ι : N → Γ →* SL(2, ℝ)} {q₀ : N} {w : N → ℂ → ℂ}

/-- Equivariant local diffeomorphisms near the identity, from the action for one parameter to those
for the parameters near it, all cocompact and properly discontinuous. -/
structure IsActionTrivialisation (ι : N → Γ →* SL(2, ℝ)) (q₀ : N) (w : N → ℂ → ℂ) : Prop where
  isProperCocompact : ∀ᶠ q in 𝓝 q₀, IsProperCocompact (ι q)
  continuousAt : ∀ z ∈ upperHalfPlaneSet, ContinuousAt (fun p : N × ℂ => w p.1 p.2) (q₀, z)
  contDiffOn : ∀ᶠ q in 𝓝 q₀, ContDiffOn ℝ 1 (w q) upperHalfPlaneSet
  mapsTo : ∀ᶠ q in 𝓝 q₀, MapsTo (w q) upperHalfPlaneSet upperHalfPlaneSet
  det_ne_zero : ∀ᶠ q in 𝓝 q₀, ∀ z ∈ upperHalfPlaneSet, (fderiv ℝ (w q) z).det ≠ 0
  moebius_eq : ∀ᶠ q in 𝓝 q₀, ∀ γ, ∀ z ∈ upperHalfPlaneSet,
    w q (moebius (ι q₀ γ) z) = moebius (ι q γ) (w q z)
  eq_self : ∀ z ∈ upperHalfPlaneSet, w q₀ z = z

namespace IsActionTrivialisation

/-- The maps are bijections of the half-plane. -/
theorem eventually_bijOn (h : IsActionTrivialisation ι q₀ w) :
    ∀ᶠ q in 𝓝 q₀, BijOn (w q) upperHalfPlaneSet upperHalfPlaneSet := by
  filter_upwards [h.isProperCocompact, h.contDiffOn, h.mapsTo, h.det_ne_zero, h.moebius_eq]
    with q h1 h2 h3 h4 h5 using bijOn_of_equivariant h.isProperCocompact.self_of_nhds h1 h2 h3 h4 h5

/-- On a compact set the maps are near the identity. -/
theorem eventually_dist_lt (h : IsActionTrivialisation ι q₀ w) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ upperHalfPlaneSet) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ q in 𝓝 q₀, ∀ x ∈ K, dist (w q x) x < r := by
  refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
  refine ((h.continuousAt x (hKU hx)).dist continuousAt_snd).eventually (gt_mem_nhds ?_)
  change dist (w q₀ x) x < r
  rwa [h.eq_self x (hKU hx), dist_self]

/-- **Uniform proper discontinuity.**  Only finitely many elements move one compact set to meet
another one, the same for all parameters near the given one. -/
theorem exists_finset (h : IsActionTrivialisation ι q₀ w) {K L : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ upperHalfPlaneSet) (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet) :
    ∃ S : Finset Γ, ∀ᶠ q in 𝓝 q₀, ∀ z ∈ K, ∀ γ, moebius (ι q γ) z ∈ L → γ ∈ S := by
  obtain ⟨r, hr, hrU⟩ := (hK.union hL).exists_cthickening_subset_open isOpen_upperHalfPlaneSet
    (union_subset hKU hLU)
  have hM := (hK.union hL).cthickening (r := r)
  obtain ⟨S, hS⟩ := h.isProperCocompact.self_of_nhds.exists_finset hM hrU hM hrU
  refine ⟨S, ?_⟩
  filter_upwards [h.eventually_bijOn, h.contDiffOn, h.det_ne_zero, h.moebius_eq,
    h.eventually_dist_lt hM hrU (half_pos hr)] with q hb hc hdet heq hd
  have hl := isLocalHomeomorphOn_of_det_ne_zero hc hdet
  have hsurj : ∀ y ∈ K ∪ L, ∃ x ∈ cthickening r (K ∪ L), w q x = y := fun y hy => by
    have hb := closedBall_subset_cthickening hy r
    obtain ⟨x, hx, e⟩ := mem_image_closedBall hr (hc.continuousOn.mono (hb.trans hrU))
      (isOpen_iff_mem_nhds.2 (forall_mem_image.2 fun x hx => hl.map_nhds_eq
        (hrU (hb (ball_subset_closedBall hx))) ▸ image_mem_map (isOpen_ball.mem_nhds hx)))
      fun x hx => hd x (hb hx)
    exact ⟨x, hb hx, e⟩
  intro z hz γ hγ
  obtain ⟨x, hx, rfl⟩ := hsurj z (.inl hz)
  obtain ⟨y, hy, e⟩ := hsurj _ (.inr hγ)
  refine hS x hx γ ?_
  rw [← heq γ x (hrU hx)] at e
  rwa [← hb.injOn (hrU hy) (moebius_mem _ (hrU hx)) e]

/-- **Uniform cocompactness.**  One compact set meets all orbits, for all parameters near the given
one. -/
theorem exists_isCompact (h : IsActionTrivialisation ι q₀ w) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ upperHalfPlaneSet ∧
      ∀ᶠ q in 𝓝 q₀, ∀ z ∈ upperHalfPlaneSet, ∃ γ, moebius (ι q γ) z ∈ K := by
  obtain ⟨K₀, hK₀, hK₀U, hcov⟩ := h.isProperCocompact.self_of_nhds.2
  obtain ⟨r, hr, hrU⟩ := hK₀.exists_cthickening_subset_open isOpen_upperHalfPlaneSet hK₀U
  refine ⟨cthickening r K₀, hK₀.cthickening, hrU, ?_⟩
  filter_upwards [h.eventually_bijOn, h.moebius_eq, h.eventually_dist_lt hK₀ hK₀U hr]
    with q hb heq hd z hz
  obtain ⟨x, hx, rfl⟩ := hb.surjOn hz
  obtain ⟨γ, hγ⟩ := hcov x hx
  refine ⟨γ, ?_⟩
  rw [← heq γ x hx]
  exact mem_cthickening_of_dist_le _ _ _ _ hγ (hd _ hγ).le

end IsActionTrivialisation

end Family

section Surface

open FlatConnection QuantumRep.SUn
open scoped ContDiff Manifold

variable {g n : ℕ} {d : ZMod n} {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]

/-- The actions of a smooth family of points of Teichmüller space are trivialised near every
parameter. -/
theorem exists_isActionTrivialisation [IsManifold J ∞ N] (hg : 2 ≤ g)
    {c : N → SurfaceGroupExtension g →* SL(2, ℝ)} {F : N → IrreducibleRep g n d} {q₀ : N}
    (hc : ∀ᶠ q in 𝓝 q₀, IsTeichmullerPoint (c q))
    (hcs : ∀ᶠ q in 𝓝 q₀, ∀ x i j,
      ContMDiffAt J 𝓘(ℝ) ∞ (fun p => (markedGenerator (c p) x).1 i j) q)
    (hF : ∀ᶠ q in 𝓝 q₀, IsSmoothFamilyAt J F q) {ι : N → RelatorGroup g →* SL(2, ℝ)}
    (hι : ∀ᶠ q in 𝓝 q₀, ∀ x, ι q (PresentedGroup.of x) = markedGenerator (c q) x) :
    ∃ w, IsActionTrivialisation ι q₀ w := by
  obtain ⟨U, w, u, hU, hq₀, hw, -, h1, h2, h3⟩ := exists_trivialisation hg hc hcs hF
  have hmk : ∀ᶠ q in 𝓝 q₀, ∀ v,
      ι q (PresentedGroup.mk _ v) = FreeGroup.lift (markedGenerator (c q)) v :=
    hι.mono fun q h v => congrArg (fun φ : FreeGroup _ →* _ => φ v) (FreeGroup.ext_hom
      ((ι q).comp (PresentedGroup.mk _)) (FreeGroup.lift (markedGenerator (c q))) fun x => by
        simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
        exact h x)
  have hs : ∀ q ∈ U, ∀ z ∈ upperHalfPlaneSet, ContMDiffAt (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : N × ℂ => w p.1 p.2) (q, z) := fun q hq z hz =>
    hw.contMDiffAt ((hU.prod isOpen_upperHalfPlaneSet).mem_nhds ⟨hq, hz⟩)
  refine ⟨w, ?_, fun z hz => (hs q₀ hq₀ z hz).continuousAt, ?_, ?_, ?_, ?_, fun z hz => (h3 z hz).1⟩
  · filter_upwards [hc, hι] with q hq hιq
    obtain ⟨ι', hι', hp⟩ := exists_surfaceHom hg hq
    rwa [show ι q = ι' from PresentedGroup.ext fun x => by rw [hιq, hι']]
  · filter_upwards [hU.mem_nhds hq₀] with q hq z hz
    exact ((ContMDiffAt.comp (f := fun y : ℂ => (q, y)) z (hs q hq z hz)
      (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt.of_le (by simp)).contDiffWithinAt
  · filter_upwards [hU.mem_nhds hq₀] with q hq z hz using (h1 q hq z hz).1
  · filter_upwards [hU.mem_nhds hq₀] with q hq z hz using (h1 q hq z hz).2.1.ne'
  · filter_upwards [hU.mem_nhds hq₀, hmk] with q hq hm γ z hz
    obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ γ
    rw [hm, hmk.self_of_nhds, (h2 q hq v z hz).1]

end Surface

end FurtherTheory.Faithful
