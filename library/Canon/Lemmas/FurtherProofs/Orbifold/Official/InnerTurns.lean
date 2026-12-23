/-
Automorphisms of marked bifold bundles which are gauge transformations over an open set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TurnGroup
import Canon.Lemmas.FurtherProofs.Orbifold.Official.UnitRatios
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerOver

/-!
# Automorphisms which lift over an open set

An automorphism of a bifold bundle with a marking which lifts to determinant one over an open set is
the conjugation with a smooth section of length one there.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.eq_conj_of_regular`: it is enough to know
  the section at the regular points.
* `FurtherProofs.Orbifold.Official.mem_innerOver_iff`,
  `FurtherProofs.Orbifold.Official.turnGroup_eq_innerOver`: the group of these automorphisms.
-/

open scoped Manifold Quaternion Topology
open Set InstantonWeb GaugeAnalysis

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section Conj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **An automorphism** which is the conjugation with a smooth section at the regular points is so
at all points. -/
theorem QuaternionBundle.IsBundleMap.eq_conj_of_regular
    (h : F.IsBundleMap F (.refl X) U (fun _ => 1) b) {c : X → ℍ[ℝ]} {x : X} (hc : F.IsSmoothAt c x)
    (h0 : c x ≠ 0) (hU : ∀ᶠ w in 𝓝 (lift x : Cover I X), w ∈ regular →
      ∀ q, U (proj w) q = c (proj w) * q * (c (proj w))⁻¹) (q : ℍ[ℝ]) :
    U x q = c x * q * (c x)⁻¹ := by
  obtain ⟨s, hs, W, h1⟩ := h.exists_isCoveredLift x
  have hx := h1.lift_mem_source
  have hk := T.cover.mem_source_index (lift x)
  set k := T.cover.index (lift x)
  set r := F.cover.read k (c ∘ proj)
  have hr : ContinuousAt r (lift x) := ContMDiffAt.continuousAt hc
  have hr0 : r (lift x) ≠ 0 := (map_ne_zero_iff _ (F.cover.turn k _).injective).2 (by
    rwa [Function.comp_apply, proj_lift])
  have h2 (w : Cover I X) (q : ℍ[ℝ]) : F.cover.turn k w (c (proj w) * q * (c (proj w))⁻¹) =
      r w * F.cover.turn k w q * (r w)⁻¹ := by
    have h3 := F.onCover.turn_mul k w
    exact (h3 _ _).trans (congrArg₂ (· * ·) (h3 _ _) (F.onCover.turn_inv k w _))
  have h3 (w : Cover I X) (q : ℍ[ℝ]) : F.cover.readMap F.cover (.ofSet s hs) W k k w
      (F.cover.turn k w q) = F.cover.turn k w (W w q) :=
    congrArg (fun q => F.cover.turn k w (W w q)) (LinearIsometryEquiv.symm_apply_apply _ q)
  have h4 : F.cover.turn k (lift x) (W (lift x) q) =
      F.cover.turn k (lift x) (c (proj (lift x : Cover I X)) * q *
        (c (proj (lift x : Cover I X)))⁻¹) := by
    rw [← h3, h2]
    refine tendsto_nhds_unique_of_frequently_eq
      (g := fun w => r w * F.cover.turn k (lift x) q * (r w)⁻¹)
      ((h1.isCovered k k _ hx hk hk).continuousAt.clm_apply continuousAt_const)
      ((hr.mul continuousAt_const).mul (hr.inv₀ hr0))
      ((mem_closure_iff_frequently.1 (dense_regular (lift x))).mp ?_)
    filter_upwards [hU, hs.mem_nhds hx] with w hw hws hwr
    obtain ⟨p, hp⟩ := (F.cover.turn k w).surjective (F.cover.turn k (lift x) q)
    rw [← hp, h3, h1.apply_eq hws (.inr hwr), hw hwr, h2]
  rw [h1.apply_eq hx (mem_insert _ _), proj_lift] at h4
  exact (F.cover.turn k _).injective h4

end Conj

namespace Official

open FarTopology.Excision.ParallelFrame
open FurtherProofs.InstantonKnot.Official (imTurn_quaternionTurn isRotation_of_lifts
  liftsRotation_quaternionTurn quaternionTurn quaternionTurn_of_lifts quaternionTurn_one)

variable {N : BifoldSlice}

/-- The conjugation with a unit quaternion as a rotation. -/
private theorem quaternionTurn_eq_iff {T : End3} (hT : IsRotation T) {u : ℍ[ℝ]} (hu : ‖u‖ = 1) :
    LiftsRotation u T ↔ ∀ q, quaternionTurn T q = u * q * u⁻¹ := by
  have h1 : u⁻¹ = star u := by
    rw [Quaternion.inv_def]
    simp [Quaternion.normSq_eq_norm_mul_self, hu]
  rw [h1]
  refine ⟨fun h => quaternionTurn_of_lifts hT h, fun h => ?_⟩
  have h2 := liftsRotation_conjTurn hu
  have h3 : quaternionTurn T = quaternionTurn (conjTurn u) := LinearIsometryEquiv.ext fun q => by
    rw [h, quaternionTurn_of_lifts (isRotation_of_lifts h2) h2]
  rwa [← imTurn_quaternionTurn hT, h3, imTurn_quaternionTurn (isRotation_of_lifts h2)]

private theorem isRegularPoint_lift {p : Bifold N.atlas}
    (hp : lift p ∈ (regular : Set (Over N.atlas))) : N.atlas.IsRegularPoint
      (Over.index (lift p : Over N.atlas)) (Over.coord (lift p : Over N.atlas)) :=
  ⟨Over.coord_mem _, mem_regular_iff.1 hp⟩

private theorem chart_lift (p : Bifold N.atlas) :
    N.atlas.chart (Over.index (lift p : Over N.atlas)) (Over.coord (lift p : Over N.atlas)) = p :=
  (chart_coord _).trans (proj_lift p)

/-- The value of a section in the chosen frame. -/
private theorem sectionValue_lift (f : Bifold N.atlas → ℍ[ℝ]) {p : Bifold N.atlas}
    (hp : lift p ∈ (regular : Set (Over N.atlas))) :
    sectionValue N.bundle f (Over.index (lift p : Over N.atlas))
      (Over.coord (lift p : Over N.atlas)) = f p := by
  have h1 : chosen (Over.index (lift p : Over N.atlas)) (Over.coord (lift p : Over N.atlas)) =
      lift p := congrArg lift (chart_lift p)
  rw [sectionValue, h1, N.bundle.transition_self _ _ (isRegularPoint_lift hp), quaternionTurn_one,
    chart_lift]

section InnerOver

variable {R O : Set N.Space} (L : SpinLift N.bundle R) (hO : IsOpen O)
  (hR : IsSlight 𝓘(ℝ, Coord 3)
    (proj ⁻¹' (R : Set (Bifold N.atlas)) : Set (Cover 𝓘(ℝ, Coord 3) (Bifold N.atlas)))ᶜ)
include hO hR

/-- **Gauge transformations over an open set** are the automorphisms which lift to determinant one
there. -/
theorem mem_innerOver_iff {U : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} :
    U ∈ N.quaternions.innerOver (O : Set (Bifold N.atlas)) ↔
      ∃ τ, N.bundle.IsBundleIso N.bundle τ ∧ L.IsCompatible L (O ∩ R) τ ∧ turn τ = U := by
  refine ⟨fun hU => ?_, ?_⟩
  · obtain ⟨hU, v, hv⟩ := hU
    obtain ⟨τ, hτ, rfl⟩ := exists_turn_eq hU
    -- the section lies over the automorphism in all frames
    have h1 {i x} (hx : N.atlas.IsRegularPoint i x) (hm : N.atlas.chart i x ∈ O) :
        LiftsRotation (sectionValue N.bundle v i x) (τ i x) := by
      have h2 := isRegularPoint_chosen hx
      have h3 := N.bundle.isRotation _ _ _ _ h2 hx (chart_chosen i x)
      have h4 := liftsRotation_quaternionTurn h3
        ((quaternionTurn_eq_iff (hτ.2.1 _ _ h2.1) (hv _ hm).2.1).2 (hv _ hm).2.2)
      rwa [hτ.2.2 _ _ _ _ h2 hx (chart_chosen i x), mul_assoc,
        FarTopology.Excision.FrameHolonomy.mul_star_of_isRotation h3, mul_one] at h4
    refine ⟨τ, hτ, isCompatible_iff.2 ⟨fun p q x y =>
      sectionValue N.bundle v q.1 y * L.lift p q x y, fun {p q x y} hp hq hx hy e hm => ?_,
        fun {p p' q q' x x' y y'} hp hp' hq hq' hx hx' hy hy' e e' e'' hm => ?_,
          fun {p q V ψ} hp hq hψ r hr => ?_⟩, rfl⟩
    · have h2 := isRegularPoint_piece L hq hy
      rw [hτ.2.2 _ _ _ _ (isRegularPoint_piece L hp hx) h2 e]
      exact lifts_mul (h1 h2 (e ▸ hm.1)) (L.liftsRotation p hp q hq x hx y hy e)
    · have h2 := isRegularPoint_piece L hq hy
      have h3 := isRegularPoint_piece L hq' hy'
      have e₁ := e'.symm.trans e''
      have h4 := L.liftsRotation q hq q' hq' y hy y' hy' e₁
      rw [mul_assoc, L.lift_comp p hp p' hp' q' hq' x hx x' hx' y' hy' e (e.symm.trans e''),
        ← L.lift_comp p hp q hq q' hq' x hx y hy y' hy' e' e₁, ← turn_sectionValue h2 h3 e₁,
        quaternionTurn_of_lifts (N.bundle.isRotation _ _ _ _ h2 h3 e₁) h4]
      simp only [mul_assoc]
      rw [← mul_assoc (star (L.lift q q' y y')), (unit_mul_star h4.1).2, one_mul]
    · have h2 := isRegularPoint_piece L hq hr.2.1
      obtain ⟨G, hG, hGs⟩ := exists_contDiffAt_sectionValue N.metric N.isOriented N.convex_domain
        N.isConnection h2.1 (hv _ ((hψ.2.2.2.2 r hr.1.1).symm ▸ hr.2.2.1)).1
      have h3 : ContinuousAt ψ r := hψ.2.2.2.1.continuousOn.continuousAt (hψ.1.mem_nhds hr.1.1)
      refine ((hG.continuousAt.comp h3).continuousWithinAt.mul
        ((L.continuousOn_lift p hp q hq V ψ hψ r ⟨hr.1, hr.2.1⟩).mono fun t ht =>
          ⟨ht.1, ht.2.1⟩)).congr_of_eventuallyEq_of_mem ?_ hr
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h3.eventually hGs)] with t ht h4
      rw [h4 (isRegularPoint_piece L hq ht.2.1).2]
      rfl
  · rintro ⟨τ, hτ, hL, rfl⟩
    obtain ⟨B, hB, h1⟩ := exists_isConnection_carries hτ N.isConnection
    have h2 := isBundleMap_turn N.metric N.isOriented N.convex_domain N.isConnection N.isConnection
      hτ hB h1
    obtain ⟨v, hv⟩ := isCompatible_iff.1 hL
    obtain ⟨w, hw⟩ := isCompatible_iff.1 (BifoldConnection.isCompatible_refl L (T := univ ∩ R))
    have h3 {V τ} (hτ : N.bundle.IsBundleIso N.bundle τ) : IsIsoOver N.bundle N.bundle V τ :=
      ⟨fun i => (hτ.1 i).mono inter_subset_left, fun hx _ => hτ.2.1 _ _ hx,
        fun hx hy e _ => hτ.2.2 _ _ _ _ hx hy e⟩
    obtain ⟨c, hc, -, hc'⟩ := exists_ratio (h3 hτ) (h3 (BifoldConnection.isBundleIso_refl _)) hv hw
      N.metric N.isOriented N.convex_domain N.isConnection hO isOpen_univ hR
    have h4 {p : Bifold N.atlas} (hp : p ∈ O) : ‖c p‖ = 1 := by
      refine tendsto_nhds_unique_of_frequently_eq (hc p ⟨hp, trivial⟩).continuousAt_norm.tendsto
        tendsto_const_nhds (((mem_closure_iff_frequently.1 (dense_of_isSlight hR p)).and_eventually
          (hO.mem_nhds hp)).mono fun y hy => ?_)
      obtain ⟨q, hq, x, hx, rfl⟩ := L.exists_piece y hy.1
      exact (LinearIsometryEquiv.norm_map _ _).symm.trans
        (hc' (isRegularPoint_piece L hq hx) ⟨hy.2, trivial⟩).1
    refine ⟨⟨_, h2⟩, c, fun p hp => ⟨hc p ⟨hp, trivial⟩, h4 hp, h2.eq_conj_of_regular
      (hc p ⟨hp, trivial⟩) (norm_ne_zero_iff.1 (by simp [h4 hp])) ?_⟩⟩
    have h5 : proj (lift p : Over N.atlas) ∈ O := by rwa [proj_lift]
    filter_upwards [continuous_proj.continuousAt.eventually_mem (hO.mem_nhds h5)] with z hz hr
    have hr' := isRegularPoint_lift (lift_mem_regular_iff.2 hr)
    have h6 := hc' hr' ⟨by rwa [chart_lift], trivial⟩
    rw [sectionValue_lift _ (lift_mem_regular_iff.2 hr), star_one, mul_one] at h6
    exact (quaternionTurn_eq_iff (hτ.2.1 _ _ hr'.1) (h4 hz)).1 h6

/-- **Automorphisms which lift to determinant one** over an open set are gauge transformations
there. -/
theorem turnGroup_eq_innerOver :
    turnGroup {τ | N.bundle.IsBundleIso N.bundle τ ∧ L.IsCompatible L (O ∩ R) τ} =
      N.quaternions.innerOver (O : Set (Bifold N.atlas)) := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) fun U hU => ?_
  · rintro _ ⟨τ, hτ, rfl⟩
    exact (mem_innerOver_iff L hO hR).2 ⟨τ, hτ.1, hτ.2, rfl⟩
  · obtain ⟨τ, hτ, h, rfl⟩ := (mem_innerOver_iff L hO hR).1 hU
    exact Subgroup.subset_closure ⟨τ, ⟨hτ, h⟩, rfl⟩

end InnerOver

end Official

end FurtherProofs.Orbifold
