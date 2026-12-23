/-
Lemmas only: maps of the surface of a cut ball to the circle.
-/
import Canon.Lemmas.Brouwer.ChartedDomain
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.ProductCutBall
import Canon.Lemmas.FundamentalGroup.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.TietzeExtension

/-!
# Maps of the surface of a cut ball to the circle

The surface of a body that is cut into a ball by discs is a sphere without open discs whose rims are
identified in pairs.  A map of the surface to the circle which has logarithms on the curves of the
discs therefore has a logarithm on the sphere without the discs; on the two rims over one curve its
values differ by an integral multiple of `2 π`.  So the map is the exponential of a continuous
function on the surface and of integral multiples of functions that jump by one along the curves.

## Main results

* `FurtherProofs.KuperbergFramed.exists_log_over_surface`: the logarithm on the sphere.
* `FurtherProofs.KuperbergFramed.exists_angle_of_isBallCut`: the continuous function on the
  surface, given a function for each curve that jumps by one there.
-/

open Set Filter Metric BorderedFloer.Gluing
open scoped Topology Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A function that is continuous on a compact set and constant on the fibres of a map over `S`
gives a continuous function on `S`. -/
theorem exists_continuousOn_of_fibres {A Y Z : Type*} [TopologicalSpace A] [T2Space A]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [Nonempty Z] {K : Set A}
    (hK : IsCompact K) {g : A → Y} (hg : ContinuousOn g K) {ψ : A → Z} (hψ : ContinuousOn ψ K)
    {S : Set Y} (hSK : S ⊆ g '' K)
    (hS : ∀ x ∈ K, ∀ y ∈ K, g x ∈ S → g x = g y → ψ x = ψ y) :
    ∃ θ : Y → Z, ContinuousOn θ S ∧ ∀ x ∈ K, g x ∈ S → θ (g x) = ψ x := by
  classical
  let θ : Y → Z := fun y => if hy : y ∈ g '' K then ψ hy.choose else Classical.arbitrary Z
  have hθ : ∀ x ∈ K, g x ∈ S → θ (g x) = ψ x := fun x hx hxS => by
    have hy : g x ∈ g '' K := mem_image_of_mem g hx
    exact (dif_pos hy).trans
      (hS x hx _ hy.choose_spec.1 hxS hy.choose_spec.2.symm).symm
  refine ⟨θ, continuousOn_iff_isClosed.2 fun C hC => ⟨g '' (K ∩ ψ ⁻¹' C), ?_, ?_⟩, hθ⟩
  · exact ((hK.of_isClosed_subset (hψ.preimage_isClosed_of_isClosed hK.isClosed hC)
      inter_subset_left).image_of_continuousOn (hg.mono inter_subset_left)).isClosed
  · ext y
    constructor
    · rintro ⟨hy, hyS⟩
      obtain ⟨x, hx, rfl⟩ := hSK hyS
      exact ⟨⟨x, ⟨hx, by rwa [mem_preimage, ← hθ x hx hyS]⟩, rfl⟩, hyS⟩
    · rintro ⟨⟨x, ⟨hx, hxC⟩, rfl⟩, hyS⟩
      exact ⟨by rwa [mem_preimage, hθ x hx hyS], hyS⟩

variable {X ι : Type*} [TopologicalSpace X] {U F : Set X} {c : ι → Set X} {G : E3 → X}
  {d : ι × Bool → E2 → E3}

/-- The part of the sphere over the surface of a cut ball is compact. -/
theorem isCompact_over_surface (h : IsBallCut U F c G d) :
    IsCompact {x ∈ closedBall (0 : E3) 1 | G x ∈ F} := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hopen (p) : IsOpen {y : sphere (0 : E3) 1 | (y : E3) ∈ d p '' ball 0 1} := by
    classical
    let f : E2 → sphere (0 : E3) 1 := fun z => if hz : z ∈ closedBall (0 : E2) 1 then
      ⟨d p z, h.mapsTo_disc p hz⟩ else ⟨d p 0, h.mapsTo_disc p (by simp)⟩
    have hf {z} (hz : z ∈ ball (0 : E2) 1) : (f z : E3) = d p z := by
      simp [f, (mem_ball_zero_iff.1 hz).le]
    have h1 : IsOpen (f '' ball 0 1) :=
      Brouwer.isOpen_image_of_charted (E := E2) (F := E2) rfl isOpen_ball
        (Topology.IsInducing.subtypeVal.continuousOn_iff.2
          (((h.continuousOn_disc p).mono ball_subset_closedBall).congr fun z hz => hf hz))
        fun z hz w hw e => (h.disc_injective (ball_subset_closedBall hz)
          (ball_subset_closedBall hw) (by rw [← hf hz, ← hf hw, e])).2
    convert h1 using 1
    ext y
    constructor
    · rintro ⟨z, hz, e⟩
      exact ⟨z, hz, Subtype.ext ((hf hz).trans e)⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hf hz).symm⟩
  have he : {x ∈ closedBall (0 : E3) 1 | G x ∈ F} =
      Subtype.val '' ⋂ p, {y : sphere (0 : E3) 1 | (y : E3) ∈ d p '' ball 0 1}ᶜ := by
    ext x
    constructor
    · rintro ⟨hx, hF⟩
      obtain ⟨h1, h2⟩ := (h.mem_iff hx).1 hF
      exact ⟨⟨x, h1⟩, mem_iInter.2 h2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have hy1 := sphere_subset_closedBall y.2
      exact ⟨hy1, (h.mem_iff hy1).2 ⟨y.2, mem_iInter.1 hy⟩⟩
  refine (isCompact_closedBall (0 : E3) 1).of_isClosed_subset ?_ fun x hx => hx.1
  rw [he]
  exact isClosed_sphere.isClosedEmbedding_subtypeVal.isClosedMap _
    (isClosed_iInter fun p => (hopen p).isClosed_compl)

/-- A map of the surface of a cut ball to the circle which has logarithms on the curves has a
logarithm on the sphere off the discs. -/
theorem exists_log_over_surface [Finite ι] [T2Space X] {γ : ι → Circle → X}
    (h : IsBallCut U F (fun i => range (γ i)) G d) (hγ : ∀ i, Continuous (γ i))
    (hγi : ∀ i, Function.Injective (γ i)) {W : X → Circle} (hW : ContinuousOn W F)
    (hlog : ∀ i, ∃ θ : Circle → ℝ, Continuous θ ∧ ∀ z, W (γ i z) = Circle.exp (θ z)) :
    ∃ L : C(E3, ℝ), ∀ x ∈ closedBall 0 1, G x ∈ F → W (G x) = Circle.exp (L x) := by
  choose θ hθc hθ using hlog
  set P : Set E3 := {x ∈ closedBall (0 : E3) 1 | G x ∈ F}
  have hP : IsClosed P := (isCompact_over_surface h).isClosed
  -- the logarithms on the curves give a function on the whole ball
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : C(E3, ℝ), ∀ i w, ∀ x ∈ closedBall (0 : E3) 1, G x = γ i w →
      Θ x = θ i w := by
    let g : (Σ _ : ι, Circle) → X := fun a => γ a.1 a.2
    have hg : Topology.IsClosedEmbedding g := by
      refine (continuous_sigma hγ).isClosedEmbedding ?_
      rintro ⟨i, z⟩ ⟨j, w⟩ (e : γ i z = γ j w)
      obtain rfl : i = j := by
        by_contra hij
        exact disjoint_left.1 (FarFloer.LensSpace.disjoint_curves_of_isBallCut h hij)
          (mem_range_self z) (e ▸ mem_range_self w)
      rw [hγi i e]
    have hR : IsClosed (closedBall (0 : E3) 1 ∩ G ⁻¹' range g) :=
      h.continuousOn_map.preimage_isClosed_of_isClosed isClosed_closedBall hg.isClosed_range
    let e := hg.isEmbedding.toHomeomorph
    obtain ⟨Θ, hΘ⟩ := ContinuousMap.exists_restrict_eq (Y := ℝ) hR
      ⟨fun x => θ (e.symm ⟨G x, x.2.2⟩).1 (e.symm ⟨G x, x.2.2⟩).2,
        (continuous_sigma (f := fun a : Σ _ : ι, Circle => θ a.1 a.2) hθc).comp
          (e.symm.continuous.comp (Continuous.subtype_mk
            ((h.continuousOn_map.mono inter_subset_left).domRestrict) _))⟩
    refine ⟨Θ, fun i w x hx hxi => ?_⟩
    have h1 := DFunLike.congr_fun hΘ ⟨x, hx, ⟨⟨i, w⟩, hxi.symm⟩⟩
    have h2 : e.symm ⟨G x, ⟨⟨i, w⟩, hxi.symm⟩⟩ = ⟨i, w⟩ :=
      e.symm_apply_eq.2 (Subtype.ext hxi)
    refine h1.trans ?_
    show θ (e.symm ⟨G x, _⟩).1 (e.symm ⟨G x, _⟩).2 = _
    rw [h2]
  -- the quotient extends by one over the discs
  classical
  set Q : Set E3 := ⋃ p, d p '' closedBall 0 1
  have hQ : IsClosed Q := isClosed_iUnion_of_finite fun p =>
    ((isCompact_closedBall _ _).image_of_continuousOn (h.continuousOn_disc p)).isClosed
  let V : E3 → Circle := fun x => if x ∈ Q then 1 else W (G x) * (Circle.exp (Θ x))⁻¹
  have hVP : EqOn V (fun x => W (G x) * (Circle.exp (Θ x))⁻¹) P := fun x hx => by
    by_cases hxQ : x ∈ Q
    · obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hxQ
      obtain ⟨w, hw⟩ := (h.apply_rim_mem p (h.mem_sphere_of_disc_mem hz hx.2)).2
      refine (if_pos hxQ).trans ?_
      show 1 = W (G (d p z)) * (Circle.exp (Θ (d p z)))⁻¹
      rw [← hw, hθ, hΘ p.1 w _ hx.1 hw.symm, mul_inv_cancel]
    · exact if_neg hxQ
  have hVc : ContinuousOn V (P ∪ Q) := by
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr fun x hx => if_pos hx) hP hQ
    exact ((hW.comp (h.continuousOn_map.mono fun x hx => hx.1) fun x hx => hx.2).mul
      (by fun_prop)).congr hVP
  have hsub : sphere (0 : E3) 1 ⊆ P ∪ Q := fun x hx => by
    by_cases hxQ : x ∈ Q
    · exact .inr hxQ
    · have hx1 := sphere_subset_closedBall hx
      exact .inl ⟨hx1, (h.mem_iff hx1).2 ⟨hx, fun p hp => hxQ
        (mem_iUnion.2 ⟨p, image_mono ball_subset_closedBall hp⟩)⟩⟩
  -- the logarithm on the sphere
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have := ChartedSpace.locallyPathConnectedSpace E2 (sphere (0 : E3) 1)
  obtain ⟨y₀⟩ : Nonempty (sphere (0 : E3) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (V y₀)
  obtain ⟨ℓ, ⟨-, hℓ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun y : sphere (0 : E3) 1 => V y, (hVc.mono hsub).domRestrict⟩ y₀ θ₀ hθ₀
  obtain ⟨ℓ', hℓ'⟩ := ContinuousMap.exists_restrict_eq (Y := ℝ) isClosed_sphere ℓ
  refine ⟨ℓ' + Θ, fun x hx hF => ?_⟩
  have h1 : ℓ' x = ℓ ⟨x, ((h.mem_iff hx).1 hF).1⟩ :=
    DFunLike.congr_fun hℓ' ⟨x, ((h.mem_iff hx).1 hF).1⟩
  have h2 : Circle.exp (ℓ ⟨x, ((h.mem_iff hx).1 hF).1⟩) = V x := congrFun hℓ _
  rw [ContinuousMap.add_apply, Circle.exp_add, h1, h2, hVP ⟨hx, hF⟩, inv_mul_cancel_right]

/-- A continuous function with integral values on a preconnected set is constant. -/
theorem exists_int_of_isPreconnected {A : Type*} [TopologicalSpace A] {S : Set A}
    (hS : IsPreconnected S) {f : A → ℝ} (hf : ContinuousOn f S) (hi : ∀ x ∈ S, ∃ m : ℤ, f x = m) :
    ∃ m : ℤ, ∀ x ∈ S, f x = m := by
  obtain ⟨_, ⟨m, rfl⟩, h⟩ := hS.eqOn_const_of_mapsTo (T := range (Int.cast : ℤ → ℝ))
    (isDiscrete_iff_discreteTopology.2
      Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.isEmbedding.discreteTopology)
    hf (fun x hx => (hi x hx).imp fun _ => Eq.symm) (range_nonempty _)
  exact ⟨m, h⟩

/-- A function on the surface of a cut ball that is `0` or `1` near one curve and continuous off it
comes, up to integers over the curve, from a continuous function on the ball. -/
theorem exists_extend_of_jump [Finite ι] [T2Space X] {γ : ι → Circle → X}
    (h : IsBallCut U F (fun i => range (γ i)) G d) (hγ : ∀ i, Continuous (γ i))
    (hγi : ∀ i, Function.Injective (γ i)) {i : ι} {t : X → ℝ}
    (ht : ContinuousOn t (F \ range (γ i)))
    (hnear : ∀ q ∈ range (γ i), ∀ᶠ p in 𝓝[F] q, t p = 0 ∨ t p = 1) :
    ∃ T : C(E3, ℝ), (∀ x ∈ closedBall 0 1, G x ∈ F → ∃ m : ℤ, T x = t (G x) + m) ∧
      ∀ x ∈ closedBall 0 1, G x ∈ F → G x ∉ range (γ i) → T x = t (G x) := by
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have hcl (j) : IsClosed (range (γ j)) := (isCompact_range (hγ j)).isClosed
  have hsub (j) : range (γ j) ⊆ F := h.curve_subset j
  have hself {q} (hq : q ∈ range (γ i)) : t q = 0 ∨ t q = 1 :=
    (hnear q hq).self_of_nhdsWithin (hsub i hq)
  have hone {s : ℝ} (hs : s = 0 ∨ s = 1) : Circle.exp (2 * π * s) = 1 := by
    rcases hs with rfl | rfl <;> simp
  -- the twist as a map to the circle
  have hW : ContinuousOn (fun p => Circle.exp (2 * π * t p)) F := fun q hq => by
    by_cases hqi : q ∈ range (γ i)
    · refine (continuousWithinAt_const (b := (1 : Circle))).congr_of_eventuallyEq ?_
        (hone (hself hqi))
      filter_upwards [hnear q hqi] with p hp
      exact hone hp
    · refine (Circle.exp.continuous.comp (continuous_const.mul continuous_id)).continuousAt
        |>.comp_continuousWithinAt (f := t) ((ht q ⟨hq, hqi⟩).mono_of_mem_nhdsWithin ?_)
      exact inter_mem_nhdsWithin F ((hcl i).isOpen_compl.mem_nhds hqi)
  obtain ⟨L, hL⟩ := exists_log_over_surface h hγ hγi hW fun j => by
    by_cases hij : j = i
    · subst hij
      exact ⟨fun _ => 0, continuous_const, fun z => by rw [hone (hself (mem_range_self z))]; simp⟩
    · refine ⟨fun z => 2 * π * t (γ j z), continuous_const.mul (ht.comp_continuous (hγ j)
        fun z => ⟨hsub j (mem_range_self z), disjoint_left.1
          (FarFloer.LensSpace.disjoint_curves_of_isBallCut h hij) (mem_range_self z)⟩),
        fun z => rfl⟩
  have hint (x) (hx : x ∈ closedBall (0 : E3) 1) (hF : G x ∈ F) :
      ∃ m : ℤ, L x / (2 * π) - t (G x) = m := by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hL x hx hF).symm
    exact ⟨m, by rw [hm]; field_simp; ring⟩
  -- the difference is constant off the curves
  set P : Set E3 := {x ∈ closedBall (0 : E3) 1 | G x ∈ F}
  set F₀ : Set X := F \ ⋃ j, range (γ j)
  have hoff {p} (hp : p ∈ F₀) : p ∉ range (γ i) := fun hpi => hp.2 (mem_iUnion.2 ⟨i, hpi⟩)
  have hlift {p} (hp : p ∈ F₀) : ∃ x ∈ P, G x = p := by
    obtain ⟨x, hx, rfl⟩ := h.image_eq.ge (h.subset hp.1)
    exact ⟨x, ⟨hx, hp.1⟩, rfl⟩
  obtain ⟨θ, hθc, hθ⟩ := exists_continuousOn_of_fibres (isCompact_over_surface h)
    (h.continuousOn_map.mono fun x hx => hx.1) (ψ := fun x => L x / (2 * π)) (by fun_prop)
    (S := F₀) (fun p hp => hlift hp) fun x hx y hy hxS e => by
      rw [(h.unique_of_notMem_curve hx.1 hy.1 hx.2 hxS.2 e.symm).1]
  obtain ⟨m, hm⟩ := exists_int_of_isPreconnected
    (FarFloer.LensSpace.isConnected_sdiff_curves h).isPreconnected
    (hθc.sub (ht.mono fun p hp => ⟨hp.1, hoff hp⟩)) fun p hp => by
      obtain ⟨x, hx, rfl⟩ := hlift hp
      rw [Pi.sub_apply, hθ x hx hp]
      exact hint x hx.1 hx.2
  let T : C(E3, ℝ) := ⟨fun x => L x / (2 * π) - m, by fun_prop⟩
  refine ⟨T, fun x hx hF => ?_, fun x hx hF hxi => ?_⟩
  · obtain ⟨k, hk⟩ := hint x hx hF
    exact ⟨k - m, by
      show L x / (2 * π) - m = _
      push_cast
      linarith⟩
  · have hd : EqOn T (t ∘ G) {x ∈ P | G x ∉ range (γ i)} := by
      refine EqOn.of_subset_closure (s := {x ∈ P | G x ∈ F₀}) (fun x hx => ?_)
        T.continuous.continuousOn ?_ (fun x hx => ⟨hx.1, hoff hx.2⟩) fun x hx => ?_
      · have h1 := hm (G x) hx.2
        rw [Pi.sub_apply, hθ x hx.1 hx.2] at h1
        show L x / (2 * π) - m = t (G x)
        linarith
      · exact ht.comp (h.continuousOn_map.mono fun x hx => hx.1.1) fun x hx => ⟨hx.1.2, hx.2⟩
      · by_cases hx0 : G x ∈ F₀
        · exact subset_closure ⟨hx.1, hx0⟩
        · obtain ⟨j, hj⟩ := mem_iUnion.1 (not_not.1 fun h0 => hx0 ⟨hx.1.2, h0⟩)
          obtain ⟨b, z, hz, rfl⟩ := h.exists_eq_disc_of_mem_curve hx.1.1 hj
          refine closure_mono (fun y hy => ?_) (h.rim_subset_closure (j, b) ⟨z, hz, rfl⟩)
          have hy1 := sphere_subset_closedBall hy.1
          have hyF := (h.mem_iff hy1).2 ⟨hy.1, fun p hp =>
            hy.2 (mem_iUnion.2 ⟨p, image_mono ball_subset_closedBall hp⟩)⟩
          refine ⟨⟨hy1, hyF⟩, hyF, fun hyc => ?_⟩
          obtain ⟨k, hk⟩ := mem_iUnion.1 hyc
          obtain ⟨b', w, hw, rfl⟩ := h.exists_eq_disc_of_mem_curve hy1 hk
          exact hy.2 (mem_iUnion.2 ⟨_, mem_image_of_mem _ (sphere_subset_closedBall hw)⟩)
    exact hd ⟨⟨hx, hF⟩, hxi⟩

/-- **A map to the circle with logarithms on the curves.**  The function `t i` is `0` on one side
of the curve `γ i` and `1` on the other side, and continuous elsewhere; up to integral multiples of
the functions `t i`, the map has a logarithm. -/
theorem exists_angle_of_isBallCut {X ι : Type*} [TopologicalSpace X] [T2Space X] [Fintype ι]
    {U F : Set X} {γ : ι → Circle → X} {G : EuclideanSpace ℝ (Fin 3) → X}
    {d : ι × Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (h : IsBallCut U F (fun i => range (γ i)) G d) (hγ : ∀ i, Continuous (γ i))
    (hγi : ∀ i, Function.Injective (γ i)) {W : X → Circle} (hW : ContinuousOn W F)
    (hlog : ∀ i, ∃ θ : Circle → ℝ, Continuous θ ∧ ∀ z, W (γ i z) = Circle.exp (θ z))
    {t : ι → X → ℝ} (ht : ∀ i, ContinuousOn (t i) (F \ range (γ i)))
    (hnear : ∀ i, ∀ q ∈ range (γ i), ∀ᶠ p in 𝓝[F] q, t i p = 0 ∨ t i p = 1)
    (hjump : ∀ i, ∃ q ∈ range (γ i), (∃ᶠ p in 𝓝[F \ range (γ i)] q, t i p = 0) ∧
      ∃ᶠ p in 𝓝[F \ range (γ i)] q, t i p = 1) :
    ∃ (r : ι → ℤ) (θ : X → ℝ), ContinuousOn θ F ∧
      ∀ p ∈ F, W p = Circle.exp (θ p + 2 * π * ∑ i, r i * t i p) := by
  choose T hTm hT using fun i => exists_extend_of_jump h hγ hγi (ht i) (hnear i)
  obtain ⟨L, hL⟩ := exists_log_over_surface h hγ hγi hW hlog
  set P : Set E3 := {x ∈ closedBall (0 : E3) 1 | G x ∈ F}
  have hP : IsCompact P := isCompact_over_surface h
  have hGP : ContinuousOn G P := h.continuousOn_map.mono fun x hx => hx.1
  have hrim (p) {z} (hz : z ∈ sphere (0 : E2) 1) : d p z ∈ P :=
    ⟨h.disc_mem_closedBall p (sphere_subset_closedBall hz), (h.apply_rim_mem p hz).1⟩
  have hcirc : IsPreconnected (sphere (0 : E2) 1) :=
    isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) 0 1
  have hdc (p) : ContinuousOn (d p) (sphere 0 1) :=
    (h.continuousOn_disc p).mono sphere_subset_closedBall
  -- the values of the twists on the two sides of the curves
  have ha (i b) : ∃ a : ℤ, ∀ z ∈ sphere (0 : E2) 1, T i (d (i, b) z) = a := by
    refine exists_int_of_isPreconnected hcirc ((T i).continuous.comp_continuousOn (hdc _))
      fun z hz => ?_
    obtain ⟨m, hm⟩ := hTm i _ (hrim (i, b) hz).1 (hrim (i, b) hz).2
    rcases (hnear i _ (h.apply_rim_mem (i, b) hz).2).self_of_nhdsWithin
      (h.apply_rim_mem (i, b) hz).1 with h0 | h0
    · exact ⟨m, by rw [hm, h0, zero_add]⟩
    · exact ⟨1 + m, by rw [hm, h0]; push_cast; rfl⟩
  choose a ha using ha
  have hval (i) {s : ℝ} {q} (hq : q ∈ range (γ i))
      (hs : ∃ᶠ p in 𝓝[F \ range (γ i)] q, t i p = s) : ∃ b, (a i b : ℝ) = s := by
    have hC : IsClosed (G '' (P ∩ T i ⁻¹' {s})) :=
      ((hP.inter_right (isClosed_singleton.preimage (T i).continuous)).image_of_continuousOn
        (hGP.mono inter_subset_left)).isClosed
    have hqC : q ∈ G '' (P ∩ T i ⁻¹' {s}) := by
      rw [← hC.closure_eq, mem_closure_iff_frequently]
      refine (frequently_nhdsWithin_iff.1 hs).mono fun p hp => ?_
      obtain ⟨x, hx, rfl⟩ := h.image_eq.ge (h.subset hp.2.1)
      exact ⟨x, ⟨⟨hx, hp.2.1⟩, (hT i x hx hp.2.1 hp.2.2).trans hp.1⟩, rfl⟩
    obtain ⟨x, ⟨hx, hxs⟩, rfl⟩ := hqC
    obtain ⟨b, z, hz, rfl⟩ := h.exists_eq_disc_of_mem_curve hx.1 hq
    exact ⟨b, (ha i b z hz).symm.trans hxs⟩
  have hjump' (i) : (a i true - a i false) ^ 2 = 1 := by
    obtain ⟨q, hq, h0, h1⟩ := hjump i
    obtain ⟨b, hb⟩ := hval i hq h0
    obtain ⟨b', hb'⟩ := hval i hq h1
    norm_cast at hb hb'
    cases b <;> cases b' <;> simp_all
  -- the jumps of the angle
  have hk (i) : ∃ k : ℤ, ∀ z ∈ sphere (0 : E2) 1,
      (L (d (i, true) z) - L (d (i, false) z)) / (2 * π) = k := by
    refine exists_int_of_isPreconnected hcirc (((L.continuous.comp_continuousOn (hdc _)).sub
      (L.continuous.comp_continuousOn (hdc _))).div_const _) fun z hz => ?_
    have e := congrArg W (h.apply_disc i z (sphere_subset_closedBall hz))
    rw [hL _ (hrim (i, true) hz).1 (hrim (i, true) hz).2,
      hL _ (hrim (i, false) hz).1 (hrim (i, false) hz).2] at e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
    exact ⟨m, by rw [hm]; field_simp; ring⟩
  choose k hk using hk
  set r : ι → ℤ := fun i => k i * (a i true - a i false)
  obtain ⟨θ, hθc, hθ⟩ := exists_continuousOn_of_fibres hP hGP (S := F)
    (ψ := fun x => L x - 2 * π * ∑ i, r i * T i x) (by fun_prop)
    (fun p hp => by
      obtain ⟨x, hx, rfl⟩ := h.image_eq.ge (h.subset hp)
      exact ⟨x, ⟨hx, hp⟩, rfl⟩) fun x hx y hy _ e => by
      rcases h.eq_or_of_apply_eq hx.1 hy.1 e with rfl | ⟨i, b, z, hz, rfl, rfl⟩
      · rfl
      have hz' := h.mem_sphere_of_disc_mem hz hx.2
      have hsum : ∑ j, r j * T j (d (i, b) z) - ∑ j, r j * T j (d (i, !b) z) =
          r i * (a i b - a i !b) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp),
          ha i b z hz', ha i (!b) z hz', mul_sub]
        have hj' (b) : G (d (i, b) z) ∉ range (γ j) := disjoint_left.1
          (FarFloer.LensSpace.disjoint_curves_of_isBallCut h hj.symm) (h.apply_rim_mem (i, b) hz').2
        rw [hT j _ hx.1 hx.2 (hj' b), hT j _ hy.1 hy.2 (hj' !b), e, sub_self]
      have h1 := hk i z hz'
      rw [div_eq_iff (by positivity)] at h1
      have h2 : ((a i true : ℝ) - a i false) ^ 2 = 1 := mod_cast hjump' i
      have h3 : (r i : ℝ) = k i * (a i true - a i false) := by push_cast [r]; rfl
      rw [h3] at hsum
      show L (d (i, b) z) - 2 * π * ∑ j, r j * T j (d (i, b) z) =
        L (d (i, !b) z) - 2 * π * ∑ j, r j * T j (d (i, !b) z)
      cases b <;> simp only [Bool.not_true, Bool.not_false] at hsum ⊢
      · linear_combination -h1 - 2 * π * hsum + 2 * π * k i * h2
      · linear_combination h1 - 2 * π * hsum - 2 * π * k i * h2
  refine ⟨r, θ, hθc, fun p hp => ?_⟩
  obtain ⟨x, hx, rfl⟩ := h.image_eq.ge (h.subset hp)
  choose m hm using fun i => hTm i x hx hp
  rw [hθ x ⟨hx, hp⟩ hp, hL x hx hp, Circle.exp_eq_exp]
  refine ⟨∑ i, r i * m i, ?_⟩
  push_cast
  simp only [hm, mul_add, Finset.sum_add_distrib]
  ring

end FurtherProofs.KuperbergFramed
