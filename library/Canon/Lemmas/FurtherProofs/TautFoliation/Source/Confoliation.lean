/-
Confoliations near taut foliations, from changes near the minimal sets.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.MinimalSets
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.Reach
import Canon.Lemmas.FurtherProofs.TautFoliation.Transitive.Cross
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Confoliations near a foliation

Let the form of a Lipschitz foliation be changed near each minimal set so that its contact volume
stays non-negative and a region of positive volume is reached, by curves in the kernel, from an open
set that meets the minimal set.  Every leaf comes to such an open set, so the region is reached from
all points.

## Main definitions

* `FurtherProofs.TautFoliation.IsLocalConfoliation o S α η K U α₁`: the form `α₁` is such a change
  of `α` near the minimal set `K`.

## Main results

* `FurtherProofs.TautFoliation.exists_confoliation_of_isLocalConfoliation`
-/

open Set Filter Manifold Topology.Pseudogroup
open scoped ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3 IsPositiveAt)

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {F : CodimensionFoliation 3 1 M}
  {S : Set (OpenPartialHomeomorph M (Plane × Line))} {Z : (x : M) → TangentSpace (𝓡 3) x}
  {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {γ : ℝ → M} {K : Set M}

/-- The sign of the contact volume near a point only depends on the form near this point. -/
theorem HasNonnegVolumeAt.congr {x : M} (hv : HasNonnegVolumeAt o α x)
    (h : ∀ᶠ y in 𝓝 x, α' y = α y) : HasNonnegVolumeAt o α' x := by
  intro b hb
  filter_upwards [hv b hb, (formInChartB_eventuallyEq h).eventuallyEq_nhds.filter_mono inf_le_left]
    with z h1 h2
  rwa [volumeInChart, h2.extDeriv_eq, h2.self_of_nhds]

/-- A curve in a plaque joins any two of its points between which it is straight. -/
theorem IsLipschitzFoliation.exists_contMDiff (h : IsLipschitzFoliation S Z α)
    {φ : OpenPartialHomeomorph M (Plane × Line)} (hφ : φ ∈ S) {p q : Plane} {s : Line}
    (hpq : ∀ u ∈ segment ℝ p q, (u, s) ∈ φ.target) :
    ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 c ∧ c 0 = φ.symm (p, s) ∧ c 1 = φ.symm (q, s) ∧
      ∀ t, (∃ u ∈ segment ℝ p q, c t = φ.symm (u, s)) ∧
        α (c t) (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ)) = 0 := by
  let g : ℝ → Plane := fun t => AffineMap.lineMap p q (Real.smoothTransition t)
  have hg : ContDiff ℝ 1 g := by
    have : g = fun t => Real.smoothTransition t • (q - p) + p := funext fun t =>
      AffineMap.lineMap_apply_module' p q _
    rw [this]
    exact (Real.smoothTransition.contDiff.smul contDiff_const).add contDiff_const
  have hgs : ∀ t, g t ∈ segment ℝ p q := fun t => by
    rw [segment_eq_image_lineMap]
    exact ⟨_, ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩, rfl⟩
  have h1 : ∀ t, ContMDiffAt 𝓘(ℝ, Plane) (𝓡 3) 1 (fun u => φ.symm (u, s)) (g t) := fun t =>
    (h.contMDiffAt_plaque φ hφ _ (hpq _ (hgs t))).of_le (by simp)
  refine ⟨fun t => φ.symm (g t, s), fun t => (h1 t).comp t hg.contMDiff.contMDiffAt, ?_, ?_,
    fun t => ⟨⟨g t, hgs t, rfl⟩, ?_⟩⟩
  · simp [g]
  · simp [g]
  · have h2 := mfderiv_comp t ((h1 t).mdifferentiableAt one_ne_zero)
      (hg.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero)
    refine Eq.trans ?_ (h.apply_plaque φ hφ _ (hpq _ (hgs t))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) g t (1 : ℝ)))
    exact congrArg (α (φ.symm (g t, s))) (funext fun _ => DFunLike.congr_fun h2 (1 : ℝ))

omit [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M] in
/-- The points of a box of a flow atlas at the same height are in one leaf. -/
theorem IsFlowAtlas.mem_leaf (hS : IsFlowAtlas F S) {φ : OpenPartialHomeomorph M (Plane × Line)}
    (hφ : φ ∈ S) {x y : M} (hx : x ∈ φ.source) (hy : y ∈ φ.source) (h : (φ y).2 = (φ x).2) :
    y ∈ leaf F x := by
  obtain ⟨a, b, r, -, ht⟩ := hS.target_eq φ hφ
  have hb : Metric.ball (a, b) r = φ.target := by rw [ht, ball_prod_same]
  exact mem_leaf_of_mem_box (hS.subset hφ) hb.subset hx hy (hb ▸ φ.map_source hx)
    (hb ▸ φ.map_source hy) h

omit [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M] in
/-- A loop in a leaf is in each minimal set whose points are moved by the holonomy near the
loop. -/
theorem IsLeafLoop.range_subset [T2Space M] (hS : IsFlowAtlas F S) (hγ : IsLeafLoop S γ)
    (hK : IsMinimalSet F K) (hm : MovesNear S K γ) : range γ ⊆ K := by
  have h0 : γ 0 ∈ K := by
    rw [← hK.isClosed.closure_eq, mem_closure_iff_nhds]
    intro W hW
    have hV : {p : M × M | p.1 = γ 0 → p.2 ∈ W} ∈ 𝓝ˢ (diagonal M) := by
      rw [mem_nhdsSet_iff_forall]
      rintro ⟨x, _⟩ ⟨⟩
      by_cases hx : x = γ 0
      · exact mem_of_superset (prod_mem_nhds univ_mem (hx ▸ hW)) fun p hp _ => hp.2
      · exact mem_of_superset (continuous_fst.continuousAt.preimage_mem_nhds
          (isOpen_ne.mem_nhds hx)) fun p hp h => absurd h hp
    obtain ⟨Γ, hΓ, hΓK, -⟩ := hm _ hV
    obtain ⟨φ, -, h⟩ := hΓ 0 (left_mem_Icc.2 zero_le_one)
    obtain ⟨-, h2, h3, -, h5⟩ := h.self_of_nhdsWithin (left_mem_Icc.2 zero_le_one)
    have h6 := h5 _ (right_mem_segment ℝ _ _) rfl
    rw [← h3, Prod.mk.eta, φ.left_inv h2] at h6
    exact ⟨Γ 0, h6, hΓK⟩
  have h1 : IsLocallyConstant fun t => leaf F (γ t) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
      obtain ⟨φ, hφ, h, -⟩ := hγ.exists_chart t
      filter_upwards [h] with s hs
      exact leaf_eq_of_mem (hS.mem_leaf hφ h.self_of_nhds.1 hs.1 hs.2)
  rintro _ ⟨t, rfl⟩
  rw [← hK.closure_leaf _ h0, ← h1.apply_eq_of_preconnectedSpace t 0]
  exact subset_closure (mem_leaf_self F _)

/-- The form `α₁` is a change of the form `α` near the minimal set `K` of a foliation with the flow
atlas `S`: it is equal to `α` off a closed subset of `U`, its contact volume is non-negative, and an
open set `N` that meets `K` is contained in all sets that contain the points of positive volume and
are left by no curve in the kernel of `α₁`, run backwards.  Off `N` the leaves stay as they are. -/
structure IsLocalConfoliation (o : Manifold.Orientation (𝓡 3) M)
    (S : Set (OpenPartialHomeomorph M (Plane × Line)))
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) (K U : Set M)
    (α₁ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop where
  exists_isClosed : ∃ C ⊆ U, IsClosed C ∧ ∀ x ∉ C, α₁ x = α x
  isLipschitzAt : ∀ x, IsLipschitzAt α₁ x
  hasNonnegVolumeAt : ∀ x, HasNonnegVolumeAt o α₁ x
  isPositiveAt : ∀ x, IsPositiveAt o
    (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α₁ η) x
  exists_isOpen : ∃ N, IsOpen N ∧ (K ∩ N).Nonempty ∧
    (∀ x ∉ N, ∀ φ ∈ S, x ∈ φ.source → ∀ᶠ y in 𝓝 x, (φ y).2 = (φ x).2 → α₁ y = α y) ∧
    ∀ R : Set M, (∀ x ∈ U, HasPositiveVolumeAt o α₁ x → x ∈ R) →
      (∀ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 c → (∀ t, c t ∈ U) →
        (∀ t, α₁ (c t) (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ)) = 0) → c 1 ∈ R → c 0 ∈ R) →
      N ⊆ R

/-- A form with a positive product does not vanish. -/
theorem ne_zero_of_isPositiveAt {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} {x : M}
    (h : IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α η) x) :
    α x ≠ 0 := fun h0 => by
  obtain ⟨b, hb⟩ := GaugeAnalysis.ContactExistence.exists_positive_basis o x
  refine (h b hb).ne' ((Manifold.wedgeOne_apply _ _ _ x _).trans ?_)
  simp [h0]

/-- **From changes near the minimal sets to a confoliation.**  Let the form of a Lipschitz foliation
have a local change near each minimal set.  Then the form with all these changes has a non-negative
contact volume, and from every point a chain of steps in its kernel leads to a point of positive
volume. -/
theorem exists_confoliation_of_isLocalConfoliation [T2Space M] [CompactSpace M]
    (hS : IsFlowAtlas F S) (h : IsLipschitzFoliation S Z α) (hfin : {K | IsMinimalSet F K}.Finite)
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hK : ∀ K, IsMinimalSet F K → ∀ U, IsOpen U → K ⊆ U →
      ∃ α₁, IsLocalConfoliation o S α η K U α₁) :
    ∃ α₁ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, (∀ x, IsLipschitzAt α₁ x) ∧
      (∀ x, HasNonnegVolumeAt o α₁ x) ∧
      (∀ x, IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α₁ η) x) ∧
      ∀ x, ∃ y, Relation.ReflTransGen (IsLegendrianStep α₁) x y ∧ HasPositiveVolumeAt o α₁ y := by
  obtain ⟨V, hV, hVd⟩ := exists_disjoint_neighbourhoods hfin
  choose! A hA using fun K hK' => hK K hK' (V K) (hV K hK').1 (hV K hK').2
  choose! C hCV hC hCA using fun K hK' => (hA K hK').exists_isClosed
  choose! N hN hKN hNA hNR using fun K hK' => (hA K hK').exists_isOpen
  classical
  let α₁ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ := fun x =>
    if h : ∃ K, IsMinimalSet F K ∧ x ∈ V K then A h.choose x else α x
  have h1 : ∀ K, IsMinimalSet F K → ∀ x ∈ V K, α₁ x = A K x := fun K hK' x hx => by
    have h : ∃ K, IsMinimalSet F K ∧ x ∈ V K := ⟨K, hK', hx⟩
    have h2 : h.choose = K := hVd.elim_set h.choose_spec.1 hK' x h.choose_spec.2 hx
    exact (dif_pos h).trans (by rw [h2])
  have h2 : ∀ x, (∀ K, IsMinimalSet F K → x ∉ C K) → α₁ x = α x := fun x hx => by
    by_cases h : ∃ K, IsMinimalSet F K ∧ x ∈ V K
    · obtain ⟨K, hK', hxK⟩ := h
      rw [h1 K hK' x hxK, hCA K hK' x (hx K hK')]
    · exact dif_neg h
  -- near each point the form is one of the local changes
  have hloc : ∀ x, ∃ K, IsMinimalSet F K ∧ ∀ᶠ y in 𝓝 x, α₁ y = A K y := fun x => by
    by_cases hx : ∃ K, IsMinimalSet F K ∧ x ∈ V K
    · obtain ⟨K, hK', hxK⟩ := hx
      exact ⟨K, hK', mem_of_superset ((hV K hK').1.mem_nhds hxK) (h1 K hK')⟩
    · push Not at hx
      obtain ⟨K, hK', -⟩ := exists_isMinimalSet_subset_closure F x
      have h3 : ∀ᶠ y in 𝓝 x, ∀ K ∈ {K | IsMinimalSet F K}, y ∉ C K :=
        (eventually_all_finite hfin).2 fun K hK' =>
          (hC K hK').isOpen_compl.mem_nhds fun h => hx K hK' (hCV K hK' h)
      exact ⟨K, hK', h3.mono fun y hy => (h2 y hy).trans (hCA K hK' y (hy K hK')).symm⟩
  have hl : ∀ x, IsLipschitzAt α₁ x := fun x => by
    obtain ⟨K, hK', h⟩ := hloc x
    exact ((hA K hK').isLipschitzAt x).congr h
  have hp : ∀ x, IsPositiveAt o
      (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α₁ η) x := fun x b hb => by
    obtain ⟨K, hK', h⟩ := hloc x
    rw [Manifold.wedgeOne_congr _ h.self_of_nhds rfl]
    exact (hA K hK').isPositiveAt x b hb
  refine ⟨α₁, hl, fun x => ?_, hp, ?_⟩
  · obtain ⟨K, hK', h⟩ := hloc x
    exact ((hA K hK').hasNonnegVolumeAt x).congr h
  -- the points from which a point of positive volume is reached
  set R := {x | ∃ y, Relation.ReflTransGen (IsLegendrianStep α₁) x y ∧ HasPositiveVolumeAt o α₁ y}
  have hR : ∀ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 c →
      (∀ t, α₁ (c t) (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ)) = 0) → c 1 ∈ R → c 0 ∈ R :=
    fun c hc hcα ⟨y, h3, h4⟩ => by
      obtain ⟨y, h3, h4⟩ := exists_reflTransGen_of_contMDiff hl
        (fun x => ne_zero_of_isPositiveAt (hp x)) hc (fun t _ => hcα t)
        (P := {y | HasPositiveVolumeAt o α₁ y})
        (isOpen_iff_eventually.2 fun y hy => hy.eventually hl) ⟨y, h4, h3⟩
      exact ⟨y, h4, h3⟩
  have hNR' : ∀ K, IsMinimalSet F K → N K ⊆ R := fun K hK' =>
    hNR K hK' R (fun x hx hv => ⟨x, .refl, hv.congr
      (mem_of_superset ((hV K hK').1.mem_nhds hx) (h1 K hK'))⟩)
      fun c hc hcV hcα => hR c hc fun t => by rw [h1 K hK' _ (hcV t)]; exact hcα t
  intro x
  obtain ⟨K, hK', y, hy, hyN⟩ := exists_leaf_meets (fun K hK' => ⟨hN K hK', hKN K hK'⟩) x
  refine (eq_of_mem_leaf (D := (· ∈ R)) (fun φ hφ z hz => ?_) hy).mp (hNR' K hK' hyN)
  by_cases hzN : ∃ K, IsMinimalSet F K ∧ z ∈ N K
  · obtain ⟨K, hK', hzN⟩ := hzN
    filter_upwards [(hN K hK').mem_nhds hzN] with w hw _
    exact propext ⟨fun _ => hNR' K hK' hzN, fun _ => hNR' K hK' hw⟩
  -- off these open sets the plaques stay in the kernel
  obtain ⟨ψ, hψ, hzψ⟩ := hS.exists_mem_source z
  have h3 : ∀ᶠ y in 𝓝 z, (ψ y).2 = (ψ z).2 → α₁ y = α y := by
    obtain ⟨K, hK', h⟩ := hloc z
    filter_upwards [h, hNA K hK' z (fun h => hzN ⟨K, hK', h⟩) ψ hψ hzψ] with y h4 h5 h6
    rw [h4, h5 h6]
  have h4 : ∀ᶠ p in 𝓝 (ψ z), p ∈ ψ.target ∧ (p.2 = (ψ z).2 → α₁ (ψ.symm p) = α (ψ.symm p)) := by
    have h5 := ψ.continuousAt_symm (ψ.map_source hzψ)
    rw [ContinuousAt, ψ.left_inv hzψ] at h5
    filter_upwards [ψ.open_target.mem_nhds (ψ.map_source hzψ), h5.eventually h3] with p h6 h7
    rw [ψ.right_inv h6] at h7
    exact ⟨h6, h7⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 h4
  have key : ∀ a ∈ ψ.source, ∀ b ∈ ψ.source, ψ a ∈ Metric.ball (ψ z) r →
      ψ b ∈ Metric.ball (ψ z) r → (ψ a).2 = (ψ z).2 → (ψ b).2 = (ψ z).2 → a ∈ R → b ∈ R := by
    intro a ha b hb har hbr ha2 hb2 haR
    have hseg : ∀ u ∈ segment ℝ (ψ b).1 (ψ a).1, (u, (ψ z).2) ∈ Metric.ball (ψ z) r := by
      intro u hu
      rw [← Prod.mk.eta (p := ψ z), ← ball_prod_same] at har hbr ⊢
      exact ⟨(convex_ball _ r).segment_subset hbr.1 har.1 hu, Metric.mem_ball_self hr⟩
    obtain ⟨c, hc, hc0, hc1, hcα⟩ := h.exists_contMDiff hψ fun u hu => (hball _ (hseg u hu)).1
    rw [← hb2, Prod.mk.eta, ψ.left_inv hb] at hc0
    rw [← ha2, Prod.mk.eta, ψ.left_inv ha] at hc1
    rw [← hc0]
    refine hR c hc (fun t => ?_) (hc1 ▸ haR)
    obtain ⟨⟨u, hu, hut⟩, h5⟩ := hcα t
    rw [show α₁ (c t) = α (c t) by rw [hut]; exact (hball _ (hseg u hu)).2 rfl]
    exact h5
  obtain ⟨g, -, he⟩ := eventually_snd_transition hφ (hS.subset hψ) hz hzψ
  filter_upwards [he, ψ.open_source.mem_nhds hzψ,
    (ψ.continuousAt hzψ).eventually (Metric.ball_mem_nhds _ hr)] with w h5 h6 h7 h8
  rw [h8, ← he.self_of_nhds] at h5
  exact propext ⟨key w h6 z hzψ h7 (Metric.mem_ball_self hr) h5 rfl,
    key z hzψ w h6 (Metric.mem_ball_self hr) h7 rfl h5⟩

end FurtherProofs.TautFoliation
