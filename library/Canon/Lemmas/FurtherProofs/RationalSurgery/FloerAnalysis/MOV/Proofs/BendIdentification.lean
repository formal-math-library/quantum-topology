/-
The surface of a bend without its two ovals is the surface of the side without a point.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendOvals
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotBends
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.LevelDiffeo
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.Manifold.DenseComplImage
import Canon.Lemmas.Manifold.FiniteComplementJoined
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Heegaard.Stable.BendStabilisation

/-!
# The identification of the two surfaces of a bend

In the chart of a bend the bijection of the level models, extended by the identity, carries the
frontier of the side without the centre onto that of the bend without the two ovals, which cross
transversally in one point. So a surface on the one frontier without a point is diffeomorphic,
preserving orientation, to a surface on the other without two circles.

## Main results

* `FloerAnalysis.MOV.exists_bendIdentification`.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV
open FurtherProofs.RationalSurgery
open Canon Canon.BirthModel _root_.Bridge.Stable FurtherProofs.RationalSurgery.Bridge.Stable
  BendLevel

attribute [local instance] finrank_real_complex_fact'

variable {M : ClosedOrientedManifold 3} {K U V : Set M.carrier}
  {ψ : OpenPartialHomeomorph M.carrier Space} {f g : Space → Space} {P Q : Set Space}

/-- An open connected subset of a surface stays connected without a point. -/
theorem isPreconnected_sdiff_singleton {S : Type*} [TopologicalSpace S] [T1Space S]
    [ChartedSpace ℂ S] {C : Set S} (hC : IsOpen C) (hCc : IsPreconnected C) (p : S) :
    IsPreconnected (C \ {p}) := by
  let O : TopologicalSpace.Opens S := ⟨C, hC⟩
  have : PreconnectedSpace O := Subtype.preconnectedSpace hCc
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; norm_num
  have hfin : (Subtype.val ⁻¹' {p} : Set O).Finite :=
    (finite_singleton p).preimage Subtype.val_injective.injOn
  have h : IsPreconnected (Subtype.val ⁻¹' {p} : Set O)ᶜ := by
    rcases (Subtype.val ⁻¹' {p} : Set O)ᶜ.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h]; exact isPreconnected_empty
    · exact (isPathConnected_iff.2 ⟨⟨x, hx⟩, fun u hu v hv => Manifold.joinedIn_compl_finite hrank
        hfin hu hv (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)⟩).isConnected
          |>.isPreconnected
  have himg : Subtype.val '' (Subtype.val ⁻¹' {p} : Set O)ᶜ = C \ {p} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w.2, hw⟩
    · rintro ⟨hz, hzp⟩; exact ⟨⟨z, hz⟩, hzp, rfl⟩
  rw [← himg]
  exact h.image _ continuous_subtype_val.continuousOn

/-- Outside the core of the chart of a bend the side and the bend agree nearby. -/
theorem IsBendChart.eventually_mem_iff (h : IsBendChart K U V ψ) {x : M.carrier}
    (hx : x ∈ ψ.source → 46 < ‖ψ x‖) : ∀ᶠ y in 𝓝 x, y ∈ V ↔ y ∈ U := by
  obtain ⟨-, hball, hin, hout, -⟩ := h
  have h46 : closedBall (0 : Space) 46 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball
  have hxC : x ∉ ψ.symm '' closedBall 0 46 := by
    rintro ⟨p, hp, rfl⟩
    have := hx (ψ.map_target (h46 hp))
    rw [ψ.right_inv (h46 hp)] at this
    exact absurd (mem_closedBall_zero_iff.1 hp) (not_le.2 this)
  filter_upwards [((isCompact_closedBall (0 : Space) 46).image_of_continuousOn
    (ψ.continuousOn_symm.mono h46)).isClosed.isOpen_compl.mem_nhds hxC] with y hy
  exact mem_iff_of_notMem_core hin hout fun hys => le_of_not_gt fun hlt =>
    hy ⟨ψ y, mem_closedBall_zero_iff.2 hlt.le, ψ.left_inv hys⟩

/-- Outside the core the two frontiers agree. -/
theorem IsBendChart.mem_frontier_iff (h : IsBendChart K U V ψ) {x : M.carrier}
    (hx : x ∈ ψ.source → 46 < ‖ψ x‖) : x ∈ frontier V ↔ x ∈ frontier U := by
  have he := h.eventually_mem_iff hx
  simp only [frontier, Set.mem_sdiff, mem_closure_iff_frequently, mem_interior_iff_mem_nhds]
  exact and_congr (frequently_congr he)
    (not_congr ⟨fun hm => by filter_upwards [hm, he] with y h₁ h₂ using h₂.1 h₁,
      fun hm => by filter_upwards [hm, he] with y h₁ h₂ using h₂.2 h₁⟩)

/-- In the chart of a bend the frontiers of the two sets are the two levels. -/
theorem IsBendChart.mem_frontier_levels (h : IsBendChart K U V ψ) (hU : IsFlatSide U)
    {x : M.carrier} (hx : x ∈ ψ.source) :
    (x ∈ frontier U ↔ ψ x ∈ flatLevel) ∧ (x ∈ frontier V ↔ ψ x ∈ bentLevel) := by
  obtain ⟨hψ, hball, hin, hout, -⟩ := h
  have hV : IsFlatSide V := hU.of_isBend ⟨ψ, hψ, hball, hin, hout⟩
  refine ⟨mem_frontier_iff_flat hψ (fun z hz => (hin z hz).1) hx, ?_⟩
  rw [hV.isOpen.frontier_eq, Set.mem_sdiff,
    mem_closure_iff_nonpos hψ (contDiff_height 1 (-1) 0) (fun p hp => fderiv_height_ne_zero hp)
      (fun z hz => (hin z hz).2) hx, (hin x hx).2, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

open Classical in
/-- A map of space which is the identity far out, read in a chart and extended by the
identity. -/
def chartMap (ψ : OpenPartialHomeomorph M.carrier Space) (f : Space → Space) (x : M.carrier) :
    M.carrier :=
  if x ∈ ψ.source ∧ ‖ψ x‖ ≤ 80 then ψ.symm (f (ψ x)) else x

/-- Mutually inverse maps of two levels, the identity far out, keep the ball of radius `80`. -/
theorem norm_le_of_inverse (hinv : ∀ p ∈ P, g (f p) = p) (hmaps : ∀ p ∈ P, f p ∈ Q)
    (hg : ∀ p ∈ Q, 5000 ≤ ‖p‖ ^ 2 → g p = p) {p : Space} (hp : p ∈ P) (hn : ‖p‖ ≤ 80) :
    ‖f p‖ ≤ 80 := by
  by_contra! h
  have h1 := hg _ (hmaps p hp) (by nlinarith)
  rw [hinv p hp] at h1
  exact absurd (h1 ▸ h) (not_lt.2 hn)

/-- The chart map sends a point of one frontier to the other, with inverse the chart map of the
inverse. -/
theorem chartMap_spec (hball : closedBall (0 : Space) 128 ⊆ ψ.target)
    (hinv : ∀ p ∈ P, g (f p) = p) (hmaps : ∀ p ∈ P, f p ∈ Q)
    (hg : ∀ p ∈ Q, 5000 ≤ ‖p‖ ^ 2 → g p = p) {X Y : Set M.carrier}
    (hX : ∀ z ∈ ψ.source, z ∈ X → ψ z ∈ P) (hY : ∀ z ∈ ψ.source, ψ z ∈ Q → z ∈ Y)
    (hXY : ∀ z, (z ∈ ψ.source → 80 < ‖ψ z‖) → z ∈ X → z ∈ Y) {x : M.carrier} (hx : x ∈ X) :
    chartMap ψ f x ∈ Y ∧ chartMap ψ g (chartMap ψ f x) = x ∧
      (chartMap ψ f x ∈ ψ.source → ψ (chartMap ψ f x) ∈ Q ∨ 80 < ‖ψ (chartMap ψ f x)‖) := by
  by_cases hc : x ∈ ψ.source ∧ ‖ψ x‖ ≤ 80
  · have hp := hX x hc.1 hx
    have hn := norm_le_of_inverse hinv hmaps hg hp hc.2
    have ht : f (ψ x) ∈ ψ.target := hball (mem_closedBall_zero_iff.2 (by linarith))
    have e : chartMap ψ f x = ψ.symm (f (ψ x)) := if_pos hc
    have hs := ψ.map_target ht
    rw [e]
    refine ⟨hY _ hs (by rw [ψ.right_inv ht]; exact hmaps _ hp), ?_,
      fun _ => .inl (by rw [ψ.right_inv ht]; exact hmaps _ hp)⟩
    rw [chartMap, if_pos ⟨hs, by rwa [ψ.right_inv ht]⟩, ψ.right_inv ht, hinv _ hp,
      ψ.left_inv hc.1]
  · have e : chartMap ψ f x = x := if_neg hc
    rw [e]
    exact ⟨hXY x (fun hs => not_le.1 fun h => hc ⟨hs, h⟩) hx, if_neg hc,
      fun hs => .inr (not_le.1 fun h => hc ⟨hs, h⟩)⟩

/-- Far out in the chart and outside it the chart map is the identity on the level. -/
theorem chartMap_eq_self (hg : ∀ p ∈ P, 5000 ≤ ‖p‖ ^ 2 → f p = p) {x : M.carrier}
    (hx : x ∈ ψ.source → ψ x ∈ P ∧ 71 ≤ ‖ψ x‖) : chartMap ψ f x = x := by
  unfold chartMap
  split_ifs with hc
  · obtain ⟨hp, hn⟩ := hx hc.1
    rw [hg _ hp (by nlinarith), ψ.left_inv hc.1]
  · rfl

/-- Along a surface in the first frontier the chart map is smooth. -/
theorem contMDiffOn_chartMap {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier)
    (hball : closedBall (0 : Space) 128 ⊆ ψ.target) (hinv : ∀ p ∈ P, g (f p) = p)
    (hmaps : ∀ p ∈ P, f p ∈ Q) (hg : ∀ p ∈ Q, 5000 ≤ ‖p‖ ^ 2 → g p = p)
    (hf : ∀ p ∈ P, 5000 ≤ ‖p‖ ^ 2 → f p = p)
    (hloc : ∀ p ∈ P, ∃ O F, IsOpen O ∧ p ∈ O ∧ ContDiffOn ℝ ∞ F O ∧ EqOn f F (O ∩ P))
    {e : S → M.carrier} (he : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e) {A : Set S} (hA : IsOpen A)
    (hP : ∀ x ∈ A, e x ∈ ψ.source → ψ (e x) ∈ P) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (chartMap ψ f ∘ e) A := fun x hx => by
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases hc : e x ∈ ψ.source ∧ ‖ψ (e x)‖ < 80
  · have hpx := hP x hx hc.1
    obtain ⟨O, F, hO, hxO, hF, hEq⟩ := hloc _ hpx
    have hn : ‖f (ψ (e x))‖ ≤ 80 := norm_le_of_inverse hinv hmaps hg hpx hc.2.le
    have hFt : F (ψ (e x)) ∈ ψ.target := by
      rw [← hEq ⟨hxO, hpx⟩]
      exact hball (mem_closedBall_zero_iff.2 (by linarith))
    have hsm : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun y => ψ.symm (F (ψ (e y)))) x :=
      ((contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt (ψ.open_target.mem_nhds hFt)).comp x
        ((hF.contDiffAt (hO.mem_nhds hxO)).contMDiffAt.comp x
          ((contMDiffAt_of_mem_maximalAtlas hψ hc.1).comp x (he x)))
    refine hsm.congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ y in 𝓝 (e x), y ∈ ψ.source ∧ ψ y ∈ O ∧ ‖ψ y‖ < 80 :=
      (ψ.open_source.eventually_mem hc.1).and
        (((ψ.continuousAt hc.1).eventually (hO.eventually_mem hxO)).and
          ((ψ.continuousAt hc.1).norm.eventually (eventually_lt_nhds hc.2)))
    filter_upwards [(he.continuous.continuousAt).eventually h1, hA.mem_nhds hx]
      with y ⟨hys, hyO, hyn⟩ hyA
    show chartMap ψ f (e y) = _
    rw [chartMap, if_pos ⟨hys, hyn.le⟩, hEq ⟨hyO, hP y hyA hys⟩]
  · refine (he x).congr_of_eventuallyEq ?_
    have hxC : e x ∉ ψ.symm '' closedBall 0 71 := by
      rintro ⟨p, hp, hpe⟩
      have ht := hball (closedBall_subset_closedBall (by norm_num) hp)
      refine hc ⟨hpe ▸ ψ.map_target ht, ?_⟩
      rw [← hpe, ψ.right_inv ht]
      linarith [mem_closedBall_zero_iff.1 hp]
    have hcl : IsClosed (ψ.symm '' closedBall (0 : Space) 71) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono
        ((closedBall_subset_closedBall (by norm_num)).trans hball))).isClosed
    filter_upwards [(he.continuous.continuousAt).eventually (hcl.isOpen_compl.eventually_mem hxC),
      hA.mem_nhds hx] with y hy hyA
    exact chartMap_eq_self hf fun hys => ⟨hP y hyA hys,
      le_of_not_gt fun h => hy ⟨ψ (e y), mem_closedBall_zero_iff.2 h.le, ψ.left_inv hys⟩⟩

/-- A circle through which the chart reads a loop of the model is smoothly embedded, and its
velocity is carried to the derivative of that loop. -/
theorem isSmoothEmbedding_of_loop {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier) {e : S → M.carrier}
    (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ e) {σ : ℝ} {i : Fin 3}
    (h : i = 1 ∧ σ = 1 ∨ i = 2 ∧ σ = -1) (ht : ∀ u, ovalLoop σ i u ∈ ψ.target) {c : Circle → S}
    (hc : ∀ u, e (c u) = ψ.symm (ovalLoop σ i u)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧
      ∀ D, HasDerivAt (fun θ => ovalLoop σ i (-1 * Circle.exp θ)) D 0 →
        mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (ψ ∘ e) (c (-1)) (HeegaardFloer.velocity c (-1)) = D := by
  have hσ : σ ^ 2 = 1 := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hi : i ≠ 0 := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hloop := contMDiff_ovalLoop σ i
  have hsm : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c := contMDiff_of_smoothEmbedding_comp he (by
    rw [show e ∘ c = fun u => ψ.symm (ovalLoop σ i u) from funext hc]
    exact (contMDiffOn_symm_of_mem_maximalAtlas hψ).comp_contMDiff hloop ht)
  have hsrc : ∀ u, e (c u) ∈ ψ.source := fun u => hc u ▸ ψ.map_target (ht u)
  have hread : ∀ u, ψ (e (c u)) = ovalLoop σ i u := fun u => by rw [hc, ψ.right_inv (ht u)]
  have hd : ∀ u, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (ψ ∘ e) (c u) := fun u =>
    ((contMDiffAt_of_mem_maximalAtlas hψ (hsrc u)).comp (c u)
      (he.contMDiff (c u))).mdifferentiableAt (by simp)
  refine ⟨Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hsm
    (fun u v huv => injective_ovalLoop hσ hi (by rw [← hread u, huv, hread v])) fun u => ?_,
    fun D hD => ?_⟩
  · have h1 : mfderiv (𝓡 1) (𝓡 3) (ovalLoop σ i) u =
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (ψ ∘ e) (c u)).comp (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) c u) := by
      rw [← mfderiv_comp u (hd u) (hsm.mdifferentiable (by simp) u),
        show (ψ ∘ e) ∘ c = ovalLoop σ i from funext hread]
    have h2 : Injective (mfderiv (𝓡 1) (𝓡 3) (ovalLoop σ i) u) := by
      have hco : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun v : Circle => (v : ℂ)) u :=
        (contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) u
      rw [show ovalLoop σ i = ovalDisc σ i ∘ fun v : Circle => (v : ℂ) from rfl,
        mfderiv_comp u ((contDiff_ovalDisc σ i).differentiable (by simp) _).mdifferentiableAt hco,
        mfderiv_eq_fderiv]
      exact (fderiv_ovalDisc_injective hσ hi (Circle.norm_coe u).le).comp
        (injective_mvfderiv_subtypeVal_sphere u)
    rw [h1] at h2
    exact fun v w hvw => h2 (congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (ψ ∘ e) (c u)) hvw)
  · rw [velocity_eq_mfderiv (mdifferentiableAt_angle hsm (-1) 0)]
    have hm := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (f := fun θ => c (-1 * Circle.exp θ)) (g := ψ ∘ e) 0
      (by rw [Circle.exp_zero, mul_one]; exact hd (-1)) (mdifferentiableAt_angle hsm (-1) 0)
    have hfun : (ψ ∘ e) ∘ (fun θ => c (-1 * Circle.exp θ)) =
        fun θ => ovalLoop σ i (-1 * Circle.exp θ) := funext fun θ => hread _
    rw [hfun, mfderiv_eq_fderiv, hD.hasFDerivAt.fderiv, Circle.exp_zero, mul_one] at hm
    exact (DFunLike.congr_fun hm (1 : ℝ)).symm.trans (one_smul ℝ D)

/-- A circle smoothly embedded in a surface, without a closed set, lies in the closure of the
complement of the two. -/
theorem sdiff_subset_closure_compl {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {c : Circle → S} (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {A : Set S}
    (hA : IsClosed A) : range c \ A ⊆ closure (A ∪ range c)ᶜ := by
  intro y hy
  rw [mem_closure_iff_nhds]
  intro N hN
  set φ := chartAt ℂ y
  have hdense := Manifold.dense_compl_image_of_contMDiffOn (I := 𝓡 1)
    (φ.open_source.preimage hc.continuous)
    ((((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞)).comp hc.contMDiffOn fun u hu => hu).of_le
      (by simp)) : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℂ) 1 (φ ∘ c) (c ⁻¹' φ.source))
    (by simp [Complex.finrank_real_complex])
  set W := φ.source ∩ (interior N ∩ Aᶜ)
  have hW : IsOpen W := φ.open_source.inter (isOpen_interior.inter hA.isOpen_compl)
  obtain ⟨w, hw, hwc⟩ := hdense.inter_open_nonempty _
    (φ.isOpen_image_of_subset_source hW inter_subset_left)
    ⟨φ y, y, ⟨mem_chart_source ℂ y, mem_interior_iff_mem_nhds.2 hN, hy.2⟩, rfl⟩
  obtain ⟨z, hz, rfl⟩ := hw
  refine ⟨z, interior_subset hz.2.1, ?_⟩
  rintro (h | ⟨u, rfl⟩)
  · exact hz.2.2 h
  · exact hwc ⟨u, hz.1, rfl⟩

/-- The surface of a side without the centre of a bend is identified, preserving orientation,
with the surface of the bend without two circles crossing once, which the chart reads as the
ovals. -/
theorem exists_bendIdentification (hU : IsFlatSide U) (h : IsBendChart K U V ψ)
    {S₀ : Type} [TopologicalSpace S₀] [ChartedSpace ℂ S₀] [RiemannSurface S₀] [CompactSpace S₀]
    [ConnectedSpace S₀] {e : S₀ → M.carrier} (hemb₀ : Topology.IsEmbedding e)
    (hsm₀ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e)
    (himm₀ : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) e x)) (hr₀ : range e = frontier U)
    (hor₀ : ∀ (x : S₀) (v : EuclideanSpace ℝ (Fin 3)),
      (∃ G : M.carrier → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G (e x) ∧
        (∀ᶠ y in 𝓝 (e x), y ∈ U ↔ G y < 0) ∧
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) G (e x) v) →
      IsPositiveFrame (M.orientation.orient (e x)) fun i =>
        ![differential 𝓘(ℝ, ℂ) (𝓡 3) e x 1, differential 𝓘(ℝ, ℂ) (𝓡 3) e x Complex.I, v]
          (Fin.cast finrank_euclideanSpace_fin i))
    {S : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S]
    {e' : S → M.carrier}
    (hemb : Topology.IsEmbedding e') (hsm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e')
    (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) e' x)) (hr : range e' = frontier V)
    (hor : ∀ (x : S) (v : EuclideanSpace ℝ (Fin 3)),
      (∃ G : M.carrier → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G (e' x) ∧
        (∀ᶠ y in 𝓝 (e' x), y ∈ V ↔ G y < 0) ∧
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) G (e' x) v) →
      IsPositiveFrame (M.orientation.orient (e' x)) fun i =>
        ![differential 𝓘(ℝ, ℂ) (𝓡 3) e' x 1, differential 𝓘(ℝ, ℂ) (𝓡 3) e' x Complex.I, v]
          (Fin.cast finrank_euclideanSpace_fin i)) :
    ∃ (q : S₀) (φ : OpenPartialHomeomorph S₀ S) (a b : Circle → S) (c : S),
      e q = ψ.symm 0 ∧ φ.source = {q}ᶜ ∧ φ.target = (range a ∪ range b)ᶜ ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm φ.target ∧
      IsOrientationPreservingOn φ φ.source ∧
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a ∧
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b ∧
      (∀ u, e' (a u) = ψ.symm (ovalLoop 1 1 u)) ∧ (∀ u, e' (b u) = ψ.symm (ovalLoop (-1) 2 u)) ∧
      range a ∩ range b = {c} ∧
      (∀ s t, a s = b t → ((starRingEnd ℂ) (HeegaardFloer.velocity a s) *
        HeegaardFloer.velocity b t).im ≠ 0) ∧
      range b \ range a ⊆ closure φ.target ∧
      ∀ x, (e x ∈ ψ.source → 71 ≤ ‖ψ (e x)‖) → x ∈ φ.source ∧ e' (φ x) = e x := by
  have hψ := h.1
  have hball := h.2.1
  obtain ⟨f, g, hf, hg, hgf, hfg, hfl, hgl, hid⟩ := exists_levelMaps
  have := hemb.t2Space
  have := hemb₀.t2Space
  have he : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ e :=
    Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hsm₀ hemb₀.injective himm₀
  have he' : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ e' :=
    Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hsm hemb.injective himm
  have hlev := fun {x} (hx : x ∈ ψ.source) => h.mem_frontier_levels hU hx
  have h0t : (0 : Space) ∈ ψ.target := hball (mem_closedBall_self (by norm_num))
  have h0s := ψ.map_target h0t
  have hot : ∀ p ∈ ovals, p ∈ ψ.target := fun p hp => by
    rw [← ovals_eq] at hp
    rcases hp with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;>
      exact hball (mem_closedBall_zero_iff.2
        ((norm_ovalDisc_le (by norm_num) _ _).trans (by norm_num)))
  -- the centre and the two circles
  obtain ⟨q, hq⟩ : ∃ q, e q = ψ.symm 0 := by
    refine hr₀.ge ((hlev h0s).1.2 ?_)
    rw [ψ.right_inv h0t]
    simp [flatLevel, flat]
  have hb0 : ∀ p ∈ ovals, ∃ y, e' y = ψ.symm p := fun p hp => by
    refine hr.ge ((hlev (ψ.map_target (hot p hp))).2.2 ?_)
    rw [ψ.right_inv (hot p hp)]
    exact hp.1
  have hov : ∀ u, ovalLoop 1 1 u ∈ ovals ∧ ovalLoop (-1) 2 u ∈ ovals := fun u =>
    ⟨ovals_eq ▸ .inl (mem_range_self u), ovals_eq ▸ .inr (mem_range_self u)⟩
  choose a ha using fun u => hb0 _ (hov u).1
  choose b hb using fun u => hb0 _ (hov u).2
  obtain ⟨hae, hav⟩ := isSmoothEmbedding_of_loop hψ he' (.inl ⟨rfl, rfl⟩)
    (fun u => hot _ (hov u).1) ha
  obtain ⟨hbe, hbv⟩ := isSmoothEmbedding_of_loop hψ he' (.inr ⟨rfl, rfl⟩)
    (fun u => hot _ (hov u).2) hb
  -- the maps of the two frontiers
  set X : Set M.carrier := frontier U \ {ψ.symm 0} with hXdef
  set Y : Set M.carrier := frontier V \ ψ.symm '' ovals with hYdef
  have hX : ∀ z ∈ ψ.source, z ∈ X → ψ z ∈ flatLevel \ {0} := fun z hz hzX =>
    ⟨(hlev hz).1.1 hzX.1, fun h0 => hzX.2 ((ψ.left_inv hz).symm.trans (congrArg ψ.symm h0))⟩
  have hY : ∀ z ∈ ψ.source, z ∈ Y → ψ z ∈ bentLevel \ ovals := fun z hz hzY =>
    ⟨(hlev hz).2.1 hzY.1, fun h0 => hzY.2 ⟨_, h0, ψ.left_inv hz⟩⟩
  have hX' : ∀ z ∈ ψ.source, ψ z ∈ flatLevel \ {0} → z ∈ X := fun z hz hp =>
    ⟨(hlev hz).1.2 hp.1, fun h0 => hp.2 (by rw [mem_singleton_iff.1 h0, ψ.right_inv h0t]; rfl)⟩
  have hY' : ∀ z ∈ ψ.source, ψ z ∈ bentLevel \ ovals → z ∈ Y := fun z hz hp =>
    ⟨(hlev hz).2.2 hp.1, fun ⟨p, hp', hpz⟩ => hp.2 (by rwa [← hpz, ψ.right_inv (hot p hp')])⟩
  have hXY : ∀ z, (z ∈ ψ.source → 80 < ‖ψ z‖) → z ∈ X → z ∈ Y := fun z hz hzX =>
    ⟨(h.mem_frontier_iff fun hs => by linarith [hz hs]).2 hzX.1, fun ⟨p, hp, hpz⟩ => by
      have := hz (hpz ▸ ψ.map_target (hot p hp))
      rw [← hpz, ψ.right_inv (hot p hp)] at this
      rw [← ovals_eq] at hp
      rcases hp with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;>
        linarith [norm_ovalDisc_le (by norm_num : (1 : ℝ) ^ 2 = 1) 1 (u : ℂ),
          norm_ovalDisc_le (by norm_num : (-1 : ℝ) ^ 2 = 1) 2 (u : ℂ), this.trans_eq
            (show ‖ovalLoop _ _ u‖ = ‖ovalDisc _ _ (u : ℂ)‖ from rfl)]⟩
  have hYX : ∀ z, (z ∈ ψ.source → 80 < ‖ψ z‖) → z ∈ Y → z ∈ X := fun z hz hzY =>
    ⟨(h.mem_frontier_iff fun hs => by linarith [hz hs]).1 hzY.1, fun h0 => by
      rw [mem_singleton_iff.1 h0, ψ.right_inv h0t, norm_zero] at hz
      linarith [hz h0s]⟩
  have hgid : ∀ p ∈ bentLevel \ ovals, 5000 ≤ ‖p‖ ^ 2 → g p = p :=
    fun p hp hn => (hid p (.inl hp.1) hn).2
  have hfid : ∀ p ∈ flatLevel \ {0}, 5000 ≤ ‖p‖ ^ 2 → f p = p :=
    fun p hp hn => (hid p (.inr hp.1) hn).1
  have hA : ∀ x, x ∉ ({q} : Set S₀) → e x ∈ X := fun x hx =>
    ⟨hr₀ ▸ mem_range_self x, fun h0 => hx (hemb₀.injective (h0.trans hq.symm))⟩
  have hA' : ∀ y, y ∉ range a ∪ range b ↔ e' y ∈ Y := fun y => by
    refine ⟨fun hy => ⟨hr ▸ mem_range_self y, ?_⟩, fun hy => ?_⟩
    · rintro ⟨p, hp, hpy⟩
      rw [← ovals_eq] at hp
      rcases hp with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · exact hy (.inl ⟨u, hemb.injective ((ha u).trans hpy)⟩)
      · exact hy (.inr ⟨u, hemb.injective ((hb u).trans hpy)⟩)
    · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · exact hy.2 ⟨_, (hov u).1, (ha u).symm⟩
      · exact hy.2 ⟨_, (hov u).2, (hb u).symm⟩
  have hcl : IsClosed (range a ∪ range b) :=
    (isCompact_range hae.contMDiff.continuous).isClosed.union
      (isCompact_range hbe.contMDiff.continuous).isClosed
  have specF := fun {z} (hz : z ∈ X) =>
    chartMap_spec hball (fun p hp => hgf hp) hf hgid hX hY' hXY hz
  have specG := fun {z} (hz : z ∈ Y) =>
    chartMap_spec hball (fun p hp => hfg hp) hg hfid hY hX' hYX hz
  obtain ⟨φ, hsrc, htgt, hφ, hφ', hφe⟩ := exists_homeomorph_of_maps he he'
    (isClosed_singleton (x := q)) hcl (F := chartMap ψ f) (G := chartMap ψ g)
    (fun x hx => by
      obtain ⟨y, hy⟩ := hr.ge (specF (hA x hx)).1.1
      exact ⟨y, (hA' y).2 (hy ▸ (specF (hA x hx)).1), hy⟩)
    (fun y hy => by
      obtain ⟨x, hx⟩ := hr₀.ge (specG ((hA' y).1 hy)).1.1
      refine ⟨x, fun h0 => ?_, hx⟩
      rw [mem_singleton_iff.1 h0] at hx
      exact (specG ((hA' y).1 hy)).1.2 (hx.symm.trans hq))
    (fun x hx => (specF (hA x hx)).2.1) (fun y hy => (specG ((hA' y).1 hy)).2.1)
    (contMDiffOn_chartMap hψ hball (fun p hp => hgf hp) hf hgid hfid
      (fun p hp => by
        obtain ⟨O, F, hO, hpO, hF, hEq⟩ := hfl p hp
        exact ⟨O, F, hO, hpO, hF, hEq.mono (inter_subset_inter_right _ sdiff_subset)⟩)
      hsm₀ isClosed_singleton.isOpen_compl fun x hx hs => hX _ hs (hA x hx))
    (contMDiffOn_chartMap hψ hball (fun p hp => hfg hp) hg hfid hgid
      (fun p hp => by
        obtain ⟨O, F, hO, hpO, hF, hEq⟩ := hgl p hp
        exact ⟨O, F, hO, hpO, hF, hEq.mono (inter_subset_inter_right _ sdiff_subset)⟩)
      hsm hcl.isOpen_compl fun y hy hs => hY _ hs ((hA' y).1 hy))
  -- a point far out in the chart gives the orientation
  set p₀ : Space := graphPoint (60, 60)
  have hp₀n : ‖p₀‖ ^ 2 = 7200 := by
    simp [p₀, graphPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, cubicRoot]
    norm_num
  have hp₀t : p₀ ∈ ψ.target :=
    hball (mem_closedBall_zero_iff.2 (by nlinarith [norm_nonneg p₀]))
  obtain ⟨x₀, hx₀⟩ : ∃ x, e x = ψ.symm p₀ := by
    refine hr₀.ge ((hlev (ψ.map_target hp₀t)).1.2 ?_)
    rw [ψ.right_inv hp₀t]
    exact (flat_eq_zero_iff p₀).2 rfl
  have hx₀n : 71 < ‖ψ (e x₀)‖ := by
    rw [hx₀, ψ.right_inv hp₀t]
    nlinarith [norm_nonneg p₀]
  have hx₀q : x₀ ∈ φ.source := hsrc ▸ fun h0 => by
    rw [mem_singleton_iff.1 h0, hq, ψ.right_inv h0t, norm_zero] at hx₀n
    linarith
  have hfix : ∀ x ∈ φ.source, (e x ∈ ψ.source → 71 ≤ ‖ψ (e x)‖) → e' (φ x) = e x := by
    intro x hx hn
    rw [hsrc] at hx
    rw [hφe x hx]
    exact chartMap_eq_self hfid fun hs => ⟨hX _ hs (hA x hx), hn hs⟩
  have hpos : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x₀ : ℂ →L[ℝ] ℂ).det := by
    have hcont : ∀ᶠ y in 𝓝 (e x₀), y ∈ ψ.source → 71 ≤ ‖ψ y‖ :=
      ((ψ.continuousAt (hx₀ ▸ ψ.map_target hp₀t)).norm.eventually
        (eventually_gt_nhds hx₀n)).mono fun y hy _ => hy.le
    refine det_mfderiv_pos_of_eventuallyEq (U := U) (V := V) (e := e) hsm
      ((hφ.contMDiffAt (φ.open_source.mem_nhds hx₀q)).mdifferentiableAt (by simp)) ?_
      (h.eventually_mem_iff fun _ => by linarith) (hor₀ x₀) (hor _)
      (exists_outward hU (hr₀ ▸ mem_range_self x₀))
    filter_upwards [φ.open_source.mem_nhds hx₀q,
      hsm₀.continuous.continuousAt.eventually hcont] with x hx hn
    exact hfix x hx hn
  have hconn : IsPreconnected φ.source := by
    rw [hsrc, compl_eq_univ_sdiff]
    exact isPreconnected_sdiff_singleton isOpen_univ isPreconnected_univ q
  refine ⟨q, φ, a, b, a (-1), hq, hsrc, htgt, hφ, hφ',
    isOrientationPreservingOn_of_isPreconnected φ hφ hφ' hconn hx₀q hpos, hae, hbe, ha, hb,
    Subset.antisymm ?_ ?_, fun s t hst => ?_, ?_, fun x hx => ?_⟩
  · rintro y ⟨⟨u, rfl⟩, v, hv⟩
    have huv : ovalLoop 1 1 u ∈ range (ovalLoop 1 1) ∩ range (ovalLoop (-1) 2) := by
      refine ⟨mem_range_self u, v, ψ.symm.injOn (hot _ (hov v).2) (hot _ (hov u).1) ?_⟩
      rw [← ha, ← hb, hv]
    rw [inter_ovalLoop, mem_singleton_iff] at huv
    exact congrArg a (injective_ovalLoop (by norm_num) (by decide)
      (huv.trans (ovalLoop_neg_one 1 1).symm))
  · refine singleton_subset_iff.2 ⟨mem_range_self _, -1, hemb.injective ?_⟩
    rw [ha, hb, ovalLoop_neg_one, ovalLoop_neg_one]
  · have hst' : ovalLoop 1 1 s = ovalLoop (-1) 2 t := by
      refine ψ.symm.injOn (hot _ (hov s).1) (hot _ (hov t).2) ?_
      rw [← ha, ← hb, hst]
    have h0 : ovalLoop 1 1 s ∈ range (ovalLoop 1 1) ∩ range (ovalLoop (-1) 2) :=
      ⟨mem_range_self s, t, hst'.symm⟩
    rw [inter_ovalLoop, mem_singleton_iff] at h0
    obtain rfl : s = -1 := injective_ovalLoop (by norm_num) (by decide)
      (h0.trans (ovalLoop_neg_one 1 1).symm)
    obtain rfl : t = -1 := injective_ovalLoop (by norm_num) (by decide)
      (hst'.symm.trans (h0.trans (ovalLoop_neg_one (-1) 2).symm))
    obtain ⟨D₁, hD₁, hD₁i, hD₁j⟩ := exists_hasDerivAt_ovalLoop (σ := 1) (i := 1) (.inl ⟨rfl, rfl⟩)
    obtain ⟨D₂, hD₂, hD₂i, -⟩ := exists_hasDerivAt_ovalLoop (σ := -1) (i := 2) (.inr ⟨rfl, rfl⟩)
    set A : ℂ := HeegaardFloer.velocity a (-1)
    set B : ℂ := HeegaardFloer.velocity b (-1)
    set L : ℂ →L[ℝ] Space := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (ψ ∘ e') (a (-1))
    have hLA : L A = D₁ := hav D₁ hD₁
    have hLB : L B = D₂ :=
      (congrArg (fun y : S => (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (ψ ∘ e') y : ℂ →L[ℝ] Space) B) hst).trans
        (hbv D₂ hD₂)
    intro him
    have hA0 : A ≠ 0 := fun h0' => hD₁i (by rw [← hLA, h0', map_zero]; rfl)
    have hBA : B = (B / A).re • A := by
      have him' : (B / A).im = 0 := by
        rw [Complex.div_im]
        have := him
        simp [Complex.mul_im] at this
        rw [← sub_div]
        simp only [div_eq_zero_iff]
        left
        linarith
      rw [Complex.real_smul,
        show ((B / A).re : ℂ) = B / A from Complex.ext (by simp) (by simp [him']),
        div_mul_cancel₀ B hA0]
    refine hD₂i ?_
    rw [← hLB, hBA, map_smul, hLA, PiLp.smul_apply, hD₁j 2 (by decide), smul_zero]
  · rw [htgt]
    exact sdiff_subset_closure_compl hbe.contMDiff
      (isCompact_range hae.contMDiff.continuous).isClosed
  · have hxs : x ∈ φ.source := hsrc ▸ fun h0 => by
      rw [mem_singleton_iff.1 h0, hq, ψ.right_inv h0t, norm_zero] at hx
      linarith [hx h0s]
    exact ⟨hxs, hfix x hxs hx⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV

end
