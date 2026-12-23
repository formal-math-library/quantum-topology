/-
The surface of a bend without its ovals, in a manifold that need not be compact.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.BendStabilisation
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.BendPushes
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendIdentification

/-!
# The two surfaces of a bend

In any three-manifold without boundary the bijection of the level models, read in the chart of a
bend and extended by the identity, identifies a compact surface on the frontier of the side,
without the centre, with one on the frontier of the bend, without the two ovals.  Nothing moves
far out in the chart or outside it.

## Main results

* `FloerTheory.BorderedSides.exists_frontierMaps`: the maps between the two frontiers.
* `FloerTheory.BorderedSides.exists_surfaceIdentification`: the identification of the surfaces.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Function Canon Canon.BirthModel Bridge.Stable FloerAnalysis
  FloerAnalysis.BendLevel FloerAnalysis.MOV

noncomputable section

namespace FloerTheory.BorderedSides

attribute [local instance] finrank_real_complex_fact'

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] {U V : Set X} {ψ : OpenPartialHomeomorph X Space}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X] in
/-- Outside the core of a bend the frontiers of the bend and of the side agree. -/
theorem mem_frontier_iff_out (hball : closedBall 0 128 ⊆ ψ.target)
    (hin : ∀ y ∈ ψ.source, (y ∈ U ↔ flat 1 (-1) (ψ y) < 0) ∧
      (y ∈ V ↔ height 1 (-1) 0 (ψ y) < 0))
    (hout : ∀ y ∉ ψ.source, (y ∈ V ↔ y ∈ U)) {x : X} (hx : x ∈ ψ.source → 46 < ‖ψ x‖) :
    x ∈ frontier V ↔ x ∈ frontier U := by
  have h46 : closedBall (0 : Space) 46 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball
  have hxC : x ∉ ψ.symm '' closedBall 0 46 := by
    rintro ⟨p, hp, rfl⟩
    have := hx (ψ.map_target (h46 hp))
    rw [ψ.right_inv (h46 hp)] at this
    exact absurd (mem_closedBall_zero_iff.1 hp) (not_le.2 this)
  have he : ∀ᶠ y in 𝓝 x, y ∈ V ↔ y ∈ U := by
    filter_upwards [((isCompact_closedBall (0 : Space) 46).image_of_continuousOn
      (ψ.continuousOn_symm.mono h46)).isClosed.isOpen_compl.mem_nhds hxC] with y hy
    exact mem_iff_of_notMem_core hin hout fun hys => le_of_not_gt fun hlt =>
      hy ⟨ψ y, mem_closedBall_zero_iff.2 hlt.le, ψ.left_inv hys⟩
  simp only [frontier_eq_closure_inter_closure, mem_inter_iff, mem_closure_iff_frequently]
  exact and_congr (frequently_congr he) (frequently_congr (he.mono fun y hy => not_congr hy))

omit [T2Space X] in
/-- In the chart of a bend the two frontiers are the two levels. -/
theorem mem_frontier_levels (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X)
    (hin : ∀ y ∈ ψ.source, (y ∈ U ↔ flat 1 (-1) (ψ y) < 0) ∧
      (y ∈ V ↔ height 1 (-1) 0 (ψ y) < 0)) {x : X} (hx : x ∈ ψ.source) :
    (x ∈ frontier U ↔ ψ x ∈ flatLevel) ∧ (x ∈ frontier V ↔ ψ x ∈ bentLevel) := by
  refine ⟨mem_frontier_iff_flat hψ (fun z hz => (hin z hz).1) hx, fun h =>
    apply_eq_zero_of_mem_frontier (contDiff_height 1 (-1) 0).continuous
      (fun z hz => (hin z hz).2) hx h, fun h => ?_⟩
  obtain ⟨e, -, hxe, hex, hsub, hL⟩ := exists_chart_coord hψ isOpen_univ
    (contDiff_height 1 (-1) 0).contDiffOn hx (mem_univ _) h (fderiv_height_ne_zero h)
  exact mem_frontier_of_apply_eq_zero
    (fun y hy => by rw [hL y hy]; exact (hin y (hsub hy)).2) hxe (by simp [hex])

omit [IsManifold (𝓡 3) ∞ X] in
open Classical in
/-- **Maps of two levels read in a chart.**  Mutually inverse maps of two levels of the model,
the identity far out and smooth along them, give such maps of sets which read as these levels,
smooth along every surface. -/
theorem exists_frontierMaps (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X)
    (hball : closedBall (0 : Space) 128 ⊆ ψ.target) {f g : Space → Space} {Pl Ql : Set Space}
    (hgf : ∀ p ∈ Pl, g (f p) = p) (hfg : ∀ p ∈ Ql, f (g p) = p)
    (hf : ∀ p ∈ Pl, f p ∈ Ql) (hg : ∀ p ∈ Ql, g p ∈ Pl)
    (hfid : ∀ p ∈ Pl, 5000 ≤ ‖p‖ ^ 2 → f p = p) (hgid : ∀ p ∈ Ql, 5000 ≤ ‖p‖ ^ 2 → g p = p)
    (hfl : ∀ p ∈ Pl, ∃ O F, IsOpen O ∧ p ∈ O ∧ ContDiffOn ℝ ∞ F O ∧ EqOn f F (O ∩ Pl))
    (hgl : ∀ p ∈ Ql, ∃ O F, IsOpen O ∧ p ∈ O ∧ ContDiffOn ℝ ∞ F O ∧ EqOn g F (O ∩ Ql))
    {A B : Set X} (hA : ∀ z ∈ ψ.source, z ∈ A ↔ ψ z ∈ Pl)
    (hB : ∀ z ∈ ψ.source, z ∈ B ↔ ψ z ∈ Ql)
    (hAB : ∀ z, (z ∈ ψ.source → 80 < ‖ψ z‖) → (z ∈ A ↔ z ∈ B)) :
    ∃ F G : X → X, MapsTo F A B ∧ MapsTo G B A ∧ LeftInvOn G F A ∧ LeftInvOn F G B ∧
      (∀ z ∈ A, (z ∈ ψ.source → 71 ≤ ‖ψ z‖) → F z = z) ∧
      (∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] (e : S → X),
        ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e → ∀ O : Set S, IsOpen O → MapsTo e O A →
          ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (F ∘ e) O) ∧
      ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] (e : S → X),
        ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e → ∀ O : Set S, IsOpen O → MapsTo e O B →
          ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (G ∘ e) O := by
  let E : (Space → Space) → X → X := fun f x =>
    if x ∈ ψ.source ∧ ‖ψ x‖ ≤ 80 then ψ.symm (f (ψ x)) else x
  have spec : ∀ {f g : Space → Space} {Pl Ql : Set Space} {A B : Set X},
      (∀ p ∈ Pl, g (f p) = p) → (∀ p ∈ Pl, f p ∈ Ql) →
      (∀ p ∈ Ql, 5000 ≤ ‖p‖ ^ 2 → g p = p) → (∀ z ∈ ψ.source, z ∈ A ↔ ψ z ∈ Pl) →
      (∀ z ∈ ψ.source, z ∈ B ↔ ψ z ∈ Ql) →
      (∀ z, (z ∈ ψ.source → 80 < ‖ψ z‖) → (z ∈ A ↔ z ∈ B)) →
      ∀ x ∈ A, E f x ∈ B ∧ E g (E f x) = x := by
    intro f g Pl Ql A B hinv hmaps hgfar hA hB hAB x hx
    by_cases hc : x ∈ ψ.source ∧ ‖ψ x‖ ≤ 80
    · have hp := (hA x hc.1).1 hx
      have hn := norm_le_of_inverse hinv hmaps hgfar hp hc.2
      have ht : f (ψ x) ∈ ψ.target := hball (mem_closedBall_zero_iff.2 (by linarith))
      have e : E f x = ψ.symm (f (ψ x)) := if_pos hc
      have hs := ψ.map_target ht
      rw [e]
      refine ⟨(hB _ hs).2 (by rw [ψ.right_inv ht]; exact hmaps _ hp), ?_⟩
      show (if _ then _ else _) = x
      rw [if_pos ⟨hs, by rwa [ψ.right_inv ht]⟩, ψ.right_inv ht, hinv _ hp, ψ.left_inv hc.1]
    · have e : E f x = x := if_neg hc
      rw [e]
      exact ⟨(hAB x fun hs => not_le.1 fun h => hc ⟨hs, h⟩).1 hx, if_neg hc⟩
  have eself : ∀ {f : Space → Space} {Pl : Set Space} {A : Set X},
      (∀ p ∈ Pl, 5000 ≤ ‖p‖ ^ 2 → f p = p) → (∀ z ∈ ψ.source, z ∈ A ↔ ψ z ∈ Pl) →
      ∀ z ∈ A, (z ∈ ψ.source → 71 ≤ ‖ψ z‖) → E f z = z := by
    intro f Pl A hfar hA z hz hn
    show (if _ then _ else _) = z
    split_ifs with hc
    · rw [hfar _ ((hA z hc.1).1 hz) (by nlinarith [hn hc.1]), ψ.left_inv hc.1]
    · rfl
  have smooth : ∀ {f g : Space → Space} {Pl Ql : Set Space} {A : Set X},
      (∀ p ∈ Pl, g (f p) = p) → (∀ p ∈ Pl, f p ∈ Ql) →
      (∀ p ∈ Ql, 5000 ≤ ‖p‖ ^ 2 → g p = p) → (∀ p ∈ Pl, 5000 ≤ ‖p‖ ^ 2 → f p = p) →
      (∀ p ∈ Pl, ∃ O F, IsOpen O ∧ p ∈ O ∧ ContDiffOn ℝ ∞ F O ∧ EqOn f F (O ∩ Pl)) →
      (∀ z ∈ ψ.source, z ∈ A ↔ ψ z ∈ Pl) →
      ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] (e : S → X),
        ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e → ∀ O : Set S, IsOpen O → MapsTo e O A →
          ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (E f ∘ e) O := by
    intro f g Pl Ql A hinv hmaps hgfar hfar hloc hA S _ _ e he O hO hOA x hx
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hc : e x ∈ ψ.source ∧ ‖ψ (e x)‖ < 80
    · have hpx := (hA _ hc.1).1 (hOA hx)
      obtain ⟨W, F, hW, hxW, hF, hEq⟩ := hloc _ hpx
      have hn : ‖f (ψ (e x))‖ ≤ 80 := norm_le_of_inverse hinv hmaps hgfar hpx hc.2.le
      have hFt : F (ψ (e x)) ∈ ψ.target := by
        rw [← hEq ⟨hxW, hpx⟩]
        exact hball (mem_closedBall_zero_iff.2 (by linarith))
      have hsm : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun y => ψ.symm (F (ψ (e y)))) x :=
        ((contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt
          (ψ.open_target.mem_nhds hFt)).comp x
          ((hF.contDiffAt (hW.mem_nhds hxW)).contMDiffAt.comp x
            ((contMDiffAt_of_mem_maximalAtlas hψ hc.1).comp x (he x)))
      refine hsm.congr_of_eventuallyEq ?_
      have h1 : ∀ᶠ y in 𝓝 (e x), y ∈ ψ.source ∧ ψ y ∈ W ∧ ‖ψ y‖ < 80 :=
        (ψ.open_source.eventually_mem hc.1).and
          (((ψ.continuousAt hc.1).eventually (hW.eventually_mem hxW)).and
            ((ψ.continuousAt hc.1).norm.eventually (eventually_lt_nhds hc.2)))
      filter_upwards [(he.continuous.continuousAt).eventually h1, hO.mem_nhds hx]
        with y ⟨hys, hyW, hyn⟩ hyO
      show (if _ then _ else _) = _
      rw [if_pos ⟨hys, hyn.le⟩, hEq ⟨hyW, (hA _ hys).1 (hOA hyO)⟩]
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
      filter_upwards [(he.continuous.continuousAt).eventually
        (hcl.isOpen_compl.eventually_mem hxC), hO.mem_nhds hx] with y hy hyO
      exact eself hfar hA (e y) (hOA hyO) fun hys => le_of_not_gt fun h =>
        hy ⟨ψ (e y), mem_closedBall_zero_iff.2 h.le, ψ.left_inv hys⟩
  exact ⟨E f, E g, fun x hx => (spec hgf hf hgid hA hB hAB x hx).1,
    fun x hx => (spec hfg hg hfid hB hA (fun z hz => (hAB z hz).symm) x hx).1,
    fun x hx => (spec hgf hf hgid hA hB hAB x hx).2,
    fun x hx => (spec hfg hg hfid hB hA (fun z hz => (hAB z hz).symm) x hx).2,
    eself hfid hA, smooth hgf hf hgid hfid hfl hA, smooth hfg hg hfid hgid hgl hB⟩

omit [T2Space X] [IsManifold (𝓡 3) ∞ X] in
/-- A circle through which the chart reads a loop of the model is smoothly embedded, and its
velocity is carried to the derivative of that loop. -/
theorem isSmoothEmbedding_ovalCircle {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X) {e : S → X}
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

omit [T2Space X] [IsManifold (𝓡 3) ∞ X] in
/-- A map of an open set of a surface is smooth when its composite with a smooth embedding of
the target is. -/
theorem contMDiffOn_of_comp_surface {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace S'] [ChartedSpace ℂ S'] {e' : S' → X}
    (he' : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ e') {O : Set S} (hO : IsOpen O)
    {f : S → S'} (h : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (e' ∘ f) O) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f O := by
  have hsub : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun x : (⟨O, hO⟩ : TopologicalSpace.Opens S) => f x) :=
    contMDiff_of_smoothEmbedding_comp he' fun x => contMDiffAt_subtype_iff.2
      (h.contMDiffAt (hO.mem_nhds x.2))
  intro x hx
  exact ((contMDiffAt_subtype_iff (U := (⟨O, hO⟩ : TopologicalSpace.Opens S)) (f := f)
    (x := ⟨x, hx⟩)).1 (hsub ⟨x, hx⟩)).contMDiffWithinAt

/-- **The surface of a side without the centre of a bend is the surface of the bend without the
two ovals**, fixed far out in the chart and outside it. -/
theorem exists_surfaceIdentification (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X)
    (hball : closedBall 0 128 ⊆ ψ.target)
    (hin : ∀ y ∈ ψ.source, (y ∈ U ↔ flat 1 (-1) (ψ y) < 0) ∧
      (y ∈ V ↔ height 1 (-1) 0 (ψ y) < 0))
    (hout : ∀ y ∉ ψ.source, (y ∈ V ↔ y ∈ U))
    {S₀ : Type} [TopologicalSpace S₀] [ChartedSpace ℂ S₀] [RiemannSurface S₀] [CompactSpace S₀]
    {e : S₀ → X} (hemb₀ : Topology.IsEmbedding e) (hsm₀ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e)
    (himm₀ : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) e x)) (hr₀ : range e = frontier U)
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
    {e' : S → X} (hemb : Topology.IsEmbedding e') (hsm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e')
    (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) e' x)) (hr : range e' = frontier V) :
    ∃ (q : S₀) (φ : OpenPartialHomeomorph S₀ S) (a b : Circle → S),
      e q = ψ.symm 0 ∧ φ.source = {q}ᶜ ∧ φ.target = (range a ∪ range b)ᶜ ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm φ.target ∧
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a ∧
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b ∧
      (∀ u, e' (a u) = ψ.symm (ovalLoop 1 1 u)) ∧ (∀ u, e' (b u) = ψ.symm (ovalLoop (-1) 2 u)) ∧
      range a ∩ range b = {a (-1)} ∧
      (∀ s t, a s = b t → ((starRingEnd ℂ) (HeegaardFloer.velocity a s) *
        HeegaardFloer.velocity b t).im ≠ 0) ∧
      ∀ x, (e x ∈ ψ.source → 71 ≤ ‖ψ (e x)‖) → x ∈ φ.source ∧ e' (φ x) = e x := by
  classical
  obtain ⟨f, g, hf, hg, hgf, hfg, hfl, hgl, hid⟩ := exists_levelMaps
  have := hemb.t2Space
  have := hemb₀.t2Space
  have he : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ e :=
    Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hsm₀ hemb₀.injective himm₀
  have he' : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ e' :=
    Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hsm hemb.injective himm
  have hlev := fun {x} (hx : x ∈ ψ.source) => mem_frontier_levels hψ hin hx
  have h0t : (0 : Space) ∈ ψ.target := hball (mem_closedBall_self (by norm_num))
  have h0s := ψ.map_target h0t
  have hloop : ∀ u : Circle, ∀ σ : ℝ, σ ^ 2 = 1 → ∀ i, ‖ovalLoop σ i u‖ ≤ 46 := fun u σ hσ i =>
    (norm_ovalDisc_le hσ i (u : ℂ)).trans (by norm_num)
  have hsmall : ∀ p ∈ ovals, ‖p‖ ≤ 46 := fun p hp => by
    rw [← ovals_eq] at hp
    rcases hp with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;> exact hloop u _ (by norm_num) _
  have hot : ∀ p ∈ ovals, p ∈ ψ.target := fun p hp =>
    hball (mem_closedBall_zero_iff.2 ((hsmall p hp).trans (by norm_num)))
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
  obtain ⟨hae, hav⟩ := isSmoothEmbedding_ovalCircle hψ he' (.inl ⟨rfl, rfl⟩)
    (fun u => hot _ (hov u).1) ha
  obtain ⟨hbe, hbv⟩ := isSmoothEmbedding_ovalCircle hψ he' (.inr ⟨rfl, rfl⟩)
    (fun u => hot _ (hov u).2) hb
  -- the two frontiers without the centre and the ovals
  set A : Set X := frontier U \ {ψ.symm 0}
  set B : Set X := frontier V \ ψ.symm '' ovals
  have hA : ∀ z ∈ ψ.source, z ∈ A ↔ ψ z ∈ flatLevel \ {0} := fun z hz =>
    and_congr (hlev hz).1 (not_congr ⟨fun h => by
        rw [mem_singleton_iff.1 h, ψ.right_inv h0t]; rfl,
      fun h => (ψ.left_inv hz).symm.trans (congrArg ψ.symm h)⟩)
  have hB : ∀ z ∈ ψ.source, z ∈ B ↔ ψ z ∈ bentLevel \ ovals := fun z hz =>
    and_congr (hlev hz).2 (not_congr ⟨fun ⟨p, hp, hpz⟩ => by
        rwa [← hpz, ψ.right_inv (hot p hp)],
      fun h => ⟨_, h, ψ.left_inv hz⟩⟩)
  have hAB : ∀ z, (z ∈ ψ.source → 80 < ‖ψ z‖) → (z ∈ A ↔ z ∈ B) := fun z hz => by
    refine and_congr (mem_frontier_iff_out hball hin hout fun hs => by linarith [hz hs]).symm
      (iff_of_true ?_ ?_)
    · intro h
      have := hz (mem_singleton_iff.1 h ▸ h0s)
      rw [mem_singleton_iff.1 h, ψ.right_inv h0t, norm_zero] at this
      linarith
    · rintro ⟨p, hp, hpz⟩
      have := hz (hpz ▸ ψ.map_target (hot p hp))
      rw [← hpz, ψ.right_inv (hot p hp)] at this
      linarith [hsmall p hp]
  obtain ⟨F, G, hFm, hGm, hGF, hFG, hFid, hFs, hGs⟩ := exists_frontierMaps hψ hball
    (fun p hp => hgf hp) (fun p hp => hfg hp) hf hg
    (fun p hp hn => (hid p (.inr hp.1) hn).1) (fun p hp hn => (hid p (.inl hp.1) hn).2)
    (fun p hp => by
      obtain ⟨O, F, hO, hpO, hF, hEq⟩ := hfl p hp
      exact ⟨O, F, hO, hpO, hF, hEq.mono (inter_subset_inter_right _ sdiff_subset)⟩)
    (fun p hp => by
      obtain ⟨O, F, hO, hpO, hF, hEq⟩ := hgl p hp
      exact ⟨O, F, hO, hpO, hF, hEq.mono (inter_subset_inter_right _ sdiff_subset)⟩)
    hA hB hAB
  have hA₀ : ∀ x, x ≠ q ↔ e x ∈ A := fun x =>
    ⟨fun hx => ⟨hr₀ ▸ mem_range_self x, fun h0 => hx (hemb₀.injective (h0.trans hq.symm))⟩,
      fun hx h0 => hx.2 (h0 ▸ hq)⟩
  have hB₀ : ∀ y, y ∉ range a ∪ range b ↔ e' y ∈ B := fun y => by
    refine ⟨fun hy => ⟨hr ▸ mem_range_self y, ?_⟩, fun hy => ?_⟩
    · rintro ⟨p, hp, hpy⟩
      rw [← ovals_eq] at hp
      rcases hp with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · exact hy (.inl ⟨u, hemb.injective ((ha u).trans hpy)⟩)
      · exact hy (.inr ⟨u, hemb.injective ((hb u).trans hpy)⟩)
    · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · exact hy.2 ⟨_, (hov u).1, (ha u).symm⟩
      · exact hy.2 ⟨_, (hov u).2, (hb u).symm⟩
  have hto : ∀ x, ∃ y, x ≠ q → e' y = F (e x) := fun x => by
    by_cases hx : x = q
    · exact ⟨a 1, fun h => absurd hx h⟩
    · obtain ⟨y, hy⟩ := hr.ge (hFm ((hA₀ x).1 hx)).1
      exact ⟨y, fun _ => hy⟩
  have hfrom : ∀ y, ∃ x, y ∉ range a ∪ range b → e x = G (e' y) := fun y => by
    by_cases hy : y ∈ range a ∪ range b
    · exact ⟨q, fun h => absurd hy h⟩
    · obtain ⟨x, hx⟩ := hr₀.ge (hGm ((hB₀ y).1 hy)).1
      exact ⟨x, fun _ => hx⟩
  choose p hp using hto
  choose p' hp' using hfrom
  have hcl : IsClosed (range a ∪ range b) :=
    (isCompact_range hae.contMDiff.continuous).isClosed.union
      (isCompact_range hbe.contMDiff.continuous).isClosed
  have hps : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p {q}ᶜ :=
    contMDiffOn_of_comp_surface he' isClosed_singleton.isOpen_compl
      ((hFs e hsm₀ _ isClosed_singleton.isOpen_compl fun x hx => (hA₀ x).1 hx).congr
        fun x hx => hp x hx)
  have hps' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p' (range a ∪ range b)ᶜ :=
    contMDiffOn_of_comp_surface he hcl.isOpen_compl
      ((hGs e' hsm _ hcl.isOpen_compl fun y hy => (hB₀ y).1 hy).congr fun y hy => hp' y hy)
  have hpm : ∀ x, x ≠ q → p x ∉ range a ∪ range b := fun x hx =>
    (hB₀ _).2 ((hp x hx).symm ▸ hFm ((hA₀ x).1 hx))
  have hpm' : ∀ y, y ∉ range a ∪ range b → p' y ≠ q := fun y hy =>
    (hA₀ _).2 ((hp' y hy).symm ▸ hGm ((hB₀ y).1 hy))
  let φ : OpenPartialHomeomorph S₀ S :=
    { toFun := p
      invFun := p'
      source := {q}ᶜ
      target := (range a ∪ range b)ᶜ
      map_source' := hpm
      map_target' := hpm'
      left_inv' := fun x hx => hemb₀.injective (by
        rw [hp' _ (hpm x hx), hp x hx, hGF ((hA₀ x).1 hx)])
      right_inv' := fun y hy => hemb.injective (by
        rw [hp _ (hpm' y hy), hp' y hy, hFG ((hB₀ y).1 hy)])
      open_source := isClosed_singleton.isOpen_compl
      open_target := hcl.isOpen_compl
      continuousOn_toFun := hps.continuousOn
      continuousOn_invFun := hps'.continuousOn }
  refine ⟨q, φ, a, b, hq, rfl, rfl, hps, hps', hae, hbe, ha, hb,
    Subset.antisymm ?_ ?_, fun s t hst => ?_, fun x hx => ?_⟩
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
    set va : ℂ := HeegaardFloer.velocity a (-1)
    set vb : ℂ := HeegaardFloer.velocity b (-1)
    set L : ℂ →L[ℝ] Space := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (ψ ∘ e') (a (-1))
    have hLA : L va = D₁ := hav D₁ hD₁
    have hLB : L vb = D₂ :=
      (congrArg (fun y : S => (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (ψ ∘ e') y : ℂ →L[ℝ] Space) vb) hst).trans
        (hbv D₂ hD₂)
    intro him
    have hva : va ≠ 0 := fun h0' => hD₁i (by rw [← hLA, h0', map_zero]; rfl)
    have hdep : vb = (vb / va).re • va := by
      have him' : (vb / va).im = 0 := by
        rw [Complex.div_im]
        have := him
        simp [Complex.mul_im] at this
        rw [← sub_div]
        simp only [div_eq_zero_iff]
        left
        linarith
      rw [Complex.real_smul,
        show ((vb / va).re : ℂ) = vb / va from Complex.ext (by simp) (by simp [him']),
        div_mul_cancel₀ vb hva]
    refine hD₂i ?_
    rw [← hLB, hdep, map_smul, hLA, PiLp.smul_apply, hD₁j 2 (by decide), smul_zero]
  · have hxq : x ≠ q := fun h0 => by
      rw [h0, hq, ψ.right_inv h0t, norm_zero] at hx
      linarith [hx h0s]
    exact ⟨hxq, (hp x hxq).trans (hFid _ ((hA₀ x).1 hxq) hx)⟩

end FloerTheory.BorderedSides

end
