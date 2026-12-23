/-
Jumps and periodic boundaries of functions glued at a handle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DegreeBoundary
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Setting
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Jumps.Basic

/-!
# Functions glued at a handle

A function of the old surface that is constant on the coordinate disc and one of the torus that
vanishes on the coordinate at the puncture glue to a function of the sewn surface which reads the
first on the old piece and the second, shifted, on the piece of the torus.  So it is constant on
the regions, and it has the jumps of the two functions across the old and the new circles.  In
particular periodic domains of a triple and of the circles of the handle glue to periodic domains
of the stabilised triple.

## Main results

* `FloerTheory.AbsoluteGrading.handleDomain_oldMap`, `FloerTheory.AbsoluteGrading.handleDomain_newMap`:
  the values on the pieces.
* `FloerTheory.AbsoluteGrading.hasJump_handleDomain_old`,
  `FloerTheory.AbsoluteGrading.hasJump_handleDomain_new`: the jumps.
* `FloerTheory.AbsoluteGrading.hasEdgeEnds_handleDomain`: the jumps along the sum edges.
* `FloerTheory.AbsoluteGrading.hasPeriodicBoundary_handleDomain`: glued periodic domains.
-/

open Set Filter Metric Topology FloerAnalysis FloerAnalysis.Stab FloerAnalysis.Surgery HeegaardFloer
  Manifold3

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {D : PointedDiagram} {C : BoundaryCoordinates D.Surface 1} {f : D.Surface → ℤ}
  {h : AngleTorus → ℤ}

/-- **On the old piece** the glued function is the old one. -/
theorem handleDomain_oldMap (hf : ∀ p ∈ (C.coord 0).source, f p = f (C.point 0))
    (hh : ∀ y ∈ (torusCoordinates.coord 0).source, h y = 0) {p : D.Surface}
    (hp : p ∈ (oldMap C).source) : handleDomain C f h (oldMap C p) = f p := by
  unfold handleDomain
  split_ifs with ht
  · refine congrArg f
      ((oldMap C).injOn (oldPiece_source_subset C ((oldPiece C).map_target ht)) hp ?_)
    exact (oldPiece C).right_inv ht
  · have hpc : p ∈ (C.coord 0).source := by
      by_contra hn
      have hq : p ∈ (oldPiece C).source := by
        rw [oldPiece_source]
        rintro ⟨v, hv, rfl⟩
        exact hn ((C.coord 0).map_target
          (C.closedBall_subset 0 (closedBall_subset_closedBall (by norm_num) hv)))
      exact ht ((oldPiece C).map_source hq)
    have hn := oldMap_mem_newMap_target C hp hpc
    obtain ⟨-, -, hy, -⟩ := coord_of_oldMap_eq_newMap C hp ((newMap C).map_target hn)
      ((newMap C).right_inv hn).symm
    rw [hh _ hy, add_zero, hf p hpc]

/-- **On the piece of the torus** it is the new function, shifted by the value at the point of the
connected sum. -/
theorem handleDomain_newMap (hf : ∀ p ∈ (C.coord 0).source, f p = f (C.point 0))
    (hh : ∀ y ∈ (torusCoordinates.coord 0).source, h y = 0) {y : AngleTorus}
    (hy : y ∈ (newMap C).source) :
    handleDomain C f h (newMap C y) = f (C.point 0) + h y := by
  unfold handleDomain
  split_ifs with ht
  · obtain ⟨hx, -, hyc, -⟩ := coord_of_oldMap_eq_newMap C
      (oldPiece_source_subset C ((oldPiece C).map_target ht)) hy ((oldPiece C).right_inv ht)
    rw [hh y hyc, add_zero, hf _ hx]
  · rw [(newMap C).left_inv hy]

/-- Locally constant functions glue to a locally constant one off the images of their walls. -/
theorem eventually_handleDomain_eq (hf : ∀ p ∈ (C.coord 0).source, f p = f (C.point 0))
    (hh : ∀ y ∈ (torusCoordinates.coord 0).source, h y = 0) {A : Set D.Surface} {B : Set AngleTorus}
    (hA : ∀ p ∉ A, ∀ᶠ q in 𝓝 p, f q = f p) (hB : ∀ y ∉ B, ∀ᶠ q in 𝓝 y, h q = h y)
    {q : ModelSurface C} (hq : q ∉ oldMap C '' A ∪ newMap C '' B) :
    ∀ᶠ q' in 𝓝 q, handleDomain C f h q' = handleDomain C f h q := by
  rcases mem_oldMap_target_or C q with ht | ht
  · have hsrc := (oldMap C).map_target ht
    have hA' := hA _ fun hp => hq (Or.inl ⟨_, hp, (oldMap C).right_inv ht⟩)
    filter_upwards [(oldMap C).open_target.mem_nhds ht,
      ((oldMap C).continuousAt_symm ht).eventually hA'] with q' hq' he
    have e := handleDomain_oldMap hf hh hsrc
    have e' := handleDomain_oldMap hf hh ((oldMap C).map_target hq')
    rw [(oldMap C).right_inv ht] at e
    rw [(oldMap C).right_inv hq'] at e'
    rw [e, e', he]
  · have hsrc := (newMap C).map_target ht
    have hB' := hB _ fun hp => hq (Or.inr ⟨_, hp, (newMap C).right_inv ht⟩)
    filter_upwards [(newMap C).open_target.mem_nhds ht,
      ((newMap C).continuousAt_symm ht).eventually hB'] with q' hq' he
    have e := handleDomain_newMap hf hh hsrc
    have e' := handleDomain_newMap hf hh ((newMap C).map_target hq')
    rw [(newMap C).right_inv ht] at e
    rw [(newMap C).right_inv hq'] at e'
    rw [e, e', he]

/-- The points beside a circle of the old piece are the images of those beside the old circle. -/
theorem sidePoint_oldMap {γ : Circle → D.Surface} (hγ : ∀ t, γ t ∈ (oldMap C).source) (θ ε : ℝ) :
    sidePoint (oldMap C ∘ γ) θ ε = oldMap C (sidePoint γ θ ε) := by
  simp only [sidePoint, velocity_oldMap_comp C hγ, Function.comp_apply, chartAt_oldMap C (hγ _),
    OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.coe_trans_symm,
    OpenPartialHomeomorph.symm_symm, (oldMap C).left_inv (hγ _)]

/-- The points beside a circle of the torus are the images of those beside the circle. -/
theorem sidePoint_newMap (hc : (C.coord 0).target = ball 0 4) {γ : Circle → AngleTorus}
    (hγ : ∀ t, γ t ∉ (torusCoordinates.coord 0).source) (θ ε : ℝ) :
    sidePoint (newMap C ∘ γ) θ ε = newMap C (sidePoint γ θ ε) := by
  have hs : γ (Circle.exp θ) ∈ (newMap C).source := by
    rw [newMap_source C hc]; exact notMem_small_disc torusCoordinates (hγ _)
  simp only [sidePoint, velocity_newMap_comp C hc hγ, Function.comp_apply,
    chartAt_newMap C hc (hγ _), OpenPartialHomeomorph.coe_trans,
    OpenPartialHomeomorph.coe_trans_symm, OpenPartialHomeomorph.symm_symm,
    (newMap C).left_inv hs]

/-- **The jumps across old circles** are those of the old function. -/
theorem hasJump_handleDomain_old (hf : ∀ p ∈ (C.coord 0).source, f p = f (C.point 0))
    (hh : ∀ y ∈ (torusCoordinates.coord 0).source, h y = 0) {γ : Circle → D.Surface}
    (hγ : ∀ t, γ t ∉ (C.coord 0).source) {θ : ℝ} {n : ℤ} (hj : HasJump f γ θ n) :
    HasJump (handleDomain C f h) (oldMap C ∘ γ) θ n := by
  have hs : ∀ t, γ t ∈ (oldMap C).source := fun t => by
    rw [oldMap_source]; exact notMem_small_disc C (hγ t)
  filter_upwards [hj, eventually_sidePoint_mem (oldMap C).open_source (hs _)] with ε hε hm
  rwa [sidePoint_oldMap hs, sidePoint_oldMap hs, handleDomain_oldMap hf hh hm.1,
    handleDomain_oldMap hf hh hm.2]

/-- **The jumps across circles of the torus** are those of the new function. -/
theorem hasJump_handleDomain_new (hc : (C.coord 0).target = ball 0 4)
    (hf : ∀ p ∈ (C.coord 0).source, f p = f (C.point 0))
    (hh : ∀ y ∈ (torusCoordinates.coord 0).source, h y = 0) {γ : Circle → AngleTorus}
    (hγ : ∀ t, γ t ∉ (torusCoordinates.coord 0).source) {θ : ℝ} {n : ℤ} (hj : HasJump h γ θ n) :
    HasJump (handleDomain C f h) (newMap C ∘ γ) θ n := by
  have hs : γ (Circle.exp θ) ∈ (newMap C).source := by
    rw [newMap_source C hc]; exact notMem_small_disc torusCoordinates (hγ _)
  filter_upwards [hj, eventually_sidePoint_mem (newMap C).open_source hs] with ε hε hm
  rw [sidePoint_newMap hc hγ, sidePoint_newMap hc hγ, handleDomain_newMap hf hh hm.1,
    handleDomain_newMap hf hh hm.2]
  linarith

/-- The circles of a sum family cover the two images. -/
theorem circleSet_modelCircles (g : Fin D.d → Circle → D.Surface) (e : Circle → AngleTorus) :
    circleSet (modelCircles D C g e) = oldMap C '' circleSet g ∪ newMap C '' range e :=
  iUnion_range_modelCircles D C g e

/-- **Jumps by passages glue**: if the two functions jump by the passages of two edges off the
other two families, the glued one does on the sum family off the other two sum families. -/
theorem hasEdgeEnds_handleDomain (hc : (C.coord 0).target = ball 0 4)
    (hf : ∀ p ∈ (C.coord 0).source, f p = f (C.point 0))
    (hh : ∀ y ∈ (torusCoordinates.coord 0).source, h y = 0)
    {a b c : Fin D.d → Circle → D.Surface} (ha : ∀ k t, a k t ∉ (C.coord 0).source)
    {δa δb δc : Circle → AngleTorus} (hδ : ∀ t, δa t ∉ (torusCoordinates.coord 0).source)
    {s e : Fin D.d → ℝ} {s₀ e₀ : ℝ}
    (hjf : ∀ k θ, a k (Circle.exp θ) ∉ circleSet b ∪ circleSet c →
      HasJump f (a k) θ (crossCount θ (s k) (e k)))
    (hjh : ∀ θ, δa (Circle.exp θ) ∉ range δb ∪ range δc →
      HasJump h δa θ (crossCount θ s₀ e₀))
    (k : Fin (D.d + 1)) (θ : ℝ)
    (hk : modelCircles D C a δa k (Circle.exp θ) ∉
      circleSet (modelCircles D C b δb) ∪ circleSet (modelCircles D C c δc)) :
    HasJump (handleDomain C f h) (modelCircles D C a δa k) θ
      (crossCount θ ((Fin.snoc s s₀ : Fin (D.d + 1) → ℝ) k)
        ((Fin.snoc e e₀ : Fin (D.d + 1) → ℝ) k)) := by
  simp only [circleSet_modelCircles] at hk
  revert hk
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp only [modelCircles, Fin.snoc_last]
    intro hk
    exact hasJump_handleDomain_new hc hf hh hδ (hjh θ fun hm => hk (hm.imp
      (fun h' => Or.inr (mem_image_of_mem _ h')) fun h' => Or.inr (mem_image_of_mem _ h')))
  · simp only [modelCircles, Fin.snoc_castSucc]
    intro hk
    exact hasJump_handleDomain_old hf hh (ha i) (hjf i θ fun hm => hk (hm.imp
      (fun h' => Or.inl (mem_image_of_mem _ h')) fun h' => Or.inl (mem_image_of_mem _ h')))

variable {z : D.Surface} {a b c : Fin D.d → Circle → D.Surface} {δ : Fin 3 → Circle → AngleTorus}

/-- A coordinate disc of radius four is connected. -/
theorem isPreconnected_coord_source {X : Type*} [TopologicalSpace X]
    {e : OpenPartialHomeomorph X ℂ} (he : e.target = ball 0 4) : IsPreconnected e.source := by
  rw [← e.symm_image_target_eq_source, he]
  exact (convex_ball _ _).isPreconnected.image _ (he ▸ e.continuousOn_symm)

/-- A periodic domain of the circles of a handle vanishes on the coordinate at the puncture. -/
theorem IsHandleTriple.eq_zero (hδ : IsHandleTriple δ) {R : AngleTorus → ℤ} {ka kb kc : Fin 1 → ℤ}
    (hR : HasPeriodicBoundary (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2) torusCenter R
      ka kb kc) {y : AngleTorus} (hy : y ∈ (torusCoordinates.coord 0).source) : R y = 0 := by
  have hsub : (torusCoordinates.coord 0).source ⊆
      offTriple (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2) := by
    intro x hx
    simp only [offTriple, circleSet, iUnion_const, mem_compl_iff, mem_union, mem_range, not_or,
      not_exists]
    exact ⟨⟨fun t e => hδ.notMem 0 t (e ▸ hx), fun t e => hδ.notMem 1 t (e ▸ hx)⟩,
      fun t e => hδ.notMem 2 t (e ▸ hx)⟩
  have hz : torusCenter ∈ (torusCoordinates.coord 0).source := torusCoordinates.point_mem 0
  exact (hR.1 _ (hsub hz) y ((isPreconnected_coord_source torusCoordinates_target)
    |>.subset_connectedComponentIn hz hsub hy)).trans hR.2.1

/-- **Periodic domains glue** to periodic domains of the stabilised triple. -/
theorem hasPeriodicBoundary_handleDomain (hs : IsHandleSetting C z a b c δ) {P : D.Surface → ℤ}
    {ja jb jc : Fin D.d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc) {R : AngleTorus → ℤ}
    {ka kb kc : Fin 1 → ℤ}
    (hR : HasPeriodicBoundary (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2) torusCenter R
      ka kb kc) :
    HasPeriodicBoundary (modelCircles D C a (δ 0)) (modelCircles D C b (δ 1))
      (modelCircles D C c (δ 2)) (oldMap C z) (handleDomain C P R)
      (Fin.snoc ja (ka 0)) (Fin.snoc jb (kb 0)) (Fin.snoc jc (kc 0)) := by
  have hf : ∀ p ∈ (C.coord 0).source, P p = P (C.point 0) := fun p hp =>
    (hs.eq_zero hP hp).trans (hs.eq_zero hP (C.point_mem 0)).symm
  have hh : ∀ y ∈ (torusCoordinates.coord 0).source, R y = 0 := fun y hy => hs.handle.eq_zero hR hy
  obtain ⟨-, ha, hb, hc, -⟩ := hs.triple
  have hz : z ∈ (oldMap C).source := by
    rw [oldMap_source]; exact notMem_small_disc C hs.basepoint_notMem
  have hoff : offTriple (modelCircles D C a (δ 0)) (modelCircles D C b (δ 1))
      (modelCircles D C c (δ 2)) = (oldMap C '' (circleSet a ∪ circleSet b ∪ circleSet c) ∪
        newMap C '' (range (δ 0) ∪ range (δ 1) ∪ range (δ 2)))ᶜ := by
    simp only [offTriple, circleSet_modelCircles, image_union]
    congr 1
    ac_rfl
  have hA : ∀ p ∉ circleSet a ∪ circleSet b ∪ circleSet c, ∀ᶠ q in 𝓝 p, P q = P p := by
    have hcl : ∀ {g : Fin D.d → Circle → D.Surface}, IsAttachingFamily g z →
        IsClosed (circleSet g) := fun hg =>
      isClosed_iUnion_of_finite fun i => (isCompact_range (hg.1 i).isEmbedding.continuous).isClosed
    exact fun p hp => HS.eventually_eq_of_components (((hcl ha).union (hcl hb)).union (hcl hc))
      hP.1 hp
  have hB : ∀ y ∉ range (δ 0) ∪ range (δ 1) ∪ range (δ 2), ∀ᶠ q in 𝓝 y, R q = R y := by
    have hcl : ∀ i, IsClosed (range (δ i)) := fun i => by
      have hd : IsQuotientMap Circle.exp := Circle.isCoveringMap_exp.isQuotientMap
        Circle.exp_surjective
      exact (isCompact_range (hd.continuous_iff.2 (hs.handle.contMDiff i).continuous)).isClosed
    have hR' : ∀ y ∈ (range (δ 0) ∪ range (δ 1) ∪ range (δ 2))ᶜ,
        ∀ q ∈ connectedComponentIn (range (δ 0) ∪ range (δ 1) ∪ range (δ 2))ᶜ y, R q = R y := by
      have := hR.1
      simpa only [offTriple, circleSet, iUnion_const] using this
    exact fun y hy => HS.eventually_eq_of_components (((hcl 0).union (hcl 1)).union (hcl 2)) hR' hy
  refine ⟨fun x _ y hy => eq_of_forall_eventually_eq (fun p hp => ?_) hy,
    (handleDomain_oldMap hf hh hz).trans hP.2.1, ?_⟩
  · rw [hoff] at hp
    exact eventually_handleDomain_eq hf hh hA hB hp
  -- across the circles
  have hside : ∀ {g g₁ g₂ : Fin D.d → Circle → D.Surface} {e e₁ e₂ : Circle → AngleTorus}
      {j : Fin D.d → ℤ} {l : ℤ}, (∀ i t, g i t ∉ (C.coord 0).source) →
      (∀ t, e t ∉ (torusCoordinates.coord 0).source) →
      (∀ i, HasCircleJump P (otherCircles g (circleSet g₁ ∪ circleSet g₂) i) (g i) (j i)) →
      HasCircleJump R (otherCircles (fun _ : Fin 1 => e)
        (circleSet (fun _ : Fin 1 => e₁) ∪ circleSet (fun _ : Fin 1 => e₂)) 0) e l →
      ∀ k, HasCircleJump (handleDomain C P R) (otherCircles (modelCircles D C g e)
          (circleSet (modelCircles D C g₁ e₁) ∪ circleSet (modelCircles D C g₂ e₂)) k)
        (modelCircles D C g e k) ((Fin.snoc j l : Fin (D.d + 1) → ℤ) k) := by
    intro g g₁ g₂ e e₁ e₂ j l hg he hjP hjR k
    refine hasCircleJump_of_forall_hasJump fun θ hk => ?_
    simp only [otherCircles, circleSet_modelCircles, mem_union, mem_iUnion] at hk
    revert hk
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [modelCircles, Fin.snoc_last]
      intro hk
      refine hasJump_handleDomain_new hs.target hf hh he
        (Translates.hasJump_of_hasCircleJump hjR ?_)
      simp only [otherCircles, circleSet, iUnion_const, mem_union, mem_iUnion]
      rintro ((hm | hm) | ⟨j', hj', -⟩)
      · exact hk (Or.inl (Or.inl (Or.inr (mem_image_of_mem _ hm))))
      · exact hk (Or.inl (Or.inr (Or.inr (mem_image_of_mem _ hm))))
      · exact hj' (Subsingleton.elim _ _)
    · simp only [modelCircles, Fin.snoc_castSucc]
      intro hk
      refine hasJump_handleDomain_old hf hh (hg i) (Translates.hasJump_of_hasCircleJump (hjP i) ?_)
      simp only [otherCircles, mem_union, mem_iUnion]
      rintro ((hm | hm) | ⟨j', hj', t, ht⟩)
      · exact hk (Or.inl (Or.inl (Or.inl (mem_image_of_mem _ hm))))
      · exact hk (Or.inl (Or.inr (Or.inl (mem_image_of_mem _ hm))))
      · exact hk (Or.inr ⟨j'.castSucc, fun e' => hj' (Fin.castSucc_injective _ e'), t,
          by simp only [Fin.snoc_castSucc, Function.comp_apply, ht]⟩)
  exact ⟨hside (fun i t => (hs.notMem_source i t).1) (hs.handle.notMem 0) hP.2.2.1 (hR.2.2.1 0),
    hside (fun i t => (hs.notMem_source i t).2.1) (hs.handle.notMem 1) hP.2.2.2.1 (hR.2.2.2.1 0),
    hside (fun i t => (hs.notMem_source i t).2.2) (hs.handle.notMem 2) hP.2.2.2.2 (hR.2.2.2.2 0)⟩

end FloerTheory.AbsoluteGrading

end
