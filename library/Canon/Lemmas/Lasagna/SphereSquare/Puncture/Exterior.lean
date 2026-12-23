/-
A manifold with boundary embedded onto the complement of an open ball.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Puncture.Image
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.OpenImageInterior

/-!
# The exterior of a ball

Let `ι` embed a compact manifold with boundary, orientation preserving, onto the complement of
the open image of a ball.  Its interior points are those sent off the closed ball, the inverse is
smooth there, and an isotopy supported off the closed ball is one of the manifold.

## Main results

* `Lasagna.Exterior.isInteriorPoint_iff`: the interior points.
* `Lasagna.Exterior.exists_inverse`: the inverse off the closed ball.
* `Lasagna.Exterior.exists_isotopy`: isotopies pulled back.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Filter Module

noncomputable section

namespace Lasagna.Exterior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  {oX : Manifold.Orientation I X}
  {W : Type*} [TopologicalSpace W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {o : Manifold.Orientation (𝓡∂ 4) W} {ι : W → X} {φ : Ball oX}
  (hι : ContMDiff (𝓡∂ 4) I ∞ ι) (hinj : Injective ι) (hpres : ∀ x, o.PreservesAt oX ι x)
  (hrange : range ι = (φ.toFun '' Metric.ball 0 1)ᶜ)

include hrange

omit [T2Space X] [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold (𝓡∂ 4) ∞ W]
  [CompactSpace W] in
/-- The complement of the closed ball lies in the range. -/
theorem compl_image_subset_range : φ.imageᶜ ⊆ range ι :=
  hrange ▸ compl_subset_compl.2 (image_mono ball_subset_closedBall)

include hι hinj hpres

/-- The interior points are those sent off the closed ball. -/
theorem isInteriorPoint_iff (x : W) : (𝓡∂ 4).IsInteriorPoint x ↔ ι x ∉ φ.image := by
  have hbij : Bijective (mfderiv (𝓡∂ 4) I ι x) := by
    obtain ⟨A, hA, -⟩ := hpres x
    exact (funext hA) ▸ A.bijective
  refine ⟨fun hx hmem => ?_, fun hx => ?_⟩
  · have hloc := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp) hx
      (Eventually.of_forall fun y => hι y) hbij
    have hr : range ι ∈ 𝓝 (ι x) := by
      refine mem_of_superset (hloc.localInverse_open_source.mem_nhds
        hloc.localInverse_mem_source) fun y hy => ⟨_, hloc.localInverse_right_inv hy⟩
    obtain ⟨U, hU, hcU, hsm, -⟩ := φ.exists_open'
    obtain ⟨p, hp, hpx⟩ := hmem
    have hcl : φ.toFun p ∈ closure (φ.toFun '' Metric.ball 0 1) :=
      ((hsm.continuousOn p (hcU hp)).mono (ball_subset_closedBall.trans hcU)).mem_closure_image
        (by rwa [closure_ball (0 : EuclideanSpace ℝ (Fin 4)) one_ne_zero])
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hcl (range ι) (hpx ▸ hr)
    rw [hrange] at hy
    exact hy hy'
  · refine Manifold.isInteriorPoint_of_nhds_le_map ((hι x).of_le (by simp)) hbij ?_
    have hr : range ι ∈ 𝓝 (ι x) := mem_of_superset
      (φ.isCompact_image.isClosed.isOpen_compl.mem_nhds hx) (compl_image_subset_range hrange)
    rw [(hι.continuous.isClosedEmbedding hinj).isInducing.map_nhds_eq, nhdsWithin_eq_nhds.2 hr]

/-- **The inverse** off the closed ball. -/
theorem exists_inverse :
    ∃ g : X → W, (∀ x, g (ι x) = x) ∧ (∀ z ∈ φ.imageᶜ, ι (g z) = z) ∧
      ContMDiffOn I (𝓡∂ 4) ∞ g φ.imageᶜ ∧ (∀ z ∈ φ.imageᶜ, oX.PreservesAt o g z) ∧
      ∀ z ∈ φ.imageᶜ, (𝓡∂ 4).IsInteriorPoint (g z) := by
  classical
  cases isEmpty_or_nonempty W with
  | inl h =>
    exfalso
    obtain ⟨U, hU, hcU, hsm, hinjU, -⟩ := φ.exists_open'
    obtain ⟨p, hp⟩ : ∃ p : EuclideanSpace ℝ (Fin 4), p ∈ Metric.sphere 0 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    have hmem : φ.toFun p ∈ range ι := by
      rw [hrange]
      rintro ⟨q, hq, hqp⟩
      have := hinjU (hcU (ball_subset_closedBall hq)) (hcU (sphere_subset_closedBall hp)) hqp
      rw [this, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hp] at hq
      exact lt_irrefl _ hq
    exact h.elim (mem_range.1 hmem).choose
  | inr h =>
    set g := Function.invFun ι
    have hl : ∀ x, g (ι x) = x := Function.leftInverse_invFun hinj
    have hr : ∀ z ∈ φ.imageᶜ, ι (g z) = z := fun z hz => by
      obtain ⟨x, rfl⟩ := compl_image_subset_range hrange hz
      rw [hl]
    have hint : ∀ z ∈ φ.imageᶜ, (𝓡∂ 4).IsInteriorPoint (g z) := fun z hz =>
      (isInteriorPoint_iff hι hinj hpres hrange _).2 ((hr z hz).symm ▸ hz)
    have hat : ∀ z ∈ φ.imageᶜ, ContMDiffAt I (𝓡∂ 4) ∞ g z := by
      intro z hz
      have hbij : Bijective (mfderiv (𝓡∂ 4) I ι (g z)) := by
        obtain ⟨A, hA, -⟩ := hpres (g z)
        exact (funext hA) ▸ A.bijective
      have hloc := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
        (hint z hz) (Eventually.of_forall fun y => hι y) hbij
      have h1 := hloc.localInverse_contMDiffAt
      rw [hr z hz] at h1
      refine h1.congr_of_eventuallyEq ?_
      have h2 : hloc.localInverse.source ∈ 𝓝 z := by
        have := hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source
        rwa [hr z hz] at this
      filter_upwards [h2] with y hy
      exact (congrArg g (hloc.localInverse_right_inv hy)).symm.trans (hl _)
    refine ⟨g, hl, hr, fun z hz => (hat z hz).contMDiffWithinAt, fun z hz => ?_, hint⟩
    have hgd : MDifferentiableAt I (𝓡∂ 4) g (ι (g z)) := by
      rw [hr z hz]
      exact (hat z hz).mdifferentiableAt (by simp)
    have key := Manifold.Orientation.PreservesAt.of_comp_right (hpres (g z))
      (ψ := g) (o'' := o) ((funext hl : g ∘ ι = id) ▸ o.preservesAt_id (g z)) hgd
      (hι.mdifferentiableAt (by simp))
    rwa [hr z hz] at key

/-- **An isotopy supported off the closed ball**, with smooth inverses, is one of the manifold. -/
theorem exists_isotopy {Φ : ℝ → X ≃ₘ^∞⟮I, I⟯ X}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × X => Φ q.1 q.2)
    (hΦ' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × X => (Φ q.1).symm q.2)
    (h0 : ∀ y, Φ 0 y = y) {C : Set X} (hC : IsClosed C) (hCU : C ⊆ φ.imageᶜ)
    (hfix : ∀ t, ∀ y ∉ C, Φ t y = y) :
    ∃ θ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W, IsFixingIsotopy θ ∧ ∀ t x, ι (θ t x) = Φ t (ι x) := by
  obtain ⟨g, hl, hr, hg, -, -⟩ := exists_inverse hι hinj hpres hrange
  -- a map of the space which fixes the points off `C` gives one of the manifold
  have key : ∀ A : ℝ → X → X, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × X => A q.1 q.2) →
      (∀ t, Injective (A t)) → (∀ t, ∀ y ∉ C, A t y = y) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun q : ℝ × W => g (A q.1 (ι q.2))) ∧
        ∀ t x, ι (g (A t (ι x))) = A t (ι x) := by
    intro A hA hAi hAf
    have hmap : ∀ t, ∀ y ∈ φ.imageᶜ, A t y ∈ φ.imageᶜ := fun t y hy h => by
      have hn : A t y ∉ C := fun hc => hCU hc h
      exact hy ((hAi t (hAf t _ hn)).subst (motive := fun z => z ∈ φ.image) h)
    refine ⟨fun q => ?_, fun t x => ?_⟩
    · by_cases hq : ι q.2 ∈ φ.image
      · refine contMDiffAt_snd.congr_of_eventuallyEq (f₁ := fun q : ℝ × W => g (A q.1 (ι q.2))) ?_
        filter_upwards [((hC.isOpen_compl.preimage hι.continuous).preimage
          continuous_snd).mem_nhds (fun hc => hCU hc hq)] with p hp
        show g (A p.1 (ι p.2)) = p.2
        rw [hAf _ _ hp, hl]
      · exact ((hg.contMDiffAt (φ.isCompact_image.isClosed.isOpen_compl.mem_nhds
          (hmap q.1 _ hq))).comp (f := fun q : ℝ × W => A q.1 (ι q.2)) q
          ((hA.comp (contMDiff_fst.prodMk (hι.comp contMDiff_snd))).contMDiffAt))
    · by_cases hx : ι x ∈ φ.image
      · rw [hAf t _ (fun hc => hCU hc hx), hl]
      · exact hr _ (hmap t _ hx)
  obtain ⟨h1, e1⟩ := key (fun t => Φ t) hΦ (fun t => (Φ t).injective) hfix
  obtain ⟨h2, e2⟩ := key (fun t => (Φ t).symm) hΦ' (fun t => (Φ t).symm.injective)
    fun t y hy => (Φ t).injective (((Φ t).apply_symm_apply y).trans (hfix t y hy).symm)
  let θ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W := fun t =>
    { toFun := fun x => g (Φ t (ι x))
      invFun := fun x => g ((Φ t).symm (ι x))
      left_inv := fun x => by simp [e1, hl]
      right_inv := fun x => by simp [e2, hl]
      contMDiff_toFun := h1.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
      contMDiff_invFun := h2.comp ((contMDiff_const (c := t)).prodMk contMDiff_id) }
  refine ⟨θ, ⟨h1, fun x => ?_, fun t x hx => ?_⟩, e1⟩
  · show g (Φ 0 (ι x)) = x
    rw [h0, hl]
  · show g (Φ t (ι x)) = x
    have hb : ι x ∈ φ.image := by
      by_contra h
      exact ((𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint x).1 hx
        ((isInteriorPoint_iff hι hinj hpres hrange x).2 h)
    rw [hfix t _ (fun hc => hCU hc hb), hl]

end Lasagna.Exterior

end
