/-
The path metric of the smooth part of a cone manifold.
-/
import Canon.Lemmas.Hyperbolic.Branched.AxisChart
import Canon.Lemmas.Hyperbolic.Branched.Completion

/-!
# The smooth part of a cone manifold

The points of a cone manifold `Y` off its singular set form a hyperbolic manifold.  With the
infimum of the lengths of its paths as distance it is locally isometric to `Y`, also near the
singular set, so its completion is `Y` again, with the distance of the lengths of paths.

## Main results

* `Hyperbolic.Branched.isLiftCover_of_isOpenEmbedding`: the smooth part covers itself, so that
  `Hyperbolic.Branched.LiftedSpace` is the smooth part with its path metric.
* `Hyperbolic.Branched.exists_liftEDist_eq_of_mem_range`,
  `Hyperbolic.Branched.exists_liftEDist_eq_of_axisChart`: near every point of `Y` it has the
  distances of `Y`.
* `Hyperbolic.Branched.LiftedSpace.completionHomeomorph`: its completion is `Y`.
-/

open Set Metric Filter Topology unitInterval Hyperbolic.ConeModel Hyperbolic.InfiniteCone
open UniformSpace (Completion)
open scoped ENNReal NNReal

noncomputable section

namespace Hyperbolic.Branched

variable {M Y : Type*} [TopologicalSpace M] [MetricSpace Y] {ι : M → Y}

/-- An open embedding onto smooth points is a covering of its image. -/
theorem isLiftCover_of_isOpenEmbedding [PathConnectedSpace M] (hι : IsOpenEmbedding ι)
    (hs : ∀ x, HasSmoothChart Y (ι x)) : IsLiftCover ι where
  isCoveringMapOn := by
    rintro _ ⟨x, rfl⟩
    have : Subsingleton (ι ⁻¹' {ι x}) :=
      ⟨fun a b => Subtype.ext (hι.injective (a.2.trans b.2.symm))⟩
    let _ : Unique (ι ⁻¹' {ι x}) := ⟨⟨⟨x, rfl⟩⟩, fun a => Subsingleton.elim _ _⟩
    have : DiscreteTopology (ι ⁻¹' {ι x}) := Subsingleton.discreteTopology
    refine ⟨this, range ι, mem_range_self x, hι.isOpen_range, ?_, ?_⟩
    · rw [preimage_range]; exact isOpen_univ
    · have hu : ι ⁻¹' range ι = univ := preimage_range ι
      let f : ι ⁻¹' range ι ≃ₜ range ι :=
        ((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ M)).trans hι.isEmbedding.toHomeomorph
      exact ⟨f.trans (Homeomorph.prodUnique (range ι) (ι ⁻¹' {ι x})).symm, fun y => rfl⟩
  continuous := hι.continuous
  isOpen_range := hι.isOpen_range
  smooth := hs
  joined := fun p q => PathConnectedSpace.joined p q

/-- Near a point of the smooth part the infimum of the lengths is the distance. -/
theorem exists_liftEDist_eq_of_mem_range (h : IsLiftCover ι) (hinj : Function.Injective ι) {y : Y}
    (hy : y ∈ range ι) :
    ∃ r > 0, ∀ p q : M, ι p ∈ ball y r → ι q ∈ ball y r → liftEDist ι p q = edist (ι p) (ι q) := by
  obtain ⟨x, rfl⟩ := hy
  obtain ⟨ε, hε, U, -, -, himg, -, -, hiso⟩ := exists_sheet h x
  have hU : ∀ p, ι p ∈ ball (ι x) ε → p ∈ U := fun p hp => by
    obtain ⟨u, hu, e⟩ := (himg.symm ▸ hp : ι p ∈ ι '' U)
    exact hinj e ▸ hu
  refine ⟨ε / 2, half_pos hε, fun p q hp hq => ?_⟩
  have hle := ball_subset_ball (x := ι x) (half_le_self hε.le)
  refine hiso p (hU p (hle hp)) q (hU q (hle hq)) ?_
  rw [mem_ball] at hp hq
  rw [dist_comm (ι x)]
  linarith

/-- Near a singular point the distance of two smooth points is the infimum of the lengths of the
paths of smooth points between them. -/
theorem exists_liftEDist_eq_of_axisChart {S : Set Y} (hι : IsOpenEmbedding ι) (hr : range ι = Sᶜ)
    {y : Y} (C : AxisChart Y S y) (p q : M) (hp : ι p ∈ ball y C.radius)
    (hq : ι q ∈ ball y C.radius) : liftEDist ι p q = edist (ι p) (ι q) := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) (edist_le_liftEDist p q)
  have hS : ∀ x : M, ι x ∉ S := fun x => hr.subset (mem_range_self x)
  obtain ⟨P, hP, hPp⟩ : ι p ∈ C.fold '' punctured C.radius := by
    rw [C.image_fold_punctured]; exact ⟨hp, hS p⟩
  obtain ⟨Q, hQ, hQq, hPQ⟩ := C.exists_fold_near hP.1 hq
  have hQ' : Q ∈ punctured C.radius := by
    have : Q ∈ ball (axisPt 0) C.radius ∧ Q.rad ≠ 0 := ⟨hQ, fun h =>
      hS q (hQq ▸ (C.mem_sing_iff hQ).2 h)⟩
    exact ⟨this.1, lt_of_le_of_ne Q.rad_nonneg this.2.symm⟩
  obtain ⟨a, ha, hal⟩ := exists_path_punctured C.radius_pos hP hQ' (δ := δ) (by exact_mod_cast hδ)
  have hmem : ∀ t, C.fold (a t) ∈ range ι := fun t => by
    rw [hr]
    exact (C.image_fold_punctured.subset (mem_image_of_mem _ (ha t))).2
  choose c hc using hmem
  have hcc : Continuous c := hι.isInducing.continuous_iff.2 (by
    have : ι ∘ c = fun t => C.fold (a t) := funext hc
    rw [this]
    exact C.continuousOn_fold.comp_continuous a.continuous ha)
  let γ : Path p q := ⟨⟨c, hcc⟩, hι.injective (by simp [hc, hPp]), hι.injective (by simp [hc, hQq])⟩
  refine (iInf_le _ γ).trans ?_
  have h1 : eVariationOn (fun t => ι (γ t)) univ ≤ eVariationOn a univ := by
    refine eVariationOn_univ_le_of_eventually_edist_le fun t => ?_
    obtain ⟨η, hη, -, hd⟩ := C.exists_ball_dist_fold (ha t)
    refine ⟨a ⁻¹' ball (a t) η, a.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hη),
      fun s hs s' hs' => le_of_eq ?_⟩
    show edist (ι (c s)) (ι (c s')) = _
    rw [hc, hc, edist_dist, edist_dist, hd _ hs _ hs']
  refine h1.trans (hal.trans (add_le_add (le_of_eq ?_) (by simp)))
  rw [edist_dist, hPQ, hPp, edist_dist]

/-- The points off the singular set are dense. -/
theorem exists_mem_ball_of_axisChart {S : Set Y} {y : Y} (C : AxisChart Y S y) {r : ℝ}
    (hr : 0 < r) : ∃ x ∉ S, x ∈ ball y r := by
  set η := min r C.radius / 2 with hη
  have hη0 : 0 < η := half_pos (lt_min hr C.radius_pos)
  have hηr : η < min r C.radius := half_lt_self (lt_min hr C.radius_pos)
  set p := ofPolar η 0 0 hη0.le
  have hd : dist p (axisPt 0) = η := by
    rw [← Real.arcosh_cosh (dist_nonneg (x := p)), cosh_dist_axisPt]
    simp [p, ofPolar, Real.arcosh_cosh hη0.le]
  have hp : p ∈ ball (axisPt 0) C.radius := by
    rw [mem_ball, hd]; exact hηr.trans_le (min_le_right _ _)
  refine ⟨C.fold p, fun h => ?_, ?_⟩
  · have := (C.mem_sing_iff hp).1 h
    exact hη0.ne' this
  · rw [mem_ball, C.dist_fold_center hp, hd]
    exact hηr.trans_le (min_le_left _ _)

namespace LiftedSpace

variable [CompleteSpace Y] {h : IsLiftCover ι}
  (hloc : ∀ y : Y, ∃ r > 0, ∀ p q : M, ι p ∈ ball y r → ι q ∈ ball y r →
    liftEDist ι p q = edist (ι p) (ι q))
include hloc

/-- The projection of the completion is locally isometric over every point. -/
theorem exists_dist_proj_eq (y : Y) : ∃ r > 0, ∀ x x' : Completion (LiftedSpace h),
    proj x ∈ ball y r → proj x' ∈ ball y r → dist x x' = dist (proj x) (proj x') := by
  obtain ⟨r, hr, hd⟩ := hloc y
  refine ⟨r, hr, fun x x' hx hx' => ?_⟩
  have hc : Continuous (proj : Completion (LiftedSpace h) → Y) :=
    lipschitz_proj_completion.continuous
  set O : Set (Completion (LiftedSpace h) × Completion (LiftedSpace h)) :=
    {z | proj z.1 ∈ ball y r ∧ proj z.2 ∈ ball y r}
  have hO : IsOpen O := (isOpen_ball.preimage (hc.comp continuous_fst)).inter
    (isOpen_ball.preimage (hc.comp continuous_snd))
  set D : Set (Completion (LiftedSpace h) × Completion (LiftedSpace h)) :=
    range (Prod.map ((↑) : LiftedSpace h → _) ((↑) : LiftedSpace h → _))
  have hD : Dense D := Completion.denseRange_coe.prodMap Completion.denseRange_coe
  have heq : EqOn (fun z => dist z.1 z.2) (fun z => dist (proj z.1) (proj z.2)) (O ∩ D) := by
    rintro _ ⟨⟨h1, h2⟩, ⟨⟨p, q⟩, rfl⟩⟩
    simp only [Prod.map_fst, Prod.map_snd, proj_coe, Completion.dist_eq] at h1 h2 ⊢
    rw [dist_edist, edist_eq, dist_edist]
    exact congrArg _ (hd p q h1 h2)
  have := heq.closure continuous_dist ((hc.comp continuous_fst).dist (hc.comp continuous_snd))
  exact this (hD.open_subset_closure_inter hO (show (x, x') ∈ O from ⟨hx, hx'⟩))

/-- The projection of the completion is injective. -/
theorem injective_proj : Function.Injective (proj : Completion (LiftedSpace h) → Y) := by
  intro x x' e
  obtain ⟨r, hr, hd⟩ := exists_dist_proj_eq (h := h) hloc (proj x)
  exact dist_eq_zero.1 ((hd x x' (mem_ball_self hr) (e ▸ mem_ball_self hr)).trans
    (by rw [e, dist_self]))

/-- Every limit of points of the smooth part is a point of its completion. -/
theorem surjective_proj (hdense : DenseRange ι) :
    Function.Surjective (proj : Completion (LiftedSpace h) → Y) := by
  intro y
  obtain ⟨r, hr, hd⟩ := hloc y
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (hdense y)
  choose p hp using hu
  let j : M → Completion (LiftedSpace h) := ((↑) : LiftedSpace h → Completion (LiftedSpace h))
  have hj : ∀ a b, dist (j a) (j b) = (liftEDist ι a b).toReal := fun a b =>
    Completion.dist_eq (α := LiftedSpace h) a b
  have hcau : CauchySeq fun n => j (p n) := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim) (min r (ε / 2)) (lt_min hr (half_pos hε))
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    have h2 := hN N le_rfl
    rw [← hp] at h1 h2
    rw [hj, hd (p n) (p N) (mem_ball.2 (h1.trans_le (min_le_left _ _)))
      (mem_ball.2 (h2.trans_le (min_le_left _ _))), ← dist_edist]
    linarith [dist_triangle_right (ι (p n)) (ι (p N)) y, min_le_right r (ε / 2)]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨x, tendsto_nhds_unique ((lipschitz_proj_completion.continuous.tendsto x).comp hx) ?_⟩
  refine hlim.congr fun n => ?_
  rw [← hp]
  exact (proj_coe (h := h) (p n)).symm

/-- **The completion of the smooth part is the cone manifold.** -/
def completionHomeomorph (hdense : DenseRange ι) : Completion (LiftedSpace h) ≃ₜ Y :=
  Equiv.toHomeomorphOfContinuousOpen
    (Equiv.ofBijective proj ⟨injective_proj hloc, surjective_proj hloc hdense⟩)
    lipschitz_proj_completion.continuous fun W hW => by
      refine Metric.isOpen_iff.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨r, hr, hd⟩ := exists_dist_proj_eq (h := h) hloc (proj x)
      obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.1 hW x hx
      refine ⟨min r δ, lt_min hr hδ, fun y hy => ?_⟩
      obtain ⟨x', rfl⟩ := surjective_proj (h := h) hloc hdense y
      refine ⟨x', hδW ?_, rfl⟩
      have hy' := mem_ball.1 hy
      rw [mem_ball, hd x' x (mem_ball.2 (hy'.trans_le (min_le_left _ _))) (mem_ball_self hr)]
      exact hy'.trans_le (min_le_right _ _)

end LiftedSpace

end Hyperbolic.Branched
