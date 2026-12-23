/-
Closed manifolds and their products with a line in Euclidean spaces.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.EndSpeed
import Canon.Lemmas.Manifold.FieldAlongMap
import Canon.Lemmas.Manifold.LocalAddition
import Canon.Lemmas.Manifold.SmoothRetraction

/-!
# The symplectisation in a Euclidean space

A closed three-manifold lies in a Euclidean space, and its symplectisation in the product of this
space with a line.  There the local additions of the manifold extend smoothly to all small vectors,
and the metric of the symplectisation is equivalent to that of the Euclidean space.

## Main definitions

* `FarFloer.Taubes.ambientDeriv ι x`, `FarFloer.Taubes.ambientVector ι x`: tangent vectors as
  vectors of the Euclidean space.
* `FarFloer.Taubes.IsLineAddition ι E G P K ρ`: a local addition in the Euclidean space.

## Main results

* `FarFloer.Taubes.exists_isLineAddition`: local additions and tangent projections.
* `FarFloer.Taubes.exists_metricLength_le`: the two metrics are equivalent.
-/

open EmbeddedContact Filter Manifold Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space) M]
  [IsManifold (𝓡 3) ∞ M] {ι : M → EuclideanSpace ℝ (Fin N)} {E : TangentBundle (𝓡 3) M → M}

/-- Near a compact set a differentiable map is Lipschitz, uniformly. -/
theorem exists_forall_norm_sub_le_of_isCompact {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {C : Set X}
    (hC : IsCompact C) (hf : ∀ x ∈ C, ContDiffAt ℝ 1 f x) :
    ∃ K ρ : ℝ, 0 < ρ ∧ 0 ≤ K ∧ ∀ x ∈ C, ∀ y ∈ ball x ρ, ‖f y - f x‖ ≤ K * ‖y - x‖ := by
  refine hC.induction_on (p := fun s => ∃ K ρ : ℝ, 0 < ρ ∧ 0 ≤ K ∧
    ∀ x ∈ s, ∀ y ∈ ball x ρ, ‖f y - f x‖ ≤ K * ‖y - x‖) ⟨0, 1, one_pos, le_rfl, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨K, ρ, hρ, hK, h⟩
    exact ⟨K, ρ, hρ, hK, fun x hx => h x (hst hx)⟩
  · rintro s t ⟨K, ρ, hρ, hK, h⟩ ⟨K', ρ', hρ', hK', h'⟩
    refine ⟨max K K', min ρ ρ', lt_min hρ hρ', hK.trans (le_max_left _ _), ?_⟩
    rintro x (hx | hx) y hy
    · exact (h x hx y (ball_subset_ball (min_le_left _ _) hy)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (h' x hx y (ball_subset_ball (min_le_right _ _) hy)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · intro x hx
    obtain ⟨K, t, ht, h⟩ := (hf x hx).exists_lipschitzOnWith
    obtain ⟨ρ, hρ, hρt⟩ := nhds_basis_ball.mem_iff.1 ht
    refine ⟨ball x (ρ / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hρ)), K, ρ / 2,
      half_pos hρ, K.2, fun y hy y' hy' => ?_⟩
    have h1 : y ∈ ball x ρ := ball_subset_ball (half_le_self hρ.le) hy
    have h2 : y' ∈ ball x ρ := by
      rw [mem_ball] at *
      linarith [dist_triangle y' y x]
    exact h.norm_sub_le (hρt h2) (hρt h1)

variable (ι) in
/-- The derivative of a map from a manifold to a Euclidean space. -/
def ambientDeriv (x : M) : Space →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ι x

/-- A closed manifold in a Euclidean space is a smooth retract of an open set. -/
theorem exists_retraction [CompactSpace M] [T2Space M] [Nonempty M]
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι) (hι1 : Function.Injective ι)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x)) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin N))) (r : EuclideanSpace ℝ (Fin N) → M)
      (r' : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] Space), IsOpen U ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (𝓡 3) ∞ r U ∧ (∀ x, ι x ∈ U) ∧
      (∀ x, r (ι x) = x) ∧ (∀ x w, r' (ι x) (ambientDeriv ι x w) = w) ∧
      ContDiffOn ℝ ∞ (fun y => ι (r y)) U ∧
      (∀ x, HasFDerivAt (fun y => ι (r y)) ((ambientDeriv ι x).comp (r' (ι x))) (ι x)) ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) (𝓡 3).tangent ∞
        (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
          (⟨r q.1, r' q.1 q.2⟩ : TangentBundle (𝓡 3) M)) (U ×ˢ univ) := by
  obtain ⟨U, r, hU, hr, hιU, hrι⟩ := exists_smooth_retraction_of_embedding hι hι1 hι2
  have hrd (x : M) : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (𝓡 3) r (ι x) :=
    ((hr.contMDiffAt (hU.mem_nhds (hιU x))).mdifferentiableAt (by simp))
  refine ⟨U, r, fun y => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (𝓡 3) r y, hU, hr, hιU, hrι,
    fun x w => ?_, (hι.comp_contMDiffOn hr).contDiffOn, fun x => ?_, ?_⟩
  · have h1 := mfderiv_comp x (hrd x) (hι.mdifferentiableAt (by simp))
    have h2 : r ∘ ι = id := funext hrι
    rw [h2, mfderiv_id] at h1
    exact (DFunLike.congr_fun h1 w).symm
  · have h1 := ((hι.mdifferentiableAt (x := r (ι x)) (by simp)).hasMFDerivAt.comp (ι x)
      (hrd x).hasMFDerivAt).hasFDerivAt
    rw [hrι x] at h1
    exact h1
  · have h0 : IsOpen (U ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N)))) := hU.prod isOpen_univ
    have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) (𝓡 3) ∞
        (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) => r q.1) (U ×ˢ univ) :=
      hr.comp contDiff_fst.contMDiff.contMDiffOn fun q hq => hq.1
    have h2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))
        𝓘(ℝ, EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)).tangent ∞
        fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) => (⟨q, (q.2, 0)⟩ :
          TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))
            (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) :=
      contMDiff_vectorSpace_iff_contDiff.2 (by fun_prop)
    refine (Manifold.contMDiffOn_mfderiv_along h0 h1 h2.contMDiffOn).congr fun q hq => ?_
    exact congrArg (fun L : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) →L[ℝ] Space =>
      (⟨r q.1, L (q.2, 0)⟩ : TangentBundle (𝓡 3) M)) ((hr.contMDiffAt (hU.mem_nhds
        hq.1)).mdifferentiableAt (by simp) |>.hasMFDerivAt.comp q
          (hasFDerivAt_fst (𝕜 := ℝ)).hasMFDerivAt).mfderiv.symm

/-- **A local addition in a Euclidean space** in which the manifold lies: it extends smoothly to all
small vectors, with uniform bounds, and its derivative is the projection `P x` to the tangent space.
Near `x` this projection is injective on the manifold. -/
theorem exists_ambient [CompactSpace M] [T2Space M] (hE : IsLocalAddition E)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι) (hι1 : Function.Injective ι)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x)) :
    ∃ (G : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (P : M → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) (K ρ : ℝ), 0 < ρ ∧ 0 ≤ K ∧
      (∀ x w, G (ι x, ambientDeriv ι x w) = ι (E ⟨x, w⟩)) ∧
      (∀ x m, ‖m‖ < ρ → ContDiffAt ℝ ∞ G (ι x, m) ∧
        ∀ q, ‖fderiv ℝ G (ι x, m) q - P x (q.1 + q.2)‖ ≤ K * ‖m‖ * ‖q‖) ∧
      (∀ x, ‖P x‖ ≤ K) ∧ (∀ x w, P x (ambientDeriv ι x w) = ambientDeriv ι x w) ∧
      (∀ x m, ∃ w, P x m = ambientDeriv ι x w) ∧
      ∀ x y y', ‖ι y - ι x‖ < ρ → ‖ι y' - ι x‖ < ρ → P x (ι y - ι y') = 0 → y = y' := by
  obtain hM | hM := isEmpty_or_nonempty M
  · exact ⟨0, 0, 0, 1, one_pos, le_rfl, hM.elim, hM.elim, hM.elim, hM.elim, hM.elim, hM.elim⟩
  obtain ⟨U, r, r', hU, -, hιU, hrι, hr'ι, hR, hRP, hF⟩ := exists_retraction hι hι1 hι2
  let P (x : M) := (ambientDeriv ι x).comp (r' (ι x))
  let G (q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
    ι (E ⟨r q.1, r' q.1 q.2⟩)
  have hpt {x y : M} (h : x = y) (w : Space) :
      (⟨x, w⟩ : TangentBundle (𝓡 3) M) = ⟨y, w⟩ := by
    subst h
    rfl
  have hGι (x : M) (w : Space) :
      G (ι x, ambientDeriv ι x w) = ι (E ⟨x, w⟩) := by
    refine congrArg (fun q => ι (E q)) ((hpt (hrι x) _).trans ?_)
    exact congrArg _ (hr'ι x w)
  -- the map is smooth near the zero vectors
  have hG (x : M) : ∀ᶠ q in 𝓝 (ι x, (0 : EuclideanSpace ℝ (Fin N))), ContDiffAt ℝ ∞ G q := by
    have h0 : (ι x, (0 : EuclideanSpace ℝ (Fin N))) ∈ U ×ˢ univ := ⟨hιU x, trivial⟩
    have h1 := hF.contMDiffAt ((hU.prod isOpen_univ).mem_nhds h0)
    have h2 : (⟨r (ι x), r' (ι x) 0⟩ : TangentBundle (𝓡 3) M) = ⟨x, 0⟩ := by
      rw [map_zero]
      exact hpt (hrι x) 0
    have h3 := h1.continuousAt.eventually (h2 ▸ hE.contMDiffAt x)
    filter_upwards [h3, (hU.prod isOpen_univ).mem_nhds h0] with q hq hqU
    exact (hι.contMDiffAt.comp q (hq.comp q (hF.contMDiffAt
      ((hU.prod isOpen_univ).mem_nhds hqU)))).contDiffAt
  -- its derivative
  have hG0 (x : M) (q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
      fderiv ℝ G (ι x, 0) q = P x (q.1 + q.2) := by
    have h0 := ((hG x).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h1 := (HasFDerivAt.comp (g := G) (ι x) h0
      (hasFDerivAt_prodMk_left (ι x) (0 : EuclideanSpace ℝ (Fin N)))).unique
        ((hRP x).congr_of_eventuallyEq (Eventually.of_forall fun y => congrArg ι
          ((congrArg E (congrArg _ (map_zero (r' y)))).trans (hE.apply_zero (r y)))))
    have h2 : MDifferentiableAt 𝓘(ℝ, Space) (𝓡 3) (fun w : Space => E ⟨x, w⟩) 0 := by
      by_contra h
      have h3 := hE.mfderiv_zero x (EuclideanSpace.single 0 1)
      rw [mfderiv_zero_of_not_mdifferentiableAt h] at h3
      have h4 : EuclideanSpace.single 0 1 = (0 : Space) := h3.symm
      simp at h4
    have h3 : HasFDerivAt (fun m => G (ι x, m)) (P x) 0 := by
      have h4 : HasMFDerivAt 𝓘(ℝ, Space) (𝓡 3) (fun w : Space => E ⟨x, w⟩) (r' (ι x) 0)
          (ContinuousLinearMap.id ℝ Space) := by
        have h5 := h2.hasMFDerivAt
        have h6 : mfderiv 𝓘(ℝ, Space) (𝓡 3) (fun w : Space => E ⟨x, w⟩) 0 =
          ContinuousLinearMap.id ℝ Space := ContinuousLinearMap.ext (hE.mfderiv_zero x)
        rw [h6] at h5
        rwa [map_zero]
      have h5 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
          (fun m => ι (E ⟨x, r' (ι x) m⟩)) 0
          ((ambientDeriv ι (E ⟨x, r' (ι x) 0⟩)).comp (r' (ι x))) :=
        HasMFDerivAt.comp (f := fun m => E ⟨x, r' (ι x) m⟩) 0
          (hι.mdifferentiableAt (x := E ⟨x, r' (ι x) 0⟩) (by simp)).hasMFDerivAt
          (h4.comp (0 : EuclideanSpace ℝ (Fin N)) (r' (ι x)).hasFDerivAt.hasMFDerivAt)
      have h6 : E ⟨x, r' (ι x) 0⟩ = x := (congrArg E (congrArg _ (map_zero _))).trans
        (hE.apply_zero x)
      rw [h6] at h5
      exact h5.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun m =>
        congrArg (fun q => ι (E q)) (hpt (hrι x) (r' (ι x) m)))
    have h4 := (HasFDerivAt.comp (g := G) (0 : EuclideanSpace ℝ (Fin N)) h0
      (hasFDerivAt_prodMk_right (ι x) (0 : EuclideanSpace ℝ (Fin N)))).unique h3
    have h5 : fderiv ℝ G (ι x, 0) q =
        fderiv ℝ G (ι x, 0) (q.1, 0) + fderiv ℝ G (ι x, 0) (0, q.2) := by
      rw [← map_add]
      simp
    rw [h5, map_add]
    exact congrArg₂ _ (DFunLike.congr_fun h1 q.1) (DFunLike.congr_fun h4 q.2)
  -- uniform bounds
  have hc : Continuous fun x => (ι x, (0 : EuclideanSpace ℝ (Fin N))) :=
    hι.continuous.prodMk continuous_const
  obtain ⟨K₁, ρ₁, hρ₁, hK₁, h1⟩ := exists_forall_norm_sub_le_of_isCompact (isCompact_range hc)
    (f := fderiv ℝ G) (by
      rintro _ ⟨x, rfl⟩
      exact (hG x).self_of_nhds.fderiv_right (m := 1) (by norm_cast))
  obtain ⟨ρ₂, hρ₂, h2⟩ := (isCompact_range hc).exists_thickening_subset_open
    (isOpen_interior (s := {q | ContDiffAt ℝ ∞ G q})) (by
      rintro _ ⟨x, rfl⟩
      exact mem_interior_iff_mem_nhds.2 (hG x))
  have hR' (x : M) : ContDiffAt ℝ 1 (fderiv ℝ fun y => ι (r y)) (ι x) :=
    (hR.contDiffAt (hU.mem_nhds (hιU x))).fderiv_right (m := 1) (by norm_cast)
  obtain ⟨K₂, hK₂⟩ := (isCompact_range hι.continuous).exists_bound_of_continuousOn
    (f := fderiv ℝ fun y => ι (r y)) (by
      rintro _ ⟨x, rfl⟩
      exact (hR' x).continuousAt.continuousWithinAt)
  obtain ⟨K₃, ρ₃, hρ₃, hK₃, h3⟩ := exists_forall_norm_sub_le_of_isCompact
    (isCompact_range hι.continuous) (f := fderiv ℝ fun y => ι (r y)) (by
      rintro _ ⟨x, rfl⟩
      exact hR' x)
  obtain ⟨ρ₄, hρ₄, h4⟩ := (isCompact_range hι.continuous).exists_thickening_subset_open hU (by
    rintro _ ⟨x, rfl⟩
    exact hιU x)
  set ρ := min (min ρ₁ ρ₂) (min (min ρ₃ ρ₄) (1 / (2 * (K₃ + 1))))
  have hρ : 0 < ρ := by positivity
  refine ⟨G, P, max K₁ K₂, ρ, hρ, hK₁.trans (le_max_left _ _), hGι, fun x m hm => ?_, fun x => ?_,
    fun x w => congrArg (ambientDeriv ι x) (hr'ι x w), fun x m => ⟨_, rfl⟩, ?_⟩
  · have h5 : dist (ι x, m) (ι x, (0 : EuclideanSpace ℝ (Fin N))) = ‖m‖ := by
      rw [dist_prod_same_left, dist_zero_right]
    have h6 : ‖m‖ < ρ₁ := hm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h7 : ‖m‖ < ρ₂ := hm.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    refine ⟨interior_subset (h2 (mem_thickening_iff.2 ⟨_, ⟨x, rfl⟩, by rwa [h5]⟩)), fun q => ?_⟩
    have h8 := h1 _ ⟨x, rfl⟩ (ι x, m) (by rwa [mem_ball, h5])
    rw [← dist_eq_norm (ι x, m), h5] at h8
    rw [← hG0, ← sub_apply]
    exact (ContinuousLinearMap.le_of_opNorm_le _ h8 q).trans (by gcongr; exact le_max_left _ _)
  · rw [show P x = _ from (hRP x).fderiv.symm]
    exact (hK₂ _ ⟨x, rfl⟩).trans (le_max_right _ _)
  · intro x y y' hy hy' h
    have h5 : ρ ≤ ρ₃ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have h6 : ρ ≤ ρ₄ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have h7 : ρ ≤ 1 / (2 * (K₃ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h8 : K₃ * ρ ≤ 1 / 2 := by
      calc K₃ * ρ ≤ (K₃ + 1) * (1 / (2 * (K₃ + 1))) := by gcongr; linarith
        _ = 1 / 2 := by field_simp
    have h9 := (convex_ball (ι x) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := fun y => ι (r y)) (f' := fderiv ℝ fun y => ι (r y)) (φ := P x) (C := 1 / 2)
      (fun z hz => ((hR.contDiffAt (hU.mem_nhds (h4 (mem_thickening_iff.2
        ⟨_, ⟨x, rfl⟩, hz.trans_le h6⟩)))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz => by
        rw [show P x = _ from (hRP x).fderiv.symm]
        have h10 := h3 _ ⟨x, rfl⟩ z (ball_subset_ball h5 hz)
        rw [mem_ball, dist_eq_norm] at hz
        exact h10.trans ((mul_le_mul_of_nonneg_left hz.le hK₃).trans h8))
      (mem_ball_iff_norm.2 hy') (mem_ball_iff_norm.2 hy)
    simp only [hrι, h, sub_zero] at h9
    refine hι1 (sub_eq_zero.1 (norm_le_zero_iff.1 ?_))
    linarith

variable (ι) in
/-- The derivative of `(s, y) ↦ (s, ι y)`. -/
def ambientVector (x : M) : ℝ × Space →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (ambientDeriv ι x)

variable (ι E) in
/-- The map `G` is the sum on the line and the local addition `E` on the manifold, extended to a
Euclidean space, and its derivative is nearly the projection `P x` to the tangent space. -/
structure IsLineAddition (G : (ℝ × EuclideanSpace ℝ (Fin N)) × ℝ × EuclideanSpace ℝ (Fin N) →
      ℝ × EuclideanSpace ℝ (Fin N))
    (P : M → ℝ × EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N)) (K ρ : ℝ) :
    Prop where
  pos : 0 < ρ
  one_le : 1 ≤ K
  apply_eq (s : ℝ) (x : M) (w : ℝ × Space) :
    G ((s, ι x), ambientVector ι x w) = (s + w.1, ι (E ⟨x, w.2⟩))
  contDiffAt (s : ℝ) (x : M) {m : ℝ × EuclideanSpace ℝ (Fin N)} : ‖m‖ < ρ →
    ContDiffAt ℝ ∞ G ((s, ι x), m)
  norm_fderiv_sub_le (s : ℝ) (x : M) {m : ℝ × EuclideanSpace ℝ (Fin N)} : ‖m‖ < ρ →
    ∀ q, ‖fderiv ℝ G ((s, ι x), m) q - P x (q.1 + q.2)‖ ≤ K * ‖m‖ * ‖q‖
  norm_le (x : M) : ‖P x‖ ≤ K
  apply_vector (x : M) (w : ℝ × Space) : P x (ambientVector ι x w) = ambientVector ι x w
  exists_eq (x : M) (m : ℝ × EuclideanSpace ℝ (Fin N)) : ∃ w, P x m = ambientVector ι x w
  eq_of_apply_eq_zero (x : M) {q q' : ℝ × M} : ‖ι q.2 - ι x‖ < ρ → ‖ι q'.2 - ι x‖ < ρ →
    P x ((q.1, ι q.2) - (q'.1, ι q'.2)) = 0 → q = q'

/-- **A local addition on the product with a line**, in a Euclidean space. -/
theorem exists_isLineAddition [CompactSpace M] [T2Space M] (hE : IsLocalAddition E)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι) (hι1 : Function.Injective ι)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x)) : ∃ G P K ρ, IsLineAddition ι E G P K ρ := by
  obtain ⟨G, P, K, ρ, hρ, hK, h1, h2, h3, h4, h5, h6⟩ := exists_ambient hE hι hι1 hι2
  let G' (q : (ℝ × EuclideanSpace ℝ (Fin N)) × ℝ × EuclideanSpace ℝ (Fin N)) :
    ℝ × EuclideanSpace ℝ (Fin N) := (q.1.1 + q.2.1, G (q.1.2, q.2.2))
  have h7 (s : ℝ) (x : M) {m : ℝ × EuclideanSpace ℝ (Fin N)} (hm : ‖m‖ < ρ) :
      ContDiffAt ℝ ∞ G' ((s, ι x), m) ∧ ∀ q, ‖fderiv ℝ G' ((s, ι x), m) q -
        (ContinuousLinearMap.id ℝ ℝ).prodMap (P x) (q.1 + q.2)‖ ≤ max 1 K * ‖m‖ * ‖q‖ := by
    obtain ⟨h7, h8⟩ := h2 x m.2 ((norm_snd_le m).trans_lt hm)
    have h9 : HasFDerivAt G' _ ((s, ι x), m) :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((s, ι x), m))).fst.add hasFDerivAt_snd.fst).prodMk
        (((h7.differentiableAt (by simp)).hasFDerivAt).comp ((s, ι x), m)
          (hasFDerivAt_fst.snd.prodMk hasFDerivAt_snd.snd))
    refine ⟨?_, fun q => ?_⟩
    · exact ((contDiffAt_fst.fst).add contDiffAt_snd.fst).prodMk
        (h7.comp ((s, ι x), m) (contDiffAt_fst.snd.prodMk contDiffAt_snd.snd))
    · rw [h9.fderiv]
      have h10 := h8 (q.1.2, q.2.2)
      have h11 : ‖(q.1.2, q.2.2)‖ ≤ ‖q‖ :=
        max_le_max (norm_snd_le q.1) (norm_snd_le q.2)
      refine max_le ?_ (h10.trans (mul_le_mul (mul_le_mul (le_max_right _ _) (norm_snd_le m)
        (norm_nonneg _) (by positivity)) h11 (norm_nonneg _) (by positivity)))
      refine (le_of_eq (norm_eq_zero.2 (sub_self (q.1.1 + q.2.1)))).trans (by positivity)
  refine ⟨G', fun x => (ContinuousLinearMap.id ℝ ℝ).prodMap (P x), max 1 K, ρ, hρ, le_max_left _ _,
    fun s x w => Prod.ext rfl (h1 x w.2), fun s x _ hm => (h7 s x hm).1,
    fun s x _ hm => (h7 s x hm).2, fun x => ?_, fun x w => Prod.ext rfl (h4 x w.2), fun x m => ?_,
    fun x q q' hq hq' h => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun m => max_le ?_ ?_
    · exact (norm_fst_le m).trans (le_mul_of_one_le_left (norm_nonneg m) (le_max_left _ _))
    · exact (ContinuousLinearMap.le_of_opNorm_le _ (h3 x) m.2).trans (mul_le_mul
        (le_max_right _ _) (norm_snd_le m) (norm_nonneg _) (by positivity))
  · obtain ⟨w, hw⟩ := h5 x m.2
    exact ⟨(m.1, w), Prod.ext rfl hw⟩
  · exact Prod.ext (sub_eq_zero.1 (congrArg Prod.fst h)) (h6 x _ _ hq hq' (congrArg Prod.snd h))

/-- The length of a vector along a map is continuous. -/
theorem continuousOn_metricForm_along {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    {o : Manifold.Orientation (𝓡 3) M} (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → M} {w : X → ℝ × Space} {U : Set X}
    (hU : IsOpen U) (hw1 : ContinuousOn (fun q => (w q).1) U)
    (hw2 : ContMDiffOn 𝓘(ℝ, X) (𝓡 3).tangent ∞
      (fun q => (⟨f q, (w q).2⟩ : TangentBundle (𝓡 3) M)) U) :
    ContinuousOn (fun q => metricForm α J (f q) (w q) (w q)) U := by
  intro q hq
  have h1 := hw2.contMDiffAt (hU.mem_nhds hq)
  have hf : ContMDiffAt 𝓘(ℝ, X) (𝓡 3) ∞ f q := (Bundle.contMDiffAt_totalSpace.1 h1).1
  have h3 := IsSmoothEndomorphism.contMDiffAt_along hJ.1 h1
  have h4 : ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, ℝ) ∞ (fun q => α (f q) (fun _ => (w q).2)) q :=
    hα.1.contMDiffAt_along hf fun _ => h1
  have h5 : ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, ℝ) ∞ (fun q =>
      Manifold.extDeriv (𝓡 3) α (f q) ![(w q).2, J (f q) (w q).2]) q :=
    hα.1.extDeriv.contMDiffAt_along hf fun i => by
      fin_cases i
      exacts [h1, h3]
  have h6 := hw1.continuousAt (hU.mem_nhds hq)
  refine ContinuousAt.continuousWithinAt (((h6.mul h6).add ((h4.continuousAt.mul
    h4.continuousAt).add h5.continuousAt)).congr (Eventually.of_forall fun q => ?_))
  refine Eq.symm ((metricForm_apply _ _ _).trans ?_)
  rw [contactCovector_apply]
  rfl

/-- **The metric of the symplectisation** and that of the Euclidean space are equivalent on a closed
manifold. -/
theorem exists_metricLength_le [CompactSpace M] [T2Space M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    {o : Manifold.Orientation (𝓡 3) M} (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι) (hι1 : Function.Injective ι)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x w, metricLength α J x w ≤ C * ‖ambientVector ι x w‖ ∧
      ‖ambientVector ι x w‖ ≤ C * metricLength α J x w := by
  obtain hM | hM := isEmpty_or_nonempty M
  · exact ⟨1, one_pos, hM.elim⟩
  obtain ⟨U, r, r', hU, -, hιU, hrι, hr'ι, hR, hRP, hF⟩ := exists_retraction hι hι1 hι2
  let W : Set (EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin N)) := U ×ˢ univ
  have hW : IsOpen W := hU.prod isOpen_univ
  let w (q : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin N)) : ℝ × Space :=
    (q.2.1, r' q.1 q.2.2)
  let g (q : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin N)) : ℝ :=
    metricForm α J (r q.1) (w q) (w q) + ‖q.2.2 - fderiv ℝ (fun y => ι (r y)) q.1 q.2.2‖ ^ 2
  have hg : ContinuousOn g W := by
    refine (continuousOn_metricForm_along hα hJ hW
      (continuous_fst.comp continuous_snd).continuousOn ?_).add
      (((by fun_prop : ContinuousOn (fun q : EuclideanSpace ℝ (Fin N) × ℝ ×
        EuclideanSpace ℝ (Fin N) => q.2.2) W).sub (((hR.continuousOn_fderiv_of_isOpen hU
          (by simp)).comp continuousOn_fst fun q hq => hq.1).clm_apply (by fun_prop))).norm.pow 2)
    exact hF.comp (f := fun q : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin N) =>
      (q.1, q.2.2)) (ContDiff.contMDiff (by fun_prop)).contMDiffOn fun q hq => ⟨hq.1, trivial⟩
  have hK : IsCompact (range ι ×ˢ sphere (0 : ℝ × EuclideanSpace ℝ (Fin N)) 1) :=
    (isCompact_range hι.continuous).prod (isCompact_sphere _ _)
  have hKW : range ι ×ˢ sphere (0 : ℝ × EuclideanSpace ℝ (Fin N)) 1 ⊆ W := by
    rintro ⟨_, m⟩ ⟨⟨x, rfl⟩, -⟩
    exact ⟨hιU x, trivial⟩
  obtain ⟨c, hc, h1⟩ := hK.exists_forall_le' (hg.mono hKW) (a := 0) (by
    rintro ⟨_, m⟩ ⟨⟨x, rfl⟩, hm⟩
    have h2 : 0 ≤ metricForm α J (r (ι x)) (w (ι x, m)) (w (ι x, m)) := by
      obtain h2 | h2 := eq_or_ne (w (ι x, m)) 0
      · rw [h2, map_zero]
      · exact (metricForm_self_pos hα hJ _ h2).le
    obtain h3 | h3 := eq_or_ne (m.2 - fderiv ℝ (fun y => ι (r y)) (ι x) m.2) 0
    · refine add_pos_of_pos_of_nonneg (metricForm_self_pos hα hJ _ fun h4 => ?_) (by positivity)
      rw [(hRP x).fderiv, sub_eq_zero] at h3
      have h5 : m.2 = 0 := h3.trans ((congrArg (ambientDeriv ι x)
        (congrArg Prod.snd h4)).trans (map_zero _))
      have h6 : m.1 = 0 := congrArg Prod.fst h4
      have h7 : m = 0 := Prod.ext h6 h5
      simp [h7] at hm
    · exact add_pos_of_nonneg_of_pos h2 (by positivity))
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn (hg.mono hKW)).bddAbove
  have key (x : M) (e : ℝ × Space) (he : e ≠ 0) :
      c * ‖ambientVector ι x e‖ ^ 2 ≤ metricForm α J x e e ∧
        metricForm α J x e e ≤ C * ‖ambientVector ι x e‖ ^ 2 := by
    set m := ambientVector ι x e
    have hm : m ≠ 0 := fun h => by
      have h2 : e.1 = 0 := congrArg Prod.fst h
      have h3 : ambientDeriv ι x e.2 = 0 := congrArg Prod.snd h
      exact he (Prod.ext h2 (hι2 x (h3.trans (map_zero _).symm)))
    have h2 : (ι x, ‖m‖⁻¹ • m) ∈ range ι ×ˢ sphere (0 : ℝ × EuclideanSpace ℝ (Fin N)) 1 :=
      ⟨⟨x, rfl⟩, by simp [norm_smul, hm]⟩
    have h3 : g (ι x, ‖m‖⁻¹ • m) = ‖m‖⁻¹ ^ 2 * metricForm α J x e e := by
      have h4 : w (ι x, ‖m‖⁻¹ • m) = ‖m‖⁻¹ • e := Prod.ext rfl
        ((map_smul (r' (ι x)) _ _).trans (congrArg _ (hr'ι x e.2)))
      have h5 : (‖m‖⁻¹ • m).2 - fderiv ℝ (fun y => ι (r y)) (ι x) (‖m‖⁻¹ • m).2 = 0 := by
        rw [(hRP x).fderiv, sub_eq_zero]
        exact (map_smul (ambientDeriv ι x) _ _).symm.trans (congrArg (ambientDeriv ι x)
          (congrArg Prod.snd h4).symm)
      simp only [g, h4, h5, hrι, map_smul, norm_zero]
      rw [metricForm_comm hα hJ, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have h4 := h1 _ h2
    have h5 := hC ⟨_, h2, rfl⟩
    have h6 : 0 < ‖m‖ := norm_pos_iff.2 hm
    rw [h3, inv_pow, inv_mul_eq_div] at h4 h5
    exact ⟨(le_div_iff₀ (by positivity)).1 h4, (div_le_iff₀ (by positivity)).1 h5⟩
  refine ⟨max (√C) (√c)⁻¹, by positivity, fun x e => ?_⟩
  obtain rfl | he := eq_or_ne e 0
  · simp [metricLength]
  obtain ⟨h2, h3⟩ := key x e he
  constructor
  · calc metricLength α J x e ≤ √(C * ‖ambientVector ι x e‖ ^ 2) := Real.sqrt_le_sqrt h3
      _ = √C * ‖ambientVector ι x e‖ := by
        rw [Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (norm_nonneg _)]
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have h4 : √c * ‖ambientVector ι x e‖ ≤ metricLength α J x e := by
      rw [← Real.sqrt_sq (norm_nonneg (ambientVector ι x e)), ← Real.sqrt_mul hc.le]
      exact Real.sqrt_le_sqrt h2
    calc ‖ambientVector ι x e‖ ≤ (√c)⁻¹ * metricLength α J x e := by
          rwa [← div_eq_inv_mul, le_div_iff₀' (Real.sqrt_pos.2 hc)]
      _ ≤ _ := by gcongr; exacts [Real.sqrt_nonneg _, le_max_right _ _]

end FarFloer.Taubes
