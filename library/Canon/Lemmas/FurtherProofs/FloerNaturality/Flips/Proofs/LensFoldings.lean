/-
The surface of the side of a lens is a double of the surface of the body.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.DoubleFaces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.DoubleMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensCurves
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensHeights
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.SideOrientations

/-!
# The surface of a lens as a double

The flow of a lens carries the surface of a body, off a disc at the basepoint, to the two halves of
the surface around the lens: one half stays where it is, the other one is pushed by the fold. So a
collapse of the lens folds the surface around it, and this surface is a double.

## Main results

* `FurtherProofs.FloerNaturality.SideReading.Lens.IsCollapse.exists_isDouble`: the double.
-/

noncomputable section

open CategoryTheory Set Function Metric Topology Canon FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

namespace IsFold

variable {a : ℝ → ℝ} (ha : IsFold a)
include ha

/-- The maximum of a fold. -/
theorem apply_le_apply_one (s : ℝ) : a s ≤ a 1 := by
  rcases le_total s 1 with h | h
  · exact ha.strictMonoOn.monotoneOn h self_mem_Iic h
  · exact ha.strictAntiOn.antitoneOn self_mem_Ici h h

/-- The maximum is taken once. -/
theorem eq_one_of_apply_eq {s : ℝ} (h : a s = a 1) : s = 1 := by
  rcases le_total s 1 with h1 | h1
  · exact ha.strictMonoOn.injOn h1 self_mem_Iic h
  · exact ha.strictAntiOn.injOn h1 self_mem_Ici h

/-- A fold takes all smaller values before the maximum. -/
theorem exists_apply_eq {k : ℝ} (hk : k ≤ a 1) : ∃ s ≤ 1, a s = k := by
  have h1 := ha.apply_of_le (min k (1 / 2)) (min_le_right _ _)
  obtain ⟨s, hs, h⟩ := intermediate_value_Icc (f := a) (a := min k (1 / 2)) (b := 1)
    (min_le_iff.2 (.inr (by norm_num))) ha.contDiff.continuous.continuousOn
    ⟨h1.trans_le (min_le_left _ _), hk⟩
  exact ⟨s, hs.2, h⟩

end IsFold

namespace IsRoundHole

variable {F : BasedSurface} {e : F → ℝ} {d : EuclideanSpace ℝ (Fin 2) → F} {c : ℝ}
  (h : IsRoundHole e d c)
include h

/-- The levels in a round hole. -/
theorem exists_radius {b : ℝ} (hb : b ∈ Ioc (c - 5 / 4) c) : ∃ r ∈ Ioc (0 : ℝ) 1,
    r ^ 2 = 1 - 4 / 5 * (c - b) ∧ (∀ x, e x ≤ b ↔ x ∈ d '' closedBall 0 r) ∧
      ∀ x, e x < b ↔ x ∈ d '' ball 0 r := by
  have h0 : 0 < 1 - 4 / 5 * (c - b) := by linarith [hb.1]
  have h1 : √(1 - 4 / 5 * (c - b)) ≤ 1 := Real.sqrt_le_one.2 (by linarith [hb.2])
  have h2 := Real.sq_sqrt h0.le
  set r := √(1 - 4 / 5 * (c - b))
  have hr : 0 < r := Real.sqrt_pos.2 h0
  refine ⟨r, ⟨hr, h1⟩, h2, fun x => ⟨fun hx => ?_, ?_⟩, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨y, hy, rfl⟩ := (h.le_iff x).1 (hx.trans hb.2)
    rw [h.apply_eq y hy] at hx
    exact ⟨y, mem_closedBall_zero_iff.2
      ((pow_le_pow_iff_left₀ (norm_nonneg y) hr.le two_ne_zero).1 (by linarith)), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [h.apply_eq y (closedBall_subset_closedBall h1 hy)]
    nlinarith [mem_closedBall_zero_iff.1 hy, norm_nonneg y]
  · obtain ⟨y, hy, rfl⟩ := (h.le_iff x).1 (hx.le.trans hb.2)
    rw [h.apply_eq y hy] at hx
    exact ⟨y, mem_ball_zero_iff.2
      ((pow_lt_pow_iff_left₀ (norm_nonneg y) hr.le two_ne_zero).1 (by linarith)), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [h.apply_eq y (ball_subset_closedBall (ball_subset_ball h1 hy))]
    nlinarith [mem_ball_zero_iff.1 hy, norm_nonneg y]

end IsRoundHole

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {V : BasedSide X} {R : SideReading S T}

namespace SideReading.Lens

variable {L : R.Lens V} {p q : C(R.surface L.side, R.surface V)}

/-- The points of the double over a point of the surface. -/
theorem exists_incl_side_eq (L : R.Lens V) {x : R.surface V} {t : ℝ}
    (h : L.fold (t - L.height x) + L.height x = 0) :
    ∃ y, R.incl L.side y = L.flow t (R.incl V x) :=
  L.range_incl_side.ge ⟨x, t, Ioo_subset_Icc_self (L.mem_Ioo_of_nonneg h.ge), h, rfl⟩

namespace IsCollapse

variable (h : L.IsCollapse p q)
include h

/-- The double in the coordinates of the collar. -/
theorem incl_eq (y : R.surface L.side) :
    R.incl L.side y = L.flow (L.time (R.incl L.side y)) (R.incl V (q y)) := by
  obtain ⟨t, ht, hy⟩ := h.exists_flow_eq y
  rw [hy, L.time_flow (Icc_subset_Icc (by norm_num) (by norm_num) ht)]

/-- The equation of the double. -/
theorem fold_eq (y : R.surface L.side) :
    L.fold (L.time (R.incl L.side y) - L.height (q y)) + L.height (q y) = 0 := by
  obtain ⟨x, t, -, h0, hx⟩ := L.range_incl_side.le (mem_range_self y)
  obtain ⟨rfl, rfl⟩ := L.eq_of_flow_eq (hx.trans (h.incl_eq y))
  exact h0

/-- A point of the double over a given point at a given time. -/
theorem eq_of_incl_eq {y : R.surface L.side} {x : R.surface V} {t : ℝ}
    (hy : R.incl L.side y = L.flow t (R.incl V x)) : L.time (R.incl L.side y) = t ∧ q y = x :=
  L.eq_of_flow_eq ((h.incl_eq y).symm.trans hy)

/-- The projection is smooth. -/
theorem contMDiff : ContMDiff (𝓡 2) (𝓡 2) ∞ q := by
  have hV : ∀ y, L.flow (-L.time (R.incl L.side y)) (R.incl L.side y) = R.incl V (q y) := fun y =>
    (congrArg (L.flow _) (h.incl_eq y)).trans (L.isCollared.isFlowOf.neg_apply _ _)
  obtain ⟨b, hb, hbi⟩ := R.exists_contMDiff_lift V
    (L.contMDiff_back.comp (R.isSmoothEmbedding L.side).contMDiff) fun y =>
      (R.range_incl V).le ⟨q y, (hV y).symm⟩
  rwa [show ⇑q = b from funext fun y => (R.isSmoothEmbedding V).isEmbedding.injective
    ((hV y).symm.trans (hbi y).symm)]

/-- Off the edge of the lens the projection is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt {y : R.surface L.side}
    (hy : L.time (R.incl L.side y) - L.height (q y) ≠ 1) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ q y := by
  have hq := h.contMDiff
  have hi := R.isSmoothEmbedding L.side
  have h1 := (hq.mdifferentiable (by simp) y).hasMFDerivAt
  have h2 := ((L.contMDiff_time.comp hi.contMDiff).mdifferentiable (by simp) y).hasMFDerivAt
  have h3 := (L.isLensHeight.isMorseFunction.1.mdifferentiable (by simp) (q y)).hasMFDerivAt.comp
    y h1
  have h4 := hasMFDerivAt_unique ((((L.isFold.contDiff.differentiable (by simp)
    _).hasDerivAt.hasFDerivAt.hasMFDerivAt.comp y (h2.sub h3)).add h3).congr_of_eventuallyEq
      (.of_forall fun z => (h.fold_eq z).symm)) (hasMFDerivAt_const (0 : ℝ) y)
  have h5 := hasMFDerivAt_unique (((L.isCollared.isFlowOf.contMDiff.mdifferentiable (by simp)
    (L.time (R.incl L.side y), R.incl V (q y))).hasMFDerivAt.comp y (h2.prodMk
      (((R.isSmoothEmbedding V).contMDiff.mdifferentiable (by simp) _).hasMFDerivAt.comp y
        h1))).congr_of_eventuallyEq (.of_forall h.incl_eq))
    (hi.contMDiff.mdifferentiable (by simp) y).hasMFDerivAt
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) q y
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (L.time ∘ R.incl L.side) y
  let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ) L.height (q y)
  let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 2) (𝓡 3) (R.incl V) (q y)
  let W : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun z => L.flow z.1 z.2)
      (L.time (R.incl L.side y), R.incl V (q y))
  have hA : Function.Injective A := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h6 : (B v - H (A v)) • deriv L.fold (L.time (R.incl L.side y) - L.height (q y)) +
      H (A v) = 0 := DFunLike.congr_fun h4 v
    have h7 : W (B v, J (A v)) = mfderiv (𝓡 2) (𝓡 3) (R.incl L.side) y v := DFunLike.congr_fun h5 v
    rw [hv, map_zero, sub_zero, add_zero] at h6
    rw [hv, map_zero, (smul_eq_zero.1 h6).resolve_right fun h8 =>
      hy (L.isFold.eq_one_of_deriv_eq_zero h8)] at h7
    exact hi.isImmersion.injective_mfderiv (by simp) y
      (h7.symm.trans ((map_zero W).trans (map_zero _).symm))
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall hq)
    ⟨hA, LinearMap.surjective_of_injective (f := A.toLinearMap) hA⟩

end IsCollapse

/-- Near the basepoint the boundaries of the side and of the complement of the lens have the same
orientation. -/
theorem preservesOrientationAt (L : R.Lens V) {g : R.surface V → R.surface L.side}
    (hg : ∀ᶠ x in 𝓝 (R.surface V).point, R.incl L.side (g x) = R.incl V x) :
    PreservesOrientationAt (R.surface V).surface.orientation (R.surface L.side).surface.orientation
      g (R.surface V).point := by
  obtain ⟨a, ha⟩ := L.exists_isCore
  obtain ⟨f, Z, hf, hfs, hfa⟩ := L.exists_isOrdered_side
  obtain ⟨φ, hφ⟩ := exists_isCompositeOff_of_germ S L.isCollared.isOrdered hf ha.isSplitting
    ha.apply_basepoint (by rw [← R.incl_point V, L.time_incl]) (fun x hx h => ha.time_neg x h hx)
    (fun x => ha.eventuallyEq hfa) L.carrier_eq hfs
  exact SideReading.preservesOrientationAt_of_isCompositeOff hφ ha.apply_basepoint.le hg

namespace IsCollapse

variable (h : L.IsCollapse p q)
include h

/-- The projection folds the double along the edge of the lens. -/
theorem isFolding {d : EuclideanSpace ℝ (Fin 2) → R.surface V} {r : ℝ}
    (hd : Function.Injective d)
    (hle : ∀ x, L.height x ≤ -L.fold 1 ↔ x ∈ d '' closedBall 0 r)
    (hlt : ∀ x, L.height x < -L.fold 1 ↔ x ∈ d '' ball 0 r) :
    IsFolding q ((fun y => L.time (R.incl L.side y) - L.height (q y)) ⁻¹' Ici 1)
      ((fun y => L.time (R.incl L.side y) - L.height (q y)) ⁻¹' Iic 1) d r := by
  have hk : Continuous fun y => L.time (R.incl L.side y) - L.height (q y) :=
    (L.contMDiff_time.continuous.comp (R.incl L.side).continuous).sub
      (L.isLensHeight.isMorseFunction.1.continuous.comp q.continuous)
  have h1 : ∀ y, L.time (R.incl L.side y) - L.height (q y) = 1 ↔ q y ∈ d '' sphere 0 r :=
    fun y => by
      have h2 := h.fold_eq y
      rw [← closedBall_sdiff_ball, image_sdiff hd, mem_sdiff, ← hle, ← hlt, not_lt,
        ← le_antisymm_iff]
      exact ⟨fun h3 => by rw [h3] at h2; linarith, fun h3 =>
        L.isFold.eq_one_of_apply_eq (by linarith)⟩
  have hinj : ∀ {s}, InjOn L.fold s →
      InjOn q ((fun y => L.time (R.incl L.side y) - L.height (q y)) ⁻¹' s) :=
    fun hs y hy y' hy' hq => (R.isSmoothEmbedding L.side).isEmbedding.injective (by
      have h2 := hs hy hy' (by rw [eq_neg_of_add_eq_zero_left (h.fold_eq y),
        eq_neg_of_add_eq_zero_left (h.fold_eq y'), hq])
      beta_reduce at h2
      rw [hq, sub_left_inj] at h2
      rw [h.incl_eq y, h.incl_eq y', hq, h2])
  have himg : ∀ {s}, (∀ t ≤ 1, ∃ t' ∈ s, L.fold t' = L.fold t) →
      q '' ((fun y => L.time (R.incl L.side y) - L.height (q y)) ⁻¹' s) = (d '' ball 0 r)ᶜ := by
    refine fun hs => Subset.antisymm (image_subset_iff.2 fun y _ => ?_) fun x hx => ?_
    · rw [mem_preimage, mem_compl_iff, ← hlt, not_lt]
      linarith [h.fold_eq y,
        L.isFold.apply_le_apply_one (L.time (R.incl L.side y) - L.height (q y))]
    · rw [mem_compl_iff, ← hlt, not_lt] at hx
      obtain ⟨t, ht, h2⟩ := L.isFold.exists_apply_eq (k := -L.height x) (by linarith)
      obtain ⟨t', ht', h3⟩ := hs t ht
      obtain ⟨y, hy⟩ := L.exists_incl_side_eq (x := x) (t := t' + L.height x)
        (by rw [add_sub_cancel_right, h3, h2, neg_add_cancel])
      obtain ⟨h4, rfl⟩ := h.eq_of_incl_eq hy
      exact ⟨y, by rwa [mem_preimage, h4, add_sub_cancel_right], rfl⟩
  refine ⟨q.continuous, isClosed_Ici.preimage hk, isClosed_Iic.preimage hk, ?_, ?_,
    hinj L.isFold.strictAntiOn.injOn, hinj L.isFold.strictMonoOn.injOn,
    himg fun t ht => ⟨2 - t, ?_, L.isFold.apply_two_sub t⟩, himg fun t ht => ⟨t, ht, rfl⟩,
    fun y hy => h.isLocalDiffeomorphAt fun h' => hy ((h1 y).1 h')⟩
  · rw [← preimage_union, union_comm, Iic_union_Ici, preimage_univ]
  · ext y
    rw [← preimage_inter, Ici_inter_Iic, Icc_self, mem_preimage, mem_singleton_iff, h1,
      mem_preimage]
  · rw [mem_Ici]
    linarith

/-- **The double over a lens** with a round hole. -/
theorem exists_isDouble {d : EuclideanSpace ℝ (Fin 2) → R.surface V} {c : ℝ}
    (hd : IsRoundHole L.height d c) : ∃ A B r s u v, IsDouble p q A B d r s u v ∧ s ≤ 1 ∧
      (∀ x, -1 / 2 ≤ L.height x →
        R.incl L.side (u x) = L.flow (2 + 2 * L.height x) (R.incl V x)) ∧
      ∀ x, -1 / 2 ≤ L.height x → R.incl L.side (v x) = R.incl V x := by
  have hc := hd.mem_Ioo
  have hf := L.isFold.half_lt_apply (s := 1) (by norm_num)
  have hf' := L.isFold.apply_one_le
  obtain ⟨r, hr, hr2, hrle, hrlt⟩ := hd.exists_radius (b := -L.fold 1) ⟨by linarith [hc.2],
    by linarith [hc.1]⟩
  obtain ⟨s, hs, hs2, hsle, hslt⟩ := hd.exists_radius (b := -1 / 2) ⟨by linarith [hc.2],
    by linarith [hc.1]⟩
  have hF := h.isFolding hd.injective hrle hrlt
  have hdc := hd.isLocalDiffeomorph.isLocalHomeomorph.continuous
  obtain ⟨u, hu⟩ := hF.exists_isHalf hdc
  obtain ⟨v, hv⟩ := hF.symm.exists_isHalf hdc
  have hout : ∀ x, -1 / 2 ≤ L.height x → x ∉ d '' ball 0 r := fun x hx => by
    rw [← hrlt, not_lt]
    linarith
  have hu1 : ∀ x, -1 / 2 ≤ L.height x →
      R.incl L.side (u x) = L.flow (2 + 2 * L.height x) (R.incl V x) := fun x hx => by
    have h1 := hu.image_eq.le ⟨x, hout x hx, rfl⟩
    have h2 := h.incl_eq (u x)
    rw [mem_preimage, mem_Ici] at h1
    rw [hu.apply_eq x (hout x hx)] at h1 h2
    rcases L.eq_zero_or_eq hx h2 with h3 | h3
    · linarith
    · rwa [h3] at h2
  have hv1 : ∀ x, -1 / 2 ≤ L.height x → R.incl L.side (v x) = R.incl V x := fun x hx => by
    have h1 := hv.image_eq.le ⟨x, hout x hx, rfl⟩
    have h2 := h.incl_eq (v x)
    rw [mem_preimage, mem_Iic] at h1
    rw [hv.apply_eq x (hout x hx)] at h1 h2
    rcases L.eq_zero_or_eq hx h2 with h3 | h3
    · rwa [h3, L.isCollared.isFlowOf.map_zero] at h2
    · linarith
  have hs1 : ∀ x ∉ d '' ball 0 s, -1 / 2 ≤ L.height x := fun x hx =>
    not_lt.1 fun h => hx ((hslt x).1 h)
  have h0 := L.isLensHeight.apply_point
  have hrs : r < s := (pow_lt_pow_iff_left₀ hr.1.le hs.1.le two_ne_zero).1 (by linarith)
  refine ⟨_, _, r, s, u, v, ⟨hF, hd.isLocalDiffeomorph, hd.injective, hr.1, hrs, hu, hv, ?_, ?_,
    L.preservesOrientationAt ?_, fun x hx => ?_, L.centre, fun x hx => ?_⟩, hs.2, hu1, hv1⟩
  · rw [← hsle, h0]
    norm_num
  · refine (R.isSmoothEmbedding L.side).isEmbedding.injective ?_
    rw [hv1 _ (by rw [h0]; norm_num), R.incl_point, R.incl_point]
  · filter_upwards [L.isLensHeight.isMorseFunction.1.continuous.continuousAt.eventually
      (lt_mem_nhds (a := -1 / 2) (by rw [h0]; norm_num))] with x hx
    exact hv1 x (le_of_lt hx)
  · have h1 := hv.apply_eq x (hout x (hs1 x hx))
    rw [h.lower _ (by rw [h1]; exact hs1 x hx) (by rw [h1]; exact hv1 x (hs1 x hx)), h1]
  · have h1 := hu.apply_eq x (hout x (hs1 x hx))
    refine h.upper _ (by rw [h1]; exact hs1 x hx) fun h2 => ?_
    rw [h1] at h2
    linarith [(L.eq_of_flow_eq ((hu1 x (hs1 x hx)).symm.trans (h2.trans
      (L.isCollared.isFlowOf.map_zero _).symm))).1, hs1 x hx]

end IsCollapse

end SideReading.Lens

end FurtherProofs.FloerNaturality
