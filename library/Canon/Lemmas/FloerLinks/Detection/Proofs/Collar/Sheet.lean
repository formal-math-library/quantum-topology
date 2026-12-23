/-
The sheet parallel to one part of the edge of a piece.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Profile
import Canon.Lemmas.FloerLinks.Detection.Proofs.Rounding.Cuts

/-!
# The parallel sheet

Near its edge the height and the suture function of a piece have independent differentials along
the band and the height is regular.  For a small scale `η` the graph of the ledge over the part of
sign `a` of the edge is then a sheet: it lies at height `η / 2` over that part and meets the edge
inside the other part, parallel to the sutures.

## Main definitions

* `FloerLinks.Detection.Collar.IsNarrow`
* `FloerLinks.Detection.Collar.dist`, `collarSheet`

## Main results

* `FloerLinks.Detection.Collar.exists_isNarrow`
* `FloerLinks.Detection.Collar.IsNarrow.isSheet`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured
open scoped Manifold ContDiff

namespace FloerLinks.Detection.Collar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  (P : Piece N) (a η : ℝ)

/-- The part function: its sign is that of the suture function times `a`. -/
def part (x : N) : ℝ := a * P.sign x

/-- The signed distance to the parallel sheet in units of `η`. -/
def dist (x : N) : ℝ := P.height x / η - ledge (part P a x)

/-- The map of the parallel sheet. -/
def collarSheet (x : N) : ℂ := turn a (dist P a η x)

/-- Up to the height `δ` the height is regular and along the band independent of the suture
function. -/
structure IsNarrow (δ : ℝ) : Prop where
  /-- The height is positive. -/
  pos : 0 < δ
  /-- The height is regular. -/
  regular : ∀ x, |P.height x| ≤ δ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x ≠ 0
  /-- Along the band it is independent of the suture function. -/
  band : ∀ x, |P.height x| ≤ δ → |P.sign x| ≤ 1 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, P.sign y)) x)

variable {P a η}

/-- The part function is smooth. -/
theorem contMDiff_part : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (part P a) :=
  contMDiff_const.mul P.contMDiff_sign

/-- The distance to the parallel sheet is smooth. -/
theorem contMDiff_dist : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (dist P a η) :=
  (P.isCompactSide.contMDiff.div_const η).sub (contDiff_ledge.contMDiff.comp contMDiff_part)

/-- The map of the parallel sheet is smooth. -/
theorem contMDiff_collarSheet : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (collarSheet P a η) :=
  contDiff_turn.contMDiff.comp contMDiff_dist

/-- The cut gauge of the parallel sheet is the gauge of the distance to it. -/
theorem cutGauge_collarSheet (ha : a ^ 2 = 1) (x : N) :
    Piece.cutGauge (collarSheet P a η) x = gauge (dist P a η x) :=
  normSq_turn_sub_one ha _

/-- The cut sign of the parallel sheet in terms of the distance to it and the part function. -/
theorem cutSign_collarSheet (ha : a ^ 2 = 1) (x : N) :
    P.cutSign (collarSheet P a η) x =
      a * (gauge (dist P a η x) * part P a x + P.height x * lift (dist P a η x)) := by
  rw [Piece.cutSign, cutGauge_collarSheet ha, collarSheet, turn_im, part]
  linear_combination (-(gauge (dist P a η x) * P.sign x)) * ha

/-- The differential of a function of two functions. -/
theorem mvfderiv_planar {F : ℝ × ℝ → ℝ} {F' : ℝ × ℝ →L[ℝ] ℝ} {f g : N → ℝ} {x : N}
    (hF : HasFDerivAt F F' (f x, g x)) (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x) (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y => F (f y, g y)) x v =
      F' (mvfderiv (𝓡 3) f x v, mvfderiv (𝓡 3) g x v) := by
  have h : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x
      ((mvfderiv (𝓡 3) f x).prod (mvfderiv (𝓡 3) g x)) :=
    ⟨hf.continuousAt.prodMk hg.continuousAt, hf.hasMFDerivAt.2.prodMk hg.hasMFDerivAt.2⟩
  exact congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v)
    (HasMFDerivAt.comp x hF.hasMFDerivAt h).mfderiv

variable [IsManifold (𝓡 3) ∞ N] [CompactSpace N]

variable (P) in
/-- Some height is narrow. -/
theorem exists_isNarrow : ∃ δ, IsNarrow P δ := by
  set G : Set N := {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x ≠ 0 ∧ (|P.sign x| ≤ 1 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, P.sign y)) x))}
  have hG : ∀ x, P.height x = 0 → x ∈ interior G := fun x hx => by
    refine mem_interior_iff_mem_nhds.2 (Filter.inter_mem
      (Canon.eventually_mfderiv_ne_zero P.isCompactSide.contMDiff
        (P.isCompactSide.regular x hx)) ?_)
    rcases le_or_gt |P.sign x| 1 with h | h
    · exact (eventually_surjective_mfderiv_prod P.isCompactSide.contMDiff P.contMDiff_sign
        (P.transverse x hx h)).mono fun y hy _ => hy
    · exact (P.contMDiff_sign.continuous.abs.continuousAt.eventually (lt_mem_nhds h)).mono
        fun y hy hy' => absurd hy' (not_le.2 hy)
  have hB : IsCompact (interior G)ᶜ := isOpen_interior.isClosed_compl.isCompact
  rcases eq_empty_or_nonempty (interior G)ᶜ with h0 | hne
  · have := compl_empty_iff.1 h0
    exact ⟨1, one_pos, fun x _ => (interior_subset (this ▸ mem_univ x : x ∈ interior G)).1,
      fun x _ => (interior_subset (this ▸ mem_univ x : x ∈ interior G)).2⟩
  · obtain ⟨z, hz, hmin⟩ := hB.exists_isMinOn hne P.continuous_height.abs.continuousOn
    have hz0 : 0 < |P.height z| := abs_pos.2 fun h => hz (hG z h)
    have hmem : ∀ x, |P.height x| ≤ |P.height z| / 2 → x ∈ G := fun x hx => by
      by_contra h
      have h2 : |P.height z| ≤ |P.height x| := hmin fun hi => h (interior_subset hi)
      linarith
    exact ⟨_, half_pos hz0, fun x hx => (hmem x hx).1, fun x hx => (hmem x hx).2⟩

variable {δ : ℝ}

omit [IsManifold (𝓡 3) ∞ N] [CompactSpace N] in
/-- Along the band both differentials take any values. -/
theorem IsNarrow.exists_vector (h : IsNarrow P δ) (ha : a ^ 2 = 1) {x : N}
    (hx : |P.height x| ≤ δ) (hs : |part P a x| ≤ 1) (A B : ℝ) :
    ∃ v, mvfderiv (𝓡 3) P.height x v = A ∧ mvfderiv (𝓡 3) (part P a) x v = B := by
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := fun hf => (hf x).mdifferentiableAt (by simp)
  have hs' : |P.sign x| ≤ 1 := by
    rwa [part, abs_mul, show |a| = 1 by rcases sq_eq_one_iff.1 ha with rfl | rfl <;> simp,
      one_mul] at hs
  obtain ⟨v, h1, h2⟩ := (Canon.surjective_mfderiv_pair_iff (hd P.isCompactSide.contMDiff)
    (hd P.contMDiff_sign)).1 (h.band x hx hs') A (a * B)
  refine ⟨v, h1, ?_⟩
  have : mvfderiv (𝓡 3) (part P a) x v = a * mvfderiv (𝓡 3) P.sign x v :=
    mvfderiv_planar (F := fun p => a * p.2) (f := P.height)
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (P.height x, P.sign x))).const_mul a)
      (hd P.isCompactSide.contMDiff) (hd P.contMDiff_sign) v
  rw [this, h2, ← mul_assoc, ← sq, ha, one_mul]

omit [IsManifold (𝓡 3) ∞ N] [CompactSpace N] in
/-- Near the edge some direction raises the height and keeps the ledge. -/
theorem IsNarrow.exists_raise (h : IsNarrow P δ) (ha : a ^ 2 = 1) {x : N}
    (hx : |P.height x| ≤ δ) : ∃ v, mvfderiv (𝓡 3) P.height x v = 1 ∧
      deriv ledge (part P a x) * mvfderiv (𝓡 3) (part P a) x v = 0 := by
  rcases le_or_gt |part P a x| 1 with hs | hs
  · obtain ⟨v, hv, hv'⟩ := h.exists_vector ha hx hs 1 0
    exact ⟨v, hv, by rw [hv', mul_zero]⟩
  · let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡 3) P.height x
    obtain ⟨w, hw⟩ : ∃ w, D w ≠ 0 := by
      by_contra! hall
      exact h.regular x hx (ContinuousLinearMap.ext fun w => hall w)
    refine ⟨(D w)⁻¹ • w, ?_, by rw [deriv_ledge_of_one_le_abs hs.le, zero_mul]⟩
    show D ((D w)⁻¹ • w) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]

omit [IsManifold (𝓡 3) ∞ N] [CompactSpace N] in
/-- The differential of a function of the height and the distance to the sheet. -/
theorem mvfderiv_height_dist {F : ℝ × ℝ → ℝ} {F' : ℝ × ℝ →L[ℝ] ℝ} {x : N}
    (hF : HasFDerivAt F F' (P.height x, dist P a η x)) (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y => F (P.height y, dist P a η y)) x v =
      F' (mvfderiv (𝓡 3) P.height x v, mvfderiv (𝓡 3) P.height x v / η -
        deriv ledge (part P a x) * mvfderiv (𝓡 3) (part P a) x v) := by
  have hh := (P.isCompactSide.contMDiff x).mdifferentiableAt (by simp)
  have hd := (contMDiff_dist (P := P) (a := a) (η := η) x).mdifferentiableAt (by simp)
  rw [mvfderiv_planar hF hh hd]
  congr 2
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 / η - ledge p.2)
      (η⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ -
        deriv ledge (part P a x) • ContinuousLinearMap.snd ℝ ℝ ℝ) (P.height x, part P a x) := by
    refine HasFDerivAt.sub ?_ ?_
    · simpa [div_eq_mul_inv, mul_comm] using
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (P.height x, part P a x))).const_mul η⁻¹
    · exact HasDerivAt.comp_hasFDerivAt (h₂ := ledge) _
        (contDiff_ledge.differentiable (by simp) _).hasDerivAt hasFDerivAt_snd
  refine (mvfderiv_planar h1 hh ((contMDiff_part x).mdifferentiableAt (by simp)) v).trans ?_
  simp [div_eq_inv_mul]

omit [IsManifold (𝓡 3) ∞ N] [CompactSpace N] in
/-- The parallel sheet of small scale is a sheet. -/
theorem IsNarrow.isSheet (h : IsNarrow P δ) (ha : a ^ 2 = 1) (hη : 0 < η) (hηδ : η ≤ δ)
    (hf : P.filled = ∅) : P.IsSheet (collarSheet P a η) := by
  have ha0 : a ≠ 0 := fun h => by norm_num [h] at ha
  have hzero : ∀ x, collarSheet P a η x = 1 → dist P a η x = 0 := fun x hx =>
    (turn_eq_one_iff ha).1 hx
  have hsmall : ∀ x, dist P a η x = 0 → |P.height x| ≤ δ := fun x hx => by
    rw [show P.height x = η * ledge (part P a x) by
      rw [dist, sub_eq_zero, div_eq_iff hη.ne'] at hx
      linarith, abs_mul, abs_of_pos hη]
    nlinarith [abs_ledge_le (part P a x), abs_nonneg (ledge (part P a x))]
  have him : ∀ x v, dist P a η x = 0 →
      mvfderiv (𝓡 3) (fun y => (collarSheet P a η y).im) x v =
        -(a * 4) * (mvfderiv (𝓡 3) P.height x v / η -
          deriv ledge (part P a x) * mvfderiv (𝓡 3) (part P a) x v) := fun x v hx => by
    have e : (fun y => (collarSheet P a η y).im) =
        fun y => (fun p : ℝ × ℝ => -(a * lift p.2)) (P.height y, dist P a η y) :=
      funext fun y => turn_im _ _
    have hF : HasFDerivAt (fun p : ℝ × ℝ => -(a * lift p.2)) _ (P.height x, dist P a η x) :=
      (((hasDerivAt_lift _).comp_hasFDerivAt _
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (P.height x, dist P a η x)))).const_mul a).neg
    rw [e, mvfderiv_height_dist hF]
    simp [hx]
    ring
  refine ⟨contMDiff_collarSheet, fun x _ => norm_turn ha _, fun x _ hx hd => ?_, fun x hh hx => ?_,
    fun x hh hs hx => ?_, fun x hx => by simp [hf] at hx⟩
  · obtain ⟨v, hv, hv'⟩ := h.exists_raise ha (hsmall x (hzero x hx))
    have h1 := him x v (hzero x hx)
    rw [show mvfderiv (𝓡 3) (fun y => (collarSheet P a η y).im) x v = 0 from
      congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v) hd, hv, hv', sub_zero] at h1
    exact (mul_ne_zero (neg_ne_zero.2 (mul_ne_zero ha0 four_ne_zero))
      (div_ne_zero one_ne_zero hη.ne')) h1.symm
  · have hu := hzero x hx
    have hl : ledge (part P a x) = 0 := by simpa [dist, hh] using hu
    have hps := ledge_eq_zero_iff.1 hl
    have hslope : 0 < deriv ledge (part P a x) := hps ▸ deriv_ledge_neg_half
    refine (Canon.surjective_mfderiv_pair_iff ((P.isCompactSide.contMDiff x).mdifferentiableAt
      (by simp)) (((Complex.imCLM.contDiff.contMDiff.comp contMDiff_collarSheet)
          x).mdifferentiableAt
        (by simp))).2 fun A B => ?_
    obtain ⟨v, h1, h2⟩ := h.exists_vector ha (hsmall x hu) (by rw [hps]; norm_num) A
      ((A / η - B / -(a * 4)) / deriv ledge (part P a x))
    refine ⟨v, h1, ?_⟩
    rw [show (⇑Complex.imCLM ∘ collarSheet P a η) = fun y => (collarSheet P a η y).im from rfl,
      him x v hu, h1, h2, mul_div_cancel₀ _ hslope.ne', sub_sub_cancel,
      mul_div_cancel₀ _ (neg_ne_zero.2 (mul_ne_zero ha0 four_ne_zero))]
  · have hl : ledge (part P a x) = 0 := by simpa [dist, hh] using hzero x hx
    rw [part, hs, mul_zero, ledge_of_nonneg le_rfl] at hl
    norm_num at hl

end FloerLinks.Detection.Collar

end
