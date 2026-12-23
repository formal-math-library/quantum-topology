import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Flattening
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Linked
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth junctions of paths

Two smooth paths in a vector space follow each other smoothly: the first one is run with a speed
that vanishes at its end, the second one with a speed that vanishes at its start, and between them
a segment leads from the end of the one to the start of the other.  This applies to configurations,
potentials, maps and gradings at once.

## Main definitions and results

* `SeidelSmith.junction`
* `SeidelSmith.IsPotentialFamily.junction`: potentials.
* `SeidelSmith.IsPotentialPath.junction`: paths of submanifolds that are exact for potentials.
* `SeidelSmith.IsGradedPotentialPath.junction`: the same with gradings.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Set SeidelSmith.Transport
open scoped ContDiff

noncomputable section

namespace SeidelSmith

section Paths

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The path `X`, then a segment to the start of the path `Y`, then `Y`. -/
def junction (X Y : ℝ → V) (r : ℝ) : V :=
  (1 - Real.smoothTransition (3 * r - 1)) • X (Real.smoothTransition (3 * r)) +
    Real.smoothTransition (3 * r - 1) • Y (Real.smoothTransition (3 * r - 2))

/-- The smooth step takes values in the unit interval. -/
theorem smoothTransition_mem (r : ℝ) : Real.smoothTransition r ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩

variable (X Y : ℝ → V) {r : ℝ}

/-- The first third of a junction. -/
theorem junction_of_le (h : r ≤ 1 / 3) : junction X Y r = X (Real.smoothTransition (3 * r)) := by
  rw [junction, Real.smoothTransition.zero_of_nonpos (by linarith : 3 * r - 1 ≤ 0), sub_zero,
    one_smul, zero_smul, add_zero]

/-- The middle third of a junction. -/
theorem junction_of_mem (h : 1 / 3 ≤ r) (h' : r ≤ 2 / 3) :
    junction X Y r = (1 - Real.smoothTransition (3 * r - 1)) • X 1 +
      Real.smoothTransition (3 * r - 1) • Y 0 := by
  rw [junction, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 * r),
    Real.smoothTransition.zero_of_nonpos (by linarith : 3 * r - 2 ≤ 0)]

/-- The last third of a junction. -/
theorem junction_of_ge (h : 2 / 3 ≤ r) :
    junction X Y r = Y (Real.smoothTransition (3 * r - 2)) := by
  rw [junction, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 * r - 1), sub_self,
    zero_smul, one_smul, zero_add]

/-- A junction starts with the first path, before which it rests. -/
theorem junction_of_nonpos (h : r ≤ 0) : junction X Y r = X 0 := by
  rw [junction_of_le X Y (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith)]

/-- A junction ends with the second path, after which it rests. -/
theorem junction_of_one_le (h : 1 ≤ r) : junction X Y r = Y 1 := by
  rw [junction_of_ge X Y (by linarith), Real.smoothTransition.one_of_one_le (by linarith)]

variable {X Y}

/-- If the first path ends where the second one starts, the junction runs through the first one and
rests. -/
theorem junction_eq_left (hXY : X 1 = Y 0) (h : r ≤ 2 / 3) :
    junction X Y r = X (Real.smoothTransition (3 * r)) := by
  rcases le_total r (1 / 3) with h' | h'
  · exact junction_of_le X Y h'
  · rw [junction_of_mem X Y h' h, ← hXY, ← add_smul, sub_add_cancel, one_smul,
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 * r)]

/-- If the first path ends where the second one starts, the junction rests and runs through the
second one. -/
theorem junction_eq_right (hXY : X 1 = Y 0) (h : 1 / 3 ≤ r) :
    junction X Y r = Y (Real.smoothTransition (3 * r - 2)) := by
  rcases le_total r (2 / 3) with h' | h'
  · rw [junction_of_mem X Y h h', hXY, ← add_smul, sub_add_cancel, one_smul,
      Real.smoothTransition.zero_of_nonpos (by linarith : 3 * r - 2 ≤ 0)]
  · exact junction_of_ge X Y h'

end Paths

variable {B E W : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Junctions of smooth families of maps are smooth. -/
theorem contDiff_uncurry_junction {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {X Y : ℝ → V → V'} (hX : ContDiff ℝ ∞ (uncurry X))
    (hY : ContDiff ℝ ∞ (uncurry Y)) : ContDiff ℝ ∞ (uncurry (junction X Y)) := by
  have h1 : ∀ a : ℝ, ContDiff ℝ ∞ fun q : ℝ × V => Real.smoothTransition (3 * q.1 - a) := fun a =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have h2 := h1 0
  simp only [sub_zero] at h2
  exact ((contDiff_const.sub (h1 1)).smul (hX.comp (h2.prodMk contDiff_snd))).add
    ((h1 1).smul (hY.comp ((h1 2).prodMk contDiff_snd)))

/-- Junctions of smooth paths are smooth. -/
theorem contDiff_junction {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {X Y : ℝ → V}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) : ContDiff ℝ ∞ (junction X Y) :=
  (contDiff_uncurry_junction (X := fun r (_ : ℝ) => X r) (Y := fun r (_ : ℝ) => Y r)
    (hX.comp contDiff_fst) (hY.comp contDiff_fst)).comp (contDiff_prodMk_left (0 : ℝ))

/-- **Junctions of potentials.** -/
theorem IsPotentialFamily.junction {G : B × E → W} {b b' : ℝ → B} {N : ℝ} {Φ Φ' : ℝ → E → ℝ}
    (h : IsPotentialFamily G b (Icc 0 1) N Φ) (h' : IsPotentialFamily G b' (Icc 0 1) N Φ')
    (hb : b 1 = b' 0) :
    IsPotentialFamily G (junction b b') (Icc 0 1) N (junction Φ Φ') := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h2 : IsPotentialFamily G (fun _ : ℝ => b 1) (Icc 0 1) N fun _ => Φ' 0 := by
    rw [hb]
    exact h'.comp (ι := fun _ : ℝ => (0 : ℝ)) contDiff_const fun _ _ => h0
  have h3 := (h.comp (ι := fun _ : ℝ => (1 : ℝ)) contDiff_const fun _ _ => h1).convex h2 contDiff_id
    fun _ hr => hr
  obtain ⟨R, hR⟩ := h.flat
  obtain ⟨R', hR'⟩ := h'.flat
  obtain ⟨R₁, hR₁⟩ := h3.flat
  have key : ∀ r, ∃ u ∈ Icc (0 : ℝ) 1,
      (SeidelSmith.junction b b' r = b u ∧ SeidelSmith.junction Φ Φ' r = Φ u) ∨
      (SeidelSmith.junction b b' r = b 1 ∧
        SeidelSmith.junction Φ Φ' r = fun y => (1 - u) * Φ 1 y + u * Φ' 0 y) ∨
      (SeidelSmith.junction b b' r = b' u ∧ SeidelSmith.junction Φ Φ' r = Φ' u) := fun r => by
    rcases le_total r (1 / 3) with h4 | h4
    · exact ⟨_, smoothTransition_mem _, .inl ⟨junction_of_le b b' h4, junction_of_le Φ Φ' h4⟩⟩
    rcases le_total r (2 / 3) with h5 | h5
    · refine ⟨_, smoothTransition_mem _, .inr (.inl ⟨?_, junction_of_mem Φ Φ' h4 h5⟩)⟩
      rw [junction_of_mem b b' h4 h5, ← hb, ← add_smul, sub_add_cancel, one_smul]
    · exact ⟨_, smoothTransition_mem _,
        .inr (.inr ⟨junction_of_ge b b' h5, junction_of_ge Φ Φ' h5⟩)⟩
  refine ⟨contDiff_uncurry_junction h.contDiff h'.contDiff, fun r _ => ?_, h.pos, max R (max R₁ R'),
    fun r _ => ?_⟩
  · obtain ⟨u, hu, ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩⟩ := key r
    · rw [e, e']
      exact h.levi_pos u hu
    · rw [e, e']
      exact h3.levi_pos u hu
    · rw [e, e']
      exact h'.levi_pos u hu
  · obtain ⟨u, hu, ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩⟩ := key r
    · rw [e, e']
      exact fun y hy hyR => hR u hu y hy ((le_max_left _ _).trans hyR)
    · rw [e, e']
      exact fun y hy hyR => hR₁ u hu y hy
        (((le_max_left _ _).trans (le_max_right _ _)).trans hyR)
    · rw [e, e']
      exact fun y hy hyR => hR' u hu y hy
        (((le_max_right _ _).trans (le_max_right _ _)).trans hyR)

variable {d : ℕ} {F : B → Set E} {b b' : ℝ → B} {Φ Φ' : ℝ → E → ℝ} {L : Set E} {f f' : ℝ → E → E}

/-- **Junctions of paths of submanifolds** that are exact for potentials. -/
theorem IsPotentialPath.junction [FiniteDimensional ℂ E]
    (h : IsPotentialPath d (fun r => F (b r)) Φ L f)
    (h' : IsPotentialPath d (fun r => F (b' r)) Φ' (f 1 '' L) f') (hb : b 1 = b' 0)
    (hΦ : Differentiable ℝ (Φ 1)) (hΦ' : Differentiable ℝ (Φ' 0)) :
    IsPotentialPath d (fun r => F (junction b b' r)) (junction Φ Φ') L
      (junction f fun r y => f' r (f 1 y)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hf1 : ContDiff ℝ ∞ (f 1) := h.contDiff.comp (contDiff_prodMk_right 1)
  have hf1' : ContDiff ℝ ∞ (uncurry fun r y => f' r (f 1 y)) :=
    h'.contDiff.comp (contDiff_fst.prodMk (hf1.comp contDiff_snd))
  have hJ := contDiff_uncurry_junction h.contDiff hf1'
  have hJd := differentiable_of_uncurry hJ
  have hfd := differentiable_of_uncurry h.contDiff
  have hfd' := differentiable_of_uncurry h'.contDiff
  have hT := (isSubmanifold_image h.isCompact h.isSubmanifold hf1 (h.injOn 1 h1)
    (h.injective_fderiv 1 h1)).2
  have hD : ∀ r y v, fderiv ℝ (fun y => f' r (f 1 y)) y v =
      fderiv ℝ (f' r) (f 1 y) (fderiv ℝ (f 1) y v) := fun r y v =>
    congrArg (fun T : E →L[ℝ] E => T v) (fderiv_fun_comp y (hfd' r _) (hfd 1 y))
  -- each member belongs to one of the paths
  have key : ∀ r, ∃ u ∈ Icc (0 : ℝ) 1,
      (SeidelSmith.junction b b' r = b u ∧
        EqOn (SeidelSmith.junction f (fun r y => f' r (f 1 y)) r) (f u) L) ∨
      (SeidelSmith.junction b b' r = b' u ∧
        EqOn (SeidelSmith.junction f (fun r y => f' r (f 1 y)) r) (fun y => f' u (f 1 y)) L) :=
    fun r => by
      have h2 : ∀ y ∈ L, f 1 y = f' 0 (f 1 y) := fun y hy =>
        (h'.zero _ (mem_image_of_mem _ hy)).symm
      rcases le_total r (1 / 2) with hr | hr
      · have hr' : r ≤ 2 / 3 := by linarith
        exact ⟨_, smoothTransition_mem _, .inl ⟨junction_eq_left hb hr', fun y hy =>
          junction_eq_left (X := fun r => f r y) (Y := fun r => f' r (f 1 y)) (h2 y hy) hr'⟩⟩
      · have hr' : 1 / 3 ≤ r := by linarith
        exact ⟨_, smoothTransition_mem _, .inr ⟨junction_eq_right hb hr', fun y hy =>
          junction_eq_right (X := fun r => f r y) (Y := fun r => f' r (f 1 y)) (h2 y hy) hr'⟩⟩
  obtain ⟨k, hk, hfk⟩ := h.exact
  obtain ⟨k', hk', hfk'⟩ := h'.exact
  refine ⟨h.isCompact, h.isSubmanifold, hJ, fun y hy => ?_, fun r _ => ?_, fun r _ => ?_,
    fun r _ y hy v hv hv0 => ?_, SeidelSmith.junction k fun r y => k' r (f 1 y),
    contDiff_uncurry_junction hk (hk'.comp (contDiff_fst.prodMk (hf1.comp contDiff_snd))),
    fun r _ y hy v hv => ?_⟩
  · rw [junction_of_nonpos _ _ le_rfl, h.zero y hy]
  · obtain ⟨u, hu, ⟨e, e'⟩ | ⟨e, e'⟩⟩ := key r
    · rw [e]
      exact (h.mapsTo u hu).congr e'.symm
    · rw [e]
      exact ((h'.mapsTo u hu).comp (mapsTo_image _ _)).congr e'.symm
  · obtain ⟨u, hu, ⟨-, e'⟩ | ⟨-, e'⟩⟩ := key r
    · exact (h.injOn u hu).congr e'.symm
    · exact ((h'.injOn u hu).comp (h.injOn 1 h1) (mapsTo_image _ _)).congr e'.symm
  · obtain ⟨u, hu, ⟨-, e'⟩ | ⟨-, e'⟩⟩ := key r
    · rw [fderiv_apply_eq_of_eqOn (hJd r y) (hfd u y) e' hy hv] at hv0
      exact h.injective_fderiv u hu y hy v hv hv0
    · rw [fderiv_apply_eq_of_eqOn (hJd r y) (differentiable_of_uncurry hf1' u y) e' hy hv,
        hD] at hv0
      exact h.injective_fderiv 1 h1 y hy v hv (h'.injective_fderiv u hu _ (mem_image_of_mem _ hy) _
        (hT y hy ▸ Submodule.mem_map_of_mem hv) hv0)
  · have hy' := mem_image_of_mem (f 1) hy
    have hv' : fderiv ℝ (f 1) y v ∈ tangent (f 1 '' L) (f 1 y) :=
      hT y hy ▸ Submodule.mem_map_of_mem hv
    have hkd := differentiable_of_uncurry hk
    have hkd' := differentiable_of_uncurry hk'
    have hK : ∀ r, HasFDerivAt (fun y => k' r (f 1 y))
        ((fderiv ℝ (k' r) (f 1 y)).comp (fderiv ℝ (f 1) y)) y := fun r =>
      (hkd' r (f 1 y)).hasFDerivAt.comp y (hfd 1 y).hasFDerivAt
    rcases le_total r (1 / 3) with h2 | h2
    · simp only [junction_of_le _ _ h2]
      exact hfk _ (smoothTransition_mem _) y hy v hv
    rcases le_total r (2 / 3) with h3 | h3
    · have e : EqOn (SeidelSmith.junction f (fun r y => f' r (f 1 y)) r) (f 1) L := fun z hz => by
        rw [junction_of_mem _ _ h2 h3, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
          h'.zero _ (mem_image_of_mem _ hz), ← add_smul, sub_add_cancel, one_smul]
      have h4 := hfk 1 h1 y hy v hv
      have h5 := hfk' 0 h0 _ hy' _ hv'
      rw [fderiv_apply_eq_of_eqOn (hfd' 0 _) differentiableAt_id h'.zero hy' hv', fderiv_id,
        h'.zero _ hy'] at h5
      rw [fderiv_apply_eq_of_eqOn (hJd r y) (hfd 1 y) e hy hv, e hy, junction_of_mem _ _ h2 h3,
        junction_of_mem _ _ h2 h3, potentialForm, fderiv_add ((hΦ _).const_smul _)
          ((hΦ' _).const_smul _), fderiv_const_smul (hΦ _), fderiv_const_smul (hΦ' _),
        fderiv_add ((hkd 1 y).const_smul _) ((hK 0).differentiableAt.const_smul _),
        fderiv_const_smul (hkd 1 y), fderiv_const_smul (hK 0).differentiableAt, (hK 0).fderiv]
      simp only [potentialForm, ContinuousLinearMap.id_apply] at h4 h5
      simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, ← h4, ← h5]
      ring
    · simp only [junction_of_ge _ _ h3]
      rw [hD, (hK _).fderiv]
      exact hfk' _ (smoothTransition_mem _) _ hy' _ hv'

/-- **Junctions of paths of graded submanifolds** that are exact for potentials. -/
theorem IsGradedPotentialPath.junction [FiniteDimensional ℂ E] {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
    {θ θ' : E → ℝ → ℝ} (h : IsGradedPotentialPath η (fun r => F (b r)) Φ L f θ)
    (h' : IsGradedPotentialPath η (fun r => F (b' r)) Φ' (f 1 '' L) f' θ') (hb : b 1 = b' 0)
    (hΦ : Differentiable ℝ (Φ 1)) (hΦ' : Differentiable ℝ (Φ' 0))
    (hθ : ∀ y ∈ L, θ y 1 = θ' (f 1 y) 0) :
    IsGradedPotentialPath η (fun r => F (junction b b' r)) (junction Φ Φ') L
      (junction f fun r y => f' r (f 1 y)) fun y => junction (θ y) (θ' (f 1 y)) := by
  refine { h.toIsPotentialPath.junction h'.toIsPotentialPath hb hΦ hΦ' with
    continuousOn := ?_
    hasSquaredPhase := fun y hy r _ => ?_ }
  · have h1 : ∀ a : ℝ, Continuous fun q : E × ℝ => Real.smoothTransition (3 * q.2 - a) := fun a =>
      Real.smoothTransition.continuous.comp (by fun_prop)
    have h2 := h1 0
    simp only [sub_zero] at h2
    have h3 : Continuous (f 1) := (differentiable_of_uncurry h.contDiff 1).continuous
    exact ((continuous_const.sub (h1 1)).continuousOn.smul (h.continuousOn.comp
      (continuous_fst.prodMk h2).continuousOn fun q hq => ⟨hq.1, smoothTransition_mem _⟩)).add
      ((h1 1).continuousOn.smul (h'.continuousOn.comp
        ((h3.comp continuous_fst).prodMk (h1 2)).continuousOn
        fun q hq => ⟨mem_image_of_mem _ hq.1, smoothTransition_mem _⟩))
  · have h0 : ∀ z ∈ L, f 1 z = f' 0 (f 1 z) := fun z hz => (h'.zero _ (mem_image_of_mem _ hz)).symm
    rcases le_total r (1 / 2) with hr | hr
    · have hr' : r ≤ 2 / 3 := by linarith
      have e : EqOn (SeidelSmith.junction f (fun r y => f' r (f 1 y)) r)
          (f (Real.smoothTransition (3 * r))) L := fun z hz =>
        junction_eq_left (X := fun r => f r z) (Y := fun r => f' r (f 1 z)) (h0 z hz) hr'
      rw [e.image_eq, e hy, junction_eq_left (hθ y hy) hr']
      exact h.hasSquaredPhase y hy _ (smoothTransition_mem _)
    · have hr' : 1 / 3 ≤ r := by linarith
      have e : EqOn (SeidelSmith.junction f (fun r y => f' r (f 1 y)) r)
          (fun y => f' (Real.smoothTransition (3 * r - 2)) (f 1 y)) L := fun z hz =>
        junction_eq_right (X := fun r => f r z) (Y := fun r => f' r (f 1 z)) (h0 z hz) hr'
      rw [e.image_eq, e hy, junction_eq_right (hθ y hy) hr', ← image_image (f' _)]
      exact h'.hasSquaredPhase _ (mem_image_of_mem _ hy) _ (smoothTransition_mem _)

end SeidelSmith
