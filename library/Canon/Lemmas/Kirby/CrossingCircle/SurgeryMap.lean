/-
The twist at a crossing is surgery with coefficient plus or minus one on the crossing circle.
-/
import Canon.Lemmas.Kirby.CrossingCircle.TwistTube
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Manifold3.SurgeryMap

/-!
# The twist as surgery on the crossing circle

The twist of a box preserves every orientation of the manifold off the crossing circle: each point
of the box is joined, missing the circle, to one that the twist does not move.  With a tube of the
circle that preserves orientation, the twist is the map of a surgery with coefficient `1` or `-1`,
the sign being that of the orientation of the box.

## Main results

* `Kirby.CrossingCircle.IsBox.preservesAt_twistMap`: the twist preserves orientation.
* `Kirby.CrossingCircle.IsBox.exists_isSurgeryMap`: the twist is the map of a surgery.
-/

open Set Function Complex
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Kirby.CrossingCircle.IsBox

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {a b : Fin n} {Φ : ℝ × ℂ → M} (h : IsBox L a b Φ)
include h

omit [IsManifold (𝓡 3) ∞ M] in
/-- The twist has bijective differential off the crossing circle. -/
theorem mfderiv_twistMap_bijective {x : M} (hx : x ∉ Φ '' crossingCircle) :
    Bijective (mfderiv (𝓡 3) (𝓡 3) (twistMap Φ) x) :=
  have hi := h.mfderiv_twistMap_injective hx
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (twistMap Φ) x
  ⟨hi, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 hi⟩

/-- The twist preserves orientation off the crossing circle. -/
theorem preservesAt_twistMap (o : Manifold.Orientation (𝓡 3) M) {x : M}
    (hx : x ∉ Φ '' crossingCircle) : o.PreservesAt o (twistMap Φ) x := by
  have hout : ∀ y, y ∉ Φ '' core → o.PreservesAt o (twistMap Φ) y := fun y hy =>
    (o.preservesAt_id y).congr_of_eventuallyEq (h.twistMap_eventuallyEq_id hy).symm
  by_cases hc : x ∈ Φ '' core
  swap
  · exact hout x hc
  obtain ⟨⟨u, z⟩, ⟨hu, hz⟩, rfl⟩ := hc
  -- the segment to the nearer end of the window misses the circle
  obtain ⟨e, he, hseg⟩ : ∃ e : ℝ, |e| = 3 / 2 ∧
      ∀ s ∈ uIcc u e, |s| < 2 ∧ (s, z) ∉ crossingCircle := by
    have hu' : |u| ≤ 1 := abs_le.2 hu
    refine ⟨if 0 ≤ u then 3 / 2 else -(3 / 2), by split_ifs <;> norm_num [abs_of_pos],
      fun s hs => ?_⟩
    rw [mem_uIcc] at hs
    refine ⟨?_, fun ⟨hs0, hn⟩ => hx ⟨(u, z), ⟨?_, hn⟩, rfl⟩⟩
    · rw [abs_le] at hu'
      rw [abs_lt]
      split_ifs at hs <;> constructor <;> rcases hs with hs | hs <;> linarith [hs.1, hs.2]
    · simp only at hs0 ⊢
      subst hs0
      split_ifs at hs <;> rcases hs with hs | hs <;> linarith [hs.1, hs.2]
  have hzn : ‖z‖ < 5 := (mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num)
  have hwin : ∀ s ∈ uIcc u e, (s, z) ∈ window := fun s hs => ⟨(hseg s hs).1, hzn⟩
  have hcirc : ∀ y ∈ (fun s => Φ (s, z)) '' uIcc u e, y ∉ Φ '' crossingCircle := by
    rintro _ ⟨s, hs, rfl⟩ ⟨p, hp, hps⟩
    exact (hseg s hs).2 (h.injOn (core_subset_window (crossingCircle_subset_core hp))
      (hwin s hs) hps ▸ hp)
  refine Manifold.Orientation.PreservesAt.of_isPreconnected
    ((isPreconnected_uIcc (a := u) (b := e)).image (fun s => Φ (s, z))
      (h.contMDiffOn.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hwin))
    (fun y hy => (h.contMDiffAt_twistMap (hcirc y hy)).of_le (by simp))
    (fun y hy => h.mfderiv_twistMap_bijective (hcirc y hy))
    ⟨e, right_mem_uIcc, rfl⟩ (hout _ ?_) ⟨u, left_mem_uIcc, rfl⟩
  rintro ⟨p, hp, hpe⟩
  have := h.injOn (core_subset_window hp) (hwin e right_mem_uIcc) hpe
  subst this
  linarith [abs_le.2 hp.1]

/-- The twist is the map of a surgery with coefficient `1` or `-1` on the crossing circle, along a
tube that misses the link and the twisted link. -/
theorem exists_isSurgeryMap (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (C : Knot.Link (𝓡 3) M 1) (T : Knot.Tube C) (q : ℤ),
      (∀ t : ℝ, C 0 t = Φ (0, 3 * exp (t * I))) ∧ (q = 1 ∨ q = -1) ∧
      Manifold3.IsSurgeryMap o T (fun _ => 1) (fun _ => q) o (twistMap Φ) ∧
      (∀ k s p, L k s ≠ T 0 p) ∧ ∀ k s p, twistMap Φ (L k s) ≠ T 0 p := by
  obtain ⟨C, T, hC, -, hT, hL, hL'⟩ := h.exists_twistTube
  have hcar : ∀ x, x ∈ Φ '' crossingCircle ↔ ∃ t, C 0 t = x := fun x => by
    constructor
    · rintro ⟨⟨u, z⟩, ⟨rfl, hz⟩, rfl⟩
      refine ⟨arg z, (hC _).trans (congrArg Φ (Prod.ext rfl ?_))⟩
      conv_rhs => rw [← norm_mul_exp_arg_mul_I z, hz]
      push_cast
      rfl
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨rfl, by simp [norm_exp_ofReal_mul_I]⟩, (hC t).symm⟩
  have hout : ∀ y : C.complement, (y : M) ∉ Φ '' crossingCircle := fun y hy => by
    obtain ⟨t, ht⟩ := (hcar _).1 hy
    exact (C.mem_complement _).1 y.2 0 t ht
  have hfix : ∀ t, twistMap Φ (C 0 t) = C 0 t := fun t => by
    obtain ⟨p, hp, hpe⟩ := (hcar _).2 ⟨t, rfl⟩
    rw [← hpe, h.twistMap_apply (core_subset_window (crossingCircle_subset_core hp)),
      twist_of_mem_crossingCircle hp]
  have hper : ∀ (t : ℝ) (k : ℤ) (w : ℂ), T 0 (t + k * (2 * Real.pi), w) = T 0 (t, w) :=
    fun t k w => Periodic.int_mul (f := fun t => T 0 (t, w)) (fun t => T.periodic 0 t w) k t
  have harg : ∀ u θ : ℝ, ∃ k : ℤ, arg (exp (u + θ * I)) = θ + k * (2 * Real.pi) := fun u θ => by
    refine ⟨toIocDiv Real.two_pi_pos (-Real.pi) θ * -1, ?_⟩
    have : arg (exp (u + θ * I)) = toIocMod Real.two_pi_pos (-Real.pi) θ := by
      rw [exp_add, ← ofReal_exp, arg_real_mul _ (Real.exp_pos u), arg_exp_mul_I]
    rw [this, toIocMod, zsmul_eq_mul]
    push_cast
    ring
  -- a tube that preserves orientation, and the gluing identity in it
  obtain ⟨T', q, hq, hT', hrange, hglue⟩ : ∃ (T' : Knot.Tube C) (q : ℤ), (q = 1 ∨ q = -1) ∧
      T'.PreservesOrientation o ∧ (∀ p, ∃ p', T' 0 p = T 0 p') ∧
      ∀ t u θ : ℝ, twistMap Φ (T' 0 (q * θ + t, exp (u + θ * I))) =
        T' 0 (t, exp (u + θ * I)) := by
    rcases Manifold.Orientation.preservesAt_or_neg
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) o
      (T.mfderiv_self_bijective 0 0) with h1 | h1
    · refine ⟨T, 1, .inl rfl, fun i => Subsingleton.elim i 0 ▸ T.preserves_of_preservesAt 0 h1,
        fun p => ⟨p, rfl⟩, fun t u θ => ?_⟩
      obtain ⟨k, hk⟩ := harg u θ
      rw [hT _ _ (exp_ne_zero _), hk, ← hper t (-k)]
      congr 2
      push_cast
      ring
    · refine ⟨T.conj, -1, .inr rfl, fun i => Subsingleton.elim i 0 ▸
        T.preserves_comp_discConj 0 (T.preserves_of_preservesAt 0 h1),
        fun p => ⟨(p.1, conj p.2), rfl⟩, fun t u θ => ?_⟩
      obtain ⟨k, hk⟩ := harg u (-θ)
      have hc : conj (exp ((u : ℂ) + θ * I)) = exp ((u : ℂ) + ((-θ : ℝ) : ℂ) * I) := by
        rw [← exp_conj]
        simp
      rw [Knot.Tube.conj_apply, Knot.Tube.conj_apply, hc, hT _ _ (exp_ne_zero _), hk,
        ← hper t (-k)]
      congr 2
      push_cast
      ring
  have hg : ∀ y : C.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (twistMap Φ) y := fun y =>
    h.contMDiffAt_twistMap (hout y)
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : C.complement => twistMap Φ y := fun y =>
    (hg y).comp y contMDiff_subtype_val.contMDiffAt
  have hp : (o.restrictOpens C.complement).Preserves o fun y : C.complement => twistMap Φ y :=
    fun y => (h.preservesAt_twistMap o (hout y)).comp (o.restrictOpens_preserves C.complement y)
      ((hg y).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
  have hemb : Topology.IsOpenEmbedding fun y : C.complement => twistMap Φ y :=
    .of_continuous_injective_isOpenMap hs.continuous
      (h.bijective_twistMap.1.comp Subtype.val_injective)
      (hp.isLocalDiffeomorph hs).isOpenMap
  have hcore : ∀ t, C 0 t ∉ range fun y : C.complement => twistMap Φ y := fun t ⟨y, hy⟩ =>
    (C.mem_complement _).1 y.2 0 t (h.bijective_twistMap.1 (hy.trans (hfix t).symm)).symm
  refine ⟨C, T', q, hC, hq, ⟨inferInstance, hT', fun _ => T' 0, fun _ => 0, fun _ => 1, hemb, hs,
    ⟨o.restrictOpens C.complement, o.restrictOpens_preserves _, hp⟩,
    fun _ => T'.contMDiff_self 0, fun _ => hT' 0, ?_, fun _ => by simp, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ C.complement
    · obtain ⟨y, rfl⟩ := h.bijective_twistMap.2 x
      refine .inl ⟨⟨y, (C.mem_complement y).2 fun i t e => ?_⟩, rfl⟩
      rw [Subsingleton.elim i 0] at e
      subst e
      exact (C.mem_complement _).1 hx 0 t (hfix t).symm
    · rw [C.mem_complement] at hx
      push Not at hx
      obtain ⟨i, t, rfl⟩ := hx
      refine .inr (mem_iUnion.2 ⟨0, (t, 0), ?_⟩)
      rw [Subsingleton.elim i 0, ← T'.core 0 t]
  · intro i y t u θ hy
    rw [Subsingleton.elim i 0] at hy
    simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero] at hy
    rw [hy, hglue]
  · intro i j t t' w w' e
    exact ⟨Subsingleton.elim i j, (T'.injective e).2⟩
  · intro i t
    change T' 0 (t, 0) ∉ _
    rw [T'.core]
    exact hcore t
  · intro k s p e
    obtain ⟨p', hp'⟩ := hrange p
    exact hL k s p' (e.trans hp')
  · intro k s p e
    obtain ⟨p', hp'⟩ := hrange p
    exact hL' k s p' (e.trans hp')

end Kirby.CrossingCircle.IsBox

end
