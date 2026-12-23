/-
A turn of a solid torus by one meridian is a surgery along its core.
-/
import Canon.Lemmas.Clasper.FramedTubes
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Lemmas.Knot.TubeFlipOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.MappedFilling

/-!
# Turns are surgeries

A map of an oriented 3-manifold that turns a solid torus `q = ±1` times about its meridian is the
surgery along the core with the framing `q`.

## Main results

* `FurtherProofs.InstantonKnot.TubeTurn.exists_isFramedSurgery`
-/

open scoped Manifold ContDiff
open Set Knot SeibergWitten.TorsionSide

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M (n + 1)} {T : Tube L}
  {o : Manifold.Orientation (𝓡 3) M} {q : ℤ} {F : M → M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A twisted tube is the tube with turned parallels. -/
theorem turnedTube_eq_twist (T : Tube L) (q : ℤ) (i : Fin (n + 1)) :
    turnedTube (T i) q = T.twist (fun _ => q) i := by
  refine funext fun p => congrArg (T i) (Prod.ext rfl ?_)
  rw [mul_comm]
  push_cast
  rfl

/-- The solid torus of one component. -/
theorem isFramedTubes_single (hT : T.PreservesOrientation o) (i : Fin (n + 1)) :
    Clasper.IsFramedTubes o fun _ : Unit => T i := by
  obtain ⟨-, h1, h2, h3⟩ := T.isFramedTubes hT
  exact ⟨inferInstance, fun _ => h1 i, fun _ => h2 i, fun _ _ p hp p' hp' => by
    simpa using h3 i i p hp p' hp'⟩

/-- A turn is a surgery as soon as the new solid torus is that of a tube with the same core. -/
theorem TubeTurn.isFramedSurgery (h : TubeTurn T o q F) (hT : T.PreservesOrientation o)
    {L' : Link (𝓡 3) M (n + 1)} {T' : Tube L'} (hT' : T'.PreservesOrientation o)
    (hL : range (L' (Fin.last n)) = range (L (Fin.last n)))
    (hglue : ∀ t φ r : ℝ, r ∈ Ioo (0 : ℝ) 1 →
      F (turnedTube (T (Fin.last n)) q (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
        T' (Fin.last n) (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) :
    Clasper.IsFramedSurgery o (fun _ : Unit => turnedTube (T (Fin.last n)) q) o F
      fun _ => T' (Fin.last n) := by
  have hcores : Clasper.GraphClasper.tubeCores (fun _ : Unit => turnedTube (T (Fin.last n)) q) =
      range (L (Fin.last n)) := by
    refine (iUnion_const _).trans (congrArg range (funext fun t => ?_))
    rw [turnedTube_eq_twist, Tube.core]
  have hF : F '' (range (L (Fin.last n)))ᶜ = (range (L (Fin.last n)))ᶜ := by
    rw [image_compl_eq h.bijective, ← range_comp]
    exact congrArg (fun f => (range f)ᶜ) (funext h.apply_core)
  obtain ⟨-, h1, h2, h3⟩ := isFramedTubes_single hT' (Fin.last n)
  have hsub : (univ ×ˢ Metric.ball (0 : ℂ) 1 : Set (ℝ × ℂ)) ⊆ univ ×ˢ Metric.closedBall 0 1 :=
    prod_mono_right Metric.ball_subset_closedBall
  refine ⟨?_, ?_⟩
  · rw [turnedTube_eq_twist]
    exact isFramedTubes_single (T := T.twist _) (fun i => Tube.twist_preserves _ (hT i)) _
  · rw [Clasper.IsTubeRegluing, hcores, hF]
    refine ⟨fun x hx => (h.isLocalDiffeomorphAt x hx).contMDiffAt.contMDiffWithinAt,
      h.bijective.injective.injOn, h.preservesAt, fun x => (h1 x).mono hsub, h2,
      fun x x' p hp p' hp' => h3 x x' p (hsub hp) p' (hsub hp'), fun _ s => ?_, ?_,
      fun _ => hglue⟩
    · rw [Tube.core, ← hL, mem_compl_iff, not_not]
      exact mem_range_self s
    · refine eq_univ_of_forall fun x => or_iff_not_imp_left.2 fun hx => ?_
      rw [mem_compl_iff, not_not, ← hL] at hx
      obtain ⟨t, rfl⟩ := hx
      exact mem_iUnion.2 ⟨(), (t, 0), ⟨mem_univ _, Metric.mem_ball_self one_pos⟩, T'.core _ t⟩

/-- The turn in the coordinates of the turned parallels. -/
theorem TubeTurn.apply_turnedTube (h : TubeTurn T o q F) (hq : q * q = 1) {t φ r : ℝ} (hr : 0 < r) :
    F (turnedTube (T (Fin.last n)) q (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
      T (Fin.last n) (-(q * φ), (r : ℂ) * Complex.exp (((φ + q * t : ℝ) : ℂ) * Complex.I)) := by
  have hw : (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp ((q * t : ℝ) * Complex.I) =
      (r : ℂ) * Complex.exp (((φ + q * t : ℝ) : ℂ) * Complex.I) := by
    rw [mul_assoc, ← Complex.exp_add, ← add_mul]
    push_cast
    rfl
  have h0 : (r : ℂ) * Complex.exp (((φ + q * t : ℝ) : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
  rw [turnedTube, hw, h.apply_tube _ _ h0]
  have h1 := Complex.arg_mul_cos_add_sin_mul_I_sub hr (φ + q * t)
  rw [← Complex.exp_mul_I] at h1
  set k := ⌊(Real.pi - (φ + q * t)) / (2 * Real.pi)⌋
  have h2 : Function.Periodic (fun s : ℝ => T (Fin.last n)
      (s, (r : ℂ) * Complex.exp (((φ + q * t : ℝ) : ℂ) * Complex.I))) (2 * Real.pi) :=
    fun s => T.periodic _ s _
  refine (congrArg (fun s => T (Fin.last n) (s, _)) ?_).trans (h2.int_mul (-(q * k)) (-(q * φ)))
  have h3 : (q : ℝ) * q = 1 := mod_cast hq
  rw [Int.cast_neg, Int.cast_mul]
  linear_combination (-(q : ℝ)) * h1 - t * h3

/-- **A turn by one meridian is a surgery.** -/
theorem TubeTurn.exists_isFramedSurgery (h : TubeTurn T o q F) (hq : q = 1 ∨ q = -1)
    (hT : T.PreservesOrientation o) :
    ∃ ν : ℝ × ℂ → M, Clasper.IsFramedSurgery o (fun _ : Unit => turnedTube (T (Fin.last n)) q) o F
      fun _ => ν := by
  obtain rfl | rfl := hq
  · refine ⟨_, TubeTurn.isFramedSurgery h hT (T' := T.twist fun _ => -1)
      (fun i => Tube.twist_preserves _ (hT i)) rfl fun t φ r hr => ?_⟩
    rw [TubeTurn.apply_turnedTube h (by norm_num) hr.1, Tube.twist_apply]
    refine congrArg (T (Fin.last n)) (Prod.ext (by simp) ?_)
    rw [mul_left_comm, ← Complex.exp_add]
    push_cast
    ring_nf
  · refine ⟨_, TubeTurn.isFramedSurgery h hT (T' := T.rev.twist fun _ => 1)
      (fun i => Tube.twist_preserves _ (hT.rev i)) ?_ fun t φ r hr => ?_⟩
    · exact (neg_surjective (G := ℝ)).range_comp (L (Fin.last n))
    · rw [TubeTurn.apply_turnedTube h (by norm_num) hr.1, Tube.twist_apply, Tube.rev_apply]
      refine congrArg (T (Fin.last n)) (Prod.ext (by simp) ?_)
      rw [mul_left_comm, ← Complex.exp_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      have h1 : (starRingEnd ℂ) (((1 : ℤ) : ℂ) * ((-φ : ℝ) : ℂ) * Complex.I + (t : ℂ) * Complex.I) =
          ((φ + (-1 : ℤ) * t : ℝ) : ℂ) * Complex.I := by
        rw [← add_mul, map_mul, Complex.conj_I]
        push_cast
        simp
        ring
      rw [h1]

end FurtherProofs.InstantonKnot
