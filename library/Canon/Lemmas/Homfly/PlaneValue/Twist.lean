/-
Twists of the vertical field of a closed braid in the skein of the plane.
-/
import Canon.Lemmas.Homfly.Annulus.TurnedLoop
import Canon.Lemmas.Homfly.PlaneValue.OfFramedLink
import Canon.Lemmas.Knot.FramedTwist

/-!
# Twisted closed braids in the skein of the plane

Twisting the vertical field of a closed braid by `k c` full turns on the component `c` gives a
framed link isotopic to the curves of the squashed strands with a turning field, so in the skein
of the plane it is `(x v⁻¹) ^ (∑ c, k c)` times the closure of the braid.

## Main results

* `Homfly.exists_mk_ofFramedLink_twist_eq`, `Homfly.proj_ofFramedLink_twist`: the isotopy class
  and the class in the skein of a twisted closed braid.
-/

noncomputable section

namespace Homfly

open Set Function AnnulusLoop
open Braid (BraidGroup strandPerm IsClosedBraidFrom)
open Braid.ClosedBraid (cyl strandPos strandLink isConfLoop_strandPos deriv_cyl_apply)
open scoped ContDiff Manifold

/-- After `j` full turns the angle of a turning field is that of the later strand with the turns
gained on the way. -/
theorem AnnulusLoop.IsTurning.shift_nat {n : ℕ} {π : Equiv.Perm (Fin n)} {K : Fin n → ℤ}
    {α : Fin n → ℝ → ℝ} (hα : IsTurning π K α) (j : ℕ) (a : Fin n) (θ : ℝ) :
    α a (θ + j * (2 * Real.pi)) =
      α ((π ^ j) a) θ + (∑ i ∈ Finset.range j, K ((π ^ i) a) : ℤ) * (2 * Real.pi) := by
  induction j generalizing θ with
  | zero => simp
  | succ j ih =>
    rw [show θ + ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) = θ + 2 * Real.pi + j * (2 * Real.pi) by
      push_cast; ring, ih, hα.shift, pow_succ', Equiv.Perm.mul_apply, Finset.sum_range_succ]
    push_cast
    ring

/-- Over a period, turns put on the base slots are gained once. -/
theorem sum_range_turns {n m : ℕ} {π : Equiv.Perm (Fin n)} {f : Fin m → Fin n}
    (hf : ∀ a : Fin n, ∃! c : Fin m, π.SameCycle (f c) a) (k : Fin m → ℤ) (c : Fin m) :
    ∑ i ∈ Finset.range (minimalPeriod π (f c)),
      (∑ c', if f c' = (π ^ i) (f c) then k c' else 0) = k c := by
  have hp := Braid.ClosedBraid.minimalPeriod_pos π (f c)
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'
      refine if_neg fun h => hc' ?_
      obtain ⟨c₀, -, hu⟩ := hf (f c)
      rw [hu c' (show π.SameCycle (f c') (f c) by
        rw [h, pow_zero]; exact Equiv.Perm.SameCycle.refl _ _),
        hu c (Equiv.Perm.SameCycle.refl _ _)]
    · simp
  · intro i hi hi0
    refine Finset.sum_eq_zero fun c' _ => if_neg fun h => ?_
    obtain ⟨c₀, -, hu⟩ := hf ((π ^ i) (f c))
    have hcc : c' = c := (hu c' (by rw [← h])).trans
      (hu c (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _))).symm
    subst hcc
    have hd : minimalPeriod π (f c') ∣ i := IsPeriodicPt.minimalPeriod_dvd (by
      rw [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow]; exact h.symm)
    exact hi0 (Nat.eq_zero_of_dvd_of_lt hd (Finset.mem_range.1 hi))
  · intro h0
    exact absurd (Finset.mem_range.2 hp) h0

/-- Between the field at the angle `A` from the vertical towards the outside and the field turned
by `A` about a velocity that goes around the axis, every combination is transverse. -/
theorem turned_combination_ne_smul {T : EuclideanSpace ℝ (Fin 3)} {θ u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hT : 0 < Real.cos θ * T 1 - Real.sin θ * T 0) (A a : ℝ) :
    Real.cos A • vertical + Real.sin A • ((1 - u) • (!₂[Real.cos θ, Real.sin θ, 0] :
      EuclideanSpace ℝ (Fin 3)) + u • Knot.cross T vertical) ≠ a • T := by
  intro h
  have hc : ∀ i, (Real.cos A • vertical + Real.sin A • ((1 - u) •
      (!₂[Real.cos θ, Real.sin θ, 0] : EuclideanSpace ℝ (Fin 3)) +
        u • Knot.cross T vertical)) i = a * T i := fun i => by
    rw [h]; rfl
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  simp [Knot.cross, vertical] at h0 h1 h2
  have hsq : 0 < T 0 ^ 2 + T 1 ^ 2 := by
    rcases eq_or_ne (T 1) 0 with e | e
    · have : T 0 ≠ 0 := fun e' => by simp [e, e'] at hT
      positivity
    · positivity
  have hb : 0 < (1 - u) * (Real.cos θ * T 1 - Real.sin θ * T 0) + u * (T 0 ^ 2 + T 1 ^ 2) := by
    rcases hu1.lt_or_eq with hlt | rfl
    · have := mul_pos (sub_pos.2 hlt) hT
      positivity
    · simpa using hsq
  have hA : Real.sin A = 0 := by
    have : Real.sin A *
        ((1 - u) * (Real.cos θ * T 1 - Real.sin θ * T 0) + u * (T 0 ^ 2 + T 1 ^ 2)) = 0 := by
      linear_combination T 1 * h0 - T 0 * h1
    exact (mul_eq_zero.1 this).resolve_right hb.ne'
  rw [hA] at h0 h1
  have ha : a ≠ 0 := fun ha => by
    have := Real.sin_sq_add_cos_sq A
    rw [hA, h2, ha] at this
    norm_num at this
  have e0 : T 0 = 0 := by simpa [ha] using h0.symm
  have e1 : T 1 = 0 := by simpa [ha] using h1.symm
  simp [e0, e1] at hT

variable {n m : ℕ}

/-- Curves that run around the axis, with the field at the angles `φ` from the vertical towards
the outside, form a framed link isotopic to the curves with the vertical field twisted as often
as the angles turn. -/
theorem exists_turned_isotopicB_twist
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hb : Braid.IsBraided L) {P : Fin m → ℝ → ℝ × ℝ} (hP : ∀ c, ContDiff ℝ ∞ (P c))
    (hpos : ∀ c θ, 0 < (P c θ).1) {N : Fin m → ℕ} (hN : ∀ c, 0 < N c)
    (hL : ∀ c, L c = fun t : ℝ => cyl (P c (N c * t)) (N c * t)) {φ : Fin m → ℝ → ℝ}
    (hφ : ∀ c, ContDiff ℝ ∞ (φ c)) {k : Fin m → ℤ}
    (hφk : ∀ c t, φ c (t + 2 * Real.pi) = φ c t + k c * (2 * Real.pi)) :
    ∃ K₀ : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m, K₀.toLink = L ∧
      (∀ c t, K₀.framing c t = turnField (φ c t) (N c * t)) ∧
        K₀.IsotopicB ((Braid.upright L hb).twist k) := by
  have hT : ∀ c t, 0 < Real.cos ((N c : ℝ) * t) * deriv (L c) t 1 -
      Real.sin ((N c : ℝ) * t) * deriv (L c) t 0 := fun c t => by
    rw [hL c, (deriv_cyl_apply (hP c) _ _).1, (deriv_cyl_apply (hP c) _ _).2]
    refine lt_of_lt_of_eq (mul_pos (hpos c ((N c : ℝ) * t)) (Nat.cast_pos.2 (hN c))) ?_
    linear_combination
      -((P c ((N c : ℝ) * t)).1 * N c) * Real.cos_sq_add_sin_sq ((N c : ℝ) * t)
  let W : ℝ → Fin m → ℝ → EuclideanSpace ℝ (Fin 3) := fun u c t =>
    Real.cos (φ c t) • vertical + Real.sin (φ c t) • ((1 - u) •
      (!₂[Real.cos ((N c : ℝ) * t), Real.sin ((N c : ℝ) * t), 0] : EuclideanSpace ℝ (Fin 3)) +
        u • Knot.cross (deriv (L c) t) vertical)
  have hWper : ∀ u c, Periodic (W u c) (2 * Real.pi) := fun u c t => by
    have hd : deriv (L c) (t + 2 * Real.pi) = deriv (L c) t := by
      have e : (fun s => L c (s + 2 * Real.pi)) = L c := funext (L.periodic c)
      rw [← deriv_comp_add_const, e]
    have hNt : (N c : ℝ) * (t + 2 * Real.pi) =
        (N c : ℝ) * t + ((N c : ℕ) : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    simp only [W, hd, hφk, hNt, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have hW : ∀ c, ContDiff ℝ ∞ fun p : ℝ × ℝ => W p.1 c p.2 := fun c => by
    have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (L c) p.2 :=
      ((contDiff_infty_iff_deriv.1 (L.contDiff c)).2).comp contDiff_snd
    have hNt : ContDiff ℝ ∞ fun p : ℝ × ℝ => (N c : ℝ) * p.2 := contDiff_const.mul contDiff_snd
    have hrad : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        (!₂[Real.cos ((N c : ℝ) * p.2), Real.sin ((N c : ℝ) * p.2), 0] :
          EuclideanSpace ℝ (Fin 3)) := by
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i
      · simpa [Function.comp_def] using Real.contDiff_cos.comp hNt
      · simpa [Function.comp_def] using Real.contDiff_sin.comp hNt
      · simpa using contDiff_const
    exact ((Real.contDiff_cos.comp ((hφ c).comp contDiff_snd)).smul contDiff_const).add
      ((Real.contDiff_sin.comp ((hφ c).comp contDiff_snd)).smul
        (((contDiff_const.sub contDiff_fst).smul hrad).add
          (contDiff_fst.smul (Knot.contDiff_cross hd contDiff_const))))
  have hWnt : ∀ u ∈ Icc (0 : ℝ) 1, ∀ c t (a : ℝ), W u c t ≠ a • deriv (L c) t :=
    fun u hu c t a => turned_combination_ne_smul hu.1 hu.2 (hT c t) _ a
  have hWs : ∀ u c, ContDiff ℝ ∞ (W u c) := fun u c =>
    ContDiff.comp (g := fun p : ℝ × ℝ => W p.1 c p.2) (f := fun t => (u, t)) (hW c)
      (contDiff_const.prodMk contDiff_id)
  let K₀ := Knot.FramedLink.withFraming L (W 0) (hWs 0) (hWper 0)
    (hWnt 0 (left_mem_Icc.2 zero_le_one))
  let K₁ := Knot.FramedLink.withFraming L (W 1) (hWs 1) (hWper 1)
    (hWnt 1 (right_mem_Icc.2 zero_le_one))
  have h01 : K₀.IsotopicB K₁ := Knot.FramedLink.isotopic_of_family _ _ (fun _ c => L c) W
    (fun c => (L.contDiff c).comp contDiff_snd) hW (fun _ _ c => L.periodic c)
    (fun _ _ c t => L.deriv_ne_zero c t) (fun _ _ _ _ _ _ h => L.injective h)
    (fun u _ => hWper u) hWnt (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  have hv : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = vertical := by
    ext j
    fin_cases j <;> simp [vertical]
  refine ⟨K₀, rfl, fun c t => ?_, h01.trans
    ((Braid.upright L hb).isotopic_twist_of_framing_eq K₁ (fun _ _ => rfl) hφ k hφk fun c t => ?_)⟩
  · show W 0 c t = _
    ext j
    fin_cases j <;> simp [W, turnField, vertical]
  · show W 1 c t = Real.cos _ • EuclideanSpace.single 2 1 +
      Real.sin _ • Knot.cross _ (EuclideanSpace.single 2 1)
    simp [W, hv]

/-- A twisted closed braid has the class of the squashed strands with a field that gains as
many turns in all. -/
theorem exists_mk_ofFramedLink_twist_eq {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h₀ : IsClosedBraidFrom w f L₀) (hb : Braid.IsBraided L₀) (k : Fin m → ℤ) :
    ∃ K : Fin n → ℤ, ∑ a, K a = ∑ c, k c ∧
      Quot.mk _ (ofFramedLink ((Braid.upright L₀ hb).twist k)) =
        turnedClass mem_interior_univ (isConfLoop_strandPos w)
          (isTurning_stdTurning (strandPerm w) K) := by
  have hc := isConfLoop_strandPos w
  let r : Fin n → ℝ → ℝ := fun a θ => (strandPos w a θ).1
  let z₀ : Fin n → ℝ → ℝ := fun a θ => (strandPos w a θ).2
  let L₁ := strandLink (strandPerm w) (squashPos r z₀) f h₀.1 (contDiff_squashPos hc)
    (squashPos_add_two_pi hc) (squashPos_injective hc) (squashPos_pos hc)
  have hb₁ : Braid.IsBraided L₁ := Braid.ClosedBraid.isBraided_of_strands _ (squashPos r z₀)
    (contDiff_squashPos hc) (squashPos_pos hc) f L₁ fun _ _ => rfl
  have hiso : (Braid.upright L₁ hb₁).IsotopicB (Braid.upright L₀ hb) :=
    Braid.ClosedBraid.upright_isotopic_of_confHomotopic (confHomotopic_squash hc).symm f h₀.1 L₁ L₀
      hb₁ hb (fun _ _ => rfl) h₀.2
  let K : Fin n → ℤ := fun a => ∑ c, if f c = a then k c else 0
  have hα : IsTurning (strandPerm w) K (stdTurning (strandPerm w) K) := isTurning_stdTurning _ K
  have hp := fun c => Braid.ClosedBraid.minimalPeriod_pos (strandPerm w) (f c)
  obtain ⟨K₀, hK₀, hfr, hiso₀⟩ := exists_turned_isotopicB_twist L₁ hb₁
    (P := fun c => squashPos r z₀ (f c)) (fun c => contDiff_squashPos hc (f c))
    (fun c => squashPos_pos hc (f c)) hp (fun c => funext fun t => rfl)
    (φ := fun c t => stdTurning (strandPerm w) K (f c) (minimalPeriod (strandPerm w) (f c) * t))
    (fun c => (hα.contDiff (f c)).comp (contDiff_const.mul contDiff_id)) (k := k) fun c t => by
      rw [mul_add, hα.shift_nat, Braid.ClosedBraid.pow_minimalPeriod_apply]
      simp only [K]
      rw [sum_range_turns h₀.1 k c]
  rw [← mk_ofFramedLink_eq_of_isotopicB (hiso₀.trans (hiso.twist k))]
  have hpts : (ofFramedLink K₀).1.points = turnedPoints r z₀ (stdTurning (strandPerm w) K) := by
    rw [points_ofFramedLink, ← points_turnedCurves hc hα h₀.1]
    have h0 : (⋃ i : Fin 0, framedPointsOn
        ((turnedCurves (strandPerm w) r z₀ (stdTurning (strandPerm w) K) f).2.2.1 i).1
        ((turnedCurves (strandPerm w) r z₀ (stdTurning (strandPerm w) K) f).2.2.1 i).2
          (Icc 0 1)) = ∅ := by simp
    show _ = (⋃ i : Fin 0, _) ∪ (⋃ j : Fin m, _)
    rw [h0, empty_union]
    refine iUnion_congr fun c => ?_
    refine Eq.trans ?_ ((framedPointsOn_comp_mul (fun θ => cyl (squashPos r z₀ (f c) θ) θ)
      (turnedFrame (stdTurning (strandPerm w) K) (f c)) (turnSpeed_pos _ (f c))).symm)
    refine Eq.trans ?_ (framedPointsOn_comp_mul (fun θ => cyl (squashPos r z₀ (f c) θ) θ)
      (turnedFrame (stdTurning (strandPerm w) K) (f c)) (Nat.cast_pos.2 (hp c)))
    have e : K₀.toFun c = L₁ c := by rw [← hK₀]
    rw [e, funext (hfr c)]
    rfl
  refine ⟨K, ?_, mk_eq_turnedClass hc hα hpts⟩
  simp only [K]
  rw [Finset.sum_comm]
  simp

/-- **A twisted closed braid** is `(x v⁻¹)` to the number of twists times the closure of its
braid. -/
theorem proj_ofFramedLink_twist {R : Type*} [CommRing R] (x v : Rˣ) (z : R)
    {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h₀ : IsClosedBraidFrom w f L₀) (hb : Braid.IsBraided L₀) (k : Fin m → ℤ) :
    ClosedSkein.proj univ x v z (Finsupp.single
        (Quot.mk _ (ofFramedLink ((Braid.upright L₀ hb).twist k))) 1) =
      (((x * v⁻¹) ^ (∑ c, k c) : Rˣ) : R) • ClosedSkein.proj univ x v z (Finsupp.single
        (braidClass mem_interior_univ (BraidGroup.mk n (FreeGroup.mk w))) 1) := by
  obtain ⟨K, hK, e⟩ := exists_mk_ofFramedLink_twist_eq h₀ hb k
  rw [e, proj_turnedClass, braidClass_mk, hK]
  rfl

end Homfly
