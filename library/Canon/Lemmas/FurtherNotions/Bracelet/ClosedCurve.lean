/-
Closed curves as periodic functions: free homotopies and the classes of their turns.
-/
import Canon.Lemmas.Skein.Homotopy.TraceTrack
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Closed curves and their turns

A closed curve is given by a function on the line with the period `1`.  One turn of it has a class
of paths, its track.

* `FurtherNotions.Bracelet.exists_periodic_homotopy`: closed curves whose turns are homotopic loops are
  freely homotopic.
* `FurtherNotions.Bracelet.exists_trans_track_eq`: the turns of freely homotopic closed curves are
  conjugate.
* `FurtherNotions.Bracelet.fromPath_track_pow`: the class of `k` turns.
-/

open Set Function Topology Path.Homotopic.Quotient FundamentalGroup

namespace FurtherNotions.Bracelet

variable {X : Type*} [TopologicalSpace X]

/-- Closed curves are freely homotopic if one turn of the first and one turn of the second are
homotopic loops. -/
theorem exists_periodic_homotopy {c d : C(ℝ, X)} (hc : Periodic c 1) (hd : Periodic d 1) {a b : ℝ}
    {x : X} (h1 : c a = x) (h2 : c (a + 1) = x) (h3 : d b = x) (h4 : d (b + 1) = x)
    (h : track c a (a + 1) h1 h2 = track d b (b + 1) h3 h4) :
    ∃ F : ℝ × ℝ → X, Continuous F ∧ (∀ θ, F (0, θ) = c θ) ∧ (∀ θ, F (1, θ) = d (θ + (b - a))) ∧
      ∀ r, Periodic (fun θ => F (r, θ)) 1 := by
  let γ : ∀ r : ℝ, Path r (r + 1) := fun r =>
    ⟨⟨fun u : unitInterval => r + (u : ℝ), by fun_prop⟩, by simp, by simp⟩
  rw [← mk_push c h1 h2 (γ a), ← mk_push d h3 h4 (γ b)] at h
  obtain ⟨K⟩ := Path.Homotopic.Quotient.eq.1 h
  have hpr : ∀ {y : ℝ}, y ∈ Icc (0 : ℝ) 1 →
      ((projIcc 0 1 zero_le_one y : unitInterval) : ℝ) = y := fun hy => by rw [projIcc_of_mem _ hy]
  have hfr : ∀ θ : ℝ, Int.fract (θ - a) ∈ Icc (0 : ℝ) 1 := fun θ =>
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨fun p => K (projIcc 0 1 zero_le_one p.1, projIcc 0 1 zero_le_one (Int.fract (p.2 - a))),
    ?_, fun θ => ?_, fun θ => ?_, fun r θ => ?_⟩
  · refine ContinuousOn.comp_fract (f := fun (p : ℝ × ℝ) (y : ℝ) =>
      K (projIcc 0 1 zero_le_one p.1, projIcc 0 1 zero_le_one y)) (Continuous.continuousOn ?_)
      (by fun_prop) fun p => ?_
    · exact K.continuous.comp ((continuous_projIcc.comp (by fun_prop)).prodMk
        (continuous_projIcc.comp (by fun_prop)))
    · rw [projIcc_left, projIcc_right]
      exact (K.source _).trans (K.target _).symm
  · dsimp only
    rw [projIcc_left]
    refine (K.apply_zero _).trans ?_
    change c (a + (projIcc 0 1 zero_le_one (Int.fract (θ - a)) : unitInterval)) = c θ
    rw [hpr (hfr θ), ← Int.self_sub_floor, ← hc.sub_int_mul_eq (x := θ) ⌊θ - a⌋]
    congr 1
    ring
  · dsimp only
    rw [projIcc_right]
    refine (K.apply_one _).trans ?_
    change d (b + (projIcc 0 1 zero_le_one (Int.fract (θ - a)) : unitInterval)) = _
    rw [hpr (hfr θ), ← Int.self_sub_floor, ← hd.sub_int_mul_eq (x := θ + (b - a)) ⌊θ - a⌋]
    congr 1
    ring
  · dsimp only
    rw [show θ + 1 - a = θ - a + 1 by ring, Int.fract_add_one]

/-- Two maps from simply connected spaces have the same track along two curves on which they
agree. -/
theorem track_eq_of_forall {Y Z : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    [TopologicalSpace Z] [SimplyConnectedSpace Z] {F : C(Y, X)} {G : C(Z, X)} {φ : ℝ → Y}
    {ψ : ℝ → Z} (hφ : Continuous φ) (hψ : Continuous ψ) {a b : Y} {a' b' : Z} (ha : φ 0 = a)
    (hb : φ 1 = b) (ha' : ψ 0 = a') (hb' : ψ 1 = b') {x y : X} (hx : F a = x) (hy : F b = y)
    (hx' : G a' = x) (hy' : G b' = y)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, F (φ u) = G (ψ u)) :
    track F a b hx hy = track G a' b' hx' hy' :=
  track_eq_track F G hx hy hx' hy'
    ⟨⟨fun u : unitInterval => φ u, by fun_prop⟩, by simpa using ha, by simpa using hb⟩
    ⟨⟨fun u : unitInterval => ψ u, by fun_prop⟩, by simpa using ha', by simpa using hb'⟩
    fun u => h u u.2

/-- The class of `k` turns of a closed curve is the `k`-th power of the class of one turn. -/
theorem fromPath_track_pow {f : C(ℝ, X)} (hper : Periodic f 1) {x : X} (h0 : f 0 = x) (h1 : f 1 = x)
    (k : ℕ) (hk : f k = x) :
    fromPath (track f 0 1 h0 h1) ^ k = fromPath (track f 0 k h0 hk) := by
  induction k with
  | zero =>
    have h2 : ∀ r (_ : r = 0) (h : f r = x), track f 0 r h0 h = Path.Homotopic.Quotient.refl x := by
      rintro r rfl h
      exact track_self f h
    rw [h2 _ Nat.cast_zero]
    rfl
  | succ k ih =>
    have hk' : f k = x := by rw [← h0, ← hper.nat_mul_eq k, mul_one]
    have h2 : track f 0 1 h0 h1 = track f k ((k + 1 : ℕ) : ℝ) hk' hk :=
      track_eq_of_forall (φ := fun u => u) (ψ := fun u => k + u) (by fun_prop) (by fun_prop) rfl rfl
        (by simp) (by simp) _ _ _ _ fun u _ => by
          rw [← hper.nat_mul k u, mul_one, add_comm]
    rw [pow_succ', ih hk', h2]
    exact track_trans f h0 hk' hk

/-- The loops at the two ends of a free homotopy are conjugate. -/
theorem exists_trans_track_eq {F : C(ℝ × ℝ, X)} (hF : ∀ r ∈ Icc (0 : ℝ) 1, F (r, 0) = F (r, 1))
    {f g : C(ℝ, X)} (hf : ∀ u ∈ Icc (0 : ℝ) 1, F (0, u) = f u)
    (hg : ∀ u ∈ Icc (0 : ℝ) 1, F (1, u) = g u) {x y : X} (h1 : f 0 = x) (h2 : f 1 = x)
    (h3 : g 0 = y) (h4 : g 1 = y) :
    ∃ q : Path.Homotopic.Quotient x y,
      (track f 0 1 h1 h2).trans q = q.trans (track g 0 1 h3 h4) := by
  have l0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have l1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e1 : F (0, 0) = x := (hf 0 l0).trans h1
  have e2 : F (0, 1) = x := (hf 1 l1).trans h2
  have e3 : F (1, 0) = y := (hg 0 l0).trans h3
  have e4 : F (1, 1) = y := (hg 1 l1).trans h4
  refine ⟨track F (0, 0) (1, 0) e1 e3, ?_⟩
  have t1 : track f 0 1 h1 h2 = track F (0, 0) (0, 1) e1 e2 :=
    track_eq_of_forall (φ := fun u => u) (ψ := fun u => (0, u)) (by fun_prop) (by fun_prop) rfl rfl
      rfl rfl _ _ _ _ fun u hu => (hf u hu).symm
  have t2 : track g 0 1 h3 h4 = track F (1, 0) (1, 1) e3 e4 :=
    track_eq_of_forall (φ := fun u => u) (ψ := fun u => (1, u)) (by fun_prop) (by fun_prop) rfl rfl
      rfl rfl _ _ _ _ fun u hu => (hg u hu).symm
  have t3 : track F (0, 0) (1, 0) e1 e3 = track F (0, 1) (1, 1) e2 e4 :=
    track_eq_of_forall (φ := fun u => (u, 0)) (ψ := fun u => (u, 1)) (by fun_prop) (by fun_prop) rfl
      rfl rfl rfl _ _ _ _ fun u hu => hF u hu
  rw [t1, t2, track_trans, t3, track_trans]

end FurtherNotions.Bracelet
