/-
The Jucys–Murphy elements of a tower commute with the levels below.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.TowerKernel

/-!
# Jucys–Murphy elements and the levels below

* `TubaWenzl.Tower.g_mul_g`: the square of a crossing.
* `TubaWenzl.Tower.jm_add_two`: the recursion of the Jucys–Murphy elements two levels at a time.
* `TubaWenzl.Tower.commute_jm_incl`: the last Jucys–Murphy element commutes with the level below,
  when the generators generate this level; no division by `q - q⁻¹` is used.
-/

namespace TubaWenzl.Tower

universe u v

variable {k : Type u} [Field k] {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)]
  [∀ n, Algebra k (A n)] (T : Tower P A)

/-- The square of a crossing. -/
theorem g_mul_g (n : ℕ) :
    (T.g n : A (n + 2)) * T.g n =
      1 + P.eta • (T.g n : A (n + 2)) - (P.eta * (P.r : k)⁻¹) • T.e n := by
  have h := congrArg ((T.g n : A (n + 2)) * ·) (T.skein n)
  simp only [mul_sub, Units.mul_inv, mul_smul_comm, mul_one, T.g_mul_e n] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  module

/-- The Jucys–Murphy element two levels up, in terms of the one below. -/
theorem jm_add_two (n : ℕ) :
    T.jm (n + 2) = (T.g (n + 1) : A (n + 3)) * (T.incl (n + 2) (T.g n) *
      T.incl (n + 2) (T.incl (n + 1) (T.jm n)) * T.incl (n + 2) (T.g n)) * T.g (n + 1) +
        ((T.g (n + 1) : A (n + 3)) * T.incl (n + 2) (T.g n) * T.g (n + 1) + T.g (n + 1)) -
        (P.r : k)⁻¹ • ((T.g (n + 1) : A (n + 3)) * T.incl (n + 2) (T.e n) * T.g (n + 1) +
          T.e (n + 1)) := by
  rw [jm, jm, map_add, map_mul, map_mul, mul_sub, mul_sub, mul_one, mul_one, map_sub,
    T.g_mul_e, T.g_mul_e, map_smul, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm,
    smul_mul_assoc]
  module

/-- The cup over a cap before the last commutes with the Jucys–Murphy element. -/
theorem commute_jm_e (n : ℕ) : Commute (T.jm (n + 2)) (T.incl (n + 2) (T.e n)) := by
  have hY : Commute (T.e (n + 1)) (T.incl (n + 2) (T.incl (n + 1) (T.jm n))) :=
    T.commute_e (n + 1) _
  have hge := T.g_g_e n
  have hge' := T.g_g_e' n
  have heg := T.e_g_g n
  have heg' := T.e_g_g' n
  have hege := T.e_g_e' n
  have hg1 := T.g_mul_e (n + 1)
  have hg2 := T.e_mul_g (n + 1)
  rw [Commute, SemiconjBy, jm_add_two]
  set g := (T.g (n + 1) : A (n + 3))
  set h := T.incl (n + 2) (T.g n : A (n + 2))
  set e := T.e (n + 1)
  set e' := T.incl (n + 2) (T.e n)
  set Y := T.incl (n + 2) (T.incl (n + 1) (T.jm n))
  have r : (P.r : k)⁻¹ * P.r = 1 := inv_mul_cancel₀ P.r.ne_zero
  have left : g * (h * Y * h) * g * e' = e' * e * Y * e' := by
    calc g * (h * Y * h) * g * e' = g * h * Y * (h * g * e') := by simp only [mul_assoc]
      _ = g * h * (Y * e) * e' := by rw [hge]; simp only [mul_assoc]
      _ = g * h * (e * Y) * e' := by rw [hY.eq]
      _ = (g * h * e) * Y * e' := by simp only [mul_assoc]
      _ = e' * e * Y * e' := by rw [hge']
  have right : e' * (g * (h * Y * h) * g) = e' * e * Y * e' := by
    calc e' * (g * (h * Y * h) * g) = (e' * g * h) * Y * (h * g) := by simp only [mul_assoc]
      _ = e' * (e * Y) * (h * g) := by rw [heg]; simp only [mul_assoc]
      _ = e' * (Y * e) * (h * g) := by rw [hY.eq]
      _ = e' * Y * (e * h * g) := by simp only [mul_assoc]
      _ = e' * (Y * e) * e' := by rw [heg']; simp only [mul_assoc]
      _ = e' * (e * Y) * e' := by rw [hY.eq]
      _ = e' * e * Y * e' := by simp only [mul_assoc]
  have l1 : g * h * g * e' = (P.r : k)⁻¹ • (e * e') := by
    calc g * h * g * e' = g * (h * g * e') := by simp only [mul_assoc]
      _ = (g * e) * e' := by rw [hge, mul_assoc]
      _ = (P.r : k)⁻¹ • (e * e') := by rw [hg1, smul_mul_assoc]
  have l2 : g * e' * g * e' = (P.r : k) • (g * e') := by
    rw [mul_assoc g e' g, mul_assoc, hege, mul_smul_comm]
  have l3 : e' * (g * h * g) = (P.r : k)⁻¹ • (e' * e) := by
    calc e' * (g * h * g) = (e' * g * h) * g := by simp only [mul_assoc]
      _ = e' * (e * g) := by rw [heg, mul_assoc]
      _ = (P.r : k)⁻¹ • (e' * e) := by rw [hg2, mul_smul_comm]
  have l4 : e' * (g * e' * g) = (P.r : k) • (e' * g) := by
    rw [← mul_assoc, ← mul_assoc, hege, smul_mul_assoc]
  simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
    left, right, l1, l2, l3, l4, smul_smul, r, one_smul]
  abel

/-- The crossing before the last commutes with the Jucys–Murphy element. -/
theorem commute_jm_g (n : ℕ) : Commute (T.jm (n + 2)) (T.incl (n + 2) (T.g n : A (n + 2))) := by
  have hY : Commute (T.g (n + 1) : A (n + 3)) (T.incl (n + 2) (T.incl (n + 1) (T.jm n))) :=
    T.commute_g (n + 1) _
  have b := T.braid n
  have hge := T.g_g_e n
  have hge' := T.g_g_e' n
  have heg := T.e_g_g n
  have heg' := T.e_g_g' n
  have hee := T.e_g_e n
  have hgg := T.g_mul_g (n + 1)
  rw [Commute, SemiconjBy, jm_add_two]
  set g := (T.g (n + 1) : A (n + 3))
  set h := T.incl (n + 2) (T.g n : A (n + 2))
  set e := T.e (n + 1)
  set e' := T.incl (n + 2) (T.e n)
  set Y := T.incl (n + 2) (T.incl (n + 1) (T.jm n))
  have r : (P.r : k)⁻¹ * P.r = 1 := inv_mul_cancel₀ P.r.ne_zero
  have h1 : g * (h * Y * h) * g * h = h * (g * (h * Y * h) * g) := by
    calc g * (h * Y * h) * g * h = g * h * Y * (h * g * h) := by simp only [mul_assoc]
      _ = g * h * (Y * g) * (h * g) := by rw [b]; simp only [mul_assoc]
      _ = g * h * (g * Y) * (h * g) := by rw [hY.eq]
      _ = (g * h * g) * Y * (h * g) := by simp only [mul_assoc]
      _ = h * g * h * Y * (h * g) := by rw [b]
      _ = h * (g * (h * Y * h) * g) := by simp only [mul_assoc]
  have h2 : g * h * g * h =
      h * g + P.eta • (g * h * g) - (P.eta * (P.r : k)⁻¹) • (e * e') := by
    calc g * h * g * h = g * (h * g * h) := by simp only [mul_assoc]
      _ = (g * g) * (h * g) := by rw [b]; simp only [mul_assoc]
      _ = h * g + P.eta • (g * (h * g)) - (P.eta * (P.r : k)⁻¹) • (e * h * g) := by
        rw [hgg]; simp only [sub_mul, add_mul, one_mul, smul_mul_assoc, mul_assoc]
      _ = _ := by rw [heg', mul_assoc g h g]
  have h3 : h * (g * h * g) =
      g * h + P.eta • (g * h * g) - (P.eta * (P.r : k)⁻¹) • (e' * e) := by
    calc h * (g * h * g) = (h * g * h) * g := by simp only [mul_assoc]
      _ = (g * h) * (g * g) := by rw [b]; simp only [mul_assoc]
      _ = g * h + P.eta • (g * h * g) - (P.eta * (P.r : k)⁻¹) • (g * h * e) := by
        rw [hgg]; simp only [mul_sub, mul_add, mul_one, mul_smul_comm, mul_assoc]
      _ = _ := by rw [hge']
  have h4 : g * e' * g * h = h * e + P.eta • (e' * e) - P.eta • e := by
    calc g * e' * g * h = g * (e' * g * h) := by simp only [mul_assoc]
      _ = (g * g) * (h * e) := by rw [heg, ← hge']; simp only [mul_assoc]
      _ = h * e + P.eta • (g * h * e) - (P.eta * (P.r : k)⁻¹) • (e * h * e) := by
        rw [hgg]; simp only [sub_mul, add_mul, one_mul, smul_mul_assoc, mul_assoc]
      _ = _ := by rw [hge', hee, smul_smul, mul_assoc, r, mul_one]
  have h5 : h * (g * e' * g) = e * h + P.eta • (e * e') - P.eta • e := by
    calc h * (g * e' * g) = (h * g * e') * g := by simp only [mul_assoc]
      _ = (e * h) * (g * g) := by rw [hge, ← heg']; simp only [mul_assoc]
      _ = e * h + P.eta • (e * h * g) - (P.eta * (P.r : k)⁻¹) • (e * h * e) := by
        rw [hgg]; simp only [mul_sub, mul_add, mul_one, mul_smul_comm, mul_assoc]
      _ = _ := by rw [heg', hee, smul_smul, mul_assoc, r, mul_one]
  simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, h1, h2, h3, h4, h5]
  module

/-- The last Jucys–Murphy element commutes with the generators of the level below. -/
theorem commute_jm_gAt_eAt : ∀ {n i : ℕ}, i + 2 ≤ n →
    Commute (T.jm n) (T.incl n (T.gAt n i : A n)) ∧ Commute (T.jm n) (T.incl n (T.eAt n i)) := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro i hi
    rcases eq_or_ne (i + 1) n with h | h
    · subst h
      rw [gAt_last, eAt_last]
      exact ⟨T.commute_jm_g i, T.commute_jm_e i⟩
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [T.coe_gAt_succ (show i + 2 ≤ n + 1 by omega), T.eAt_succ (show i + 2 ≤ n + 1 by omega),
        jm]
      have key : ∀ x : A (n + 1), Commute (T.jm (n + 1)) (T.incl (n + 1) x) →
          Commute ((T.g (n + 1) : A (n + 3)) * T.incl (n + 2) (T.jm (n + 1)) * T.g (n + 1) +
            (T.g (n + 1) : A (n + 3)) * (1 - T.e (n + 1)))
            (T.incl (n + 2) (T.incl (n + 1) x)) := fun x hx =>
        (((T.commute_g (n + 1) x).mul_left (hx.map (T.incl (n + 2)))).mul_left
          (T.commute_g (n + 1) x)).add_left
          ((T.commute_g (n + 1) x).mul_left ((Commute.one_left _).sub_left (T.commute_e (n + 1) x)))
      exact ⟨key _ (ih (show i + 2 ≤ n + 1 by omega)).1, key _ (ih (show i + 2 ≤ n + 1 by omega)).2⟩

/-- The last Jucys–Murphy element commutes with the level below, when this level is reached by
the generators. -/
theorem commute_jm_incl {n : ℕ} (hgen : Function.Surjective (T.genHom n)) (a : A n) :
    Commute (T.jm n) (T.incl n a) := by
  obtain ⟨y, rfl⟩ := hgen a
  induction y using BWMAlgebra.induction with
  | halg c => rw [AlgHom.commutes, AlgHom.commutes]; exact Algebra.commute_algebraMap_right c _
  | hg i => rw [genHom_g]; exact (T.commute_jm_gAt_eAt (by omega)).1
  | hginv i =>
    have h : Units.map ((T.genHom n).toRingHom.toMonoidHom) (BWMAlgebra.g P.r P.d (-P.eta) i) =
        T.gAt n i := Units.ext (T.genHom_g n i)
    have h' := congrArg Units.val (congrArg (·⁻¹) h)
    rw [show T.genHom n ((BWMAlgebra.g P.r P.d (-P.eta) i)⁻¹ :
      (BWMAlgebra k P.r P.d (-P.eta) n)ˣ) = _ from h']
    exact Commute.units_inv_right (u := Units.map (T.incl n).toRingHom.toMonoidHom (T.gAt n i))
      (T.commute_jm_gAt_eAt (by omega)).1
  | he i => rw [genHom_e]; exact (T.commute_jm_gAt_eAt (by omega)).2
  | hadd x y hx hy => rw [map_add, map_add]; exact hx.add_right hy
  | hmul x y hx hy => rw [map_mul, map_mul]; exact hx.mul_right hy

end TubaWenzl.Tower
