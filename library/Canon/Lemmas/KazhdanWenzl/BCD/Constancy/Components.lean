/-
The parts of the elements of a level of a tower along the idempotents of a corner rule.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.CornerRule
import Canon.Lemmas.KazhdanWenzl.BCD.JucysMurphy
import Mathlib.Tactic.Module

/-!
# Parts of elements along a corner rule

An element that factors through the idempotent of a vertex becomes, one level up, the sum of
parts that factor through the idempotents of the neighbours and are eigenvectors of the
Jucys–Murphy element; two operations, which use only the tower operations and the trace, remove
one of the parts.

* `TubaWenzl.Tower.CornerRule.IsSplit`: a decomposition into parts.
* `TubaWenzl.Tower.CornerRule.exists_isSplit`: the decomposition one level up.
* `TubaWenzl.Tower.CornerRule.IsSplit.erase_of_sandwich`, `IsSplit.erase_of_jm`: the two
  operations.
* `TubaWenzl.Tower.CornerRule.exists_back_part`: through a cup over a cap an element factors
  through the same vertex two levels up.
-/

namespace TubaWenzl.Tower

universe u v

variable {k : Type u} [Field k] {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)]
  [∀ n, Algebra k (A n)] {T : Tower P A} {Γ : WalkRule P} (K : T.CornerRule Γ)

namespace CornerRule

/-- The splitting of a step, normalised on both sides. -/
theorem exists_step_normal {n : ℕ} {a : Γ.V} (h : Γ.AtLevel n a) :
    ∃ u v : Γ.V → A (n + 1),
      (∀ b ∈ Γ.nbr a, v b * u b = K.unit (n + 1) b ∧ T.incl n (K.unit n a) * u b = u b ∧
          u b * K.unit (n + 1) b = u b ∧ K.unit (n + 1) b * v b = v b ∧
          v b * T.incl n (K.unit n a) = v b ∧ T.jm n * u b = Γ.val a b • u b) ∧
        ∑ b ∈ Γ.nbr a, u b * v b = T.incl n (K.unit n a) := by
  obtain ⟨u, v, huv, hsum⟩ := K.step h
  refine ⟨fun b => u b * K.unit (n + 1) b, v, fun b hb => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := huv b hb
    have hu := K.mul_self (h.succ hb)
    refine ⟨by rw [← mul_assoc, h1, hu], by rw [← mul_assoc, h2], by rw [mul_assoc, hu], h3, ?_,
      by rw [← mul_assoc, h4, smul_mul_assoc]⟩
    have h0 : ∀ c ∈ Γ.nbr a, c ≠ b → v b * (u c * v c) = 0 := fun c hc hne => by
      rw [← h3, ← (huv c hc).2.2.1,
        show K.unit (n + 1) b * v b * (u c * (K.unit (n + 1) c * v c)) =
          K.unit (n + 1) b * (v b * u c) * K.unit (n + 1) c * v c by simp only [mul_assoc],
        K.corner_ne (h.succ hb) (h.succ hc) (Ne.symm hne), zero_mul]
    rw [← hsum, Finset.mul_sum, Finset.sum_eq_single_of_mem b hb h0, ← mul_assoc, h1, h3]
  · rw [← hsum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [mul_assoc, (huv b hb).2.2.1]

/-- Elements through two different idempotents of a level do not meet. -/
theorem part_mul_part_eq_zero {n : ℕ} {a b : Γ.V} (ha : Γ.AtLevel n a) (hb : Γ.AtLevel n b)
    (hab : a ≠ b) (x y c x' y' : A n) :
    x * K.unit n a * y * c * (x' * K.unit n b * y') = 0 := by
  rw [show x * K.unit n a * y * c * (x' * K.unit n b * y') =
      x * (K.unit n a * (y * c * x') * K.unit n b) * y' by simp only [mul_assoc],
    K.corner_ne ha hb hab, mul_zero, zero_mul]

/-- A nonzero element through an idempotent has an inverse at the idempotent, and the trace of
the idempotent is not zero. -/
theorem exists_inverse (hnd : T.IsNondegenerate) {n : ℕ} {a : Γ.V} (h : Γ.AtLevel n a)
    {x y : A n} (hne : x * K.unit n a * y ≠ 0) :
    (∃ w, K.unit n a * (y * w * x) * K.unit n a = K.unit n a) ∧
      T.trace n (K.unit n a) ≠ 0 := by
  obtain ⟨w, hw⟩ := not_forall.1 (mt (hnd.2.2 n _) hne)
  obtain ⟨l, hl⟩ := K.corner h (y * w * x)
  have e : T.trace n (x * K.unit n a * y * w) = l • T.trace n (K.unit n a) := by
    calc T.trace n (x * K.unit n a * y * w)
        = T.trace n (x * (K.unit n a * (y * w))) := by simp only [mul_assoc]
      _ = T.trace n (K.unit n a * (K.unit n a * (y * w * x))) := by
        rw [hnd.2.1, ← mul_assoc (K.unit n a) (K.unit n a), K.mul_self h]
        simp only [mul_assoc]
      _ = T.trace n (K.unit n a * (y * w * x) * K.unit n a) := hnd.2.1 n _ _
      _ = l • T.trace n (K.unit n a) := by rw [hl, map_smul]
  rw [e] at hw
  obtain ⟨hl0, ht⟩ : l ≠ 0 ∧ T.trace n (K.unit n a) ≠ 0 :=
    ⟨fun h0 => hw (by rw [h0, zero_smul]), fun h0 => hw (by rw [h0, smul_zero])⟩
  refine ⟨⟨l⁻¹ • w, ?_⟩, ht⟩
  rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, hl, inv_smul_smul₀ hl0]

/-- An element through an idempotent that has an inverse there is not zero. -/
theorem part_ne_zero {n : ℕ} {a : Γ.V} (h : Γ.AtLevel n a) {x y w : A n}
    (hw : K.unit n a * (y * w * x) * K.unit n a = K.unit n a) : x * K.unit n a * y ≠ 0 := by
  intro h0
  refine K.ne_zero h ?_
  calc K.unit n a
      = (K.unit n a * (y * w * x) * K.unit n a) * (K.unit n a * (y * w * x) * K.unit n a) := by
        rw [hw, K.mul_self h]
    _ = K.unit n a * y * w * (x * (K.unit n a * K.unit n a) * y) * w * x * K.unit n a := by
        simp only [mul_assoc]
    _ = 0 := by rw [K.mul_self h, h0]; simp

/-- `z` is the sum over `s` of the parts `x b * unit b * y b`, on each of which `J` acts from
the left by the scalar of `b`. -/
structure IsSplit (n : ℕ) (J : A n) (val : Γ.V → k) (s : Finset Γ.V) (x y : Γ.V → A n)
    (z : A n) : Prop where
  /-- The vertices occur at the level. -/
  atLevel : ∀ b ∈ s, Γ.AtLevel n b
  /-- The element is the sum of the parts. -/
  eq_sum : z = ∑ b ∈ s, x b * K.unit n b * y b
  /-- The parts are eigenvectors. -/
  mul_left : ∀ b ∈ s, J * (x b * K.unit n b) = val b • (x b * K.unit n b)

namespace IsSplit

variable {K} {n : ℕ} {J : A n} {val : Γ.V → k} {s : Finset Γ.V} {x y : Γ.V → A n} {z : A n}

/-- An element through a vertex of `s` between two copies of `z` gives a multiple of the part of
that vertex. -/
theorem exists_sandwich (hz : K.IsSplit n J val s x y z) {c : Γ.V} (hc : c ∈ s)
    (x' y' H H' : A n) :
    ∃ l : k, z * H * (x' * K.unit n c * y') * H' * z = l • (x c * K.unit n c * y c) ∧
      (K.unit n c * (y c * H * x') * K.unit n c = K.unit n c →
        K.unit n c * (y' * H' * x c) * K.unit n c = K.unit n c →
        z * H * (x' * K.unit n c * y') * H' * z = x c * K.unit n c * y c) := by
  have hc' := hz.atLevel c hc
  obtain ⟨l, hl⟩ := K.corner hc' (y c * H * x')
  obtain ⟨l', hl'⟩ := K.corner hc' (y' * H' * x c)
  have e1 : z * H * (x' * K.unit n c * y') =
      x c * (K.unit n c * (y c * H * x') * K.unit n c) * y' := by
    rw [hz.eq_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_eq_single_of_mem c hc
      fun b hb hne => K.part_mul_part_eq_zero (hz.atLevel b hb) hc' hne _ _ _ _ _]
    simp only [mul_assoc]
  have e2 : x' * K.unit n c * y' * H' * z =
      x' * (K.unit n c * (y' * H' * x c) * K.unit n c) * y c := by
    rw [hz.eq_sum, Finset.mul_sum, Finset.sum_eq_single_of_mem c hc
      fun b hb hne => K.part_mul_part_eq_zero hc' (hz.atLevel b hb) (Ne.symm hne) _ _ _ _ _]
    simp only [mul_assoc]
  have key : z * H * (x' * K.unit n c * y') * H' * z =
      x c * ((K.unit n c * (y c * H * x') * K.unit n c) *
        (K.unit n c * (y' * H' * x c) * K.unit n c)) * y c := by
    calc z * H * (x' * K.unit n c * y') * H' * z
        = z * H * (x' * K.unit n c * y' * H' * z) := by simp only [mul_assoc]
      _ = z * H * (x' * K.unit n c * ((y' * H' * x c) * K.unit n c * y c)) := by
        rw [e2]; simp only [mul_assoc]
      _ = (z * H * (x' * K.unit n c)) * (K.unit n c * ((y' * H' * x c) * K.unit n c * y c)) := by
        simp only [mul_assoc]
        rw [← mul_assoc (K.unit n c) (K.unit n c), K.mul_self hc']
      _ = _ := by
        have e1' : z * H * (x' * K.unit n c) =
            x c * (K.unit n c * (y c * H * x') * K.unit n c) := by
          rw [hz.eq_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_eq_single_of_mem c hc
            fun b hb hne => by
              simpa using K.part_mul_part_eq_zero (hz.atLevel b hb) hc' hne (x b) (y b) H x' 1]
          simp only [mul_assoc]
        rw [e1']
        simp only [mul_assoc]
  refine ⟨l * l', ?_, fun h h' => ?_⟩
  · rw [key, hl, hl', smul_mul_smul_comm, K.mul_self hc', mul_smul_comm, smul_mul_assoc]
  · rw [key, h, h', K.mul_self hc']

/-- With `p` a multiple of the part of `c` and `f` a trace form, a combination of `z` and `p`
has no part at `c`; the other parts are multiplied by one scalar. -/
theorem erase_of_sandwich [DecidableEq Γ.V] (hz : K.IsSplit n J val s x y z) {c : Γ.V}
    (hc : c ∈ s) {p w : A n} {l : k} (hp : p = l • (x c * K.unit n c * y c))
    (f : A n →ₗ[k] k) :
    K.IsSplit n J val (s.erase c) (fun b => (-f (p * w * p * w)) • x b) y
      (f (z * w * p * w) • p - f (p * w * p * w) • z) := by
  have hzp : z * w * p = l • (x c * K.unit n c * y c * w * (x c * K.unit n c * y c)) := by
    rw [hp, mul_smul_comm, hz.eq_sum, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_eq_single_of_mem c hc
        fun b hb hne => K.part_mul_part_eq_zero (hz.atLevel b hb) (hz.atLevel c hc) hne _ _ _ _ _]
  have hpp : p * w * p = l • (z * w * p) := by
    rw [hzp, hp, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
  refine ⟨fun b hb => hz.atLevel b (Finset.mem_of_mem_erase hb), ?_, fun b hb => ?_⟩
  · have hf : f (p * w * p * w) = l * f (z * w * p * w) := by
      rw [hpp, smul_mul_assoc, map_smul, smul_eq_mul]
    simp only [neg_smul, smul_mul_assoc, neg_mul, Finset.sum_neg_distrib, ← Finset.smul_sum]
    rw [Finset.sum_erase_eq_sub hc, ← hz.eq_sum, hf, hp]
    module
  · rw [smul_mul_assoc, mul_smul_comm, hz.mul_left b (Finset.mem_of_mem_erase hb), smul_comm]

/-- `J` minus the scalar of `c` removes the part of `c`. -/
theorem erase_of_jm [DecidableEq Γ.V] (hz : K.IsSplit n J val s x y z) (c : Γ.V) :
    K.IsSplit n J val (s.erase c) (fun b => (val b - val c) • x b) y
      (J * z - val c • z) := by
  refine ⟨fun b hb => hz.atLevel b (Finset.mem_of_mem_erase hb), ?_, fun b hb => ?_⟩
  · rw [Finset.sum_erase _ (by simp), hz.eq_sum, Finset.mul_sum, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← mul_assoc J, hz.mul_left b hb]
    simp only [smul_mul_assoc, sub_smul, sub_mul]
  · rw [smul_mul_assoc, mul_smul_comm, hz.mul_left b (Finset.mem_of_mem_erase hb), smul_comm]

end IsSplit

/-- One level up an element through the idempotent of a vertex is the sum of eigenvector parts
through the neighbours; if it is not zero, none of these is. -/
theorem exists_isSplit (hgen : ∀ n, Function.Surjective (T.genHom n)) {n : ℕ} {a : Γ.V}
    (h : Γ.AtLevel n a) (x y : A n) :
    ∃ x' y' : Γ.V → A (n + 1),
      K.IsSplit (n + 1) (T.jm n) (Γ.val a) (Γ.nbr a) x' y' (T.incl n (x * K.unit n a * y)) ∧
        ((∃ w, K.unit n a * (y * w * x) * K.unit n a = K.unit n a) →
          ∀ b ∈ Γ.nbr a, x' b * K.unit (n + 1) b * y' b ≠ 0) := by
  obtain ⟨u, v, huv, hsum⟩ := K.exists_step_normal h
  refine ⟨fun b => T.incl n x * u b, fun b => v b * T.incl n y,
    ⟨fun b hb => h.succ hb, ?_, fun b hb => ?_⟩, ?_⟩
  · rw [map_mul, map_mul, ← hsum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    conv_lhs => rw [← (huv b hb).2.2.1]
    simp only [mul_assoc]
  · obtain ⟨-, -, h3, -, -, h6⟩ := huv b hb
    rw [mul_assoc, h3, ← mul_assoc, (T.commute_jm_incl (hgen n) x).eq, mul_assoc, h6,
      mul_smul_comm]
  · rintro ⟨w, hw⟩ b hb
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := huv b hb
    refine K.part_ne_zero (h.succ hb) (w := T.incl n w) ?_
    calc K.unit (n + 1) b * (v b * T.incl n y * T.incl n w * (T.incl n x * u b)) *
          K.unit (n + 1) b
        = (K.unit (n + 1) b * v b) * T.incl n (y * w * x) * (u b * K.unit (n + 1) b) := by
          simp only [map_mul, mul_assoc]
      _ = (v b * T.incl n (K.unit n a)) * T.incl n (y * w * x) *
            (T.incl n (K.unit n a) * u b) := by rw [h4, h3, h5, h2]
      _ = v b * T.incl n (K.unit n a * (y * w * x) * K.unit n a) * u b := by
          simp only [map_mul, mul_assoc]
      _ = K.unit (n + 1) b := by rw [hw, h5, h1]

/-- Through a cup over a cap an element factors through the same vertex two levels up. -/
theorem exists_back_part {n : ℕ} {a : Γ.V} (h : Γ.AtLevel n a) (x y : A n) :
    ∃ x' y' : A (n + 2), T.incl (n + 1) (T.incl n (x * K.unit n a * y)) * T.e n =
      x' * K.unit (n + 2) a * y' := by
  obtain ⟨u, v, hvu, huv⟩ := K.back h
  set ι : A n →ₐ[k] A (n + 2) := (T.incl (n + 1)).comp (T.incl n)
  have hc := T.commute_e n
  change ∀ b, Commute (T.e n) (ι b) at hc
  change u * v = P.d⁻¹ • (T.e n * ι (K.unit n a)) at huv
  refine ⟨P.d • (ι x * u), v * ι y, ?_⟩
  change ι (x * K.unit n a * y) * T.e n = _
  have hidem : u * v * (u * v) = u * v := by
    have e : T.e n * ι (K.unit n a) * (T.e n * ι (K.unit n a)) =
        P.d • (T.e n * ι (K.unit n a)) := by
      calc T.e n * ι (K.unit n a) * (T.e n * ι (K.unit n a))
          = T.e n * (ι (K.unit n a) * T.e n) * ι (K.unit n a) := by simp only [mul_assoc]
        _ = T.e n * T.e n * (ι (K.unit n a) * ι (K.unit n a)) := by
          rw [← (hc _).eq]; simp only [mul_assoc]
        _ = P.d • (T.e n * ι (K.unit n a)) := by
          rw [← map_mul, K.mul_self h, T.e_mul_e, smul_mul_assoc]
    rw [huv, smul_mul_smul_comm, e, smul_smul, mul_assoc, inv_mul_cancel₀ P.d_ne, mul_one]
  calc ι (x * K.unit n a * y) * T.e n = ι x * (T.e n * ι (K.unit n a)) * ι y := by
        rw [map_mul, map_mul, (hc _).eq, mul_assoc _ (ι y), ← (hc y).eq]
        simp only [mul_assoc]
    _ = P.d • (ι x * (u * v * (u * v)) * ι y) := by
        rw [hidem, huv, mul_smul_comm, smul_mul_assoc, smul_inv_smul₀ P.d_ne]
    _ = P.d • (ι x * u) * K.unit (n + 2) a * (v * ι y) := by
        rw [← hvu]
        simp only [smul_mul_assoc, mul_assoc]

end CornerRule

/-- An element times a cup over a cap two levels up is not zero if the element is not. -/
theorem incl_incl_mul_e_ne_zero (hnd : T.IsNondegenerate) {n : ℕ} {z : A n} (hz : z ≠ 0) :
    T.incl (n + 1) (T.incl n z) * T.e n ≠ 0 := by
  intro h0
  refine hz (hnd.2.2 n z fun w => ?_)
  have h1 := congrArg (fun a => T.cond n (T.cond (n + 1) a)) (show
    T.incl (n + 1) (T.incl n (w * z)) * T.e n = 0 by rw [map_mul, map_mul, mul_assoc, h0, mul_zero])
  simp only [map_zero, T.cond_mul_left, T.cond_e, mul_one, T.cond_incl] at h1
  rw [hnd.2.1, (smul_eq_zero.1 h1).resolve_left P.d_ne, map_zero]

end TubaWenzl.Tower
