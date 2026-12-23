/-
Quadruples of unit quaternions whose commutators have product one.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.HalfQuaternion

/-!
# Quadruples of unit quaternions

Representations of the fundamental group of a surface of genus two in the unit quaternions are
quadruples with `[a₀, b₀] [a₁, b₁] = 1`.  Near those with commuting members this equation is
equivalent, after a change of coordinates that commutes with conjugation, to the vanishing of the
sum of the vector products of the imaginary parts.

## Main definitions

* `FurtherTheory.Faithful.Tip.Quadruple`
* `FurtherTheory.Faithful.Tip.toRep`, `FurtherTheory.Faithful.Tip.toCone`: the change of
  coordinates and its inverse.

## Main results

* `FurtherTheory.Faithful.Tip.relator_toRep_eq_one_iff`: the equations are equivalent.
-/

open Quaternion Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful.Tip

/-- Four quaternions: the values at the generators of a surface group of genus two. -/
abbrev Quadruple : Type := Fin 2 × Fin 2 → ℍ[ℝ]

/-- The quadruple conjugated by a quaternion. -/
def conjQuad (k : ℍ[ℝ]) (a : Quadruple) : Quadruple := fun x => k * a x * star k

/-- Four quaternions of norm one. -/
def IsUnitary (a : Quadruple) : Prop := ∀ x, ‖a x‖ = 1

/-- The product of the commutators. -/
def relator (a : Quadruple) : ℍ[ℝ] :=
  a (0, 0) * a (0, 1) * star (a (0, 0)) * star (a (0, 1)) *
    (a (1, 0) * a (1, 1) * star (a (1, 0)) * star (a (1, 1)))

/-- The sum of the vector products. -/
def altSum (a : Quadruple) : ℍ[ℝ] := alt (a (0, 0)) (a (0, 1)) + alt (a (1, 0)) (a (1, 1))

/-- The part of the quadruples where the coordinates are changed. -/
def IsSlit (a : Quadruple) : Prop :=
  ∀ i, (‖sym (a (i, 0)) (a (i, 1))‖ : ℍ[ℝ]) + sym (a (i, 0)) (a (i, 1)) ≠ 0

/-- The change of coordinates. -/
def toRep (a : Quadruple) : Quadruple := fun x =>
  star (root (a (x.1, 0)) (a (x.1, 1))) * a x * root (a (x.1, 0)) (a (x.1, 1))

/-- The inverse change of coordinates. -/
def toCone (a : Quadruple) : Quadruple := fun x =>
  root (a (x.1, 0)) (a (x.1, 1)) * a x * star (root (a (x.1, 0)) (a (x.1, 1)))

variable {a : Quadruple} {k : ℍ[ℝ]}

theorem IsUnitary.conjQuad (ha : IsUnitary a) (hk : ‖k‖ = 1) : IsUnitary (conjQuad k a) :=
    fun x => by
  simp [Tip.conjQuad, hk, ha x]

theorem IsSlit.norm_root (h : IsSlit a) (i : Fin 2) : ‖root (a (i, 0)) (a (i, 1))‖ = 1 :=
  norm_half (h i)

theorem sym_toRep (h : IsSlit a) (i : Fin 2) :
    sym (toRep a (i, 0)) (toRep a (i, 1)) = sym (a (i, 0)) (a (i, 1)) := by
  have h1 := h.norm_root i
  have h2 := sym_conj (k := star (root (a (i, 0)) (a (i, 1)))) (by rw [norm_star, h1])
    (a (i, 0)) (a (i, 1))
  rw [star_star] at h2
  refine h2.trans ?_
  rw [mul_assoc, ← (commute_root _ _).eq, ← mul_assoc, star_mul_of_norm h1, one_mul]

theorem sym_toCone (h : IsSlit a) (i : Fin 2) :
    sym (toCone a (i, 0)) (toCone a (i, 1)) = sym (a (i, 0)) (a (i, 1)) := by
  have h1 := h.norm_root i
  refine (sym_conj h1 (a (i, 0)) (a (i, 1))).trans ?_
  rw [(commute_root _ _).eq, mul_assoc, mul_star_of_norm h1, mul_one]

theorem IsSlit.toRep (h : IsSlit a) : IsSlit (toRep a) := fun i => by rw [sym_toRep h]; exact h i

theorem IsSlit.toCone (h : IsSlit a) : IsSlit (toCone a) := fun i => by rw [sym_toCone h]; exact h i

theorem toCone_toRep (h : IsSlit a) : toCone (toRep a) = a := funext fun x => by
  have h1 := mul_star_of_norm (h.norm_root x.1)
  have h2 : root (toRep a (x.1, 0)) (toRep a (x.1, 1)) = root (a (x.1, 0)) (a (x.1, 1)) := by
    rw [root, sym_toRep h, root]
  rw [toCone, h2, toRep, ← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one]

theorem toRep_toCone (h : IsSlit a) : toRep (toCone a) = a := funext fun x => by
  have h1 := star_mul_of_norm (h.norm_root x.1)
  have h2 : root (toCone a (x.1, 0)) (toCone a (x.1, 1)) = root (a (x.1, 0)) (a (x.1, 1)) := by
    rw [root, sym_toCone h, root]
  rw [toRep, h2, toCone, ← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one]

theorem IsUnitary.toRep (ha : IsUnitary a) (h : IsSlit a) : IsUnitary (toRep a) := fun x => by
  simp [Tip.toRep, h.norm_root x.1, ha x]

theorem IsUnitary.toCone (ha : IsUnitary a) (h : IsSlit a) : IsUnitary (toCone a) := fun x => by
  simp [Tip.toCone, h.norm_root x.1, ha x]

theorem root_conj (hk : ‖k‖ = 1) (a b : ℍ[ℝ]) :
    root (k * a * star k) (k * b * star k) = k * root a b * star k := by
  rw [root, sym_conj hk, half_conj hk, root]

theorem conj_mul_conj (hk : ‖k‖ = 1) (a b : ℍ[ℝ]) :
    k * a * star k * (k * b * star k) = k * (a * b) * star k := by
  rw [mul_assoc (k * a), ← mul_assoc (star k), ← mul_assoc (star k), star_mul_of_norm hk, one_mul,
    mul_assoc k a, mul_assoc k (a * b), mul_assoc a]

theorem conjQuad_star_conjQuad (hk : ‖k‖ = 1) (a : Quadruple) :
    conjQuad (star k) (conjQuad k a) = a := funext fun x => by
  rw [conjQuad, conjQuad, star_star, ← mul_assoc, ← mul_assoc, star_mul_of_norm hk, one_mul,
    mul_assoc, star_mul_of_norm hk, mul_one]

theorem conjQuad_conjQuad (k l : ℍ[ℝ]) (a : Quadruple) :
    conjQuad k (conjQuad l a) = conjQuad (k * l) a := funext fun x => by
  simp only [conjQuad, star_mul, mul_assoc]

theorem altSum_conjQuad (hk : ‖k‖ = 1) (a : Quadruple) :
    altSum (conjQuad k a) = k * altSum a * star k := by
  rw [altSum, conjQuad, conjQuad, conjQuad, conjQuad, alt_conj hk, alt_conj hk, altSum, mul_add,
    add_mul]

theorem re_conj (hk : ‖k‖ = 1) (q : ℍ[ℝ]) : (k * q * star k).re = q.re := by
  have h := Quaternion.normSq_eq_norm_mul_self k
  rw [hk, Quaternion.normSq_def'] at h
  simp
  linear_combination q.re * h

theorem star_conj (a : ℍ[ℝ]) : star (k * a * star k) = k * star a * star k := by
  rw [star_mul, star_mul, star_star, mul_assoc]

theorem toRep_conjQuad (hk : ‖k‖ = 1) (a : Quadruple) :
    toRep (conjQuad k a) = conjQuad k (toRep a) := funext fun x => by
  rw [toRep, conjQuad, conjQuad, conjQuad, root_conj hk, star_conj, conj_mul_conj hk,
    conj_mul_conj hk, conjQuad, toRep]

theorem isSlit_conjQuad_iff (hk : ‖k‖ = 1) : IsSlit (conjQuad k a) ↔ IsSlit a := by
  have h (q : ℍ[ℝ]) :
      (‖k * q * star k‖ : ℍ[ℝ]) + k * q * star k = k * ((‖q‖ : ℍ[ℝ]) + q) * star k := by
    rw [norm_mul, norm_mul, norm_star, hk, one_mul, mul_one, mul_add, add_mul,
      ← Quaternion.coe_commutes, mul_assoc (‖q‖ : ℍ[ℝ]), mul_star_of_norm hk, mul_one]
  have hk0 : k ≠ 0 := fun h0 => by simp [h0] at hk
  refine forall_congr' fun i => not_congr ?_
  rw [conjQuad, conjQuad, sym_conj hk, h, mul_eq_zero, mul_eq_zero,
    or_iff_left (star_ne_zero.2 hk0), or_iff_right hk0]

theorem relator_toRep_eq_one_iff (ha : IsUnitary a) (h : IsSlit a) :
    relator (toRep a) = 1 ↔ altSum a = 0 := by
  have key : ∀ i, toRep a (i, 0) * toRep a (i, 1) * star (toRep a (i, 0)) * star (toRep a (i, 1)) =
      commRoot (a (i, 0)) (a (i, 1)) * commRoot (a (i, 0)) (a (i, 1)) := fun i => by
    rw [← star_root_mul_comm_mul_root (h i)]
    have h1 : ‖star (root (a (i, 0)) (a (i, 1)))‖ = 1 := by rw [norm_star, h.norm_root i]
    have h2 : ∀ j, toRep a (i, j) = star (root (a (i, 0)) (a (i, 1))) * a (i, j) *
        star (star (root (a (i, 0)) (a (i, 1)))) := fun j => by rw [star_star, toRep]
    rw [h2, h2, star_conj, star_conj, conj_mul_conj h1, conj_mul_conj h1, conj_mul_conj h1,
      star_star]
  have hpos : ∀ i, 0 < (commRoot (a (i, 0)) (a (i, 1))).re := fun i => by
    rw [re_commRoot]
    exact norm_pos_iff.2 fun h0 => h i (by rw [h0]; simp)
  have hn : ∀ i, ‖commRoot (a (i, 0)) (a (i, 1))‖ = 1 := fun i => norm_commRoot (ha _) (ha _)
  rw [relator, key, key, altSum]
  have him : ∀ i, (commRoot (a (i, 0)) (a (i, 1))).imI = (alt (a (i, 0)) (a (i, 1))).imI ∧
      (commRoot (a (i, 0)) (a (i, 1))).imJ = (alt (a (i, 0)) (a (i, 1))).imJ ∧
      (commRoot (a (i, 0)) (a (i, 1))).imK = (alt (a (i, 0)) (a (i, 1))).imK := fun i => by
    simp [commRoot]
  constructor
  · intro h1
    have h2 : commRoot (a (0, 0)) (a (0, 1)) * commRoot (a (0, 0)) (a (0, 1)) =
        star (commRoot (a (1, 0)) (a (1, 1))) * star (commRoot (a (1, 0)) (a (1, 1))) := by
      have h4 : star (commRoot (a (1, 0)) (a (1, 1))) * star (commRoot (a (1, 0)) (a (1, 1))) =
        star (commRoot (a (1, 0)) (a (1, 1)) * commRoot (a (1, 0)) (a (1, 1))) :=
        (star_mul _ _).symm
      rw [h4, ← one_mul (star _), ← h1, mul_assoc, mul_star_of_norm (by rw [norm_mul, hn, one_mul]),
        mul_one]
    have h3 := half_mul_self (hn 0) (hpos 0)
    rw [h2, half_mul_self (by rw [norm_star, hn 1]) (by simpa using hpos 1)] at h3
    obtain ⟨h4, h5, h6⟩ := him 0
    obtain ⟨h4', h5', h6'⟩ := him 1
    ext
    · simp [re_alt]
    · simp [← h4, ← h4', ← h3]
    · simp [← h5, ← h5', ← h3]
    · simp [← h6, ← h6', ← h3]
  · intro h1
    have h2 : alt (a (1, 0)) (a (1, 1)) = -alt (a (0, 0)) (a (0, 1)) :=
      (neg_eq_of_add_eq_zero_right h1).symm
    have h3 := norm_sym_add_norm_alt (ha (0, 0)) (ha (0, 1))
    have h4 := norm_sym_add_norm_alt (ha (1, 0)) (ha (1, 1))
    rw [h2, norm_neg] at h4
    have h5 : ‖sym (a (1, 0)) (a (1, 1))‖ = ‖sym (a (0, 0)) (a (0, 1))‖ :=
      (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
    have h6 : commRoot (a (1, 0)) (a (1, 1)) = star (commRoot (a (0, 0)) (a (0, 1))) := by
      rw [commRoot, commRoot, h5, h2, star_add, star_alt, Quaternion.star_coe]
    rw [h6, ← star_mul, mul_star_of_norm (by rw [norm_mul, hn, one_mul])]

/-- Four quaternions that commute. -/
def IsCommuting (a : Quadruple) : Prop := ∀ x y, Commute (a x) (a y)

theorem IsCommuting.commute_root (ha : IsCommuting a) (x : Fin 2 × Fin 2) (i : Fin 2) :
    Commute (a x) (root (a (i, 0)) (a (i, 1))) :=
  commute_half_of_commute ((((ha x _).mul_right (ha x _)).add_right
    ((ha x _).mul_right (ha x _))).smul_right _)

theorem IsCommuting.toRep_eq (ha : IsCommuting a) (h : IsSlit a) : toRep a = a := funext fun x => by
  rw [toRep, mul_assoc, (ha.commute_root x x.1).eq, ← mul_assoc, star_mul_of_norm (h.norm_root x.1),
    one_mul]

theorem IsCommuting.toCone_eq (ha : IsCommuting a) (h : IsSlit a) : toCone a = a := by
  conv_lhs => rw [← ha.toRep_eq h]
  exact toCone_toRep h

theorem isCommuting_toRep_iff (h : IsSlit a) : IsCommuting (toRep a) ↔ IsCommuting a := by
  refine ⟨fun h1 => ?_, fun h1 => by rwa [h1.toRep_eq h]⟩
  have h2 := h1.toCone_eq h.toRep
  rw [toCone_toRep h] at h2
  rwa [h2]

theorem IsCommuting.conjQuad (ha : IsCommuting a) (hk : ‖k‖ = 1) : IsCommuting (conjQuad k a) :=
  fun x y => by
    rw [Commute, SemiconjBy, Tip.conjQuad, Tip.conjQuad, conj_mul_conj hk, conj_mul_conj hk,
      (ha x y).eq]

theorem contDiff_sym (i : Fin 2) : ContDiff ℝ ∞ fun a : Quadruple => sym (a (i, 0)) (a (i, 1)) :=
  (((contDiff_apply ℝ _ _).mul (contDiff_apply ℝ _ _)).add
    ((contDiff_apply ℝ _ _).mul (contDiff_apply ℝ _ _))).const_smul _

theorem contDiffAt_root (h : IsSlit a) (i : Fin 2) :
    ContDiffAt ℝ ∞ (fun a : Quadruple => root (a (i, 0)) (a (i, 1))) a :=
  (contDiffAt_half (h i)).comp a (contDiff_sym i).contDiffAt

theorem contDiff_star : ContDiff ℝ ∞ (star : ℍ[ℝ] → ℍ[ℝ]) :=
  (LinearMap.toContinuousLinearMap (E := ℍ[ℝ]) (F' := ℍ[ℝ])
    { toFun := star
      map_add' := star_add
      map_smul' := Quaternion.star_smul }).contDiff

theorem contDiffAt_toRep (h : IsSlit a) : ContDiffAt ℝ ∞ toRep a := contDiffAt_pi.2 fun x =>
  ((contDiff_star.contDiffAt.comp a (contDiffAt_root h x.1)).mul
    (contDiff_apply ℝ _ x).contDiffAt).mul (contDiffAt_root h x.1)

theorem contDiffAt_toCone (h : IsSlit a) : ContDiffAt ℝ ∞ toCone a := contDiffAt_pi.2 fun x =>
  ((contDiffAt_root h x.1).mul (contDiff_apply ℝ _ x).contDiffAt).mul
    (contDiff_star.contDiffAt.comp a (contDiffAt_root h x.1))

theorem eventually_isSlit (h : IsSlit a) : ∀ᶠ b in 𝓝 a, IsSlit b :=
  eventually_all.2 fun i => ContinuousAt.eventually_ne (by
    have h1 := (contDiff_sym i).continuous
    exact ((Quaternion.continuous_coe.comp h1.norm).add h1).continuousAt) (h i)

end FurtherTheory.Faithful.Tip

end
