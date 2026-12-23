/-
Invariant functions on a torus and their expansions at a point.
-/
import Canon.Lemmas.FurtherNotions.TorusCentre.GermInvariants
import Canon.Lemmas.StatementNotions.GenusOne.NeighbourhoodTensor
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Invariant functions on a torus

Let a finite group `W` act on the characters `M` of a torus.  The expansions of the invariant
functions at a point `s` are invariant under the stabiliser of `s`, and every invariant germ is such
an expansion up to a power of the maximal ideal.

## Main definitions

* `FurtherNotions.TorusCentre.torusInvariants`: the invariant functions.
* `FurtherNotions.TorusCentre.pointStabilizer`: the stabiliser of a point.

## Main results

* `FurtherNotions.TorusCentre.exists_forall_sub_expand_mem`: functions with given expansions.
* `FurtherNotions.TorusCentre.exists_sub_expand_mem_fixedPoints`: invariant functions.
-/

noncomputable section

open AddMonoidAlgebra IsLocalRing StatementNotions.GenusOne
open Multiplicative (ofAdd)

namespace FurtherNotions.TorusCentre

section Points

variable {k M : Type*} [Field k] [AddCommGroup M]

/-- The point of the torus whose value at `x` is the value of `s` at `w x`. -/
def movePoint (s : Multiplicative M →* kˣ) (w : M ≃ₗ[ℤ] M) : Multiplicative M →* kˣ :=
  s.comp (AddMonoidHom.toMultiplicative (w : M →+ M))

theorem movePoint_apply (s : Multiplicative M →* kˣ) (w : M ≃ₗ[ℤ] M) (x : M) :
    movePoint s w (ofAdd x) = s (ofAdd (w x)) := rfl

theorem movePoint_one (s : Multiplicative M →* kˣ) : movePoint s 1 = s := rfl

theorem movePoint_mul (s : Multiplicative M →* kˣ) (v w : M ≃ₗ[ℤ] M) :
    movePoint s (v * w) = movePoint (movePoint s v) w := rfl

theorem movePoint_pow (s : Multiplicative M →* kˣ) (m : ℕ) (w : M ≃ₗ[ℤ] M) :
    movePoint (s ^ m) w = movePoint s w ^ m := rfl

/-- The automorphisms of the characters carry expansions to expansions at another point. -/
theorem smul_expand (c : Multiplicative M →* kˣ) (w : M ≃ₗ[ℤ] M) (n : ℕ)
    (f : AddMonoidAlgebra k M) : w • torusGerm.expand (movePoint c w) n f =
      torusGerm.expand c n (domCongr k k w.toAddEquiv f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, smul_add, hf, hg, map_add, map_add]
  | single x r =>
    rw [torusGerm.expand_single, domCongr_single, torusGerm.expand_single, smul_mul', smul_pow',
      torusGerm.smul_algebraMap_self, torusGerm.smul_char, movePoint_apply]
    rfl

theorem expand_sub_algebraMap_torusValue_mem (c : Multiplicative M →* kˣ) (n : ℕ)
    (f : AddMonoidAlgebra k M) :
    torusGerm.expand c n f - algebraMap k _ (torusValue c f) ∈ maximalIdeal (torusGerm k M) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, add_sub_add_comm]; exact add_mem hf hg
  | single x r =>
    rw [torusGerm.expand_single, torusValue_single, ← mul_sub_one]
    refine Ideal.mul_mem_left _ _ ((Ideal.mem_span_singleton.2 (sub_one_dvd_pow_sub_one _ n)) |>
      (Ideal.span_singleton_le_iff_mem _).2 ?_)
    rw [torusGerm.char_apply, ← map_one (algebraMap (AddMonoidAlgebra k M) (torusGerm k M)),
      ← map_sub, ← pow_one (maximalIdeal _), torusGerm.algebraMap_mem_maximalIdeal_pow, pow_one]
    simp [RingHom.mem_ker]

/-- The functions with a small expansion at a point. -/
theorem expand_mem_maximalIdeal_pow_iff [CharZero k] (c : Multiplicative M →* kˣ) {n : ℕ}
    (hn : n ≠ 0) {N : ℕ} {f : AddMonoidAlgebra k M} :
    torusGerm.expand c n f ∈ maximalIdeal (torusGerm k M) ^ N ↔
      f ∈ RingHom.ker (torusValue c) ^ N := by
  refine ⟨torusGerm.mem_ker_pow_of_expand_mem hn c, fun hf => ?_⟩
  have h : RingHom.ker (torusValue c) ≤ (maximalIdeal (torusGerm k M)).comap
      (torusGerm.expand c n) := fun f hf => by
    have := expand_sub_algebraMap_torusValue_mem c n f
    rwa [RingHom.mem_ker.1 hf, map_zero, sub_zero] at this
  exact Ideal.le_comap_pow _ N (Ideal.pow_right_mono h N hf)

theorem ker_torusValue_injective :
    Function.Injective fun c : Multiplicative M →* kˣ => RingHom.ker (torusValue c) := by
  refine fun c c' h => MonoidHom.ext fun x => Units.ext ?_
  have h1 : single x.toAdd 1 - algebraMap k _ (c x : k) ∈ RingHom.ker (torusValue c) := by
    rw [RingHom.mem_ker, map_sub, torusValue_single, AlgHom.commutes]
    simp
  have h2 : RingHom.ker (torusValue c) = RingHom.ker (torusValue c') := h
  rw [h2, RingHom.mem_ker, map_sub, torusValue_single, AlgHom.commutes, sub_eq_zero] at h1
  simpa using h1.symm

instance (c : Multiplicative M →* kˣ) : (RingHom.ker (torusValue c)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun a => ⟨algebraMap k _ a, AlgHom.commutes _ a⟩

/-- **Functions with given expansions** at finitely many points, up to a power of the maximal
ideal. -/
theorem exists_forall_sub_expand_mem [CharZero k] {ι : Type*} [Finite ι]
    {c : ι → Multiplicative M →* kˣ} (hc : Function.Injective c) {n : ℕ} (hn : n ≠ 0) (N : ℕ)
    (y : ι → torusGerm k M) :
    ∃ f, ∀ i, y i - torusGerm.expand (c i) n f ∈ maximalIdeal (torusGerm k M) ^ N := by
  choose g hg using fun i => torusGerm.exists_sub_expand_mem hn (c i) N (y i)
  obtain ⟨f, hf⟩ := Ideal.exists_forall_sub_mem_ideal
    (I := fun i => RingHom.ker (torusValue (c i)) ^ N) (fun i j hij => IsCoprime.pow
      (Ideal.isCoprime_of_isMaximal fun h => hij (hc (ker_torusValue_injective h)))) g
  refine ⟨f, fun i => ?_⟩
  rw [← sub_sub_sub_cancel_right _ _ (torusGerm.expand (c i) n (g i)), ← map_sub]
  exact sub_mem (hg i) ((expand_mem_maximalIdeal_pow_iff (c i) hn).2 (hf i))

end Points

section Invariants

variable (k : Type*) {M : Type*} [Field k] [AddCommGroup M] (W : Subgroup (M ≃ₗ[ℤ] M))

/-- The functions on the torus that a group of automorphisms of the characters fixes. -/
def torusInvariants : Subalgebra k (AddMonoidAlgebra k M) where
  carrier := {f | ∀ w ∈ W, domCongr k k w.toAddEquiv f = f}
  mul_mem' hf hg w hw := by rw [map_mul, hf w hw, hg w hw]
  add_mem' hf hg w hw := by rw [map_add, hf w hw, hg w hw]
  algebraMap_mem' r w _ := AlgEquiv.commutes _ r

/-- The average of a function over the group. -/
def torusAverage [CharZero k] [Finite W] :
    AddMonoidAlgebra k M →ₗ[torusInvariants k W] torusInvariants k W :=
  have := Fintype.ofFinite W
  { toFun f := ⟨(Nat.card W : k)⁻¹ • ∑ w : W, domCongr k k w.1.toAddEquiv f, fun v hv => by
      rw [map_smul, map_sum]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulLeft (⟨v, hv⟩ : W)) _ _ fun w => ?_
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add f g hf hg => simp only [map_add, hf, hg]
      | single x r => simp [domCongr_single]⟩
    map_add' f g := Subtype.ext (by simp [Finset.sum_add_distrib])
    map_smul' a f := Subtype.ext (by
      change _ = (a : AddMonoidAlgebra k M) * (_ • ∑ w : W, _)
      rw [mul_smul_comm, Finset.mul_sum]
      refine congrArg ((Nat.card W : k)⁻¹ • ·) (Finset.sum_congr rfl fun (w : W) _ => ?_)
      exact (map_mul _ (a : AddMonoidAlgebra k M) f).trans (congrArg (· * _) (a.2 _ w.2))) }

theorem coe_torusAverage [CharZero k] [Fintype W] (f : AddMonoidAlgebra k M) :
    (torusAverage k W f : AddMonoidAlgebra k M) =
      (Nat.card W : k)⁻¹ • ∑ w : W, domCongr k k w.1.toAddEquiv f :=
  congrArg ((Nat.card W : k)⁻¹ • ·) (Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl)

variable {k}

/-- The stabiliser of a point of the torus. -/
def pointStabilizer (s : Multiplicative M →* kˣ) : Subgroup (M ≃ₗ[ℤ] M) where
  carrier := {w | w ∈ W ∧ movePoint s w = s}
  one_mem' := ⟨one_mem W, rfl⟩
  mul_mem' hv hw := ⟨mul_mem hv.1 hw.1, by rw [movePoint_mul, hv.2, hw.2]⟩
  inv_mem' {w} hw := ⟨inv_mem hw.1, by
    nth_rw 1 [← hw.2]; rw [← movePoint_mul, mul_inv_cancel, movePoint_one]⟩

instance [Finite W] (s : Multiplicative M →* kˣ) : Finite (pointStabilizer W s) :=
  Finite.of_injective (fun w => (⟨w.1, w.2.1⟩ : W)) fun _ _ h => Subtype.ext congr(($h).1)

variable {W}

/-- The expansion of an invariant function at a point is invariant under the stabiliser. -/
theorem expand_mem_fixedPoints (s : Multiplicative M →* kˣ) (n : ℕ) (f : torusInvariants k W) :
    torusGerm.expand s n f ∈
      FixedPoints.subalgebra k (torusGerm k M) (pointStabilizer W s) := fun w => by
  have := smul_expand s w.1 n (f : AddMonoidAlgebra k M)
  rwa [w.2.2, f.2 _ w.2.1] at this

/-- **Invariant germs are expansions of invariant functions** up to a power of the maximal ideal. -/
theorem exists_sub_expand_mem_fixedPoints [CharZero k] [Module.Free ℤ M] [Module.Finite ℤ M]
    [Finite W] (s : Multiplicative M →* kˣ) {n : ℕ} (hn : n ≠ 0) (N : ℕ)
    (y : FixedPoints.subalgebra k (torusGerm k M) (pointStabilizer W s)) :
    ∃ f : torusInvariants k W, y - ⟨_, expand_mem_fixedPoints s n f⟩ ∈ maximalIdeal
      (FixedPoints.subalgebra k (torusGerm k M) (pointStabilizer W s)) ^ N := by
  have := finite_fixedPoints (k := k) (pointStabilizer W s)
  -- small invariant germs
  obtain ⟨L, hL⟩ : ∃ L, ∀ a : FixedPoints.subalgebra k (torusGerm k M) (pointStabilizer W s),
      (a : torusGerm k M) ∈ maximalIdeal (torusGerm k M) ^ L → a ∈ maximalIdeal _ ^ N := by
    obtain ⟨m, hm⟩ := exists_jacobson_pow_le_map
      (FixedPoints.subalgebra k (torusGerm k M) (pointStabilizer W s)) (torusGerm k M)
    rw [jacobson_eq_maximalIdeal _ bot_ne_top] at hm
    refine ⟨m * N, fun a ha => mem_of_algebraMap_mem_map (K := torusGerm k M)
      (W := pointStabilizer W s) (isUnit_natCard k _) ?_⟩
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono hm N (by rwa [← pow_mul])
  -- a function with the right expansions at all points of the orbit
  choose v hv using fun c : Set.range fun w : W => movePoint s w => c.2
  obtain ⟨f, hf⟩ := exists_forall_sub_expand_mem
    (c := fun c : Set.range fun w : W => movePoint s w => c.1) Subtype.val_injective hn L
    fun c => (v c).1⁻¹ • (y : torusGerm k M)
  refine ⟨torusAverage k W f, hL _ ?_⟩
  have := Fintype.ofFinite W
  have h0 : (Nat.card W : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h1 (w : W) : (y : torusGerm k M) - torusGerm.expand s n (domCongr k k w.1.toAddEquiv f) ∈
      maximalIdeal (torusGerm k M) ^ L := by
    let c : Set.range fun w : W => movePoint s w := ⟨movePoint s w, w, rfl⟩
    have h2 : w.1 • (v c).1⁻¹ • (y : torusGerm k M) = y := by
      rw [← mul_smul]
      exact y.2 ⟨w.1 * (v c).1⁻¹, mul_mem w.2 (inv_mem (v c).2), by
        rw [movePoint_mul, show movePoint s w = movePoint s (v c).1 from (hv c).symm,
          ← movePoint_mul, mul_inv_cancel, movePoint_one]⟩
    have h3 : maximalIdeal (torusGerm k M) ≤ (maximalIdeal (torusGerm k M)).comap
        (MulSemiringAction.toRingHom (M ≃ₗ[ℤ] M) (torusGerm k M) w.1) := fun x hx h => hx <| by
      have := h.map (MulSemiringAction.toRingHom (M ≃ₗ[ℤ] M) (torusGerm k M) w.1⁻¹)
      simpa using this
    have h4 := Ideal.le_comap_pow _ L (Ideal.pow_right_mono h3 L (hf c))
    rwa [Ideal.mem_comap, MulSemiringAction.toRingHom_apply, smul_sub, h2, smul_expand] at h4
  have h2 : (y : torusGerm k M) - torusGerm.expand s n (torusAverage k W f) =
      (Nat.card W : k)⁻¹ • ∑ w : W,
        ((y : torusGerm k M) - torusGerm.expand s n (domCongr k k w.1.toAddEquiv f)) := by
    rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ h0, ← map_sum,
      ← map_smul, coe_torusAverage]
  change (y : torusGerm k M) - torusGerm.expand s n (torusAverage k W f) ∈ _
  rw [h2]
  exact Submodule.smul_of_tower_mem _ _ (sum_mem fun w _ => h1 w)

end Invariants

end FurtherNotions.TorusCentre
