import Canon.RingTheory.WittVector.Isocrystal.Kottwitz
import Mathlib.RingTheory.Localization.Integer

/-!
# Slope subspaces of the standard isocrystals of rank one

The isocrystal `E_m = (L, p ^ m σ)` has slope `m` and no other: its subspace of slope `q` is zero
for every rational number `q ≠ m`.
-/

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open WittVector
open scoped Isocrystal

namespace FoundationalLemmas.Isocrystal

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

/-- The image of a unit of `W(k)` in `L`. -/
def unitImage (w : (WittVector p k)ˣ) : K(p, k) := algebraMap _ _ (w : WittVector p k)

omit [PerfectRing k p] in
/-- A product of a negative power of `p` and a unit of `W(k)` is not in `W(k)`. -/
theorem prime_zpow_mul_unitImage_ne {j : ℤ} (hj : j < 0) (w : (WittVector p k)ˣ)
    (x : WittVector p k) :
    (p : K(p, k)) ^ j * unitImage w ≠ algebraMap _ _ x := by
  intro h
  obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hj.le
  have hn : n ≠ 0 := by omega
  rw [zpow_neg, zpow_natCast] at h
  have h' : (w : WittVector p k) = (p : WittVector p k) ^ n * x := by
    apply IsFractionRing.injective (WittVector p k) K(p, k)
    rw [map_mul, map_pow, map_natCast, ← h,
      mul_inv_cancel_left₀ (pow_ne_zero n (FractionRing.p_nonzero p k))]
    rfl
  exact (WittVector.irreducible p).not_isUnit
    ((isUnit_pow_iff hn).1 (isUnit_of_mul_isUnit_left (h' ▸ w.isUnit)))

/-- An element of `L ∖ {0}` is a power of `p` times a unit of `W(k)`. -/
theorem exists_eq_zpow_mul_unitImage {c : K(p, k)} (hc : c ≠ 0) :
    ∃ (a : ℤ) (w : (WittVector p k)ˣ), c = (p : K(p, k)) ^ a * unitImage w := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := WittVector p k) c
  have hx : x ≠ 0 := fun h => hc (by simp [h])
  obtain ⟨a, u, rfl⟩ := WittVector.exists_eq_pow_p_mul' x hx
  obtain ⟨b, v, rfl⟩ := WittVector.exists_eq_pow_p_mul' y (nonZeroDivisors.ne_zero hy)
  refine ⟨(a : ℤ) - b, u * v⁻¹, ?_⟩
  simp only [unitImage, map_mul, map_pow, map_natCast, Units.val_mul, map_units_inv,
    zpow_sub₀ (FractionRing.p_nonzero p k), zpow_natCast, div_eq_mul_inv, mul_inv]
  ring

/-- A finitely generated `W(k)`-submodule of `L` has a common denominator `p ^ N`. -/
theorem exists_pow_mul_mem_range (S : Submodule (WittVector p k) K(p, k)) (hS : S.FG) :
    ∃ N : ℕ, ∀ x ∈ S, ∃ y : WittVector p k,
      algebraMap (WittVector p k) K(p, k) y = (p : K(p, k)) ^ N * x := by
  obtain ⟨s, rfl⟩ := hS
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (WittVector p k)) s
  obtain ⟨N, u, hu⟩ := WittVector.exists_eq_pow_p_mul' _ (nonZeroDivisors.ne_zero b.2)
  refine ⟨N, fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy⟩ := hb x hx
    refine ⟨((u⁻¹ : (WittVector p k)ˣ) : WittVector p k) * y, ?_⟩
    rw [map_mul, hy, Algebra.smul_def, hu, map_mul, map_pow, map_natCast]
    have : algebraMap (WittVector p k) K(p, k) ((u⁻¹ : (WittVector p k)ˣ) : WittVector p k) *
        algebraMap _ _ (u : WittVector p k) = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    linear_combination ((p : K(p, k)) ^ N * x) * this
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨c, hc⟩ := hy
    exact ⟨a + c, by rw [map_add, ha, hc, mul_add]⟩
  | smul r x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨r * a, by rw [map_mul, ha, Algebra.smul_def]; ring⟩

/-- `φ` is a bijection on the units of `W(k)` inside `L`. -/
theorem exists_frobenius_unitImage (w : (WittVector p k)ˣ) :
    (∃ w', φ(p, k) (unitImage w) = unitImage w') ∧
      ∃ w', φ(p, k) (unitImage w') = unitImage w := by
  have h (v : (WittVector p k)ˣ) : φ(p, k) (unitImage v) =
      unitImage (Units.map (WittVector.frobeniusEquiv p k).toMonoidHom v) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
  refine ⟨⟨_, h w⟩, Units.map (WittVector.frobeniusEquiv p k).symm.toMonoidHom w, ?_⟩
  rw [h]
  exact congrArg unitImage (Units.ext ((WittVector.frobeniusEquiv p k).apply_symm_apply _))

variable (p k)

/-- On `E_m`, the operator `p ^ (-r) Φ ^ d` multiplies `p ^ a` times a unit by `p ^ (d m - r)`
up to a unit, and so do its integral powers. -/
theorem exists_slopeOperator_zpow_apply (m r : ℤ) (d : ℕ) (a : ℤ) (w : (WittVector p k)ˣ)
    (n : ℤ) : ∃ w' : (WittVector p k)ˣ,
    @id K(p, k) ((WittVector.Isocrystal.slopeOperator p k (StandardOneDimIsocrystal p k m) r d ^ n)
        (@id (StandardOneDimIsocrystal p k m) ((p : K(p, k)) ^ a * unitImage w))) =
      (p : K(p, k)) ^ (a + n * (d * m - r)) * unitImage w' := by
  set A := WittVector.Isocrystal.slopeOperator p k (StandardOneDimIsocrystal p k m) r d
  have hp := FractionRing.p_nonzero p k
  have step : ∀ (b : ℤ) (v : (WittVector p k)ˣ), ∃ v',
      @id K(p, k) (A (@id (StandardOneDimIsocrystal p k m) ((p : K(p, k)) ^ b * unitImage v))) =
        (p : K(p, k)) ^ (b + (d * m - r)) * unitImage v' := by
    intro b v
    let Φe := (Φ(p, k) : StandardOneDimIsocrystal p k m ≃ᶠˡ[p, k]
      StandardOneDimIsocrystal p k m).toEquiv
    have hd : ∀ i : ℕ, ∃ v', @id K(p, k) ((Φe ^ i) (@id (StandardOneDimIsocrystal p k m)
        ((p : K(p, k)) ^ b * unitImage v))) = (p : K(p, k)) ^ (b + i * m) * unitImage v' := by
      intro i
      induction i with
      | zero => exact ⟨v, by simp [id]⟩
      | succ i ih =>
        obtain ⟨v', hv'⟩ := ih
        obtain ⟨v'', hv''⟩ := (exists_frobenius_unitImage v').1
        refine ⟨v'', ?_⟩
        rw [pow_succ', Equiv.Perm.mul_apply]
        change (p : K(p, k)) ^ m * φ(p, k) (@id K(p, k) _) = _
        rw [hv', map_mul, map_zpow₀, map_natCast, hv'', ← mul_assoc, ← zpow_add₀ hp]
        congr 2
        push_cast
        ring
    obtain ⟨v', hv'⟩ := hd d
    refine ⟨v', ?_⟩
    change (p : K(p, k)) ^ (-r) * @id K(p, k) _ = _
    rw [hv', ← mul_assoc, ← zpow_add₀ hp]
    congr 2
    ring
  have back : ∀ (b : ℤ) (v : (WittVector p k)ˣ), ∃ v',
      @id K(p, k) (A.symm (@id (StandardOneDimIsocrystal p k m)
        ((p : K(p, k)) ^ b * unitImage v))) =
        (p : K(p, k)) ^ (b - (d * m - r)) * unitImage v' := by
    intro b v
    have hinv : ∀ i : ℕ, ∀ c : ℤ, ∀ v : (WittVector p k)ˣ, ∃ v' : (WittVector p k)ˣ,
        φ(p, k)^[i] ((p : K(p, k)) ^ c * unitImage v') = (p : K(p, k)) ^ c * unitImage v := by
      intro i c
      induction i with
      | zero => exact fun v => ⟨v, rfl⟩
      | succ i ih =>
        intro v
        obtain ⟨u, hu⟩ := ih v
        obtain ⟨u', hu'⟩ := (exists_frobenius_unitImage u).2
        refine ⟨u', ?_⟩
        rw [Function.iterate_succ_apply, map_mul, map_zpow₀, map_natCast, hu', hu]
    have hiter : ∀ (i : ℕ) (x : K(p, k)),
        @id K(p, k) (((Φ(p, k) : StandardOneDimIsocrystal p k m ≃ᶠˡ[p, k]
          StandardOneDimIsocrystal p k m).toEquiv ^ i) x) =
          (p : K(p, k)) ^ ((i : ℤ) * m) * φ(p, k)^[i] x := by
      intro i x
      induction i with
      | zero => simp [id]
      | succ i ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply']
        change (p : K(p, k)) ^ m * φ(p, k) (@id K(p, k) _) = _
        rw [ih, map_mul, map_zpow₀, map_natCast, ← mul_assoc, ← zpow_add₀ hp]
        congr 2
        push_cast
        ring
    obtain ⟨v', hv'⟩ := hinv d (b - (d * m - r)) v
    have hv'' : φ(p, k)^[d] ((p : K(p, k)) ^ (b - (d * m - r)) * unitImage v') =
        (p : K(p, k)) ^ (b - (d * m - r)) * unitImage v := hv'
    refine ⟨v', ?_⟩
    refine (Equiv.symm_apply_eq A).2 ?_
    change (p : K(p, k)) ^ b * unitImage v = (p : K(p, k)) ^ (-r) * @id K(p, k) _
    rw [hiter, hv'', ← mul_assoc, ← mul_assoc, ← zpow_add₀ hp, ← zpow_add₀ hp]
    congr 2
    ring
  induction n using Int.induction_on with
  | zero => exact ⟨w, by simp [id]⟩
  | succ i ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨v', hv'⟩ := step (a + i * (d * m - r)) v
    refine ⟨v', ?_⟩
    rw [add_comm (i : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply]
    simp only [id] at hv hv' ⊢
    rw [hv, hv']
    congr 2
    ring
  | pred i ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨v', hv'⟩ := back (a + -i * (d * m - r)) v
    refine ⟨v', ?_⟩
    rw [show -(i : ℤ) - 1 = -1 + -(i : ℤ) by ring, zpow_add, Equiv.Perm.mul_apply, zpow_neg_one,
      Equiv.Perm.inv_def]
    simp only [id] at hv hv' ⊢
    rw [hv, hv']
    congr 2
    ring

/-- The standard isocrystal `E_m` has no part of a slope other than `m`. -/
theorem slopeSubspace_standardOneDim_eq_bot (m : ℤ) (q : ℚ) (hq : q ≠ m) :
    WittVector.Isocrystal.slopeSubspace p k (StandardOneDimIsocrystal p k m) q = ⊥ := by
  let : Module (WittVector p k) (StandardOneDimIsocrystal p k m) :=
    Module.compHom _ (algebraMap (WittVector p k) K(p, k))
  refine Submodule.span_eq_bot.2 fun v hv => ?_
  by_contra hne
  let e : StandardOneDimIsocrystal p k m →ₗ[WittVector p k] K(p, k) :=
    { toFun := fun x => @id K(p, k) x
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => (Algebra.smul_def r (@id K(p, k) x)).symm }
  obtain ⟨N, hN⟩ := exists_pow_mul_mem_range _ (Submodule.FG.map e hv)
  obtain ⟨a, w, haw⟩ := exists_eq_zpow_mul_unitImage (c := @id K(p, k) v) hne
  have he : (q.den : ℤ) * m - q.num ≠ 0 := by
    intro h
    apply hq
    rw [← Rat.num_div_den q, show q.num = (q.den : ℤ) * m by omega]
    push_cast
    field_simp
  set e' := (q.den : ℤ) * m - q.num with he'
  let n : ℤ := -e' * ((N : ℤ) + |a| + 1)
  obtain ⟨w', hw'⟩ := exists_slopeOperator_zpow_apply p k m q.num q.den a w n
  obtain ⟨y, hy⟩ := hN _ (Submodule.mem_map_of_mem (Submodule.subset_span ⟨n, rfl⟩))
  refine prime_zpow_mul_unitImage_ne (j := (N : ℤ) + (a + n * e')) ?_ w' y ?_
  · have h1 : 1 ≤ e' * e' := by nlinarith [mul_self_pos.2 he]
    have h2 : a ≤ |a| := le_abs_self a
    have h3 : n * e' = -(e' * e') * ((N : ℤ) + |a| + 1) := by simp only [n]; ring
    have h4 : 0 ≤ |a| := abs_nonneg a
    nlinarith
  · rw [zpow_add₀ (FractionRing.p_nonzero p k), zpow_natCast, mul_assoc, hy, ← hw']
    congr 1
    simp only [id] at haw ⊢
    rw [← haw]
    rfl

end FoundationalLemmas.Isocrystal
