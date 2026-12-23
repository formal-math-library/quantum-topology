/-
Integrability of simple highest weight modules of dominant integral highest weight.
-/
import Canon.Lemmas.Algebra.Lie.Sl2Eigenvector
import Canon.Lemmas.Lie.HighestWeightCharacter.Height
import Canon.Lemmas.Lie.HighestWeightCharacter.WeightSpace
import Canon.Lemmas.Lie.HighestWeightMaximalSubmodule
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Integrability of simple highest weight modules

Let a module of `U(g)` be simple with a vector of highest weight `μ`, `μ` dominant integral.  The
root vectors of the simple roots and of their negatives act locally nilpotently, so the set of
weights is stable under the Weyl group.

## Main statements

* `LieAlgebra.IsKilling.exists_list_of_weightSpace_ne_bot`: the weights of a highest weight module
  are the highest weight plus sums of negative roots.
* `LieAlgebra.IsKilling.exists_pow_ι_smul_eq_zero`: local nilpotency for simple roots.
* `LieAlgebra.IsKilling.weightSpace_reflection_ne_bot`: the weights are stable under reflections.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module UniversalEnvelopingAlgebra

namespace LieAlgebra.IsKilling

open formalCharacter

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L]

section Sl2

variable {V : Type*} [AddCommGroup V] [Module K V] [Module (UniversalEnvelopingAlgebra K L) V]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) V]

variable (K L V) in
/-- The action of `g` on a module of its enveloping algebra. -/
abbrev envelopingAction : L →ₗ⁅K⁆ Module.End K V :=
  ((Algebra.lsmul K K V : UniversalEnvelopingAlgebra K L →ₐ[K] Module.End K V).toLieHom).comp (ι K)

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] in
/-- The powers of the action of an element are the action of its powers. -/
theorem toEnd_pow_apply (x : L) (v : V) (n : ℕ) :
    letI := LieRingModule.compLieHom V (envelopingAction K L V)
    haveI := LieModule.compLieHom (R := K) V (envelopingAction K L V)
    (LieModule.toEnd K L V x ^ n) v = (ι K x) ^ n • v := by
  let _ := LieRingModule.compLieHom V (envelopingAction K L V)
  have _ := LieModule.compLieHom (R := K) V (envelopingAction K L V)
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih, mul_smul]; rfl

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] in
/-- The commutation of `e` with the powers of `f` on an eigenvector of `h`. -/
theorem ι_e_smul_pow_succ_ι_f_smul {h e f : L} (t : IsSl2Triple h e f) {w : V} {c : K}
    (hw : ι K h • w = c • w) (n : ℕ) :
    ι K e • (ι K f) ^ (n + 1) • w =
      (ι K f) ^ (n + 1) • ι K e • w + ((n + 1) * (c - n)) • (ι K f) ^ n • w := by
  let _ := LieRingModule.compLieHom V (envelopingAction K L V)
  have _ := LieModule.compLieHom (R := K) V (envelopingAction K L V)
  have h1 := t.lie_e_pow_succ_toEnd_f_of_lie_h (R := K) (M := V) (m := w) (μ := c) hw n
  rw [toEnd_pow_apply, toEnd_pow_apply, toEnd_pow_apply] at h1
  exact h1

omit [IsKilling K L] [FiniteDimensional K L] in
/-- The power `f ^ b` does not kill an eigenvector of `h` of eigenvalue `b` that a power of `e`
kills. -/
theorem pow_ι_f_smul_ne_zero {h e f : L} (t : IsSl2Triple h e f) {w : V} (hw0 : w ≠ 0) {b : ℕ}
    (hw : ι K h • w = (b : K) • w) (he : ∃ p : ℕ, (ι K e) ^ p • w = 0) :
    (ι K f) ^ b • w ≠ 0 := by
  let _ := LieRingModule.compLieHom V (envelopingAction K L V)
  have _ := LieModule.compLieHom (R := K) V (envelopingAction K L V)
  obtain ⟨p, hp⟩ := he
  have h1 := t.pow_toEnd_f_ne_zero_of_pow_toEnd_e_eq_zero (R := K) (M := V) (m := w)
    ⟨p, by rw [toEnd_pow_apply, hp]⟩ hw0 hw
  rwa [toEnd_pow_apply] at h1

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [Module K V]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) V] in
/-- If a power of `ad x` kills `y` and a power of `x` kills a vector, a power of `x` kills the
image of the vector by `y`. -/
theorem pow_ι_smul_ι_smul_eq_zero {x : L} :
    ∀ (k N : ℕ) {y : L} {w : V}, (LieAlgebra.ad K L x ^ k) y = 0 → (ι K x) ^ N • w = 0 →
      (ι K x) ^ (k + N) • ι K y • w = 0
  | 0, N, y, w, hy, _ => by simp [show y = 0 from hy]
  | k + 1, 0, y, w, _, hw => by simp [show w = 0 by simpa using hw]
  | k + 1, N + 1, y, w, hy, hw => by
    rw [show k + 1 + (N + 1) = k + 1 + N + 1 from rfl, pow_succ, mul_smul, ι_smul_ι_smul,
      smul_add]
    have h1 := pow_ι_smul_ι_smul_eq_zero (k + 1) N hy (w := ι K x • w)
      (by rw [← mul_smul, ← pow_succ]; exact hw)
    have h2 := pow_ι_smul_ι_smul_eq_zero k (N + 1) (y := ⁅x, y⁆) (w := w)
      (by rwa [pow_succ, Module.End.mul_apply] at hy) hw
    rw [h1, zero_add, show k + 1 + N = k + (N + 1) by omega, h2]

end Sl2

variable {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- The root space of the reflection of a root in itself is the root space of its negative. -/
theorem coe_reflectionPerm_self (α : H.root) :
    (((rootSystem H).reflectionPerm α α).1 : H → K) = -(α.1 : H → K) := by
  have h := ((rootSystem H).root_reflectionPerm α α).trans
    ((rootSystem H).reflection_apply_self α)
  funext x
  exact LinearMap.congr_fun h x

/-- An `sl₂`-triple of a root, with the coroot as its middle element. -/
theorem exists_sl2_of_root (α : H.root) :
    ∃ e f : L, IsSl2Triple ((coroot α.1 : H) : L) e f ∧ e ∈ rootSpace H (α.1 : H → K) ∧
      f ∈ rootSpace H (((rootSystem H).reflectionPerm α α).1 : H → K) := by
  have hα : α.1.IsNonZero := (Finset.mem_filter.1 α.2).2
  obtain ⟨h, e, f, t, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero hα
  obtain rfl := t.h_eq_coroot hα he hf
  exact ⟨e, f, t, he, by rw [coe_reflectionPerm_self]; exact hf⟩

variable {b : (rootSystem H).Base} {V : Type*} [AddCommGroup V] [Module K V]
  [Module (UniversalEnvelopingAlgebra K L) V]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) V] {g : V} {μ : Dual K H}

/-- A vector lowered by height `n` has the highest weight plus a sum of at most `n` roots as
weight, and its value at the sum of the positive coroots is lowered by `2 n`. -/
theorem IsLowered.exists_list (hh : ∀ h : H, ι K (h : L) • g = μ h • g) {n : ℕ} {w : V}
    (hw : IsLowered H b g n w) :
    ∃ l : List H.root, l.length ≤ n ∧
      w ∈ weightSpace H V (μ + (l.map (rootSystem H).root).sum) ∧
      (μ + (l.map (rootSystem H).root).sum) (sumPosCoroot H b) =
        μ (sumPosCoroot H b) - 2 * n := by
  induction hw with
  | zero => exact ⟨[], le_rfl, mem_weightSpace_iff.2 (by simpa using hh), by simp⟩
  | @step n w α x hα hx _ ih =>
    obtain ⟨l, hl, hw, hv⟩ := ih
    have hlt : b.height α ≤ 0 := not_lt.1 hα
    have hne := b.height_ne_zero α
    refine ⟨α :: l, by simp only [List.length_cons]; omega, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, add_comm ((rootSystem H).root α), ← add_assoc]
      exact ι_smul_mem_weightSpace hx hw
    · rw [List.map_cons, List.sum_cons, add_left_comm, LinearMap.add_apply, hv,
        root_apply_sum_coroot]
      have hcast : ((-b.height α).toNat : K) = -(b.height α : K) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg]
      rw [Nat.cast_add, hcast]
      ring

section Generated

variable (hn : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ι K x • g = 0)
  (hh : ∀ h : H, ι K (h : L) • g = μ h • g)
  (hgen : ∀ m : V, ∃ u : UniversalEnvelopingAlgebra K L, u • g = m)

include hn hh hgen

/-- The weight spaces of the weights of lowered vectors span a highest weight module. -/
theorem iSup_weightSpace_lowered_eq_top :
    (⨆ ν ∈ {ν : Dual K H | ∃ (n : ℕ) (l : List H.root), l.length ≤ n ∧
        ν = μ + (l.map (rootSystem H).root).sum ∧
        ν (sumPosCoroot H b) = μ (sumPosCoroot H b) - 2 * n},
      weightSpace H V ν) = ⊤ := by
  rw [eq_top_iff, ← span_isLowered_eq_top H b hn hh hgen, Submodule.span_le]
  rintro w ⟨n, hw⟩
  obtain ⟨l, hl, hw, hv⟩ := hw.exists_list hh
  exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem ⟨n, l, hl, rfl, hv⟩ hw)

/-- A weight of a highest weight module is the highest weight plus a sum of at most `n` roots,
with the value at the sum of the positive coroots lowered by `2 n`. -/
theorem exists_list_of_weightSpace_ne_bot {ν : Dual K H} (hν : weightSpace H V ν ≠ ⊥) :
    ∃ (n : ℕ) (l : List H.root), l.length ≤ n ∧
      ν = μ + (l.map (rootSystem H).root).sum ∧
      ν (sumPosCoroot H b) = μ (sumPosCoroot H b) - 2 * n :=
  mem_of_weightSpace_ne_bot (iSup_weightSpace_lowered_eq_top hn hh hgen) hν

/-- The root vectors of a positive root act locally nilpotently on a highest weight module. -/
theorem exists_pow_ι_smul_eq_zero_of_isPos {α : H.root} (hα : b.IsPos α) {x : L}
    (hx : x ∈ rootSpace H (α.1 : H → K)) (w : V) : ∃ N : ℕ, (ι K x) ^ N • w = 0 := by
  have hw : w ∈ ⨆ ν, weightSpace H V ν := by
    rw [eq_top_iff.2 ((iSup_weightSpace_lowered_eq_top hn hh hgen).ge.trans
      (iSup₂_le fun ν _ => le_iSup (weightSpace H V) ν))]
    trivial
  refine Submodule.iSup_induction _ (motive := fun w => ∃ N : ℕ, (ι K x) ^ N • w = 0) hw
    (fun ν v hv => ?_) ⟨0, smul_zero _⟩ fun v v' ⟨N, hN⟩ ⟨N', hN'⟩ => ⟨N' + N, ?_⟩
  · by_cases hν : weightSpace H V ν = ⊥
    · exact ⟨0, by rw [hν, Submodule.mem_bot] at hv; rw [hv, smul_zero]⟩
    obtain ⟨n, l, -, -, hval⟩ := exists_list_of_weightSpace_ne_bot hn hh hgen hν
    refine ⟨n + 1, by_contra fun hne => ?_⟩
    obtain ⟨n', l', -, -, hval'⟩ := exists_list_of_weightSpace_ne_bot hn hh hgen
      ((Submodule.ne_bot_iff _).2 ⟨_, pow_ι_smul_mem_weightSpace hx hv (n + 1), hne⟩)
    rw [LinearMap.add_apply, LinearMap.smul_apply, root_apply_sum_coroot, hval,
      nsmul_eq_mul] at hval'
    have hcast : (((n + 1 : ℕ) * b.height α : ℤ) : K) = ((n - n' : ℤ) : K) := by
      push_cast at hval' ⊢
      linear_combination hval' / 2
    have hpos : (0 : ℤ) < b.height α := hα
    have := Int.cast_injective hcast
    have h1 : (1 : ℤ) ≤ b.height α := hpos
    push_cast at this
    nlinarith
  · rw [smul_add, pow_add, mul_smul, mul_smul, hN, smul_zero, zero_add, ← mul_smul, ← pow_add,
      add_comm N' N, pow_add, mul_smul, hN', smul_zero]

end Generated

/-- In a simple module with a vector of highest weight `μ`, for a simple root `α` with
`μ (α∨) = n` the power `f ^ (n + 1)` of the negative root vector kills this vector. -/
theorem pow_succ_ι_smul_highest_eq_zero [IsSimpleModule (UniversalEnvelopingAlgebra K L) V]
    (hn : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ι K x • g = 0)
    (hh : ∀ h : H, ι K (h : L) • g = μ h • g) {α : H.root} (hα : α ∈ b.support) {e f : L}
    (t : IsSl2Triple ((coroot α.1 : H) : L) e f) (he : e ∈ rootSpace H (α.1 : H → K))
    (hf : f ∈ rootSpace H (((rootSystem H).reflectionPerm α α).1 : H → K)) {n : ℕ}
    (hμ : μ (coroot α.1) = n) : (ι K f) ^ (n + 1) • g = 0 := by
  by_contra hne
  have hgw : g ∈ weightSpace H V μ := mem_weightSpace_iff.2 hh
  -- the other positive root vectors kill every `f ^ k g`
  have hkill : ∀ (k : ℕ) (β : H.root), b.IsPos β → β ≠ α →
      ∀ x ∈ rootSpace H (β.1 : H → K), ι K x • (ι K f) ^ k • g = 0 := by
    intro k
    induction k with
    | zero => intro β hβ _ x hx; simpa using hn β hβ x hx
    | succ k ih =>
      intro β hβ hβα x hx
      rw [pow_succ', mul_smul, ι_smul_ι_smul, ih β hβ hβα x hx, smul_zero, zero_add]
      have hxf := lie_mem_genWeightSpace_of_mem_genWeightSpace hx hf
      rw [coe_reflectionPerm_self] at hxf
      by_cases hbot : rootSpace H ((β.1 : H → K) + -(α.1 : H → K)) = ⊥
      · have h0 : ⁅x, f⁆ = 0 := (LieSubmodule.eq_bot_iff _).1 hbot _ hxf
        rw [h0, map_zero, zero_smul]
      · let γ' : Weight K H L := ⟨_, hbot⟩
        have hγ' : γ'.IsNonZero := fun hz => hβα <| Subtype.ext <| Weight.ext fun x => by
          have := congrFun (show (γ' : H → K) = 0 from hz) x
          exact eq_of_sub_eq_zero (by simpa [γ', sub_eq_add_neg] using this)
        let γ : H.root := ⟨γ', Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ'⟩⟩
        have hγ : (rootSystem H).root γ = (rootSystem H).root β - (rootSystem H).root α :=
          LinearMap.ext fun x => (sub_eq_add_neg (β.1 x) (α.1 x)).symm
        refine ih γ (hβ.sub hα hγ) (fun e' => ?_) _ hxf
        have h2 : (β.1 : H → K) = 2 • (α.1 : H → K) := funext fun x => by
          have := LinearMap.congr_fun hγ x
          rw [e', LinearMap.sub_apply] at this
          change α.1 x = β.1 x - α.1 x at this
          rw [Pi.smul_apply, two_smul]
          linear_combination -this
        refine β.1.genWeightSpace_ne_bot _ ?_
        rw [show ⇑β.1 = 2 • (α.1 : H → K) from h2]
        exact rootSpace_two_smul α.1 (Finset.mem_filter.1 α.2).2
  set u := (ι K f) ^ (n + 1) • g with hu
  have hu' := mem_weightSpace_iff.1 (pow_ι_smul_mem_weightSpace hf hgw (n + 1))
  have hn' : ∀ β : H.root, b.IsPos β → ∀ x ∈ rootSpace H (β.1 : H → K), ι K x • u = 0 := by
    intro β hβ x hx
    rcases eq_or_ne β α with rfl | hβα
    · obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨e, he⟩ : rootSpace H (β.1 : H → K))
        fun h => t.e_ne_zero (congrArg Subtype.val h)).1
        (finrank_rootSpace_eq_one β.1 (Finset.mem_filter.1 β.2).2) ⟨x, hx⟩
      have hx' : x = c • e := (congrArg Subtype.val hc).symm
      rw [hx', map_smul, smul_assoc, hu,
        ι_e_smul_pow_succ_ι_f_smul t ((hh _).trans (by rw [hμ])) n, hn β hβ e he, smul_zero,
        zero_add, sub_self, mul_zero, zero_smul, smul_zero]
    · exact hkill (n + 1) β hβ hβα x hx
  have hgen : ∀ m : V, ∃ r : UniversalEnvelopingAlgebra K L, r • u = m := fun m =>
    IsSimpleModule.toSpanSingleton_surjective (UniversalEnvelopingAlgebra K L) hne m
  obtain ⟨k, l, -, -, hval⟩ := exists_list_of_weightSpace_ne_bot hn' hu' hgen
    ((Submodule.ne_bot_iff _).2 ⟨g, hgw, fun h => hne (by rw [hu, h, smul_zero])⟩)
  rw [LinearMap.add_apply, LinearMap.smul_apply, root_apply_sum_coroot,
    show b.height ((rootSystem H).reflectionPerm α α) = -b.height α from
      b.height_reflectionPerm_self α, RootPairing.Base.height_one_of_mem_support hα,
    nsmul_eq_mul] at hval
  have h0 : ((n + 1 + k : ℕ) : K) = 0 := by
    push_cast at hval ⊢
    linear_combination hval / 2
  exact absurd (Nat.cast_eq_zero.1 h0) (by omega)

variable [IsSimpleModule (UniversalEnvelopingAlgebra K L) V] (hg : g ≠ 0)
  (hn : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ι K x • g = 0)
  (hh : ∀ h : H, ι K (h : L) • g = μ h • g) (hμ : IsDominantWeight H b μ)

include hg hn hh hμ

/-- The negative root vectors of the simple roots act locally nilpotently. -/
theorem exists_pow_ι_smul_eq_zero {α : H.root} (hα : α ∈ b.support) {e f : L}
    (t : IsSl2Triple ((coroot α.1 : H) : L) e f) (he : e ∈ rootSpace H (α.1 : H → K))
    (hf : f ∈ rootSpace H (((rootSystem H).reflectionPerm α α).1 : H → K)) (w : V) :
    ∃ N : ℕ, (ι K f) ^ N • w = 0 := by
  have hgen : ∀ m : V, ∃ r : UniversalEnvelopingAlgebra K L, r • g = m := fun m =>
    IsSimpleModule.toSpanSingleton_surjective (UniversalEnvelopingAlgebra K L) hg m
  obtain ⟨n, hn'⟩ := hμ α (RootPairing.Base.isPos_of_mem_support hα)
  have hlow : ∀ m w, IsLowered H b g m w → ∃ N : ℕ, (ι K f) ^ N • w = 0 := by
    intro m w hw
    induction hw with
    | zero => exact ⟨n + 1, pow_succ_ι_smul_highest_eq_zero hn hh hα t he hf hn'⟩
    | @step m w β y _ _ _ ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨k, hk⟩ := LieAlgebra.isNilpotent_ad_of_mem_rootSpace H
        (show (((rootSystem H).reflectionPerm α α).1 : H → K) ≠ 0 from
          (Finset.mem_filter.1 ((rootSystem H).reflectionPerm α α).2).2) hf
      exact ⟨k + N, pow_ι_smul_ι_smul_eq_zero k N (by rw [hk]; rfl) hN⟩
  have hw : w ∈ Submodule.span K {w : V | ∃ m, IsLowered H b g m w} := by
    rw [span_isLowered_eq_top H b hn hh hgen]
    trivial
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨m, hw⟩ := hw; exact hlow m w hw
  | zero => exact ⟨0, smul_zero _⟩
  | add v v' _ _ h h' =>
    obtain ⟨N, hN⟩ := h
    obtain ⟨N', hN'⟩ := h'
    refine ⟨N' + N, ?_⟩
    rw [smul_add, pow_add, mul_smul, mul_smul, hN, smul_zero, zero_add, ← mul_smul, ← pow_add,
      add_comm N' N, pow_add, mul_smul, hN', smul_zero]
  | smul c v _ h =>
    obtain ⟨N, hN⟩ := h
    exact ⟨N, by rw [smul_comm, hN, smul_zero]⟩

/-- The weights take integers at the coroots. -/
theorem exists_int_of_weightSpace_ne_bot {ν : Dual K H} (hν : weightSpace H V ν ≠ ⊥) (α : H.root) :
    ∃ z : ℤ, ν (coroot α.1) = z := by
  obtain ⟨-, l, -, rfl, -⟩ := exists_list_of_weightSpace_ne_bot hn hh
    (fun m => IsSimpleModule.toSpanSingleton_surjective (UniversalEnvelopingAlgebra K L) hg m) hν
  clear hν
  induction l with
  | nil => simpa using hμ.exists_int α
  | cons β l ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨z', hz'⟩ := exists_int_root α β
    exact ⟨z' + z, by rw [List.map_cons, List.sum_cons, add_left_comm, LinearMap.add_apply, hz,
      hz', Int.cast_add]⟩

/-- The weights are stable under the reflection of a simple root. -/
theorem weightSpace_reflection_ne_bot_of_mem_support {β : H.root} (hβ : β ∈ b.support)
    {ν : Dual K H} (hν : weightSpace H V ν ≠ ⊥) :
    weightSpace H V ((rootSystem H).reflection β ν) ≠ ⊥ := by
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hν
  obtain ⟨e, f, t, he, hf⟩ := exists_sl2_of_root β
  obtain ⟨z, hz⟩ := exists_int_of_weightSpace_ne_bot hg hn hh hμ hν β
  have heig : ι K ((coroot β.1 : H) : L) • w = (z : K) • w := by
    rw [mem_weightSpace_iff.1 hw, hz]
  have hrefl : (rootSystem H).reflection β ν = ν - (z : K) • (rootSystem H).root β := by
    rw [RootPairing.reflection_apply]
    exact congrArg (fun c : K => ν - c • (rootSystem H).root β) hz
  rcases le_total 0 z with hpos | hneg
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
    refine (Submodule.ne_bot_iff _).2 ⟨_, ?_, pow_ι_f_smul_ne_zero t hw0
      (by simpa using heig) (exists_pow_ι_smul_eq_zero_of_isPos hn hh
        (fun m => IsSimpleModule.toSpanSingleton_surjective (UniversalEnvelopingAlgebra K L)
          hg m) (RootPairing.Base.isPos_of_mem_support hβ) he w)⟩
    have h := pow_ι_smul_mem_weightSpace hf hw k
    rw [(rootSystem H).root_reflectionPerm, RootPairing.reflection_apply_self] at h
    rw [hrefl]
    simpa [Nat.cast_smul_eq_nsmul, sub_eq_add_neg] using h
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hneg)
    obtain rfl : z = -(k : ℤ) := by omega
    refine (Submodule.ne_bot_iff _).2 ⟨_, ?_, pow_ι_f_smul_ne_zero (b := k) t.symm hw0
      (by rw [map_neg, neg_smul, heig, ← neg_smul]; simp)
      (exists_pow_ι_smul_eq_zero hg hn hh hμ hβ t he hf w)⟩
    rw [hrefl]
    rw [show ν - ((-(k : ℤ) : ℤ) : K) • (rootSystem H).root β = ν + k • (rootSystem H).root β from
      LinearMap.ext fun x => by simp [nsmul_eq_mul]]
    exact pow_ι_smul_mem_weightSpace he hw k

/-- The weights are stable under the reflections of the Weyl group. -/
theorem weightSpace_reflection_ne_bot (α : H.root) :
    ∀ ν : Dual K H, weightSpace H V ν ≠ ⊥ →
      weightSpace H V ((rootSystem H).reflection α ν) ≠ ⊥ := by
  let := (rootSystem H).indexNeg
  refine b.induction_reflect α (p := fun α => ∀ ν : Dual K H, weightSpace H V ν ≠ ⊥ →
    weightSpace H V ((rootSystem H).reflection α ν) ≠ ⊥) (fun β hβ ν hν => ?_)
    (fun β hβ _ hν => weightSpace_reflection_ne_bot_of_mem_support hg hn hh hμ hβ hν)
    fun β γ hβ hγ ν hν => ?_
  · rw [RootPairing.reflection_reflectionPerm]
    simpa using hβ ν hν
  · rw [RootPairing.reflection_reflectionPerm]
    exact weightSpace_reflection_ne_bot_of_mem_support hg hn hh hμ hγ
      (hβ _ (weightSpace_reflection_ne_bot_of_mem_support hg hn hh hμ hγ hν))

end LieAlgebra.IsKilling

end
