/-
Roots of a Lie algebra with Chevalley generators of type `A₂`, and triples along two steps.
-/
import Canon.Algebra.Lie.BelavinDrinfeld.Constant
import Canon.Lemmas.Lie.BasisRootBase
import Canon.Lemmas.Lie.Split.FiniteType
import Canon.Lemmas.LieAlgebra.Classification.ClassicalA
import Canon.Lemmas.QuantumGroup.CartanExamples
import Mathlib.Algebra.Lie.Basis.Base
import Mathlib.Data.Complex.Basic

/-!
# Chevalley generators of type `A₂`

For Chevalley generators with Cartan matrix `A₂` and simple roots `α₀`, `α₁`: the sum `α₀ + α₁`
is a root of height two, the simple roots are independent, and the root spaces of `α₀`, `α₁`, as
well as those of `α₀`, `-(α₀ + α₁)`, generate with their negatives the whole algebra.  For a triple
`a ↦ c ↦ d` on labels with vectors `v 1`, `v 0`, `-(v 0 + v 1)` the additive extension and the
iterates that stay among natural combinations of the first two vectors are computed.  Examples
of such generators and of an automorphism are given for `sl₃` over the complex numbers.

## Main definitions

* `LieAlgebra.BelavinDrinfeldTriple.ofChain`: the triple `a ↦ c ↦ d` on three different labels.
-/

noncomputable section

open LieModule Module

namespace LieAlgebra

namespace BelavinDrinfeldTriple

section OfChain

variable {K V ι : Type*} [CommRing K] [AddCommGroup V] [Module K V] [DecidableEq ι]
  {B : LinearMap.BilinForm K V} {α : ι → V} (a c d : ι) (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d)
  (haa : B (α c) (α c) = B (α a) (α a)) (hcc : B (α d) (α d) = B (α c) (α c))
  (hxy : B (α c) (α d) = B (α a) (α c)) (hyx : B (α d) (α c) = B (α c) (α a))

/-- The triple with `a ↦ c ↦ d`. -/
def ofChain : BelavinDrinfeldTriple B α where
  source := {a, c}
  target := {c, d}
  map := ((Equiv.swap c d).trans (Equiv.swap a c)).subtypeEquiv fun x => by
    simp only [Finset.mem_insert, Finset.mem_singleton, Equiv.trans_apply, Equiv.swap_apply_def]
    grind
  form_map := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp_all [Equiv.swap_apply_def, Ne.symm]
  nilpotent := by
    rintro ⟨x, hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · refine ⟨1, ![⟨x, by simp⟩, ⟨c, by simp⟩], rfl, fun j => ?_, ?_⟩
      · obtain rfl := Subsingleton.elim j 0
        simp [Equiv.swap_apply_def, hac, had]
      · simp [Equiv.swap_apply_def, Ne.symm hcd, Ne.symm had]
    · refine ⟨0, fun _ => ⟨x, by simp⟩, rfl, fun j => j.elim0, ?_⟩
      simp [Equiv.swap_apply_def, Ne.symm hcd, Ne.symm had]

end OfChain

section Chain

variable {K V ι : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V} {α : ι → V} {v : Fin 2 → V} (hv : LinearIndependent K v)
  (T : BelavinDrinfeldTriple B α) (γ₁ γ₀ : T.source) (hne : γ₁ ≠ γ₀)
  (hγ : ∀ γ, γ = γ₁ ∨ γ = γ₀) (h₁ : α γ₁ = v 1) (h₀ : α γ₀ = v 0)
  (hm₁ : α (T.map γ₁) = v 0) (hm₀ : α (T.map γ₀) = -(v 0 + v 1))

omit [CharZero K] in
/-- The coefficients of a combination of two independent vectors. -/
theorem coeff_ext {a a' c c' : K} (hv : LinearIndependent K v)
    (h : a • v 0 + c • v 1 = a' • v 0 + c' • v 1) : a = a' ∧ c = c' := by
  have h' := Fintype.linearIndependent_iffₛ.1 hv ![a, c] ![a', c'] (by
    simpa [Fin.sum_univ_two] using h)
  exact ⟨by simpa using h' 0, by simpa using h' 1⟩

include hne hγ

omit [CharZero K] in
/-- A sum over the two labels. -/
theorem sum_pair_source {M : Type*} [AddCommMonoid M] (F : T.source → M) :
    ∑ γ, F γ = F γ₁ + F γ₀ := by
  classical
  rw [show (Finset.univ : Finset T.source) = {γ₁, γ₀} from
    Finset.ext fun γ => iff_of_true (Finset.mem_univ _) (by simpa using hγ γ)]
  exact Finset.sum_pair hne

include h₁ h₀

omit [CharZero K] in
/-- The natural combinations of the two labels. -/
theorem sum_chain (c : T.source → ℕ) :
    ∑ γ, c γ • α γ = (c γ₁ : K) • v 1 + (c γ₀ : K) • v 0 := by
  rw [sum_pair_source T γ₁ γ₀ hne hγ, h₁, h₀, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

include hv hm₁ hm₀

/-- The additive extension: `a v₁ + c v₀` goes to `(a - c) v₀ - c v₁`. -/
theorem maps_chain_iff {x y : V} {a c : ℤ} (hx : x = (a : K) • v 1 + (c : K) • v 0) :
    T.Maps x y ↔ y = ((a : K) - c) • v 0 + (-c : K) • v 1 := by
  have key : ∀ d : T.source → ℤ, (x = ∑ γ, d γ • α γ) ↔ d γ₁ = a ∧ d γ₀ = c := by
    intro d
    rw [sum_pair_source T γ₁ γ₀ hne hγ, h₁, h₀, hx, ← Int.cast_smul_eq_zsmul K,
      ← Int.cast_smul_eq_zsmul K]
    refine ⟨fun e => ?_, fun e => by rw [e.1, e.2]⟩
    have e' := coeff_ext (a := (c : K)) (c := (a : K)) (a' := (d γ₀ : K)) (c' := (d γ₁ : K)) hv
      (by rw [add_comm, e, add_comm])
    exact ⟨(Int.cast_injective e'.2).symm, (Int.cast_injective e'.1).symm⟩
  have img : ∀ d : T.source → ℤ, ∑ γ, d γ • α (T.map γ) =
      (d γ₁ : K) • v 0 + (d γ₀ : K) • -(v 0 + v 1) := fun d => by
    rw [sum_pair_source T γ₁ γ₀ hne hγ, hm₁, hm₀, ← Int.cast_smul_eq_zsmul K,
      ← Int.cast_smul_eq_zsmul K]
  constructor
  · rintro ⟨d, h1, h2⟩
    obtain ⟨ha, hc⟩ := (key d).1 h1
    rw [h2, img, ha, hc]
    module
  · intro hy
    classical
    refine ⟨fun γ => if γ = γ₁ then a else c, (key _).2 ⟨if_pos rfl, if_neg hne.symm⟩, ?_⟩
    rw [img, if_pos rfl, if_neg hne.symm, hy]
    module

/-- The first two iterates of the vector `v₁`. -/
theorem mapsPow_chain : T.MapsPow 1 (v 1) (v 0) ∧ T.MapsPow 2 (v 1) (-(v 0 + v 1)) := by
  have h1 : T.MapsPow 1 (v 1) (v 0) :=
    ⟨_, rfl, (maps_chain_iff hv T γ₁ γ₀ hne hγ h₁ h₀ hm₁ hm₀ (a := 1) (c := 0) (by simp)).2
      (by simp)⟩
  refine ⟨h1, _, h1, (maps_chain_iff hv T γ₁ γ₀ hne hγ h₁ h₀ hm₁ hm₀ (a := 0) (c := 1)
    (by simp)).2 ?_⟩
  push_cast
  module

open Classical in
/-- A combination equal to `± v₁` that stays natural under `k` iterates is `v₁` with `k ≤ 2`. -/
theorem chain_coeff_one {k : ℕ} {c : T.source → ℕ}
    (hc : ∑ γ, c γ • α γ = v 1 ∨ ∑ γ, c γ • α γ = -v 1) (hk : 1 ≤ k)
    (hi : ∀ i < k, ∃ x, T.MapsPow i (∑ γ, c γ • α γ) x ∧
      ∃ d : T.source → ℕ, x = ∑ γ, d γ • α γ) :
    (k = 1 ∨ k = 2) ∧ c = fun γ => if γ = γ₁ then 1 else 0 := by
  have hsum := sum_chain T γ₁ γ₀ hne hγ h₁ h₀ (K := K)
  rw [hsum] at hc
  rcases hc with hc | hc
  · obtain ⟨e₀, e₁⟩ := coeff_ext (a := (c γ₀ : K)) (c := (c γ₁ : K)) (a' := 0) (c' := 1) hv
      (by rw [add_comm, hc]; simp)
    have hc₀ : c γ₀ = 0 := by exact_mod_cast e₀
    have hc₁ : c γ₁ = 1 := by exact_mod_cast e₁
    refine ⟨?_, funext fun γ => ?_⟩
    · by_contra hcon
      obtain ⟨x, ⟨z, ⟨w, (hw : _ = w), hwz⟩, hzx⟩, d, hx⟩ := hi 2 (by omega)
      rw [hsum, hc₀, hc₁, Nat.cast_one, one_smul, Nat.cast_zero, zero_smul, add_zero] at hw
      subst hw
      rw [maps_chain_iff hv T γ₁ γ₀ hne hγ h₁ h₀ hm₁ hm₀ (a := 1) (c := 0) (by simp)] at hwz
      rw [maps_chain_iff hv T γ₁ γ₀ hne hγ h₁ h₀ hm₁ hm₀ (a := 0) (c := 1) (by simp [hwz])] at hzx
      rw [hsum] at hx
      obtain ⟨-, e⟩ := coeff_ext (a := (d γ₀ : K)) (c := (d γ₁ : K)) (a' := -1) (c' := -1) hv
        (by rw [add_comm, ← hx, hzx]; simp)
      have : ((d γ₁ + 1 : ℕ) : K) = 0 := by push_cast; linear_combination e
      exact absurd this (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
    · rcases hγ γ with rfl | rfl
      · rw [if_pos rfl, hc₁]
      · rw [if_neg hne.symm, hc₀]
  · obtain ⟨-, e⟩ := coeff_ext (a := (c γ₀ : K)) (c := (c γ₁ : K)) (a' := 0) (c' := -1) hv
      (by rw [add_comm, hc]; simp)
    have : ((c γ₁ + 1 : ℕ) : K) = 0 := by push_cast; linear_combination e
    exact absurd this (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))

/-- A combination equal to `± (v₁ + v₀)` that stays natural under `k` iterates is `v₁ + v₀` with
`k = 1`. -/
theorem chain_coeff_two {k : ℕ} {c : T.source → ℕ}
    (hc : ∑ γ, c γ • α γ = v 1 + v 0 ∨ ∑ γ, c γ • α γ = -(v 1 + v 0)) (hk : 1 ≤ k)
    (hi : ∀ i < k, ∃ x, T.MapsPow i (∑ γ, c γ • α γ) x ∧
      ∃ d : T.source → ℕ, x = ∑ γ, d γ • α γ) :
    k = 1 ∧ c = fun _ => 1 := by
  have hsum := sum_chain T γ₁ γ₀ hne hγ h₁ h₀ (K := K)
  rw [hsum] at hc
  rcases hc with hc | hc
  · obtain ⟨e₀, e₁⟩ := coeff_ext (a := (c γ₀ : K)) (c := (c γ₁ : K)) (a' := 1) (c' := 1) hv
      (by rw [add_comm, hc]; module)
    have hc₀ : c γ₀ = 1 := by exact_mod_cast e₀
    have hc₁ : c γ₁ = 1 := by exact_mod_cast e₁
    refine ⟨?_, funext fun γ => ?_⟩
    · by_contra hcon
      obtain ⟨x, ⟨w, (hw : _ = w), hwx⟩, d, hx⟩ := hi 1 (by omega)
      rw [maps_chain_iff hv T γ₁ γ₀ hne hγ h₁ h₀ hm₁ hm₀ (a := 1) (c := 1)
        (by rw [← hw, hsum, hc₀, hc₁]; simp)] at hwx
      rw [hsum] at hx
      obtain ⟨-, e⟩ := coeff_ext (a := (d γ₀ : K)) (c := (d γ₁ : K)) (a' := 0) (c' := -1) hv
        (by rw [add_comm, ← hx, hwx]; simp)
      have : ((d γ₁ + 1 : ℕ) : K) = 0 := by push_cast; linear_combination e
      exact absurd this (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
    · rcases hγ γ with rfl | rfl <;> assumption
  · obtain ⟨-, e⟩ := coeff_ext (a := (c γ₀ : K)) (c := (c γ₁ : K)) (a' := -1) (c' := -1) hv
      (by rw [add_comm, hc]; module)
    have : ((c γ₁ + 1 : ℕ) : K) = 0 := by push_cast; linear_combination e
    exact absurd this (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))

end Chain

end BelavinDrinfeldTriple

namespace TypeATwo

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g]
  [FiniteDimensional K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
  (b : LieAlgebra.Basis (Fin 2) H)

omit [CharZero K] [FiniteDimensional K g] in
/-- The generator `e i` lies in the root space of the simple root. -/
theorem e_mem_rootSpace (i : Fin 2) : b.e i ∈ rootSpace H (b.baseSupp i) := by
  refine weightSpace_le_genWeightSpace g _ ((mem_weightSpace _ _).2 fun x => ?_)
  exact (b.baseSupp_apply_smul_e i x).symm

omit [CharZero K] [FiniteDimensional K g] in
/-- The generator `f i` lies in the root space of the negative simple root. -/
theorem f_mem_rootSpace (i : Fin 2) : b.f i ∈ rootSpace H ⇑(-b.baseSupp i) := by
  refine weightSpace_le_genWeightSpace g _ ((mem_weightSpace _ _).2 fun x => ?_)
  rw [LinearMap.neg_apply, neg_smul, b.baseSupp_apply_smul_f i x, neg_neg]

omit [CharZero K] [FiniteDimensional K g] in
/-- The bracket of `e 0` and `e 1` lies in the root space of `α₀ + α₁`, that of `f 0` and `f 1`
in the opposite one. -/
theorem lie_mem_rootSpace :
    ⁅b.e 0, b.e 1⁆ ∈ rootSpace H ⇑(b.baseSupp 0 + b.baseSupp 1) ∧
      ⁅b.f 0, b.f 1⁆ ∈ rootSpace H ⇑(-(b.baseSupp 0 + b.baseSupp 1)) := by
  refine ⟨?_, ?_⟩
  · exact lie_mem_genWeightSpace_of_mem_genWeightSpace (e_mem_rootSpace b 0) (e_mem_rootSpace b 1)
  · rw [neg_add]
    exact lie_mem_genWeightSpace_of_mem_genWeightSpace (f_mem_rootSpace b 0) (f_mem_rootSpace b 1)

omit [CharZero K] [FiniteDimensional K g] in
open BelavinDrinfeld in
/-- Two labels with the simple roots generate everything. -/
theorem rootSubalgebra_eq_top {ι : Type*} (α : ι → Dual K H) {s : Finset ι} {a c : ι}
    (ha : a ∈ s) (hc : c ∈ s) (h0 : α a = b.baseSupp 0) (h1 : α c = b.baseSupp 1) :
    rootSubalgebra α s = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← b.span_ef, LieSubalgebra.lieSpan_le]
  have key : ∀ i x, (x ∈ rootSpace H (b.baseSupp i) ∨ x ∈ rootSpace H ⇑(-b.baseSupp i)) →
      x ∈ rootSubalgebra α s := by
    intro i x hx
    match i with
    | 0 => exact LieSubalgebra.subset_lieSpan (Set.mem_iUnion₂.2 ⟨a, ha, by rw [h0]; exact hx⟩)
    | 1 => exact LieSubalgebra.subset_lieSpan (Set.mem_iUnion₂.2 ⟨c, hc, by rw [h1]; exact hx⟩)
  rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact key i _ (Or.inl (e_mem_rootSpace b i))
  · exact key i _ (Or.inr (f_mem_rootSpace b i))

variable [IsKilling K g] [IsTriangularizable K H g] in
/-- The sum of the simple roots has height two. -/
theorem height_of_root_add {θ : H.root}
    (hθ : (IsKilling.rootSystem H).root θ = b.baseSupp 0 + b.baseSupp 1) :
    b.base.height θ = 2 := by
  have h : (IsKilling.rootSystem H).root θ =
      (IsKilling.rootSystem H).root (b.baseSupportEquiv 0).1 +
        (IsKilling.rootSystem H).root (b.baseSupportEquiv 1).1 := by
    rw [hθ]
    congr 1
  rw [RootPairing.Base.height_add b.base h,
    RootPairing.Base.height_one_of_mem_support (b.baseSupportEquiv 0).2,
    RootPairing.Base.height_one_of_mem_support (b.baseSupportEquiv 1).2]
  rfl

variable {b} (hA : b.A = !![2, -1; -1, 2])
include hA

omit [CharZero K] [FiniteDimensional K g] [H.IsCartanSubalgebra] in
/-- The bracket recovering `e 1`. -/
theorem lie_f_lie_e_e : ⁅b.f 0, ⁅b.e 0, b.e 1⁆⁆ = b.e 1 := by
  rw [leibniz_lie, ← lie_skew (b.f 0) (b.e 0), (b.sl2 0).lie_e_f, ← lie_skew (b.f 0) (b.e 1),
    b.lie_e_f_ne 1 0 (by decide), neg_zero, lie_zero, add_zero, neg_lie, b.lie_h_e, hA]
  simp

omit [CharZero K] [FiniteDimensional K g] [H.IsCartanSubalgebra] in
/-- The bracket recovering `f 1`. -/
theorem lie_e_lie_f_f : ⁅b.e 0, ⁅b.f 0, b.f 1⁆⁆ = b.f 1 := by
  rw [leibniz_lie, (b.sl2 0).lie_e_f, b.lie_e_f_ne 0 1 (by decide), lie_zero, add_zero,
    b.lie_h_f, hA]
  simp

omit [CharZero K] [FiniteDimensional K g] in
open BelavinDrinfeld in
/-- The labels of `α₀` and `-(α₀ + α₁)` generate everything. -/
theorem rootSubalgebra_eq_top_of_neg_add {ι : Type*} (α : ι → Dual K H) {s : Finset ι} {a c : ι}
    (ha : a ∈ s) (hc : c ∈ s) (h0 : α a = b.baseSupp 0)
    (h1 : α c = -(b.baseSupp 0 + b.baseSupp 1)) :
    rootSubalgebra α s = ⊤ := by
  set S := rootSubalgebra α s
  have hmem : ∀ j ∈ s, ∀ x, (x ∈ rootSpace H (α j) ∨ x ∈ rootSpace H ⇑(-α j)) → x ∈ S :=
    fun j hj x hx => LieSubalgebra.subset_lieSpan (Set.mem_iUnion₂.2 ⟨j, hj, hx⟩)
  have he : b.e 0 ∈ S := hmem a ha _ (Or.inl (h0 ▸ e_mem_rootSpace b 0))
  have hf : b.f 0 ∈ S := hmem a ha _ (Or.inr (h0 ▸ f_mem_rootSpace b 0))
  have hee : ⁅b.e 0, b.e 1⁆ ∈ S := hmem c hc _ (Or.inr (by
    rw [h1, neg_neg]; exact (lie_mem_rootSpace b).1))
  have hff : ⁅b.f 0, b.f 1⁆ ∈ S := hmem c hc _ (Or.inl (by
    rw [h1]; exact (lie_mem_rootSpace b).2))
  refine eq_top_iff.2 ?_
  rw [← b.span_ef, LieSubalgebra.lieSpan_le]
  rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩) <;>
    match i with
    | 0 => assumption
    | 1 => ?_
  · exact lie_f_lie_e_e hA ▸ S.lie_mem hf hee
  · exact lie_e_lie_f_f hA ▸ S.lie_mem he hff

variable [IsKilling K g] [IsTriangularizable K H g]

/-- The sum of the simple roots is a root. -/
theorem exists_root_add :
    ∃ θ : H.root, (IsKilling.rootSystem H).root θ = b.baseSupp 0 + b.baseSupp 1 := by
  have hne : ⁅b.e 0, b.e 1⁆ ≠ 0 := fun h => (b.sl2 1).e_ne_zero (by
    rw [← lie_f_lie_e_e hA, h, lie_zero])
  let w : Weight K H g := ⟨⇑(b.baseSupp 0 + b.baseSupp 1), fun h =>
    hne ((LieSubmodule.mem_bot _).1 (h.le (lie_mem_rootSpace b).1))⟩
  have hw : w.IsNonZero := by
    intro h
    have h0 : b.baseSupp 0 + b.baseSupp 1 = 0 := LinearMap.ext fun x => congrFun h x
    have := BelavinDrinfeldTriple.coeff_ext (a := (1 : K)) (c := 1) (a' := 0) (c' := 0)
      b.linearIndependent_baseSupp
      (by simpa using h0)
    exact one_ne_zero this.1
  exact ⟨⟨w, by simpa [LieSubalgebra.root] using hw⟩, LinearMap.ext fun _ => rfl⟩

omit [FiniteDimensional K g] [H.IsCartanSubalgebra] [IsKilling K g]
  [IsTriangularizable K H g] in
/-- For an invariant form pairing each `f i` with `e i` to one, three labels of the vectors `α₁`,
`α₀`, `-(α₀ + α₁)` carry the triple along two steps. -/
theorem exists_chainTriple {ι : Type*} [DecidableEq ι] {B : LinearMap.BilinForm K g}
    (hB : B.lieInvariant g) (hfe : ∀ i, B (b.f i) (b.e i) = 1) (α : ι → Dual K H) {a c d : ι}
    (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d) (ha : α a = b.baseSupp 1) (hc : α c = b.baseSupp 0)
    (hd : α d = -(b.baseSupp 0 + b.baseSupp 1)) :
    ∃ (T : BelavinDrinfeldTriple (H.dualForm B) α) (γ₁ γ₀ : T.source),
      γ₁.1 = a ∧ γ₀.1 = c ∧ (∀ γ, γ = γ₁ ∨ γ = γ₀) ∧ (T.map γ₁ : ι) = c ∧ (T.map γ₀ : ι) = d ∧
        (a ∈ T.source ∧ c ∈ T.source) ∧ c ∈ T.target ∧ d ∈ T.target := by
  have hv : ∀ i j, H.dualForm B (b.baseSupp i) (b.baseSupp j) = (b.A i j : K) := fun i j => by
    rw [b.dualForm_baseSupp_of_lieInvariant hB (fun k => by rw [hfe]; exact one_ne_zero), hfe,
      div_one]
  refine ⟨BelavinDrinfeldTriple.ofChain a c d hac had hcd ?_ ?_ ?_ ?_,
    ⟨a, Finset.mem_insert_self _ _⟩, ⟨c, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩,
    rfl, rfl, fun γ => ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  rotate_left 4
  · rcases Finset.mem_insert.1 γ.2 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.1 h))
  all_goals first
    | (simp [ha, hc, hd, hv, hA]; done)
    | (simp [ha, hc, hd, hv, hA]; ring)
    | (change Equiv.swap a c (Equiv.swap c d _) = _; simp [Equiv.swap_apply_def, hac, had,
        Ne.symm hcd, Ne.symm had])
    | simp [BelavinDrinfeldTriple.ofChain]

end TypeATwo

namespace TypeATwo

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `sl₃` with the trace form has such generators. -/
theorem exists_sl_three_basis :
    ∃ (H : LieSubalgebra ℂ (SpecialLinear.sl (Fin 3) ℂ)) (bas : LieAlgebra.Basis (Fin 2) H),
      IsKilling ℂ (SpecialLinear.sl (Fin 3) ℂ) ∧ bas.A = !![2, -1; -1, 2] ∧
        (SpecialLinear.sl (Fin 3) ℂ).matrixTraceForm.lieInvariant (SpecialLinear.sl (Fin 3) ℂ) ∧
        ∀ i, (SpecialLinear.sl (Fin 3) ℂ).matrixTraceForm (bas.f i) (bas.e i) = 1 := by
  obtain ⟨H, bas, hA, hval⟩ := SpecialLinear.exists_basis_cartanMatrix_A_coe (K := ℂ) 2
  have hb : ∀ i j, bas.A i j = (QuantumGroup.CartanDatum.typeA 2).cartan j i := fun i j => by
    rw [hA]
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨H, bas, bas.isKilling (QuantumGroup.CartanDatum.typeA 2) hb
    (bas.isFiniteType_of_field (QuantumGroup.CartanDatum.typeA 2) hb), by rw [hA]; decide,
    LieSubalgebra.matrixTraceForm_lieInvariant _, fun i => ?_⟩
  obtain ⟨-, he, hf⟩ := hval i
  rw [LieSubalgebra.matrixTraceForm_apply, hf, he, Matrix.single_mul_single_same, one_mul,
    Matrix.trace_single_eq_same]

/-- An automorphism of `sl₃` and an element `x` that it moves to an independent `φ x` and back. -/
theorem exists_sl_three_involution :
    ∃ (φ : SpecialLinear.sl (Fin 3) ℂ ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 3) ℂ)
      (x : SpecialLinear.sl (Fin 3) ℂ) (F G : SpecialLinear.sl (Fin 3) ℂ →ₗ[ℂ] ℂ),
      φ (φ x) = x ∧ F x = 1 ∧ F (φ x) = 0 ∧ G x = 0 ∧ G (φ x) = 1 := by
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  have htr : ∀ M : Matrix (Fin 3) (Fin 3) ℂ,
      M ∈ SpecialLinear.sl (Fin 3) ℂ → Matrix.reindexLieEquiv σ M ∈ SpecialLinear.sl (Fin 3) ℂ := by
    intro M (hM : Matrix.trace M = 0)
    change Matrix.trace (Matrix.reindex σ σ M) = 0
    rw [Matrix.trace] at hM ⊢
    rw [← hM, ← σ.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by simp
  let φ : SpecialLinear.sl (Fin 3) ℂ ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 3) ℂ :=
    LieEquiv.ofSubalgebras _ _ (Matrix.reindexLieEquiv σ) (by
      ext M
      refine ⟨?_, fun hM => ⟨_, htr M hM, ?_⟩⟩
      · rintro ⟨N, hN, rfl⟩
        exact htr N hN
      · ext i j
        simp [σ, Matrix.reindexLieEquiv_apply])
  refine ⟨φ, SpecialLinear.single 0 1 (by decide) 1,
    Matrix.entryLinearMap ℂ ℂ 0 1 ∘ₗ (SpecialLinear.sl (Fin 3) ℂ).incl.toLinearMap,
    Matrix.entryLinearMap ℂ ℂ 1 0 ∘ₗ (SpecialLinear.sl (Fin 3) ℂ).incl.toLinearMap, ?_, ?_, ?_, ?_,
    ?_⟩
  · refine Subtype.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [φ, σ, Matrix.reindexLieEquiv_apply, Equiv.swap_apply_def]
  all_goals simp [φ, σ, Matrix.reindexLieEquiv_apply, SpecialLinear.val_single]

end TypeATwo

end LieAlgebra

end
