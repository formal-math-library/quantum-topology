/-
Sums over the maps of a marked set to a finite one with given restrictions and given image.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.GraphMarks.Marking
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Torsion

/-!
# Weighted numbers of extensions

Let functions on the maps of two marked sets to a finite marked set be given.  When their sums over
all extensions of boundary data to marked subsets agree, then so do their sums over the extensions
with a given image.

## Main results

* `UniversalPairing.finsum_markedRange_eq`: the sums over the extensions with a given image agree.
-/

open Function

namespace UniversalPairing

variable {O Q C ι R : Type*} {L M : ι → Type*} [∀ i, Group (L i)] {X W Y V G E : Type*} [Group X]
  [MulAction X W] [Group Y] [MulAction Y V] [Group G] [MulAction G E] [AddCommGroup R]
  {A : Marking O Q C X W} {a : ∀ i, L i →* X} {m : ∀ i, M i → W} {B : Marking O Q C G E}
  [Finite ι] [Finite G] [Finite E] [Finite (X →* G)] [Finite (MulAction.orbitRel.Quotient X W)]

/-- The sum over the extensions with image in a marked subset, in terms of the extensions to the
subset. -/
theorem card_smul_finsum_markedRange_le (σ : ∀ i, L i →* G) (μ : ∀ i, M i → E) (s : B.Sub)
    (F : (X →* G) × (ι → G) × (W → E) → R) :
    Nat.card (ι → s.group) •
        ∑ᶠ f : {f : MarkedExtensions A a m B σ μ // markedRange f ≤ s}, F f.1.1 =
      ∑ᶠ g : {g : ι → G // (∀ i c, g i * σ i c * (g i)⁻¹ ∈ s.group) ∧
          ∀ i t, g i • μ i t ∈ s.carrier},
        ∑ᶠ f : MarkedExtensions A a m s.marking
            (fun i => conjTo s.group (σ i) (g.1 i) (g.2.1 i)) fun i t => ⟨g.1 i • μ i t, g.2.2 i t⟩,
          F (s.group.subtype.comp f.1.1, fun i => f.1.2.1 i * g.1 i, fun w => f.1.2.2 w) := by
  classical
  have := finite_monoidHom_subgroup (X := X) s.group
  have := finite_markedExtensions (a := a) (m := m) (B := B) (σ := σ) (μ := μ) A
  let := Fintype.ofFinite {f : MarkedExtensions A a m B σ μ // markedRange f ≤ s}
  let := Fintype.ofFinite (ι → s.group)
  let := Fintype.ofFinite {g : ι → G // (∀ i c, g i * σ i c * (g i)⁻¹ ∈ s.group) ∧
    ∀ i t, g i • μ i t ∈ s.carrier}
  have := fun τ ν => finite_markedExtensions (a := a) (m := m) (B := s.marking) (σ := τ) (μ := ν) A
  let : ∀ g : {g : ι → G // (∀ i c, g i * σ i c * (g i)⁻¹ ∈ s.group) ∧
      ∀ i t, g i • μ i t ∈ s.carrier}, Fintype (MarkedExtensions A a m s.marking
        (fun i => conjTo s.group (σ i) (g.1 i) (g.2.1 i)) fun i t => ⟨g.1 i • μ i t, g.2.2 i t⟩) :=
    fun g => Fintype.ofFinite _
  simp only [finsum_eq_sum_of_fintype]
  rw [← Fintype.sum_sigma', ← Fintype.sum_equiv (markedLeEquiv a m σ μ A s)
    (fun f => F f.1.1.1) _ fun f => ?_, Fintype.sum_prod_type, ← Finset.sum_nsmul]
  · simp only [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
  · exact congrArg F (Prod.ext rfl
      (Prod.ext (funext fun i => (mul_inv_cancel_left _ _).symm) rfl))

theorem finsum_markedRange_le_eq_sum [Fintype B.Sub] [DecidableLE B.Sub] (σ : ∀ i, L i →* G)
    (μ : ∀ i, M i → E) (s : B.Sub) (F : (X →* G) × (ι → G) × (W → E) → R) :
    ∑ᶠ f : {f : MarkedExtensions A a m B σ μ // markedRange f ≤ s}, F f.1.1 =
      ∑ t with t ≤ s, ∑ᶠ f : {f : MarkedExtensions A a m B σ μ // markedRange f = t}, F f.1.1 := by
  classical
  have := finite_markedExtensions (a := a) (m := m) (B := B) (σ := σ) (μ := μ) A
  let := Fintype.ofFinite {f : MarkedExtensions A a m B σ μ // markedRange f ≤ s}
  let : ∀ t, Fintype {f : MarkedExtensions A a m B σ μ // markedRange f = t} :=
    fun t => Fintype.ofFinite _
  simp only [finsum_eq_sum_of_fintype]
  rw [← Finset.sum_coe_sort (Finset.univ.filter fun t => t ≤ s), ← Fintype.sum_sigma']
  refine Fintype.sum_equiv
    { toFun := fun f => ⟨⟨markedRange f.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, f.2⟩⟩, f.1, rfl⟩
      invFun := fun f => ⟨f.2.1, f.2.2.trans_le (Finset.mem_filter.1 f.1.2).2⟩
      left_inv := fun f => rfl
      right_inv := ?_ } _ _ fun f => rfl
  rintro ⟨⟨t, ht⟩, f, hf⟩
  change markedRange f = t at hf
  subst hf
  rfl

variable [Finite (Y →* G)] [Finite (MulAction.orbitRel.Quotient Y V)] {A' : Marking O Q C Y V}
  {b : ∀ i, L i →* Y} {n : ∀ i, M i → V} {F : (X →* G) × (ι → G) × (W → E) → R}
  {F' : (Y →* G) × (ι → G) × (V → E) → R}

/-- **The sums over the extensions with a given image agree** when the sums over all extensions of
data in marked subsets do. -/
theorem finsum_markedRange_eq [IsAddTorsionFree R]
    (h : ∀ (s : B.Sub) (τ : ∀ i, L i →* s.group) (ν : ∀ i, M i → s.carrier) (g : ι → G),
      ∑ᶠ f : MarkedExtensions A a m s.marking τ ν,
          F (s.group.subtype.comp f.1.1, fun i => f.1.2.1 i * g i, fun w => f.1.2.2 w) =
        ∑ᶠ f : MarkedExtensions A' b n s.marking τ ν,
          F' (s.group.subtype.comp f.1.1, fun i => f.1.2.1 i * g i, fun w => f.1.2.2 w))
    (σ : ∀ i, L i →* G) (μ : ∀ i, M i → E) (s : B.Sub) :
    ∑ᶠ f : {f : MarkedExtensions A a m B σ μ // markedRange f = s}, F f.1.1 =
      ∑ᶠ f : {f : MarkedExtensions A' b n B σ μ // markedRange f = s}, F' f.1.1 := by
  classical
  let := Fintype.ofFinite B.Sub
  refine congrFun (eq_of_sum_le_eq
    (s := fun t => ∑ᶠ f : {f : MarkedExtensions A a m B σ μ // markedRange f = t}, F f.1.1)
    (t := fun t => ∑ᶠ f : {f : MarkedExtensions A' b n B σ μ // markedRange f = t}, F' f.1.1)
    fun t => ?_) s
  rw [← finsum_markedRange_le_eq_sum, ← finsum_markedRange_le_eq_sum]
  refine nsmul_right_injective (Nat.card_pos (α := ι → t.group)).ne' ?_
  change Nat.card (ι → t.group) • _ = Nat.card (ι → t.group) • _
  rw [card_smul_finsum_markedRange_le, card_smul_finsum_markedRange_le]
  exact finsum_congr fun g => h _ _ _ _

end UniversalPairing
