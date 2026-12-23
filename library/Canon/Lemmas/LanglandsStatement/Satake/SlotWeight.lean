/-
Weights of the slots of a window under a cocharacter and rotation.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.LanglandsStatement.Satake.WeightSlots

/-!
# Weights of slots

The one-parameter group `M γ` times rotation scales the slot `(a, s)` of a weight basis with weights
`χ` by the power `M γ χ_a + s`, so the coordinate from a slot `p` to a slot `q` of a chart by the
difference. If `γ` separates the weights and `2 N ≤ M`, then the coordinates from the slots of the
lattice of `t^l` to the others have non-zero weights, of the sign of the difference of `γ`, negative
where it is zero.

## Main definitions

* `LanglandsStatement.slotWeight`, `LanglandsStatement.coordinateWeight`.

## Main results

* `LanglandsStatement.coordinateWeight_neg_iff`, `LanglandsStatement.coordinateWeight_pos_iff`.
* `HopfAlgebra.BorelTorus.exists_separating_cocharacter`: regular separating cocharacters.
-/

noncomputable section

universe u

theorem AddMonoidHom.exists_pos_and_ne_zero {X : Type*} [AddCommGroup X] [Module.Free ℤ X]
    (R T : Finset X) {γ₀ : X →+ ℤ} (h₀ : ∀ α ∈ R, 0 < γ₀ α) (hT : ∀ d ∈ T, d ≠ 0) :
    ∃ γ : X →+ ℤ, (∀ α ∈ R, 0 < γ α) ∧ ∀ d ∈ T, γ d ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨γ₀, h₀, by simp⟩
  | insert d T _ ih =>
    obtain ⟨γ, hR, hγ⟩ := ih fun e he => hT e (Finset.mem_insert_of_mem he)
    by_cases hd : γ d ≠ 0
    · exact ⟨γ, hR, by simpa [hd] using hγ⟩
    rw [not_not] at hd
    let B := Module.Free.chooseBasis ℤ X
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1
      (B.repr.map_ne_zero_iff.2 (hT d (Finset.mem_insert_self d T)))
    let ψ : X →+ ℤ := (B.coord i).toAddMonoidHom
    let K : ℤ := 1 + ∑ e ∈ R ∪ T, |ψ e|
    have hK : ∀ e ∈ R ∪ T, |ψ e| < K := fun e he => by
      have := Finset.single_le_sum (f := fun e => |ψ e|) (fun e _ => abs_nonneg _) he
      omega
    have happ : ∀ e, (K • γ + ψ) e = K * γ e + ψ e := fun e => by simp
    refine ⟨K • γ + ψ, fun α hα => ?_, fun e he => ?_⟩
    · rw [happ]
      have := (abs_lt.1 (hK α (Finset.mem_union_left _ hα))).1
      nlinarith [hR α hα, abs_nonneg (ψ α), hK α (Finset.mem_union_left _ hα)]
    · rw [happ]
      rcases Finset.mem_insert.1 he with rfl | he
      · simpa [hd] using (show ψ e ≠ 0 by simpa [ψ] using hi)
      · have h1 := abs_lt.1 (hK e (Finset.mem_union_right _ he))
        rcases lt_or_gt_of_ne (hγ e he) with h | h <;> intro h0 <;> nlinarith

namespace LanglandsStatement

variable {X : Type*} [AddCommGroup X] {n N : ℕ}

/-- The weight of the slot `(a, s)` under `M γ` and rotation. -/
def slotWeight (γ : X →+ ℤ) (M : ℤ) (χ : Fin n → X) (p : ULift.{u} (Fin n × Fin (2 * N))) : ℤ :=
  M * γ (χ p.down.1) + ((p.down.2 : ℕ) : ℤ)

/-- The weight of the coordinate from the slot `p` to the slot `q` of a chart. -/
def coordinateWeight (γ : X →+ ℤ) (M : ℤ) (χ : Fin n → X)
    (p q : ULift.{u} (Fin n × Fin (2 * N))) : ℤ :=
  slotWeight γ M χ q - slotWeight γ M χ p

variable {γ l : X →+ ℤ} {M : ℤ} {χ : Fin n → X} {p q : ULift.{u} (Fin n × Fin (2 * N))}

/-- A coordinate from a lattice slot to another has positive weight exactly when it raises `γ`. -/
theorem coordinateWeight_pos_iff (hM : 2 * (N : ℤ) ≤ M) (hχ : Set.InjOn γ (Set.range χ))
    (hp : InLatticeSlot l χ N p) (hq : ¬InLatticeSlot l χ N q) :
    0 < coordinateWeight γ M χ p q ↔ γ (χ p.down.1) < γ (χ q.down.1) := by
  have hp2 := p.down.2.isLt
  have hq2 := q.down.2.isLt
  simp only [InLatticeSlot, not_le] at hp hq
  simp only [coordinateWeight, slotWeight]
  refine ⟨fun h => ?_, fun h => by nlinarith⟩
  by_contra hle
  rcases (not_lt.1 hle).lt_or_eq with h' | h'
  · nlinarith
  · rw [hχ ⟨_, rfl⟩ ⟨_, rfl⟩ h'] at hq h
    omega

/-- A coordinate from a lattice slot to another has negative weight exactly when it does not raise
`γ`; in particular no weight is zero. -/
theorem coordinateWeight_neg_iff (hM : 2 * (N : ℤ) ≤ M) (hχ : Set.InjOn γ (Set.range χ))
    (hp : InLatticeSlot l χ N p) (hq : ¬InLatticeSlot l χ N q) :
    coordinateWeight γ M χ p q < 0 ↔ γ (χ q.down.1) ≤ γ (χ p.down.1) := by
  refine ⟨fun h => not_lt.1 fun h' =>
    h.not_gt ((coordinateWeight_pos_iff hM hχ hp hq).2 h'), fun h => ?_⟩
  have hp2 := p.down.2.isLt
  have hq2 := q.down.2.isLt
  simp only [InLatticeSlot, not_le] at hp hq
  simp only [coordinateWeight, slotWeight]
  rcases h.lt_or_eq with h' | h'
  · nlinarith
  · rw [hχ ⟨_, rfl⟩ ⟨_, rfl⟩ h'] at hq
    rw [h']
    omega

theorem coordinateWeight_ne_zero (hM : 2 * (N : ℤ) ≤ M) (hχ : Set.InjOn γ (Set.range χ))
    (hp : InLatticeSlot l χ N p) (hq : ¬InLatticeSlot l χ N q) :
    coordinateWeight γ M χ p q ≠ 0 := by
  rcases le_or_gt (γ (χ q.down.1)) (γ (χ p.down.1)) with h | h
  · exact ((coordinateWeight_neg_iff hM hχ hp hq).2 h).ne
  · exact ((coordinateWeight_pos_iff hM hχ hp hq).2 h).ne'

end LanglandsStatement

namespace HopfAlgebra.BorelTorus

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : BorelTorus k H X)

/-- A cocharacter can be positive on the positive roots and separate finitely many weights. -/
theorem exists_separating_cocharacter (hH : IsReductive k H) {S : Set X} (hS : S.Finite) :
    ∃ γ : X →+ ℤ, (∀ α ∈ P.positiveRoots, 0 < γ α) ∧ Set.InjOn γ S := by
  classical
  have : Algebra.Smooth k H := hH.1
  have : P.radical.IsHopfIdeal k := P.isUnipotentRadical.1.2.1.1
  obtain ⟨deg, -, hpos, -⟩ := P.exists_isPositiveGrading_radical hH
  have hfin := P.finite_positiveRoots
  obtain ⟨γ, hγ, hne⟩ := AddMonoidHom.exists_pos_and_ne_zero hfin.toFinset
    (((hS.toFinset ×ˢ hS.toFinset).image fun e => e.1 - e.2).erase 0)
    (fun α hα => hpos α (hfin.mem_toFinset.1 hα)) fun d hd => Finset.ne_of_mem_erase hd
  refine ⟨γ, fun α hα => hγ α (hfin.mem_toFinset.2 hα), fun x hx y hy hxy => by_contra fun h => ?_⟩
  exact hne (x - y) (Finset.mem_erase.2 ⟨sub_ne_zero.2 h, Finset.mem_image.2
    ⟨(x, y), Finset.mem_product.2 ⟨hS.mem_toFinset.2 hx, hS.mem_toFinset.2 hy⟩, rfl⟩⟩)
    (by rw [map_sub, hxy, sub_self])

end HopfAlgebra.BorelTorus
