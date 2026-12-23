import Canon.Lemmas.FoamCategories.Bending.RetractLift
import Canon.Lemmas.FoamCategories.Bending.SquareElements

/-!
# The `sl₂` relations in a category with an action of `R(ν)`

Let `R(ν)` act on an object `T` and let `E F`, `F E` and the identity of the weight be retracts of
`T` by the projectors of the thick blocks of the bent words. If the sideways crossing and the
dotted caps (or cups) are intertwined with the crossing elements of the bent squares, then the
column (or row) made of them has a two-sided inverse, as Rouquier's presentation asks.

## Main results

* `FoamCat.Strands.exists_squareInverse_of_le`: the case `0 < b ≤ a`.
* `FoamCat.Strands.exists_squareInverse_of_ge`: the case `0 < a ≤ b`.
-/

universe u v w z t

open CategoryTheory KLRAlgebra

namespace FoamCat.Strands

variable {I : Type u} {k : Type v} [CommRing k] {Γ : Quiver.{w} I} {ν : Multiset I}
  {Λ : Type*} {col : Λ → I}

/-- A cut that fixes every cut: the projector onto the symmetric part of the blocks `S`. -/
structure IsProjector (e : Naming ν col) (S : Set ℕ)
    (E : KLRAlgebra (orientedDatum (k := k) Γ) ν) : Prop extends IsCut e S E where
  /-- The projector fixes every cut. -/
  fixes : ∀ r, IsCut e S r → E * r = r

variable [DecidableEq Λ] [IsDomain k] (c d : I) (x y : ℕ → Λ) (a b : ℕ) (hcd : c ≠ d)
  (hone : Nat.card (Γ.Hom c d) = 1) (hnone : Nat.card (Γ.Hom d c) = 0)
  (hN : Multiset.card ν = a + b) (hx : ∀ i < a, col (x i) = c) (hy : ∀ j < b, col (y j) = d)
  (hxy : IsBlockPair x y a b) {eS eB eW : Naming ν col}
  {C : Type z} [Category.{t} C] [Preadditive C] [Linear k C] {T EF FE W : C}
  {ρ : KLRAlgebra (orientedDatum (k := k) Γ) ν →ₐ[k] End T}
  {ι₁ : EF ⟶ T} {π₁ : T ⟶ EF} {ι₂ : FE ⟶ T} {π₂ : T ⟶ FE} {ι₀ : W ⟶ T} {π₀ : T ⟶ W}
  {P₁ P₂ P₀ : KLRAlgebra (orientedDatum (k := k) Γ) ν}

include hcd hone hnone hN hx hy hxy

/-- **The inverse for `0 < b ≤ a`.** -/
theorem exists_squareInverse_of_le (hS : IsSplitWord eS x y a b) (hB : IsBackWord eB x y a b)
    (hW : IsWeightWord eW x y a b) (hb : 0 < b) (hab : b ≤ a)
    (h₁ : IsRetractAt ρ ι₁ π₁ P₁) (h₂ : IsRetractAt ρ ι₂ π₂ P₂) (h₀ : IsRetractAt ρ ι₀ π₀ P₀)
    (hP₁ : IsProjector eS (splitBlocks a b) P₁) (hP₂ : IsProjector eB (backBlocks a b) P₂)
    (hP₀ : IsProjector eW (weightBlocks a b) P₀) {σ : EF ⟶ FE} {cap : ℕ → (EF ⟶ W)}
    {cup : W ⟶ EF} (hσ : Lifts ρ ι₁ ι₂ (crossElt Γ ν a b) σ)
    (hcap : ∀ m < a - b, Lifts ρ ι₁ ι₀ (capElt Γ eS.seq ⟨0, by omega⟩ a b m) (cap m))
    (hcup : Lifts ρ ι₀ ι₁ (tauWord _ (leftWord 0 b)) cup) :
    ∃ (ψ : FE ⟶ EF) (φ : ℕ → (W ⟶ EF)),
      (∀ n, n + 1 = a - b → φ n = (-1 : k) ^ b • cup) ∧
      ψ ≫ σ = 𝟙 FE ∧
      (∀ m < a - b, ψ ≫ cap m = 0) ∧
      (∀ n < a - b, φ n ≫ σ = 0) ∧
      (∀ m < a - b, ∀ n < a - b, φ n ≫ cap m = if m = n then 𝟙 W else 0) ∧
      σ ≫ ψ + ∑ n ∈ Finset.range (a - b), cap n ≫ φ n = 𝟙 EF := by
  obtain ⟨r, s, hs, hrs⟩ :=
    exists_inverse_of_le (k := k) c d x y a b hcd hone hnone hN hx hy hxy hS hB hW hb hab
  obtain ⟨hr', hs', q₁, q₂, q₃, q₄, q₅⟩ :=
    hrs P₁ P₂ P₀ hP₁.toIsCut hP₂.toIsCut hP₀.toIsCut
  obtain ⟨ψ, hψ⟩ := h₂.exists_lifts h₁ (hP₁.fixes _ hr')
  choose φ hφ using fun n => h₀.exists_lifts h₁ (hP₁.fixes _ (hs' n))
  refine ⟨ψ, φ, fun n hn => ?_, ?_, fun m hm => ?_, fun n hn => ?_, fun m hm n hn => ?_, ?_⟩
  · exact (hφ n).eq_of_mul_eq h₀ h₁ (hcup.smul _) (congrArg (· * P₀) (hs n hn))
  · exact (hψ.comp hσ).eq_of_mul_eq h₂ h₂ (.idem h₂) (q₁.trans (hP₂.fixes _ hP₂.toIsCut).symm)
  · exact (hψ.comp (hcap m hm)).eq_of_mul_eq h₂ h₀ .zero ((q₂ m hm).trans (zero_mul _).symm)
  · exact ((hφ n).comp hσ).eq_of_mul_eq h₀ h₂ .zero ((q₃ n hn).trans (zero_mul _).symm)
  · have h := q₄ m hm n hn
    split_ifs at h ⊢
    · exact ((hφ n).comp (hcap m hm)).eq_of_mul_eq h₀ h₀ (.idem h₀)
        (h.trans (hP₀.fixes _ hP₀.toIsCut).symm)
    · exact ((hφ n).comp (hcap m hm)).eq_of_mul_eq h₀ h₀ .zero (h.trans (zero_mul _).symm)
  · exact ((hσ.comp hψ).add (Lifts.sum _ fun n hn =>
      (hcap n (Finset.mem_range.1 hn)).comp (hφ n))).eq_of_mul_eq h₁ h₁ (.idem h₁)
      (q₅.trans (hP₁.fixes _ hP₁.toIsCut).symm)

/-- **The inverse for `0 < a ≤ b`.** -/
theorem exists_squareInverse_of_ge (hS : IsSplitWord eS x y a b) (hB : IsBackWord eB x y a b)
    (hW : IsWeightWord eW x y a b) (ha : 0 < a) (hab : a ≤ b)
    (h₁ : IsRetractAt ρ ι₁ π₁ P₁) (h₂ : IsRetractAt ρ ι₂ π₂ P₂) (h₀ : IsRetractAt ρ ι₀ π₀ P₀)
    (hP₁ : IsProjector eS (splitBlocks a b) P₁) (hP₂ : IsProjector eB (backBlocks a b) P₂)
    (hP₀ : IsProjector eW (weightBlocks a b) P₀) {σ : EF ⟶ FE} {cup : ℕ → (W ⟶ FE)}
    {cap : FE ⟶ W} (hσ : Lifts ρ ι₁ ι₂ (crossElt Γ ν a b) σ)
    (hcup : ∀ m < b - a,
      Lifts ρ ι₀ ι₂ (unitElt Γ eB.seq ⟨a + b - 1, by omega⟩ a b m) (cup m))
    (hcap : Lifts ρ ι₂ ι₀
      (tauWord _ (leftWord 0 (b - 1)) * tauWord _ (leftWord (b - 1) a)) cap) :
    ∃ (ψ : FE ⟶ EF) (χ : ℕ → (FE ⟶ W)),
      (∀ n, n + 1 = b - a → χ n = (-1 : k) ^ (b - 1) • cap) ∧
      σ ≫ ψ = 𝟙 EF ∧
      (∀ n < b - a, σ ≫ χ n = 0) ∧
      (∀ m < b - a, cup m ≫ ψ = 0) ∧
      (∀ m < b - a, ∀ n < b - a, cup m ≫ χ n = if m = n then 𝟙 W else 0) ∧
      ψ ≫ σ + ∑ n ∈ Finset.range (b - a), χ n ≫ cup n = 𝟙 FE := by
  obtain ⟨r, s, hs, hrs⟩ :=
    exists_inverse_of_ge (k := k) c d x y a b hcd hone hnone hN hx hy hxy hS hB hW ha hab
  obtain ⟨hr', hs', q₁, q₂, q₃, q₄, q₅⟩ :=
    hrs P₁ P₂ P₀ hP₁.toIsCut hP₂.toIsCut hP₀.toIsCut
  obtain ⟨ψ, hψ⟩ := h₂.exists_lifts h₁ (hP₁.fixes _ hr')
  choose χ hχ using fun n => h₂.exists_lifts h₀ (hP₀.fixes _ (hs' n))
  refine ⟨ψ, χ, fun n hn => ?_, ?_, fun n hn => ?_, fun m hm => ?_, fun m hm n hn => ?_, ?_⟩
  · exact (hχ n).eq_of_mul_eq h₂ h₀ (hcap.smul _) (congrArg (· * P₂) (hs n hn))
  · exact (hσ.comp hψ).eq_of_mul_eq h₁ h₁ (.idem h₁) (q₁.trans (hP₁.fixes _ hP₁.toIsCut).symm)
  · exact (hσ.comp (hχ n)).eq_of_mul_eq h₁ h₀ .zero ((q₂ n hn).trans (zero_mul _).symm)
  · exact ((hcup m hm).comp hψ).eq_of_mul_eq h₀ h₁ .zero ((q₃ m hm).trans (zero_mul _).symm)
  · have h := q₄ m hm n hn
    split_ifs at h ⊢
    · exact ((hcup m hm).comp (hχ n)).eq_of_mul_eq h₀ h₀ (.idem h₀)
        (h.trans (hP₀.fixes _ hP₀.toIsCut).symm)
    · exact ((hcup m hm).comp (hχ n)).eq_of_mul_eq h₀ h₀ .zero (h.trans (zero_mul _).symm)
  · exact ((hψ.comp hσ).add (Lifts.sum _ fun n hn =>
      (hχ n).comp (hcup n (Finset.mem_range.1 hn)))).eq_of_mul_eq h₂ h₂ (.idem h₂)
      (q₅.trans (hP₂.fixes _ hP₂.toIsCut).symm)

end FoamCat.Strands
