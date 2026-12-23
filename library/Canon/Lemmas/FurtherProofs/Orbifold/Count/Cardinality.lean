/-
Numbers of solutions over orbifolds without signs.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Basic
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Numbers of solutions without signs

If all signs are one, then the number of solutions is the number of classes of regular solutions.

## Main result

* `FurtherProofs.Orbifold.Problem.count_one_eq_natCard`
-/

open scoped Manifold
open Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {P : Problem 𝒯 Λ Φ} {K : Set (Λ × (M → V))}

/-- **The number of solutions without signs** is the number of points of a set `Y`, if the regular
solutions are represented by a family `φ` and have the same class exactly over the same point. -/
theorem Problem.count_one_eq_natCard {Z Y : Type*} {f : Z → Y} (hf : f.Surjective)
    {φ : Z → Λ × (M → V)} (hφ : ∀ z, φ z ∈ P.solutions K ∧ P.IsRegular (φ z))
    (hφ' : ∀ y ∈ P.solutions K, P.IsRegular y →
      ∃ z, (φ z).1 = y.1 ∧ 𝒯.IsGaugeEquivalent (φ z).2 y.2)
    (hfφ : ∀ z z', f z = f z' ↔ (φ z).1 = (φ z').1 ∧ 𝒯.IsGaugeEquivalent (φ z).2 (φ z').2)
    (hr : ∀ y ∈ P.solutions K, ∀ y' ∈ P.solutions K, y.1 = y'.1 → 𝒯.IsGaugeEquivalent y.2 y'.2 →
      P.IsRegular y → P.IsRegular y') : P.count K 1 = Nat.card Y := by
  classical
  let S := {c : Quotient (P.setoid K) | P.IsRegular c.out.1}
  have h1 (z : Z) : (⟦⟨φ z, (hφ z).1⟩⟧ : Quotient (P.setoid K)) ∈ S :=
    have h2 := (P.setoid K).symm (Quotient.mk_out (s := P.setoid K) ⟨φ z, (hφ z).1⟩)
    hr _ (hφ z).1 _ (⟦⟨φ z, (hφ z).1⟩⟧ : Quotient (P.setoid K)).out.2 h2.1 h2.2 (hφ z).2
  let g (z : Z) : S := ⟨_, h1 z⟩
  have hg : g.Surjective := fun ⟨c, hc⟩ => by
    obtain ⟨z, hz⟩ := hφ' _ c.out.2 hc
    exact ⟨z, Subtype.ext ((Quotient.sound hz).trans c.out_eq)⟩
  have hfg (z z' : Z) : f z = f z' ↔ g z = g z' :=
    (hfφ z z').trans (Subtype.ext_iff.trans Quotient.eq).symm
  have h3 : Nat.card S = Nat.card Y :=
    Nat.card_congr ((Setoid.quotientKerEquivOfSurjective g hg).symm.trans
      ((Quotient.congrRight fun z z' => (hfg z z').symm).trans
        (Setoid.quotientKerEquivOfSurjective f hf)))
  have h2 : (∑ᶠ c ∈ S, 1 : ℕ) = Nat.card S := finsum_one
  rw [← h3, ← h2, finsum_mem_def]
  refine Eq.trans (finsum_congr fun c => ?_)
    ((Nat.castAddMonoidHom ℤ).map_finsum_of_injective Nat.cast_injective _).symm
  by_cases h : P.IsRegular c.out.1 <;> simp [S, h]

end FurtherProofs.Orbifold
