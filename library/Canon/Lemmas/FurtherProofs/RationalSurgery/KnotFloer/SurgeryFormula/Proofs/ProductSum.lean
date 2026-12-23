/-
The twisted sum of the triangles at two tops of families of waves.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductEnds
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.TwistedCounts

/-!
# The sum at two tops

Let non-negative triangles at the tops of the first two pairs of three families of waves be given,
oddly many of them at the third top without multiplicity on a set where the reference class has
none.  The reference class missing the three points, every one of them has the weight one, and
none has another end, so the twisted sum is the third top.

## Main results

* `KnotFloer.SurgeryFormula.IsMoveTriple.triangleSum_eq_single`: the labelled product.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (wave topPoint)
open FloerAnalysis.Degeneration (Gen exponentOf_eq)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [PreconnectedSpace S] {t N m : ℕ} {F : WindingFrame S (t + 1)} {va vb vc : ℝ × ℝ}
  {γa γb γc : Circle → S} {A B C : Fin (t + 1) → Circle → S} {x : Gen A B} {y : Gen B C}
  {z₀ : Gen A C} {w : Fin 3 → S} {T D : Set S}
  {K : ℂ → ∀ q : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) q}

/-- **The product at two tops** with loops to splice: the third top, with the label of the
reference class. -/
theorem IsMoveTriple.triangleSum_eq_single (h : IsMoveTriple F va vb vc γa γb γc)
    (hA_def : A = waveFamily F va γa) (hB_def : B = waveFamily F vb γb)
    (hC_def : C = waveFamily F vc γc) (hw : ∀ i, w i ∈ tripleOutside F A B C)
    (hT : T ⊆ tripleOutside F A B C)
    (htop : ∀ k, k ≠ F.μ → topPoint F.band va vc k ∈ SymmetricProductSpace.points z₀.1)
    (hflat : HasFlatDiscs F A C z₀) (hP : ∀ n, HasSpliceClasses F A B C (w 0) T x y n)
    {ψ₀ : TriangleClass (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C)) x.1 y.1 z₀.1}
    {f₀ : S → ℤ} (hμ₀ : IsTriangleIndex (range ∘ A) (range ∘ B) (range ∘ C) ψ₀ 0)
    (hf₀ : HS.IsTriangleMultiplicities A B C ψ₀ f₀)
    (h₀w : f₀ (w 0) = 0) (h₀T : ∀ q ∈ T, f₀ q = 0)
    (h₀band : ∀ k, k ≠ F.μ → ∀ s r, |r| < 1 / 2 → r ≠ wave va s → r ≠ wave vb s → r ≠ wave vc s →
      (r ∉ uIcc (wave va s) (wave vb s) ∨ r ∉ uIcc (wave vb s) (wave vc s)) →
        f₀ (F.band k (s, r)) = 0)
    (hD : ∀ p ∈ D, p ∉ circleSet A ∪ circleSet B ∪ circleSet C ∧ f₀ p = 0)
    (hnn : ∀ (z : Gen A C) (s : Triangle A B C K x y z) (p : S),
      p ∉ circleSet A ∪ circleSet B ∪ circleSet C → ∀ n, IsTriangleMultiplicity p s.1.1 n → 0 ≤ n)
    (hodd : Odd (Nat.card {s : Triangle A B C K x y z₀ //
      ∀ p ∈ D, IsTriangleMultiplicity p s.1.1 0}))
    (q : Gen A C) [Decidable (q = z₀)] :
    triangleSum (twistedValue N m) A B C w K x y q =
      if q = z₀ then AddMonoidAlgebra.single (((f₀ (w 2) - f₀ (w 1) : ℤ)) : ZMod m) 1 else 0 := by
  classical
  have hall : ∀ (z : Gen A C) (s : Triangle A B C K x y z),
      z = z₀ ∧ ∀ p ∉ circleSet A ∪ circleSet B ∪ circleSet C,
        IsTriangleMultiplicity p s.1.1 (f₀ p) := fun z s => by
    obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities s.1.1
    obtain ⟨-, hz, heq⟩ := h.eq_of_spliceClasses hA_def hB_def hC_def (hw 0) hT htop hflat hμ₀ hf₀
      h₀w h₀T h₀band s.1.2 hf (fun p hp => hnn z s p hp _
        (hf p (notMem_range_of_three hp).1 (notMem_range_of_three hp).2.1
          (notMem_range_of_three hp).2.2)) fun _ i i₀ _ _ _ _ => hP (i₀ - i)
    refine ⟨hz, fun p hp => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := notMem_range_of_three hp
    simpa only [heq p hp] using hf p h₁ h₂ h₃
  have hone : ∀ (z : Gen A C) (s : Triangle A B C K x y z),
      triangleWeight (twistedValue N m) A B C w K s =
        AddMonoidAlgebra.single (((f₀ (w 2) - f₀ (w 1) : ℤ)) : ZMod m) 1 := fun z s => by
    have hpos : ∀ j, 0 ≤ f₀ (w j) := fun j => hnn z s _ (hw j).1 _ ((hall z s).2 _ (hw j).1)
    have e : ∀ j, triangleExponent A B C w s.1.1 j = (f₀ (w j)).toNat := fun j =>
      exponentOf_eq (n := fun i => f₀ (w i)) (fun i r => by
        obtain ⟨h₁, h₂, h₃⟩ := notMem_range_of_three (hw i).1
        obtain ⟨n, hn, hu⟩ := existsUnique_isTriangleMultiplicity h₁ h₂ h₃ s.1.1
        exact ⟨fun hr => (hu r hr).trans (hu _ ((hall z s).2 _ (hw i).1)).symm,
          fun e => e ▸ (hall z s).2 _ (hw i).1⟩) j
    rw [triangleWeight, weight_twistedValue, e, e, e, h₀w, Int.toNat_zero, pow_zero]
    congr 1
    rw [Int.cast_sub]
    congr 1 <;> rw [← Int.cast_natCast, Int.toNat_of_nonneg (hpos _)]
  by_cases hq : q = z₀
  swap
  · rw [if_neg hq, triangleSum]
    exact finsum_eq_zero_of_forall_eq_zero fun s => absurd (hall q s).1 hq
  subst hq
  rw [if_pos rfl, triangleSum]
  set e : Triangle A B C K x y q ≃ {s : Triangle A B C K x y q //
      ∀ p ∈ D, IsTriangleMultiplicity p s.1.1 0} :=
    (Equiv.subtypeUnivEquiv fun s p hp => by
      simpa only [(hD p hp).2] using (hall q s).2 p (hD p hp).1).symm
  rw [← Nat.card_congr e] at hodd
  have := Nat.finite_of_card_ne_zero hodd.pos.ne'
  let := Fintype.ofFinite (Triangle A B C K x y q)
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun s _ => hone q s, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card]
  obtain ⟨j, hj⟩ := hodd
  have h2 : (2 : TwistedRing N m) = 0 := by rw [← one_add_one_eq_two, ZModModule.add_self]
  rw [hj, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_two, h2, zero_mul, zero_add,
    Nat.cast_one, one_mul]

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
