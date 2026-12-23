/-
The square of the action of a loop is null-homotopic.
-/
import Canon.Lemmas.FurtherTheory.RibbonMaps.Proofs.PointDiscs

/-!
# Squares of the actions of loops

Weigh a disc by the number of pairs in its total multiplicity at finitely many points.  Under gluing
this number changes by the product of the two multiplicities.  So the action of a loop has square
zero up to homotopy, and the actions of loops generate an exterior algebra (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Proposition 4.17).

## Main definitions

* `FurtherTheory.RibbonMaps.loopPairs`: the discs weighted by pairs.

## Main results

* `FurtherTheory.RibbonMaps.convolve_loopDiscs_self`: the square.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.FlavourLevels (convolve)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.RibbonMaps

/-- The number of pairs in a number, modulo two. -/
def pairsModTwo (n : ℤ) : ZMod 2 :=
  ((n * (n - 1) / 2 : ℤ) : ZMod 2)

/-- The pairs in a sum. -/
theorem pairsModTwo_add (m n : ℤ) :
    pairsModTwo (m + n) = pairsModTwo m + m * n + pairsModTwo n := by
  obtain ⟨a, ha⟩ := Int.even_mul_pred_self m
  obtain ⟨b, hb⟩ := Int.even_mul_pred_self n
  have h : (m + n) * (m + n - 1) = (a + m * n + b) * 2 := by linear_combination ha + hb
  rw [pairsModTwo, pairsModTwo, pairsModTwo, h, ha, hb, ← mul_two, ← mul_two,
    Int.mul_ediv_cancel _ two_ne_zero, Int.mul_ediv_cancel _ two_ne_zero,
    Int.mul_ediv_cancel _ two_ne_zero]
  push_cast
  ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {ι : Type*} [Fintype ι]

/-- The sum of the multiplicities of a class at finitely many points. -/
def totalMultiplicity {α β : Fin d → Circle → S} (P : ι → S) {x y : Gen α β} (φ : Cls α β x y) :
    ℤ :=
  ∑ i, Classical.epsilon (IsClassMultiplicity (range ∘ α) (range ∘ β) (P i) φ)

/-- The discs of index one of multiplicity `n` at `z`, weighted by the number of pairs in the sum of
their multiplicities at finitely many points. -/
def loopPairs (α β : Fin d → Circle → S) (z : S) (P : ι → S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y : Gen α β) (n : ℤ) : ZMod 2 :=
  weightDiscs α β z J (fun _ _ φ => pairsModTwo (totalMultiplicity P φ)) x y n

variable {α β : Fin d → Circle → S} {z : S} {P : ι → S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- Discs that are not negative at `z` have no pairs in negative multiplicities. -/
theorem loopPairs_of_neg {x y : Gen α β} (h : ∀ (t : Disc α β J x y) (n : ℤ),
      IsClassMultiplicity (range ∘ α) (range ∘ β) z t.1.1 n → 0 ≤ n) {n : ℤ} (hn : n < 0) :
    loopPairs α β z P J x y n = 0 := by
  have : IsEmpty (DiscLevels.LevelDisc α β z J x y n) := ⟨fun t => hn.not_ge (h t.1 n t.2)⟩
  exact finsum_of_isEmpty _

section Points

variable (hP : ∀ i, P i ∈ offCurves (range ∘ α) (range ∘ β))
include hP

/-- The total multiplicity is additive. -/
theorem totalMultiplicity_juxtapose {x y v : Gen α β} (φ : Cls α β x y) (ψ : Cls α β y v) :
    totalMultiplicity P (juxtapose φ ψ) = totalMultiplicity P φ + totalMultiplicity P ψ := by
  rw [totalMultiplicity, totalMultiplicity, totalMultiplicity, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu := fun {a b : Gen α β} (φ : Cls α β a b) => existsUnique_mult φ (hP i)
  exact (hu (juxtapose φ ψ)).unique (Classical.epsilon_spec (hu _).exists)
    (isClassMultiplicity_juxtapose (hP i) x.2 y.2 v.2 (Classical.epsilon_spec (hu φ).exists)
      (Classical.epsilon_spec (hu ψ).exists))

/-- The classes of the whole surface have the number of points as total multiplicity. -/
theorem totalMultiplicity_of_isFull {x y : Gen α β} {χ : Cls α β x y} (hχ : IsFull α β χ) :
    totalMultiplicity P χ = Fintype.card ι := by
  refine (Finset.sum_congr rfl fun i _ => (existsUnique_mult χ (hP i)).unique
    (Classical.epsilon_spec (existsUnique_mult χ (hP i)).exists) (hχ _ (hP i))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

end Points

variable {G : Set (Gen α β)} [Finite G] (h : DiscLevels.Inputs α β z J G)

omit [Finite G] in
include h in
/-- The action of a loop has the total multiplicity as weight. -/
theorem loopDiscs_eq_weightDiscs (x y : G) (n : ℤ) : loopDiscs α β z P J x y n =
    weightDiscs α β z J (fun _ _ φ => (totalMultiplicity P φ : ZMod 2)) x y n := by
  have := h.finite _ x.2 _ y.2 n
  rw [loopDiscs, weightDiscs, FloerTheory.SignedRectangles.levelCount]
  simp only [pointDiscs, weightDiscs, FloerTheory.SignedRectangles.levelCount]
  rw [← finsum_sum_comm _ _ fun _ _ => toFinite _]
  exact finsum_congr fun t => (Int.cast_sum _ _).symm

include h in
/-- **The square of the action of a loop is null-homotopic.** -/
theorem convolve_loopDiscs_self (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hαβ : Crosses α β) (hP : ∀ i, P i ∈ offCurves (range ∘ α) (range ∘ β)) (x v : G) (n : ℤ) :
    convolve (fun a b : G => loopDiscs α β z P J a b) (fun a b : G => loopDiscs α β z P J a b)
        x v n +
      convolve (fun a b : G => DiscLevels.count α β z J a b)
        (fun a b : G => loopPairs α β z P J a b) x v n +
      convolve (fun a b : G => loopPairs α β z P J a b)
        (fun a b : G => DiscLevels.count α β z J a b) x v n = 0 := by
  let w := fun (a b : Gen α β) (φ : Cls α β a b) => (totalMultiplicity P φ : ZMod 2)
  let q := fun (a b : Gen α β) (φ : Cls α β a b) => pairsModTwo (totalMultiplicity P φ)
  have key := sum_convolve_weightDiscs h hα hβ hαβ x v n ![w, fun _ _ _ => 1, q]
    ![w, q, fun _ _ _ => 1] (q x v) (pairsModTwo (Fintype.card ι))
    (fun χ hχ => congrArg pairsModTwo (totalMultiplicity_of_isFull hP hχ)) fun y φ ψ => by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, q,
        w, totalMultiplicity_juxtapose hP, pairsModTwo_add]
      ring
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at key
  rwa [show (fun a b : G => weightDiscs α β z J (fun _ _ _ => 1) a b) =
      fun a b : G => DiscLevels.count α β z J a b from
        funext fun a => funext fun b => funext (weightDiscs_one h hα hβ hαβ a b),
    show (fun a b : G => weightDiscs α β z J w a b) = fun a b : G => loopDiscs α β z P J a b from
      funext fun a => funext fun b => funext fun n =>
        (loopDiscs_eq_weightDiscs h a b n).symm] at key

end FurtherTheory.RibbonMaps

end
