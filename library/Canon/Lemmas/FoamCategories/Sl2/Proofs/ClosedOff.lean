/-
Foams up to isotopy and at parameter zero, seen by the closed foams that they complete.
-/
import Canon.FoamCategories.Sl2.FoamTwoCategory
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.ClosedWebs
import Canon.Lemmas.FoamCategories.Sl2.StateSpace
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Vanishing

/-!
# Closing off foams

Isotopic foams evaluate equally, however their surfaces in space are closed off. Between closed
ladders two combinations of foams are equal at parameter zero exactly if they do.

## Main results

* `FoamCat.Sl2.sum_eq_zero_of_isotopyRelation`: isotopic foams.
* `FoamCat.Sl2.foamZero_equal_iff_coeff_zero_eq`: foams at parameter zero.
-/

noncomputable section

open PresentedBicategory GlFoam GlFoam.Brick

namespace FoamCat.Sl2

variable {m : ℕ} {ℓ : Labels m} {u v : List (Rung m)}

/-- **Isotopic foams evaluate equally**: a relation of isotopy, drawn as a combination of surfaces
in space between two plane webs, evaluates to zero with every foam `A` into the first web and every
foam `B` out of the second. -/
theorem sum_eq_zero_of_isotopyRelation {ρ : Cell m} (h : IsotopyRelation (some ℓ) u v ρ)
    {p q : Rows m} (hp : p.reduceOption = u) (hq : q.reduceOption = v) {H₀ H : ℤ × ℤ →₀ ℤ} {k : ℕ}
    {r : Fin k → ℤ} {d : Fin k → List (Layer (Rung m) (Gen m))} {n : Fin k → SymPoly 2 ℤ}
    {T : Fin k → Continuation H₀ H} (hT : ∀ i, Draws ℓ p q (d i) (n i) (T i))
    (hρ : ρ = ∑ i, r i • ((d i).map (FreeAlgebra.ι ℤ)).prod)
    (A : FoamBetween PlaneWeb.empty (web H₀)) (B : FoamBetween (web H) PlaneWeb.empty) :
    ∑ i, r i • oppositeValue
      (n i * ((T i _ A).stack B).toDecoratedFoam.polynomialValue 2 ℤ) = 0 := by
  subst hp hq
  have h₁ := Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) =>
    smul_mem_surfaceValues (r i) (hT i).mem_surfaceValues
  rw [← prod_mk_sum, ← hρ] at h₁
  simpa using congrFun (congrFun (surfaceValues_eq_zero h₁
    (mem_ideal_of_mem (Or.inl h) (mem_foamCells_of_mem_surfaceValues h₁))) A) B

/-- A foam between closed ladders vanishes at parameter zero if the closed foams that it completes
do. -/
theorem mem_zeroIdeal_of_closed_off (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hu : wordAct Rung.act u (some ℓ) = some ℓ) (hv : wordAct Rung.act v (some ℓ) = some ℓ)
    {c : Cell m} (hc : c ∈ foamCells (some ℓ) u v)
    (h : ∀ α ∈ foamCells (some ℓ) [] u, ∀ β ∈ foamCells (some ℓ) v [],
      α * c * β ∈ zeroIdeal (some ℓ) [] []) : c ∈ zeroIdeal (some ℓ) u v := by
  obtain ⟨k, -, q, p, hq⟩ := FurtherTheory.FreeFoam.exists_dualCups h02 hu
  obtain ⟨l, -, q', p', hq'⟩ := FurtherTheory.FreeFoam.exists_dualCups h02 hv
  have h₁ := mul_mem_ideal_of_mem_cells hq.resolve hc
  have h₂ := mul_mem_ideal_of_mem_cells' (Submodule.sum_mem _ fun T (_ : T ∈ Finset.univ) =>
    mul_mem_cells (mul_mem_cells (hq.cap_mem T).1 (hq.cup_mem T).1) hc) hq'.resolve
  have h₃ : ∑ T, ∑ S, p T * (q T * c * p' S) * q' S ∈ zeroIdeal (some ℓ) u v :=
    Submodule.sum_mem _ fun T _ => Submodule.sum_mem _ fun S _ => mul_mem_ideal_of_mem_cells
      (mul_mem_ideal_of_mem_cells' (hq.cap_mem T).1 (h _ (hq.cup_mem T).1 _ (hq'.cap_mem S).1))
      (hq'.cup_mem S).1
  convert sub_mem h₃ (foamIdeal_le_zeroIdeal (add_mem h₁ h₂)) using 1
  simp only [mul_sub, sub_mul, Finset.sum_mul, Finset.mul_sum, one_mul, mul_one, mul_assoc]
  rw [Finset.sum_comm]
  abel

/-- **Two combinations of foams between closed ladders are equal at parameter zero** if and only if,
closed off in the same way, they always evaluate to the same integer. The value is the constant term
of the closed foam, which is a polynomial in the sphere with three dots. -/
theorem foamZero_equal_iff_coeff_zero_eq (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hu : wordAct Rung.act u (some ℓ) = some ℓ) (hv : wordAct Rung.act v (some ℓ) = some ℓ)
    {ρ ρ' : foamCells (some ℓ) u v} :
    FoamZero.Equal (some ℓ) u v ρ ρ' ↔
      ∀ α ∈ foamCells (some ℓ) [] u, ∀ β ∈ foamCells (some ℓ) v [], ∀ f g : Polynomial ℤ,
        α * ρ.1 * β - Polynomial.aeval (foamCell (some ℓ) [] .param []) f ∈
          ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod relations (some ℓ) [] [] →
        α * ρ'.1 * β - Polynomial.aeval (foamCell (some ℓ) [] .param []) g ∈
          ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod relations (some ℓ) [] [] →
        f.coeff 0 = g.coeff 0 := by
  have h1 : ∀ j, ℓ j ≠ 1 := fun j hj => by rcases h02 j with e | e <;> simp [e] at hj
  have h₀ : ∀ {c : Cell m} {f : Polynomial ℤ},
      c - Polynomial.aeval (foamCell (some ℓ) [] .param []) f ∈ foamIdeal (some ℓ) [] [] →
        c - f.coeff 0 • 1 ∈ zeroIdeal (some ℓ) [] [] := fun {_ f} hf => by
    simpa only [sub_add_sub_cancel] using
      add_mem (foamIdeal_le_zeroIdeal hf) (aeval_param_sub_mem_zeroIdeal f)
  refine ⟨fun h α hα β hβ f g hf hg => ?_, fun h =>
    mem_zeroIdeal_of_closed_off h02 hu hv (sub_mem ρ.2 ρ'.2) fun α hα β hβ => ?_⟩
  · by_contra hne
    refine Colouring.smul_one_notMem_relationsZero h1 (fun _ => bottom_of_mem_foamCells)
      (sub_ne_zero.2 hne) ?_
    have h₂ : α * (ρ.1 - ρ'.1) * β ∈ zeroIdeal (some ℓ) [] [] :=
      mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hα h) hβ
    have h₃ := sub_mem h₂ (sub_mem (h₀ hf) (h₀ hg))
    rwa [mul_sub, sub_mul, sub_sub_sub_comm, sub_sub_cancel, sub_sub_cancel, ← sub_smul] at h₃
  · obtain ⟨f, hf⟩ := (bottom_of_mem_foamCells
      (mul_mem_cells (mul_mem_cells hα ρ.2) hβ)).exists_polynomial h1
    obtain ⟨g, hg⟩ := (bottom_of_mem_foamCells
      (mul_mem_cells (mul_mem_cells hα ρ'.2) hβ)).exists_polynomial h1
    convert sub_mem (h₀ hf) (h₀ hg) using 1
    rw [h α hα β hβ f g hf hg, mul_sub, sub_mul, sub_sub_sub_cancel_right]

end FoamCat.Sl2
