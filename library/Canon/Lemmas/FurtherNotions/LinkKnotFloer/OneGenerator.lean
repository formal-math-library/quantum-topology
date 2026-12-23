/-
Lemmas only: complexes equivalent to a complex with one generator.
-/
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.SymmetricRanks

/-!
# Complexes equivalent to one generator

If a relatively graded complex is equivalent to one with a single generator, its Euler sum is a
power of the variable, with the sign of the degree of its homology.

## Main results

* `FurtherNotions.LinkKnotFloer.exists_eq_eulerSum_of_subsingleton`: the Euler sum.
* `FurtherNotions.LinkKnotFloer.exists_eq_of_mem_classDegrees`: the degrees of the homology.
-/

open Finsupp FloerAnalysis HeegaardFloer

noncomputable section

namespace FurtherNotions.LinkKnotFloer

variable {G G₀ : Type*} {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {deg : G → G → ℤ → Prop}
  {B M : G → ℤ} {d₀ : (G₀ →₀ ZMod 2) →ₗ[ZMod 2] (G₀ →₀ ZMod 2)} {deg₀ : G₀ → G₀ → ℤ → Prop}
  {M₀ A₀ : G₀ → ℤ}

/-- A degree of the homology is the degree of some generator. -/
theorem exists_eq_of_mem_classDegrees {e : ℤ} (h : e ∈ classDegrees d M) : ∃ x, M x = e := by
  obtain ⟨c, hc, -, hb⟩ := h
  by_contra! hno
  refine hb ⟨0, (map_zero d).trans (Finsupp.ext fun x => ?_)⟩
  by_contra hx
  exact hno x (hc (mem_support_iff.2 (Ne.symm hx)))

/-- **One generator.**  The Euler sum of a complex that is equivalent to one with a single generator
is a power of the variable, up to the sign of the greatest degree of its homology. -/
theorem exists_eq_eulerSum_of_subsingleton [Subsingleton G] [Finite G₀]
    (e : AreFilteredHomotopyEquivalent d₀ deg₀ A₀ d deg B) (hjoin : ∀ x y, ∃ m, deg₀ x y m)
    (hM₀ : ∀ x y m, deg₀ x y m → M₀ x - M₀ y = m) {c : ℤ}
    (h₀ : IsGreatest (classDegrees d₀ M₀) c) :
    ∃ k, 1 = (c.negOnePow : ℤ) •
      (LaurentPolynomial.T k * IsKnotFilteredComplex.eulerSum M₀ A₀) := by
  -- a class of the first complex has an image
  obtain ⟨x, x', hdeg⟩ : ∃ x x', ∀ m, deg₀ x x m ↔ deg x' x' m := by
    obtain ⟨-, -, f, g, h, -, R, hf, -, hR, -, -, -, -, hh, -⟩ := e
    obtain ⟨v, -, hdv, hv⟩ := h₀.1
    have hfv : f v ≠ 0 := fun h0 => hv ⟨-h v, by
      have h1 := LinearMap.congr_fun hh v
      simp only [LinearMap.add_apply, LinearMap.comp_apply, hdv, h0, map_zero, add_zero,
        LinearMap.sub_apply, LinearMap.id_apply, zero_sub] at h1
      rw [map_neg, h1, neg_neg]⟩
    obtain ⟨x, hx⟩ : ∃ x, f (single x 1) ≠ 0 := by
      by_contra! hno
      exact hfv (LinearMap.congr_fun (Finsupp.lhom_ext' fun x => LinearMap.ext_ring (hno x) :
        f = 0) v)
    obtain ⟨x', hx'⟩ := support_nonempty_iff.2 hx
    exact ⟨x, x', fun m => hR x x' x x' m (hf x x' hx').1 (hf x x' hx').1⟩
  have h0 : ∀ y y' m, deg y y' m → m = 0 := fun y y' m hm => by
    rw [Subsingleton.elim y x', Subsingleton.elim y' x', ← hdeg] at hm
    simpa using (hM₀ x x m hm).symm
  have hd : d = 0 := Finsupp.lhom_ext' fun y => LinearMap.ext_ring <| support_eq_empty.1 <|
    Finset.eq_empty_of_forall_notMem fun y' hy' =>
      one_ne_zero (h0 _ _ _ (e.2.1.deg_of_mem_support y y' hy'))
  have htop : IsGreatest (classDegrees d fun _ => (0 : ℤ)) 0 := by
    refine ⟨⟨single x' 1, single_mem_supported _ _ rfl, by rw [hd, LinearMap.zero_apply], ?_⟩,
      fun n hn => (exists_eq_of_mem_classDegrees hn).choose_spec.ge⟩
    rintro ⟨u, hu⟩
    rw [hd, LinearMap.zero_apply] at hu
    exact single_ne_zero.2 one_ne_zero hu.symm
  have : Finite G := Finite.of_subsingleton
  obtain ⟨⟨k, hk⟩, -⟩ := eulerSum_of_areFilteredHomotopyEquivalent (M := fun _ => 0)
    (A := fun _ => 0) e e hjoin hM₀ (fun y y' m hm => by rw [h0 y y' m hm, sub_zero])
    (fun y y' m _ => by rw [Subsingleton.elim y y', sub_self, sub_self])
    (fun y y' m hm => by rw [h0 y y' m hm]; norm_num)
    (fun y y' m _ => by rw [Subsingleton.elim y y', sub_self, sub_self])
    (by rw [neg_zero]) h₀ htop (by simpa using htop)
  have : Unique G := uniqueOfSubsingleton x'
  refine ⟨k, hk ▸ ?_⟩
  rw [IsKnotFilteredComplex.eulerSum, finsum_unique]
  simp

end FurtherNotions.LinkKnotFloer

end
