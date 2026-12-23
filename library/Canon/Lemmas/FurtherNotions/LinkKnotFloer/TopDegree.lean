/-
Lemmas only: filtered equivalent complexes with homology of one greatest degree.
-/
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.BigradedRanks
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.ShiftedBidegrees

/-!
# The greatest degree of the homology

A filtered equivalence of two relatively graded complexes shifts integer degrees by one number.
When the homologies of both have greatest degree zero the shift is zero.  So the ranks of the
bigraded homologies agree up to a shift of the levels alone.

## Main results

* `FurtherNotions.LinkKnotFloer.classDegrees`: the degrees of the homology.
* `FurtherNotions.LinkKnotFloer.exists_levelRank_eq`: the ranks.
-/

open Finsupp FloerAnalysis

noncomputable section

namespace FurtherNotions.LinkKnotFloer

variable {G G' : Type*} {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {deg : G → G → ℤ → Prop}
  {B : G → ℤ} {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {deg' : G' → G' → ℤ → Prop}
  {B' : G' → ℤ} {M A : G → ℤ} {M' A' : G' → ℤ}

/-- The degrees in which some cycle is not a boundary. -/
def classDegrees (d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) (M : G → ℤ) : Set ℤ :=
  {e | ∃ c ∈ supported (ZMod 2) (ZMod 2) {x | M x = e}, d c = 0 ∧ c ∉ LinearMap.range d}

/-- They are the degrees of non-zero homology. -/
theorem mem_classDegrees_iff (hd : ∀ x, ∀ y ∈ (d (single x 1)).support, M y = M x - 1) {e : ℤ} :
    e ∈ classDegrees d M ↔
      Nontrivial (supportedHomology d {x | M x = e} {x | M x = e + 1}) := by
  constructor
  · rintro ⟨c, hc, hdc, hb⟩
    refine ⟨⟨Submodule.Quotient.mk ⟨c, LinearMap.mem_ker.2 hdc, hc⟩, 0, fun h => hb ?_⟩⟩
    obtain ⟨u, -, hu⟩ := (supportedHomology_mk_eq_zero _).1 h
    exact ⟨u, hu⟩
  · intro h
    obtain ⟨q, hq⟩ := exists_ne (0 : supportedHomology d {x | M x = e} {x | M x = e + 1})
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨z, z.2.2, LinearMap.mem_ker.1 z.2.1, fun ⟨u, hu⟩ => hq ?_⟩
    refine (supportedHomology_mk_eq_zero z).2 ⟨_, supportedPart_mem {x | M x = e + 1} u, ?_⟩
    have h := SignedKnotFloer.supportedPart_of_homogeneous (f := d) (N := M) (N' := M) (c := -1)
      (fun x y hy => hd x y hy) (e + 1) u
    rw [add_neg_cancel_right, hu, supportedPart_eq_self z.2.2] at h
    exact h.symm

/-- **The ranks of the bigraded homology.**  Two filtered equivalent complexes, any two generators
of the first having a relative degree, whose homologies have greatest degree zero, have the same
ranks up to a shift of the levels. -/
theorem exists_levelRank_eq (e : AreFilteredHomotopyEquivalent d deg B d' deg' B')
    (hjoin : ∀ x y, ∃ m, deg x y m) (hM : ∀ x y m, deg x y m → M x - M y = m)
    (hM' : ∀ x y m, deg' x y m → M' x - M' y = m)
    (hA : ∀ x y m, deg x y m → A x - A y = B x - B y)
    (hA' : ∀ x y m, deg' x y m → A' x - A' y = B' x - B' y)
    (h : IsGreatest (classDegrees d M) 0) (h' : IsGreatest (classDegrees d' M') 0) :
    ∃ k, ∀ b, levelRank d' M' A' (b + (0, k)) = levelRank d M A b := by
  obtain ⟨c, h₁, h₂⟩ := exists_shift_of_areFilteredHomotopyEquivalent e hjoin hM hM' hA hA'
  have hd : ∀ x, ∀ y ∈ (d (single x 1)).support, M y = M x - 1 := fun x y hy => by
    have := hM _ _ _ (e.1.deg_of_mem_support x y hy)
    omega
  have hd' : ∀ x, ∀ y ∈ (d' (single x 1)).support, M' y = M' x - 1 := fun x y hy => by
    have := hM' _ _ _ (e.2.1.deg_of_mem_support x y hy)
    omega
  have hmem : ∀ m, m ∈ classDegrees d M ↔ m + c.1 ∈ classDegrees d' M' := fun m => by
    obtain ⟨E⟩ := h₁ m
    rw [mem_classDegrees_iff hd, mem_classDegrees_iff hd']
    exact E.toEquiv.nontrivial_congr
  have h₃ := h'.2 ((hmem 0).1 h.1)
  have h₄ := h.2 ((hmem (-c.1)).2 (by rw [neg_add_cancel]; exact h'.1))
  have hc : c = (0, c.2) := Prod.ext (by simp only; omega) rfl
  refine ⟨c.2, fun b => ?_⟩
  obtain ⟨E⟩ := h₂ b
  rw [← hc]
  exact E.finrank_eq.symm

end FurtherNotions.LinkKnotFloer

end
