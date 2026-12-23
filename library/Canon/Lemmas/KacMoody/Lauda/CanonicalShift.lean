/-
Lauda's Corollary 9.12 with the representatives taken without grading shift.
-/
import Canon.Lemmas.KacMoody.DividedPowerObject
import Canon.Lemmas.KacMoody.Lauda.Triangular

/-!
# The representatives without shift

* `KacMoody.Sl2.exists_canonicalObj_dividedPower`: the correspondence of the canonical basis with
  the divided powers `E^(a) F^(b) 1_n` and `F^(b) E^(a) 1_n`, every indecomposable being a shift
  of exactly one of them.
-/

universe w

open CategoryTheory CategoryTheory.Bicategory QuantumGroup

noncomputable section

namespace KacMoody.Sl2

attribute [local instance] grading hasBinaryBiproducts

variable {k : Type w} [CommRing k]

/-- An element of the canonical basis is an `E^(a) F^(b) 1_n` with `n ≤ b - a` or an
`F^(b) E^(a) 1_n` with `b - a < n`. -/
theorem canonicalBasis_cases (x : Sl2Dot.canonicalBasis) :
    ∃ (a b : ℕ) (n : ℤ),
      (n ≤ (b : ℤ) - a ∧ (x : Sl2Dot.integralForm) = Sl2Dot.divEF a b n) ∨
        ((b : ℤ) - a < n ∧ (x : Sl2Dot.integralForm) = Sl2Dot.divFE a b n) := by
  obtain ⟨b, a, n, hx⟩ : ∃ b a n, Sl2Dot.canonicalFamily (b, a, n) =
      Sl2Dot.Udot.incl ((x : Sl2Dot.integralForm) : Sl2Dot.Udot) :=
    ⟨_, _, _, canonicalFamily_canonicalIdx x⟩
  refine ⟨a, b, n, ?_⟩
  by_cases h : n ≤ (b : ℤ) - a
  · refine Or.inl ⟨h, Subtype.ext (Sl2Dot.Udot.incl_injective ?_)⟩
    rw [← hx, Sl2Dot.Udot.incl_coe_divEF, Sl2Dot.canonicalFamily, if_pos h]
  · refine Or.inr ⟨not_le.mp h, Subtype.ext (Sl2Dot.Udot.incl_injective ?_)⟩
    rw [← hx, Sl2Dot.Udot.incl_coe_divFE, Sl2Dot.canonicalFamily, if_neg h]

/-- The grading shift `X ↦ X{s}` of the completed category from `n` to `m`. -/
abbrev shiftFun (n m s : ℤ) : Cat k n m ⥤ Cat k n m :=
  U.completedShift k root coroot qmat bubble cartan coroot_root qmat_self qmat_homogeneous n m s

variable (k) in
/-- The divided power of a sequence. -/
abbrev divPow (w : List (ℤˣ × Fin 1 × ℕ)) (n m : ℤ)
    (h : n + QuantumGroup.Udot.wtDiv root w = m) : Cat k n m :=
  U.dividedPower k root coroot qmat bubble cartan coroot_root qmat_self qmat_homogeneous w n m h

/-- The candidates are the shifts of the divided powers. -/
theorem candEF_eq_shift (n m : ℤ) (p : Idx n m) :
    (candEF n m p : Cat k n m) = (shiftFun n m p.1.2.2).obj
      (divPow k [(1, 0, p.1.1), (-1, 0, p.1.2.1)] n m ((wtDiv_EF p.1.1 p.1.2.1 n).trans p.2)) :=
  (U.translate_dividedPower _ _ _ _ _ _ _ _ _).symm

/-- The candidates are the shifts of the divided powers. -/
theorem candFE_eq_shift (n m : ℤ) (p : Idx n m) :
    (candFE n m p : Cat k n m) = (shiftFun n m p.1.2.2).obj
      (divPow k [(-1, 0, p.1.2.1), (1, 0, p.1.1)] n m ((wtDiv_FE p.1.1 p.1.2.1 n).trans p.2)) :=
  (U.translate_dividedPower _ _ _ _ _ _ _ _ _).symm

/-- **Lauda, Corollary 9.12**: the canonical basis corresponds to the divided powers
`E^(a) F^(b) 1_n`, `n ≤ b - a`, and `F^(b) E^(a) 1_n`, `b - a < n`; these are indecomposable, the
two kinds agree for `n = b - a`, and every indecomposable 1-morphism is a shift of exactly one
of them. -/
theorem exists_canonicalObj_dividedPower [IsDomain k] [IsPrincipalIdealRing k] :
    ∃ f : Sl2Dot.canonicalBasis → Σ n m : ℤ, Cat k n m,
      (∀ (x : Sl2Dot.canonicalBasis) (a b : ℕ) (n : ℤ), n ≤ (b : ℤ) - a →
          (x : Sl2Dot.integralForm) = Sl2Dot.divEF a b n →
        f x = ⟨n, n + 2 * a - 2 * b, divPow k [(1, 0, a), (-1, 0, b)] n _ (wtDiv_EF a b n)⟩) ∧
      (∀ (x : Sl2Dot.canonicalBasis) (a b : ℕ) (n : ℤ), (b : ℤ) - a < n →
          (x : Sl2Dot.integralForm) = Sl2Dot.divFE a b n →
        f x = ⟨n, n + 2 * a - 2 * b, divPow k [(-1, 0, b), (1, 0, a)] n _ (wtDiv_FE a b n)⟩) ∧
      (∀ a b : ℕ,
        Nonempty (divPow k [(1, 0, a), (-1, 0, b)] ((b : ℤ) - a) _ (wtDiv_EF a b _) ≅
          divPow k [(-1, 0, b), (1, 0, a)] ((b : ℤ) - a) _ (wtDiv_FE a b _))) ∧
      (∀ x : Sl2Dot.canonicalBasis, Indecomposable (f x).2.2) ∧
      ∀ (n m : ℤ) (P : Cat k n m),
        Indecomposable P → ∃! x : Sl2Dot.canonicalBasis, ∃ (s : ℤ) (R : _),
          f x = ⟨n, m, R⟩ ∧ Nonempty (P ≅ (shiftFun n m s).obj R) := by
  obtain ⟨g, hEF, hFE, hiso, hind, hun⟩ := exists_canonicalObj_candidates (k := k)
  have hEF0 : ∀ (x : Sl2Dot.canonicalBasis) (a b : ℕ) (n : ℤ), n ≤ (b : ℤ) - a →
      (x : Sl2Dot.integralForm) = Sl2Dot.divEF a b n →
      g x 0 = ⟨n, n + 2 * a - 2 * b, divPow k [(1, 0, a), (-1, 0, b)] n _ (wtDiv_EF a b n)⟩ :=
    fun x a b n h hx => (hEF x a b n 0 h hx).trans
      (congrArg (fun P => (⟨n, n + 2 * a - 2 * b, P⟩ : Σ n m : ℤ, Cat k n m))
        (U.dividedPower_eq_divPowObj _ _ _ _ _ _ _ _).symm)
  have hFE0 : ∀ (x : Sl2Dot.canonicalBasis) (a b : ℕ) (n : ℤ), (b : ℤ) - a < n →
      (x : Sl2Dot.integralForm) = Sl2Dot.divFE a b n →
      g x 0 = ⟨n, n + 2 * a - 2 * b, divPow k [(-1, 0, b), (1, 0, a)] n _ (wtDiv_FE a b n)⟩ :=
    fun x a b n h hx => (hFE x a b n 0 h hx).trans
      (congrArg (fun P => (⟨n, n + 2 * a - 2 * b, P⟩ : Σ n m : ℤ, Cat k n m))
        (U.dividedPower_eq_divPowObj _ _ _ _ _ _ _ _).symm)
  have hshift : ∀ x s, g x s =
      ⟨(g x 0).1, (g x 0).2.1, (shiftFun _ _ s).obj (g x 0).2.2⟩ := by
    intro x s
    obtain ⟨a, b, n, ⟨h, hx⟩ | ⟨h, hx⟩⟩ := canonicalBasis_cases x
    · rw [hEF x a b n s h hx, hEF0 x a b n h hx, candEF_eq_shift]
    · rw [hFE x a b n s h hx, hFE0 x a b n h hx, candFE_eq_shift]
  refine ⟨fun x => g x 0, hEF0, hFE0, ?_, fun x => hind x 0, ?_⟩
  · exact fun a b => (hiso a b 0).map fun e =>
      eqToIso (U.dividedPower_eq_divPowObj _ _ _ _ _ _ _ _) ≪≫ e ≪≫
        eqToIso (U.dividedPower_eq_divPowObj _ _ _ _ _ _ _ _).symm
  · intro n m P hP
    obtain ⟨x, ⟨s, R, hR, he⟩, huniq⟩ := hun n m P hP
    refine ⟨x, ?_, ?_⟩
    · rw [hshift] at hR
      rcases h0 : g x 0 with ⟨n', m', R'⟩
      rw [h0] at hR
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj hR
      obtain ⟨rfl, h3⟩ := Sigma.mk.inj (eq_of_heq h2)
      obtain rfl := eq_of_heq h3
      exact ⟨s, R', h0, he⟩
    · rintro y ⟨t, R', hy, he'⟩
      refine huniq y ⟨t, _, ?_, he'⟩
      rw [hshift, show g y 0 = _ from hy]

end KacMoody.Sl2

end
