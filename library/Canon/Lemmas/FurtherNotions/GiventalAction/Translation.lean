/-
Translates of families of classes in terms of the push-forwards of their terms.
-/
import Canon.AlgebraicGeometry.Moduli.UnitalCohFT
import Canon.Lemmas.FurtherNotions.GiventalAction.RationalSum

/-!
# Translates and push-forwards

The value of a translate is the sum of the push-forwards of classes with more and more forgotten
points, divided by factorials.  It is a finite sum after a linear map which kills all but finitely
many of them.

## Main results

* `UnitalCohFT.mem_naturalFamilies`: the classes of a theory can be translated.
* `FurtherNotions.GiventalAction.isTranslation_iff_isRationalSum`: translates as rational sums.
* `FurtherNotions.GiventalAction.isTranslation_of_sum`: push-forwards that end give a translate.
* `FurtherNotions.GiventalAction.exists_map_eq_sum`: a translate after a linear map.
* `FurtherNotions.GiventalAction.translation_unique`: a translate is unique where push-forwards are.
* `FurtherNotions.GiventalAction.isTranslation_congr`: translates see the stable types only.
-/

open Finset ModuliIntersectionData

/-- The classes of a theory are multilinear and natural in the points. -/
theorem UnitalCohFT.mem_naturalFamilies {M : ModuliIntersectionData.{1}} {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V) :
    (fun g n => ⇑(F.omega g n)) ∈ M.naturalFamilies V :=
  fun g n h => ⟨⟨F.omega g n, fun _ => rfl⟩, F.omega_relabel h⟩

namespace FurtherNotions.GiventalAction

variable {M : ModuliIntersectionData.{1}} {V : Type*} [AddCommGroup V] [Module ℂ V] {T : ℕ → V}
  {Θ Θ' : M.ClassFamily V}

/-- **Translates as rational sums.** -/
theorem isTranslation_iff_isRationalSum : M.IsTranslation T Θ Θ' ↔
    M.IsDeligneMumford ∧ T 0 = 0 ∧ Θ ∈ M.naturalFamilies V ∧
    ∀ (g n : ℕ) (h : 2 < 2 * g + n) (v : Fin n → V), ∃ β : ℕ → ComplexCohomology (M.space g n),
      (∀ m, IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n)
        (M.translationTerm T Θ g n m v) (β m)) ∧
      IsRationalSum (fun m => (m.factorial : ℂ)⁻¹ • β m) (Θ' g n v) := by
  simp only [IsTranslation, isRationalSum_iff_powerSeries, exists_and_left]

/-- **Push-forwards of the terms that end** give a translate. -/
theorem isTranslation_of_sum (hM : M.IsDeligneMumford) (hT : T 0 = 0)
    (hΘ : Θ ∈ M.naturalFamilies V)
    (h : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (v : Fin n → V),
      ∃ (N : ℕ) (β : ℕ → ComplexCohomology (M.space g n)),
        (∀ m, IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n)
          (M.translationTerm T Θ g n m v) (β m)) ∧
        (∀ m, N ≤ m → β m = 0) ∧ Θ' g n v = ∑ m ∈ range N, (m.factorial : ℂ)⁻¹ • β m) :
    M.IsTranslation T Θ Θ' :=
  isTranslation_iff_isRationalSum.2 ⟨hM, hT, hΘ, fun g n hs v => by
    obtain ⟨N, β, hβ, h0, e⟩ := h g n hs v
    exact ⟨β, hβ, (isRationalSum_iff_eq_sum fun m hm => by rw [h0 m hm, smul_zero]).2 e⟩⟩

/-- **A translate after a linear map** which kills the push-forwards of all terms from the `N`-th
on. -/
theorem exists_map_eq_sum (hΘ : M.IsTranslation T Θ Θ') {g n : ℕ} (h : 2 < 2 * g + n)
    (v : Fin n → V) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (L : ComplexCohomology (M.space g n) →ₗ[ℂ] W) {N : ℕ}
    (hL : ∀ m β, N ≤ m → IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n)
      (M.translationTerm T Θ g n m v) β → L β = 0) :
    ∃ β : ℕ → ComplexCohomology (M.space g n),
      (∀ m, IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n)
        (M.translationTerm T Θ g n m v) (β m)) ∧
      L (Θ' g n v) = ∑ m ∈ range N, (m.factorial : ℂ)⁻¹ • L (β m) := by
  obtain ⟨β, hβ, hv⟩ := (isTranslation_iff_isRationalSum.1 hΘ).2.2.2 g n h v
  refine ⟨β, hβ, (isRationalSum_iff_eq_sum fun m hm => ?_).1 (by simpa using hv.map L)⟩
  rw [hL m _ hm (hβ m), smul_zero]

/-- **A translate is unique where push-forwards are.** -/
theorem translation_unique {Θ'' : M.ClassFamily V} {g n : ℕ} (h : 2 < 2 * g + n)
    (hu : ∀ m (α : ComplexCohomology (M.space g (n + m))) β β',
      IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n) α β →
      IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n) α β' → β = β')
    (hΘ : M.IsTranslation T Θ Θ') (hΘ' : M.IsTranslation T Θ Θ'') : Θ' g n = Θ'' g n :=
  funext fun v => by
  obtain ⟨β, hβ, e⟩ := (isTranslation_iff_isRationalSum.1 hΘ).2.2.2 g n h v
  obtain ⟨β', hβ', e'⟩ := (isTranslation_iff_isRationalSum.1 hΘ').2.2.2 g n h v
  obtain rfl : β = β' := funext fun m => hu m _ _ _ (hβ m) (hβ' m)
  exact e.unique e'

/-- **Translates see the stable types only.** -/
theorem isTranslation_congr {Φ Φ' : M.ClassFamily V}
    (h : ∀ g n, 2 < 2 * g + n → Θ g n = Φ g n) (h' : ∀ g n, 2 < 2 * g + n → Θ' g n = Φ' g n)
    (hΘ : M.IsTranslation T Θ Θ') : M.IsTranslation T Φ Φ' := by
  obtain ⟨hM, hT, hn, hΘ⟩ := hΘ
  refine ⟨hM, hT, fun g n hs => h g n hs ▸ hn g n hs, fun g n hs v => ?_⟩
  have e : ∀ m, M.translationTerm T Θ g n m v = M.translationTerm T Φ g n m v := fun m => by
    rw [translationTerm, translationTerm, h g (n + m) (by omega)]
  simpa only [e, h' g n hs] using hΘ g n hs v

end FurtherNotions.GiventalAction
