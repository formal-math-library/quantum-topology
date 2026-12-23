/-
A Kirby colour from the agreement of markings and band slides.
-/
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloExistence
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.Assembly
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandSlides

/-!
# The Kirby colour from its two geometric inputs

Every framed tangle has a satellite functor, so the Kirby colour is invariant under framed band
sums once the markings of each diagram agree and each short band sum has a band slide.

## Main results

* `FoamCat.exists_kirbyColour_of_bandSlides`: the statement from these two inputs.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

namespace FoamCat

/-- **The Kirby colour from agreeing markings and band slides.** -/
theorem exists_kirbyColour_of_bandSlides (k : Type) [Field k] [CharZero k]
    (hmark : ∀ (r : ℕ) (u v : List Bool) (T : FramedTangle r u v) (M M' : TangleMarking T),
      M.Agree k M')
    (hslides : ∀ (n : ℕ) (u v : List Bool) (T T' : FramedTangle (n + 1) u v) (i : Fin (n + 1))
      (J : Option (Fin (n + 1))), IsShortBandSum T T' i J →
      have := hasFiniteBiproducts_homotopyCategory
        (Mat_ (BarNatan.ShiftedDotted k (u.length + v.length))) (ComplexShape.up ℤ)
      ∃ (Φ Φ' : (Fin (n + 1) → ShiftedDottedTL k) ⥤
          TangleHomotopyCategory k (u.length + v.length)) (w : (Fin n → ℕ) → ℕ),
        IsSatelliteFunctor T Φ ∧ IsSatelliteFunctor T' Φ' ∧
          (∀ μ μ' : Fin n → ℕ, (∀ l, μ l % 2 = μ' l % 2) → w μ % 2 = w μ' % 2) ∧
            Nonempty (BandSlides i Φ' Φ w)) :
    (∀ (r : ℕ) (u v : List Bool) (T : FramedTangle r u v),
      ∃ (Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length))
        (Ψ : (Fin r → AnnularColour k) ⥤ Ind (TangleHomotopyCategory k (u.length + v.length))),
        IsSatelliteFunctor T Φ ∧ IsColourExtension (Φ ⋙ Ind.yoneda) Ψ) ∧
    (∀ (r : ℕ) (u v : List Bool) (T T' : FramedTangle r u v) (i : Fin r) (J : Option (Fin r)),
      IsFramedBandSum T T' i J → ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ c : Fin r, T'.framing c =
        if some c = J then T.framing c + T.framing i + 2 * e * T.linkingNumber c i
        else T.framing c) ∧
    ∃ ω : AnnularColour k, ¬ IsZero ω ∧
      ∀ (r : ℕ) (u v : List Bool) (T T' : FramedTangle r u v) (i : Fin r) (J : Option (Fin r)),
        IsFramedBandSum T T' i J →
        ∀ (Φ Φ' : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length))
          (Ψ Ψ' : (Fin r → AnnularColour k) ⥤ Ind (TangleHomotopyCategory k (u.length + v.length))),
          IsSatelliteFunctor T Φ → IsColourExtension (Φ ⋙ Ind.yoneda) Ψ →
          IsSatelliteFunctor T' Φ' → IsColourExtension (Φ' ⋙ Ind.yoneda) Ψ' →
          Nonempty (Prod.sectL ({j : Fin r // j ≠ i} → AnnularColour k) ω ⋙ colourInsert i ⋙ Ψ ≅
            Prod.sectL ({j : Fin r // j ≠ i} → AnnularColour k) ω ⋙ colourInsert i ⋙ Ψ') := by
  refine exists_kirbyColour_of_slides k (fun _ _ _ T => exists_isSatelliteFunctor k T)
    (fun r u v _ _ h _ _ hΦ hΦ' => nonempty_iso_of_isFramedIsotopic (hmark r u v)
      (fun _ M => M.hasEssentialAnnuli k) h hΦ hΦ')
    fun n u v T T' i J h => ?_
  have := hasFiniteBiproducts_homotopyCategory
    (Mat_ (BarNatan.ShiftedDotted k (u.length + v.length))) (ComplexShape.up ℤ)
  obtain ⟨Φ, Φ', w, hΦ, hΦ', hw, ⟨S⟩⟩ := hslides n u v T T' i J h
  obtain ⟨Ψ, hΨ⟩ := exists_isColourExtension_of_isSatelliteFunctor hΦ
  obtain ⟨Ψ', hΨ'⟩ := exists_isColourExtension_of_isSatelliteFunctor hΦ'
  obtain ⟨e⟩ := S.nonempty_iso_kirbyColour hΦ'.1 hΦ.1 hΨ' hΨ hw
  exact ⟨Φ, Φ', Ψ, Ψ', hΦ, hΨ, hΦ', hΨ', ⟨e.symm⟩⟩

end FoamCat

end
