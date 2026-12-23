/-
A Kirby colour from satellites, their isotopy invariance and the saddles of short band sums.
-/
import Canon.Lemmas.FoamCategories.Kirby.BandSumFraming
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Targets
import Canon.Lemmas.FoamCategories.Kirby.KirbyColourNonzero
import Canon.Lemmas.FoamCategories.Kirby.ColouredSlide
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherColours

/-!
# Assembly of the handle slide invariance of the Kirby colour

If every framed tangle has a satellite functor, framed isotopic tangles have isomorphic ones and
for every short band sum the extensions with the Kirby colour on the component slid over agree
naturally in the tensor powers of the others, then the Kirby colour is invariant under framed band
sums, naturally in all colours of the other components.

## Main results

* `FoamCat.exists_kirbyColour_of_slides`: the statement from these inputs.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace FoamCat

open ShiftedDottedTL

variable {k : Type} [Field k] [CharZero k]

omit [CharZero k] in
/-- An isomorphism with a colour `ω` at `i` on tensor powers at the other places gives one on all
colours there. -/
theorem nonempty_iso_of_powers {n : ℕ} {i : Fin (n + 1)} {D : Type 1} [Category.{0} D]
    [Preadditive D] [HasFiniteBiproducts D]
    {Φ Φ' : (Fin (n + 1) → ShiftedDottedTL k) ⥤ D}
    {Ψ Ψ' : (Fin (n + 1) → AnnularColour k) ⥤ Ind D} (hΨ : IsColourExtension (Φ ⋙ Ind.yoneda) Ψ)
    (hΨ' : IsColourExtension (Φ' ⋙ Ind.yoneda) Ψ') {ω : AnnularColour k}
    (e : (insertColour i Ψ).obj ω ≅ (insertColour i Ψ').obj ω) :
    Nonempty (Prod.sectL ({l : Fin (n + 1) // l ≠ i} → AnnularColour k) ω ⋙ colourInsert i ⋙ Ψ ≅
      Prod.sectL ({l : Fin (n + 1) // l ≠ i} → AnnularColour k) ω ⋙ colourInsert i ⋙ Ψ') :=
  nonempty_iso_otherColours i ω hΨ hΨ'
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => (Category.comp_id _).trans
        (Category.id_comp _).symm) ≪≫ e ≪≫
      NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => (Category.comp_id _).trans
        (Category.id_comp _).symm))

variable (k) in
/-- **The Kirby colour from satellites, isotopy invariance and short band sums.** -/
theorem exists_kirbyColour_of_slides
    (hex : ∀ (r : ℕ) (u v : List Bool) (T : FramedTangle r u v),
      ∃ Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length),
        IsSatelliteFunctor T Φ)
    (hinv : ∀ (r : ℕ) (u v : List Bool) (T T' : FramedTangle r u v), T.IsFramedIsotopic T' →
      ∀ Φ Φ' : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length),
        IsSatelliteFunctor T Φ → IsSatelliteFunctor T' Φ' → Nonempty (Φ ≅ Φ'))
    (hband : ∀ (n : ℕ) (u v : List Bool) (T T' : FramedTangle (n + 1) u v) (i : Fin (n + 1))
      (J : Option (Fin (n + 1))), IsShortBandSum T T' i J →
      ∃ (Φ Φ' : (Fin (n + 1) → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length))
        (Ψ Ψ' : (Fin (n + 1) → AnnularColour k) ⥤
          Ind (TangleHomotopyCategory k (u.length + v.length))),
        IsSatelliteFunctor T Φ ∧ IsColourExtension (Φ ⋙ Ind.yoneda) Ψ ∧
        IsSatelliteFunctor T' Φ' ∧ IsColourExtension (Φ' ⋙ Ind.yoneda) Ψ' ∧
        Nonempty ((insertColour i Ψ).obj (kirbyColour k) ≅
          (insertColour i Ψ').obj (kirbyColour k))) :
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
  refine ⟨fun r u v T => ?_, fun r u v T T' i J h => h.framing_eq, kirbyColour k,
    not_isZero_kirbyColour k, fun r u v T T' i J h Φ Φ' Ψ Ψ' hΦ hΨ hΦ' hΨ' => ?_⟩
  · obtain ⟨Φ, hΦ⟩ := hex r u v T
    obtain ⟨Ψ, hΨ⟩ := exists_isColourExtension_of_isSatelliteFunctor hΦ
    exact ⟨Φ, Ψ, hΦ, hΨ⟩
  obtain ⟨-, T₀, T₁, h₀, hs, h₁⟩ := h
  match r, i with
  | n + 1, i =>
    obtain ⟨Φ₀, Φ₁, Ψ₀, Ψ₁, hΦ₀, hΨ₀, hΦ₁, hΨ₁, ⟨eω⟩⟩ := hband n u v T₀ T₁ i J hs
    have := hasFiniteBiproducts_homotopyCategory
      (Mat_ (BarNatan.ShiftedDotted k (u.length + v.length))) (ComplexShape.up ℤ)
    obtain ⟨f₀⟩ := hinv _ u v T T₀ h₀ Φ Φ₀ hΦ hΦ₀
    obtain ⟨f₁⟩ := hinv _ u v T₁ T' h₁ Φ₁ Φ' hΦ₁ hΦ'
    obtain ⟨g₀⟩ := hΨ.nonempty_iso hΨ₀ f₀
    obtain ⟨g₁⟩ := hΨ₁.nonempty_iso hΨ' f₁
    obtain ⟨g⟩ := nonempty_iso_of_powers hΨ₀ hΨ₁ eω
    exact ⟨Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ g₀) ≪≫ g ≪≫
      Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ g₁)⟩

end FoamCat
