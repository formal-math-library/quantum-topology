/-
Cups at the slid component of a band sum are rings of the band sum.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidCupCases
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidTransport

/-!
# Cups at the slid component are rings of the band sum

Where the push-off runs against the component slid over, the cup of the band sum at the slid
component is an annulus born on it, so at the levels of a slide it is the ring of the band sum.

## Main results

* `FoamCat.BandFrame.hasBandSumRings`: **cups at the slid component are rings of the band sum**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.BandFrame

variable {n : ℕ} {u v : List Bool} {T T' : FramedTangle (n + 1) u v} {i : Fin (n + 1)}
  {J : Option (Fin (n + 1))} {side : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)}
  {z w : TangleStrand (n + 1)} {posZ posW placeZ placeY : ℕ}

/-- **Cups at the slid component are rings of the band sum**, where the push-off runs against the
component slid over. -/
theorem hasBandSumRings (F : BandFrame T T' i J side false j₀ d path z w posZ posW placeZ placeY)
    (M : TangleMarking T) (hi : M.point i = (j₀, posW))
    (hJ : ∀ c, J = some c → M.point c = (j₀, posZ)) (k : Type) [Field k] [CharZero k] :
    F.HasBandSumRings M hi hJ k := by
  intro hsite hwidth θ₁ hcut j hj t t₁ ht μ a b hn m μ₁ W f hf hw₂ e
  subst hj ht
  have hW : W = μ j := TangleMarking.cableBase_insertNth_slid rfl
  simp only [DottedTLGen.dom, Nat.add_zero] at hn
  have hW₁ : cableBase (i.insertNth 0 μ₁) (some (i.succAbove j)) = W + 2 := by
    rw [TangleMarking.cableBase_insertNth_slid rfl, hW]
    simp only [μ₁, Function.update_self, DottedTLGen.cod]
    omega
  have hm₁ : i.insertNth (α := fun _ => ℕ) 0 μ₁ =
      Function.update (i.insertNth 0 μ) (i.succAbove j) (W + 2) := by
    funext l
    rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨p, rfl⟩
    · simp
    · rcases eq_or_ne p j with rfl | hp
      · simp [μ₁, hW, DottedTLGen.cod]
        omega
      · simp [μ₁, hp]
  have up : ∀ μ' : Fin n → ℕ, i.insertNth (α := fun _ => ℕ) m μ' =
      Function.update (i.insertNth 0 μ') i m := fun μ' => (Fin.update_insertNth ..).symm
  -- the birth, named from the levels without parallels
  have conj : ∀ {mX mY : Fin (n + 1) → ℕ} (eX : i.insertNth m μ = mX) (eY : i.insertNth m μ₁ = mY),
      IsBirthMovie (F.pushedMarking M hi hJ) (i.insertNth (-(m : ℤ)) t₁)
        (i.insertNth (-(m : ℤ)) t₁) mX mY (i.succAbove j) a
        ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _)
        ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _)
        (eqToHom (congrArg ((F.pushedMarking M hi hJ).colourArrow k _) eX.symm) ≫ f ≫
          eqToHom (congrArg ((F.pushedMarking M hi hJ).colourArrow k _) eY) :
            (F.pushedMarking M hi hJ).colourArrow k (i.insertNth (-(m : ℤ)) t₁) mX ⟶
              (F.pushedMarking M hi hJ).colourArrow k (i.insertNth (-(m : ℤ)) t₁) mY) := by
    rintro _ _ rfl rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hf
  have hb := conj (up μ) (up μ₁)
  have key : ∀ {W₂ : ℕ} (_ : W₂ = W + 2)
      (hw₁ : (M.siteLevel (i.insertNth 0 μ₁) i)[M.besidePlace i (min posZ posW)]? = some W₂)
      (θ : (F.pushedMarking M hi hJ).colourArrow k (i.insertNth (-(m : ℤ)) t₁)
          (Function.update (i.insertNth 0 μ₁) i m) ⟶
        (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).bandArrow hw₁ k
          (M.ladderShift i (i.insertNth 0 t₁)) (M.ladderShift' i (i.insertNth 0 t₁)) (m + W₂) W₂
          (0 - -(m : ℤ))) [IsIso θ],
      F.IsTopCut M hi hJ (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)) hw₁
        (i.insertNth (-(m : ℤ)) t₁) m θ →
      ∀ (e : (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).bandArrow hw₁ k
          (M.ladderShift i (i.insertNth 0 t₁)) (M.ladderShift' i (i.insertNth 0 t₁)) (m + W₂) W₂
          (0 - -(m : ℤ)) =
        (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).bandArrow hw₂ k
          (M.ladderShift i (i.insertNth 0 t₁)) (M.ladderShift' i (i.insertNth 0 t₁)) (m + W + 2)
          (W + 2) (0 - -(m : ℤ))),
      ∃ R, (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).IsBandSumRing k (hwidth _)
          (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)) hw₂ (c := i.succAbove j)
          (M.ladderShift i (i.insertNth 0 t₁)) (M.ladderShift' i (i.insertNth 0 t₁))
          (M.ringPlace (i.succAbove j) (min posZ posW) 0 a b) (m + W) R ∧
        EqUpToUnit k ((eqToHom (congrArg ((F.pushedMarking M hi hJ).colourArrow k _) (up μ).symm) ≫
            f ≫ eqToHom (congrArg ((F.pushedMarking M hi hJ).colourArrow k _) (up μ₁))) ≫
            θ ≫ eqToHom e)
          ((eqToHom (congrArg ((F.pushedMarking M hi hJ).colourArrow k _) (up μ).symm) ≫
            (θ₁ t₁ μ (-(m : ℤ)) m).hom) ≫ R) := by
    rintro _ rfl hw₁ θ _ hθ e
    obtain rfl : b = W - a := by omega
    obtain ⟨R, hR, hRe⟩ := F.exists_bandSumRing_birth M hi hJ (hsite _ 0 (Nat.zero_le _))
      (hwidth _) (hsite _ 0 (Nat.zero_le _)) hw₁ hm₁ (show a ≤ W by omega)
      (TangleMarking.isCutShift_insertNth t₁ _)
      (θ := eqToHom (congrArg ((F.pushedMarking M hi hJ).colourArrow k _) (up μ).symm) ≫
        (θ₁ t₁ μ (-(m : ℤ)) m).hom)
      (hcut t₁ μ _ m) hθ hb
    refine ⟨R, hR, ?_⟩
    rw [show θ ≫ eqToHom e = θ from Category.comp_id θ]
    exact hRe
  obtain ⟨R, hR, hRe⟩ := key hW₁ (hwidth _)
    (eqToHom (congrArg ((F.pushedMarking M hi hJ).colourArrow k _) (up μ₁).symm) ≫
      (θ₁ t₁ μ₁ (-(m : ℤ)) m).hom) (hcut t₁ μ₁ _ m) e
  refine ⟨R, hR, ?_⟩
  have := hRe.comp_left (eqToHom (congrArg ((F.pushedMarking M hi hJ).colourArrow k _) (up μ)))
  simpa using this

end FoamCat.BandFrame

end
