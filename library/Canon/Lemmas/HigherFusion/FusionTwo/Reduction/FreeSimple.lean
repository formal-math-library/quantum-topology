/-
The free object of a connected monad has simple identity.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Splitting

/-!
# Connected monads split through objects with simple identity

When a monad `tX` on `X` is split through `Z` with a section of the counit and the space of
2-morphisms `𝟙 X ⟶ tX` is a line, every endomorphism of `𝟙 Z` is a scalar.

* `HigherFusion.Reduction.Splitting.simple_id`: the identity of `Z` is simple.
-/

universe w w' v u

open CategoryTheory Bicategory Limits

namespace HigherFusion.Reduction

variable {D : Type u} [Bicategory.{w', v} D] [∀ a b : D, Preadditive (a ⟶ b)] {k : Type w}
  [Field k] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D] {X Z : D} {tX : X ⟶ X}
  {μX : tX ≫ tX ⟶ tX} {ηX : 𝟙 X ⟶ tX}

/-- The identity of the object through which a connected monad splits is simple. -/
theorem Splitting.simple_id (S : Splitting μX ηX Z) [IsPresemisimple (Z ⟶ Z)]
    (hA : Module.finrank k (𝟙 X ⟶ tX) = 1) (hη : ηX ≠ 0) : Simple (𝟙 Z) := by
  let φ : (𝟙 Z ⟶ 𝟙 Z) → (𝟙 X ⟶ tX) := fun x =>
    S.u ≫ S.F ◁ ((λ_ S.G).inv ≫ x ▷ S.G ≫ (λ_ S.G).hom) ≫ S.e.hom
  have inj : Function.Injective φ := by
    intro x x' h
    have key : ∀ y : S.G ⟶ S.G,
        y = (ρ_ S.G).inv ≫ S.G ◁ (S.u ≫ S.F ◁ y) ⊗≫ S.r ▷ S.G ≫ (λ_ S.G).hom := by
      intro y
      symm
      calc _ = (ρ_ S.G).inv ≫ S.G ◁ S.u ⊗≫ ((S.G ≫ S.F) ◁ y ≫ S.r ▷ S.G) ≫ (λ_ S.G).hom := by
            bicategory
        _ = (ρ_ S.G).inv ≫ (S.G ◁ S.u ⊗≫ S.r ▷ S.G) ≫ 𝟙 Z ◁ y ≫ (λ_ S.G).hom := by
            rw [whisker_exchange]; bicategory
        _ = _ := by rw [S.zigzag]; simp
    have h' : S.u ≫ S.F ◁ ((λ_ S.G).inv ≫ x ▷ S.G ≫ (λ_ S.G).hom) =
        S.u ≫ S.F ◁ ((λ_ S.G).inv ≫ x' ▷ S.G ≫ (λ_ S.G).hom) := by
      simpa [φ, ← cancel_mono S.e.hom] using h
    have e : (λ_ S.G).inv ≫ x ▷ S.G ≫ (λ_ S.G).hom = (λ_ S.G).inv ≫ x' ▷ S.G ≫ (λ_ S.G).hom :=
      (key _).trans ((congrArg (fun y => (ρ_ S.G).inv ≫ S.G ◁ y ⊗≫ S.r ▷ S.G ≫ (λ_ S.G).hom)
        h').trans (key _).symm)
    exact S.eq_of_whiskerRight (by simpa using e)
  have hsmul : ∀ c : k, φ (c • 𝟙 (𝟙 Z)) = c • ηX := fun c => by
    simp [φ, LocallyLinear.smul_whiskerRight, LocallyLinear.whiskerLeft_smul, S.u_e]
  have hscal : ∀ x : 𝟙 Z ⟶ 𝟙 Z, ∃ c : k, x = c • 𝟙 (𝟙 Z) := fun x => by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ηX hη).1 hA (φ x)
    exact ⟨c, inj ((hc.symm).trans (hsmul c).symm)⟩
  have hne : ¬ IsZero (𝟙 Z) := fun h => hη <| by
    have := (congrArg φ (h.eq_of_src (𝟙 (𝟙 Z)) ((0 : k) • 𝟙 (𝟙 Z)))).trans (hsmul 0)
    rw [zero_smul] at this
    simpa [φ, S.u_e] using this
  obtain ⟨T, hT, ⟨r⟩⟩ := exists_simple_retract hne
  obtain ⟨c, hc⟩ := hscal (r.r ≫ r.i)
  have hi : c • r.i = r.i := by
    have := congrArg (r.i ≫ ·) hc
    simp only [← Category.assoc, r.retract, Category.id_comp, Linear.comp_smul,
      Category.comp_id] at this
    exact this.symm
  have hi0 : r.i ≠ 0 := fun h => id_nonzero T (by rw [← r.retract, h, zero_comp])
  have hc1 : c = 1 := smul_left_injective k hi0 (hi.trans (one_smul k r.i).symm)
  exact Simple.of_iso ⟨r.r, r.i, by rw [hc, hc1, one_smul], r.retract⟩

end HigherFusion.Reduction
