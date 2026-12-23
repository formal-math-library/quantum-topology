import Canon.HigherFusion.FusionTwo.Classification.Action

/-!
# Strict 2-functors that are equivalences

Identities and composites of strict linear 2-functors that are equivalences are equivalences.

## Main results

* `HigherFusion.LinearTwoFun.isEquivalence_id`: the identity 2-functor is an equivalence.
* `HigherFusion.LinearTwoFun.IsEquivalence.comp`: equivalences compose.
-/

universe w u

open CategoryTheory Bicategory

namespace HigherFusion.LinearTwoFun

variable {k : Type w} [Field k] {A B C : LinearTwoCat.{w, u} k} {f : A → B} {g : B → C}

/-- The identity 2-functor is an equivalence. -/
theorem isEquivalence_id (A : LinearTwoCat.{w, u} k) : (LinearTwoFun.id A).IsEquivalence :=
  ⟨fun x y => inferInstanceAs (𝟭 (x ⟶ y)).IsEquivalence, fun c => ⟨c, ⟨.id c⟩⟩⟩

/-- Equivalences compose. -/
theorem IsEquivalence.comp {Φ : LinearTwoFun A B f} {Ψ : LinearTwoFun B C g}
    (hΦ : Φ.IsEquivalence) (hΨ : Ψ.IsEquivalence) : (Φ.comp Ψ).IsEquivalence := by
  refine ⟨fun x y => ?_, fun c => ?_⟩
  · have := hΦ.1 x y
    have := hΨ.1 (f x) (f y)
    exact inferInstanceAs (Φ.map x y ⋙ Ψ.map _ _).IsEquivalence
  · obtain ⟨b, ⟨e⟩⟩ := hΨ.2 c
    obtain ⟨a, ⟨d⟩⟩ := hΦ.2 b
    let p := (Ψ.map _ _).obj d.hom
    let q := (Ψ.map _ _).obj d.inv
    let η : 𝟙 (g (f a)) ≅ p ≫ q :=
      eqToIso (Ψ.map_id _).symm ≪≫ (Ψ.map _ _).mapIso d.unit ≪≫ eqToIso (Ψ.map_comp _ _)
    let ε : q ≫ p ≅ 𝟙 (g b) :=
      eqToIso (Ψ.map_comp _ _).symm ≪≫ (Ψ.map _ _).mapIso d.counit ≪≫ eqToIso (Ψ.map_id _)
    exact ⟨a, ⟨.mkOfAdjointifyCounit (f := p ≫ e.hom) (g := e.inv ≫ q)
      (η ≪≫ whiskerLeftIso p ((λ_ q).symm ≪≫ whiskerRightIso e.unit q ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm)
      (α_ _ _ _ ≪≫ whiskerLeftIso e.inv ((α_ _ _ _).symm ≪≫ whiskerRightIso ε e.hom ≪≫
        λ_ e.hom) ≪≫ e.counit)⟩⟩

end HigherFusion.LinearTwoFun
