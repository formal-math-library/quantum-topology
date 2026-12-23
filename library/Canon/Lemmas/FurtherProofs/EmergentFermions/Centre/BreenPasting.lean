/-
The Breen polytope of half-braidings, over plain cells of a bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric

/-!
# The two pastings of the Breen polytope

In the Drinfeld centre the braiding of `X` with a tensor product is compared with its factors by
the monoidality cell of the half-braiding of `X`, the braiding of a tensor product is a composite
of the two half-braidings, and the cell of the braiding of `X` and `Y` at `Z` is pasted from two
monoidality cells and a naturality square of the half-braiding of `X`. So both sides of the Breen
polytope consist of the same three cells, up to the associators that are cancelled.

* `FurtherProofs.EmergentFermions.core_breenPasting`: the two sides agree, for any cells of
  this shape in a bicategory.
-/

universe w v u

open CategoryTheory Bicategory

namespace FurtherProofs.EmergentFermions

variable {B : Type u} [Bicategory.{w, v} B]
  {e₀ e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ d₀ d₁ : B}
  {p : e₀ ⟶ e₁} {p' : e₁ ⟶ e₀} {u : e₀ ⟶ e₂} {q : e₂ ⟶ e₃} {q' : e₃ ⟶ e₂} {v : e₃ ⟶ e₄}
  {r : e₅ ⟶ e₄} {r' : e₄ ⟶ e₅} {w : e₅ ⟶ e₆} {s : e₆ ⟶ e₇} {s' : e₇ ⟶ e₆}
  {w₁ : e₁ ⟶ e₈} {t : e₉ ⟶ e₈} {t' : e₈ ⟶ e₉} {u₁ : e₉ ⟶ d₀} {z : d₀ ⟶ d₁} {z' : d₁ ⟶ d₀}
  {v₁ : d₁ ⟶ e₇} {H : e₁ ⟶ e₅} {H' : e₈ ⟶ e₆} {K : e₂ ⟶ e₇} {K' : e₀ ⟶ d₁}

/-- The pasting of `R⁻¹`, `N⁻¹` and `R'` past the pairs `p' p`, `r r'`, `t' t`, `s s'` of
associators is that of the cell `D` between the composites `K`, `K'`, freed of their outer
associators by `S` and `S'`. -/
theorem core_breenPasting (εp : p' ≫ p ≅ 𝟙 e₁) (ηq : 𝟙 e₂ ≅ q ≫ q') (εq : q' ≫ q ≅ 𝟙 e₃)
    (ηr : 𝟙 e₅ ≅ r ≫ r') (ηs : 𝟙 e₆ ≅ s ≫ s') (εt : t' ≫ t ≅ 𝟙 e₈) (ηz : 𝟙 d₀ ≅ z ≫ z')
    (εz : z' ≫ z ≅ 𝟙 d₁)
    (hq : q ◁ εq.inv ⊗≫ ηq.inv ▷ q = (ρ_ q).hom ≫ (λ_ q).inv)
    (hz : z ◁ εz.inv ⊗≫ ηz.inv ▷ z = (ρ_ z).hom ≫ (λ_ z).inv)
    (R : p ≫ H ≫ r ≅ u ≫ q ≫ v) (R' : t ≫ H' ≫ s ≅ u₁ ≫ z ≫ v₁) {N N' : w₁ ≫ H' ≅ H ≫ w}
    (hN : N = N') (hK : K = q ≫ v ≫ r' ≫ w ≫ s) (hK' : K' = p ≫ w₁ ≫ t' ≫ u₁ ≫ z)
    {D : u ≫ K ≅ K' ≫ v₁} {S : q' ≫ K ≫ s' ≅ v ≫ r' ≫ w} {S' : p' ≫ K' ≫ z' ≅ w₁ ≫ t' ≫ u₁}
    (hD : D = whiskerLeftIso u (eqToIso hK) ≪≫ (Iso.refl _ ≪⊗≫
      whiskerRightIso R.symm (r' ≫ w ≫ s) ≪⊗≫
      whiskerLeftIso (p ≫ H) (whiskerRightIso ηr.symm (w ≫ s)) ≪⊗≫
      whiskerLeftIso p (whiskerRightIso N'.symm s) ≪⊗≫
      whiskerLeftIso (p ≫ w₁) (whiskerRightIso εt.symm (H' ≫ s)) ≪⊗≫
      whiskerLeftIso (p ≫ w₁ ≫ t') R' ≪⊗≫ Iso.refl _) ≪≫ whiskerRightIso (eqToIso hK'.symm) v₁)
    (hS : S = whiskerLeftIso q' (whiskerRightIso (eqToIso hK) s') ≪≫ (Iso.refl _ ≪⊗≫
      whiskerRightIso εq (v ≫ r' ≫ w ≫ s ≫ s') ≪⊗≫
      whiskerLeftIso (v ≫ r' ≫ w) ηs.symm ≪⊗≫ Iso.refl _))
    (hS' : S' = whiskerLeftIso p' (whiskerRightIso (eqToIso hK') z') ≪≫ (Iso.refl _ ≪⊗≫
      whiskerRightIso εp (w₁ ≫ t' ≫ u₁ ≫ z ≫ z') ≪⊗≫
      whiskerLeftIso (w₁ ≫ t' ≫ u₁) ηz.symm ≪⊗≫ Iso.refl _)) :
    (𝟙 _ ⊗≫ ((λ_ H).symm ≪≫ whiskerRightIso εp.symm H ≪≫ (ρ_ _).symm ≪≫
              whiskerLeftIso _ ηr ≪⊗≫ whiskerLeftIso p' (whiskerRightIso R r') ≪⊗≫
              Iso.refl (p' ≫ u ≫ q ≫ v ≫ r')).inv ▷ w ≫ N.inv ≫
        w₁ ◁ ((λ_ H').symm ≪≫ whiskerRightIso εt.symm H' ≪≫ (ρ_ _).symm ≪≫
              whiskerLeftIso _ ηs ≪⊗≫ whiskerLeftIso t' (whiskerRightIso R' s') ≪⊗≫
              Iso.refl (t' ≫ u₁ ≫ z ≫ v₁ ≫ s')).hom ⊗≫ 𝟙 _ :
      p' ≫ u ≫ q ≫ v ≫ r' ≫ w ⟶ w₁ ≫ t' ≫ u₁ ≫ z ≫ v₁ ≫ s') =
      𝟙 _ ⊗≫ (p' ≫ u ≫ q) ◁ S.inv ⊗≫ (p' ≫ u) ◁ ηq.inv ▷ (K ≫ s') ⊗≫ p' ◁ D.hom ▷ s' ⊗≫
        (p' ≫ K') ◁ εz.inv ▷ (v₁ ≫ s') ⊗≫ S'.hom ▷ (z ≫ v₁ ≫ s') ⊗≫ 𝟙 _ := by
  subst hN hK hK' hD hS hS'
  simp only [bicategoricalIsoComp, Iso.trans_inv, Iso.trans_hom, Iso.refl_inv, Iso.refl_hom,
    Iso.symm_inv, Iso.symm_hom, whiskerLeftIso_inv, whiskerLeftIso_hom, whiskerRightIso_inv,
    whiskerRightIso_hom, eqToIso_refl]
  let Ψ : p' ≫ u ≫ q ≫ v ≫ r' ≫ w ⟶ w₁ ≫ t' ≫ t ≫ H' :=
    𝟙 _ ⊗≫ p' ◁ R.inv ▷ (r' ≫ w) ⊗≫ (p' ≫ p ≫ H) ◁ ηr.inv ▷ w ⊗≫ εp.hom ▷ (H ≫ w) ⊗≫
      N.inv ⊗≫ w₁ ◁ εt.inv ▷ H' ⊗≫ 𝟙 _
  let Φ : H ≫ w ≫ s ≫ s' ⟶ w₁ ≫ t' ≫ u₁ ≫ z ≫ z' ≫ z ≫ v₁ ≫ s' :=
    𝟙 _ ⊗≫ N.inv ▷ (s ≫ s') ⊗≫ w₁ ◁ εt.inv ▷ (H' ≫ s ≫ s') ⊗≫ (w₁ ≫ t') ◁ R'.hom ▷ s' ⊗≫
      (w₁ ≫ t' ≫ u₁ ≫ z) ◁ εz.inv ▷ (v₁ ≫ s') ⊗≫ 𝟙 _
  symm
  calc
    _ = 𝟙 _ ⊗≫ (p' ≫ u ≫ q ≫ v ≫ r' ≫ w) ◁ ηs.hom ⊗≫
          (p' ≫ u) ◁ (q ◁ εq.inv ⊗≫ ηq.inv ▷ q) ▷ (v ≫ r' ≫ w ≫ s ≫ s') ⊗≫
          p' ◁ R.inv ▷ (r' ≫ w ≫ s ≫ s') ⊗≫ (p' ≫ p ≫ H) ◁ ηr.inv ▷ (w ≫ s ≫ s') ⊗≫
          ((p' ≫ p) ◁ Φ ≫ εp.hom ▷ _) ⊗≫
          (w₁ ≫ t' ≫ u₁) ◁ (ηz.inv ▷ z) ▷ (v₁ ≫ s') ⊗≫ 𝟙 _ := by
      simp only [Φ]; bicategory
    _ = 𝟙 _ ⊗≫ (p' ≫ u ≫ q ≫ v ≫ r' ≫ w) ◁ ηs.hom ⊗≫
          p' ◁ R.inv ▷ (r' ≫ w ≫ s ≫ s') ⊗≫ (p' ≫ p ≫ H) ◁ ηr.inv ▷ (w ≫ s ≫ s') ⊗≫
          εp.hom ▷ (H ≫ w ≫ s ≫ s') ⊗≫ N.inv ▷ (s ≫ s') ⊗≫ w₁ ◁ εt.inv ▷ (H' ≫ s ≫ s') ⊗≫
          (w₁ ≫ t') ◁ R'.hom ▷ s' ⊗≫
          (w₁ ≫ t' ≫ u₁) ◁ (z ◁ εz.inv ⊗≫ ηz.inv ▷ z) ▷ (v₁ ≫ s') ⊗≫ 𝟙 _ := by
      rw [hq, whisker_exchange]; simp only [Φ]; bicategory
    _ = 𝟙 _ ⊗≫ ((p' ≫ u ≫ q ≫ v ≫ r' ≫ w) ◁ ηs.hom ≫ Ψ ▷ (s ≫ s')) ⊗≫
          (w₁ ≫ t') ◁ R'.hom ▷ s' ⊗≫ 𝟙 _ := by
      rw [hz]; simp only [Ψ]; bicategory
    _ = _ := by
      rw [whisker_exchange]; simp only [Ψ]; bicategory

end FurtherProofs.EmergentFermions
