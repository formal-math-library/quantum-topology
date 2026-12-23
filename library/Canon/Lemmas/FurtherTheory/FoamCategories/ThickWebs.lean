/-
The images of products of divided powers under a foamation are thick webs.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.FoamBaseChange
import Canon.Lemmas.FoamCategories.Comparison.ThickWords
import Canon.Lemmas.FoamCategories.Invariance.WebTerms

/-!
# Products of divided powers as thick webs

A foamation sends the product of divided powers of a word, shifted, to the web of its thick rungs
with the same shift, over every commutative ring.

* `FurtherTheory.ThickWebs.nonempty_divPow_iso`: shifted products.
* `FurtherTheory.ThickWebs.nonempty_dividedPower_iso`: products without a shift.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody FoamCat

namespace FurtherTheory.ThickWebs

variable {k : Type u} [CommRing k] {n m : ℕ} {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}

/-- **The image of a shifted product of divided powers is its thick web**, with the same shift. -/
theorem nonempty_divPow_iso (hΦ : IsFoamation n Φ) (w : List (ℤˣ × Fin (m - 1) × ℕ))
    (lam mu : Fin m → ℤ) (hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) w = mu)
    (hb : WordBounded n (plainWord w) lam) (t : ℤ) :
    Nonempty ((completedFunctor Φ lam mu).obj (glDivPowObj w lam mu hw t) ≅
      (Idempotents.toKaroubi _).obj
        (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (thickWord w lam) t)) := by
  have hx : wordAct (act (glRoot m)) (plainWord w) lam = mu :=
    (wordAct_plainWord (glRoot m) w lam).trans hw
  let T := divShift (QuantumGroup.glCartan m) w + t
  have hP := glDivPowObj_p_eq (k := k) w hw hx t
  have hp := (congrArg₂ (· ≫ ·) hP hP).symm.trans
    ((glDivPowObj (k := k) w lam mu hw t).idem.trans hP)
  have e : glDivPowObj (k := k) w lam mu hw t =
      (⟨glWord k (plainWord w) lam mu hx T, _, hp⟩ : GlCompletedHom (k := k) lam mu) :=
    Idempotents.Karoubi.ext rfl ((Category.comp_id _).trans (hP.trans (Category.id_comp _).symm))
  obtain ⟨ι, hι⟩ := hΦ.exists_isCoherent
  obtain ⟨u, v, hu, hv, du, dv, h₁, h₂⟩ :=
    (HasRetractOfDeg.thickWord_spec (FoamBaseChange.respectsRelations k) w lam hb).1
  obtain ⟨i, -, -⟩ := exists_iso_webSum_of_retract hι hx (seqIdem_mem_cells lam w [])
    (seqIdem_mem_homogeneousPart_zero (k := k) lam w) hp rfl hu hv du dv h₁ h₂
  rw [e]
  exact ⟨i ≪≫ eqToIso (by simp)⟩

/-- The image of a product of divided powers is its thick web, without a shift. -/
theorem nonempty_dividedPower_iso (hΦ : IsFoamation n Φ) (w : List (ℤˣ × Fin (m - 1) × ℕ))
    (lam mu : Fin m → ℤ) (hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) w = mu)
    (hb : WordBounded n (plainWord w) lam) :
    Nonempty ((completedFunctor Φ lam mu).obj (glDividedPower w lam mu hw) ≅
      (Idempotents.toKaroubi _).obj
        (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (thickWord w lam) 0)) := by
  rw [glDividedPower_eq_glDivPowObj]
  exact nonempty_divPow_iso hΦ w lam mu hw hb 0

end FurtherTheory.ThickWebs

end
