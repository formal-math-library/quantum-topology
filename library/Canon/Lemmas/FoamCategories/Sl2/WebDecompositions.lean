/-
Isomorphisms of ladders as isomorphisms of webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.GradedCalculus
import Canon.Lemmas.FoamCategories.Sl2.StateSpace
import Canon.Lemmas.FoamCategories.Sl2.WebHom

/-!
# Isomorphisms and splittings of webs with vanishing parameter

Ladders that are isomorphic, or that split, by foams with free parameter do so as 1-morphisms of
`FoamZero m`.

* `FoamCat.Sl2.LadderIso.nonempty_webIso`: isomorphic ladders give isomorphic webs.
* `FoamCat.Sl2.SplitsTwo.nonempty_webIso`: a split ladder is the sum of the two shifted webs.
-/

open CategoryTheory Bicategory Limits PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {x y : Option (Labels m)} {u v w : List (Rung m)} {t t' t'' : ℤ}
  {hu : wordAct Rung.act u x = y} {hv : wordAct Rung.act v x = y}
  {hw : wordAct Rung.act w x = y} {c d e : Cell m}

/-- The composite of two morphisms of webs is that of a congruent combination. -/
theorem webHom_comp_eq (hc : c ∈ cellsDeg x u v (t - t')) (hd : d ∈ cellsDeg x v w (t' - t''))
    (he : e ∈ cellsDeg x u w (t - t'')) (h : c * d - e ∈ foamIdeal x u w) :
    (webHom hc : FoamZero.web u t hu ⟶ FoamZero.web v t' hv) ≫
      (webHom hd : _ ⟶ FoamZero.web w t'' hw) = webHom he :=
  (webHom_comp (hc := hc) (hd := hd)).trans (webHom_eq_iff.2 (foamIdeal_le_zeroIdeal h))

/-- The identity of a web is the identity foam. -/
theorem webHom_one :
    (webHom (cellsDeg_of_eq (one_mem_cellsDeg x u) (sub_self t).symm) :
      FoamZero.web u t hu ⟶ FoamZero.web u t hu) = 𝟙 _ := by
  refine Eq.trans ?_ ((Mat_.embedding _).map_id _)
  exact funext fun _ => funext fun _ => Subtype.ext (id_eq_cell _).symm

/-- **Isomorphic ladders give isomorphic webs.** -/
theorem LadderIso.nonempty_webIso (h : LadderIso x u v) (t : ℤ) :
    Nonempty (FoamZero.web u t hu ≅ FoamZero.web v t hv) := by
  obtain ⟨α, hα, β, hβ, h₁, h₂⟩ := h
  exact ⟨{ hom := webHom (cellsDeg_of_eq hα (sub_self t).symm)
           inv := webHom (cellsDeg_of_eq hβ (sub_self t).symm)
           hom_inv_id := (webHom_comp_eq _ _ _ h₁).trans webHom_one
           inv_hom_id := (webHom_comp_eq _ _ _ h₂).trans webHom_one }⟩

/-- **A split ladder is the sum of the two shifts.** -/
theorem SplitsTwo.nonempty_webIso (h : SplitsTwo x u v) (t : ℤ) :
    haveI := hasBinaryBiproducts_of_finite_biproducts (FoamZero.obj m x ⟶ FoamZero.obj m y)
    Nonempty (FoamZero.web u t hu ≅ FoamZero.web v (t - 1) hv ⊞ FoamZero.web v (t + 1) hv) := by
  have := hasBinaryBiproducts_of_finite_biproducts (FoamZero.obj m x ⟶ FoamZero.obj m y)
  obtain ⟨p, hp, q, hq, p', hp', q', hq', e₁, e₂, e₃, e₄, e₅⟩ := h
  have hp : p ∈ cellsDeg x u v (t - (t - 1)) := cellsDeg_of_eq hp (by omega)
  have hq : q ∈ cellsDeg x v u (t - 1 - t) := cellsDeg_of_eq hq (by omega)
  have hp' : p' ∈ cellsDeg x u v (t - (t + 1)) := cellsDeg_of_eq hp' (by omega)
  have hq' : q' ∈ cellsDeg x v u (t + 1 - t) := cellsDeg_of_eq hq' (by omega)
  let B : BinaryBicone (FoamZero.web v (t - 1) hv) (FoamZero.web v (t + 1) hv) :=
    { pt := FoamZero.web u t hu
      fst := webHom hp
      snd := webHom hp'
      inl := webHom hq
      inr := webHom hq'
      inl_fst := (webHom_comp_eq hq hp _ e₁).trans webHom_one
      inl_snd :=
        (webHom_comp_eq hq hp' (zero_mem _) (by rw [sub_zero]; exact e₃)).trans webHom_zero
      inr_fst :=
        (webHom_comp_eq hq' hp (zero_mem _) (by rw [sub_zero]; exact e₄)).trans webHom_zero
      inr_snd := (webHom_comp_eq hq' hp' _ e₂).trans webHom_one }
  refine ⟨biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal B ?_)⟩
  have hpq := cellsDeg_of_eq (mul_mem_cellsDeg hp hq) (show _ = t - t by omega)
  have hpq' := cellsDeg_of_eq (mul_mem_cellsDeg hp' hq') (show _ = t - t by omega)
  change webHom hp ≫ webHom hq + webHom hp' ≫ webHom hq' = 𝟙 _
  rw [webHom_comp_eq hp hq hpq (by rw [sub_self]; exact zero_mem _),
    webHom_comp_eq hp' hq' hpq' (by rw [sub_self]; exact zero_mem _), ← webHom_add, ← webHom_one]
  exact webHom_eq_iff.2 (foamIdeal_le_zeroIdeal e₅)

end FoamCat.Sl2

end
