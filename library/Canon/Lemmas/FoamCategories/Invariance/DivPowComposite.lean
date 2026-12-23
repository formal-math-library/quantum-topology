/-
Composites of products of divided powers, naturally in morphisms given by diagrams.
-/
import Canon.Lemmas.FoamCategories.Invariance.FarExchange
import Canon.Lemmas.KacMoody.DividedPowerClasses

/-!
# Composites of products of divided powers

In the completed categories of 1-morphisms of `KacMoody.U` the composite of two products of
divided powers with shifts is the product of the concatenated word with the sum of the shifts
(`FoamCat.divCompIso`).  Under this isomorphism a morphism of one factor given by a span of
diagrams between the idempotents, beside the identity of the other, is the span with the word of
the other factor written beside it, between the idempotents of the concatenated words
(`FoamCat.divEntry_compLeft`, `FoamCat.divEntry_compRight`).

## Main definitions

* `FoamCat.idemCompIso`, `FoamCat.divCompIso`, `FoamCat.divCompMap`.
-/

universe u v w w₁ v₁ u₁

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

/-- A morphism between two idempotents moved along equalities of objects. -/
theorem eqToHom_conj_sandwich {D : Type*} [Category D] {F F₁ H H₁ : D} {E : H ⟶ H} {E₁ : H₁ ⟶ H₁}
    {x m : H ⟶ H₁} {z : F ⟶ F₁} (h : F = H) (h₁ : F₁ = H₁) (hE : E ≫ E = E)
    (hE₁ : E₁ ≫ E₁ = E₁) (hm : m = eqToHom h.symm ≫ z ≫ eqToHom h₁) (hx : x = E ≫ m ≫ E₁) :
    eqToHom h ≫ (E ≫ x ≫ E₁) ≫ eqToHom h₁.symm =
      (eqToHom h ≫ E ≫ eqToHom h.symm) ≫ z ≫ eqToHom h₁ ≫ E₁ ≫ eqToHom h₁.symm := by
  subst h h₁ hm hx
  simp [reassoc_of% hE, hE₁]

section Graded

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b c : B} {f f₁ : a ⟶ b} {g g₁ : b ⟶ c} {fg fg₁ : a ⟶ c} {s t st s₁ t₁ st₁ : ℤ}
  {e : f ⟶ f} {e' : g ⟶ g} {ee : fg ⟶ fg} {e₁ : f₁ ⟶ f₁} {e₁' : g₁ ⟶ g₁} {ee₁ : fg₁ ⟶ fg₁}
  {he : e ≫ e = e} {hd : e ∈ Grading.deg f f 0} {he' : e' ≫ e' = e'}
  {hd' : e' ∈ Grading.deg g g 0} {hee2 : ee ≫ ee = ee} {hdeg2 : ee ∈ Grading.deg fg fg 0}
  {he₁ : e₁ ≫ e₁ = e₁} {hd₁ : e₁ ∈ Grading.deg f₁ f₁ 0} {he₁' : e₁' ≫ e₁' = e₁'}
  {hd₁' : e₁' ∈ Grading.deg g₁ g₁ 0} {hee2₁ : ee₁ ≫ ee₁ = ee₁}
  {hdeg2₁ : ee₁ ∈ Grading.deg fg₁ fg₁ 0}

/-- The composite of the images of two idempotents on shifted 1-morphisms is the image of their
product. -/
def idemCompIso (hfg : fg = f ≫ g) (hst : st = s + t)
    (hee : ee = eqToHom hfg ≫ hcomp₂B e e' ≫ eqToHom hfg.symm) :
    karComp (Shifted.idemObj f s e he hd) (Shifted.idemObj g t e' he' hd') ≅
      Shifted.idemObj fg st ee hee2 hdeg2 :=
  match fg, hfg, st, hst, ee, hee, hee2, hdeg2 with
  | _, rfl, _, rfl, ee, hee, hee2, hdeg2 =>
    (show karComp (Shifted.idemObj f s e he hd) (Shifted.idemObj g t e' he' hd') ≅
        Shifted.idemObj (f ≫ g) (s + t) ee hee2 hdeg2 from
      Eq.ndrec (motive := fun x => ∀ (h : x ≫ x = x) (h' : x ∈ Grading.deg (f ≫ g) (f ≫ g) 0),
          karComp (Shifted.idemObj f s e he hd) (Shifted.idemObj g t e' he' hd') ≅
            Shifted.idemObj (f ≫ g) (s + t) x h h')
        (fun _ _ => karOfIdemComp _ _ _ _ _ _)
        (show hcomp₂B e e' = ee from (hee.trans (by simp)).symm) hee2 hdeg2)

/-- The entry of a composite of two morphisms seen between the products. -/
theorem singleEntry_idemComp (hfg : fg = f ≫ g) (hst : st = s + t)
    (hee : ee = eqToHom hfg ≫ hcomp₂B e e' ≫ eqToHom hfg.symm)
    (hfg₁ : fg₁ = f₁ ≫ g₁) (hst₁ : st₁ = s₁ + t₁)
    (hee₁ : ee₁ = eqToHom hfg₁ ≫ hcomp₂B e₁ e₁' ≫ eqToHom hfg₁.symm)
    (φ : Shifted.idemObj f s e he hd ⟶ Shifted.idemObj f₁ s₁ e₁ he₁ hd₁)
    (ψ : Shifted.idemObj g t e' he' hd' ⟶ Shifted.idemObj g₁ t₁ e₁' he₁' hd₁') :
    singleEntry
        ((idemCompIso (hee2 := hee2) (hdeg2 := hdeg2) hfg hst hee).inv ≫ karCompMap φ ψ ≫
          (idemCompIso (hee2 := hee2₁) (hdeg2 := hdeg2₁) hfg₁ hst₁ hee₁).hom) =
      eqToHom hfg ≫
        (hcomp₂B e e' ≫ hcomp₂B (singleEntry φ) (singleEntry ψ) ≫ hcomp₂B e₁ e₁') ≫
        eqToHom hfg₁.symm := by
  subst hfg hst hfg₁ hst₁
  obtain rfl : ee = hcomp₂B e e' := by simpa using hee
  obtain rfl : ee₁ = hcomp₂B e₁ e₁' := by simpa using hee₁
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change (∑ z : PUnit × PUnit, _ ≫ ∑ w : PUnit × PUnit, _ : (_ : (Shifted.mk a : Shifted B) ⟶
    Shifted.mk c) ⟶ _).1 = _
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique]
  erw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique]
  rfl

end Graded

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)]
  {C : QuantumGroup.CartanDatum I} (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  {W W₁ V V₁ : List (ℤˣ × I × ℕ)} {lam mu nu : X}
  (hW : lam + QuantumGroup.Udot.wtDiv α W = mu) (hV : mu + QuantumGroup.Udot.wtDiv α V = nu)

omit [Fact (IsBubbleCompatible α h Q c)] in
include hW hV in
/-- The concatenated word leads from the first weight to the last. -/
theorem add_wtDiv_append : lam + QuantumGroup.Udot.wtDiv α (V ++ W) = nu := by
  rw [← hV, ← hW]
  simp only [QuantumGroup.Udot.wtDiv, List.map_append, List.sum_append]
  abel

/-- The composite of two products of divided powers is the product of the concatenated word. -/
def divCompIso (t t' : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    karComp (U.divPowObj k α h Q c C hα hQ0 hQ W lam mu hW t)
        (U.divPowObj k α h Q c C hα hQ0 hQ V mu nu hV t') ≅
      U.divPowObj k α h Q c C hα hQ0 hQ (V ++ W) lam nu (add_wtDiv_append hW hV) (t + t') :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  idemCompIso (he := U.divIdem_comp_self k α h Q c hQ0 W lam mu hW)
    (hd := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ W lam mu hW)
    (he' := U.divIdem_comp_self k α h Q c hQ0 V mu nu hV)
    (hd' := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ V mu nu hV)
    (hee2 := U.divIdem_comp_self k α h Q c hQ0 (V ++ W) lam nu (add_wtDiv_append hW hV))
    (hdeg2 := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ (V ++ W) lam nu (add_wtDiv_append hW hV))
    (divHom_append V W lam mu nu hW hV (add_wtDiv_append hW hV))
    (by rw [divShift_append]; ring)
    (divIdem_append V W lam mu nu hW hV (add_wtDiv_append hW hV))

variable {t t' t₁ t₁' : ℤ}

/-- Two morphisms side by side, seen between the products of the concatenated words. -/
def divCompMap {hW₁ : lam + QuantumGroup.Udot.wtDiv α W₁ = mu}
    {hV₁ : mu + QuantumGroup.Udot.wtDiv α V₁ = nu}
    (φ : U.divPowObj k α h Q c C hα hQ0 hQ W lam mu hW t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ W₁ lam mu hW₁ t₁)
    (ψ : U.divPowObj k α h Q c C hα hQ0 hQ V mu nu hV t' ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ V₁ mu nu hV₁ t₁') :
    U.divPowObj k α h Q c C hα hQ0 hQ (V ++ W) lam nu (add_wtDiv_append hW hV) (t + t') ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ (V₁ ++ W₁) lam nu (add_wtDiv_append hW₁ hV₁)
        (t₁ + t₁') :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  (divCompIso hα hQ0 hQ hW hV t t').inv ≫ karCompMap φ ψ ≫
    (divCompIso hα hQ0 hQ hW₁ hV₁ t₁ t₁').hom

variable {hα hQ0 hQ hW hV}

/-- The entry of a morphism beside an identity on the left. -/
theorem divEntry_compLeft {hW₁ : lam + QuantumGroup.Udot.wtDiv α W₁ = mu}
    (φ : U.divPowObj k α h Q c C hα hQ0 hQ W lam mu hW t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ W₁ lam mu hW₁ t₁)
    {M : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hM : M ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      (plainWord W) (plainWord W₁))
    (hM' : whisk k (plainWord V) [] M ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam (plainWord (V ++ W)) (plainWord (V ++ W₁)))
    (hφ : divEntry φ = KacMoody.divIdem W lam mu hW ≫
      cell (seqHom (relU α h Q c) W lam mu hW) (seqHom (relU α h Q c) W₁ lam mu hW₁) M hM ≫
        KacMoody.divIdem W₁ lam mu hW₁) :
    divEntry (divCompMap hα hQ0 hQ hW hV φ
        (𝟙 (U.divPowObj k α h Q c C hα hQ0 hQ V mu nu hV t'))) =
      KacMoody.divIdem (V ++ W) lam nu (add_wtDiv_append hW hV) ≫
        cell (seqHom (relU α h Q c) (V ++ W) lam nu (add_wtDiv_append hW hV))
          (seqHom (relU α h Q c) (V ++ W₁) lam nu (add_wtDiv_append hW₁ hV))
          (whisk k (plainWord V) [] M) hM' ≫
        KacMoody.divIdem (V ++ W₁) lam nu (add_wtDiv_append hW₁ hV) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  refine (singleEntry_idemComp _ _ _ _ _ _ _ _).trans ?_
  have hV2 : (KacMoody.divIdem V mu nu hV :
      seqHom (relU α h Q c) V mu nu hV ⟶ _) ≫
      KacMoody.divIdem V mu nu hV = KacMoody.divIdem V mu nu hV :=
    U.divIdem_comp_self k α h Q c hQ0 V mu nu hV
  have hm : hcomp₂B
      (cell (seqHom (relU α h Q c) W lam mu hW) (seqHom (relU α h Q c) W₁ lam mu hW₁) M hM)
      (𝟙 (seqHom (relU α h Q c) V mu nu hV)) =
      eqToHom (divHom_append V W lam mu nu hW hV (add_wtDiv_append hW hV)).symm ≫
        cell (seqHom (relU α h Q c) (V ++ W) lam nu (add_wtDiv_append hW hV))
          (seqHom (relU α h Q c) (V ++ W₁) lam nu (add_wtDiv_append hW₁ hV))
          (whisk k (plainWord V) [] M) hM' ≫
        eqToHom (divHom_append V W₁ lam mu nu hW₁ hV (add_wtDiv_append hW₁ hV)) := by
    rw [hcomp₂B, whiskerLeft_id, Category.comp_id]
    erw [cell_whiskerRight, eqToHom_eq_cell, eqToHom_eq_cell]
    exact cell_congr ((one_mul _).trans (mul_one _)).symm
  change eqToHom _ ≫ (hcomp₂B (KacMoody.divIdem W lam mu hW) (KacMoody.divIdem V mu nu hV) ≫
      hcomp₂B (divEntry φ) (KacMoody.divIdem V mu nu hV) ≫
      hcomp₂B (KacMoody.divIdem W₁ lam mu hW₁) (KacMoody.divIdem V mu nu hV)) ≫ eqToHom _ = _
  have hW2 : (KacMoody.divIdem W lam mu hW :
      seqHom (relU α h Q c) W lam mu hW ⟶ _) ≫
      KacMoody.divIdem W lam mu hW = KacMoody.divIdem W lam mu hW :=
    U.divIdem_comp_self k α h Q c hQ0 W lam mu hW
  have hW2' : (KacMoody.divIdem W₁ lam mu hW₁ :
      seqHom (relU α h Q c) W₁ lam mu hW₁ ⟶ _) ≫
      KacMoody.divIdem W₁ lam mu hW₁ = KacMoody.divIdem W₁ lam mu hW₁ :=
    U.divIdem_comp_self k α h Q c hQ0 W₁ lam mu hW₁
  have hmid : hcomp₂B (divEntry φ) (KacMoody.divIdem V mu nu hV) =
      hcomp₂B (KacMoody.divIdem W lam mu hW) (KacMoody.divIdem V mu nu hV) ≫
        hcomp₂B
          (cell (seqHom (relU α h Q c) W lam mu hW) (seqHom (relU α h Q c) W₁ lam mu hW₁) M hM)
          (𝟙 (seqHom (relU α h Q c) V mu nu hV)) ≫
        hcomp₂B (KacMoody.divIdem W₁ lam mu hW₁) (KacMoody.divIdem V mu nu hV) := by
    rw [← hcomp₂_comp, ← hcomp₂_comp, hφ, Category.id_comp, hV2]
    rfl
  refine (eqToHom_conj_sandwich _ _ ?_ ?_ hm hmid).trans ?_
  · rw [← hcomp₂_comp, hW2, hV2]
  · rw [← hcomp₂_comp, hW2', hV2]
  · exact congrArg₂ (· ≫ ·) (divIdem_append V W lam mu nu hW hV _).symm
      (congrArg (_ ≫ ·) (divIdem_append V W₁ lam mu nu hW₁ hV _).symm)

/-- The entry of a morphism beside an identity on the right. -/
theorem divEntry_compRight {hV₁ : mu + QuantumGroup.Udot.wtDiv α V₁ = nu}
    (ψ : U.divPowObj k α h Q c C hα hQ0 hQ V mu nu hV t' ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ V₁ mu nu hV₁ t₁')
    {N : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hN : N ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) mu
      (plainWord V) (plainWord V₁))
    (hN' : whisk k [] (plainWord W) N ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam (plainWord (V ++ W)) (plainWord (V₁ ++ W)))
    (hψ : divEntry ψ = KacMoody.divIdem V mu nu hV ≫
      cell (seqHom (relU α h Q c) V mu nu hV) (seqHom (relU α h Q c) V₁ mu nu hV₁) N hN ≫
        KacMoody.divIdem V₁ mu nu hV₁) :
    divEntry (divCompMap hα hQ0 hQ hW hV
        (𝟙 (U.divPowObj k α h Q c C hα hQ0 hQ W lam mu hW t)) ψ) =
      KacMoody.divIdem (V ++ W) lam nu (add_wtDiv_append hW hV) ≫
        cell (seqHom (relU α h Q c) (V ++ W) lam nu (add_wtDiv_append hW hV))
          (seqHom (relU α h Q c) (V₁ ++ W) lam nu (add_wtDiv_append hW hV₁))
          (whisk k [] (plainWord W) N) hN' ≫
        KacMoody.divIdem (V₁ ++ W) lam nu (add_wtDiv_append hW hV₁) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  refine (singleEntry_idemComp _ _ _ _ _ _ _ _).trans ?_
  have hW2 : (KacMoody.divIdem W lam mu hW :
      seqHom (relU α h Q c) W lam mu hW ⟶ _) ≫
      KacMoody.divIdem W lam mu hW = KacMoody.divIdem W lam mu hW :=
    U.divIdem_comp_self k α h Q c hQ0 W lam mu hW
  have hm : hcomp₂B (𝟙 (seqHom (relU α h Q c) W lam mu hW))
      (cell (seqHom (relU α h Q c) V mu nu hV) (seqHom (relU α h Q c) V₁ mu nu hV₁) N hN) =
      eqToHom (divHom_append V W lam mu nu hW hV (add_wtDiv_append hW hV)).symm ≫
        cell (seqHom (relU α h Q c) (V ++ W) lam nu (add_wtDiv_append hW hV))
          (seqHom (relU α h Q c) (V₁ ++ W) lam nu (add_wtDiv_append hW hV₁))
          (whisk k [] (plainWord W) N) hN' ≫
        eqToHom (divHom_append V₁ W lam mu nu hW hV₁ (add_wtDiv_append hW hV₁)) := by
    rw [hcomp₂B, id_whiskerRight, Category.id_comp]
    erw [whiskerLeft_cell, eqToHom_eq_cell, eqToHom_eq_cell]
    exact cell_congr ((one_mul _).trans (mul_one _)).symm
  change eqToHom _ ≫ (hcomp₂B (KacMoody.divIdem W lam mu hW) (KacMoody.divIdem V mu nu hV) ≫
      hcomp₂B (KacMoody.divIdem W lam mu hW) (divEntry ψ) ≫
      hcomp₂B (KacMoody.divIdem W lam mu hW) (KacMoody.divIdem V₁ mu nu hV₁)) ≫ eqToHom _ = _
  have hV2 : (KacMoody.divIdem V mu nu hV :
      seqHom (relU α h Q c) V mu nu hV ⟶ _) ≫
      KacMoody.divIdem V mu nu hV = KacMoody.divIdem V mu nu hV :=
    U.divIdem_comp_self k α h Q c hQ0 V mu nu hV
  have hV2' : (KacMoody.divIdem V₁ mu nu hV₁ :
      seqHom (relU α h Q c) V₁ mu nu hV₁ ⟶ _) ≫
      KacMoody.divIdem V₁ mu nu hV₁ = KacMoody.divIdem V₁ mu nu hV₁ :=
    U.divIdem_comp_self k α h Q c hQ0 V₁ mu nu hV₁
  have hmid : hcomp₂B (KacMoody.divIdem W lam mu hW) (divEntry ψ) =
      hcomp₂B (KacMoody.divIdem W lam mu hW) (KacMoody.divIdem V mu nu hV) ≫
        hcomp₂B (𝟙 (seqHom (relU α h Q c) W lam mu hW))
          (cell (seqHom (relU α h Q c) V mu nu hV) (seqHom (relU α h Q c) V₁ mu nu hV₁) N hN) ≫
        hcomp₂B (KacMoody.divIdem W lam mu hW) (KacMoody.divIdem V₁ mu nu hV₁) := by
    rw [← hcomp₂_comp, ← hcomp₂_comp, hψ, Category.id_comp, hW2]
    rfl
  refine (eqToHom_conj_sandwich _ _ ?_ ?_ hm hmid).trans ?_
  · rw [← hcomp₂_comp, hW2, hV2]
  · rw [← hcomp₂_comp, hW2, hV2']
  · exact congrArg₂ (· ≫ ·) (divIdem_append V W lam mu nu hW hV _).symm
      (congrArg (_ ≫ ·) (divIdem_append V₁ W lam mu nu hW hV₁ _).symm)

end FoamCat

end
