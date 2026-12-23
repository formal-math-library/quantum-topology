/-
The ring of a band sum closed, at other shifts.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidCapGen
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidShares

/-!
# The ring of a band sum closed, at other shifts

The ways back are ways at the new shifts between the same isomorphisms of the three stages at the
cut, so the ring of a band sum closed at the slid component is one at the new shifts too.

## Main results

* `FoamCat.TangleMarking.IsBandSite.IsBandSumRingDeath.exists_reshift`: **the ring of a band sum
  closed, at other shifts**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.TangleMarking.IsBandSite

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M : TangleMarking T} {m m' : Fin r → ℕ} {i c : Fin r} {a a₁ P₀ w j N : ℕ}
  (h : M.IsBandSite m i a P₀) (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w)
  (hc : M.point c = ((M.point i).1, M.besidePlace i P₀)) (h₁ : M.IsBandSite m' i a₁ P₀)
  (hw₁ : (M.siteLevel m' i)[M.besidePlace i P₀]? = some (w + 2))
  {q q' p p' : ℕ → ℤ} {g g' : ℤ}
  (hq : ∀ l < (M.point i).1, p l = q l) (hq' : ∀ l, (M.point i).1 < l → p' l = q' l)
  (hd : q (M.point i).1 + g + q' (M.point i).1 = p (M.point i).1 + g' + p' (M.point i).1)

include hw hc h₁ hw₁ hq hq' hd

/-- **The ring of a band sum closed, at other shifts**: through isomorphisms of the three stages at
the cut of its bands it is one at the new shifts, up to a unit. -/
theorem IsBandSumRingDeath.exists_reshift
    {F : h₁.bandArrow hw₁ k q q' (N + 2) (w + 2) g ⟶ h.bandArrow hw k q q' N w g}
    (hF : h.IsBandSumRingDeath k hw h₁ hw₁ (c := c) q q' j N F)
    {Φ₁ : h₁.bandArrow hw₁ k q q' (N + 2) (w + 2) g ⟶
      h₁.bandArrow hw₁ k p p' (N + 2) (w + 2) g'}
    (hΦ₁ : IsWindowIso (2 * (M.point i).1) 3 3 Φ₁)
    {Φ : h.bandArrow hw k q q' N w g ⟶ h.bandArrow hw k p p' N w g'}
    (hΦ : IsWindowIso (2 * (M.point i).1) 3 3 Φ) :
    ∃ F' : h₁.bandArrow hw₁ k p p' (N + 2) (w + 2) g' ⟶ h.bandArrow hw k p p' N w g',
      h.IsBandSumRingDeath k hw h₁ hw₁ (c := c) p p' j N F' ∧
        EqUpToUnit k (F ≫ Φ) (Φ₁ ≫ F') := by
  obtain ⟨hJ, h', hW, hμ, hβ, hBp, e, e', E, θ, B, hE, hθ, hB, rfl⟩ := hF
  have hlev : (M.point c).1 = (M.point i).1 := by rw [hc]
  rw [hlev] at hB hθ
  -- the ways back
  obtain ⟨S, S₁, hS, hS₁, eJ⟩ := IsWayChain.exists_reshift hJ (fun l hl => hq l (hlev ▸ hl))
    (fun l hl => hq' l (hlev ▸ hl)) (g := g + 1) (g' := g' + 1) (by rw [hlev]; omega)
    (hJ.isCapsCups_ringWord_levelBand hμ) le_rfl (hJ.isWayChain_wayFamily k q q' _ _ hμ)
    (hJ.isWayChain_wayFamily k p p' _ _ hμ)
  obtain ⟨R, R₁, hR, hR₁, eI⟩ := IsWayChain.exists_reshift h' hq hq' (g := g + 1) (g' := g' + 1)
    (by omega) (h'.isCapsCups_slidContinued hβ) le_rfl (h'.isWayChain_wayFamily k q q' _ _ hβ)
    (h'.isWayChain_wayFamily k p p' _ _ hβ)
  rw [hlev] at hS hS₁
  have eJ' := ((eJ.comp_right (inv (hJ.wayFamily k p p' (g' + 1) _ hμ))).comp_left
    (inv (hJ.wayFamily k q q' (g + 1) _ hμ))).symm
  have eI' := ((eI.comp_right (inv (h'.wayFamily k p p' (g' + 1) _ hβ))).comp_left
    (inv (h'.wayFamily k q q' (g + 1) _ hβ))).symm
  simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id, Category.comp_id]
    at eJ' eI'
  -- the bands at the new shifts
  have t : ∀ s s' x, M.siteTower (Function.update m i N) c P₀ s s' x (M.levelBand i P₀ N w w) =
      M.siteTower (Function.update m i N) i P₀ s s' x (M.levelBand i P₀ N w w) :=
    fun s s' x => (siteTower_beside hc _ x _).1
  have t' : ∀ s s' x, M.siteTower (Function.update (Function.update m' i N) i
      (Function.update m' i N i + 2)) i P₀ s s' x (M.levelBand i P₀ (N + 2) (w + 2) (w + 2)) =
      M.siteTower (Function.update m' i (N + 2)) i P₀ s s' x
        (M.levelBand i P₀ (N + 2) (w + 2) (w + 2)) :=
    fun s s' x => by rw [Function.update_idem, Function.update_self]
  have e₂ : h₁.bandArrow hw₁ k p p' (N + 2) (w + 2) g' =
      h'.update.siteArrow k p p' g' hBp := towerArrow_congr (t' p p' g').symm _ _
  have e₂' : hJ.siteArrow k p p' g' hW = h.bandArrow hw k p p' N w g' :=
    towerArrow_congr (t p p' g') _ _
  have hΦe := hΦ.conj_eqToHom (t q q' g) (t p p' g').symm (hJ.towerAfter_siteTower q q' g hW)
    (hJ.towerAfter_siteTower p p' g' hW)
  have hΦe₁ := hΦ₁.conj_eqToHom (t' q q' g) (t' p p' g').symm
    (h'.update.towerAfter_siteTower q q' g hBp) (h'.update.towerAfter_siteTower p p' g' hBp)
  have := hΦe₁.isIso
  have := hS.isIso
  have := hR.isIso
  refine ⟨eqToHom e₂ ≫ ((inv (eqToHom e.symm ≫ Φ₁ ≫ eqToHom e₂) ≫ E ≫ R₁) ≫
      inv (h'.wayFamily k p p' (g' + 1) _ hβ) ≫ (inv R ≫ θ ≫ S₁) ≫
      inv (hJ.wayFamily k p p' (g' + 1) _ hμ) ≫
      (inv S ≫ B ≫ eqToHom e' ≫ Φ ≫ eqToHom e₂'.symm)) ≫
      eqToHom e₂', ⟨hJ, h', hW, hμ, hβ, hBp, e₂, e₂', _, _, _, ?_, ?_, ?_, rfl⟩, ?_⟩
  · exact (((IsNonzeroLift.of_isStageMove hE).comp_iso hR₁).iso_comp hΦe₁.inv).isStageMove
  · rw [hlev]
    exact (((IsNonzeroLift.of_isStageMove hθ).comp_iso hS₁).iso_comp hR.inv).isStageMove
  · rw [hlev]
    exact (((IsNonzeroLift.of_isStageMove hB).comp_iso hΦe).iso_comp hS.inv).isStageMove
  · have s₁ := (eJ'.comp_right (inv S ≫ B ≫ eqToHom e' ≫ Φ)).comp_left
      (eqToHom e ≫ E ≫ inv (h'.wayFamily k q q' (g + 1) _ hβ) ≫ θ)
    have s₂ := (eI'.comp_right (inv R ≫ θ ≫ S₁ ≫ inv (hJ.wayFamily k p p' (g' + 1) _ hμ) ≫
      inv S ≫ B ≫ eqToHom e' ≫ Φ)).comp_left (eqToHom e ≫ E)
    simp only [Category.assoc, IsIso.hom_inv_id_assoc] at s₁ s₂ ⊢
    refine (s₁.trans s₂).trans (EqUpToUnit.of_eq ?_)
    have := hΦ₁.isIso
    simp

end FoamCat.TangleMarking.IsBandSite

end
