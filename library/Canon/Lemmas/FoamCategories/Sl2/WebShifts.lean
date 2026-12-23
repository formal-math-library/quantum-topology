/-
Isomorphic ladders have the same shift.
-/
import Canon.Lemmas.FoamCategories.Sl2.InvertibleLadders
import Canon.Lemmas.FoamCategories.Sl2.SaddleNonzero
import Canon.Lemmas.FoamCategories.Sl2.TrivialDegrees

/-!
# The shifts of isomorphic ladders

If the endomorphisms of negative degree of a ladder vanish and its identity does not vanish with
the parameter, isomorphic shifts of the ladder in `Foam m` are equal.

* `FoamCat.Sl2.shift_eq_of_web_iso`: the criterion.
* `FoamCat.Sl2.shift_eq_of_web_iso_nil`, `FoamCat.Sl2.shift_eq_of_web_iso_double`: the empty
  ladder, and a rung labelled `2` over `2`, `0`.
-/

open CategoryTheory Bicategory Limits PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

open SaddleNonzero

variable {m : ℕ} {x y : Option (Labels m)} {u : List (Rung m)} {s t : ℤ}
  {h : wordAct Rung.act u x = y}

/-- The ladder `u` shifted by `t` as a formal sum with one term. -/
abbrev oneLadder (h : wordAct Rung.act u x = y) (t : ℤ) :
    Mat_ ((Shifted.mk (PresentedBicategory.mk x) : Shifted (FoamDiagrams m)) ⟶
      Shifted.mk (PresentedBicategory.mk y)) :=
  (Mat_.embedding _).obj
    (Shifted.shift (homMk u h : (PresentedBicategory.mk x : FoamDiagrams m) ⟶ .mk y) t)

/-- **Isomorphic shifts of a ladder are equal**, if its foams of negative degree vanish. -/
theorem shift_eq_of_web_iso (hneg : ∀ n < 0, ∀ c ∈ cellsDeg x u u n, c ∈ foamIdeal x u u)
    (hne : (1 : Cell m) ∉ zeroIdeal x u u) (e : oneLadder h s ≅ oneLadder h t) : s = t := by
  let f : (PresentedBicategory.mk x : FoamDiagrams m) ⟶ .mk y := homMk u h
  let Embed := Mat_.embedding ((Shifted.mk (PresentedBicategory.mk x) : Shifted (FoamDiagrams m)) ⟶
    Shifted.mk (PresentedBicategory.mk y))
  have key : ∀ {s' t' : ℤ}, s' < t' → ∀ η : Shifted.shift f s' ⟶ Shifted.shift f t', η = 0 := by
    intro s' t' hlt η
    obtain ⟨c, hc, hdeg, e'⟩ := (mem_grading_deg_iff Gen.degree
      (fun x u v ρ h _ => relations_homogeneous x u v ρ h)).1 η.2
    refine Subtype.ext (e'.symm.trans ?_)
    exact (cell_eq_zero_iff (R := relations) (f := f) (g := f) (hm := hc)).2
      (hneg (s' - t') (by omega) c ⟨hc, hdeg⟩)
  let e₀ : Shifted.shift f s ≅ Shifted.shift f t := Embed.preimageIso e
  have hid : 𝟙 (Shifted.shift f s) ≠ 0 := fun hz => hne <| foamIdeal_le_zeroIdeal <|
    (cell_eq_zero_iff (R := relations) (f := f) (g := f) (hm := one_mem_cells x u)).1
      (congrArg Subtype.val hz)
  rcases lt_trichotomy s t with hlt | rfl | hlt
  · exact absurd (by rw [← e₀.hom_inv_id, key hlt e₀.hom, zero_comp]) hid
  · rfl
  · exact absurd (by rw [← e₀.hom_inv_id, key hlt e₀.inv, comp_zero]) hid

/-- Isomorphic shifts of the empty ladder are equal. -/
theorem shift_eq_of_web_iso_nil (hne : (1 : Cell m) ∉ zeroIdeal x [] [])
    (e : oneLadder (u := ([] : List (Rung m))) (rfl : wordAct Rung.act [] x = x) s ≅
      oneLadder (u := ([] : List (Rung m))) rfl t) : s = t :=
  shift_eq_of_web_iso (fun _ hn _ hc => mem_foamIdeal_of_degree_neg hn hc.1 hc.2) hne e

/-- Isomorphic shifts of the rung labelled `2` over `2`, `0` are equal. -/
theorem shift_eq_of_web_iso_double {y : Option (Labels 2)}
    {h : wordAct Rung.act [Rung.double lower] (some twoZero) = y}
    (e : oneLadder h s ≅ oneLadder h t) : s = t := by
  refine shift_eq_of_web_iso (fun n hn c hc => ?_) one_notMem_double e
  obtain ⟨α, hα, β, hβ, hαβ, -⟩ :=
    ladderIso_cancelThick (ℓ := twoZero) (a := lower.reverse) rfl rfl
  simp only [Step.reverse_reverse] at hα hβ hαβ
  have hw : whisk ℤ [Rung.double lower.reverse] [] c ∈ cellsDeg (some twoZero)
      [Rung.double lower.reverse, .double lower] [Rung.double lower.reverse, .double lower] n :=
    ⟨whisk_left_mem_cells [Rung.double lower.reverse] hc.1,
      whisk_mem_homogeneousPart [Rung.double lower.reverse] [] hc.2⟩
  have hconj := mul_mem_cellsDeg (mul_mem_cellsDeg hβ hw) hα
  have hz := mem_foamIdeal_of_degree_neg hn hconj.1 (by simpa using hconj.2)
  have hwz : whisk ℤ [Rung.double lower.reverse] [] c ∈ foamIdeal (some twoZero)
      [Rung.double lower.reverse, .double lower] [Rung.double lower.reverse, .double lower] := by
    have e₁ := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hα.1 hz) hβ.1
    have e₂ := mul_mem_ideal_of_mem_cells hαβ hw.1
    have e₃ := mul_mem_ideal_of_mem_cells' (mul_mem_cells (mul_mem_cells hα.1 hβ.1) hw.1) hαβ
    rw [show whisk ℤ [Rung.double lower.reverse] [] c =
      α * (β * whisk ℤ [Rung.double lower.reverse] [] c * α) * β -
        α * β * whisk ℤ [Rung.double lower.reverse] [] c * (α * β - 1) -
          (α * β - 1) * whisk ℤ [Rung.double lower.reverse] [] c by noncomm_ring]
    exact sub_mem (sub_mem e₁ e₃) e₂
  have hy : wordAct Rung.act [Rung.double lower] (some twoZero) = some ![0, 2] := by decide
  obtain rfl : y = some ![0, 2] := h.symm.trans hy
  have hp : InversePair (some twoZero) (some ![0, 2]) [Rung.double lower]
      [Rung.double lower.reverse] :=
    ⟨hy, by decide,
      by simpa using ladderIso_cancelThick (ℓ := twoZero) (a := lower.reverse) rfl rfl,
      ladderIso_cancelThick (ℓ := ![0, 2]) (a := lower) rfl rfl⟩
  refine InversePair.mem_foamIdeal_of_whisk_left (Q := [Rung.double lower.reverse])
    (Q' := [Rung.double lower]) hp.symm h hc.1 hwz

end FoamCat.Sl2

end
