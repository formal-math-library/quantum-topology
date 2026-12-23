/-
The complexes of opposite crossings cancel.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.OppositeTwoTerms
import Canon.Lemmas.FoamCategories.Sl2.MoveIsos
import Canon.Lemmas.FoamCategories.Sl2.RickardCrossing
import Canon.Lemmas.FoamCategories.Sl2.WebDecompositions

/-!
# Opposite crossings cancel

Between two uprights labelled `1` the complex of a crossing followed by that of the opposite
crossing is homotopy equivalent to the identity web, by the two zigzags, the bubble in a sheet
labelled `2` and the neck-cutting relation of a digon, as for the second Reidemeister move.

* `FurtherTheory.SkewHowe.nonempty_crossingComplex_inverse`: `T_i` followed by `T_i⁻¹`.
-/

open CategoryTheory Limits Bicategory PresentedBicategory HomologicalComplex
open FoamCat FoamCat.Sl2

noncomputable section

namespace FurtherTheory.SkewHowe

/-- Whiskering a conjugate on the right. -/
theorem conj_whiskerRight {B : Type*} [Bicategory B] {a b c : B} {A A' C C' : a ⟶ b}
    {Z Z' : b ⟶ c} (eA : A ≅ A') (eC : C ≅ C') (eZ : Z ≅ Z') (φ : A' ⟶ C') :
    (eA.hom ≫ φ ≫ eC.inv) ▷ Z = (whiskerRightIso eA Z ≪≫ whiskerLeftIso A' eZ).hom ≫
      φ ▷ Z' ≫ (whiskerRightIso eC Z ≪≫ whiskerLeftIso C' eZ).inv := by
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, comp_whiskerRight, Category.assoc]
  rw [← whisker_exchange_assoc φ eZ.inv, whiskerLeft_hom_inv_assoc]

/-- Whiskering a conjugate on the left. -/
theorem conj_whiskerLeft {B : Type*} [Bicategory B] {a b c : B} {A A' : a ⟶ b}
    {Z Z' W W' : b ⟶ c} (eA : A ≅ A') (eZ : Z ≅ Z') (eW : W ≅ W') (ψ : Z' ⟶ W') :
    A ◁ (eZ.hom ≫ ψ ≫ eW.inv) = (whiskerRightIso eA Z ≪≫ whiskerLeftIso A' eZ).hom ≫
      A' ◁ ψ ≫ (whiskerRightIso eA W ≪≫ whiskerLeftIso A' eW).inv := by
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc eA.hom eZ.hom, ← whisker_exchange_assoc eA.hom ψ,
    ← whisker_exchange_assoc eA.hom eW.inv, hom_inv_whiskerRight, Category.comp_id]

variable {m : ℕ} (i : Fin (m - 1)) {ℓ : Labels m}

/-- The differential of a complex with two terms, read through an isomorphism. -/
theorem exists_double_d {V : Type*} [Category V] [HasZeroMorphisms V] [HasZeroObject V] {A B : V}
    {φ φ' : A ⟶ B} {j j' : ℤ} {h : (ComplexShape.up ℤ).Rel j j'} (hne : j ≠ j')
    {C : CochainComplex V ℤ} (hC : C = double φ h) (hφ : φ = φ') :
    ∃ (e₀ : C.X j ≅ A) (e₁ : C.X j' ≅ B), C.d j j' = e₀.hom ≫ φ' ≫ e₁.inv := by
  subst hC hφ
  exact ⟨doubleXIso₀ φ h, doubleXIso₁ φ h hne, double_d φ h hne⟩

/-- The complexes of crossings are bounded. -/
theorem isBounded_crossingComplex (a : Step m) (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    (crossingComplex a hl hr).IsBounded :=
  (Set.finite_Icc (-1 : ℤ) 1).subset fun p hp => by
    by_contra h
    simp only [Set.mem_Icc] at h
    refine hp ?_
    unfold crossingComplex
    split_ifs
    · exact isZero_double_X _ _ p (by omega) (by omega)
    · exact isZero_double_X _ _ p (by omega) (by omega)

/-- The labels between the two rungs of the `I`-shaped web. -/
theorem exists_middle (hl : ℓ (Step.left ((1, i) : Step m)) = 1)
    (hr : ℓ (Step.right ((1, i) : Step m)) = 1) :
    ∃ ν : Labels m, wordAct Rung.act [Rung.single (downStep i).reverse] (some ℓ) = some ν ∧
      ν (downStep i).reverse.source = 0 ∧ ν (downStep i).reverse.target = 2 ∧
      ν (downStep i).reverse.right = 0 := by
  set a : Step m := (downStep i).reverse
  have ha : a = ((1, i) : Step m) := by simp [a, Step.reverse]
  rw [ha]
  have hne : Step.left ((1, i) : Step m) ≠ Step.right ((1, i) : Step m) := by
    simp [Step.left, Step.right, Fin.ext_iff]
  refine ⟨Function.update (Function.update ℓ (Step.right ((1, i) : Step m)) 0)
    (Step.left ((1, i) : Step m)) 2, ?_, ?_, ?_, ?_⟩
  · simp [wordAct_cons, wordAct_nil, Rung.act, Rung.label, Rung.step, Step.source, Step.target,
      hl, hr]
  · simp [Step.source, hne.symm]
  · simp [Step.target]
  · simp [hne.symm]

/-- The word of two rungs is the `I`-shaped word of both crossings. -/
theorem iWord_eq (e : ℤˣ) :
    iWord ((e, i) : Step m) = [Rung.single (downStep i), .single (downStep i).reverse] :=
  rfl

variable {ν : Labels m} {a : Step m}

/-- The circle on a sheet labelled `2`, with the rungs of `a` outside it, cancels. -/
theorem digon_relations (hs : ν a.source = 0) (ht : ν a.target = 2) (hr : ν a.right = 0)
    (ha : a.1 = 1) :
    ∃ X Y : Cell m, X ∈ cellsDeg (some ν) [] [.single a, .single a.reverse] 1 ∧
      Y ∈ cellsDeg (some ν) [.single a, .single a.reverse] [] 1 ∧
      foamCell (some ν) [] (.create a) [] * foamCell (some ν) [] (.annihilate a) [] ∈
        foamIdeal (some ν) [] [] ∧
      foamCell (some ν) [] (.annihilate a) [] * X + Y * foamCell (some ν) [] (.create a) [] - 1 ∈
        foamIdeal (some ν) [.single a, .single a.reverse] [.single a, .single a.reverse] := by
  have hd : 1 - ((ν a.target : ℤ) - ν a.source) = -1 := by rw [hs, ht]; rfl
  have hA := annihilate_mem_cellsDeg (a := a) (ℓ := ν) hd
  have hC := create_mem_cellsDeg (a := a) (ℓ := ν) hd
  have hD : foamCell (some ν) [.single a] (.rungDot a.reverse) [] ∈ cellsDeg (some ν)
      [.single a, .single a.reverse] [.single a, .single a.reverse] 2 :=
    foamCell_mem_cellsDeg rfl rfl fun _ _ => rfl
  have hE : foamCell (some ν) [] (.rungDot a) [.single a.reverse] ∈ cellsDeg (some ν)
      [.single a, .single a.reverse] [.single a, .single a.reverse] 2 :=
    foamCell_mem_cellsDeg rfl rfl fun _ _ => rfl
  refine ⟨_, _, cellsDeg_of_eq (mul_mem_cellsDeg hC hD) (by norm_num),
    cellsDeg_of_eq (mul_mem_cellsDeg hE hA) (by norm_num),
    mem_foamIdeal (Or.inr (Or.inl (LocalRelation.bubble_two a ν rfl hs ht)))
      (mul_mem_cells hC.1 hA.1), ?_⟩
  have h := mem_foamIdeal (x := some ν) (Or.inr (Or.inl (LocalRelation.neck a ν rfl hs ht)))
    (sub_mem (add_mem (mul_mem_cells (mul_mem_cells hA.1 hC.1) hD.1)
      (mul_mem_cells (mul_mem_cells hE.1 hA.1) hC.1))
      (Submodule.smul_mem _ (digonSign a ν) (one_mem_cells _ _)))
  have hsign : digonSign a ν = 1 := by simp [digonSign, ha, hr]
  rw [hsign, one_smul] at h
  rw [← mul_assoc]
  exact h

/-- A zigzag with rungs above. -/
theorem zigzag_above (a : Step m) (x : Option (Labels m)) (u : List (Rung m)) :
    foamCell x (u ++ [.single a]) (.create a.reverse) [] *
        foamCell x u (.annihilate a) [.single a] - 1 ∈
      foamIdeal x (u ++ [.single a] ++ []) (u ++ [.single a] ++ []) := by
  have h := whisk_mem_ideal u [] (mem_of_isotopy (IsotopyRelation.zigzag_right (x := x) a ·)
    (sub_mem (mul_mem_cells (foamCell_mem_of_eq (t := [.single a, .single a.reverse, .single a])
      rfl (by simp [Piece.cod, Step.reverse_reverse]))
        (foamCell_mem_of_eq (by simp [Piece.dom]) rfl))
      (one_mem_cells _ _)))
  rw [map_sub, map_mul, map_one] at h
  have e₁ := whisk_foamCell (x := x) u [] [.single a] (.create a.reverse) []
  have e₂ := whisk_foamCell (x := x) u [] [] (.annihilate a) [.single a]
  simp only [wordAct_nil, List.append_nil] at e₁ e₂
  rw [e₁, e₂] at h
  exact h

/-- A zigzag with rungs below. -/
theorem zigzag_below (a : Step m) {x : Option (Labels m)} (v : List (Rung m)) :
    foamCell x [.single a] (.create a.reverse) v * foamCell x [] (.annihilate a) (.single a :: v) -
        1 ∈ foamIdeal x ([] ++ [.single a] ++ v) ([] ++ [.single a] ++ v) := by
  have h := whisk_mem_ideal [] v (mem_of_isotopy
    (IsotopyRelation.zigzag_right (x := wordAct Rung.act v x) a ·)
    (sub_mem (mul_mem_cells (foamCell_mem_of_eq (t := [.single a, .single a.reverse, .single a])
      rfl (by simp [Piece.cod, Step.reverse_reverse]))
        (foamCell_mem_of_eq (by simp [Piece.dom]) rfl))
      (one_mem_cells _ _)))
  rw [map_sub, map_mul, map_one, whisk_foamCell, whisk_foamCell] at h
  exact h

/-- The degree of creating the rungs between two uprights labelled `1`. -/
theorem create_above_mem (x : Option (Labels m)) (u : List (Rung m)) (a : Step m)
    (hgap : ∀ μ, x = some μ → a.gap μ = 0) :
    foamCell x u (.create a) [] ∈ cellsDeg x u (u ++ [.single a, .single a.reverse]) 1 :=
  foamCell_mem_cellsDeg (by simp [Piece.dom]) (by simp [Piece.cod]) fun μ hμ => by
    simp [Piece.degree, hgap μ hμ]

/-- The degree of annihilating the rungs between two uprights labelled `1`. -/
theorem annihilate_below_mem (x : Option (Labels m)) (v : List (Rung m)) (a : Step m)
    (hgap : ∀ μ, wordAct Rung.act v x = some μ → a.gap μ = 0) :
    foamCell x [] (.annihilate a) v ∈ cellsDeg x ([.single a, .single a.reverse] ++ v) v 1 :=
  foamCell_mem_cellsDeg (by simp [Piece.dom]) (by simp [Piece.cod]) fun μ hμ => by
    simp [Piece.degree, hgap μ hμ]

/-- Writing rungs around what vanishes. -/
theorem whisk_mem_foamIdeal (p q : List (Rung m)) {x y : Option (Labels m)}
    (hq : wordAct Rung.act q x = y) {u v : List (Rung m)} {c : Cell m}
    (hc : c ∈ foamIdeal y u v) :
    whisk ℤ p q c ∈ foamIdeal x (p ++ u ++ q) (p ++ v ++ q) := by
  subst hq
  exact PresentedBicategory.whisk_mem_ideal p q hc

/-- Writing rungs around combinations of a degree. -/
theorem whisk_mem_cellsDeg' (p q : List (Rung m)) {x y : Option (Labels m)}
    (hq : wordAct Rung.act q x = y) {u v : List (Rung m)} {c : Cell m} {d : ℤ}
    (hc : c ∈ cellsDeg y u v d) :
    whisk ℤ p q c ∈ cellsDeg x (p ++ u ++ q) (p ++ v ++ q) d := by
  subst hq
  exact whisk_mem_cellsDeg p q hc

/-- **The foams of the second Reidemeister move**, for a step `b` between two uprights
labelled `1` whose opposite leaves the upright empty. -/
theorem exists_cancelling_foams_aux {b : Step m} (hgap : b.gap ℓ = 0)
    (hν : wordAct Rung.act [Rung.single b.reverse] (some ℓ) = some ν)
    (hI : wordAct Rung.act [Rung.single b, .single b.reverse] (some ℓ) = some ℓ)
    (hs : ν b.reverse.source = 0) (ht : ν b.reverse.target = 2) (hr : ν b.reverse.right = 0)
    (hb : b.reverse.1 = 1) :
    ∃ r s X Y : Cell m,
      foamCell (some ℓ) [.single b, .single b.reverse] (.create b) [] ∈ cellsDeg (some ℓ)
        [.single b, .single b.reverse]
        ([.single b, .single b.reverse] ++ [.single b, .single b.reverse]) 1 ∧
      foamCell (some ℓ) [] (.annihilate b) [.single b, .single b.reverse] ∈ cellsDeg (some ℓ)
        ([.single b, .single b.reverse] ++ [.single b, .single b.reverse])
        [.single b, .single b.reverse] 1 ∧
      r ∈ cellsDeg (some ℓ) ([.single b, .single b.reverse] ++ [.single b, .single b.reverse])
        [.single b, .single b.reverse] (-1) ∧
      s ∈ cellsDeg (some ℓ) [.single b, .single b.reverse]
        ([.single b, .single b.reverse] ++ [.single b, .single b.reverse]) (-1) ∧
      X ∈ cellsDeg (some ℓ) [.single b, .single b.reverse]
        ([.single b, .single b.reverse] ++ [.single b, .single b.reverse]) 1 ∧
      Y ∈ cellsDeg (some ℓ) ([.single b, .single b.reverse] ++ [.single b, .single b.reverse])
        [.single b, .single b.reverse] 1 ∧
      foamCell (some ℓ) [.single b, .single b.reverse] (.create b) [] * r - 1 ∈
        foamIdeal (some ℓ) [.single b, .single b.reverse] [.single b, .single b.reverse] ∧
      s * foamCell (some ℓ) [] (.annihilate b) [.single b, .single b.reverse] - 1 ∈
        foamIdeal (some ℓ) [.single b, .single b.reverse] [.single b, .single b.reverse] ∧
      s * r ∈ foamIdeal (some ℓ) [.single b, .single b.reverse] [.single b, .single b.reverse] ∧
      r * X + Y * s - 1 ∈ foamIdeal (some ℓ)
        ([.single b, .single b.reverse] ++ [.single b, .single b.reverse])
        ([.single b, .single b.reverse] ++ [.single b, .single b.reverse]) := by
  have hbb : b.reverse.reverse = b := Step.reverse_reverse b
  obtain ⟨X₀, Y₀, hX, hY, hCA, hneck⟩ := digon_relations hs ht hr hb
  have hd : 1 - ((ν b.reverse.target : ℤ) - ν b.reverse.source) = -1 := by rw [hs, ht]; rfl
  have hA := annihilate_mem_cellsDeg (a := b.reverse) (ℓ := ν) hd
  have hC := create_mem_cellsDeg (a := b.reverse) (ℓ := ν) hd
  simp only [hbb] at hA hC hX hY hneck
  have er : whisk ℤ [Rung.single b] [Rung.single b.reverse]
      (foamCell (some ν) [] (.annihilate b.reverse) []) =
        foamCell (some ℓ) [.single b] (.annihilate b.reverse) [.single b.reverse] := by
    rw [← hν, whisk_foamCell, List.append_nil, List.nil_append]
  have es : whisk ℤ [Rung.single b] [Rung.single b.reverse]
      (foamCell (some ν) [] (.create b.reverse) []) =
        foamCell (some ℓ) [.single b] (.create b.reverse) [.single b.reverse] := by
    rw [← hν, whisk_foamCell, List.append_nil, List.nil_append]
  have hR := whisk_mem_cellsDeg' [Rung.single b] _ hν hA
  have hS := whisk_mem_cellsDeg' [Rung.single b] _ hν hC
  have hXW := whisk_mem_cellsDeg' [Rung.single b] _ hν hX
  have hYW := whisk_mem_cellsDeg' [Rung.single b] _ hν hY
  have h₁ := zigzag_above b.reverse (some ℓ) [Rung.single b]
  rw [foamCell_create_congr hbb, ← er] at h₁
  have h₂ := zigzag_below b (x := some ℓ) [Rung.single b.reverse]
  rw [← es] at h₂
  have h₃ := whisk_mem_foamIdeal [Rung.single b] _ hν hCA
  rw [map_mul] at h₃
  have h₄ := whisk_mem_foamIdeal [Rung.single b] _ hν hneck
  rw [map_sub, map_one, map_add, map_mul, map_mul] at h₄
  have hf := create_above_mem (some ℓ) [Rung.single b, .single b.reverse] b
    fun μ hμ => by obtain rfl := Option.some.inj hμ; exact hgap
  have hg := annihilate_below_mem (some ℓ) [Rung.single b, .single b.reverse] b
    fun μ hμ => by obtain rfl := Option.some.inj (hI.symm.trans hμ); exact hgap
  simp only [List.cons_append, List.nil_append, List.append_nil]
    at hR hS hXW hYW h₁ h₂ h₃ h₄ hf hg ⊢
  exact ⟨_, _, _, _, hf, hg, hR, hS, hXW, hYW, h₁, h₂, h₃, h₄⟩

/-- **The foams of the second Reidemeister move.** -/
theorem exists_cancelling_foams (hl : ℓ (Step.left ((1, i) : Step m)) = 1)
    (hr : ℓ (Step.right ((1, i) : Step m)) = 1) :
    ∃ r s X Y : Cell m,
      foamCell (some ℓ) (iWord ((1, i) : Step m)) (.create (downStep i)) [] ∈
        cellsDeg (some ℓ) (iWord ((1, i) : Step m))
          (iWord ((1, i) : Step m) ++ iWord ((1, i) : Step m)) 1 ∧
      foamCell (some ℓ) [] (.annihilate (downStep i)) (iWord ((1, i) : Step m)) ∈
        cellsDeg (some ℓ) (iWord ((1, i) : Step m) ++ iWord ((1, i) : Step m))
          (iWord ((1, i) : Step m)) 1 ∧
      r ∈ cellsDeg (some ℓ) (iWord ((1, i) : Step m) ++ iWord ((1, i) : Step m))
        (iWord ((1, i) : Step m)) (-1) ∧
      s ∈ cellsDeg (some ℓ) (iWord ((1, i) : Step m))
        (iWord ((1, i) : Step m) ++ iWord ((1, i) : Step m)) (-1) ∧
      X ∈ cellsDeg (some ℓ) (iWord ((1, i) : Step m))
        (iWord ((1, i) : Step m) ++ iWord ((1, i) : Step m)) 1 ∧
      Y ∈ cellsDeg (some ℓ) (iWord ((1, i) : Step m) ++ iWord ((1, i) : Step m))
        (iWord ((1, i) : Step m)) 1 ∧
      foamCell (some ℓ) (iWord ((1, i) : Step m)) (.create (downStep i)) [] * r - 1 ∈
        foamIdeal (some ℓ) (iWord ((1, i) : Step m)) (iWord ((1, i) : Step m)) ∧
      s * foamCell (some ℓ) [] (.annihilate (downStep i)) (iWord ((1, i) : Step m)) - 1 ∈
        foamIdeal (some ℓ) (iWord ((1, i) : Step m)) (iWord ((1, i) : Step m)) ∧
      s * r ∈ foamIdeal (some ℓ) (iWord ((1, i) : Step m)) (iWord ((1, i) : Step m)) ∧
      r * X + Y * s - 1 ∈ foamIdeal (some ℓ) (iWord ((1, i) : Step m) ++ iWord ((1, i) : Step m))
        (iWord ((1, i) : Step m) ++ iWord ((1, i) : Step m)) := by
  obtain ⟨ν, hν, hνs, hνt, hνr⟩ := exists_middle i hl hr
  have hI : wordAct Rung.act (iWord ((1, i) : Step m)) (some ℓ) = some ℓ :=
    wordAct_iWord ((1, i) : Step m) hl hr
  have hgap : (downStep i).gap ℓ = 0 := by
    simp only [Step.gap]
    rw [show (downStep i).left = Step.left ((1, i) : Step m) from rfl,
      show (downStep i).right = Step.right ((1, i) : Step m) from rfl, hl, hr]
    rfl
  rw [iWord_eq] at hI ⊢
  exact exists_cancelling_foams_aux hgap hν hI hνs hνt hνr (by simp [Step.reverse])

/-- Equal combinations of foams give equal morphisms. -/
theorem webHom_congr {x y : Option (Labels m)} {u v : List (Rung m)} {t t' : ℤ}
    {hu : wordAct Rung.act u x = y} {hv : wordAct Rung.act v x = y} {c d : Cell m}
    {hc : c ∈ cellsDeg x u v (t - t')} {hd : d ∈ cellsDeg x u v (t - t')} (e : c = d) :
    (webHom hc : FoamZero.web u t hu ⟶ FoamZero.web v t' hv) = webHom hd := by
  subst e
  rfl

/-- Whiskering a morphism of webs above, with the combination of foams given. -/
theorem webHom_whiskerRight_eq {x y z : Option (Labels m)} {u v u' : List (Rung m)} {t t' s : ℤ}
    {hu : wordAct Rung.act u x = y} {hv : wordAct Rung.act v x = y}
    {hu' : wordAct Rung.act u' y = z} {c d : Cell m} (hc : c ∈ cellsDeg x u v (t - t'))
    (hd : d ∈ cellsDeg x (u' ++ u) (u' ++ v) (t + s - (t' + s))) (e : whisk ℤ u' [] c = d) :
    (webHom hc : FoamZero.web u t hu ⟶ FoamZero.web v t' hv) ▷ FoamZero.web u' s hu' =
      (webCompIso hu t hu' s).hom ≫ webHom hd ≫ (webCompIso hv t' hu' s).inv := by
  subst e
  exact webHom_whiskerRight hc

/-- Whiskering a morphism of webs below, with the combination of foams given. -/
theorem whiskerLeft_webHom_eq {x y z : Option (Labels m)} {u u' v' : List (Rung m)} {t s s' : ℤ}
    {hu : wordAct Rung.act u x = y} {hu' : wordAct Rung.act u' y = z}
    {hv' : wordAct Rung.act v' y = z} {c d : Cell m} (hc : c ∈ cellsDeg y u' v' (s - s'))
    (hd : d ∈ cellsDeg x (u' ++ u) (v' ++ u) (t + s - (t + s'))) (e : whisk ℤ [] u c = d) :
    FoamZero.web u t hu ◁ (webHom hc : FoamZero.web u' s hu' ⟶ FoamZero.web v' s' hv') =
      (webCompIso hu t hu' s).hom ≫ webHom hd ≫ (webCompIso hu t hv' s').inv := by
  subst e
  exact whiskerLeft_webHom hc

/-- The saddle that creates the two rungs. -/
theorem create_mem (hl : ℓ (Step.left ((1, i) : Step m)) = 1)
    (hr : ℓ (Step.right ((1, i) : Step m)) = 1) :
    foamCell (some ℓ) [] (.create (downStep i)) [] ∈
      cellsDeg (some ℓ) [] (iWord ((1, i) : Step m)) (0 - -1) :=
  cellsDeg_of_eq (create_above_mem (some ℓ) [] (downStep i) fun μ hμ => by
    obtain rfl := Option.some.inj hμ
    simp only [Step.gap]
    rw [show (downStep i).left = Step.left ((1, i) : Step m) from rfl,
      show (downStep i).right = Step.right ((1, i) : Step m) from rfl, hl, hr]
    rfl) (by norm_num)

/-- The saddle that annihilates the two rungs. -/
theorem annihilate_mem' (hl : ℓ (Step.left ((1, i) : Step m)) = 1)
    (hr : ℓ (Step.right ((1, i) : Step m)) = 1) :
    foamCell (some ℓ) [] (.annihilate (downStep i)) [] ∈
      cellsDeg (some ℓ) (iWord ((1, i) : Step m)) [] (1 - 0) :=
  cellsDeg_of_eq (annihilate_below_mem (some ℓ) [] (downStep i) fun μ hμ => by
    obtain rfl := Option.some.inj hμ
    simp only [Step.gap]
    rw [show (downStep i).left = Step.left ((1, i) : Step m) from rfl,
      show (downStep i).right = Step.right ((1, i) : Step m) from rfl, hl, hr]
    rfl) (by norm_num)

/-- The empty word keeps the labels. -/
theorem emptyWord (x : Option (Labels m)) : wordAct Rung.act [] x = x := rfl

/-- Complexes with the differentials `c`, `d` between the empty web and the web `I` cancel to
the composite of their terms in degree `0`, if the whiskered foams have the inverses of the second
Reidemeister move. -/
theorem nonempty_cancel_of_webs {x : Option (Labels m)} {I : List (Rung m)}
    (hI : wordAct Rung.act I x = x) [HasZeroObject (FoamZero.obj m x ⟶ FoamZero.obj m x)]
    (K L : BoundedHomComplex (FoamZero.obj m x) (FoamZero.obj m x))
    (hK : ∀ p, p ≠ 0 → p ≠ 1 → IsZero (K.1.X p)) (hL : ∀ p, p ≠ -1 → p ≠ 0 → IsZero (L.1.X p))
    (k₀ : K.1.X 0 ≅ FoamZero.web [] 0 (emptyWord x))
    (k₁ : K.1.X 1 ≅ FoamZero.web I (-1) hI) (l₀ : L.1.X (-1) ≅ FoamZero.web I 1 hI)
    (l₁ : L.1.X 0 ≅ FoamZero.web [] 0 (emptyWord x))
    {c d r s X Y : Cell m} (hc : c ∈ cellsDeg x [] I (0 - -1)) (hd : d ∈ cellsDeg x I [] (1 - 0))
    (hKd : K.1.d 0 1 = k₀.hom ≫ webHom hc ≫ k₁.inv)
    (hLd : L.1.d (-1) 0 = l₀.hom ≫ webHom hd ≫ l₁.inv)
    (hr : r ∈ cellsDeg x (I ++ I) (I ++ []) (-1 + 1 - (0 + 1)))
    (hs : s ∈ cellsDeg x ([] ++ I) (I ++ I) (-1 + 0 - (-1 + 1)))
    (hX : X ∈ cellsDeg x (I ++ []) (I ++ I) (0 + 1 - (-1 + 1)))
    (hY : Y ∈ cellsDeg x (I ++ I) ([] ++ I) (-1 + 1 - (-1 + 0)))
    (hfr : whisk ℤ I [] c * r - 1 ∈ foamIdeal x (I ++ []) (I ++ []))
    (hsg : s * whisk ℤ [] I d - 1 ∈ foamIdeal x ([] ++ I) ([] ++ I))
    (hsr : s * r ∈ foamIdeal x ([] ++ I) (I ++ []))
    (htot : r * X + Y * s - 1 ∈ foamIdeal x (I ++ I) (I ++ I)) :
    Nonempty (HomotopyEquiv (hcompComplex K L).1
      ((single _ (ComplexShape.up ℤ) 0).obj (K.1.X 0 ≫ L.1.X 0))) := by
  let eP := whiskerRightIso k₀ (L.1.X (-1)) ≪≫
    whiskerLeftIso (FoamZero.web [] 0 (emptyWord x)) l₀ ≪≫ webCompIso (emptyWord x) 0 hI 1
  let eM := whiskerRightIso k₁ (L.1.X (-1)) ≪≫
    whiskerLeftIso (FoamZero.web I (-1) hI) l₀ ≪≫ webCompIso hI (-1) hI 1
  let eQ := whiskerRightIso k₁ (L.1.X 0) ≪≫
    whiskerLeftIso (FoamZero.web I (-1) hI) l₁ ≪≫ webCompIso hI (-1) (emptyWord x) 0
  refine nonempty_hcompComplex_cancel K L hK hL
    (r := eM.hom ≫ webHom hr ≫ eP.inv) (s := eQ.hom ≫ webHom hs ≫ eM.inv)
    (R := eP.hom ≫ webHom hX ≫ eM.inv) (S := eM.hom ≫ webHom hY ≫ eQ.inv) ?_ ?_ ?_ ?_
  · rw [hKd, conj_whiskerRight k₀ k₁ l₀, webHom_whiskerRight]
    have h := (webHom_comp_eq (whisk_above_mem (u' := I) (s := 1) hc) hr _ hfr
      (hu := wordAct_append_eq (emptyWord x) hI)
      (hv := wordAct_append_eq hI hI)).trans webHom_one
    simp [eM, eP, reassoc_of% h]
  · rw [hLd, conj_whiskerLeft k₁ l₀ l₁, whiskerLeft_webHom]
    have h := (webHom_comp_eq hs (whisk_below_mem (t := -1) hI hd) _ hsg
      (hv := wordAct_append_eq hI hI)).trans (webHom_one
        (hu := wordAct_append_eq hI (emptyWord x)))
    simp [eM, eQ, reassoc_of% h]
  · have h := (webHom_comp_eq hs hr (zero_mem _) (by rw [sub_zero]; exact hsr)
      (hu := wordAct_append_eq hI (emptyWord x))
      (hv := wordAct_append_eq hI hI)
      (hw := wordAct_append_eq (emptyWord x) hI)).trans webHom_zero
    simp [eM, eP, eQ, reassoc_of% h]
  · have h : (webHom hr : FoamZero.web (I ++ I) (-1 + 1) (wordAct_append_eq hI hI) ⟶
          FoamZero.web (I ++ []) (0 + 1) (wordAct_append_eq (emptyWord x) hI)) ≫ webHom hX +
        (webHom hY : FoamZero.web (I ++ I) (-1 + 1) (wordAct_append_eq hI hI) ⟶
          FoamZero.web ([] ++ I) (-1 + 0) (wordAct_append_eq hI (emptyWord x))) ≫ webHom hs =
        𝟙 (FoamZero.web (I ++ I) (-1 + 1) (wordAct_append_eq hI hI)) := by
      rw [webHom_comp, webHom_comp, ← webHom_add, ← webHom_one]
      exact webHom_eq_iff.2 (foamIdeal_le_zeroIdeal htot)
    have h' := congrArg (fun z => eM.hom ≫ z ≫ eM.inv) h
    simpa [eM, eP, eQ, Preadditive.add_comp, Preadditive.comp_add] using h'

/-- **Opposite crossings cancel on foams.** -/
theorem nonempty_crossingComplex_inverse (hl : ℓ (Step.left ((1, i) : Step m)) = 1)
    (hr : ℓ (Step.right ((1, i) : Step m)) = 1) :
    Nonempty (HomotopyEquiv
      (hcompComplex ⟨crossingComplex ((1, i) : Step m) hl hr, isBounded_crossingComplex _ hl hr⟩
        ⟨crossingComplex ((-1, i) : Step m) hl hr,
          isBounded_crossingComplex ((-1, i) : Step m) hl hr⟩).1
      (identityComplex (FoamZero.obj m (some ℓ))).1) := by
  have : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨r, s, X, Y, hf, hg, hr', hs, hX, hY, hfr, hsg, hsr, htot⟩ :=
    exists_cancelling_foams i hl hr
  have hI : wordAct Rung.act (iWord ((1, i) : Step m)) (some ℓ) = some ℓ := wordAct_iWord _ hl hr
  have ef : whisk ℤ (iWord ((1, i) : Step m)) [] (foamCell (some ℓ) [] (.create (downStep i)) []) =
      foamCell (some ℓ) (iWord ((1, i) : Step m)) (.create (downStep i)) [] :=
    (whisk_foamCell (x := some ℓ) (iWord ((1, i) : Step m)) [] [] _ []).trans
      (by rw [List.append_nil, List.append_nil])
  have eg : whisk ℤ [] (iWord ((1, i) : Step m))
      (foamCell (some ℓ) [] (.annihilate (downStep i)) []) =
      foamCell (some ℓ) [] (.annihilate (downStep i)) (iWord ((1, i) : Step m)) := by
    conv_lhs => rw [show foamCell (some ℓ) [] (.annihilate (downStep i)) [] = foamCell
      (wordAct Rung.act (iWord ((1, i) : Step m)) (some ℓ)) [] (.annihilate (downStep i)) []
      by rw [hI]]
    exact whisk_foamCell _ _ _ _ _
  obtain ⟨k₀, k₁, hKd⟩ := exists_double_d (h := show (ComplexShape.up ℤ).Rel 0 1 by simp)
    (by norm_num) (crossingComplex_one hl hr)
    ((rep_zipFoam ((1, i) : Step m) hl hr).ext (A' := webHom (create_mem i hl hr))
      (fun _ _ => ⟨_, rfl⟩) fun _ _ => rfl)
  obtain ⟨l₀, l₁, hLd⟩ := exists_double_d (h := show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
    (by norm_num) (crossingComplex_neg_one hl hr)
    ((rep_unzipFoam ((-1, i) : Step m) hl hr).ext (A' := webHom (annihilate_mem' i hl hr))
      (fun _ _ => ⟨_, rfl⟩) fun _ _ => rfl)
  obtain ⟨e⟩ := nonempty_cancel_of_webs hI
    ⟨crossingComplex ((1, i) : Step m) hl hr, isBounded_crossingComplex _ hl hr⟩
    ⟨crossingComplex ((-1, i) : Step m) hl hr,
      isBounded_crossingComplex ((-1, i) : Step m) hl hr⟩
    (fun p h₀ h₁ => by
      show IsZero ((crossingComplex ((1, i) : Step m) hl hr).X p)
      rw [crossingComplex_one hl hr]
      exact isZero_double_X _ _ p h₀ h₁)
    (fun p h₀ h₁ => by
      show IsZero ((crossingComplex ((-1, i) : Step m) hl hr).X p)
      rw [crossingComplex_neg_one hl hr]
      exact isZero_double_X _ _ p h₀ h₁)
    k₀ k₁ l₀ l₁ (create_mem i hl hr) (annihilate_mem' i hl hr) hKd hLd
    (r := r) (s := s) (X := X) (Y := Y)
    (by rw [List.append_nil]; exact cellsDeg_of_eq hr' (by norm_num))
    (by rw [List.nil_append]; exact cellsDeg_of_eq hs (by norm_num))
    (by rw [List.append_nil]; exact cellsDeg_of_eq hX (by norm_num))
    (by rw [List.nil_append]; exact cellsDeg_of_eq hY (by norm_num))
    (by rw [ef, List.append_nil]; exact hfr) (by rw [eg, List.nil_append]; exact hsg)
    (by rw [List.append_nil, List.nil_append]; exact hsr) htot
  exact ⟨e.trans (HomotopyEquiv.ofIso ((single _ (ComplexShape.up ℤ) 0).mapIso
    (whiskerRightIso k₀ _ ≪≫ whiskerLeftIso _ l₁ ≪≫
      webCompIso (emptyWord _) 0 (emptyWord _) 0)))⟩

end FurtherTheory.SkewHowe
