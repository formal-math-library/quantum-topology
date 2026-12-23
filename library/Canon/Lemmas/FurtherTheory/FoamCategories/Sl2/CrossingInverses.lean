/-
Opposite crossings cancel in both orders and between all labels.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.CrossingInverse
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.FactorComplexes
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.SingleLadderInverse

/-!
# Rickard complexes are invertible on foams

Between two uprights labelled `1` the foams that cancel `T_i` followed by `T_i⁻¹` also cancel the
two in the other order. Between all other labels the two crossings are rungs inverse to each other.

* `FurtherTheory.SkewHowe.nonempty_crossingComplex_inverse_neg`: the other order, on foams.
* `FurtherTheory.SkewHowe.nonempty_wordComplex_inverse_step`: both orders and all labels.
-/

open CategoryTheory Limits HomologicalComplex Bicategory PresentedBicategory
open FoamCat FoamCat.Sl2

noncomputable section

universe w v u

namespace FurtherTheory.SkewHowe

section General

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B]

/-- **Opposite complexes with two terms cancel to the composite of their middle terms**, with the
one in degrees `-1`, `0` first. -/
theorem nonempty_hcompComplex_cancel_neg {a b c : B} (K : BoundedHomComplex a b)
    (L : BoundedHomComplex b c) (hK : ∀ i, i ≠ -1 → i ≠ 0 → IsZero (K.1.X i))
    (hL : ∀ j, j ≠ 0 → j ≠ 1 → IsZero (L.1.X j)) [HasZeroObject (a ⟶ c)]
    {r : K.1.X (-1) ≫ L.1.X 1 ⟶ K.1.X (-1) ≫ L.1.X 0}
    {s : K.1.X 0 ≫ L.1.X 1 ⟶ K.1.X (-1) ≫ L.1.X 1}
    {R : K.1.X (-1) ≫ L.1.X 0 ⟶ K.1.X (-1) ≫ L.1.X 1}
    {S : K.1.X (-1) ≫ L.1.X 1 ⟶ K.1.X 0 ≫ L.1.X 1}
    (hfr : K.1.X (-1) ◁ L.1.d 0 1 ≫ r = 𝟙 _) (hsg : s ≫ K.1.d (-1) 0 ▷ L.1.X 1 = 𝟙 _)
    (hsr : s ≫ r = 0) (htot : r ≫ R + S ≫ s = 𝟙 _) :
    Nonempty (HomotopyEquiv (hcompComplex K L).1
      ((single (a ⟶ c) (ComplexShape.up ℤ) 0).obj (K.1.X 0 ≫ L.1.X 0))) := by
  have hz : ∀ i j, ¬((i = -1 ∨ i = 0) ∧ (j = 0 ∨ j = 1)) →
      IsZero (K.1.X i) ∨ IsZero (L.1.X j) := fun i j h => by
    by_cases hi : i = -1 ∨ i = 0
    · exact Or.inr (hL j (by omega) (by omega))
    · exact Or.inl (hK i (by omega) (by omega))
  have hP : IsIso (hcompComplexι K L (-1) 0 (-1) (by norm_num)) :=
    isIso_hcompComplexι _ fun i j hij hi => hz i j (by omega)
  have hQ : IsIso (hcompComplexι K L 0 1 1 (by norm_num)) :=
    isIso_hcompComplexι _ fun i j hij hi => hz i j (by omega)
  obtain ⟨pU, hpU⟩ := exists_hcompComplex_desc (K := K) (L := L) (n := 0)
    fun i j (h : i + j = 0) => if hi : i = 0 then
      eqToHom (show K.1.X i ≫ L.1.X j = K.1.X 0 ≫ L.1.X 0 by rw [hi, show j = 0 by omega]) else 0
  obtain ⟨pM, hpM⟩ := exists_hcompComplex_desc (K := K) (L := L) (n := 0)
    fun i j (h : i + j = 0) => if hi : i = -1 then
      eqToHom (show K.1.X i ≫ L.1.X j = K.1.X (-1) ≫ L.1.X 1 by rw [hi, show j = 1 by omega])
    else 0
  let iU := hcompComplexι K L 0 0 0 (by norm_num)
  let iM := hcompComplexι K L (-1) 1 0 (by norm_num)
  refine nonempty_homotopyEquiv_single_of_cancel (hcompComplex K L).1
    (fun n h₁ h₂ h₃ => (IsZero.iff_id_eq_zero _).2 (hcompComplex_hom_ext fun i j hij =>
      (isZero_summand (hz i j (by omega))).eq_of_src _ _))
    (asIso (hcompComplexι K L (-1) 0 (-1) _))
    (asIso (hcompComplexι K L 0 1 1 _)) iU (-iM) pU (-pM)
    ((hpU 0 0 _).trans (by simp)) ?_ ?_ ?_ ?_ (a := K.1.d (-1) 0 ▷ L.1.X 0)
    (f := K.1.X (-1) ◁ L.1.d 0 1) (c := K.1.X 0 ◁ L.1.d 0 1)
    (g := K.1.d (-1) 0 ▷ L.1.X 1) ?_ ?_ ?_ (whisker_exchange _ _).symm hfr hsg hsr htot
  · rw [Preadditive.comp_neg, hpM 0 0 (by norm_num)]
    simp
  · rw [Preadditive.neg_comp, hpU (-1) 1 (by norm_num)]
    simp
  · rw [Preadditive.neg_comp_neg, hpM (-1) 1 (by norm_num)]
    simp
  · rw [Preadditive.neg_comp_neg]
    refine hcompComplex_hom_ext fun i j hij => ?_
    by_cases h : (i = 0 ∧ j = 0) ∨ (i = -1 ∧ j = 1)
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h <;>
        simp [reassoc_of% hpU, reassoc_of% hpM, iU, iM]
    · exact (isZero_summand (hz i j (by omega))).eq_of_src _ _
  · have h := hcompComplexι_d (K := K) (L := L) (-1) 0 (-1) 0 1 0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    rw [asIso_hom, h]
    simp [iU, iM]
  · have h := hcompComplexι_d (K := K) (L := L) 0 0 0 1 1 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hzero : K.1.d 0 1 ▷ L.1.X 0 = 0 :=
      (isZero_summand (a := a) (Or.inl (hK 1 (by norm_num) (by norm_num)))).eq_of_tgt _ _
    rw [h, hzero]
    simp
  · have h := hcompComplexι_d (K := K) (L := L) (-1) 1 0 0 2 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hzero : K.1.X (-1) ◁ L.1.d 1 2 = 0 :=
      (isZero_summand (a := a) (Or.inr (hL 2 (by norm_num) (by norm_num)))).eq_of_tgt _ _
    rw [Preadditive.neg_comp, h, hzero]
    simp

end General

variable {m : ℕ}

/-- Complexes with the differentials `d`, `c` between the empty web and the web `I` cancel to the
composite of their terms in degree `0`, if the whiskered foams have one-sided inverses. -/
theorem nonempty_cancel_of_webs_neg {x : Option (Labels m)} {I : List (Rung m)}
    (hI : wordAct Rung.act I x = x) [HasZeroObject (FoamZero.obj m x ⟶ FoamZero.obj m x)]
    (K L : BoundedHomComplex (FoamZero.obj m x) (FoamZero.obj m x))
    (hK : ∀ p, p ≠ -1 → p ≠ 0 → IsZero (K.1.X p)) (hL : ∀ p, p ≠ 0 → p ≠ 1 → IsZero (L.1.X p))
    (k₀ : K.1.X (-1) ≅ FoamZero.web I 1 hI) (k₁ : K.1.X 0 ≅ FoamZero.web [] 0 (emptyWord x))
    (l₀ : L.1.X 0 ≅ FoamZero.web [] 0 (emptyWord x)) (l₁ : L.1.X 1 ≅ FoamZero.web I (-1) hI)
    {c d r s X Y : Cell m} (hc : c ∈ cellsDeg x [] I (0 - -1)) (hd : d ∈ cellsDeg x I [] (1 - 0))
    (hKd : K.1.d (-1) 0 = k₀.hom ≫ webHom hd ≫ k₁.inv)
    (hLd : L.1.d 0 1 = l₀.hom ≫ webHom hc ≫ l₁.inv)
    (hr : r ∈ cellsDeg x (I ++ I) ([] ++ I) (1 + -1 - (1 + 0)))
    (hs : s ∈ cellsDeg x (I ++ []) (I ++ I) (0 + -1 - (1 + -1)))
    (hX : X ∈ cellsDeg x ([] ++ I) (I ++ I) (1 + 0 - (1 + -1)))
    (hY : Y ∈ cellsDeg x (I ++ I) (I ++ []) (1 + -1 - (0 + -1)))
    (hfr : whisk ℤ [] I c * r - 1 ∈ foamIdeal x ([] ++ I) ([] ++ I))
    (hsg : s * whisk ℤ I [] d - 1 ∈ foamIdeal x (I ++ []) (I ++ []))
    (hsr : s * r ∈ foamIdeal x (I ++ []) ([] ++ I))
    (htot : r * X + Y * s - 1 ∈ foamIdeal x (I ++ I) (I ++ I)) :
    Nonempty (HomotopyEquiv (hcompComplex K L).1
      ((single _ (ComplexShape.up ℤ) 0).obj (K.1.X 0 ≫ L.1.X 0))) := by
  let eP := whiskerRightIso k₀ (L.1.X 0) ≪≫
    whiskerLeftIso (FoamZero.web I 1 hI) l₀ ≪≫ webCompIso hI 1 (emptyWord x) 0
  let eM := whiskerRightIso k₀ (L.1.X 1) ≪≫
    whiskerLeftIso (FoamZero.web I 1 hI) l₁ ≪≫ webCompIso hI 1 hI (-1)
  let eQ := whiskerRightIso k₁ (L.1.X 1) ≪≫
    whiskerLeftIso (FoamZero.web [] 0 (emptyWord x)) l₁ ≪≫ webCompIso (emptyWord x) 0 hI (-1)
  refine nonempty_hcompComplex_cancel_neg K L hK hL
    (r := eM.hom ≫ webHom hr ≫ eP.inv) (s := eQ.hom ≫ webHom hs ≫ eM.inv)
    (R := eP.hom ≫ webHom hX ≫ eM.inv) (S := eM.hom ≫ webHom hY ≫ eQ.inv) ?_ ?_ ?_ ?_
  · rw [hLd, conj_whiskerLeft k₀ l₀ l₁, whiskerLeft_webHom]
    have h := (webHom_comp_eq (whisk_below_mem (t := 1) hI hc) hr _ hfr
      (hv := wordAct_append_eq hI hI)).trans (webHom_one
        (hu := wordAct_append_eq hI (emptyWord x)))
    simp [eM, eP, reassoc_of% h]
  · rw [hKd, conj_whiskerRight k₀ k₁ l₁, webHom_whiskerRight]
    have h := (webHom_comp_eq hs (whisk_above_mem (u' := I) (s := -1) hd) _ hsg
      (hu := wordAct_append_eq (emptyWord x) hI)
      (hv := wordAct_append_eq hI hI)).trans webHom_one
    simp [eM, eQ, reassoc_of% h]
  · have h := (webHom_comp_eq hs hr (zero_mem _) (by rw [sub_zero]; exact hsr)
      (hu := wordAct_append_eq (emptyWord x) hI)
      (hv := wordAct_append_eq hI hI)
      (hw := wordAct_append_eq hI (emptyWord x))).trans webHom_zero
    simp [eM, eP, eQ, reassoc_of% h]
  · have h : (webHom hr : FoamZero.web (I ++ I) (1 + -1) (wordAct_append_eq hI hI) ⟶
          FoamZero.web ([] ++ I) (1 + 0) (wordAct_append_eq hI (emptyWord x))) ≫ webHom hX +
        (webHom hY : FoamZero.web (I ++ I) (1 + -1) (wordAct_append_eq hI hI) ⟶
          FoamZero.web (I ++ []) (0 + -1) (wordAct_append_eq (emptyWord x) hI)) ≫ webHom hs =
        𝟙 (FoamZero.web (I ++ I) (1 + -1) (wordAct_append_eq hI hI)) := by
      rw [webHom_comp, webHom_comp, ← webHom_add, ← webHom_one]
      exact webHom_eq_iff.2 (foamIdeal_le_zeroIdeal htot)
    have h' := congrArg (fun z => eM.hom ≫ z ≫ eM.inv) h
    simpa [eM, eP, eQ, Preadditive.add_comp, Preadditive.comp_add] using h'

/-- The other zigzag, with rungs above. -/
theorem zigzag_left_above (a : Step m) (x : Option (Labels m)) (u : List (Rung m)) :
    foamCell x u (.create a) [.single a] *
        foamCell x (u ++ [.single a]) (.annihilate a.reverse) [] - 1 ∈
      foamIdeal x (u ++ [.single a] ++ []) (u ++ [.single a] ++ []) := by
  have h := whisk_mem_ideal u [] (mem_of_isotopy (IsotopyRelation.zigzag_left (x := x) a ·)
    (sub_mem (mul_mem_cells (foamCell_mem_of_eq (t := [.single a, .single a.reverse, .single a])
      rfl (by simp [Piece.cod])) (foamCell_mem_of_eq (by simp [Piece.dom, Step.reverse_reverse])
        (by simp [Piece.cod])))
      (one_mem_cells _ _)))
  rw [map_sub, map_mul, map_one] at h
  have e₁ := whisk_foamCell (x := x) u [] [] (.create a) [.single a]
  have e₂ := whisk_foamCell (x := x) u [] [.single a] (.annihilate a.reverse) []
  simp only [wordAct_nil, List.append_nil] at e₁ e₂
  rw [e₁, e₂] at h
  exact h

/-- The other zigzag, with rungs below. -/
theorem zigzag_left_below (a : Step m) {x : Option (Labels m)} (v : List (Rung m)) :
    foamCell x [] (.create a) (.single a :: v) *
        foamCell x [.single a] (.annihilate a.reverse) v - 1 ∈
      foamIdeal x ([] ++ [.single a] ++ v) ([] ++ [.single a] ++ v) := by
  have h := whisk_mem_ideal [] v (mem_of_isotopy
    (IsotopyRelation.zigzag_left (x := wordAct Rung.act v x) a ·)
    (sub_mem (mul_mem_cells (foamCell_mem_of_eq (t := [.single a, .single a.reverse, .single a])
      rfl (by simp [Piece.cod])) (foamCell_mem_of_eq (by simp [Piece.dom, Step.reverse_reverse])
        (by simp [Piece.cod])))
      (one_mem_cells _ _)))
  rw [map_sub, map_mul, map_one, whisk_foamCell, whisk_foamCell] at h
  exact h

variable {ℓ μ ν : Labels m}

/-- **The foams of the second Reidemeister move in the other order.** -/
theorem exists_cancelling_foams_neg {b : Step m}
    (hν : wordAct Rung.act [Rung.single b.reverse] (some ℓ) = some ν)
    (hs : ν b.reverse.source = 0) (ht : ν b.reverse.target = 2) (hr : ν b.reverse.right = 0)
    (hb : b.reverse.1 = 1) {I : List (Rung m)} (hw : I = [Rung.single b, .single b.reverse]) :
    ∃ r s X Y : Cell m,
      r ∈ cellsDeg (some ℓ) (I ++ I) I (-1) ∧ s ∈ cellsDeg (some ℓ) I (I ++ I) (-1) ∧
      X ∈ cellsDeg (some ℓ) I (I ++ I) 1 ∧ Y ∈ cellsDeg (some ℓ) (I ++ I) I 1 ∧
      foamCell (some ℓ) [] (.create b) I * r - 1 ∈ foamIdeal (some ℓ) I I ∧
      s * foamCell (some ℓ) I (.annihilate b) [] - 1 ∈ foamIdeal (some ℓ) I I ∧
      s * r ∈ foamIdeal (some ℓ) I I ∧
      r * X + Y * s - 1 ∈ foamIdeal (some ℓ) (I ++ I) (I ++ I) := by
  subst hw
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
  have h₁ := zigzag_left_below b (x := some ℓ) [Rung.single b.reverse]
  rw [← er] at h₁
  have h₂ := zigzag_left_above b.reverse (some ℓ) [Rung.single b]
  rw [foamCell_annihilate_congr hbb, ← es] at h₂
  have h₃ := whisk_mem_foamIdeal [Rung.single b] _ hν hCA
  rw [map_mul] at h₃
  have h₄ := whisk_mem_foamIdeal [Rung.single b] _ hν hneck
  rw [map_sub, map_one, map_add, map_mul, map_mul] at h₄
  simp only [List.cons_append, List.nil_append, List.append_nil] at hR hS hXW hYW h₁ h₂ h₃ h₄ ⊢
  exact ⟨_, _, _, _, hR, hS, hXW, hYW, h₁, h₂, h₃, h₄⟩

/-- **Opposite crossings cancel on foams**, with that of `T_i⁻¹` first. -/
theorem nonempty_crossingComplex_inverse_neg {i : Fin (m - 1)}
    (hl : ℓ (Step.left ((1, i) : Step m)) = 1) (hr : ℓ (Step.right ((1, i) : Step m)) = 1) :
    Nonempty (HomotopyEquiv
      (hcompComplex ⟨crossingComplex ((-1, i) : Step m) hl hr,
          isBounded_crossingComplex ((-1, i) : Step m) hl hr⟩
        ⟨crossingComplex ((1, i) : Step m) hl hr, isBounded_crossingComplex _ hl hr⟩).1
      (identityComplex (FoamZero.obj m (some ℓ))).1) := by
  have : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  have hI : wordAct Rung.act (iWord ((1, i) : Step m)) (some ℓ) = some ℓ := wordAct_iWord _ hl hr
  obtain ⟨ν, hν, hνs, hνt, hνr⟩ := exists_middle i hl hr
  obtain ⟨r, s, X, Y, hr', hs, hX, hY, hfr, hsg, hsr, htot⟩ :=
    exists_cancelling_foams_neg hν hνs hνt hνr (by simp [Step.reverse]) (iWord_eq i 1)
  have ef : whisk ℤ [] (iWord ((1, i) : Step m)) (foamCell (some ℓ) [] (.create (downStep i)) []) =
      foamCell (some ℓ) [] (.create (downStep i)) (iWord ((1, i) : Step m)) := by
    conv_lhs => rw [show foamCell (some ℓ) [] (.create (downStep i)) [] = foamCell
      (wordAct Rung.act (iWord ((1, i) : Step m)) (some ℓ)) [] (.create (downStep i)) []
      by rw [hI]]
    exact whisk_foamCell _ _ _ _ _
  have eg : whisk ℤ (iWord ((1, i) : Step m)) []
      (foamCell (some ℓ) [] (.annihilate (downStep i)) []) =
      foamCell (some ℓ) (iWord ((1, i) : Step m)) (.annihilate (downStep i)) [] :=
    (whisk_foamCell (x := some ℓ) (iWord ((1, i) : Step m)) [] [] _ []).trans
      (by rw [List.append_nil, List.append_nil])
  obtain ⟨l₀, l₁, hLd⟩ := exists_double_d (h := show (ComplexShape.up ℤ).Rel 0 1 by simp)
    (by norm_num) (crossingComplex_one hl hr)
    ((rep_zipFoam ((1, i) : Step m) hl hr).ext (A' := webHom (create_mem i hl hr))
      (fun _ _ => ⟨_, rfl⟩) fun _ _ => rfl)
  obtain ⟨k₀, k₁, hKd⟩ := exists_double_d (h := show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
    (by norm_num) (crossingComplex_neg_one hl hr)
    ((rep_unzipFoam ((-1, i) : Step m) hl hr).ext (A' := webHom (annihilate_mem' i hl hr))
      (fun _ _ => ⟨_, rfl⟩) fun _ _ => rfl)
  obtain ⟨e⟩ := nonempty_cancel_of_webs_neg hI
    ⟨crossingComplex ((-1, i) : Step m) hl hr,
      isBounded_crossingComplex ((-1, i) : Step m) hl hr⟩
    ⟨crossingComplex ((1, i) : Step m) hl hr, isBounded_crossingComplex _ hl hr⟩
    (fun p h₀ h₁ => by
      show IsZero ((crossingComplex ((-1, i) : Step m) hl hr).X p)
      rw [crossingComplex_neg_one hl hr]
      exact isZero_double_X _ _ p h₀ h₁)
    (fun p h₀ h₁ => by
      show IsZero ((crossingComplex ((1, i) : Step m) hl hr).X p)
      rw [crossingComplex_one hl hr]
      exact isZero_double_X _ _ p h₀ h₁)
    k₀ k₁ l₀ l₁ (create_mem i hl hr) (annihilate_mem' i hl hr) hKd hLd
    (r := r) (s := s) (X := X) (Y := Y)
    (by rw [List.nil_append]; exact cellsDeg_of_eq hr' (by norm_num))
    (by rw [List.append_nil]; exact cellsDeg_of_eq hs (by norm_num))
    (by rw [List.nil_append]; exact cellsDeg_of_eq hX (by norm_num))
    (by rw [List.append_nil]; exact cellsDeg_of_eq hY (by norm_num))
    (by rw [ef, List.nil_append]; exact hfr) (by rw [eg, List.append_nil]; exact hsg)
    (by rw [List.append_nil, List.nil_append]; exact hsr) htot
  exact ⟨e.trans (HomotopyEquiv.ofIso ((single _ (ComplexShape.up ℤ) 0).mapIso
    (whiskerRightIso k₁ _ ≪≫ whiskerLeftIso _ l₀ ≪≫
      webCompIso (emptyWord _) 0 (emptyWord _) 0)))⟩

/-- A crossing exchanges the labels of its two uprights. -/
theorem crossing_labels {a : Step m} (h : (Letter.crossing a).act (some ℓ) = some μ) :
    μ a.left = ℓ a.right ∧ μ a.right = ℓ a.left := by
  obtain rfl := Option.some.inj h
  exact ⟨by simp, by simp⟩

/-- Between uprights that are not both labelled `1` the complexes of opposite crossings are ladders
inverse to each other. -/
theorem exists_inversePair_crossing (a : Step m)
    (h : (Letter.crossing a).act (some ℓ) = some μ)
    (h' : (Letter.crossing a.reverse).act (some μ) = some ℓ) (h11 : ¬BothOne ℓ a.2)
    [HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some μ))]
    [HasZeroObject (FoamZero.obj m (some μ) ⟶ FoamZero.obj m (some ℓ))] :
    ∃ (u v : List (Rung m)) (hp : InversePair (some ℓ) (some μ) u v),
      Nonempty ((Letter.crossing a).complex h ≅
        (single _ (ComplexShape.up ℤ) 0).obj (FoamZero.web u 0 hp.act)) ∧
      Nonempty ((Letter.crossing a.reverse).complex h' ≅
        (single _ (ComplexShape.up ℤ) 0).obj (FoamZero.web v 0 hp.act')) := by
  obtain ⟨u, hu, hlen, hnode, e⟩ := nonempty_crossing_iso_single a h h11
  obtain ⟨hl, hr⟩ := crossing_labels h
  rcases u with _ | ⟨l, _ | ⟨l', u⟩⟩
  · obtain rfl : ℓ = μ := Option.some.inj hu
    exact ⟨[], [], InversePair.nil _, e, nonempty_crossing_iso_nil a.reverse h' fun h1 =>
      h11 ⟨hr.trans h1, h1⟩⟩
  · have hn : l.step.2 = a.2 := hnode l (by simp)
    have hact : l.act (some ℓ) = some μ := hu
    obtain ⟨hs, -⟩ := act_data hact
    have hst : μ l.step.source = ℓ l.step.target := by
      have el : l.step.left = a.left := Fin.ext (by simp [Step.left, hn])
      have er : l.step.right = a.right := Fin.ext (by simp [Step.right, hn])
      rw [Step.source, Step.target, el, er]
      split_ifs
      exacts [hr, hl]
    exact ⟨[l], [l.rev], inversePair_rung hact (by rw [hst] at hs; omega), e,
      nonempty_crossing_iso_rung a.reverse h' (by rw [l.rev_data.2]; exact hn)
        (act_rev hact)⟩
  · simp at hlen

/-- Complexes isomorphic to those of opposite crossings of uprights labelled `1` cancel, in either
order. -/
theorem nonempty_pair_inverse_step (a : Step m) (hl : ℓ a.left = 1) (hr : ℓ a.right = 1)
    (K L : BoundedHomComplex (FoamZero.obj m (some ℓ)) (FoamZero.obj m (some ℓ)))
    (hK : Nonempty (K.1 ≅ crossingComplex a hl hr))
    (hL : Nonempty (L.1 ≅ crossingComplex a.reverse hl hr)) :
    Nonempty (HomotopyEquiv (hcompComplex K L).1
      (identityComplex (FoamZero.obj m (some ℓ))).1) := by
  obtain ⟨a₁⟩ := hK
  obtain ⟨a₂⟩ := hL
  obtain ⟨c⟩ : Nonempty (HomotopyEquiv
      (hcompComplex ⟨crossingComplex a hl hr, isBounded_crossingComplex a hl hr⟩
        ⟨crossingComplex a.reverse hl hr, isBounded_crossingComplex a.reverse hl hr⟩).1
      (identityComplex (FoamZero.obj m (some ℓ))).1) := by
    obtain ⟨e, i⟩ := a
    rcases Int.units_eq_one_or e with rfl | rfl
    · exact nonempty_crossingComplex_inverse i hl hr
    · exact nonempty_crossingComplex_inverse_neg hl hr
  exact ⟨(hcompComplexHomotopyEquiv (K' := ⟨crossingComplex a hl hr, _⟩)
    (L' := ⟨crossingComplex a.reverse hl hr, isBounded_crossingComplex a.reverse hl hr⟩)
    (HomotopyEquiv.ofIso a₁) (HomotopyEquiv.ofIso a₂)).trans c⟩

/-- **Opposite crossings cancel up to homotopy**, in either order and between all labels. -/
theorem nonempty_wordComplex_inverse_step (a : Step m)
    (hw : wordAct Letter.act [Letter.crossing a.reverse, .crossing a] (some ℓ) = some ℓ) :
    Nonempty (HomotopyEquiv (wordComplex [Letter.crossing a.reverse, .crossing a] hw).1
      (identityComplex (FoamZero.obj m (some ℓ))).1) := by
  obtain ⟨μ, h⟩ : ∃ μ, (Letter.crossing a).act (some ℓ) = some μ := ⟨_, rfl⟩
  have h' : (Letter.crossing a.reverse).act (some μ) = some ℓ := by
    rw [← h]
    exact hw
  obtain ⟨c⟩ := nonempty_wordComplex_append (v := [.crossing a]) h
    (w := [.crossing a.reverse]) h' hw
  obtain ⟨e₁⟩ := nonempty_wordComplex_single (.crossing a) h
  obtain ⟨e₂⟩ := nonempty_wordComplex_single (.crossing a.reverse) h'
  refine Nonempty.map (HomotopyEquiv.trans (HomotopyEquiv.ofIso c)) ?_
  by_cases h11 : BothOne ℓ a.2
  · obtain ⟨hr, hl⟩ := h11
    obtain rfl : ℓ = μ := Option.some.inj ((crossing_act_eq_self (a := a) hl hr).symm.trans h)
    obtain ⟨f₁⟩ := nonempty_crossing_iso a h hl hr
    obtain ⟨f₂⟩ := nonempty_crossing_iso a.reverse h' hl hr
    exact nonempty_pair_inverse_step a hl hr _ _ ⟨e₁ ≪≫ f₁⟩ ⟨e₂ ≪≫ f₂⟩
  · have : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some μ)) :=
      hasZeroObject_of_hasFiniteBiproducts _
    have : HasZeroObject (FoamZero.obj m (some μ) ⟶ FoamZero.obj m (some ℓ)) :=
      hasZeroObject_of_hasFiniteBiproducts _
    obtain ⟨u, v, hp, ⟨f₁⟩, ⟨f₂⟩⟩ := exists_inversePair_crossing a h h' h11
    obtain ⟨f⟩ := nonempty_hcompComplex_iso_identity hp hp.act hp.act'
      (K := wordComplex [.crossing a] h) (L := wordComplex [.crossing a.reverse] h') (e₁ ≪≫ f₁)
      (e₂ ≪≫ f₂)
    exact ⟨HomotopyEquiv.ofIso f⟩

end FurtherTheory.SkewHowe

end
