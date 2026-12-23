/-
Horizontal composites of two opposite complexes with two terms that cancel to one term.
-/
import Canon.Lemmas.FoamCategories.Complexes.CompositeTwoTerm
import Canon.Lemmas.FoamCategories.Complexes.Contraction
import Mathlib.Algebra.Homology.Single

/-!
# Cancelling opposite complexes with two terms

Let `K` be `X ⟶ Y` in the degrees `0`, `1` and `L` be `Z ⟶ W` in the degrees `-1`, `0`, with
differentials `φ`, `ψ`. If the edges `φ ▷ Z` and `Y ◁ ψ` of the square have one-sided inverses
`r` and `s` with `s ≫ r = 0` that decompose the identity of `Y ≫ Z`, the composite of `K` and `L`
is homotopy equivalent to `X ≫ W` in degree `0`, as in the second Reidemeister move.

* `FurtherTheory.SkewHowe.nonempty_hcompComplex_cancel`: the homotopy equivalence.
-/

open CategoryTheory Limits HomologicalComplex Bicategory
open FoamCat

noncomputable section

universe w v u

namespace FurtherTheory.SkewHowe

variable {V : Type*} [Category V] [Preadditive V] [HasZeroObject V]

/-- A complex with three terms whose middle one is `U` and `M` cancels to `U`, if the two edges
at `M` have one-sided inverses. -/
theorem nonempty_homotopyEquiv_single_of_cancel (C : CochainComplex V ℤ)
    (hC : ∀ n, n ≠ -1 → n ≠ 0 → n ≠ 1 → IsZero (C.X n)) {P U M Q : V} (eP : P ≅ C.X (-1))
    (eQ : Q ≅ C.X 1) (iU : U ⟶ C.X 0) (iM : M ⟶ C.X 0) (pU : C.X 0 ⟶ U) (pM : C.X 0 ⟶ M)
    (hUU : iU ≫ pU = 𝟙 U) (hUM : iU ≫ pM = 0) (hMU : iM ≫ pU = 0) (hMM : iM ≫ pM = 𝟙 M)
    (hsum : pU ≫ iU + pM ≫ iM = 𝟙 _) {a : P ⟶ U} {f : P ⟶ M} {c : U ⟶ Q} {g : M ⟶ Q}
    (hd : eP.hom ≫ C.d (-1) 0 = a ≫ iU + f ≫ iM) (hc : iU ≫ C.d 0 1 = c ≫ eQ.hom)
    (hg : iM ≫ C.d 0 1 = -(g ≫ eQ.hom)) (hsq : a ≫ c = f ≫ g) {r : M ⟶ P} {s : Q ⟶ M}
    {R : P ⟶ M} {S : M ⟶ Q} (hfr : f ≫ r = 𝟙 P) (hsg : s ≫ g = 𝟙 Q) (hsr : s ≫ r = 0)
    (htot : r ≫ R + S ≫ s = 𝟙 M) :
    Nonempty (HomotopyEquiv C ((single V (ComplexShape.up ℤ) 0).obj U)) := by
  have key : r ≫ f + g ≫ s - r ≫ f ≫ g ≫ s = 𝟙 M := by
    have hf : f = R + f ≫ S ≫ s := by
      conv_lhs => rw [← Category.comp_id f, ← htot, Preadditive.comp_add, ← Category.assoc, hfr,
        Category.id_comp]
    have hg' : g = r ≫ R ≫ g + S := by
      conv_lhs => rw [← Category.id_comp g, ← htot, Preadditive.add_comp, Category.assoc,
        Category.assoc, hsg, Category.comp_id]
    have hfg : f ≫ g = R ≫ g + f ≫ S := by
      conv_lhs => rw [hf, Preadditive.add_comp, Category.assoc, Category.assoc, hsg,
        Category.comp_id]
    have h₁ : r ≫ f = r ≫ R + r ≫ f ≫ S ≫ s :=
      (congrArg (r ≫ ·) hf).trans (Preadditive.comp_add ..)
    have h₂ : g ≫ s = r ≫ R ≫ g ≫ s + S ≫ s := by
      conv_lhs => rw [hg', Preadditive.add_comp, Category.assoc, Category.assoc]
    have h₃ : r ≫ f ≫ g ≫ s = r ≫ R ≫ g ≫ s + r ≫ f ≫ S ≫ s := by
      rw [← Category.assoc f g s, hfg, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
        Category.assoc]
    have h₁₂ : r ≫ f + g ≫ s = r ≫ R + r ≫ f ≫ S ≫ s + (r ≫ R ≫ g ≫ s + S ≫ s) :=
      congrArg₂ (· + ·) h₁ h₂
    rw [h₁₂, h₃, ← htot]
    abel
  let incl₀ : U ⟶ C.X 0 := iU + c ≫ s ≫ iM
  let proj₀ : C.X 0 ⟶ U := pU - pM ≫ r ≫ a
  let h₀ : C.X 0 ⟶ C.X (-1) := pM ≫ r ≫ eP.hom
  let h₁ : C.X 1 ⟶ C.X 0 := -(eQ.inv ≫ s ≫ iM)
  let T : CochainComplex V ℤ := (single V (ComplexShape.up ℤ) 0).obj U
  let e₀ : T.X 0 ≅ U := singleObjXSelf (ComplexShape.up ℤ) 0 U
  have hz : ∀ n, n ≠ 0 → IsZero (T.X n) := fun n hn => isZero_single_obj_X _ _ _ _ hn
  have hip : incl₀ ≫ proj₀ = 𝟙 U := by
    simp [incl₀, proj₀, hUU, reassoc_of% hMM, hMU, reassoc_of% hUM, reassoc_of% hsr]
  have hih : incl₀ ≫ h₀ = 0 := by
    simp [incl₀, h₀, reassoc_of% hMM, reassoc_of% hUM, reassoc_of% hsr]
  have hhp : h₁ ≫ proj₀ = 0 := by
    simp [h₁, proj₀, reassoc_of% hMM, hMU, reassoc_of% hsr]
  let incl : ∀ n, T.X n ⟶ C.X n := fun n =>
    if hn : n = 0 then eqToHom (by rw [hn]) ≫ e₀.hom ≫ incl₀ ≫ eqToHom (by rw [hn]) else 0
  let proj : ∀ n, C.X n ⟶ T.X n := fun n =>
    if hn : n = 0 then eqToHom (by rw [hn]) ≫ proj₀ ≫ e₀.inv ≫ eqToHom (by rw [hn]) else 0
  let htpy : ∀ p q, C.X p ⟶ C.X q := fun p q =>
    if h : p = 0 ∧ q = -1 then eqToHom (by rw [h.1]) ≫ h₀ ≫ eqToHom (by rw [h.2])
    else if h : p = 1 ∧ q = 0 then eqToHom (by rw [h.1]) ≫ h₁ ≫ eqToHom (by rw [h.2])
    else 0
  have i0 : incl 0 = e₀.hom ≫ incl₀ := by simp [incl]
  have p0 : proj 0 = proj₀ ≫ e₀.inv := by simp [proj]
  have t0 : htpy 0 (-1) = h₀ := by simp [htpy]
  have t1 : htpy 1 0 = h₁ := by simp [htpy]
  have hd' : C.d (-1) 0 = eP.inv ≫ (a ≫ iU + f ≫ iM) := by rw [← hd, eP.inv_hom_id_assoc]
  have hd₀ : C.d 0 1 = pU ≫ c ≫ eQ.hom - pM ≫ g ≫ eQ.hom := by
    rw [← Category.id_comp (C.d 0 1), ← hsum, Preadditive.add_comp, Category.assoc, Category.assoc,
      hc, hg, Preadditive.comp_neg]
    abel
  let P : PartialContraction C T.X :=
    { incl := incl
      proj := proj
      htpy := htpy
      htpy_zero := fun p q hpq => by
        simp only [htpy]
        rw [dif_neg (fun h => hpq (by rw [h.1, h.2]; exact show (-1 : ℤ) + 1 = 0 by norm_num)),
          dif_neg (fun h => hpq (by rw [h.1, h.2]; exact show (0 : ℤ) + 1 = 1 by norm_num))]
      incl_proj := fun n => by
        by_cases hn : n = 0
        · subst hn
          rw [i0, p0, Category.assoc, reassoc_of% hip, Iso.hom_inv_id]
        · exact (hz n hn).eq_of_src _ _
      incl_htpy := fun p q => by
        by_cases hp : p = 0
        · subst hp
          by_cases hq : q = -1
          · subst hq
            rw [i0, t0, Category.assoc, hih, comp_zero]
          · simp [htpy, hq]
        · exact (hz p hp).eq_of_src _ _
      htpy_proj := fun p q => by
        by_cases hq : q = 0
        · subst hq
          by_cases hp : p = 1
          · subst hp
            rw [t1, p0, reassoc_of% hhp, zero_comp]
          · simp [htpy, hp]
        · exact (hz q hq).eq_of_tgt _ _
      total := fun n => by
        by_cases hn : n ≠ -1 ∧ n ≠ 0 ∧ n ≠ 1
        · exact (hC n hn.1 hn.2.1 hn.2.2).eq_of_src _ _
        obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
        · rw [dNext_eq htpy (show (ComplexShape.up ℤ).Rel (-1) 0 by simp),
            prevD_eq htpy (show (ComplexShape.up ℤ).Rel (-2) (-1) by simp),
            (hC (-2) (by norm_num) (by norm_num) (by norm_num)).eq_of_tgt (htpy (-1) (-2)) 0, t0,
            hd', show proj (-1) = 0 from dif_neg (by norm_num)]
          simp [h₀, reassoc_of% hUM, reassoc_of% hMM, reassoc_of% hfr]
        · rw [dNext_eq htpy (show (ComplexShape.up ℤ).Rel 0 1 by simp),
            prevD_eq htpy (show (ComplexShape.up ℤ).Rel (-1) 0 by simp), t0, t1, hd', hd₀, i0, p0]
          have k := congrArg (fun z => pM ≫ z ≫ iM) key
          simp only [Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_sub,
            Preadditive.sub_comp, Category.assoc, Category.id_comp] at k
          simp only [incl₀, proj₀, h₀, h₁, Category.assoc, Preadditive.comp_add,
            Preadditive.sub_comp, Preadditive.comp_neg, Iso.inv_hom_id_assoc,
            Iso.hom_inv_id_assoc, reassoc_of% hsq]
          rw [← hsum, ← k]
          abel
        · rw [dNext_eq htpy (show (ComplexShape.up ℤ).Rel 1 2 by simp),
            prevD_eq htpy (show (ComplexShape.up ℤ).Rel 0 1 by simp),
            (hC 2 (by norm_num) (by norm_num) (by norm_num)).eq_of_tgt (C.d 1 2) 0, t1, hd₀,
            show proj 1 = 0 from dif_neg (by norm_num)]
          simp [h₁, reassoc_of% hMU, reassoc_of% hMM, reassoc_of% hsg] }
  have hT : ∀ p q, T.d p q = P.complex.d p q := fun p q => by
    rw [show T.d p q = 0 from rfl]
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · exact (P.complex.shape p q (by subst hp hq; simp)).symm
      · exact (hz q hq).eq_of_tgt _ _
    · exact (hz p hp).eq_of_src _ _
  exact ⟨P.homotopyEquiv.trans (HomotopyEquiv.ofIso (Hom.isoOfComponents (fun n => Iso.refl _)
    fun p q _ => (Category.id_comp _).trans ((hT p q).trans (Category.comp_id _).symm)))⟩

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B]

/-- **Opposite complexes with two terms cancel to the composite of their middle terms.** -/
theorem nonempty_hcompComplex_cancel {a b c : B} (K : BoundedHomComplex a b)
    (L : BoundedHomComplex b c) (hK : ∀ i, i ≠ 0 → i ≠ 1 → IsZero (K.1.X i))
    (hL : ∀ j, j ≠ -1 → j ≠ 0 → IsZero (L.1.X j)) [HasZeroObject (a ⟶ c)]
    {r : K.1.X 1 ≫ L.1.X (-1) ⟶ K.1.X 0 ≫ L.1.X (-1)}
    {s : K.1.X 1 ≫ L.1.X 0 ⟶ K.1.X 1 ≫ L.1.X (-1)}
    {R : K.1.X 0 ≫ L.1.X (-1) ⟶ K.1.X 1 ≫ L.1.X (-1)}
    {S : K.1.X 1 ≫ L.1.X (-1) ⟶ K.1.X 1 ≫ L.1.X 0}
    (hfr : K.1.d 0 1 ▷ L.1.X (-1) ≫ r = 𝟙 _) (hsg : s ≫ K.1.X 1 ◁ L.1.d (-1) 0 = 𝟙 _)
    (hsr : s ≫ r = 0) (htot : r ≫ R + S ≫ s = 𝟙 _) :
    Nonempty (HomotopyEquiv (hcompComplex K L).1
      ((single (a ⟶ c) (ComplexShape.up ℤ) 0).obj (K.1.X 0 ≫ L.1.X 0))) := by
  have hz : ∀ i j, ¬((i = 0 ∨ i = 1) ∧ (j = -1 ∨ j = 0)) →
      IsZero (K.1.X i) ∨ IsZero (L.1.X j) := fun i j h => by
    by_cases hi : i = 0 ∨ i = 1
    · exact Or.inr (hL j (by omega) (by omega))
    · exact Or.inl (hK i (by omega) (by omega))
  have hP : IsIso (hcompComplexι K L 0 (-1) (-1) (by norm_num)) :=
    isIso_hcompComplexι _ fun i j hij hi => hz i j (by omega)
  have hQ : IsIso (hcompComplexι K L 1 0 1 (by norm_num)) :=
    isIso_hcompComplexι _ fun i j hij hi => hz i j (by omega)
  obtain ⟨pU, hpU⟩ := exists_hcompComplex_desc (K := K) (L := L) (n := 0)
    fun i j (h : i + j = 0) => if hi : i = 0 then
      eqToHom (show K.1.X i ≫ L.1.X j = K.1.X 0 ≫ L.1.X 0 by rw [hi, show j = 0 by omega]) else 0
  obtain ⟨pM, hpM⟩ := exists_hcompComplex_desc (K := K) (L := L) (n := 0)
    fun i j (h : i + j = 0) => if hi : i = 1 then
      eqToHom (show K.1.X i ≫ L.1.X j = K.1.X 1 ≫ L.1.X (-1) by rw [hi, show j = -1 by omega])
    else 0
  let iU := hcompComplexι K L 0 0 0 (by norm_num)
  let iM := hcompComplexι K L 1 (-1) 0 (by norm_num)
  refine nonempty_homotopyEquiv_single_of_cancel (hcompComplex K L).1
    (fun n h₁ h₂ h₃ => (IsZero.iff_id_eq_zero _).2 (hcompComplex_hom_ext fun i j hij =>
      (isZero_summand (hz i j (by omega))).eq_of_src _ _))
    (asIso (hcompComplexι K L 0 (-1) (-1) _))
    (asIso (hcompComplexι K L 1 0 1 _)) iU iM pU pM
    ((hpU 0 0 _).trans (by simp)) ((hpM 0 0 _).trans (by simp)) ((hpU 1 (-1) _).trans (by simp))
    ((hpM 1 (-1) _).trans (by simp)) ?_ (a := K.1.X 0 ◁ L.1.d (-1) 0)
    (f := K.1.d 0 1 ▷ L.1.X (-1)) (c := K.1.d 0 1 ▷ L.1.X 0)
    (g := K.1.X 1 ◁ L.1.d (-1) 0) ?_ ?_ ?_ (whisker_exchange _ _) hfr hsg hsr htot
  · refine hcompComplex_hom_ext fun i j hij => ?_
    by_cases h : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = -1)
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h <;>
        simp [reassoc_of% hpU, reassoc_of% hpM, iU, iM]
    · exact (isZero_summand (hz i j (by omega))).eq_of_src _ _
  · have h := hcompComplexι_d (K := K) (L := L) 0 (-1) (-1) 1 0 0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    rw [asIso_hom, h, Int.negOnePow_zero, one_smul, add_comm]
  · have h := hcompComplexι_d (K := K) (L := L) 0 0 0 1 1 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hzero : K.1.X 0 ◁ L.1.d 0 1 = 0 :=
      (isZero_summand (a := a) (Or.inr (hL 1 (by norm_num) (by norm_num)))).eq_of_tgt _ _
    rw [h, hzero]
    simp
  · have h := hcompComplexι_d (K := K) (L := L) 1 (-1) 0 2 0 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hzero : K.1.d 1 2 ▷ L.1.X (-1) = 0 :=
      (isZero_summand (a := a) (Or.inl (hK 2 (by norm_num) (by norm_num)))).eq_of_tgt _ _
    rw [h, hzero, Int.negOnePow_one]
    simp

end FurtherTheory.SkewHowe
