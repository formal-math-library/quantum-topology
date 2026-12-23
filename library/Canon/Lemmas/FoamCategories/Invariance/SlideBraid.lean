/-
A strand slides through two crossings at neighbouring nodes.
-/
import Canon.Lemmas.FoamCategories.Invariance.HalfSlide
import Canon.Lemmas.FoamCategories.Invariance.InverseExtremal
import Canon.Lemmas.FoamCategories.Invariance.MirrorHalfSlide
import Canon.Lemmas.FoamCategories.Invariance.SlideShift

/-!
# A thin strand through two crossings

For neighbouring nodes `a`, `b` the half slide at `(b, a)` and the mirror image of the half slide
at `(a, b)` give the slide `T_a T_b E_a ≃ E_b T_a T_b`, up to the shift by the difference of the
two degrees of the half slides (`FoamCat.nonempty_slide_of_halfSlide`).

## Main results

* `FoamCat.nonempty_slide_of_halfSlide`.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup Limits

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {n m : ℕ}

/-- The reflection at a node moves a neighbouring root by its own. -/
theorem glReflect_add_root {i j : Fin (m - 1)} (hij : (glCartan m).cartan i j = -1)
    (x : Fin m → ℤ) :
    glReflect i (x + glRoot m j) = glReflect i x + glRoot m i + glRoot m j := by
  have h := (ReductiveDatum.gl m).coroot_root i j
  simp only [glReflect, map_add]
  rw [show (ReductiveDatum.gl m).coroot i (glRoot m j) = -1 from h.trans hij,
    add_zsmul, neg_one_smul]
  abel

/-- The reflection commutes with subtraction from `(n, …, n)`. -/
theorem glReflect_topWeight_sub (i : Fin (m - 1)) (x : Fin m → ℤ) :
    glReflect i (topWeight n m - x) = topWeight n m - glReflect i x := by
  simp only [glReflect, map_sub, coroot_topWeight, zero_sub, neg_smul]
  abel

/-- The crossing of a half slide goes between the reflected weights. -/
theorem wordAct_halfSlide {i j : Fin (m - 1)} (hij : (glCartan m).cartan i j = -1)
    {mu nu : Fin m → ℤ} (hl : wordAct (act (glRoot m)) [((1 : ℤˣ), j)] mu = nu) :
    wordAct (act (glRoot m)) [((1 : ℤˣ), j), (1, i)] (glReflect i mu) = glReflect i nu := by
  have hn : nu = mu + glRoot m j := by rw [← hl]; simp [act]
  subst hn
  rw [glReflect_add_root hij]
  simp [act]

/-- The Cartan integers of neighbouring nodes. -/
theorem glCartan_succ {a b : Fin (m - 1)} (hab : (a : ℕ) + 1 = b) :
    (glCartan m).cartan a b = -1 ∧ (glCartan m).cartan b a = -1 := by
  constructor <;>
    simp [glCartan, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A, Matrix.of_apply,
      Fin.ext_iff, ← hab]

/-- **A strand slides through two crossings**, up to the shift by the difference of the degrees of
the two half slides. -/
theorem nonempty_slide_of_halfSlide (a b : Fin (m - 1)) (hab : (glCartan m).cartan a b = -1)
    (hba : (glCartan m).cartan b a = -1) (nu nu' : Fin m → ℤ)
    (hl : wordAct (act (glRoot m)) [((1 : ℤˣ), a)] nu = nu')
    (hl' : wordAct (act (glRoot m)) [((1 : ℤˣ), b)] (glReflect a (glReflect b nu)) =
      glReflect a (glReflect b nu')) :
    Nonempty (HomotopyEquiv
      (hcompComplex (singleComplex (killedWord (k := k) n [((1 : ℤˣ), a)] nu nu' hl 0))
        (hcompComplex (killedRickard n b nu' (glReflect b nu') rfl false)
          (killedRickard n a (glReflect b nu') (glReflect a (glReflect b nu')) rfl false))).1
      (killedShifted (hcompComplex (hcompComplex (killedRickard n b nu (glReflect b nu) rfl false)
          (killedRickard n a (glReflect b nu) (glReflect a (glReflect b nu)) rfl false))
        (singleComplex (killedWord (k := k) n [((1 : ℤˣ), b)] (glReflect a (glReflect b nu))
          (glReflect a (glReflect b nu')) hl' 0)))
        ((if (ReductiveDatum.gl m).coroot b nu ≤ 0 then 1 else 0) -
          (if (ReductiveDatum.gl m).coroot a (glReflect b nu') ≤ 0 then 1 else 0))).1) := by
  set t₁ : ℤ := if (ReductiveDatum.gl m).coroot b nu ≤ 0 then 1 else 0
  set t₂ : ℤ := if (ReductiveDatum.gl m).coroot a (glReflect b nu') ≤ 0 then 1 else 0 with ht₂
  set x := glReflect b nu
  set y := glReflect b nu'
  have hw : wordAct (act (glRoot m)) [((1 : ℤˣ), a), (1, b)] x = y := wordAct_halfSlide hba hl
  -- the half slide at `(a, b)`, read from right to left
  have hl₀ : wordAct (act (glRoot m)) [((1 : ℤˣ), b)] (topWeight n m - glReflect a y) =
      topWeight n m - glReflect a x := wordAct_reverse_topWeight hl'
  have hs : ∀ z, topWeight n m - glReflect a (topWeight n m - glReflect a z) = z := fun z => by
    rw [glReflect_topWeight_sub, sub_sub_cancel, glReflect_glReflect]
  have ht : (if (ReductiveDatum.gl m).coroot a (topWeight n m - glReflect a y) ≤ 0 then (1 : ℤ)
      else 0) = t₂ := by
    have hc : (ReductiveDatum.gl m).coroot a (glRoot m a) = 2 :=
      ((ReductiveDatum.gl m).coroot_root a a).trans ((glCartan m).cartan_diag a)
    rw [ht₂, map_sub, coroot_topWeight, glReflect, map_sub, map_zsmul, hc]
    exact if_congr (by simp; omega) rfl rfl
  obtain ⟨e₁⟩ := nonempty_halfSlide (k := k) n b a hba hab nu nu' hl (wordAct_halfSlide hba hl)
  have hQ' := nonempty_halfSlide (k := k) n a b hab hba _ _ hl₀ (wordAct_halfSlide hab hl₀)
  rw [ht] at hQ'
  obtain ⟨e₂⟩ := nonempty_halfSlide_mirror (k := k) a b hab hba (x := x) (y := y)
    (x' := glReflect a x) (y' := glReflect a y) (hs x) (hs y) (sub_sub_cancel _ _)
    (sub_sub_cancel _ _) hQ' rfl rfl hl' hw
  obtain ⟨c⟩ := nonempty_killedShifted_slideTwoTerm (k := k) (n := n) b a x y hab hw t₂ (t₁ - t₂)
  rw [add_sub_cancel] at c
  obtain ⟨f₁⟩ := nonempty_hcompComplex_killedShifted_left
    (slideTwoTerm k n b a x y hab hw t₂) (killedRickard n a y (glReflect a y) rfl false) (t₁ - t₂)
  obtain ⟨f₂⟩ := nonempty_killedShifted_congr _ e₂ (t₁ - t₂)
  obtain ⟨f₃⟩ := nonempty_hcompComplex_killedShifted_right
    (killedRickard (k := k) n b nu x rfl false)
    (hcompComplex (killedRickard n a x (glReflect a x) rfl false)
      (singleComplex (killedWord (k := k) n [((1 : ℤˣ), b)] (glReflect a x) (glReflect a y) hl' 0)))
    (t₁ - t₂)
  obtain ⟨f₄⟩ := nonempty_killedShifted_congr _
    (HomotopyEquiv.ofIso (hcompComplexAssociator (killedRickard (k := k) n b nu x rfl false)
      (killedRickard n a x (glReflect a x) rfl false)
      (singleComplex (killedWord (k := k) n [((1 : ℤˣ), b)] (glReflect a x) (glReflect a y)
        hl' 0))).symm) (t₁ - t₂)
  refine ⟨(HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _).symm).trans ?_⟩
  refine (hcompComplexHomotopyEquiv e₁ (.refl _)).trans ?_
  refine (HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _)).trans ?_
  refine (hcompComplexHomotopyEquiv (.refl _) (((hcompComplexHomotopyEquiv
    (HomotopyEquiv.ofIso c.symm) (.refl _)).trans f₁).trans f₂)).trans ?_
  exact f₃.trans f₄

/-- The quantum degree of the two crossings at the nodes `i`, `i + 1` of three labels, as far as it
changes along a slide. -/
def slideDegree (i : Fin (m - 1)) (hi : (i : ℕ) + 2 < m) (lam : Fin m → ℤ) : ℤ :=
  min (lam ⟨i + 1, by omega⟩) (lam ⟨i + 2, hi⟩) + min (lam ⟨i, by omega⟩) (lam ⟨i + 2, hi⟩)

end FoamCat

end
