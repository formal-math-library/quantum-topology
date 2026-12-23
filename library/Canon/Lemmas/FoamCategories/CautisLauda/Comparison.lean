/-
The 2-category of diagrams of Cautis and Lauda is the Kac–Moody 2-category.
-/
import Canon.Lemmas.Checks.KacMoody.CautisLaudaRelations
import Canon.Lemmas.FoamCategories.CautisLauda.Curls
import Canon.Lemmas.KLR.BraidCorrection
import Canon.Lemmas.KacMoody.KhovanovLaudaGraded

/-!
# The diagrams of Cautis and Lauda and the library's Kac–Moody 2-category
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat.CautisLauda

variable {I : Type u} {X : Type v} {k : Type w} [CommRing k]

/-- The piece drawn by a generator of `KacMoody.U`. -/
def ofGen : Gen I X (LeftGen I X) → Piece I × X
  | .inl (i, lam) => (.dotE i, lam)
  | .inr (.inl (i, j, lam)) => (.crossE i j, lam)
  | .inr (.inr (.inl (i, lam))) => (.cupFE i, lam)
  | .inr (.inr (.inr (.inl (i, lam)))) => (.capEF i, lam)
  | .inr (.inr (.inr (.inr (.inl (i, lam))))) => (.cupEF i, lam)
  | .inr (.inr (.inr (.inr (.inr (i, lam))))) => (.capFE i, lam)

variable (k) in
/-- The diagram that consists of the piece drawn by a generator of `KacMoody.U`. -/
def incl (g : Gen I X (LeftGen I X)) : PreCell k (Letter I) (Piece I × X) :=
  FreeAlgebra.ι k ([], ofGen g, [])

variable [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}

section Incl

variable (lam : X) (u v : List (Letter I)) (i j : I)

@[simp]
theorem subst_incl_dot :
    subst (incl k) (gen k α lam u (Gen.dot i) v) = layer k α lam u (.dotE i) v := by
  simp [incl, gen, layer, ofGen, Gen.dot]

@[simp]
theorem subst_incl_cross :
    subst (incl k) (gen k α lam u (Gen.cross i j) v) = layer k α lam u (.crossE i j) v := by
  simp [incl, gen, layer, ofGen, Gen.cross]

@[simp]
theorem subst_incl_unit :
    subst (incl k) (gen k α lam u (Gen.unit i) v) = layer k α lam u (.cupFE i) v := by
  simp [incl, gen, layer, ofGen, Gen.unit]

@[simp]
theorem subst_incl_counit :
    subst (incl k) (gen k α lam u (Gen.counit i) v) = layer k α lam u (.capEF i) v := by
  simp [incl, gen, layer, ofGen, Gen.counit]

@[simp]
theorem subst_incl_lunit :
    subst (incl k) (gen k α lam u (Gen.lunit i) v) = layer k α lam u (.cupEF i) v := by
  simp [incl, gen, layer, ofGen, Gen.lunit, Gen.extra]

@[simp]
theorem subst_incl_lcounit :
    subst (incl k) (gen k α lam u (Gen.lcounit i) v) = layer k α lam u (.capFE i) v := by
  simp [incl, gen, layer, ofGen, Gen.lcounit, Gen.extra]

@[simp]
theorem subst_incl_sigma : subst (incl k) (sigma k α lam i j) = crossEF k α lam i j := by
  simp [sigma, crossEF]

@[simp]
theorem subst_incl_sigma' : subst (incl k) (sigma' k α lam i j) = crossFE k α lam i j := by
  simp [sigma', crossFE]

@[simp]
theorem subst_incl_bubbleCW (m : ℕ) : subst (incl k) (bubbleCW k α lam i m) = cw k α lam i m := by
  simp [bubbleCW, cw]

@[simp]
theorem subst_incl_bubbleCCW (m : ℕ) :
    subst (incl k) (bubbleCCW k α lam i m) = ccw k α lam i m := by
  simp [bubbleCCW, ccw]

@[simp]
theorem subst_incl_cwBubble (n : ℕ) :
    subst (incl k) (cwBubble k α h 1 lam i n) = cwDeg k α h lam i n := by
  unfold cwBubble cwDeg
  split_ifs
  · exact subst_incl_bubbleCW lam i _
  · rw [Pi.one_apply, Pi.one_apply, Units.val_one, map_invSeries,
      KLGraded.invSeries_one_eq_inverseCoeff]
    simp

@[simp]
theorem subst_incl_ccwBubble (n : ℕ) :
    subst (incl k) (ccwBubble k α h 1 lam i n) = ccwDeg k α h lam i n := by
  unfold ccwBubble ccwDeg
  split_ifs
  · exact subst_incl_bubbleCCW lam i _
  · rw [Pi.one_apply, Pi.one_apply, inv_one, Units.val_one, map_invSeries,
      KLGraded.invSeries_one_eq_inverseCoeff]
    simp

/-- The sum of the curl on the right of a strand. -/
theorem subst_incl_sum_right :
    subst (incl k) (∑ f ∈ Finset.range (1 - h i lam).toNat,
      gen k α lam [] (Gen.dot i) [] ^ ((1 - h i lam).toNat - 1 - f) *
        whisk k [(1, i)] [] (cwBubble k α h 1 lam i f)) =
      ∑ f ∈ dotSplits (-h i lam), layer k α lam [] (.dotE i) [] ^ f.1 *
        whisk k [(1, i)] [] (cwDeg k α h lam i f.2) := by
  rw [KLGraded.sum_dotSplits_swap (-h i lam) fun a b => layer k α lam [] (.dotE i) [] ^ a *
    whisk k [(1, i)] [] (cwDeg k α h lam i b), show -h i lam + 1 = 1 - h i lam by ring]
  simp [subst_whisk]

/-- The sum of the curl on the left of a strand. -/
theorem subst_incl_sum_left :
    subst (incl k) (∑ g ∈ Finset.range (h i (act α (1, i) lam) + 1).toNat,
      whisk k [] [(1, i)] (ccwBubble k α h 1 (act α (1, i) lam) i g) *
        gen k α lam [] (Gen.dot i) [] ^ ((h i (act α (1, i) lam) + 1).toNat - 1 - g)) =
      ∑ g ∈ dotSplits (h i (lam + α i)), whisk k [] [(1, i)] (ccwDeg k α h (lam + α i) i g.2) *
        layer k α lam [] (.dotE i) [] ^ g.1 := by
  rw [KLGraded.sum_dotSplits_swap (h i (lam + α i)) fun a b =>
    whisk k [] [(1, i)] (ccwDeg k α h (lam + α i) i b) * layer k α lam [] (.dotE i) [] ^ a]
  simp [subst_whisk]

/-- The sum in the identity of `E_i F_i`. -/
theorem subst_incl_sum_EF :
    subst (incl k) (∑ f₁ ∈ Finset.range (h i lam).toNat,
      ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
        gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
          ccwBubble k α h 1 lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - f₁ - f₂)) =
      ∑ f ∈ dotSplits (h i lam - 1), ∑ g ∈ Finset.antidiagonal f.2,
        layer k α lam [] (.dotE i) [(-1, i)] ^ f.1 * layer k α lam [] (.capEF i) [] *
          ccwDeg k α h lam i g.1 * layer k α lam [] (.cupEF i) [] *
          layer k α lam [] (.dotE i) [(-1, i)] ^ g.2 := by
  rw [KLGraded.sum_dotSplits_antidiagonal (h i lam - 1) fun a b c =>
    layer k α lam [] (.dotE i) [(-1, i)] ^ a * layer k α lam [] (.capEF i) [] *
      ccwDeg k α h lam i b * layer k α lam [] (.cupEF i) [] *
      layer k α lam [] (.dotE i) [(-1, i)] ^ c, sub_add_cancel]
  simp

/-- The sum in the identity of `F_i E_i`. -/
theorem subst_incl_sum_FE :
    subst (incl k) (∑ g₁ ∈ Finset.range (-h i lam).toNat,
      ∑ g₂ ∈ Finset.range ((-h i lam).toNat - g₁),
        gen k α lam [(-1, i)] (Gen.dot i) [] ^ g₁ * gen k α lam [] (Gen.lcounit i) [] *
          cwBubble k α h 1 lam i g₂ * gen k α lam [] (Gen.unit i) [] *
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - g₁ - g₂)) =
      ∑ f ∈ dotSplits (-h i lam - 1), ∑ g ∈ Finset.antidiagonal f.2,
        layer k α lam [(-1, i)] (.dotE i) [] ^ f.1 * layer k α lam [] (.capFE i) [] *
          cwDeg k α h lam i g.1 * layer k α lam [] (.cupFE i) [] *
          layer k α lam [(-1, i)] (.dotE i) [] ^ g.2 := by
  rw [KLGraded.sum_dotSplits_antidiagonal (-h i lam - 1) fun a b c =>
    layer k α lam [(-1, i)] (.dotE i) [] ^ a * layer k α lam [] (.capFE i) [] *
      cwDeg k α h lam i b * layer k α lam [] (.cupFE i) [] *
      layer k α lam [(-1, i)] (.dotE i) [] ^ c, sub_add_cancel]
  simp

end Incl

section Cells

/-- A generator of `KacMoody.U` is drawn between its two words. -/
theorem incl_mem_cells (g : Gen I X (LeftGen I X)) :
    incl k g ∈ cells k (act α) Prod.snd (fun g : Piece I × X => g.1.dom) (fun g => g.1.cod)
      (Gen.reg leftReg g) (Gen.dom leftDom g) (Gen.cod leftCod g) := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩
  · exact layer_mem_cells lam [] (.dotE i) []
  · exact layer_mem_cells lam [] (.crossE i j) []
  · exact layer_mem_cells lam [] (.cupFE i) []
  · exact layer_mem_cells lam [] (.capEF i) []
  · exact layer_mem_cells lam [] (.cupEF i) []
  · exact layer_mem_cells lam [] (.capFE i) []

end Cells

/-- The simple roots and coroots pair to a simply laced Cartan matrix, and `Q` is the matrix of the
quiver Hecke relations for the scalars `t`. -/
structure Fits (α : I → X) (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k)
    (t : I → I → kˣ) : Prop extends IsSimplyLaced α h where
  scalar_self (i : I) : t i i = 1
  scalar_far {i j : I} (hij : i ≠ j) (h0 : h i (α j) = 0) : t i j = t j i
  zero (i : I) : Q i i = 0
  far {i j : I} (hij : i ≠ j) (h0 : h i (α j) = 0) : Q i j = MvPolynomial.C (t i j : k)
  near {i j : I} (hij : i ≠ j) (h0 : h i (α j) ≠ 0) :
    Q i j = MvPolynomial.C (t i j : k) * MvPolynomial.X 0 +
      MvPolynomial.C (t j i : k) * MvPolynomial.X 1

section Relations

variable {Q : I → I → MvPolynomial (Fin 2) k} {t : I → I → kˣ}

section Fits

variable {A : Type*} [Ring A] [Algebra k A] (hF : Fits α h Q t) {i j : I}

include hF

/-- The right side of the double crossing of distant colours. -/
theorem Fits.evalTwo_far (hij : i ≠ j) (h0 : h i (α j) = 0) (x y : A) :
    KLRAlgebra.evalTwo (Q j i) 1 y x = algebraMap k A (t i j) := by
  rw [hF.far hij.symm (hF.symm i j ▸ h0), hF.scalar_far hij h0, MvPolynomial.C_apply,
    KLRAlgebra.evalTwo_monomial]
  simp [Algebra.algebraMap_eq_smul_one]

/-- The right side of the double crossing of neighbouring colours. -/
theorem Fits.evalTwo_near (hij : i ≠ j) (h0 : h i (α j) ≠ 0) (x y : A) :
    KLRAlgebra.evalTwo (Q j i) 1 y x = t i j • x + t j i • y := by
  rw [hF.near hij.symm (hF.symm i j ▸ h0), MvPolynomial.C_mul_X_eq_monomial,
    MvPolynomial.C_mul_X_eq_monomial, KLRAlgebra.evalTwo_add, KLRAlgebra.evalTwo_monomial,
    KLRAlgebra.evalTwo_monomial]
  simp [Units.smul_def, add_comm]

/-- The correction of the braid relation for neighbouring colours. -/
theorem Fits.divDiff_near (h0 : h i (α j) < 0) (x y z : A) :
    KLRAlgebra.divDiff (Q i j) 1 x y z = algebraMap k A (t i j) := by
  rw [hF.near (fun e => by subst e; have := hF.two i; omega) h0.ne,
    MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.C_mul_X_eq_monomial, KLRAlgebra.divDiff_add,
    KLRAlgebra.divDiff_monomial, KLRAlgebra.divDiff_monomial]
  simp [Algebra.algebraMap_eq_smul_one]

/-- There is no correction of the braid relation for other colours. -/
theorem Fits.divDiff_far (h0 : 0 ≤ h i (α j)) (x y z : A) :
    KLRAlgebra.divDiff (Q i j) 1 x y z = 0 := by
  rcases eq_or_ne i j with rfl | hij
  · simp [hF.zero, KLRAlgebra.divDiff]
  · rw [hF.far hij ((hF.eq_zero_or hij).resolve_right fun e => by omega), MvPolynomial.C_apply,
      KLRAlgebra.divDiff_monomial]
    simp

end Fits

/-- A relation of `KacMoody.U` that is drawn as a relation of Cautis and Lauda. -/
theorem subst_incl_mem {lam : X} {x y : List (Letter I)}
    {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hρ : ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y)
    {m n : PreCell k (Letter I) (Piece I × X)} (hr : Rel k α h t lam x y m n)
    (e : subst (incl k) ρ = m - n) : subst (incl k) ρ ∈ clIdeal α h t lam x y :=
  mem_ideal_of_mem ⟨m, n, hr, e⟩ (subst_mem_cells incl_mem_cells hρ)

theorem subst_incl_coreRel (hF : Fits α h Q t) {lam : X} {x y : List (Letter I)}
    {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))} (hρ : ρ ∈ coreRel k α Q lam x y) :
    subst (incl k) ρ ∈ clIdeal α h t lam x y := by
  have hc := coreRel_subset_cells (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) Q lam x y
    hρ
  rcases hρ with
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, hil, rfl, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩
  · rcases eq_or_ne i j with rfl | hij
    · exact subst_incl_mem hc (.double_self i) (by simp [hF.zero])
    · rcases eq_or_ne (h i (α j)) 0 with h0 | h0
      · exact subst_incl_mem hc (.double_far i j hij h0) (by simp [hF.evalTwo_far hij h0])
      · exact subst_incl_mem hc (.double_near i j hij h0)
          (by simp [hF.evalTwo_near hij h0, Units.smul_def])
  · exact subst_incl_mem hc (.dot_cross i j hij) (by simp)
  · exact subst_incl_mem hc (.cross_dot i j hij) (by simp)
  · exact subst_incl_mem hc (.dot_cross_self i) (by simp)
  · rw [← neg_mem_iff, ← map_neg]
    exact subst_incl_mem (neg_mem hc) (.cross_dot_self i) (by simp; abel)
  · exact subst_incl_mem hc (.braid i j l fun e => hil e.1) (by simp)
  · rcases lt_or_ge (h i (α j)) 0 with h0 | h0
    · exact subst_incl_mem hc (.braid_near i j h0) (by simp [hF.divDiff_near h0])
    · exact subst_incl_mem hc (.braid i j i fun e => h0.not_gt e.2) (by simp [hF.divDiff_far h0])
  · exact subst_incl_mem hc (.zigzagE i) (by simp)
  · exact subst_incl_mem hc (.zigzagF i) (by simp)

theorem dotF_sub_left_mem (lam : X) (i : I) :
    layer k α lam [] (.dotF i) [] -
      (layer k α lam [] (.cupFE i) [(-1, i)] * layer k α lam [(-1, i)] (.dotE i) [(-1, i)] *
        layer k α lam [(-1, i)] (.capEF i) []) ∈ clIdeal α h t lam [(-1, i)] [(-1, i)] :=
  sub_mem_clIdeal (.dotF_left i) (layer_mem_cells lam [] (.dotF i) [])
    (mul_mem_cells (mul_mem_cells (layer_mem_cells lam [] (.cupFE i) [(-1, i)])
      (layer_mem_cells lam [(-1, i)] (.dotE i) [(-1, i)]))
      (layer_mem_cells lam [(-1, i)] (.capEF i) []))

theorem dotF_sub_right_mem (lam : X) (i : I) :
    layer k α lam [] (.dotF i) [] -
      (layer k α lam [(-1, i)] (.cupEF i) [] * layer k α lam [(-1, i)] (.dotE i) [(-1, i)] *
        layer k α lam [] (.capFE i) [(-1, i)]) ∈ clIdeal α h t lam [(-1, i)] [(-1, i)] :=
  sub_mem_clIdeal (.dotF_right i) (layer_mem_cells lam [] (.dotF i) [])
    (mul_mem_cells (mul_mem_cells (layer_mem_cells lam [(-1, i)] (.cupEF i) [])
      (layer_mem_cells lam [(-1, i)] (.dotE i) [(-1, i)]))
      (layer_mem_cells lam [] (.capFE i) [(-1, i)]))

theorem crossF_sub_left_mem (lam : X) (i j : I) :
    layer k α lam [] (.crossF i j) [] -
      ((t i j)⁻¹ : kˣ) • (layer k α lam [] (.cupFE j) [(-1, i), (-1, j)] *
        layer k α lam [(-1, j)] (.cupFE i) [(1, j), (-1, i), (-1, j)] *
        layer k α lam [(-1, j), (-1, i)] (.crossE i j) [(-1, i), (-1, j)] *
        layer k α lam [(-1, j), (-1, i), (1, j)] (.capEF i) [(-1, j)] *
        layer k α lam [(-1, j), (-1, i)] (.capEF j) []) ∈
      clIdeal α h t lam [(-1, i), (-1, j)] [(-1, j), (-1, i)] :=
  sub_mem_clIdeal (.crossF_left i j) (layer_mem_cells lam [] (.crossF i j) [])
    (Submodule.smul_mem _ _ (mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
      (layer_mem_cells lam [] (.cupFE j) [(-1, i), (-1, j)])
      (layer_mem_cells lam [(-1, j)] (.cupFE i) [(1, j), (-1, i), (-1, j)]))
      (layer_mem_cells lam [(-1, j), (-1, i)] (.crossE i j) [(-1, i), (-1, j)]))
      (layer_mem_cells lam [(-1, j), (-1, i), (1, j)] (.capEF i) [(-1, j)]))
      (layer_mem_cells lam [(-1, j), (-1, i)] (.capEF j) [])))

theorem crossF_sub_right_mem (lam : X) (i j : I) :
    layer k α lam [] (.crossF i j) [] -
      ((t j i)⁻¹ : kˣ) • (layer k α lam [(-1, i), (-1, j)] (.cupEF i) [] *
        layer k α lam [(-1, i), (-1, j), (1, i)] (.cupEF j) [(-1, i)] *
        layer k α lam [(-1, i), (-1, j)] (.crossE i j) [(-1, j), (-1, i)] *
        layer k α lam [(-1, i)] (.capFE j) [(1, i), (-1, j), (-1, i)] *
        layer k α lam [] (.capFE i) [(-1, j), (-1, i)]) ∈
      clIdeal α h t lam [(-1, i), (-1, j)] [(-1, j), (-1, i)] :=
  sub_mem_clIdeal (.crossF_right i j) (layer_mem_cells lam [] (.crossF i j) [])
    (Submodule.smul_mem _ _ (mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
      (layer_mem_cells lam [(-1, i), (-1, j)] (.cupEF i) [])
      (layer_mem_cells lam [(-1, i), (-1, j), (1, i)] (.cupEF j) [(-1, i)]))
      (layer_mem_cells lam [(-1, i), (-1, j)] (.crossE i j) [(-1, j), (-1, i)]))
      (layer_mem_cells lam [(-1, i)] (.capFE j) [(1, i), (-1, j), (-1, i)]))
      (layer_mem_cells lam [] (.capFE i) [(-1, j), (-1, i)])))

theorem subst_incl_rel {lam : X} {x y : List (Letter I)}
    {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hρ : ρ ∈ Checks.CautisLauda.rel α h t lam x y)
    (hc : ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y) :
    subst (incl k) ρ ∈ clIdeal α h t lam x y := by
  rcases hρ with
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl⟩ |
    ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ |
    ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩
  · exact subst_incl_mem hc (.zagzigE i) (by simp)
  · exact subst_incl_mem hc (.zagzigF i) (by simp)
  · have e := sub_mem (dotF_sub_right_mem (k := k) (α := α) (h := h) (t := t) lam i)
      (dotF_sub_left_mem lam i)
    rw [sub_sub_sub_cancel_left] at e
    simpa using e
  · have e := sub_mem (crossF_sub_right_mem (k := k) (α := α) (h := h) (t := t) lam i j)
      (crossF_sub_left_mem lam i j)
    rw [sub_sub_sub_cancel_left] at e
    simpa [Units.smul_def] using e
  · exact subst_incl_mem hc (.cw_neg i m hm) (by simp)
  · exact subst_incl_mem hc (.cw_zero i m hm) (by simp)
  · exact subst_incl_mem hc (.ccw_neg i m hm) (by simp)
  · exact subst_incl_mem hc (.ccw_zero i m hm) (by simp)
  · exact subst_incl_mem hc (.mixedEF i j hij) (by simp)
  · exact subst_incl_mem hc (.mixedFE j i hij.symm) (by simp)
  · rw [map_add, subst_incl_sum_right]
    simpa [curlRight] using curlRight_add_mem lam i
  · rw [map_sub, subst_incl_sum_left]
    simpa [curlLeft] using curlLeft_sub_mem lam i
  · refine subst_incl_mem hc (.idEF i) ?_
    rw [map_sub, subst_incl_sum_EF]
    simp
    abel
  · refine subst_incl_mem hc (.idFE i) ?_
    rw [map_sub, subst_incl_sum_FE]
    simp
    abel

/-- The diagram of `KacMoody.U` for each piece: the dots and crossings of downward strands are the
rotated dots and crossings of upward strands. -/
def back (α : I → X) (t : I → I → kˣ) :
    Piece I × X → PreCell k (Letter I) (Gen I X (LeftGen I X))
  | (.dotE i, lam) => gen k α lam [] (Gen.dot i) []
  | (.dotF i, lam) => gen k α lam [] (Gen.unit i) [(-1, i)] *
      gen k α lam [(-1, i)] (Gen.dot i) [(-1, i)] * gen k α lam [(-1, i)] (Gen.counit i) []
  | (.crossE i j, lam) => gen k α lam [] (Gen.cross i j) []
  | (.crossF i j, lam) => (((t i j)⁻¹ : kˣ) : k) •
      (gen k α lam [] (Gen.unit j) [(-1, i), (-1, j)] *
        gen k α lam [(-1, j)] (Gen.unit i) [(1, j), (-1, i), (-1, j)] *
        gen k α lam [(-1, j), (-1, i)] (Gen.cross i j) [(-1, i), (-1, j)] *
        gen k α lam [(-1, j), (-1, i), (1, j)] (Gen.counit i) [(-1, j)] *
        gen k α lam [(-1, j), (-1, i)] (Gen.counit j) [])
  | (.cupFE i, lam) => gen k α lam [] (Gen.unit i) []
  | (.cupEF i, lam) => gen k α lam [] (Gen.lunit i) []
  | (.capFE i, lam) => gen k α lam [] (Gen.lcounit i) []
  | (.capEF i, lam) => gen k α lam [] (Gen.counit i) []

/-- The diagram of a piece goes between the words of the piece. -/
theorem back_mem_cells (g : Piece I × X) :
    back α t g ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) g.2 g.1.dom
      g.1.cod := by
  obtain ⟨p | p | p | p | p | p | p | p, lam⟩ := g
  · exact gen_dot_mem_cells lam [] _ []
  · exact mul_mem_cells (mul_mem_cells (gen_unit_mem_cells lam [] _ [_])
      (gen_dot_mem_cells lam [_] _ [_])) (gen_counit_mem_cells lam [_] _ [])
  · exact gen_cross_mem_cells lam [] _ _ []
  · exact Submodule.smul_mem _ _ (mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
      (gen_unit_mem_cells lam [] _ [_, _]) (gen_unit_mem_cells lam [_] _ [_, _, _]))
      (gen_cross_mem_cells lam [_, _] _ _ [_, _])) (gen_counit_mem_cells lam [_, _, _] _ [_]))
      (gen_counit_mem_cells lam [_, _] _ []))
  · exact gen_unit_mem_cells lam [] _ []
  · exact gen_lunit_mem_cells lam [] _ []
  · exact gen_lcounit_mem_cells lam [] _ []
  · exact gen_counit_mem_cells lam [] _ []

/-- Drawing a diagram of `KacMoody.U` and reading it back does nothing. -/
theorem subst_back_incl (m : PreCell k (Letter I) (Gen I X (LeftGen I X))) :
    subst (back α t) (subst (incl k) m) = m := by
  refine DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun l => ?_) :
    (subst (back α t)).comp (subst (incl k)) = AlgHom.id k _) m
  obtain ⟨u, ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩, v⟩ := l <;>
    simp [incl, ofGen, back, gen, Gen.dot, Gen.cross, Gen.unit, Gen.counit, Gen.lunit, Gen.lcounit,
      Gen.extra]

/-- The relations of `KacMoody.U` in the normalisation of Cautis and Lauda. -/
abbrev catIdeal (α : I → X) (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (t : I → I → kˣ)
    (lam : X) (x y : List (Letter I)) :
    Submodule k (PreCell k (Letter I) (Gen I X (LeftGen I X))) :=
  ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
    (fun lam x y => coreRel k α Q lam x y ∪ Checks.CautisLauda.rel α h t lam x y) lam x y

/-- A relation of Cautis and Lauda that draws a relation of `KacMoody.U`. -/
theorem subst_back_mem {lam : X} {x y : List (Letter I)} {r : PreCell k (Letter I) (Piece I × X)}
    (hr : r ∈ cells k (act α) Prod.snd (fun g : Piece I × X => g.1.dom) (fun g => g.1.cod) lam x y)
    {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hρ : ρ ∈ coreRel k α Q lam x y ∪ Checks.CautisLauda.rel α h t lam x y)
    (e : subst (incl k) ρ = r) : subst (back α t) r ∈ catIdeal α h Q t lam x y := by
  have hc := subst_mem_cells (back_mem_cells (t := t)) hr
  subst e
  rw [subst_back_incl] at hc ⊢
  exact mem_ideal_of_mem hρ hc

theorem subst_back_rel (hF : Fits α h Q t) {lam : X} {x y : List (Letter I)}
    {m n : PreCell k (Letter I) (Piece I × X)} (hr : Rel k α h t lam x y m n)
    (hc : m - n ∈ cells k (act α) Prod.snd (fun g : Piece I × X => g.1.dom) (fun g => g.1.cod)
      lam x y) :
    subst (back α t) (m - n) ∈ catIdeal α h Q t lam x y := by
  cases hr with
  | zigzagE i =>
    exact subst_back_mem hc (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, rfl, rfl, rfl⟩))))))))) (by simp)
  | zigzagF i =>
    exact subst_back_mem hc (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨i, rfl, rfl, rfl⟩))))))))) (by simp)
  | zagzigE i => exact subst_back_mem hc (.inr (.inl ⟨i, rfl, rfl, rfl⟩)) (by simp)
  | zagzigF i => exact subst_back_mem hc (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩))) (by simp)
  | dotF_left i =>
    convert (catIdeal α h Q t lam _ _).zero_mem
    simp [layer, back, gen]
  | dotF_right i =>
    refine mem_ideal_of_mem (.inr (.inr (.inr (.inl ⟨i, rfl, rfl, ?_⟩))))
      (subst_mem_cells back_mem_cells hc)
    simp [layer, back, gen]
  | crossF_left i j =>
    convert (catIdeal α h Q t lam _ _).zero_mem
    simp [layer, back, gen, Units.smul_def]
  | crossF_right i j =>
    refine mem_ideal_of_mem (.inr (.inr (.inr (.inr (.inl ⟨i, j, rfl, rfl, ?_⟩)))))
      (subst_mem_cells back_mem_cells hc)
    simp [layer, back, gen, Units.smul_def]
  | double_self i =>
    exact subst_back_mem hc (.inl (.inl ⟨i, i, rfl, rfl, rfl⟩)) (by simp [hF.zero])
  | dot_cross_self i =>
    exact subst_back_mem hc (.inl (.inr (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩))))) (by simp)
  | cross_dot_self i =>
    rw [← neg_mem_iff, ← map_neg]
    exact subst_back_mem (neg_mem hc)
      (.inl (.inr (.inr (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩)))))) (by simp; abel)
  | double_far i j hij ha =>
    exact subst_back_mem hc (.inl (.inl ⟨i, j, rfl, rfl, rfl⟩)) (by simp [hF.evalTwo_far hij ha])
  | double_near i j hij ha =>
    exact subst_back_mem hc (.inl (.inl ⟨i, j, rfl, rfl, rfl⟩))
      (by simp [hF.evalTwo_near hij ha, Units.smul_def])
  | dot_cross i j hij =>
    exact subst_back_mem hc (.inl (.inr (.inl ⟨i, j, hij, rfl, rfl, rfl⟩))) (by simp)
  | cross_dot i j hij =>
    exact subst_back_mem hc (.inl (.inr (.inr (.inl ⟨i, j, hij, rfl, rfl, rfl⟩)))) (by simp)
  | braid i j l hij =>
    rcases eq_or_ne i l with rfl | hil
    · exact subst_back_mem hc (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨i, j, rfl, rfl, rfl⟩)))))))) (by simp [hF.divDiff_far (not_lt.1 fun e => hij ⟨rfl, e⟩)])
    · exact subst_back_mem hc (.inl (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨i, j, l, hil, rfl, rfl, rfl⟩))))))) (by simp)
  | braid_near i j hij =>
    exact subst_back_mem hc (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, j, rfl, rfl, rfl⟩)))))))) (by simp [hF.divDiff_near hij])
  | mixedEF i j hij =>
    exact subst_back_mem hc (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, j, hij, rfl, rfl, rfl⟩)))))))))) (by simp)
  | mixedFE i j hij =>
    exact subst_back_mem hc (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨j, i, hij.symm, rfl, rfl, rfl⟩))))))))))) (by simp)
  | cw_neg i m hm =>
    exact subst_back_mem hc (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, m, hm, rfl, rfl, rfl⟩))))))
      (by simp)
  | cw_zero i m hm =>
    exact subst_back_mem hc (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, m, hm, rfl, rfl, rfl⟩))))))) (by simp)
  | ccw_neg i m hm =>
    exact subst_back_mem hc (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, m, hm, rfl, rfl, rfl⟩)))))))) (by simp)
  | ccw_zero i m hm =>
    exact subst_back_mem hc (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, m, hm, rfl, rfl, rfl⟩))))))))) (by simp)
  | curl_right_pos i hi =>
    refine subst_back_mem hc (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, rfl, rfl, rfl⟩)))))))))))) ?_
    rw [map_add, subst_incl_sum_right, dotSplits, if_neg (by omega)]
    simp [curlRight]
  | curl_right_zero i hi =>
    refine subst_back_mem hc (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, rfl, rfl, rfl⟩)))))))))))) ?_
    rw [map_add, subst_incl_sum_right]
    simp [curlRight, dotSplits, cwDeg, hi, KLGraded.inverseCoeff_zero]
  | curl_left_neg i hi =>
    refine subst_back_mem hc (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl ⟨i, rfl, rfl, rfl⟩))))))))))))) ?_
    rw [map_sub, subst_incl_sum_left, dotSplits, if_neg (by omega)]
    simp [curlLeft]
  | curl_left_zero i hi =>
    refine subst_back_mem hc (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl ⟨i, rfl, rfl, rfl⟩))))))))))))) ?_
    rw [map_sub, subst_incl_sum_left]
    simp [curlLeft, dotSplits, ccwDeg, hi, KLGraded.inverseCoeff_zero, -map_add]
  | idEF i =>
    refine subst_back_mem hc (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inl ⟨i, rfl, rfl, rfl⟩)))))))))))))) ?_
    rw [map_sub, subst_incl_sum_EF]
    simp
    abel
  | idFE i =>
    refine subst_back_mem hc (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr ⟨i, rfl, rfl, rfl⟩)))))))))))))) ?_
    rw [map_sub, subst_incl_sum_FE]
    simp
    abel

/-- Drawing a relation of `KacMoody.U` in the normalisation of Cautis and Lauda. -/
theorem subst_incl_mem_clIdeal (hF : Fits α h Q t) {lam : X} {x y : List (Letter I)}
    {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))} (hρ : ρ ∈ catIdeal α h Q t lam x y) :
    subst (incl k) ρ ∈ clIdeal α h t lam x y :=
  subst_mem_ideal incl_mem_cells (fun _ _ _ _ hr hc => hr.elim (subst_incl_coreRel hF)
    fun hr => subst_incl_rel hr hc) hρ

/-- Drawing the diagram of a piece gives the piece back, up to relations. -/
theorem subst_incl_back_sub_mem (g : Piece I × X) :
    subst (incl k) (back α t g) -
        FreeAlgebra.ι k (([] : List (Letter I)), g, ([] : List (Letter I))) ∈
      clIdeal α h t g.2 g.1.dom g.1.cod := by
  obtain ⟨i | i | ⟨i, j⟩ | ⟨i, j⟩ | i | i | i | i, lam⟩ := g
  case dotF =>
    rw [← neg_mem_iff, neg_sub]
    convert dotF_sub_left_mem (k := k) (α := α) (h := h) (t := t) lam i using 1
    · rfl
    · simp [back, layer]
  case crossF =>
    rw [← neg_mem_iff, neg_sub]
    convert crossF_sub_left_mem (k := k) (α := α) (h := h) (t := t) lam i j using 1
    · rfl
    · simp [back, layer, Units.smul_def]
  all_goals
    convert (clIdeal α h t lam _ _).zero_mem
    simp [back, layer]

end Relations

/-- Substituting twice is substituting the substituted generators. -/
theorem subst_subst {L G G' G'' : Type*} (θ : G → PreCell k L G') (θ' : G' → PreCell k L G'')
    (m : PreCell k L G) : subst θ' (subst θ m) = subst (fun g => subst θ' (θ g)) m := by
  refine DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun l => ?_) :
    (subst θ').comp (subst θ) = subst fun g => subst θ' (θ g)) m
  simp [subst_whisk]

section Functor

open Checks.CautisLauda

variable {Q : I → I → MvPolynomial (Fin 2) k} {t : I → I → kˣ} {c : X → I → kˣ}

/-- The diagram of Cautis and Lauda for a generator of `KacMoody.U`: the cup `η'` is multiplied by
the bubble parameter and the cap `ε'` is divided by it. -/
def draw (c : X → I → kˣ) (g : Gen I X (LeftGen I X)) : PreCell k (Letter I) (Piece I × X) :=
  subst (incl k) (scaled (bubbleScale c 1) g)

/-- The diagram of `KacMoody.U` for a piece: the inverse of `draw`. -/
def undraw (α : I → X) (t : I → I → kˣ) (c : X → I → kˣ) (g : Piece I × X) :
    PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  subst (scaled fun g => (bubbleScale c 1 g)⁻¹) (back α t g)

variable [hcQ : Fact (IsBubbleCompatible α h Q c)] (hF : Fits α h Q t)
  (ht : ∀ i j, i ≠ j → (Q i j).coeff (Finsupp.single 0 (-h i (α j)).toNat) = (t i j : k))

include hcQ hF ht

/-- The relations of `KacMoody.U` are drawn as relations of Cautis and Lauda. -/
theorem subst_draw_mem (lam : X) (x y : List (Letter I))
    (ρ : PreCell k (Letter I) (Gen I X (LeftGen I X)))
    (hρ : ρ ∈ coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
    (hc : ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y) :
    subst (draw c) ρ ∈ clIdeal α h t lam x y := by
  rw [show subst (draw c) ρ = subst (incl k) (subst (scaled (bubbleScale c 1)) ρ) from
    (subst_subst _ _ ρ).symm]
  exact subst_incl_mem_clIdeal hF (Checks.CautisLauda.subst_mem_ideal
    (matches_union (add_root hF.scalar_self ht) hF.scalar_self) lam x y ρ hρ hc)

/-- The relations of Cautis and Lauda are read as relations of `KacMoody.U`. -/
theorem subst_undraw_mem (lam : X) (x y : List (Letter I)) (r : PreCell k (Letter I) (Piece I × X))
    (hr : ∃ m n, Rel k α h t lam x y m n ∧ r = m - n)
    (hc : r ∈ cells k (act α) Prod.snd (fun g : Piece I × X => g.1.dom) (fun g => g.1.cod)
      lam x y) :
    subst (undraw α t c) r ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) lam x y := by
  obtain ⟨m, n, hr, rfl⟩ := hr
  rw [show subst (undraw α t c) (m - n) = subst (scaled fun g => (bubbleScale c 1 g)⁻¹)
    (subst (back α t) (m - n)) from (subst_subst _ _ _).symm]
  exact PresentedBicategory.subst_mem_ideal (scaled_mem_cells _)
    (Checks.CautisLauda.subst_mem_ideal fun lam x y =>
      (matches_union (add_root hF.scalar_self ht) hF.scalar_self lam x y).symm)
    (subst_back_rel hF hr hc)

/-- The strict 2-functor from `KacMoody.U` to the 2-category of diagrams of Cautis and Lauda: the
identity on objects and on 1-morphisms, with each generator drawn as the piece of the same kind, the
cup `η'` multiplied by the bubble parameter and the cap `ε'` divided by it. -/
def functor : StrictPseudofunctor (U k α h Q c) (Diagrams k α h t) :=
  substFunctor (draw c) (fun g => subst_mem_cells incl_mem_cells (scaled_mem_cells _ g))
    (subst_draw_mem hF ht)

/-- **The 2-category of diagrams of Cautis and Lauda** is isomorphic to `KacMoody.U`. -/
theorem isIsomorphism_functor : (functor (c := c) hF ht).IsIsomorphism := by
  refine substFunctor_isIsomorphism _ _ _ (undraw α t c)
    (fun g => subst_mem_cells (scaled_mem_cells _) (back_mem_cells g)) (subst_undraw_mem hF ht)
    (fun g => ?_) fun g => ?_
  · have e : subst (undraw α t c) (draw c g) = FreeAlgebra.ι k ([], g, []) := by
      rw [show subst (undraw α t c) (draw c g) = subst (scaled fun g => (bubbleScale c 1 g)⁻¹)
        (subst (back α t) (draw c g)) from (subst_subst _ _ _).symm, draw, subst_back_incl]
      simp [scaled, smul_smul]
    rw [e, sub_self]
    exact Submodule.zero_mem _
  · have e : subst (draw c) (undraw α t c g) = subst (incl k) (back α t g) := by
      rw [show subst (draw c) (undraw α t c g) = subst (incl k) (subst (scaled (bubbleScale c 1))
        (undraw α t c g)) from (subst_subst _ _ _).symm, undraw, subst_scaled, subst_scaled]
      have := rescale_inv_rescale (fun g => (bubbleScale c 1 g)⁻¹) (back α t g)
      simp only [inv_inv] at this
      rw [this]
    rw [e]
    exact subst_incl_back_sub_mem g

end Functor

end FoamCat.CautisLauda
