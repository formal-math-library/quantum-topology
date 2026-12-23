/-
The Kac–Moody 2-categories of two choices of bubble parameters.
-/
import Canon.KacMoody.TwoCategory
import Canon.Lemmas.Bicategory.PresentedRescale
import Canon.Lemmas.KLR.Basic
import Canon.Lemmas.KacMoody.Brundan.InvSeries

/-!
# The Kac–Moody 2-categories of two choices of bubble parameters

Two bubble parameters `c`, `c'` compatible with the same matrix `Q` have a quotient `r = c / c'`
which does not change along the simple roots. Multiplying the unit `η'_{i,λ}` by `r λ i` and the
counit `ε'_{i,λ}` by its inverse sends every relation for `c` to a multiple of a relation for
`c'`, so the two 2-categories differ by this rescaling only.

## Main definitions

* `KacMoody.bubbleScale`: the units of the generators.

## Main statements

* `KacMoody.rescaling_bubbleScale`: the rescaling of the relations.
* `KacMoody.bijective_homMap_bubbleScale`: it is bijective on 2-morphisms.
-/

universe u v w

noncomputable section

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k}

variable (c c' : X → I → kˣ)

/-- The units of the generators that carry the bubble parameters `c` to `c'`: `c λ i / c' λ i` for
`η'_{i,λ}`, its inverse for `ε'_{i,λ}`, and `1` for the other generators. -/
def bubbleScale : Gen I X (LeftGen I X) → kˣ
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, μ))))) => c μ i * (c' μ i)⁻¹
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, μ))))) => (c μ i)⁻¹ * c' μ i
  | _ => 1

omit [AddCommGroup X] in
/-- Exchanging the parameters inverts the units. -/
theorem bubbleScale_inv (g : Gen I X (LeftGen I X)) :
    (bubbleScale c c' g)⁻¹ = bubbleScale c' c g := by
  rcases g with g | g | g | g | g | g <;> simp [bubbleScale, mul_comm]

/-- The quotient `c λ i / c' λ i` of two bubble parameters. -/
def bubbleRatio (lam : X) (i : I) : kˣ :=
  c lam i * (c' lam i)⁻¹

section Generators

variable (lam : X) (u v : List (Letter I)) (i j : I)

/-- A dot is fixed. -/
@[simp]
theorem rescale_bubbleScale_dot :
    rescale (bubbleScale c c') (gen k α lam u (Gen.dot i) v) = gen k α lam u (Gen.dot i) v := by
  simp [gen, bubbleScale, Gen.dot]

/-- A crossing is fixed. -/
@[simp]
theorem rescale_bubbleScale_cross :
    rescale (bubbleScale c c') (gen k α lam u (Gen.cross i j) v) =
      gen k α lam u (Gen.cross i j) v := by
  simp [gen, bubbleScale, Gen.cross]

/-- A unit `η` is fixed. -/
@[simp]
theorem rescale_bubbleScale_unit :
    rescale (bubbleScale c c') (gen k α lam u (Gen.unit i) v) = gen k α lam u (Gen.unit i) v := by
  simp [gen, bubbleScale, Gen.unit]

/-- A counit `ε` is fixed. -/
@[simp]
theorem rescale_bubbleScale_counit :
    rescale (bubbleScale c c') (gen k α lam u (Gen.counit i) v) =
      gen k α lam u (Gen.counit i) v := by
  simp [gen, bubbleScale, Gen.counit]

/-- The image of a unit `η'`. -/
theorem rescale_bubbleScale_lunit :
    rescale (bubbleScale c c') (gen k α lam u (Gen.lunit i) v) =
      ((c (wordAct (act α) v lam) i * (c' (wordAct (act α) v lam) i)⁻¹ : kˣ) : k) •
        gen k α lam u (Gen.lunit i) v := by
  rw [gen, rescale_ι]; rfl

/-- The image of a counit `ε'`. -/
theorem rescale_bubbleScale_lcounit :
    rescale (bubbleScale c c') (gen k α lam u (Gen.lcounit i) v) =
      (((c (wordAct (act α) v lam) i)⁻¹ * c' (wordAct (act α) v lam) i : kˣ) : k) •
        gen k α lam u (Gen.lcounit i) v := by
  rw [gen, rescale_ι]; rfl

end Generators

variable {c c'}

/-- The quotient of two compatible parameters does not change along a simple root. -/
theorem IsBubbleCompatible.div_add (hc : IsBubbleCompatible α h Q c)
    (hc' : IsBubbleCompatible α h Q c') (μ : X) (i j : I) :
    c (μ + α j) i * (c' (μ + α j) i)⁻¹ = c μ i * (c' μ i)⁻¹ := by
  by_cases hij : i = j
  · subst hij; rw [hc.1, hc'.1]
  · rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul, Units.ext_iff,
      Units.val_mul, Units.val_mul, hc.2 μ i j hij, hc'.2 μ i j hij]
    ring

/-- The quotient of two compatible parameters does not change along a letter. -/
theorem IsBubbleCompatible.div_act (hc : IsBubbleCompatible α h Q c)
    (hc' : IsBubbleCompatible α h Q c') (μ : X) (i : I) (l : Letter I) :
    c (act α l μ) i * (c' (act α l μ) i)⁻¹ = c μ i * (c' μ i)⁻¹ := by
  obtain ⟨s, j⟩ := l
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [act_one, hc.div_add hc']
  · rw [act_neg_one, ← hc.div_add hc' (μ - α j) i j, sub_add_cancel]

/-- The quotient of two compatible parameters does not change along a word. -/
theorem IsBubbleCompatible.div_wordAct (hc : IsBubbleCompatible α h Q c)
    (hc' : IsBubbleCompatible α h Q c') (μ : X) (i : I) (v : List (Letter I)) :
    c (wordAct (act α) v μ) i * (c' (wordAct (act α) v μ) i)⁻¹ = c μ i * (c' μ i)⁻¹ := by
  induction v with
  | nil => rfl
  | cons l v ih => exact (hc.div_act hc' _ i l).trans ih

variable (hc : IsBubbleCompatible α h Q c) (hc' : IsBubbleCompatible α h Q c') (lam : X) (i : I)

include hc hc'

/-- A unit `η'` is multiplied by the quotient at the base weight. -/
theorem rescale_lunit (u v : List (Letter I)) :
    rescale (bubbleScale c c') (gen k α lam u (Gen.lunit i) v) =
      ((bubbleRatio c c' lam i : kˣ) : k) • gen k α lam u (Gen.lunit i) v := by
  rw [rescale_bubbleScale_lunit, hc.div_wordAct hc', bubbleRatio]

/-- A counit `ε'` is divided by the quotient at the base weight. -/
theorem rescale_lcounit (u v : List (Letter I)) :
    rescale (bubbleScale c c') (gen k α lam u (Gen.lcounit i) v) =
      (((bubbleRatio c c' lam i)⁻¹ : kˣ) : k) • gen k α lam u (Gen.lcounit i) v := by
  rw [rescale_bubbleScale_lcounit, bubbleRatio, ← hc.div_wordAct hc' lam i v, mul_inv_rev, inv_inv,
    mul_comm]

/-- A clockwise bubble is multiplied by the quotient. -/
theorem rescale_bubbleCW (m : ℕ) :
    rescale (bubbleScale c c') (bubbleCW k α lam i m) =
      ((bubbleRatio c c' lam i : kˣ) : k) • bubbleCW k α lam i m := by
  simp [bubbleCW, rescale_lunit hc hc']

/-- A counterclockwise bubble is divided by the quotient. -/
theorem rescale_bubbleCCW (m : ℕ) :
    rescale (bubbleScale c c') (bubbleCCW k α lam i m) =
      (((bubbleRatio c c' lam i)⁻¹ : kˣ) : k) • bubbleCCW k α lam i m := by
  simp [bubbleCCW, rescale_lcounit hc hc']

omit hc hc' in
/-- The inverse of a series with its coefficients multiplied by `r⁻¹`. -/
theorem invSeries_smul {B : Type*} [Ring B] [Algebra k B] {b b' : k} (r : kˣ)
    (hb : b = (r : k) * b') (q : ℕ → B) (n a : ℕ) :
    invSeries k b (fun m => ((r⁻¹ : kˣ) : k) • q m) n a = (r : k) • invSeries k b' q n a := by
  induction n generalizing a with
  | zero => simp [invSeries_zero]
  | succ n ih =>
    rw [invSeries_succ, invSeries_succ]
    rcases eq_or_ne a n with rfl | ha
    · simp only [Function.update_self]
      split_ifs
      · rw [Algebra.smul_def, ← map_mul, hb]
      · rw [smul_neg, hb, smul_smul]
        refine congrArg Neg.neg (congrArg _ (Finset.sum_congr rfl fun x _ => ?_))
        rw [← hb, ih, smul_mul_smul_comm, Units.mul_inv, one_smul]
    · simp only [Function.update_of_ne ha, ih]

/-- A clockwise bubble, real or fake, is multiplied by the quotient. -/
theorem rescale_cwBubble (a : ℕ) :
    rescale (bubbleScale c c') (cwBubble k α h c lam i a) =
      ((bubbleRatio c c' lam i : kˣ) : k) • cwBubble k α h c' lam i a := by
  unfold cwBubble
  split_ifs
  · exact rescale_bubbleCW hc hc' lam i _
  · rw [map_invSeries, funext fun b => rescale_bubbleCCW hc hc' lam i
      (-h i lam - 1 + (b : ℕ)).toNat]
    refine invSeries_smul _ ?_ _ _ _
    rw [bubbleRatio, ← Units.val_mul, inv_mul_cancel_right]

/-- A counterclockwise bubble, real or fake, is divided by the quotient. -/
theorem rescale_ccwBubble (a : ℕ) :
    rescale (bubbleScale c c') (ccwBubble k α h c lam i a) =
      (((bubbleRatio c c' lam i)⁻¹ : kˣ) : k) • ccwBubble k α h c' lam i a := by
  unfold ccwBubble
  split_ifs
  · exact rescale_bubbleCCW hc hc' lam i _
  · rw [map_invSeries, funext fun a => rescale_bubbleCW hc hc' lam i
      (h i lam - 1 + (a : ℕ)).toNat, ← inv_inv (bubbleRatio c c' lam i), inv_inv
      (bubbleRatio c c' lam i)⁻¹]
    refine invSeries_smul _ ?_ _ _ _
    rw [bubbleRatio, ← Units.val_mul, mul_inv_rev, inv_inv, mul_right_comm, mul_inv_cancel,
      one_mul]

omit hc hc' in
/-- The sideways crossing `σ` is fixed. -/
theorem rescale_sigma_eq (j : I) :
    rescale (bubbleScale c c') (sigma k α lam i j : PreCell k (Letter I) (Gen I X (LeftGen I X))) =
      sigma k α lam i j := by
  simp [sigma]

/-- The sideways crossing `σ'` is fixed. -/
theorem rescale_sigma'_eq (j : I) :
    rescale (bubbleScale c c') (sigma' k α lam i j) = sigma' k α lam i j := by
  simp only [sigma', map_mul, rescale_bubbleScale_cross, rescale_lunit hc hc',
    rescale_lcounit hc hc', smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- The relations for `c` go to multiples of the relations for `c'`. -/
theorem rescaling_bubbleScale :
    Rescaling (bubbleScale c c')
      (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c' lam x y) := by
  intro lam x y ρ hρ
  rcases hρ with hρ | hρ
  · refine ⟨1, ρ, .inl hρ, ?_⟩
    rw [Units.val_one, one_smul]
    rcases hρ with
      ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, hil, rfl, rfl, rfl⟩ |
      ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ <;>
      simp [KLRAlgebra.map_evalTwo, KLRAlgebra.map_divDiff]
  rcases hρ with
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl⟩ |
    ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ |
    ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩
  · refine ⟨1, _, .inr (.inl ⟨i, rfl, rfl, rfl⟩), ?_⟩
    simp [rescale_lunit hc hc', rescale_lcounit hc hc', smul_smul]
  · refine ⟨1, _, .inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩)), ?_⟩
    simp [rescale_lunit hc hc', rescale_lcounit hc hc', smul_smul]
  · refine ⟨1, _, .inr (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩))), ?_⟩
    simp [rescale_lunit hc hc', rescale_lcounit hc hc', smul_smul]
  · refine ⟨1, _, .inr (.inr (.inr (.inr (.inl ⟨i, j, rfl, rfl, rfl⟩)))), ?_⟩
    simp only [map_sub, map_mul, rescale_bubbleScale_cross, rescale_bubbleScale_unit,
      rescale_bubbleScale_counit, rescale_lunit hc hc', rescale_lcounit hc hc', smul_mul_assoc,
      mul_smul_comm, smul_smul, Units.val_one, one_smul, ← Units.val_mul]
    rw [inv_mul_cancel_left, inv_mul_cancel, Units.val_one, one_smul]
  · refine ⟨bubbleRatio c c' lam i, _,
      .inr (.inr (.inr (.inr (.inr (.inl ⟨i, m, hm, rfl, rfl, rfl⟩))))), ?_⟩
    exact rescale_bubbleCW hc hc' lam i m
  · refine ⟨bubbleRatio c c' lam i, _,
      .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, m, hm, rfl, rfl, rfl⟩)))))), ?_⟩
    rw [map_sub, rescale_bubbleCW hc hc', AlgHom.commutes, smul_sub, Algebra.smul_def _
      (algebraMap k _ _), ← map_mul, ← Units.val_mul, bubbleRatio, inv_mul_cancel_right]
  · refine ⟨(bubbleRatio c c' lam i)⁻¹, _,
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, m, hm, rfl, rfl, rfl⟩))))))), ?_⟩
    exact rescale_bubbleCCW hc hc' lam i m
  · refine ⟨(bubbleRatio c c' lam i)⁻¹, _,
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, m, hm, rfl, rfl, rfl⟩)))))))), ?_⟩
    rw [map_sub, rescale_bubbleCCW hc hc', AlgHom.commutes, smul_sub, Algebra.smul_def _
      (algebraMap k _ _), ← map_mul, ← Units.val_mul, bubbleRatio, mul_inv_rev, inv_inv,
      mul_right_comm, mul_inv_cancel, one_mul]
  · refine ⟨1, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, j, hij, rfl, rfl, rfl⟩))))))))), ?_⟩
    simp [rescale_sigma_eq, rescale_sigma'_eq hc hc']
  · refine ⟨1, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, j, hij, rfl, rfl, rfl⟩)))))))))), ?_⟩
    simp [rescale_sigma_eq, rescale_sigma'_eq hc hc']
  · refine ⟨bubbleRatio c c' lam i, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩))))))))))), ?_⟩
    simp [rescale_lunit hc hc', rescale_cwBubble hc hc', rescale_whisk, Finset.smul_sum, smul_add]
  · refine ⟨(bubbleRatio c c' lam i)⁻¹, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩)))))))))))), ?_⟩
    simp [rescale_lcounit hc hc', rescale_ccwBubble hc hc', rescale_whisk, Finset.smul_sum,
      smul_sub, bubbleRatio, hc.div_add hc']
  · refine ⟨1, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl ⟨i, rfl, rfl, rfl⟩))))))))))))), ?_⟩
    simp [rescale_sigma_eq, rescale_sigma'_eq hc hc', rescale_lunit hc hc',
      rescale_ccwBubble hc hc', smul_smul]
  · refine ⟨1, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr ⟨i, rfl, rfl, rfl⟩))))))))))))), ?_⟩
    simp [rescale_sigma_eq, rescale_sigma'_eq hc hc', rescale_lcounit hc hc',
      rescale_cwBubble hc hc', smul_smul]

/-- Rescaling from `c` to `c'` and back fixes every 2-morphism. -/
theorem homMap_bubbleScale_homMap {x y : List (Letter I)}
    (φ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) lam x y) :
    (rescaling_bubbleScale hc' hc).homMap lam x y
      ((rescaling_bubbleScale hc hc').homMap lam x y φ) = φ := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk φ
  refine Hom₂.mk_congr ?_
  show rescale (bubbleScale c' c) (rescale (bubbleScale c c') m) = m
  rw [← funext (bubbleScale_inv c c'), rescale_inv_rescale]

/-- The rescaling is bijective on 2-morphisms. -/
theorem bijective_homMap_bubbleScale (x y : List (Letter I)) :
    Function.Bijective ((rescaling_bubbleScale hc hc').homMap (act := act α)
      (reg := Gen.reg leftReg) (dom := Gen.dom leftDom) (cod := Gen.cod leftCod) lam x y) :=
  Function.bijective_iff_has_inverse.2 ⟨(rescaling_bubbleScale hc' hc).homMap lam x y,
    homMap_bubbleScale_homMap hc hc' lam, homMap_bubbleScale_homMap hc' hc lam⟩

end KacMoody
