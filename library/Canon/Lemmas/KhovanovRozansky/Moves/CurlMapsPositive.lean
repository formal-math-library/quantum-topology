import Canon.Lemmas.KhovanovRozansky.Moves.CurlMaps
import Canon.Lemmas.KhovanovRozansky.Moves.CurlPositive
import Canon.Lemmas.KhovanovRozansky.Moves.CurlTopCoeff

/-!
# The maps that split a crossing with a curl: the positive crossing

The positive half of `Canon/Lemmas/KhovanovRozansky/Moves/CurlMaps.lean`, for `n ≥ 1`: the
division is by `x_t - v`, and the coefficient of `tⁿ⁻¹` (`KhovanovRozansky.curlTopCoeff`) splits
off the multiples of `u₂`.  The abstract maps of
`Canon/Lemmas/KhovanovRozansky/Moves/CurlAlgebra.lean` become homomorphisms and homotopies of
graded factorizations over the polynomial ring in the two variables of the boundary.

## Main results

* `KhovanovRozansky.Curl.complexEquiv_double_chiZeroB_curl`: the complex of a positive crossing
  with a curl, over the two variables of the boundary, is equivalent to the factorization of the
  arc with the parity shifted.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

namespace Curl

variable {ι : Type} (n : ℕ) {f : Fin 2 → ι} (hf : Function.Injective f) {t : ι}
  (ht : ∀ x, x ∉ Set.range f ↔ x = t) (hn : 1 ≤ n)

/-- The coefficient of `tⁿ⁻¹` divided by `-(n + 1)`, as a functional for the division by
`t - v`. -/
noncomputable def topCoeff : (loopData n hf ht (MvPolynomial.X 1)).TopCoeff where
  lam := curlTopCoeff n f hf ht
  lam_incl_mul := curlTopCoeff_rename_mul n f hf ht
  lam_g_mul := curlTopCoeff_arcPoly_mul n f hf ht hn
  lam_u₂ := curlTopCoeff_wideEdgeU₂ n hn f hf ht

/-- The map `lam` of `topCoeff` lowers the degree `k` of a polynomial to `k - 2 * (n - 1)`. -/
theorem hasDegree_lam {p : MvPolynomial ι ℚ} {k : ℤ} (hp : HasDegree p k) :
    HasDegree ((topCoeff n hf ht hn).lam p) (k - 2 * ((n : ℤ) - 1)) :=
  hasDegree_curlTopCoeff n f hf ht hn hp

/-- The map `pr` of `topCoeff` sends a polynomial of degree `k` to one of degree `k`. -/
theorem hasDegree_pr {p : MvPolynomial ι ℚ} {k : ℤ} (hp : HasDegree p k) :
    HasDegree ((topCoeff n hf ht hn).pr p) k :=
  hp.sub (((hasDegree_incl n hf ht (hasDegree_lam n hf ht hn hp)).mul
    (hasDegree_u₂ n hf ht)).congr (by ring))

/-- The map `pr` of `topCoeff` sends `0` to `0`. -/
theorem pr_zero : (topCoeff n hf ht hn).pr 0 = 0 := by
  simp [LoopData.TopCoeff.pr]

/-- The inclusion of the shifted factorization of the arc in the factorization of the oriented
resolution, for a positive crossing. -/
noncomputable def posInclHom :
    shiftedArc n ⟶ (boundaryFunctor n hf t).obj
      ((resolutionZero n t (f 1) (f 0) t).gradingShift (1 - n)) :=
  ⟨linOfArc (loopData n hf ht (MvPolynomial.X 1)).posIncl
      (loopData n hf ht (MvPolynomial.X 1)).posIncl_add
      (loopData n hf ht (MvPolynomial.X 1)).posIncl_smul,
    isGradedMap_of_shiftedArc n hf _ 0 0 fun ε j z p0 p1 d0 d1 => by
      rw [add_zero, add_zero]
      exact (isHomogeneous_resolutionZero_iff n f t (1 - n)).mpr
        (vecHomogeneous_degZero n
          (fun h => ⟨rfl, by rw [p1 h, map_zero, mul_zero, neg_zero]⟩)
          (fun h => ⟨by rw [p0 h, map_zero, mul_zero], rfl⟩) (HasDegree.zero _)
          (((hasDegree_u₂ n hf ht).mul (hasDegree_incl n hf ht d1)).neg.congr (by ring))
          (((hasDegree_u₂ n hf ht).mul (hasDegree_incl n hf ht d0)).congr (by ring))
          (HasDegree.zero _)),
    LinearMap.ext fun z =>
      (congrArg _ (shiftedArc_d_apply n hf ht (MvPolynomial.X 1) z)).trans
        ((LoopData.dZero_posIncl _ z).symm.trans
          (resolutionZero_d_apply n hf ht (MvPolynomial.X 1) _).symm)⟩

/-- The projection of the factorization of the oriented resolution onto the shifted
factorization of the arc, for a positive crossing. -/
noncomputable def posProjHom :
    (boundaryFunctor n hf t).obj ((resolutionZero n t (f 1) (f 0) t).gradingShift (1 - n))
      ⟶ shiftedArc n :=
  ⟨linToArc (topCoeff n hf ht hn).proj (topCoeff n hf ht hn).proj_add
      (topCoeff n hf ht hn).proj_smul,
    isGradedMap_of_restrict_of_isHomogeneous hf _ 0 0 fun ε j x hx => by
      rw [add_zero, add_zero]
      have hx' := (isHomogeneous_resolutionZero_iff n f t (1 - n)).mp hx
      obtain ⟨-, d1, d2, -⟩ := hx'.degZero_coords
      refine isHomogeneous_shiftedArc n (fun h => ?_) (fun h => ?_)
        ((hasDegree_lam n hf ht hn d2).congr (by ring))
        ((hasDegree_lam n hf ht hn d1).neg.congr (by ring))
      · show (topCoeff n hf ht hn).lam (x (Sum.inr 0)) = 0
        rw [(hx'.odd h).1, map_zero]
      · show -(topCoeff n hf ht hn).lam (x (Sum.inl 1)) = 0
        rw [(hx'.even h).2, map_zero, neg_zero],
    LinearMap.ext fun x =>
      (congrArg _ (resolutionZero_d_apply n hf ht (MvPolynomial.X 1) x)).trans
        (((topCoeff n hf ht hn).proj_dZero x).trans
          (shiftedArc_d_apply n hf ht (MvPolynomial.X 1) _).symm)⟩

/-- The section of `χ₀` up to homotopy over the polynomial ring of the boundary, for a positive
crossing. -/
noncomputable def posSectHom :
    (boundaryFunctor n hf t).obj ((resolutionOne n t (f 1) (f 0) t).gradingShift (-n))
      ⟶ (boundaryFunctor n hf t).obj
        ((resolutionZero n t (f 1) (f 0) t).gradingShift (1 - n)) :=
  ⟨linRes (topCoeff n hf ht hn).sect (topCoeff n hf ht hn).sect_add
      (topCoeff n hf ht hn).sect_smul,
    isGradedMap_of_restrict_of_isHomogeneous hf _ 0 0 fun ε j y hy => by
      rw [add_zero, add_zero]
      have hy' := (isHomogeneous_resolutionOne_iff n f t (-n)).mp hy
      obtain ⟨d0, d1, d2, d3⟩ := hy'.degOne_coords
      have hc : HasDegree (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) 2 := HasDegree.X 1
      have hq : HasDegree ((loopData n hf ht (MvPolynomial.X 1)).cq
          - (loopData n hf ht (MvPolynomial.X 1)).u₂) (2 * n - 2) :=
        (hasDegree_cq n hf ht).sub (hasDegree_u₂ n hf ht)
      have hdd : HasDegree (y (Sum.inr 0) + (loopData n hf ht (MvPolynomial.X 1)).t
          * y (Sum.inr 1)) (j + 2 * n) :=
        (d2.congr (by ring)).add (((hasDegree_t n hf ht).mul d3).congr (by ring))
      refine GradedFactorization.IsHomogeneous.restrict hf
        ((isHomogeneous_resolutionZero_iff n f t (1 - n)).mpr
        (vecHomogeneous_degZero n (fun h => ?_) (fun h => ?_)
          ((hasDegree_quot n hf ht hc d0).congr (by ring))
          (((hasDegree_pr n hf ht hn d1).congr ?_).sub ((hasDegree_pr n hf ht hn
            ((hasDegree_quot n hf ht hc d0).mul hq)).congr ?_))
          (((hasDegree_pr n hf ht hn d3).neg.congr ?_).add
            ((hasDegree_pr n hf ht hn (hasDegree_quot n hf ht hc hdd)).congr ?_))
          ((hasDegree_quot n hf ht hc hdd).congr (by ring))))
      · obtain ⟨e0, e1⟩ := hy'.even h
        rw [e0, e1, map_zero, zero_mul, pr_zero, sub_zero]
        exact ⟨rfl, rfl⟩
      · obtain ⟨e2, e3⟩ := hy'.odd h
        rw [e2, e3, mul_zero, add_zero, map_zero, pr_zero, neg_zero, add_zero]
        exact ⟨rfl, rfl⟩
      all_goals ring,
    LinearMap.ext fun y =>
      (congrArg _ (resolutionOne_d_apply n hf ht (MvPolynomial.X 1) y)).trans
        (((topCoeff n hf ht hn).sect_dOne rfl y).trans
          (resolutionZero_d_apply n hf ht (MvPolynomial.X 1) _).symm)⟩

/-- The inclusion of the shifted factorization of the arc followed by `χ₀` is homotopic to
zero. -/
theorem homotopic_posInclHom_comp_chiZeroB :
    GradedFactorization.Homotopic
      (posInclHom n hf ht ≫ (boundaryFunctor n hf t).map (chiZeroB n 0 t (f 1) (f 0) t)) 0 :=
  ⟨linOfArc (loopData n hf ht (MvPolynomial.X 1)).posHtpyArc
      (loopData n hf ht (MvPolynomial.X 1)).posHtpyArc_add
      (loopData n hf ht (MvPolynomial.X 1)).posHtpyArc_smul,
    isGradedMap_of_shiftedArc n hf _ 1 (-(n + 1)) fun ε j z p0 p1 d0 d1 =>
      (isHomogeneous_resolutionOne_iff n f t (-n)).mpr
        (vecHomogeneous_degOne n
          (fun h => ⟨by rw [p0 fun e => h (by rw [e]; decide), map_zero, neg_zero], rfl⟩)
          (fun h => ⟨by rw [p1 fun e => h (by rw [e]; decide), map_zero, neg_zero], rfl⟩)
          ((hasDegree_incl n hf ht d0).neg.congr (by ring)) (HasDegree.zero _)
          ((hasDegree_incl n hf ht d1).neg.congr (by ring)) (HasDegree.zero _)),
    LinearMap.ext fun z =>
      (sub_zero _).trans ((chiZeroB_apply n hf ht (MvPolynomial.X 1) _).trans
        ((LoopData.chiZero_posIncl _ z).trans ((add_comm _ _).trans
          (congrArg₂ (· + ·)
            (congrArg _ (shiftedArc_d_apply n hf ht (MvPolynomial.X 1) z).symm)
            (resolutionOne_d_apply n hf ht (MvPolynomial.X 1) _).symm))))⟩

/-- The section followed by `χ₀` is homotopic to the identity. -/
theorem homotopic_posSectHom_comp_chiZeroB :
    GradedFactorization.Homotopic
      (posSectHom n hf ht hn ≫ (boundaryFunctor n hf t).map (chiZeroB n 0 t (f 1) (f 0) t))
      (𝟙 _) :=
  GradedFactorization.Homotopic.symm
    ⟨linRes (topCoeff n hf ht hn).htpy (topCoeff n hf ht hn).htpy_add
        (topCoeff n hf ht hn).htpy_smul,
      isGradedMap_of_restrict_of_isHomogeneous hf _ 1 (-(n + 1)) fun ε j y hy => by
        have hy' := (isHomogeneous_resolutionOne_iff n f t (-n)).mp hy
        obtain ⟨d0, d1, d2, d3⟩ := hy'.degOne_coords
        have hc : HasDegree (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) 2 := HasDegree.X 1
        have hq : HasDegree ((loopData n hf ht (MvPolynomial.X 1)).cq
            - (loopData n hf ht (MvPolynomial.X 1)).u₂) (2 * n - 2) :=
          (hasDegree_cq n hf ht).sub (hasDegree_u₂ n hf ht)
        have hdd : HasDegree (y (Sum.inr 0) + (loopData n hf ht (MvPolynomial.X 1)).t
            * y (Sum.inr 1)) (j + 2 * n) :=
          (d2.congr (by ring)).add (((hasDegree_t n hf ht).mul d3).congr (by ring))
        refine GradedFactorization.IsHomogeneous.restrict hf
          ((isHomogeneous_resolutionOne_iff n f t (-n)).mpr
          (vecHomogeneous_degOne n (fun h => ?_) (fun h => ?_)
            (hasDegree_incl n hf ht (((hasDegree_lam n hf ht hn d3).congr ?_).sub
              ((hasDegree_lam n hf ht hn (hasDegree_quot n hf ht hc hdd)).congr ?_)))
            (HasDegree.zero _)
            (hasDegree_incl n hf ht (((hasDegree_lam n hf ht hn d1).congr ?_).sub
              ((hasDegree_lam n hf ht hn ((hasDegree_quot n hf ht hc d0).mul hq)).congr ?_)))
            (HasDegree.zero _)))
        · obtain ⟨e2, e3⟩ := hy'.odd fun e => h (by rw [e]; decide)
          rw [e2, e3]
          simp
        · obtain ⟨e0, e1⟩ := hy'.even fun e => h (by rw [e]; decide)
          rw [e0, e1]
          simp
        all_goals ring,
      LinearMap.ext fun y =>
        (congrArg (fun v => y - v) (chiZeroB_apply n hf ht (MvPolynomial.X 1) _)).trans
          (((topCoeff n hf ht hn).sub_chiZero_sect rfl y).trans ((add_comm _ _).trans
            (congrArg₂ (· + ·)
              (congrArg _ (resolutionOne_d_apply n hf ht (MvPolynomial.X 1) y).symm)
              (resolutionOne_d_apply n hf ht (MvPolynomial.X 1) _).symm)))⟩

include ht hn in
/-- **The positive curl, `n ≥ 1`.**  Over the two variables of the boundary, the complex of a
positive crossing whose upper left and lower left variables are one variable `t` is equivalent
to the factorization of the arc with the parity shifted, in cohomological degree `0`: the map
`χ₀` is a split surjection up to homotopy, and the factorization of the arc is the complement
of the image of its section. -/
theorem complexEquiv_double_chiZeroB_curl :
    ComplexEquiv
      (((boundaryFunctor n hf t).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (HomologicalComplex.double (chiZeroB n 0 t (f 1) (f 0) t)
          (show (ComplexShape.up ℤ).Rel 0 1 by simp)))
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (shiftedArc n)) := by
  have h₂ : posInclHom n hf ht ≫ posProjHom n hf ht hn = 𝟙 (shiftedArc n) :=
    Subtype.ext (LinearMap.ext fun z => (topCoeff n hf ht hn).proj_posIncl z)
  have h₄ : posProjHom n hf ht hn ≫ posInclHom n hf ht
      + (boundaryFunctor n hf t).map (chiZeroB n 0 t (f 1) (f 0) t) ≫ posSectHom n hf ht hn
        = 𝟙 _ :=
    Subtype.ext (LinearMap.ext fun x =>
      (congrArg (fun v => (loopData n hf ht (MvPolynomial.X 1)).posIncl
          ((topCoeff n hf ht hn).proj x) + (topCoeff n hf ht hn).sect v)
        (chiZeroB_apply n hf ht (MvPolynomial.X 1) x)).trans
        ((topCoeff n hf ht hn).posIncl_proj_add rfl x))
  exact ComplexEquiv.double_of_split_fst (boundaryFunctor n hf t)
    (chiZeroB n 0 t (f 1) (f 0) t) _ (posInclHom n hf ht) (posProjHom n hf ht hn)
    (posSectHom n hf ht hn) (homotopic_posInclHom_comp_chiZeroB n hf ht)
    (h₂ ▸ GradedFactorization.Homotopic.refl _) (homotopic_posSectHom_comp_chiZeroB n hf ht hn)
    (h₄ ▸ GradedFactorization.Homotopic.refl _)

end Curl

end KhovanovRozansky
