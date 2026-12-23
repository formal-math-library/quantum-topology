/-
Zero surgery on the Whitehead link and on its mirror image.
-/
import Canon.Bordism.Reverse
import Canon.Lemmas.Kirby.SurgeryMirror
import Canon.Lemmas.Knot.SphereReflection
import Canon.Lemmas.Lescop.BorromeanSurgery

/-!
# Zero surgery on the Whitehead link and on its mirror image

The closure of `σ₀⁻¹ σ₁ σ₀⁻¹ σ₁ σ₀⁻¹` is a Whitehead link.  Its potential polynomial is the
product of the `x - x⁻¹` of the two components and changes sign with all crossings changed, while
the linking number vanishes.  So Lescop's invariant of the surgery with zero framings, a manifold
with first Betti number two, is `-1`, and with the opposite orientation it is `1`.

## Main results

* `Lescop.exists_isZeta_whiteheadWord`, `Lescop.isZeta_whiteheadMirrorWord`: `ζ = -1` and
  `ζ = 1`.
* `Lescop.exists_isLescopInvariant_whiteheadWord`: a manifold with the invariant `-1` and `1` with
  the orientation reversed.
-/

noncomputable section

open Braid Matrix Diagram
open scoped Manifold

namespace Lescop

variable {R : Type*} [CommRing R]

/-- The word `σ₀⁻¹ σ₁ σ₀⁻¹ σ₁ σ₀⁻¹` on three strands. -/
def whiteheadWord : List (Fin (2 + 1 - 1) × Bool) :=
  [(0, false), (1, true), (0, false), (1, true), (0, false)]

/-- The word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹ σ₀`, every crossing of `whiteheadWord` changed. -/
def whiteheadMirrorWord : List (Fin (2 + 1 - 1) × Bool) :=
  [(0, true), (1, false), (0, true), (1, false), (0, true)]

/-- A product with the matrix of the letter `σ₀`. -/
theorem mul_gapLetter_zero_true (X : Matrix (Fin (2 + 2)) (Fin (2 + 2)) R)
    (T : Fin (2 + 1) → Rˣ) (g c : Fin (2 + 2)) :
    (X * gapLetter (n := 2) (0, true) T) g c = if c = 1 then
      ((T 0)⁻¹ : Rˣ) * X g 0 - ((T 0)⁻¹ : Rˣ) * ((T 1)⁻¹ : Rˣ) * X g 1 +
        ((T 1)⁻¹ : Rˣ) * X g 2 else X g c := by
  by_cases hc : c = 1
  · subst hc
    refine (mul_gapLetter_mid X (0, true) T g).trans ?_
    simp [cornerWeight, aboveUnit, cornerGap, midGap, Burau.lo, Burau.hi,
      show (3 : ZMod 4) ≠ 1 from by decide, show (1 : ZMod 4) ≠ 3 from by decide,
      show (3 : ZMod 4) ≠ 0 from by decide,
      show (3 : ZMod 4) ≠ 2 from by decide, show (1 : ZMod 4) ≠ 0 from by decide]
    linear_combination ((T 0)⁻¹ : Rˣ) * X g 0 * (T 1).inv_mul
  · rw [if_neg hc]
    exact mul_gapLetter_of_ne X (0, true) T hc g

/-- A product with the matrix of the letter `σ₁⁻¹`. -/
theorem mul_gapLetter_one_false (X : Matrix (Fin (2 + 2)) (Fin (2 + 2)) R)
    (T : Fin (2 + 1) → Rˣ) (g c : Fin (2 + 2)) :
    (X * gapLetter (n := 2) (1, false) T) g c = if c = 2 then
      (T 1 : R) * X g 1 - (T 1 : R) * T 2 * X g 2 + (T 2 : R) * X g 3 else X g c := by
  by_cases hc : c = 2
  · subst hc
    refine (mul_gapLetter_mid X (1, false) T g).trans ?_
    simp [cornerWeight, aboveUnit, cornerGap, midGap, Burau.lo, Burau.hi,
      show (3 : ZMod 4) ≠ 1 from by decide, show (1 : ZMod 4) ≠ 3 from by decide,
      show (3 : ZMod 4) ≠ 0 from by decide,
      show (3 : ZMod 4) ≠ 2 from by decide, show (1 : ZMod 4) ≠ 0 from by decide]
    linear_combination (T 2 : R) * X g 3 * (T 1).mul_inv
  · rw [if_neg hc]
    exact mul_gapLetter_of_ne X (1, false) T hc g

/-- The sum at the top of the Whitehead word is `(u - u⁻¹) (v - v⁻¹)²`. -/
theorem topSum_whiteheadWord {K : Type*} [Field K] (u v : Kˣ) :
    topSum whiteheadWord ![u, v, v] 2 =
      (((u : K) - (u⁻¹ : Kˣ)) * ((v : K) - (v⁻¹ : Kˣ))) * ((v : K) - (v⁻¹ : Kˣ)) := by
  rw [topSum_eq_det, show (2 : Fin 3).castSucc = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl,
    det_withColumns_four]
  simp only [whiteheadWord, aboveProd, aboveUnit, coloursBelow_zero, coloursBelow_one, gapMatrix,
    lo_zero, hi_one, show Burau.hi (0 : Fin (2 + 1 - 1)) = (1 : Fin (2 + 1)) from rfl,
    show Burau.lo (1 : Fin (2 + 1 - 1)) = (1 : Fin (2 + 1)) from rfl,
    mul_gapLetter_zero, mul_gapLetter_one, Matrix.sub_apply, Matrix.one_apply, Matrix.cons_val,
    Fin.reduceEq, ↓reduceIte, cond_true, cond_false, Units.val_mul, Units.val_one]
  have hu : (u : K) ≠ 0 := u.ne_zero
  have hv : (v : K) ≠ 0 := v.ne_zero
  simp only [Units.val_inv_eq_inv_val, mul_zero, mul_one, sub_zero,
    add_zero, zero_sub, neg_one_sq]
  field_simp
  ring

/-- With all crossings changed the sum at the top is `-(u - u⁻¹) (v - v⁻¹)²`. -/
theorem topSum_whiteheadMirrorWord {K : Type*} [Field K] (u v : Kˣ) :
    topSum whiteheadMirrorWord ![u, v, v] 2 =
      -((((u : K) - (u⁻¹ : Kˣ)) * ((v : K) - (v⁻¹ : Kˣ)))) * ((v : K) - (v⁻¹ : Kˣ)) := by
  rw [topSum_eq_det, show (2 : Fin 3).castSucc = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl,
    det_withColumns_four]
  simp only [whiteheadMirrorWord, aboveProd, aboveUnit, coloursBelow_zero, coloursBelow_one,
    gapMatrix, lo_zero, hi_one, show Burau.hi (0 : Fin (2 + 1 - 1)) = (1 : Fin (2 + 1)) from rfl,
    show Burau.lo (1 : Fin (2 + 1 - 1)) = (1 : Fin (2 + 1)) from rfl,
    mul_gapLetter_zero_true, mul_gapLetter_one_false, Matrix.sub_apply, Matrix.one_apply,
    Matrix.cons_val, Fin.reduceEq, ↓reduceIte, cond_true, cond_false, Units.val_mul,
    Units.val_one]
  have hu : (u : K) ≠ 0 := u.ne_zero
  have hv : (v : K) ≠ 0 := v.ne_zero
  simp only [Units.val_inv_eq_inv_val, mul_zero, mul_one, sub_zero,
    add_zero, zero_sub, neg_one_sq]
  field_simp
  ring

/-- A closed word on three strands with the cycles `{0}` and `{1, 2}` whose sum at the top is
`s (u - u⁻¹) (v - v⁻¹)²` has the potential polynomial `s` times the product of the `x - x⁻¹`. -/
theorem isPotentialPolynomial_of_topSum_eq (w : List (Fin (2 + 1 - 1) × Bool)) (s : ℤ)
    (h2 : Fintype.card (closureDiagram w).Component = 2)
    (hcyc : (strandPerm w).SameCycle 1 2) (hne : ¬ (strandPerm w).SameCycle 0 2)
    (htop : ∀ {K : Type} [Field K] (u v : Kˣ), topSum w ![u, v, v] 2 =
      ((s : K) * (((u : K) - (u⁻¹ : Kˣ)) * ((v : K) - (v⁻¹ : Kˣ)))) *
        ((v : K) - (v⁻¹ : Kˣ))) :
    IsPotentialPolynomial (closureDiagram w) (closureOrientation w)
      ((s : AddMonoidAlgebra ℤ ((closureDiagram w).Component → ℤ)) *
        ∏ a, ((componentVariable (closureDiagram w) a :
          AddMonoidAlgebra ℤ ((closureDiagram w).Component → ℤ)) -
        ((componentVariable (closureDiagram w) a)⁻¹ :
          (AddMonoidAlgebra ℤ ((closureDiagram w).Component → ℤ))ˣ))) := by
  classical
  obtain ⟨P, lab, hP, -, hiff, h⟩ := exists_closurePotential w (by omega)
  have h12 : lab 1 = lab 2 := (hiff _ _).2 hcyc
  have h02 : lab 0 ≠ lab 2 := fun e => hne ((hiff _ _).1 e)
  have huniv : ({lab 0, lab 2} : Finset _) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair h02, h2])
  convert hP using 1
  symm
  let X := fun q : Fin (2 + 1) => componentVariable (closureDiagram w) (lab q)
  let S := AddMonoidAlgebra ℤ ((closureDiagram w).Component → ℤ)
  let f := algebraMap S (FractionRing S)
  refine mul_right_cancel₀ (componentVariable_sub_inv_ne_zero _ (lab (Fin.last 2))) (h.trans ?_)
  apply IsFractionRing.injective S (FractionRing S)
  change f (topSum w X (Fin.last 2)) = f _
  rw [map_topSum, show (fun q => (X q).map f.toMonoidHom) =
      ![(X 0).map f.toMonoidHom, (X 2).map f.toMonoidHom, (X 2).map f.toMonoidHom] from
      funext fun q => by fin_cases q <;> simp [X, h12]]
  refine (htop _ _).trans ?_
  rw [map_mul, map_mul, map_intCast, ← huniv, Finset.prod_pair h02, map_mul, map_sub, map_sub,
    map_sub]
  rfl

/-- A link with a code whose potential polynomial is `s` times the product of the `x - x⁻¹` and
with two components has `ζ = -s`. -/
theorem isZeta_of_isPotentialPolynomial
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2} {D : PD}
    {o : D.Orientation} (hD : D.IsDiagramOfSphere o L) (s : ℤ)
    (hP : IsPotentialPolynomial D o ((s : AddMonoidAlgebra ℤ (D.Component → ℤ)) *
      ∏ a, ((componentVariable D a : AddMonoidAlgebra ℤ (D.Component → ℤ)) -
        (((componentVariable D a)⁻¹ : (AddMonoidAlgebra ℤ (D.Component → ℤ))ˣ) :
          AddMonoidAlgebra ℤ (D.Component → ℤ))))) :
    IsZeta L (-s) := by
  classical
  refine ⟨D, o, hD, Or.inr ⟨le_rfl, _, hP, ?_⟩⟩
  have hlin : ∀ Q : AddMonoidAlgebra ℤ (D.Component → ℤ),
      mixedDerivative ((s : AddMonoidAlgebra ℤ (D.Component → ℤ)) * Q) =
        s * mixedDerivative Q := fun Q => by
    rw [← zsmul_eq_mul, mixedDerivative, mixedDerivative, AddMonoidAlgebra.coeff_smul,
      Finsupp.sum_smul_index (fun i => by simp), Finsupp.mul_sum]
    simp [mul_assoc]
  rw [hlin, show mixedDerivative (∏ a, ((componentVariable D a :
      AddMonoidAlgebra ℤ (D.Component → ℤ)) - (((componentVariable D a)⁻¹ :
        (AddMonoidAlgebra ℤ (D.Component → ℤ))ˣ) : AddMonoidAlgebra ℤ (D.Component → ℤ)))) = 1
      from mixedDerivative_prod_sub_inv _]
  norm_num

/-- A link with the diagram of the Whitehead word has `ζ = -1`. -/
theorem exists_isZeta_whiteheadWord :
    (∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2, IsClosedBraid whiteheadWord K) ∧
    ∀ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      (closureDiagram whiteheadWord).IsDiagramOfSphere (closureOrientation whiteheadWord) L →
        IsZeta L (-1) := by
  refine ⟨ClosedBraid.exists_isClosedBraid_of_card whiteheadWord (by decide +kernel),
    fun L hL => ?_⟩
  simpa using isZeta_of_isPotentialPolynomial hL 1
    (isPotentialPolynomial_of_topSum_eq whiteheadWord 1 (by decide +kernel) (by decide)
      (by decide) fun u v => by simpa using topSum_whiteheadWord u v)

/-- A link with the diagram of the Whitehead word with all crossings changed has `ζ = 1`. -/
theorem isZeta_whiteheadMirrorWord
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (hL : (closureDiagram whiteheadMirrorWord).IsDiagramOfSphere
      (closureOrientation whiteheadMirrorWord) L) : IsZeta L 1 := by
  simpa using isZeta_of_isPotentialPolynomial hL (-1)
    (isPotentialPolynomial_of_topSum_eq whiteheadMirrorWord (-1) (by decide +kernel)
      (by decide) (by decide) fun u v => by simpa using topSum_whiteheadMirrorWord u v)

/-- A link with a closed code and two components in which the crossings of one component over the
other have the sum zero has, with zero framings, the linking matrix zero. -/
theorem linkingMatrix_eq_zero_of_isClosedBraid {w : List (Fin (2 + 1 - 1) × Bool)}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2} (h : IsClosedBraid w K)
    (h0 : (closureDiagram w).loops = 0)
    (hsum : ∀ d d' : (closureDiagram w).Dart, ¬ (closureDiagram w).componentSetoid d d' →
      (∑ c with (closureDiagram w).componentSetoid
          (c, if (closureDiagram w).oddOver c then 1 else 0) d ∧
        (closureDiagram w).componentSetoid (c, if (closureDiagram w).oddOver c then 0 else 1) d',
          (closureDiagram w).sign (closureOrientation w) c) = 0) :
    K.toSphere.linkingMatrix 0 = 0 := by
  ext i j
  by_cases hij : i = j
  · simp [Knot.Link.linkingMatrix, hij]
  · simp [Knot.Link.linkingMatrix, hij,
      Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere (Knot.Link.IsotopicB.refl _),
      linkingNumber_eq_zero_of_sum_sign_over_eq_zero h.isDiagramOf h0 hsum hij]

/-- **Zero surgery on the Whitehead link.**  Some framed link with two components and linking
matrix zero gives a closed connected oriented manifold `M` with the invariant `-1` whose reverse
has the invariant `1`. -/
theorem exists_isLescopInvariant_whiteheadWord :
    ∃ (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      (M : BordismB.ClosedOrientedManifold 3),
      L.toLink.linkingMatrix L.framing = 0 ∧ Kirby.IsSurgery L M.carrier M.orientation ∧
        IsLescopInvariant M (-1) ∧ IsLescopInvariant M.reverse 1 := by
  obtain ⟨⟨K, hK⟩, hz⟩ := exists_isZeta_whiteheadWord
  let L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
    ⟨K.toSphere, 0⟩
  obtain ⟨M, _, _, _, o, hT2, h⟩ := Kirby.exists_isSurgery_of_intFramedLink L
  have := hT2
  have := h.compactSpace
  have h' := h.mapDiffeo_of_reverses reflectDiffeomorph reflectDiffeomorph_reverses
  have hK' : IsClosedBraid whiteheadMirrorWord K.mirror := hK.mirror
  have hE : L.toLink.linkingMatrix L.framing = 0 :=
    linkingMatrix_eq_zero_of_isClosedBraid hK (by decide +kernel) (by decide +kernel)
  let L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
    ⟨L.toLink.mapDiffeo reflectDiffeomorph, fun i => -L.framing i⟩
  have hL' : L'.toLink = K.mirror.toSphere := (mirror_toSphere_eq_mapDiffeo K).symm
  have hf' : L'.framing = 0 := funext fun i => neg_zero
  have hE' : L'.toLink.linkingMatrix L'.framing = 0 := by
    rw [hL', hf']
    exact linkingMatrix_eq_zero_of_isClosedBraid hK' (by decide +kernel) (by decide +kernel)
  have hsign : ∀ (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      (x : ℚ), L.toLink.linkingMatrix L.framing = 0 →
        x = IsLescopInvariant.ofFormulaValue L x := fun L x hE => by
    rw [IsLescopInvariant.ofFormulaValue, hE, Matrix.map_zero _ Int.cast_zero,
      ← Matrix.diagonal_zero, Matrix.negInertia_diagonal]
    simp
  refine ⟨L, ⟨M, o⟩, hE, h, ⟨2, L, -1, h, ?_, hsign L _ hE⟩, ⟨2, L', 1, h', ?_, hsign L' _ hE'⟩⟩
  · exact (isFormulaValue_iff_isZeta_of_linkingMatrix_eq_zero le_rfl L hE _).2
      (hz _ hK.isDiagramOf.toSphere)
  · refine (isFormulaValue_iff_isZeta_of_linkingMatrix_eq_zero le_rfl L' hE' _).2 ?_
    rw [hL']
    exact isZeta_whiteheadMirrorWord hK'.isDiagramOf.toSphere

end Lescop
