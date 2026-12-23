/-
Links of `ℝ³` as tangles without arcs in a box.
-/
import Canon.Lemmas.Kontsevich.Link.Picture
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.Lemmas.Tangle.ClosedLink

/-!
# A link as a tangle without arcs

A link of `ℝ³` is moved into an open box by a translation along the first and the third axis and
a positive scaling of the second one; the heights of its points and their complex coordinates
change only in this way, and the link so moved is isotopic to the link.

## Main definitions

* `Kontsevich.toBoxSpace`: the coordinates of `ℝ³` as a triple.
* `Kontsevich.circleLink3`: the closed components of a tangle as a link of `ℝ³`.

## Main statements

* `Kontsevich.exists_boxTangle`: a tangle without arcs whose closed components are a link moved
  into a box; the link of its components is isotopic to the given one.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Kontsevich

/-- The three coordinates of a point of `ℝ³`, as a continuous linear map to triples. -/
def toBoxSpace : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ :=
  (EuclideanSpace.proj 0).prod ((EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2))

/-- The three coordinates of a point of `ℝ³`, evaluated. -/
@[simp]
theorem toBoxSpace_apply (p : EuclideanSpace ℝ (Fin 3)) : toBoxSpace p = (p 0, p 1, p 2) :=
  rfl

/-- Different points have different coordinates. -/
theorem toBoxSpace_injective : Function.Injective toBoxSpace := fun p p' h => by
  simp only [toBoxSpace_apply, Prod.mk.injEq] at h
  ext j
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- The point of `ℝ³` with the coordinates of a triple. -/
def ofBoxSpace : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ),
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)),
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))])

/-- The coordinates of the point with given coordinates. -/
@[simp]
theorem ofBoxSpace_apply (q : ℝ × ℝ × ℝ) :
    ofBoxSpace q = !₂[q.1, q.2.1, q.2.2] := by
  ext j
  fin_cases j <;> rfl

/-- Different triples are different points. -/
theorem ofBoxSpace_injective : Function.Injective ofBoxSpace := fun q q' h => by
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  simp at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- The closed components of a tangle as a link of `ℝ³`. -/
def circleLink3 {a c : ℕ} (T : TangleB a c) : Link3 c :=
  T.circleLink.map ofBoxSpace ofBoxSpace.contDiff.contMDiff ofBoxSpace_injective fun x => by
    rw [mfderiv_eq_fderiv, ofBoxSpace.fderiv]
    exact ofBoxSpace_injective

/-- The components of the link of the closed components of a tangle. -/
theorem circleLink3_apply {a c : ℕ} (T : TangleB a c) (j : Fin c) (t : ℝ) :
    circleLink3 T j t = ofBoxSpace (T.circle j (t / (2 * Real.pi))) := rfl

/-- The points of a link lie within a common distance of the origin. -/
theorem exists_norm_le {k : ℕ} (L : Link3 k) : ∃ R : ℝ, 0 < R ∧ ∀ i t, ‖L i t‖ < R := by
  have h : ∀ i, ∃ R : ℝ, ∀ t, ‖L i t‖ ≤ R := fun i => by
    obtain ⟨R, hR⟩ := ((L.periodic i).compact_of_continuous Real.two_pi_pos.ne'
      (L.contDiff i).continuous).isBounded.exists_norm_le
    exact ⟨R, fun t => hR _ ⟨t, rfl⟩⟩
  choose R hR using h
  refine ⟨∑ i, |R i| + 1, by positivity, fun i t => ?_⟩
  have hsum : |R i| ≤ ∑ j, |R j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (R j)) (Finset.mem_univ i)
  linarith [hR i t, le_abs_self (R i)]

/-- **A link as a tangle without arcs.** A link of `ℝ³`, translated along the first and the
third axis and scaled along the second one by a positive factor, is the list of the closed
components of a tangle without arcs, whose link is isotopic to the given one. -/
theorem exists_boxTangle {k : ℕ} (L : Link3 k) :
    ∃ (T : TangleB 0 k) (A B C : ℝ), 0 < C ∧
      (∀ i t, T.circle i t =
        (L i (2 * Real.pi * t) 0 + A, C * L i (2 * Real.pi * t) 1,
          L i (2 * Real.pi * t) 2 + B)) ∧
      (circleLink3 T).IsotopicB L := by
  obtain ⟨R, hR, hb⟩ := exists_norm_le L
  have hcoord : ∀ i t j, |L i t j| < R := fun i t j =>
    (PiLp.norm_apply_le (L i t) j).trans_lt (hb i t)
  -- the motion, for a coefficient `σ` between `0` and `1`
  set σ := Real.smoothTransition with hσdef
  let m : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun u p =>
    !₂[p 0 + σ u * R, ((1 - σ u) + σ u * R⁻¹) * p 1, p 2 + σ u * R]
  have hpos : ∀ u, 0 < (1 - σ u) + σ u * R⁻¹ := fun u => by
    have h1 : 0 < R⁻¹ := inv_pos.2 hR
    rcases (Real.smoothTransition.le_one u).eq_or_lt with h | h
    · rw [hσdef, h]
      linarith
    · nlinarith [Real.smoothTransition.nonneg u, mul_nonneg (Real.smoothTransition.nonneg u) h1.le]
  have hm : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => m q.1 q.2 := by
    have hs : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => σ q.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hc : ∀ j, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    · exact (hc 0).add (hs.mul contDiff_const)
    · exact ((contDiff_const.sub hs).add (hs.mul contDiff_const)).mul (hc 1)
    · exact (hc 2).add (hs.mul contDiff_const)
  have hm1 : ∀ u, ContDiff ℝ ∞ (m u) := fun u =>
    hm.comp (contDiff_const.prodMk contDiff_id)
  have hinj : ∀ u, Function.Injective (m u) := fun u p p' h => by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) h
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) h
    have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) h
    simp [m] at h0 h1 h2
    ext j
    fin_cases j
    · exact h0
    · exact h1.resolve_right (hpos u).ne'
    · exact h2
  have hderiv : ∀ u (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ), DifferentiableAt ℝ γ t →
      deriv (fun s => m u (γ s)) t = 0 → deriv γ t = 0 := by
    intro u γ t hγ h
    have hj : ∀ j, HasDerivAt (fun s => γ s j) (deriv γ t j) t := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
    have hd : DifferentiableAt ℝ (fun s => m u (γ s)) t :=
      ((hm1 u).differentiable (by simp) _).comp t hγ
    have hz : ∀ j, HasDerivAt (fun s => m u (γ s) j) 0 t := fun j => by
      have := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
      rw [h] at this
      exact this
    ext j
    fin_cases j
    · exact ((hj 0).add_const (σ u * R)).unique (hz 0)
    · have := ((hj 1).const_mul ((1 - σ u) + σ u * R⁻¹)).unique (hz 1)
      exact (mul_eq_zero.1 this).resolve_left (hpos u).ne'
    · exact ((hj 2).add_const (σ u * R)).unique (hz 2)
  let F : ℝ → Link3 k := fun u =>
    Knot.Link.ofContDiff (fun i t => m u (L i t)) (fun i => (hm1 u).comp (L.contDiff i))
      (fun i t => by simp only [L.periodic i t])
      (fun i t h => L.deriv_ne_zero i t
        (hderiv u (L i) t (((L.contDiff i).differentiable (by simp)) t) h))
      (fun i j s t h => L.injective (hinj u h))
  let L' : Knot.Link 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) k :=
    (F 1).map toBoxSpace toBoxSpace.contDiff.contMDiff toBoxSpace_injective fun x => by
      rw [mfderiv_eq_fderiv, toBoxSpace.fderiv]
      exact toBoxSpace_injective
  have hL' : ∀ i t, L' i t = (L i t 0 + R, R⁻¹ * L i t 1, L i t 2 + R) := fun i t => by
    show toBoxSpace (m 1 (L i t)) = _
    simp [m, hσdef]
  have hbox : ∀ i t, L' i t ∈ TangleB.openBox (2 * R) (2 * R) := fun i t => by
    rw [hL']
    have h0 := abs_lt.1 (hcoord i t 0)
    have h1 := abs_lt.1 (hcoord i t 1)
    have h2 := abs_lt.1 (hcoord i t 2)
    refine ⟨by dsimp only; linarith, by dsimp only; linarith, ?_, ?_, by dsimp only; linarith,
      by dsimp only; linarith⟩
    · show -1 < R⁻¹ * L i t 1
      rw [inv_mul_eq_div, lt_div_iff₀ hR]
      linarith
    · show R⁻¹ * L i t 1 < 1
      rw [inv_mul_eq_div, div_lt_iff₀ hR]
      linarith
  refine ⟨TangleB.ofLink (2 * R) (2 * R) (by linarith) (by linarith) L' hbox, R, R, R⁻¹,
    inv_pos.2 hR, fun i t => hL' i (2 * Real.pi * t), ?_⟩
  refine Knot.Link.IsotopicB.symm ⟨F, fun i => ?_, ?_, ?_⟩
  · rw [Knot.Link.contMDiff_prod_iff_contDiff]
    exact hm.comp (contDiff_fst.prodMk ((L.contDiff i).comp contDiff_snd))
  · refine Knot.Link.ext fun i t => ?_
    show m 0 (L i t) = L i t
    ext j
    fin_cases j <;> simp [m, hσdef]
  · refine Knot.Link.ext fun i t => ?_
    rw [circleLink3_apply]
    show m 1 (L i t) = ofBoxSpace (L' i (2 * Real.pi * (t / (2 * Real.pi))))
    rw [show 2 * Real.pi * (t / (2 * Real.pi)) = t by field_simp]
    show m 1 (L i t) = ofBoxSpace (toBoxSpace (m 1 (L i t)))
    ext j
    fin_cases j <;> simp

end Kontsevich

end
