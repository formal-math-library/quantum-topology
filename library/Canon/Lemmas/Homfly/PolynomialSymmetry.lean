/-
The HOMFLY polynomial of mirror images.
-/
import Canon.Knot.SphereMirror
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.Homfly.PolynomialReverse
import Canon.Lemmas.Homfly.PolynomialValues
import Canon.Lemmas.Knot.SkeinTriple.Mirror
import Canon.Lemmas.Knot.SkeinTripleSphere
import Canon.Lemmas.LinkPoly.MortonCromwell.ClosedWords

/-!
# The HOMFLY polynomial of mirror images

The reflection of the space exchanges the two crossings of a skein triple, so `P(L)` of the mirror
image is obtained by the substitution `l ↦ l⁻¹`, `m ↦ -m`.

## Main results

* `Homfly.exists_ringHom_polynomial_sphereMirror`: the polynomial of the mirror image is the
  image of the polynomial under a fixed endomorphism of the ring.
* `Homfly.polynomial_sphereMirror_eq`: links with one polynomial have mirror images with one
  polynomial.
-/

open scoped Manifold
open LaurentPolynomial Knot

namespace Homfly

/-- **Mirror images.**  The HOMFLY polynomial of the mirror image is the image of the polynomial
under one endomorphism of the ring, the substitution `l ↦ l⁻¹`, `m ↦ -m`. -/
theorem exists_ringHom_polynomial_sphereMirror :
    ∃ f : LaurentPolynomial (LaurentPolynomial ℤ) →+* LaurentPolynomial (LaurentPolynomial ℤ),
      ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ),
        polynomial K.sphereMirror = f (polynomial K) := by
  let u : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ := (isUnit_T (R := LaurentPolynomial ℤ) 1).unit
  let f : LaurentPolynomial (LaurentPolynomial ℤ) →+* LaurentPolynomial (LaurentPolynomial ℤ) :=
    eval₂ (C.comp (invert (R := ℤ)).toRingEquiv.toRingHom) (-u)
  have hC : ∀ j : ℤ, f (C (T j)) = C (T (-j)) := fun j => by
    show eval₂ _ _ (C (T j)) = _
    rw [eval₂_C]
    exact congrArg C (invert_T j)
  have hT : f (T 1) = -T 1 := by
    show eval₂ _ _ (T 1) = _
    rw [eval₂_T, zpow_one, Units.val_neg, IsUnit.unit_spec]
  refine ⟨f, fun n K => ?_⟩
  obtain ⟨L, hL⟩ := Knot.Link.exists_isotopic_toSphere K
  suffices hmir : ∀ n L, polynomial (n := n) (Knot.Link.mirror L).toSphere =
      f (polynomial (n := n) L.toSphere) by
    rw [polynomial_eq_of_isotopic hL, ← hmir n L, LinkPoly.MortonCromwell.toSphere_mirror]
    exact polynomial_eq_of_isotopic (LinkPoly.MortonCromwell.isotopic_sphereMirror hL)
  intro n L
  refine Knot.skein_induction_ball
    (Q := fun n L => polynomial (n := n) L.mirror.toSphere = f (polynomial (n := n) L.toSphere))
    (fun n L L' h => ?_) (fun n => ?_) (fun n m Lp Lm L0 hT' h0 => ?_) n L
  · show polynomial (n := n) L.mirror.toSphere = f _ ↔ polynomial (n := n) L'.mirror.toSphere = f _
    rw [polynomial_eq_of_isotopic h.toSphere, polynomial_eq_of_isotopic h.mirror.toSphere]
  · have hu : (unlink (n + 1)).mirror = unlink (n + 1) :=
      Knot.Link.ext fun i t => mirrorMap_eq_self
        (show unlinkCurve i t 2 = 0 by simp [unlinkCurve])
    show polynomial (n := n) (unlink (n + 1)).mirror.toSphere = f _
    rw [hu]
    clear hu
    induction n with
    | zero => rw [unlink_one_eq_unknot, polynomial_unknot, map_one]
    | succ k ih =>
      have e := polynomial_isHomflyPolynomial.unlink_succ k
      rw [inv_inv] at e
      have e' : T 1 * polynomial (n := k + 1) (unlink (k + 1 + 1)).toSphere =
          (C (T (-1)) - C (T 1)) * polynomial (n := k) (unlink (k + 1)).toSphere := e
      have e'' := congrArg f e'
      rw [map_mul, map_mul, map_sub, hC, hC, hT, ← ih, neg_neg] at e''
      refine (isUnit_T 1).mul_left_cancel ?_
      linear_combination e' + e''
  · have hm : IsSkeinTriple (Manifold.Orientation.euclidean 3) Lm.mirror Lp.mirror L0.mirror := by
      obtain ⟨φ, hφ, hpic⟩ := isSkeinTriple_iff_exists_isSkeinTripleIn.1 hT'
      refine isSkeinTriple_neg_iff.1 (isSkeinTriple_iff_exists_isSkeinTripleIn.2
        ⟨fun x => mirrorMap (φ x), ?_, hpic.comp (ψ := φ) (fun _ _ => rfl)
          mirrorMap.contDiff.contMDiff (V := Set.univ) mirrorMap.injective.injOn
          (Set.subset_univ _) (Set.subset_univ _) (Set.subset_univ _) (fun _ _ => rfl)
          (fun _ _ => rfl) fun _ _ => rfl⟩)
      exact hφ.comp_of_preservesAt (c := id) contDiff_id
        (fun x => Manifold.Orientation.preservesAt_id _ x) (fun _ _ => rfl)
        mirrorMap.contDiff.contMDiff (V := Set.univ) mirrorMap.injective.injOn
        (fun y _ => reverses_mirrorMap y) fun _ => Set.mem_univ _
    have e := congrArg f (polynomial_skein_ball (n := n) (m := m) hT'.toSphere)
    have e2 := polynomial_skein_ball (n := n) (m := m) hm.toSphere
    have h0' : polynomial (n := m) L0.mirror.toSphere = f (polynomial (n := m) L0.toSphere) := h0
    rw [map_sub, map_mul, map_mul, map_mul, hC, hC, hT, neg_neg, ← h0'] at e
    show polynomial (n := n) Lp.mirror.toSphere = f _ ↔ polynomial (n := n) Lm.mirror.toSphere = f _
    constructor <;> intro hk <;> rw [← hk] at e
    · exact ((isUnit_T (-1)).map C).mul_left_cancel (by linear_combination e + e2)
    · exact ((isUnit_T 1).map C).mul_left_cancel (by linear_combination -e - e2)

/-- Links with one HOMFLY polynomial have mirror images with one HOMFLY polynomial. -/
theorem polynomial_sphereMirror_eq {n : ℕ}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    (h : polynomial K = polynomial K') :
    polynomial K.sphereMirror = polynomial K'.sphereMirror := by
  obtain ⟨f, hf⟩ := exists_ringHom_polynomial_sphereMirror
  rw [hf, hf, h]

end Homfly
