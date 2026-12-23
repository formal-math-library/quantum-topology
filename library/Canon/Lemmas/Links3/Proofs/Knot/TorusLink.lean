import Canon.Bridge.Proofs.Knot.Families.TorusLink
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TorusKnotSwap

/-!
# Torus links on the torus of revolution and on the Clifford torus

Some proofs draw the torus link `T(p, q)` in `ℝ³`, on a torus of revolution, where the first index
counts the turns along the core (`Canon.Link.torusLink`). The official torus link lies in the
3-sphere, on the Clifford torus. Inverse stereographic projection carries one to the other, up to
isotopy of oriented links.

## Main results

* `Published3.Links.TorusLink.torusLink_agreement`: the torus links of all types `(p, q)` agree.
* `Published3.Links.TorusLink.torusKnot_agreement`: the torus knots of coprime types `(p, q)` agree.
-/

open Real Knot
open scoped Manifold EuclideanSpace

namespace Published3.Links.TorusLink

/-- Equivalent oriented links stay equivalent after reversal of all components. -/
theorem equivalent_reverse {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.Equivalent L') : L.reverse.Equivalent L'.reverse :=
  let ⟨σ, h⟩ := h
  ⟨σ, h.reverse⟩

/-- The torus link `T(p, q)` of the Clifford torus is isotopic to the reverse of `T(q, p)`: a
rotation of `ℂ²` exchanges the two coordinates and conjugates them. -/
theorem torusLink_isotopicB_reverse_swap (p q : ℤ) (h : Int.gcd p q = Int.gcd q p) :
    (torusLink p q).IsotopicB ((torusLink q p).sublink (finCongr h).toEmbedding).reverse := by
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have i1 := (torusLink p q).isotopic_rotate_coordRotation h02 (-(π / 2))
  have i2 := ((torusLink p q).rotate
    (InnerProductGeometry.coordRotation 0 2 h02 (-(π / 2)))).isotopic_rotate_coordRotation h13
    (-(π / 2))
  have i3 := (((torusLink p q).rotate
    (InnerProductGeometry.coordRotation 0 2 h02 (-(π / 2)))).rotate
    (InnerProductGeometry.coordRotation 1 3 h13 (-(π / 2)))).isotopic_rotate_coordRotation h12 π
  refine ((i1.trans i2).trans i3).trans (.of_eq (Link.ext fun i t => Subtype.ext ?_))
  rw [Link.coe_rotate_apply, Link.coe_rotate_apply, Link.coe_rotate_apply]
  show InnerProductGeometry.coordRotation _ _ h12 π
    (InnerProductGeometry.coordRotation _ _ h13 (-(π / 2))
      (InnerProductGeometry.coordRotation _ _ h02 (-(π / 2)) (torusCurve p q i t))) =
    torusCurve q p i (-t)
  simp only [torusCurve, ← h]
  rw [add_comm ((q : ℝ) ^ 2) ((p : ℝ) ^ 2)]
  ext k
  simp only [InnerProductGeometry.coordRotation_apply]
  fin_cases k <;> simp [cos_add, sin_add, cos_sub, sin_sub] <;> ring

/-- **Torus links.** Inverse stereographic projection carries the torus link `T(p, q)` of the torus
of revolution in `ℝ³` to the official torus link `T(p, q)` of the 3-sphere, up to isotopy of
oriented links with unnumbered components. -/
theorem torusLink_agreement (p q : ℤ)
    (e : Fin (Int.gcd p q) ≃ Fin (Canon.Link.torusLink p q).numComponents) :
    (Link.ofPeriodOne (Canon.Link.torusLink p q) e).toSphere.Equivalent (torusLink p q) := by
  have hg : Int.gcd p q = Int.gcd q p := Int.gcd_comm p q
  obtain ⟨K, hK, hK'⟩ := exists_torusLink_eq_toSphere q p
  set C := Link.ofPeriodOne (Canon.Link.torusLink p q) e with hC
  set K₁ := K.sublink (finCongr hg).toEmbedding with hK₁
  have h1 : C.toPeriodOne.IsIsotopic (Canon.Link.torusLink p q) :=
    Canon.Link.isIsotopic_of_curve_eq (Equiv.refl _) e fun i => funext fun t => by
      change (Canon.Link.torusLink p q).curve (e i) ((2 * π)⁻¹ * (2 * π * t)) = _
      rw [inv_mul_cancel_left₀ (by positivity)]
      rfl
  have h2 : K₁.toPeriodOne.IsIsotopic K.toPeriodOne :=
    Canon.Link.isIsotopic_of_curve_eq (Equiv.refl _) (finCongr hg) fun i => rfl
  have h3 : C.Equivalent C.reverse := by
    refine Link.equivalent_of_isIsotopic_toPeriodOne ?_
    rw [Link.toPeriodOne_reverse]
    exact (h1.trans (Canon.Link.torusLink_isIsotopic_reverse p q)).trans h1.reverse.symm
  have h4 : C.Equivalent K₁ :=
    Link.equivalent_of_isIsotopic_toPeriodOne (h1.trans (h2.trans hK').symm)
  have h5 := (torusLink_isotopicB_reverse_swap p q hg).equivalent
  rw [← hK, ← Link.toSphere_sublink, ← Link.toSphere_reverse] at h5
  exact (Link.equivalent_toSphere_iff.2 (h3.trans (equivalent_reverse h4))).trans h5.symm

/-- **Torus knots.** Inverse stereographic projection carries the torus knot `T(p, q)` of the torus
of revolution in `ℝ³` to the official torus knot `T(p, q)` of the 3-sphere, up to isotopy of
oriented knots. -/
theorem torusKnot_agreement (p q : ℤ) (h : IsCoprime p q)
    (e : Fin 1 ≃ Fin (Canon.torusKnot p q h).1.numComponents) :
    (Link.ofPeriodOne (Canon.torusKnot p q h).1 e).toSphere.IsotopicB
      (torusKnot p q (Int.isCoprime_iff_gcd_eq_one.1 h)) := by
  have hg := Int.isCoprime_iff_gcd_eq_one.1 h
  obtain ⟨σ, hσ⟩ := torusLink_agreement p q ((finCongr hg).trans e)
  refine (Link.IsotopicB.of_eq (Link.ext fun i t => ?_)).trans (hσ.component ⟨0, hg ▸ one_pos⟩)
  have : Subsingleton (Fin (Int.gcd p q)) := hg ▸ inferInstanceAs (Subsingleton (Fin 1))
  have hi : e i = ((finCongr hg).trans e) (σ ⟨0, hg ▸ one_pos⟩) :=
    congrArg e (Subsingleton.elim _ _)
  exact congrArg (fun j => stereoInv ((Canon.Link.torusLink p q).curve j ((2 * π)⁻¹ * t))) hi

end Published3.Links.TorusLink
