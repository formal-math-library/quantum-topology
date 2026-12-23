import Canon.Knot.DoublyPrimitive.Proofs.ClassOfSurgery
import Canon.Knot.DoublyPrimitive.Proofs.OrientedClass
import Canon.Knot.DoublyPrimitive.Proofs.RealisedList
import Canon.Knot.DoublyPrimitive.Proofs.TorsionIdentity
import Canon.Lemmas.FloerLinks.Greene.TorsionDetermines
import Canon.Lemmas.Links2.Proofs.DualKnot.BergeClass
import Canon.Lemmas.FurtherTheorems.BergeKnots.Proofs.ClassOnList

/-!
# The classes of dual knots and Berge's list

The dual knots of the doubly primitive knots have exactly the classes of Berge's list.  One
direction is Berge's construction, the other one is Greene's theorem.

## Main result

* `Published2.Links.DualKnot.isDoublyPrimitiveClass_iff`
-/

open FloerLinks.Greene Knot Manifold3 Metric Published2.DualKnot Set
open _root_.Greene (IsBergeParameter)
open scoped Manifold ContDiff

namespace Published2.Links.DualKnot

variable {p : ℕ} {k k' : ℤ}

/-- Only the class modulo the order matters. -/
theorem isLensRealised_congr (h : IsLensRealised p k) (hk : k ≡ k' [ZMOD p]) :
    IsLensRealised p k' := by
  obtain ⟨B, T, M, _, _, _, oM, C, a, e, hB, hT, hM, hC, ha, he⟩ := h
  exact ⟨B, T, M, _, _, _, oM, C, a, e, hB, hT, hM, hC, ha, he.congr hk⟩

/-- The exponent `k` of the dual knot of a surgery that gives the lens space `L(p, a)` satisfies
`a k² ≡ ± 1`, and up to its sign and inversion it is on Berge's list. -/
theorem dvd_and_exists_isBergeParameter (hp : 2 ≤ p)
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {C : Link (𝓡 3) M 1} {a : ℤ}
    (hT : T.IsZeroFramed)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(p : ℤ)] ![1] oM)
    (hC : IsSurgeryCore T p oM C) (ha : IsCoprime (p : ℤ) a) (e : M ≃ₜ LensSpace p a)
    (he : HasExponent (LensSpace.mk p a) p a (fun t => e (C 0 t)) k) :
    ((p : ℤ) ∣ a * k ^ 2 + 1 ∨ (p : ℤ) ∣ a * k ^ 2 - 1) ∧ ∃ c : ℤ, IsBergeParameter p c ∧
      ((p : ℤ) ∣ c - k ∨ (p : ℤ) ∣ c + k ∨ (p : ℤ) ∣ c * k - 1 ∨ (p : ℤ) ∣ c * k + 1) := by
  have hp0 : 0 < p := by omega
  obtain ⟨q, π, hqa, hπ, ho, hk⟩ := exists_projection_of_homeomorph hM hp0 ha e
    (C.contMDiff 0).continuous (by simpa using C.periodic 0 0) he
  obtain ⟨Δ, hΔ, -⟩ := Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K
  have hrefl : oM.HomeomorphPreserves oM (Homeomorph.refl M) :=
    Manifold.Orientation.homeomorphPreserves_id _
  obtain ⟨hqk, hid⟩ := exists_torsion_identity K T hT p q hp oM hM oM π hπ ho
    (Homeomorph.refl M) hrefl C hC k hk Δ hΔ.1
  refine ⟨?_, (exists_isBergeParameter_of_surgery hT hp hM ⟨hp0, π, hπ, ho⟩ hrefl hΔ hqk hid).1⟩
  rcases hqa with rfl | rfl
  · exact .inl hqk
  · obtain ⟨w, hw⟩ := hqk
    exact .inr ⟨-w, by linear_combination -hw⟩

/-- **The other solid torus.**  If `k` is the class of the dual knot of a doubly primitive knot, the
inverse of `k` or its opposite is such a class. -/
theorem isLensRealised_inverse (hp : 2 ≤ p) (h : IsLensRealised p k) (hk : k * k' ≡ 1 [ZMOD p]) :
    IsLensRealised p k' ∨ IsLensRealised p (-k') := by
  obtain ⟨B, T, M, _, _, _, oM, C, a, e, hB, hT, hM, hC, ha, he⟩ := h
  obtain ⟨u, a', hu⟩ := id ha
  obtain ⟨φ, hφ⟩ := exists_homeomorph_swap (p := p) (q := a) (q' := a')
    (Int.modEq_iff_dvd.2 ⟨u, by linear_combination -hu⟩)
  have key : IsLensRealised p (a * k) :=
    ⟨B, T, M, _, _, _, oM, C, a', e.trans φ, hB, hT, hM, hC, ⟨u, a, by linear_combination hu⟩,
      hφ he⟩
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.1 hk
  rcases (dvd_and_exists_isBergeParameter hp hT hM hC ha e he).1 with ⟨w, hw⟩ | ⟨w, hw⟩
  · exact .inr (isLensRealised_congr key (Int.modEq_iff_dvd.2
      ⟨-(w * k') - a * k * v, by linear_combination -k' * hw - a * k * hv⟩))
  · exact .inl (isLensRealised_congr key (Int.modEq_iff_dvd.2
      ⟨-(w * k') - a * k * v, by linear_combination -k' * hw - a * k * hv⟩))

/-- The reversed dual knot has the opposite class. -/
theorem isDoublyPrimitiveClass_neg (h : IsDoublyPrimitiveClass p k) :
    IsDoublyPrimitiveClass p (-k) := by
  obtain ⟨B, hB, T, M, _, _, _, C, q, e, hT, ⟨oM, g, hg, hC⟩, hq, hc⟩ := h
  exact ⟨B, hB, T, M, _, _, _, C.reverse, q, e, hT, ⟨oM, g, hg, C.carrier_reverse.trans hC⟩, hq,
    FurtherTheorems.BergeKnots.hasCoreClass_neg hc⟩

/-- **The classes on Berge's list** are the classes of the duals of doubly primitive knots, for
either direction of the dual knot and either solid torus of the lens space: each class on the list
occurs by Berge's construction, and by Greene's theorem there are no others. -/
theorem isDoublyPrimitiveClass_iff (hp : 2 ≤ p) :
    IsDoublyPrimitiveClass p k ↔ ∃ c : ℤ, IsBergeParameter p c ∧
      ((p : ℤ) ∣ c - k ∨ (p : ℤ) ∣ c + k ∨ (p : ℤ) ∣ c * k - 1 ∨ (p : ℤ) ∣ c * k + 1) := by
  constructor
  · intro h
    obtain ⟨B, T, M, _, _, _, oM, C, a, e, -, hT, hM, hC, ha, he⟩ := isLensRealised_iff.2 h
    exact (dvd_and_exists_isBergeParameter hp hT hM hC ha e he).2
  · rintro ⟨c, hc, h⟩
    obtain ⟨d, hd, hdc⟩ := exists_isLensRealised_of_isBergeParameter hp hc
    have neg {l : ℤ} (h : IsLensRealised p (-l)) : IsDoublyPrimitiveClass p l :=
      neg_neg l ▸ isDoublyPrimitiveClass_neg (isLensRealised_iff.1 h)
    rcases class_trans hdc h with h | h | h | h
    · exact isLensRealised_iff.1 (isLensRealised_congr hd (Int.modEq_iff_dvd.2 (by
        rwa [dvd_sub_comm])))
    · exact neg (isLensRealised_congr hd (Int.modEq_iff_dvd.2 (by
        rwa [dvd_sub_comm, sub_neg_eq_add])))
    · exact (isLensRealised_inverse hp hd (Int.modEq_iff_dvd.2 (by rwa [dvd_sub_comm]))).elim
        isLensRealised_iff.1 neg
    · refine (isLensRealised_inverse hp hd (k' := -k) (Int.modEq_iff_dvd.2 ?_)).elim neg fun h =>
        isLensRealised_iff.1 (neg_neg k ▸ h)
      rwa [show 1 - d * -k = d * k + 1 by ring]

end Published2.Links.DualKnot
