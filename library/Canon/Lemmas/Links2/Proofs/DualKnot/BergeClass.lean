import Canon.Lemmas.Links2.DualKnot.Generator
import Canon.Lemmas.Links2.DualKnot.Order
import Canon.Lemmas.Links2.Proofs.DualKnot.Exponent
import Canon.Lemmas.Links2.Proofs.DualKnot.SurgeryCore
import Canon.Lemmas.Manifold3.LensSpace.Homeomorph
import Canon.Published2.DualKnot

/-!
# Classes of doubly primitive knots

The proofs speak of the exponent of the dual knot in a lens space that is the `p`-surgery on a
doubly primitive knot.  These exponents are the official classes of the dual knots.

## Main result

* `Published2.Links.DualKnot.isLensRealised_iff`
-/

open AlgebraicTopology FloerLinks.Greene Knot Manifold3 Metric Set StandardForms.Blanchfield
open FurtherTheorems.BergeKnots
open scoped Manifold ContDiff

namespace Published2.Links.DualKnot

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- Two simple closed curves with the same points have the same homology class up to the sign. -/
theorem curveClass_eq_or_eq_neg {X : Type} [TopologicalSpace X] [T2Space X] {c d : C(Circle, X)}
    (hc : Function.Injective c) (hd : Function.Injective d) (h : range c = range d) :
    curveClass d = curveClass c ∨ curveClass d = -curveClass c := by
  have hce := (c.continuous.isClosedEmbedding hc).isEmbedding
  have hde := (d.continuous.isClosedEmbedding hd).isEmbedding
  let f : Circle ≃ₜ Circle :=
    hde.toHomeomorph.trans ((Homeomorph.setCongr h.symm).trans hce.toHomeomorph.symm)
  have hf : c.comp f = d := by
    ext z
    exact congrArg Subtype.val (hce.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr h.symm (hde.toHomeomorph z)))
  obtain ⟨m, hm⟩ := exists_zsmul_id f
  obtain ⟨m', hm'⟩ := exists_zsmul_id f.symm
  have key {Y : Type} [TopologicalSpace Y] (g : C(Circle, Y)) {u : C(Circle, Circle)} {k : ℤ}
      (hu : curveClass u = k • curveClass (ContinuousMap.id Circle)) :
      curveClass (g.comp u) = k • curveClass g := by
    rw [← homologyMap_curveClass, hu, map_zsmul, homologyMap_curveClass]
    rfl
  have h1 : (m' * m) • curveClass (ContinuousMap.id Circle) =
      curveClass (ContinuousMap.id Circle) := by
    rw [mul_smul, ← hm, ← key _ hm']
    congr 1
    ext z
    simp
  have h2 : m' * m = 1 := by
    let ε := Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)
    have h3 : ε (curveClass (ContinuousMap.id Circle)) = 1 := by
      rw [curveClass_eq_hurewicz
        (FundamentalGroup.representsLoop_circleClass (ContinuousMap.id Circle)),
        Hurewicz.hurewiczAddEquiv_apply]
      refine (Hurewicz.circleHomologyOneEquiv_loopClass _ _ _).trans ?_
      erw [Circle.fundamentalGroupEquiv_circleClass_id]
      rfl
    have h4 := congrArg ε h1
    rw [map_zsmul, h3, zsmul_one] at h4
    exact_mod_cast h4
  rw [← hf, key c hm]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact .inl (one_zsmul _)
  · exact .inr (by simp)

section Curve

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {C : Link (𝓡 3) M 1} {c : C(Circle, M)}

/-- A knot is a simple closed curve. -/
theorem injective_of_link (hc : ∀ t : ℝ, c (Circle.exp t) = C 0 t) : Function.Injective c := by
  intro z w h
  rw [← Circle.exp_arg z, ← Circle.exp_arg w] at h ⊢
  rw [hc, hc] at h
  obtain ⟨-, k, hk⟩ := C.injective h
  exact Circle.exp_eq_exp.2 ⟨k, by linear_combination hk⟩

/-- The points of a knot are those of its closed curve. -/
theorem range_eq_carrier (hc : ∀ t : ℝ, c (Circle.exp t) = C 0 t) : range c = C.carrier := by
  rw [C.carrier_eq_range, ← show c ∘ Circle.exp = C 0 from funext hc,
    Circle.exp_surjective.range_comp]

end Curve

section Exponent

variable {p : ℕ} {q q' : ℤ}

/-- The exchange of the coordinates of the sphere gives a homeomorphism of lens spaces, which
multiplies the exponents of closed curves by `q`. -/
theorem exists_homeomorph_swap (hq : q * q' ≡ 1 [ZMOD p]) : ∃ φ : LensSpace p q ≃ₜ LensSpace p q',
    ∀ {γ : ℝ → LensSpace p q} {a : ℤ}, HasExponent (LensSpace.mk p q) p q γ a →
      HasExponent (LensSpace.mk p q') p q' (fun t => φ (γ t)) (q * a) := by
  obtain ⟨φ, hφ⟩ := ComplexSphere.exists_homeomorph_of_mul_modEq_one
    (isQuotientMap_quotient_mk' : Topology.IsQuotientMap (LensSpace.mk p q))
    (isQuotientMap_quotient_mk' : Topology.IsQuotientMap (LensSpace.mk p q'))
    (Circle.exp_two_pi_div_pow_self p) (LensSpace.mk_eq_mk_iff p q) (LensSpace.mk_eq_mk_iff p q') hq
  refine ⟨φ, fun {γ a} ⟨Γ, hΓ, he⟩ => ⟨(⟨_, ComplexSphere.swap.continuous⟩ : C(_, _)).comp Γ,
    fun t ht => (hφ _).symm.trans (congrArg φ (hΓ t ht)), ?_⟩⟩
  have h1 : Circle.exp (2 * Real.pi / p) ^ (q' * (q * a)) = Circle.exp (2 * Real.pi / p) ^ a :=
    ComplexSphere.zpow_eq_zpow_of_modEq (Circle.exp_two_pi_div_pow_self p)
      (by simpa [mul_comm, mul_assoc, mul_left_comm] using hq.mul_right a)
  refine ComplexSphere.ext ?_ ?_ <;> simp [he, h1]

/-- The conjugation of the second coordinate of the sphere gives a homeomorphism of lens spaces,
which keeps the exponents of closed curves. -/
theorem exists_homeomorph_conj (p : ℕ) (q : ℤ) : ∃ φ : LensSpace p q ≃ₜ LensSpace p (-q),
    ∀ {γ : ℝ → LensSpace p q} {a : ℤ}, HasExponent (LensSpace.mk p q) p q γ a →
      HasExponent (LensSpace.mk p (-q)) p (-q) (fun t => φ (γ t)) a := by
  obtain ⟨φ, hφ⟩ := ComplexSphere.exists_homeomorph_of_modEq_neg
    (isQuotientMap_quotient_mk' : Topology.IsQuotientMap (LensSpace.mk p q))
    (isQuotientMap_quotient_mk' : Topology.IsQuotientMap (LensSpace.mk p (-q)))
    (Circle.exp_two_pi_div_pow_self p) (LensSpace.mk_eq_mk_iff p q) (LensSpace.mk_eq_mk_iff p (-q))
    rfl
  refine ⟨φ, fun {γ a} ⟨Γ, hΓ, he⟩ => ⟨(⟨_, ComplexSphere.conjSnd.continuous⟩ : C(_, _)).comp Γ,
    fun t ht => (hφ _).symm.trans (congrArg φ (hΓ t ht)), ?_⟩⟩
  refine ComplexSphere.ext (by simp [he]) ?_
  change (ComplexSphere.conjSnd (Γ (2 * Real.pi)) : EuclideanSpace ℂ (Fin 2)) 1 =
    (ComplexSphere.rot _ _ (ComplexSphere.conjSnd (Γ 0)) : EuclideanSpace ℂ (Fin 2)) 1
  rw [he, ComplexSphere.rot_one, ComplexSphere.conjSnd_one, ComplexSphere.conjSnd_one,
    ComplexSphere.rot_one, map_mul, ← Circle.coe_inv_eq_conj, neg_mul, zpow_neg]

end Exponent

/-- **Classes of doubly primitive knots.**  The numbers `k` which in the proofs are realised by a
surgery of order `p` are the official classes of the duals of doubly primitive knots in lens spaces
of order `p`. -/
theorem isLensRealised_iff {p : ℕ} {k : ℤ} :
    IsLensRealised p k ↔ Published2.DualKnot.IsDoublyPrimitiveClass p k := by
  constructor
  · rintro ⟨B, T, M, _, _, _, oM, C, a, e, hB, hT, hM, hC, hpa, hk⟩
    obtain ⟨T', hT', hC'⟩ := exists_isDualKnot_of_isSurgeryCore hT hM hC
    have hp : 0 < p := by
      refine Nat.pos_of_ne_zero ?_
      rintro rfl
      obtain ⟨_, _, hg, _⟩ := id hC'
      exact absurd (natAbs_eq_one_of_homeomorph hT' hg zero_le_one e) (by decide)
    obtain ⟨u, a', ha⟩ := id hpa
    obtain ⟨φ, hφ⟩ := exists_homeomorph_swap (p := p) (q := a) (q' := a')
      (Int.modEq_iff_dvd.2 ⟨u, by linear_combination -ha⟩)
    refine ⟨B, hB, T', M, _, _, _, C, a', e.trans φ, hT', hC', ⟨u, a, by linear_combination ha⟩,
      hasCoreClass_of_hasExponent hp (fun t => congrArg (fun x => φ (e x)) (C.periodic 0 t)) (hφ hk)
        (Int.modEq_iff_dvd.2 ⟨-u * k, by linear_combination k * ha⟩)⟩
  · rintro ⟨B, hB, T, M, _, _, _, K', q, h, hT, hK', hq, hk⟩
    obtain ⟨T₀, oM, C, hT₀, hM, hC, hCK⟩ := isDualKnot_iff.1 ⟨T, hT, hK'⟩
    have hp : 0 < p := by
      refine Nat.pos_of_ne_zero ?_
      rintro rfl
      obtain ⟨_, _, hg, _⟩ := id hK'
      exact absurd (natAbs_eq_one_of_homeomorph hT hg zero_le_one h) (by decide)
    have hM2 : T2Space M := hM.1
    have hh {j : ℤ} (hj : HasCoreClass (fun t => h (C 0 t)) j) {q' : ℤ}
        (hqq : q * q' ≡ 1 [ZMOD p]) :
        HasExponent (LensSpace.mk p q) p q (fun t => h (C 0 t)) (q' * j) :=
      (hasExponent_iff hp hq (h.continuous.comp (C.contMDiff 0).continuous)
        fun t => congrArg h (C.periodic 0 t)).2 (hasCoreClass_of_modEq hp hq hj (by
          simpa [mul_assoc] using (hqq.mul_right j).symm))
    -- the two knots have the same homology class up to the sign
    obtain ⟨c, hc⟩ := exists_circleMap (K'.contMDiff 0).continuous (K'.periodic 0)
    obtain ⟨c', hc'⟩ := exists_circleMap (C.contMDiff 0).continuous (C.periodic 0)
    obtain ⟨b, hb⟩ := exists_core hq
    let H : C(M, LensSpace p q) := ⟨h, h.continuous⟩
    have h1 := (hasCoreClass_iff_curveClass hp hq hb (H.comp c) k).1 (by simpa [H, hc] using hk)
    have h2 {ε : ℤ} (hε : curveClass c' = ε • curveClass c) :
        HasCoreClass (fun t => h (C 0 t)) (ε * k) := by
      have := (hasCoreClass_iff_curveClass hp hq hb (H.comp c') (ε * k)).2 (by
        rw [mul_smul, ← h1, ← homologyMap_curveClass, hε, map_zsmul, homologyMap_curveClass])
      simpa [H, hc'] using this
    obtain ⟨u, q', hqq⟩ := id hq
    have hqq' : q * q' ≡ 1 [ZMOD p] := Int.modEq_iff_dvd.2 ⟨u, by linear_combination -hqq⟩
    rcases curveClass_eq_or_eq_neg (injective_of_link hc) (injective_of_link hc')
      ((range_eq_carrier hc).trans (hCK.symm.trans (range_eq_carrier hc').symm)) with h3 | h3
    · obtain ⟨φ, hφ⟩ := exists_homeomorph_swap hqq'
      refine ⟨B, T₀, M, _, _, _, oM, C, q', h.trans φ, hB, hT₀, hM, hC, ⟨u, q, by
        linear_combination hqq⟩, (hφ (hh (h2 (ε := 1) (by rw [h3, one_smul])) hqq')).congr ?_⟩
      simpa [mul_assoc] using hqq'.mul_right k
    · obtain ⟨φ, hφ⟩ := exists_homeomorph_conj p q
      obtain ⟨ψ, hψ⟩ := exists_homeomorph_swap (p := p) (q := -q) (q' := -q') (by simpa using hqq')
      have h4 := h2 (ε := -1) (h3.trans (neg_one_zsmul _).symm)
      refine ⟨B, T₀, M, _, _, _, oM, C, -q', (h.trans φ).trans ψ, hB, hT₀, hM, hC, ⟨u, -q, by
        linear_combination hqq⟩, (hψ (hφ (hh h4 hqq'))).congr ?_⟩
      simpa [mul_assoc] using hqq'.mul_right k

end Published2.Links.DualKnot
