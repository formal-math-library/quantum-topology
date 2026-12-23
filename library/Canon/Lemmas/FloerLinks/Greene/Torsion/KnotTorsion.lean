/-
The torsion of a knot exterior along the meridian class.
-/
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.SeibergWitten.TorsionSide.SurgeryMatch.ColouredTorsion

/-!
# The torsion of a knot exterior

One element `τ` is the torsion of every covering of the exterior of a knot along a class that is
`1` on the meridian, and `τ (T - 1)` is an Alexander polynomial up to a unit.

* `FloerLinks.Greene.exists_knotTorsion`
-/

open scoped Manifold ContDiff Topology LaurentPolynomial
open LaurentPolynomial Topology.RelCWComplex SingularHomology Metric

noncomputable section

namespace FloerLinks.Greene

open _root_.Knot

variable {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The torsion of a knot exterior.** -/
theorem exists_knotTorsion (N : Tube L)
    (hN : N.PreservesOrientation (Manifold.sphereOrientation 3)) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial L.complement Δ)
    {K : Type} [Field K] (θ : ℤ[T;T⁻¹] →+* K) (hθ : Function.Injective θ) :
    ∃ τ : K,
      (∀ {F G : Type} [TopologicalSpace F] [CommGroup G] [MulAction G F]
        [ContinuousConstSMul G F] {p : F → ↥N.exterior} (_ : IsQuotientCoveringMap p G)
        (ψ : G →* Multiplicative ℤ),
        (∀ (Λ : C(ℝ, F)) (g : G),
          (∀ s, p (Λ s) = N.exteriorMeridian 0 (Circle.exp (2 * Real.pi * s))) →
          Λ 1 = g • Λ 0 → ψ g = Multiplicative.ofAdd 1) →
        IsModelTorsion F (θ.comp (Alexander.groupRingHom ψ)) τ) ∧
      ∃ u : ℤ[T;T⁻¹]ˣ, τ * (θ (T 1) - 1) = θ u * θ Δ := by
  -- a closed braid with a word which is not empty
  obtain ⟨k, n, β, hK, w₀, C₀, rfl, ⟨f, hC₀⟩, hiso₀⟩ := Alexander.exists_isClosure_of_knot L
  have hn : 0 < n := (Nat.zero_le _).trans_lt (f 0).isLt
  obtain ⟨C, hC, hiso₁⟩ :=
    hC₀.exists_isotopic_stabilised ⟨n - 1, by omega⟩ (by simp; omega) true
  have hiso : L.IsotopicB C.toSphere := hK.trans (hiso₁.symm.trans hiso₀).toSphere.symm
  -- the class on the maximal abelian covering
  obtain ⟨_, E, _, _, p, hp⟩ := N.exists_isMaximalAbelianCovering_exterior
  have hpq := hp.1.toMultiplicative
  have := hpq.toContinuousConstSMul
  have := hp.2.1
  obtain ⟨κ, hκ, -⟩ := N.existsUnique_hom_meridianH1 fun _ => (1 : ℤ)
  obtain ⟨NC, hNC, -⟩ :=
    Tube.exists_preservesOrientation_sphereLinkingNumber_eq C.toSphere fun _ => 0
  obtain ⟨Φ, -, himage, hmer⟩ := N.exists_diffeomorph_of_isotopicB NC hN hNC hiso
  let h : ↥N.exterior ≃ₜ ↥NC.exterior :=
    (Φ.toHomeomorph.image N.exterior).trans (Homeomorph.setCongr himage)
  have hh : ∀ i z, h (N.exteriorMeridian i z) = NC.exteriorMeridian i z := fun i z =>
    Subtype.ext (hmer i _ (Circle.norm_coe z).le)
  obtain ⟨u, hu⟩ := Alexander.exists_isModelTorsion_exterior_of_isClosedBraidFrom (by simp) hC NC
    hpq h (AddMonoidHom.toMultiplicative κ)
    (fun i => by
      obtain ⟨Λ, hΛ, hΛ1⟩ := hp.exists_lift_circle (N.exteriorMeridian i)
      obtain ⟨e, γ, c, hc, hm⟩ := NC.exists_meridian_translation_of_circle hNC h hpq.continuous
        (i := i) Λ (Multiplicative.ofAdd (integralH1.map (N.exteriorMeridian i)
          integralH1.circleGenerator)) (fun s => by
          rw [hΛ s, hh]
          show NC i (0, (Circle.exp (2 * Real.pi * s) : ℂ)) = _
          rw [Circle.coe_exp]
          push_cast
          rfl) hΛ1
      exact ⟨e, _, γ, c, hc, hm, congrArg Multiplicative.ofAdd (hκ i)⟩) θ hθ
  set β := Braid.BraidGroup.mk (n + 1)
    (FreeGroup.mk (w₀.map Braid.liftLetter ++ [(⟨n - 1, by omega⟩, true)]))
  refine ⟨θ u * θ (Burau.alexander β) / (θ (T 1) - 1), fun {F G} _ _ _ _ {q} hq ψ hψ => ?_, ?_⟩
  · obtain ⟨η, Ψ, hΨ, hη, hclass⟩ := hp.exists_equivariant_lift hq
    refine IsModelTorsion.push hpq hq η Ψ hΨ (fun g y => hη g y) ?_
    rwa [RingHom.comp_assoc, Alexander.groupRingHom_comp_mapDomainRingHom,
      N.comp_eq_of_meridian_lifts hq ψ _ (fun i => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact hψ) hκ η hclass]
  · obtain ⟨j, hj⟩ := (Alexander.isAlexanderPolynomial_iff_of_isClosure hiso
      (Braid.ClosedBraid.isClosure_of_isClosedBraid ⟨_, hC⟩) Δ).1 hΔ
    obtain ⟨v, hv⟩ : Associated Δ (Burau.alexander β) := by
      rcases hj with rfl | rfl
      · exact associated_unit_mul_left _ _ (isUnit_T j)
      · exact (associated_unit_mul_left _ _ (isUnit_T j)).neg_left
    have hne : θ (T 1) - 1 ≠ 0 := sub_ne_zero.2 (by
      rw [← map_one θ, hθ.ne_iff, ← LaurentPolynomial.T_zero]
      exact LaurentPolynomial.T_injective.ne one_ne_zero)
    refine ⟨u * v, ?_⟩
    rw [div_mul_cancel₀ _ hne, ← hv, map_mul, Units.val_mul, map_mul]
    ring

end FloerLinks.Greene

end
