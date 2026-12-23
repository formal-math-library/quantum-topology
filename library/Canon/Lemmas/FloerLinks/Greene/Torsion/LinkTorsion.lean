/-
The torsion of the exterior of a two-component link along a class with two weights.
-/
import Canon.Lemmas.FloerLinks.Greene.Torsion.ExteriorClass
import Canon.Lemmas.FloerLinks.Greene.Torsion.Torres
import Canon.Lemmas.SeibergWitten.TorsionSide.SurgeryMatch.ColouredTorsion

/-!
# The torsion of a two-component link exterior

For a link of two components, the first with a commutative group, and a class with the coprime
values `x` and `n` on the meridians, one element is the torsion of all coverings of the exterior
along the class.  It is a Laurent polynomial `P` up to a unit, and at the `n`-th roots of unity
`P(t) (t ^ x - 1) = ± t ^ j (t ^ (x l) - 1)`, `l` the linking number.

* `FloerLinks.Greene.exists_linkTorsion`
-/

open scoped Manifold ContDiff Topology LaurentPolynomial
open LaurentPolynomial Topology.RelCWComplex SingularHomology Metric

noncomputable section

namespace FloerLinks.Greene

open _root_.Knot

variable {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}

/-- **The torsion of a link exterior along weights.** -/
theorem exists_linkTorsion (N : Tube L)
    (hN : N.PreservesOrientation (Manifold.sphereOrientation 3))
    (hA : ∀ y, commutator (FundamentalGroup (L.component 0).complement y) = ⊥)
    {x n : ℤ} (hxn : IsCoprime x n) (hn : n ≠ 0)
    {K : Type} [Field K] (θ : ℤ[T;T⁻¹] →+* K) (hθ : Function.Injective θ) :
    ∃ (τ : K) (P : ℤ[T;T⁻¹]),
      (∀ {F G : Type} [TopologicalSpace F] [CommGroup G] [MulAction G F]
        [ContinuousConstSMul G F] {p : F → ↥N.exterior} (_ : IsQuotientCoveringMap p G)
        (ψ : G →* Multiplicative ℤ),
        (∀ i (Λ : C(ℝ, F)) (g : G),
          (∀ s, p (Λ s) = N.exteriorMeridian i (Circle.exp (2 * Real.pi * s))) →
          Λ 1 = g • Λ 0 → ψ g = Multiplicative.ofAdd (![x, n] i)) →
        IsModelTorsion F (θ.comp (Alexander.groupRingHom ψ)) τ) ∧
      (∃ u : ℤ[T;T⁻¹]ˣ, τ = θ u * θ P) ∧
      ∃ (ε : ℤˣ) (j : ℤ), ∀ t : ℂˣ, t ^ n = 1 →
        eval₂ (Int.castRingHom ℂ) t P * ((t : ℂ) ^ x - 1) =
          (ε : ℤ) * (t : ℂ) ^ j * ((t : ℂ) ^ (x * L.sphereLinkingNumber 0 1) - 1) := by
  -- a closed braid with a word which is not empty
  obtain ⟨s, w, f, C, hs, hC, hiso₀⟩ :=
    Link.exists_isClosedBraidFrom_isotopic_toSphere one_pos L
  obtain ⟨C', hC', hiso'⟩ := hC.exists_isotopic_stabilised ⟨s - 1, by omega⟩ (by simp; omega) true
  have hiso : L.IsotopicB C'.toSphere := hiso₀.trans hiso'.toSphere
  have hA' : ∀ y, commutator (FundamentalGroup (C'.toSphere.component 0).complement y) = ⊥ := by
    intro y
    obtain ⟨y₁, ⟨e⟩⟩ := (hiso.component 0).exists_mulEquiv_fundamentalGroup_sphere y
    have h := hA y₁
    rw [commutator_eq_bot_iff_center_eq_top, Subgroup.eq_top_iff'] at h
    rw [commutator_eq_bot_iff_center_eq_top, Subgroup.eq_top_iff']
    exact fun g => Subgroup.mem_center_iff.2 fun g' =>
      e.injective (by rw [map_mul, map_mul]; exact Subgroup.mem_center_iff.1 (h (e g)) (e g'))
  have hlk : C'.toSphere.sphereLinkingNumber 0 1 = L.sphereLinkingNumber 0 1 := by
    rw [Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso,
      Link.sphereLinkingNumber_eq_of_isotopic_toSphere (hiso.symm.trans hiso)]
  choose lab hlab using fun k => (hC'.1 k).exists
  obtain ⟨P, hP, ε, j, hev⟩ := exists_cofactor_eval_torres hC' hA' hlab x n
  have hlabf : ∀ c, lab (Fin.castSucc (f c)) = c := fun c =>
    (hC'.1 _).unique (hlab _) (Equiv.Perm.SameCycle.refl _ _)
  have hcoprime : ∃ z : Fin (s + 1) → ℤ, ∑ k, z k * ![x, n] (lab k) = 1 := by
    obtain ⟨α, β, hαβ⟩ := hxn
    refine ⟨Pi.single (Fin.castSucc (f 0)) α + Pi.single (Fin.castSucc (f 1)) β, ?_⟩
    simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, hlabf, hαβ]
  -- the class on the maximal abelian covering
  obtain ⟨_, E, _, _, p, hp⟩ := N.exists_isMaximalAbelianCovering_exterior
  have hpq := hp.1.toMultiplicative
  have := hpq.toContinuousConstSMul
  have := hp.2.1
  obtain ⟨κ, hκ, -⟩ := N.existsUnique_hom_meridianH1 ![x, n]
  obtain ⟨NC, hNC, -⟩ :=
    Tube.exists_preservesOrientation_sphereLinkingNumber_eq C'.toSphere fun _ => 0
  obtain ⟨Φ, -, himage, hmer⟩ := N.exists_diffeomorph_of_isotopicB NC hN hNC hiso
  let h : ↥N.exterior ≃ₜ ↥NC.exterior :=
    (Φ.toHomeomorph.image N.exterior).trans (Homeomorph.setCongr himage)
  have hh : ∀ i z, h (N.exteriorMeridian i z) = NC.exteriorMeridian i z := fun i z =>
    Subtype.ext (hmer i _ (Circle.norm_coe z).le)
  obtain ⟨τ, hτ, hslot⟩ := exists_isModelTorsion_exterior_of_class (by simp) hC' NC hpq h
    (AddMonoidHom.toMultiplicative κ) ![x, n] hlab hcoprime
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
  refine ⟨τ, P, fun {F G} _ _ _ _ {q} hq ψ hψ => ?_, ?_, ε, j, fun t ht => hlk ▸ hev t ht⟩
  · obtain ⟨η, Ψ, hΨ, hη, hclass⟩ := hp.exists_equivariant_lift hq
    refine IsModelTorsion.push hpq hq η Ψ hΨ (fun g y => hη g y) ?_
    rwa [RingHom.comp_assoc, Alexander.groupRingHom_comp_mapDomainRingHom,
      N.comp_eq_of_meridian_lifts hq ψ _ hψ hκ η hclass]
  · -- the slot of the second component
    obtain ⟨u, hu⟩ := hslot (Fin.castSucc (f 1))
    obtain ⟨v, hv⟩ := (hP (Fin.castSucc (f 1))).symm
    rw [hlabf, show ![x, n] 1 = n from rfl] at hu hv
    have hne : θ (T n - 1) ≠ 0 := (map_ne_zero_iff θ hθ).2 (sub_ne_zero.2 (by
      rw [← T_zero]; exact LaurentPolynomial.T_injective.ne hn))
    refine ⟨u * v, mul_right_cancel₀ hne ?_⟩
    rw [map_sub, map_one, hu, ← hv, map_mul, map_mul, Units.val_mul, map_mul, map_sub, map_one]
    ring

end FloerLinks.Greene

end
