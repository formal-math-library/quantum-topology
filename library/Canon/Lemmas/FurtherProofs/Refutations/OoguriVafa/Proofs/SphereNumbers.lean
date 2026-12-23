/-
The closed curves in the resolved conifold count in each degree.
-/
import Canon.Lemmas.BareCurves.Copies.OpenSpheres
import Canon.Lemmas.BareCurves.Official.Count
import Canon.Lemmas.BareCurves.Path.StandardVolume
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.ClosedTerms
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Models.Count
import Canon.Lemmas.FurtherProofs.SkeinCount.ClassArea

/-!
# Closed curves in the resolved conifold

The curves of winding number zero are closed and near the zero section of the resolved conifold.
Those of degree `D` with the greatest Euler characteristic consist of `D` spheres.  Their number,
with weights, is `1 / D!`.

## Main result

* `FurtherProofs.OoguriVafa.eventually_planeNumber_sum_eq`: the numbers.
-/

open AlgebraicTopology ConifoldTransition Filter Manifold Set SkeinCount
open ConifoldTransition.ResolvedConifoldTest (coneForm)
open Homfly (Annulus.region)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.OoguriVafa

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {i : SkeinCount.thickening Annulus.region → X}
  {p₀ : OrientedFrameBundle (thickeningOrientation Annulus.region)} {𝔰 : SpinStructureB _ p₀}

/-- **The number of disjoint unions of `D` spheres** in the resolved conifold is `1 / D!`: for small
regular perturbations these are the curves of winding number zero and degree `D` that have Euler
characteristic at least `2 D`, if such curves lie near the zero section. -/
theorem eventually_planeNumber_sum_eq {κ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    {σ : SymplecticForm 𝓘(ℝ, E) X} (hX : IsResolvedConifold (fun x => coneForm + c₀ • κ x) e σ)
    (h : IsComplexConifold e J) {γ w : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hi : ∀ c ∈ Ioc 0 c₀, IsKnotLagrangian (fun x => coneForm + c • κ x) γ w (e ∘ i))
    (B : Brane J i 𝔰) {d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ}
    (hd : IsDegree e i d)
    (hconf : ∀ (m : ℤ) (O : Set X), IsOpen O → e ⁻¹' zeroSection ⊆ O → ∃ ε > 0,
      ∀ (u : BareMap (range i))
        (J' : u.carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x),
        (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) → u.IsHolomorphic J' →
          ∀ A, HasClass (range i) u.toFun A → d A = (0, m) →
            (𝓡∂ 2).boundary u.carrier = ∅ ∧ ∀ p, u.toFun p ∈ O)
    (D : ℕ) {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2}
    (hA : d A = (0, 2 * (D : ℤ))) :
    ∀ᶠ Λ in smallPerturbations σ J (range i), ∀ (m : ℕ) (u : Fin m → BareMap (range i))
      (t : Fin m → CountSkein Annulus.region), IsListOf (solutions Λ (ofClass A) (2 * D)) u →
        (∀ k, HasTerm B Λ (u k) h.toIsAlmostComplexStructure (t k)) →
          (∀ k, (𝓡∂ 2).boundary (u k).carrier = ∅ ∧ eulerCharacteristic (u k).carrier = 2 * D) ∧
            planeNumber (-(2 * D)) (∑ k, t k) = 1 / D.factorial := by
  have he := h.isSmoothEmbedding
  have hr := h.range_eq
  have hJ := h.toIsAlmostComplexStructure
  have hσ := (h.isConifoldStructure hX).isTamed
  have hK := hi c₀ (right_mem_Ioc.2 hc₀)
  have : T2Space X := he.isEmbedding.t2Space
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨hemb, hcl, h0⟩ := isSmoothEmbedding_of_isKnotLagrangian hX hK
  have hL := BareCurves.isLagrangianEmbedding_of_isKnotLagrangian hX hK
  obtain ⟨Ω, hΩ⟩ := BareCurves.exists_isRealVolumeForm_standard he hr hK h.mfderiv_apply
  have hadm : BareCurves.IsAdmissiblePath (BareCurves.spinTest 𝔰) σ (fun _ => J) i :=
    { isSpinTest := BareCurves.isSpinTest_spinStructure 𝔰
      isSmoothFamily := fun t => BareCurves.isSmoothFamily_const hJ t
      isTamed := fun _ => hσ
      isLagrangianEmbedding := hL
      isClosed_range := hcl
      exists_isLocalDiffeomorph := ⟨Subtype.val, isLocalDiffeomorph_subtype_val _⟩
      exists_isRealVolumeForm := fun _ => ⟨Ω, hΩ⟩
      exists_isSmoothEmbedding := ⟨Coord, _, _, inferInstance, e, he⟩ }
  -- areas
  obtain ⟨a, ha⟩ := exists_area_conifold σ he hr hemb h0
  obtain ⟨x₀, hx₀, hx₀'⟩ := hd.exists_zeroSection
  obtain ⟨P, hP, -⟩ := existsUnique_zeroSection he.isEmbedding hr
  have hα : 0 < a x₀ := by
    have hinj : Function.Injective P := fun z z' hz => bijective_sphereVector.1 (Subtype.ext
      ((hP z).symm.trans ((congrArg e hz).trans (hP z'))))
    have hv := isHolomorphic_sphereCurve (L := range i) h hP hinj
    obtain ⟨g, hg⟩ := exists_torusHomotopyEquiv hd.2.2.1
    obtain rfl : relativeSphereClass (range i) P = x₀ :=
      hd.injective ((hd.exists_basis hg hP).1.trans hx₀.symm)
    refine (ha _ _ _ hv.1 (hasClass_sphere _ P)).le.trans_lt' ?_
    exact (BareCurves.isNearlyHolomorphic_of_isWithin hσ le_rfl (by norm_num)
      (fun p v w => by simp; positivity) hv (fun _ => hJ.comp_self _)
        fun p => isWithin_self hσ 0 _ _).area_pos hJ hσ OnePoint.infty
  -- the open set
  have hPZ : e ⁻¹' zeroSection = range P := by
    refine Subset.antisymm (fun x hx => ?_) (range_subset_iff.2 fun z => ?_)
    · obtain ⟨z, hz⟩ := bijective_sphereVector.2 ⟨e x, hx⟩
      exact ⟨z, he.isEmbedding.injective ((hP z).trans (congrArg Subtype.val hz))⟩
    · rw [mem_preimage, hP]
      exact sphereVector_mem z
  have hZ : IsCompact (e ⁻¹' zeroSection) := hPZ ▸ isCompact_range P.continuous
  obtain ⟨K', hK', hZK', hK'L⟩ := exists_compact_between hZ hcl.isOpen_compl (by
    rintro _ hx ⟨m, rfl⟩
    exact (hK.mem m).2 hx)
  obtain ⟨K, hK, hZK, hKK'⟩ := exists_compact_between hZ isOpen_interior hZK'
  have hU : Disjoint (interior K') (range i) :=
    disjoint_left.2 fun x hx => hK'L (interior_subset hx)
  have hb (u : BareMap (range i)) (hu : ∀ p, u.toFun p ∈ interior K') :
      (𝓡∂ 2).boundary u.carrier = ∅ := eq_empty_of_forall_notMem fun p hp =>
    disjoint_left.1 hU (hu p) (u.mapsTo_boundary hp)
  have hclass (u : BareMap (range i)) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
      (huU : ∀ p, u.toFun p ∈ interior K') : ∃ j : ℤ, HasClass (range i) u.toFun (j • x₀) ∧
        BareCurves.area u σ = j * a x₀ := by
    obtain ⟨A, hA, -⟩ := existsUnique_hasClass u.continuous_toFun u.mapsTo_boundary
    obtain ⟨j, rfl⟩ := hx₀' A (hd.fst_eq_zero (hb u huU) hA)
    exact ⟨j, hA, (ha _ _ _ hu hA).trans (by rw [map_zsmul, zsmul_eq_mul])⟩
  have hclass' (u : BareMap (range i)) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
      (huU : ∀ p, u.toFun p ∈ interior K') {D : ℕ} (hD : BareCurves.area u σ = D * a x₀) :
      HasClass (range i) u.toFun ((D : ℤ) • x₀) := by
    obtain ⟨j, h1, h2⟩ := hclass u hu huU
    have h3 : j = D := by exact_mod_cast mul_right_cancel₀ hα.ne' (h2.symm.trans hD)
    exact h3 ▸ h1
  have hdD (D : ℕ) : d ((D : ℤ) • x₀) = (0, 2 * (D : ℤ)) := by simp [hx₀, mul_comm]
  obtain ⟨x, hx1, hx⟩ := BareCurves.exists_sphereNumbers hadm isOpen_interior
    (hPZ ▸ range_nonempty P |>.mono hZK') (hK'.closure_of_subset interior_subset) hU hα
    (fun u hu huU => (hclass u hu huU).imp fun _ => And.right) fun D => by
      obtain ⟨ε, hε, h1⟩ := hconf (2 * D) (interior K) isOpen_interior hZK
      exact ⟨K, hKK', hK, ε, hε, fun u J₁ h2 h3 h4 h5 p =>
        interior_subset ((h1 u J₁ h2 h3 _ (hclass' u h3.1 h4 h5) (hdD D)).2 p)⟩
  -- the solutions of small perturbations
  have key (D : ℕ) (A) (hA : d A = (0, 2 * (D : ℤ))) :
      ∀ᶠ Λ in smallPerturbations σ J (range i), ∀ (m : ℕ) (u : Fin m → BareMap (range i))
        (t : Fin m → CountSkein Annulus.region), IsListOf (solutions Λ (ofClass A) (2 * D)) u →
          (∀ k, HasTerm B Λ (u k) hJ (t k)) → (∀ k, (𝓡∂ 2).boundary (u k).carrier = ∅ ∧
            eulerCharacteristic (u k).carrier = 2 * D) ∧
              planeNumber (-(2 * D)) (∑ k, t k) = x D := by
    obtain rfl : (D : ℤ) • x₀ = A := hd.injective ((hdD D).trans hA.symm)
    obtain ⟨ε', hε', h1⟩ := hconf (2 * D) (interior K') isOpen_interior hZK'
    obtain ⟨ε, h2, h3⟩ := ((hx D).and (Ioc_mem_nhdsGT hε')).exists
    refine hasBasis_smallPerturbations.eventually_iff.2 ⟨ε, h3.1, fun Λ hΛ m u t hu ht => ?_⟩
    have h4 : solutions Λ (ofClass ((D : ℤ) • x₀)) (2 * D) =
        {u : BareMap (range i) | (∃ k, u.IsHolomorphic
          ((BareCurves.StaticFamily.ofPerturbation Λ).branch () u k)) ∧
          2 * D ≤ eulerCharacteristic u.carrier ∧ BareCurves.area u σ = D * a x₀ ∧
            ∀ p, u.toFun p ∈ interior K'} := by
      rw [BareCurves.solutions_ofClass]
      ext u
      constructor
      · rintro ⟨⟨k, hk⟩, h5, A, rfl, h6⟩
        exact ⟨⟨k, hk⟩, h5, (ha _ _ _ hk.1 h6).trans (by simp), (h1 u _ (fun p =>
          BareCurves.isWithin_mono hσ h3.1.le h3.2 (hΛ u k p _)) hk _ h6 hA).2⟩
      · rintro ⟨⟨k, hk⟩, h5, h6, h7⟩
        exact ⟨⟨k, hk⟩, h5, _, rfl, hclass' u hk.1 h7 h6⟩
    have hterm (v) (hv : v ∈ solutions Λ (ofClass ((D : ℤ) • x₀)) (2 * D)) :
        ∃ t, HasTerm B Λ v hJ t := by
      obtain ⟨k, hk⟩ := (hu.2 v hv).exists
      exact ⟨_, (ht k).of_isIsomorphic hk⟩
    rw [h4] at hterm hu
    obtain ⟨m', v, w, hv, hw, h5⟩ := h2 (.ofPerturbation Λ) (fun _ => hΛ) fun v h5 h6 h7 h8 =>
      let ⟨t, ht⟩ := hterm v ⟨h5, h6, h7, h8⟩
      (BareCurves.isGood_of_hasTerm hL ht).imp_right And.right
    choose t' ht' using fun k => hterm (v k) (hv.1 k)
    refine ⟨fun k => ⟨hb _ (hu.1 k).2.2.2, ?_⟩, ?_⟩
    · obtain ⟨l, ⟨g, -, -⟩, -⟩ := hv.2 (u k) (hu.1 k)
      exact (eulerCharacteristic_congr g.toHomeomorph).trans (hw l).1
    rw [sum_eq_of_isListOf hu ht hv ht', map_sum, ← h5]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← (hw k).1]
    exact planeNumber_eq_weight (hb _ (hv.1 k).2.2.2) (ht' k)
      ((BareCurves.hasWeight_ofPerturbation_iff hL).1 (hw k).2)
  -- one sphere
  have h1 : x 1 = 1 := by
    obtain ⟨ε, hε, h1⟩ :=
      hasBasis_smallPerturbations.eventually_iff.1 (key 1 x₀ (by simpa using hx₀))
    obtain ⟨Λ, v, n, hΛ, -, hv, -, -, -, hn⟩ := exists_isListOf_sphere hc₀ hX h hi B hd hε
    have h2 : {u | ∃ A, HasClass (range i) u.toFun A ∧ d A = (0, 2)} = ofClass x₀ := by
      ext u
      exact ⟨fun ⟨A, hA, hdA⟩ => hd.injective (hdA.trans hx₀.symm) ▸ hA, fun hA => ⟨x₀, hA, hx₀⟩⟩
    rw [h2] at hv
    have h3 := (h1 hΛ 1 _ (fun _ => _) hv fun _ => hn).2
    rw [Fin.sum_univ_one, planeNumber_smul_empty] at h3
    simp [← h3]
  have h2 := hx1 (h1 ▸ one_ne_zero) D
  rw [h1, one_pow] at h2
  exact h2 ▸ key D A hA

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
