import Canon.AlgebraicTopology.StableHomotopy.DiscreteReflectionPositive
import Canon.Bridge.Proofs.StableHomotopy.AndersonSpectrum
import Canon.Bridge.Proofs.StableHomotopy.BordismFiniteness
import Canon.Bridge.Proofs.StableHomotopy.DiscreteClassification
import Canon.Bridge.Proofs.StableHomotopy.RealExponential
import Canon.Lemmas.FurtherNotions.CharacterDual.Exponential
import Canon.Lemmas.FurtherNotions.RotationSymmetry.AndersonRestriction
import Canon.Lemmas.FurtherNotions.RotationSymmetry.Proofs.KilledClass
import Canon.Lemmas.FurtherNotions.TheorySpaces.TheoryClass

/-!
# The comparison with stable theories in dimension one is not onto for rotations

In dimension one a theory with a symmetry type of rotations is its positive part, a class of maps
out of `Σ⁰ MTH_0`, as the left leg of its span is an equivalence. So the comparison with the stable
theories is the restriction along `Σ⁰ MTH_0 → MTH`, which kills an element of order two of `π_1`.
Some class of finite order is then not the restriction of one. The theory with this positive part is
the deformation class of a discrete theory, but it is not the class of a stable theory.

## Main results

* `FurtherNotions.RotationSymmetry.exists_mem_deformationClasses_notMem_range`: the deformation class.
* `FurtherNotions.RotationSymmetry.image_isOfFinAddOrder_ne_deformationClasses`: the deformation classes
  are not the images of the classes of finite order.
* `FurtherNotions.RotationSymmetry.not_bijective_of_isComparisonClass`: the comparison is not bijective.
* `FurtherNotions.RotationSymmetry.not_classification_special`: the case of the group `SO(1)`.
-/

open CategoryTheory StiefelThom SymmetryType SymmetryType.Stabilization FurtherNotions.TheorySpaces

namespace FurtherNotions.RotationSymmetry

/-- The characters of an abelian group have powers with logarithms if those of the target of a
homomorphism have and the kernel has an exponent. -/
theorem charactersHaveLogarithms_of_ker {A B : Type*} [CommGroup A] [CommGroup B] (φ : A →* B)
    {e : ℕ} (he : 0 < e) (hφ : ∀ a, φ a = 1 → a ^ e = 1)
    (hB : SequentialSpectrum.CharactersHaveLogarithms B) :
    SequentialSpectrum.CharactersHaveLogarithms A := fun χ => by
  obtain ⟨β, hβ⟩ := CharacterDual.baer_units.extension_property_addMonoidHom
    (MonoidHom.toAdditive (QuotientGroup.kerLift φ)) (QuotientGroup.kerLift_injective φ)
    (MonoidHom.toAdditive (QuotientGroup.lift φ.ker (χ ^ e) fun a ha => by
      rw [MonoidHom.mem_ker, MonoidHom.pow_apply, ← map_pow, hφ a ha, map_one]))
  obtain ⟨k, hk, ψ, hψ⟩ := hB (MonoidHom.toAdditive.symm β)
  refine ⟨e * k, Nat.mul_pos he hk, ψ.comp φ, fun a => (hψ (φ a)).trans ?_⟩
  rw [pow_mul]
  exact congrArg (fun z : ℂˣ => (z : ℂ) ^ k) (DFunLike.congr_fun hβ (a : A ⧸ φ.ker))

/-- The positive part of the theory of a stable class is, suspended, the restriction of that class
to `Σ^{n-1} MTH_{n-1}`. -/
theorem comp_toPositive_comparisonMap {m : ℕ} {H : Type} [Group H] [TopologicalSpace H]
    {S : SymmetryType (m + 1) H} {T : S.Stabilization} (L : T.ReflectionLift)
    {J : SequentialSpectrum.{0}} (u : SequentialSpectrum.HomotopyClasses T.madsenTillmann J) :
    SequentialSpectrum.toHomotopyCategory.map
        (suspensionToShift (MilnorJoin (T.lowerGroup 0)) true (T.lowerRep 0).toMonoidHom) ≫
      PositivitySpan.toPositive (L.comparisonMap u) =
    SequentialSpectrum.hoSuspension.map
      (SequentialSpectrum.toHomotopyCategory.map (T.lowerToStable 0) ≫ u) := by
  let Q := SequentialSpectrum.toHomotopyCategory.{0}
  let z := (L.stableClassesEquiv J).symm u
  have hz := hoSuspension_map_stableClassesEquiv L z
  rw [Equiv.apply_symm_apply] at hz
  refine (congrArg (Q.map _ ≫ ·)
    (PositivitySpan.toPositive_restrict L.stageToStableSpan z)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ PositivitySpan.toPositive z)
    (((Q.map_comp _ _).symm.trans (congrArg Q.map
      (suspensionMap_lowerToStable_comp_shift 0).symm)).trans (Q.map_comp _ _))).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hz.symm).trans ?_)))
  exact (SequentialSpectrum.hoSuspension.map_comp (Q.map (T.lowerToStable 0)) u).symm

variable {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (0 + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift)

/-- For rotations in dimension one some deformation class of discrete theories is not the class of a
stable theory, among the classes of maps of spans. -/
theorem exists_mem_spanDeformationClasses_comparisonMap_ne
    (hS : ∀ h, (S.ρ h : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ).det = 1)
    {J : SequentialSpectrum.{0}} (hJ : J.IsAndersonDual 0)
    (E : GSpectrum.RealExponentialSequence J (0 + 1 + 1)) :
    ∃ x ∈ L.SpanDeformationClasses E, ∀ u, L.comparisonMap u ≠ x := by
  have h₁ := exists_ne_one_lowerToStable_eq_one L hS
  have h₂ := sq_eq_one_of_lowerToStable_eq_one L hS
  rw [show (1 : ℤ) = ((0 + 1 + 1 : ℕ) : ℤ) - 1 from rfl] at h₁ h₂
  obtain ⟨t, ht, hit⟩ := h₁
  obtain ⟨z, hz, hzu⟩ := exists_isOfFinAddOrder_comp_ne hJ (0 + 1 + 1)
    (SequentialSpectrum.toHomotopyCategory.map (T.lowerToStable 0)) ht
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, h₂ t hit⟩) hit
    (charactersHaveLogarithms_of_ker _ two_pos h₂ T.charactersHaveLogarithms_madsenTillmann)
  -- the theory with this positive part
  let s := Localization.Construction.wIso _ (weakEquivalences_suspensionToShift
    (P := MilnorJoin (T.lowerGroup 0)) (c := true) (T.lowerRep 0).toMonoidHom)
  have hincl := borelWeakEquivalences_span_incl L hS
  obtain ⟨x, hx⟩ := (bijective_toPositive_targetSpan hincl
    (SequentialSpectrum.suspension^[0 + 1 + 1] J)).2 (s.inv ≫ SequentialSpectrum.hoSuspension.map z)
  have : SequentialSpectrum.hoSuspension.{0}.Additive :=
    Functor.additive_of_preserves_binary_products _
  have hmem : x ∈ L.SpanDeformationClasses E := E.exists_comp_toContinuous_eq
    (isOfFinAddOrder_toBulk hincl (hx ▸ Preadditive.isOfFinAddOrder_comp_left _
      (SequentialSpectrum.hoSuspension.mapAddHom.isOfFinAddOrder hz)))
  refine ⟨x, hmem, fun u hu => hzu u ?_ (SequentialSpectrum.hoSuspension.map_injective ?_)⟩
  · exact hJ.isOfFinAddOrder_of_homotopyGroupMap_eq_one (0 + 1 + 1) T.madsenTillmann u
      (L.homotopyGroupMap_eq_one_of_mem_spanDeformationClasses
        L.borelWeakEquivalences_stableSpan_proj hu hmem) T.charactersHaveLogarithms_madsenTillmann
  · rw [← comp_toPositive_comparisonMap L u, hu, hx]
    exact s.hom_inv_id_assoc _

/-- For rotations in dimension one the comparison of the stable classes with the classes of maps of
spans is not bijective. -/
theorem not_bijective_comparisonMap
    (hS : ∀ h, (S.ρ h : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ).det = 1)
    {J : SequentialSpectrum.{0}} (hJ : J.IsAndersonDual 0) :
    ¬ Function.Bijective
      (L.comparisonMap : SequentialSpectrum.HomotopyClasses T.madsenTillmann
        (SequentialSpectrum.suspension^[0 + 1 + 1] J) → _) := fun hb => by
  obtain ⟨E⟩ := hJ.nonempty_realExponentialSequence (0 + 1 + 1)
  obtain ⟨x, -, hx⟩ := exists_mem_spanDeformationClasses_comparisonMap_ne L hS hJ E
  exact (hb.2 x).elim hx

section Components

variable (hS : ¬ Function.Surjective S.ρ)
  {c : SequentialSpectrum.HomotopyClasses T.madsenTillmann (theoryTarget 0 andersonDual) →
    SSet.π₀ (reflectionPositiveTheories T)}
  (hc : ∀ u x, c u = x ↔ ReflectionLift.IsComparisonClass u x)
include hS hc

/-- **A discrete theory that is not stable.** In dimension one, when the homomorphism to `O(1)` is
not onto, some deformation class of discrete theories is not the class of a stable theory. -/
theorem exists_mem_deformationClasses_notMem_range :
    ∃ x ∈ ReflectionLift.DeformationClasses T, x ∉ Set.range c := by
  let L := T.reflectionLift
  obtain ⟨y, hy, h⟩ := exists_mem_spanDeformationClasses_comparisonMap_ne L
    (det_eq_one_of_not_surjective hS) isAndersonDual_andersonDual (exponentialSequence (0 + 1 + 1))
  obtain ⟨x, rfl⟩ := (theoryClass (L.span 0) (theoryTarget 0 andersonDual)).surjective y
  refine ⟨x, (mem_liftableClasses_iff_mem_spanDeformationClasses L _ x).2 hy, ?_⟩
  rintro ⟨u, hu⟩
  exact h u ((isImageUnder_comparisonInto_iff_comparisonMap_eq L _ u x).1 ((hc u x).1 hu))

/-- The comparison with stable theories does not take the classes of finite order onto the
deformation classes of discrete theories, in dimension one when the homomorphism to `O(1)` is not
onto. -/
theorem image_isOfFinAddOrder_ne_deformationClasses :
    c '' {u | IsOfFinAddOrder u} ≠ ReflectionLift.DeformationClasses T := fun h => by
  obtain ⟨x, hx, hxc⟩ := exists_mem_deformationClasses_notMem_range hS hc
  exact hxc (Set.image_subset_range c _ (h ▸ hx))

/-- The comparison with stable theories is not bijective in dimension one when the homomorphism to
`O(1)` is not onto. -/
theorem not_bijective_of_isComparisonClass : ¬ Function.Bijective c := fun hb => by
  obtain ⟨x, -, hx⟩ := exists_mem_deformationClasses_notMem_range hS hc
  exact hx (hb.2 x)

end Components

/-- **The classification is false for `SO(1)`**, stabilized by the groups `SO(m)`: in dimension one
the comparison with stable theories is not bijective and does not take the classes of finite order
onto the deformation classes of discrete theories. -/
theorem not_classification_special :
    ¬ ∃ c : SequentialSpectrum.HomotopyClasses (Stabilization.special (0 + 1)).madsenTillmann
          (theoryTarget 0 andersonDual) →
        SSet.π₀ (reflectionPositiveTheories (Stabilization.special (0 + 1))),
      (∀ u x, c u = x ↔ ReflectionLift.IsComparisonClass u x) ∧
        (Function.Bijective c ∨ c '' {u | IsOfFinAddOrder u} =
          ReflectionLift.DeformationClasses (Stabilization.special (0 + 1))) := by
  rintro ⟨c, hc, h⟩
  have hS : ¬ Function.Surjective (SymmetryType.special (0 + 1)).ρ := fun h => by
    obtain ⟨A, hA⟩ := h (lastReflection (0 + 1))
    have hdet : (lastReflection (0 + 1)).1.det = 1 :=
      (congrArg (fun B => B.1.det) hA).symm.trans (Matrix.mem_specialOrthogonalGroup_iff.1 A.2).2
    rw [det_lastReflection] at hdet
    norm_num at hdet
  exact h.elim (not_bijective_of_isComparisonClass hS hc)
    (image_isOfFinAddOrder_ne_deformationClasses hS hc)

end FurtherNotions.RotationSymmetry
