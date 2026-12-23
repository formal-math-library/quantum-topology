/-
Lifts of symplectomorphisms of the moduli space to the prequantum line bundle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.BundleIso
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Twist
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Action
import Canon.Lemmas.FurtherTheory.Faithful.Relator.Moduli
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Quantum

/-!
# Lifts to the prequantum line bundle

Where all flat connections are irreducible, as for coprime rank and degree, the moduli space is a
closed manifold whose flat circle bundles are trivial.  So its symplectomorphisms have lifts to the
prequantum line bundle with its connection.

## Main results

* `FurtherTheory.Faithful.nonempty_bundleIso`: the lifts of symplectomorphisms to isomorphisms of
  two bundles.
* `FurtherTheory.Faithful.nonempty_bundleLift_smul`: those of the mapping classes.
* `FurtherTheory.Faithful.nonempty_bundleLift_isTwist`: those of the twists by characters.
-/

open FlatConnection QuantumRep.SUn Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

attribute [local instance] irrAction

variable {Q : QuantumModuli g n d} (hirr : irreducibleModuli g n d = univ)
include hirr

/-- **Lifts of symplectomorphisms.**  Where all flat connections are irreducible, a diffeomorphism
of the moduli space that preserves the symplectic form is covered by an isomorphism between any two
prequantum line bundles with their connections. -/
theorem nonempty_bundleIso (Q' : QuantumModuli g n d)
    (φ : irreducibleModuli g n d ≃ irreducibleModuli g n d)
    (hφ : letI := Q.charted; ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) ∞ φ)
    (hφ' : letI := Q.charted; ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) ∞ φ.symm)
    (hφΩ : letI := Q.charted; ∀ m (v w : EuclideanSpace ℝ (Fin (moduliDim g n))),
      Q.form (φ m) (mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) φ m v)
        (mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) φ m w) = Q.form m v w)
    {R : SpecialUnitaryModuli g n d → SpecialUnitaryModuli g n d → Prop}
    (hR : ∀ m, R m.1 (φ m).1) : Nonempty (BundleIso Q Q' R) := by
  let _ := Q.charted
  have := Q.isManifold
  have := t2Space_moduli (g := g) (n := n) (d := d)
  have := compactSpace_moduli (g := g) (n := n) (d := d)
  have : CompactSpace (irreducibleModuli g n d) :=
    isCompact_iff_compactSpace.1 (hirr ▸ isCompact_univ)
  have hmem : ∀ p : Q.Total, Q.proj p ∈ irreducibleModuli g n d := fun p => hirr ▸ mem_univ _
  have hmem' : ∀ p : Q'.Total, Q'.proj p ∈ irreducibleModuli g n d := fun p => hirr ▸ mem_univ _
  obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := exists_equiv_lift (isCircleConnection Q.toPrequantumModuli)
    (isCircleConnection_of_charted Q Q') (by simp) (surjective_projIrr Q) (surjective_projIrr Q')
    (isFlatAcyclic_irreducibleModuli Q.two_le_genus Q.rank_pos hirr) (Ω := Q.form) Q.curvature
    (hasCurvatureForm_of_charted Q Q') φ hφ hφ' hφΩ
  exact ⟨{
    toHomeomorph :=
      { toFun := fun p => (Ψ ⟨p, hmem p⟩).1
        invFun := fun p => (Ψ.symm ⟨p, hmem' p⟩).1
        left_inv := fun p => by simp
        right_inv := fun p => by simp
        continuous_toFun := continuous_subtype_val.comp
          (h3.continuous.comp (continuous_id.subtype_mk _))
        continuous_invFun := continuous_subtype_val.comp
          (h4.continuous.comp (continuous_id.subtype_mk _)) }
    map_smul := fun c p => congrArg Subtype.val (h1 c ⟨p, hmem p⟩)
    rel_proj := fun p =>
      (congrArg (fun m : irreducibleModuli g n d => R (Q.proj p) m.1) (h2 ⟨p, hmem p⟩)).mpr
        (hR ⟨Q.proj p, hmem p⟩)
    restrict := Ψ
    restrict_apply := fun p => rfl
    contMDiff_restrict := h3
    contMDiff_restrict_symm := h4
    map_θ := h5 }⟩

/-- **The mapping classes lift to the line bundle**, where all flat connections are irreducible. -/
theorem nonempty_bundleLift_smul (α : SurfaceGroupExtension.centreAut g) :
    Nonempty (Q.BundleLift fun m m' => m' = α • m) := by
  let _ := Q.charted
  have := Q.isManifold
  have hg := zero_lt_two.trans_le Q.two_le_genus
  obtain ⟨F, hF⟩ := IsModuliAtlas.exists_diffeomorph Q.smooth_iff hg α⁻¹
  refine (nonempty_bundleIso hirr Q F.toEquiv F.contMDiff F.symm.contMDiff (fun m v w => ?_)
    fun m => ?_).map BundleIso.toBundleLift
  · have h := IsAtiyahBottForm.apply_mfderiv_precompModuli Q.symplecticForm_eq Q.smooth_iff hg α⁻¹
      m v w
    rwa [← hF] at h
  · show (F m).1 = _
    rw [hF]
    show (α⁻¹)⁻¹ • m.1 = _
    rw [inv_inv]

/-- **The twists lift to the line bundle**, where all flat connections are irreducible. -/
theorem nonempty_bundleLift_isTwist (χ : Fin g × Fin 2 → ZMod n) :
    Nonempty (Q.BundleLift (QuantumModuli.IsTwist χ)) := by
  let _ := Q.charted
  have := Q.isManifold
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  have hg := zero_lt_two.trans_le Q.two_le_genus
  exact (nonempty_bundleIso hirr Q (twistEquiv χ)
    (IsModuliAtlas.contMDiff_twistModuli χ Q.smooth_iff hg)
    (IsModuliAtlas.contMDiff_twistModuli (-χ) Q.smooth_iff hg)
    (IsAtiyahBottForm.apply_mfderiv_twistModuli χ Q.symplecticForm_eq Q.smooth_iff hg)
    (isTwist_twistModuli χ)).map BundleIso.toBundleLift

end FurtherTheory.Faithful
