/-
The singular moduli spaces of flat SU(n)-connections have no invariant vector fields.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Points
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TwistMap
import Canon.Lemmas.FurtherProofs.LaszloCone.ConeCharts
import Canon.Lemmas.FurtherProofs.LaszloRigidity.GeneralSpan
import Canon.Lemmas.FurtherProofs.LaszloRigidity.MonomialField
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Vanishing

/-!
# Invariant holomorphic vector fields of every degree

A holomorphic vector field on the irreducible locus that is invariant under the twists vanishes at
the monomial representations, and its divergence is the same at all of them.  Through a general
monomial representation there are enough standard lines with both ends monomial, so the field is
zero, unless genus and rank are two.

## Main result

* `LaszloRigidity.hasNoInvariantField`
-/

open Complex Filter FlatConnection Function Matrix QuantumRep.SUn Set Topology
open FurtherTheory FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge MeasureTheory
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace LaszloRigidity

variable {g N : ℕ} {d : ZMod N}

/-- **The only invariant holomorphic vector field is zero**, in every degree. -/
theorem hasNoInvariantField (hgN : ¬(g = 2 ∧ N = 2)) (Q : QuantumModuli g N d)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    HasNoInvariantField Q hh := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  have : NeZero N := ⟨Q.rank_pos.ne'⟩
  have := (LaszloCone.hasConeCharts (d := d) hg Q.rank_pos).preconnectedSpace hg Q.rank_pos
  have hJ := (hasHolomorphicFamilies_charted
    Q.toPrequantumModuli).hasHolomorphicCoordinates.hasHolomorphicFunctionsAt hh
  have hc := isProperCocompact_markingHom hg hh
  let x : Fin g × Fin 2 := (⟨0, by lia⟩, 0)
  obtain ⟨ρ₀, -, -, hρ₀, -⟩ := exists_conjugate_twistRep_eq d hg x
  have := finiteDimensional_permutedForms (σ := rotationHom N x) hc
  let V := EuclideanSpace ℂ
    (Fin (Module.finrank ℂ (permutedForms (markingHom h) (rotationHom N x))))
  obtain ⟨form⟩ : Nonempty (V ≃ₗ[ℂ] permutedForms (markingHom h) (rotationHom N x)) :=
    ⟨LinearEquiv.ofFinrankEq _ _ (by simp [V])⟩
  let μ : Measure V := volume
  -- the tori
  have hu := fun {ρ : IrreducibleRep g N d} (hρ : IsMonomial ρ (rotationHom N x)) =>
    isGaugeFamilyOn_torus form hρ (h := h) (markingHom_of hg hh)
  have hβ : ∀ (a : V), ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, DifferentiableAt ℂ
      (fun b => (torusGauge (form b) z)⁻¹ * dz (torusGauge (form b)) z) a := fun a z hz => by
    simp only [inv_mul_dz_torusGauge _ hz]
    let L : V →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
      { toFun := fun b => diagonal ((form b).1 z)
        map_add' := fun b c => by
          rw [map_add, diagonal_add]
          rfl
        map_smul' := fun r b => by
          rw [map_smul, RingHom.id_apply, ← diagonal_smul]
          rfl }
    exact L.toContinuousLinearMap.differentiableAt
  have hsmooth := fun {ρ : IrreducibleRep g N d} (hρ : IsMonomial ρ (rotationHom N x)) {a : V}
    (ha : IsIrreducible (torusTuple ρ (form a))) => (hu hρ).contMDiffAt Q.smooth_iff hg ha
  have hhol : ∀ {ρ : IrreducibleRep g N d}, IsMonomial ρ (rotationHom N x) → ∀ {a : V},
      IsIrreducible (torusTuple ρ (form a)) → ∀ f : irreducibleModuli g N d → ℂ,
        (∀ᶠ m in 𝓝 (torusRep ρ (form a)).toModuli,
          IsHolomorphicFunctionAt (𝓡 (moduliDim g N)) (Q.complexStructure h hh) f m) →
        DifferentiableAt ℂ (fun b => f (torusRep ρ (form b)).toModuli) a := fun hρ _ ha f hf =>
    (hu hρ).differentiableAt_comp Q.smooth_iff hg (hh := hh)
      (J := fun m => (Q.complexStructureData h hh m).1) ha
      (fun m => (Q.complexStructureData h hh m).2) (hβ _) hf.self_of_nhds
  have hirr := fun {ρ : IrreducibleRep g N d} {a : V}
    (ha : IsIrreducible (torusTuple ρ (form a))) =>
      (isOpen_isIrreducible ρ form).eventually_mem ha
  have hzero : ∀ ρ : IrreducibleRep g N d, torusTuple ρ (form 0) = tuple ρ := fun ρ => by
    rw [map_zero, torusTuple_zero]
  have hzero' : ∀ {ρ : IrreducibleRep g N d}, IsMonomial ρ (rotationHom N x) →
      torusRep ρ (form 0) = ρ := fun {ρ} hρ =>
    injective_tuple ((tuple_torusRep hρ (by rw [hzero]; exact isIrreducible_tuple ρ)).trans
      (hzero ρ))
  have hconj := fun t : SL(2, ℝ) => Marking.isTeichmullerPoint_of_projective_conj
    (h' := (MulAut.conj t).toMonoidHom.comp h) hh (QuotientGroup.mk' _ t) fun x => rfl
  intro X hX hTX
  have h0 := fun {ρ : IrreducibleRep g N d} (hρ : IsMonomial ρ (rotationHom N x)) =>
    apply_toModuli_eq_zero_of_isMonomial Q hgN hh hρ hX hTX
  have hone := fun m => hasZeroOfOrder_one_iff (x := m) hJ hX
  -- the divergence
  classical
  let φ : irreducibleModuli g N d → ℂ := fun m =>
    if X m = 0 then divergence (𝓡 (moduliDim g N)) (Q.complexStructure h hh) X m else 0
  have hφ : ∀ χ m, φ (twistModuli χ m) = φ m := fun χ m => by
    obtain ⟨hT, hT'⟩ := isHolomorphicSelfMap_twistHomeomorph Q χ hh
    have h1 : X (twistModuli χ m) = 0 ↔ X m = 0 := by
      rw [← hTX]
      refine ⟨fun h2 => ?_, fun h2 => by rw [h2, map_zero]⟩
      rw [← dSelf_symm_dSelf hT.1 hT'.1 m (X m), coe_twistHomeomorph, h2, map_zero]
    simp only [φ, h1]
    split_ifs with h2
    · exact divergence_selfMap hX hT hT' (hTX χ) ((hone m).2 h2)
    · rfl
  have hφ' : ∀ ρ : IrreducibleRep g N d, IsMonomial ρ (rotationHom N x) → ∀ a,
      IsIrreducible (torusTuple ρ (form a)) →
        DifferentiableAt ℂ (fun b => φ (torusRep ρ (form b)).toModuli) a := fun ρ hρ a ha => by
    obtain ⟨M, z, hz, hx⟩ := exists_chart (hJ (torusRep ρ (form a)).toModuli)
    have h1 := fun {b : V} (hb : IsIrreducible (torusTuple ρ (form b))) =>
      h0 (isMonomial_torusRep hρ hb)
    refine (differentiableAt_divergence (F := fun b => (torusRep ρ (form b)).toModuli) hX hx hz
      (hsmooth hρ ha).continuousAt (hhol hρ ha)
        ((hirr ha).mono fun b hb => (hone _).2 (h1 hb))).congr_of_eventuallyEq ?_
    filter_upwards [hirr ha] with b hb
    exact if_pos (h1 hb)
  refine eq_zero_of_standardLines hJ hX (V := V)
    (A := {m | ∃ ρ : IrreducibleRep g N d, IsMonomial ρ (rotationHom N x) ∧ ρ.toModuli = m})
    (G := {m | ∃ (ρ : IrreducibleRep g N d) (a : V), IsMonomial ρ (rotationHom N x) ∧
      IsIrreducible (torusTuple ρ (form a)) ∧ (torusRep ρ (form a)).toModuli = m ∧
        ∀ f : irreducibleModuli g N d → ℂ, (∀ᶠ m in 𝓝 (torusRep ρ (form a)).toModuli,
          IsHolomorphicFunctionAt (𝓡 (moduliDim g N)) (fun m => Q.complexStructure h hh m) f m) →
        (∀ m m' : ℂ → irreducibleModuli g N d,
          IsStandardLine (𝓡 (moduliDim g N)) (fun m => Q.complexStructure h hh m) m m' →
          m 0 = (torusRep ρ (form a)).toModuli →
          (∃ ρ' : IrreducibleRep g N d, IsMonomial ρ' (rotationHom N x) ∧ ρ'.toModuli = m' 0) →
            dComplex (𝓡 (moduliDim g N)) f (torusRep ρ (form a)).toModuli
              (velocity (𝓡 (moduliDim g N)) m 0) = 0) →
        (∀ w, dComplex (𝓡 (moduliDim g N)) f (torusRep ρ (form a)).toModuli
          (mfderiv 𝓘(ℝ, V) (𝓡 (moduliDim g N)) (fun b => (torusRep ρ (form b)).toModuli) a w) = 0) →
          dComplex (𝓡 (moduliDim g N)) f (torusRep ρ (form a)).toModuli = 0})
    ⟨_, ρ₀, hρ₀, rfl⟩ ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨ρ, a, hρ, ha, rfl, -⟩
    exact ⟨_, isMonomial_torusRep hρ ha, rfl⟩
  · rintro _ ⟨ρ, hρ, rfl⟩
    have h1 : IsIrreducible (torusTuple ρ (form 0)) := (hzero ρ).symm ▸ isIrreducible_tuple ρ
    have h2 := (mem_closure_iff_frequently.1 ((Measure.dense_of_ae
      (ae_dComplex_eq_zero μ Q hgN hh hconj hρ form)) 0)).and_eventually (hirr h1)
    refine mem_closure_iff_frequently.2 ?_
    have h3 := (hsmooth hρ h1).continuousAt.tendsto
    rw [hzero' hρ] at h3
    exact h3.frequently (h2.mono fun a ha => ⟨ρ, a, hρ, ha.2, rfl, ha.1 ha.2⟩)
  · rintro _ ⟨ρ, hρ, rfl⟩
    exact h0 hρ
  · rintro _ ⟨ρ, hρ, rfl⟩ _ ⟨ρ', hρ', rfl⟩
    have h1 := apply_toModuli_eq_of_isMonomial hc hg hgN hρ' form hφ (hφ' ρ' hρ') hρ
    simpa only [φ, h0 hρ, h0 hρ', if_true] using h1
  · rintro _ ⟨ρ, a, hρ, ha, rfl, hspan⟩
    exact ⟨fun b => (torusRep ρ (form b)).toModuli, a, rfl, (hsmooth hρ ha).mdifferentiableAt
      (by simp), (hirr ha).mono fun b hb => ⟨_, isMonomial_torusRep hρ hb, rfl⟩, hspan⟩

end LaszloRigidity
