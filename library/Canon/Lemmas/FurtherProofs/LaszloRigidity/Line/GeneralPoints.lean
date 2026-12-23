/-
Almost all bundles of a torus are in general position.
-/
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Line.GeneralLines
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Line.Reciprocity
import Canon.Lemmas.FurtherProofs.LaszloRigidity.NullSets

/-!
# General points of a torus of induced bundles

A multiplicative function on a covering, with one zero `y` and one given pole, and its image under a
transformation have a quotient whose phases depend on `y` differentiably.  So they are met on a null
set of a torus of induced bundles, on which three phases are independent.  Hence the lines through
almost all bundles of the torus are general.

## Main results

* `LaszloRigidity.exists_differentiableOn_phase`: the phases of the quotients.
* `LaszloRigidity.ae_isGeneralLine`: general lines.
-/

open Complex FlatConnection Function Matrix MeasureTheory QuantumRep.SUn Set
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open LaszloRoute FurtherProofs.LaszloSection StableMappingClass.Moduli
open UpperHalfPlane (upperHalfPlaneSet)
open scoped MatrixGroups

noncomputable section

namespace LaszloRigidity

/-! ### The phases of the quotients -/

section Cover

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {K : Subgroup Γ} [K.Normal]

/-- A transformation moves the orbits of a normal subgroup. -/
theorem orbitDivisor_moebius (t : Γ) {y z : ℂ} (hy : y ∈ upperHalfPlaneSet)
    (hz : z ∈ upperHalfPlaneSet) : orbitDivisor (ι.comp K.subtype) y (moebius (ι t) z) =
      orbitDivisor (ι.comp K.subtype) (moebius (ι t⁻¹) y) z := by
  have h1 : (∃ γ : K, moebius (ι.comp K.subtype γ) y = moebius (ι t) z) ↔
      ∃ γ : K, moebius (ι.comp K.subtype γ) (moebius (ι t⁻¹) y) = z := by
    constructor
    · rintro ⟨γ, hγ⟩
      refine ⟨⟨t⁻¹ * γ * t, by simpa using ‹K.Normal›.conj_mem γ γ.2 t⁻¹⟩, ?_⟩
      rw [← moebius_mul _ _ hy]
      have h2 : ι.comp K.subtype ⟨t⁻¹ * γ * t, by simpa using ‹K.Normal›.conj_mem γ γ.2 t⁻¹⟩ *
          ι t⁻¹ = ι t⁻¹ * ι γ := by simp
      rw [h2, moebius_mul _ _ hy]
      exact (congrArg (moebius (ι t⁻¹)) hγ).trans (by rw [map_inv, moebius_inv_moebius _ hz])
    · rintro ⟨γ, rfl⟩
      refine ⟨⟨t * γ * t⁻¹, ‹K.Normal›.conj_mem γ γ.2 t⟩, ?_⟩
      rw [← moebius_mul _ _ hy, ← moebius_mul _ _ hy]
      simp [mul_assoc]
  by_cases h2 : ∃ γ : K, moebius (ι.comp K.subtype γ) y = moebius (ι t) z
  · rw [orbitDivisor_of_mem h2, orbitDivisor_of_mem (h1.1 h2)]
  · rw [orbitDivisor_of_notMem h2, orbitDivisor_of_notMem (mt h1.2 h2)]

/-- The phases of the quotient of a multiplicative function with one zero `y` and one pole and its
image under a transformation depend on `y` differentiably. -/
theorem exists_differentiableOn_phase [Group.FG K] (h : IsProperCocompact (ι.comp K.subtype))
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι.comp K.subtype γ) z = z → γ = 1) (t : Γ)
    {p : ℂ} (hp : p ∈ upperHalfPlaneSet) (γ : K) :
    ∃ Φ : ℂ → ℝ, DifferentiableOn ℝ Φ upperHalfPlaneSet ∧ ∀ y ∈ upperHalfPlaneSet, ∀ F,
      HasMultiplier (ι.comp K.subtype) (fun z =>
        (orbitDivisor (ι.comp K.subtype) y - orbitDivisor (ι.comp K.subtype) p)
          (moebius (ι t) z) -
        (orbitDivisor (ι.comp K.subtype) y - orbitDivisor (ι.comp K.subtype) p) z) F →
        F γ = Circle.exp (Φ y) := by
  obtain ⟨θ, hθ⟩ := exists_phase_eq h hfree γ
  have hd : DifferentiableOn ℝ (primitive θ) upperHalfPlaneSet := fun y hy =>
    ((hasDerivAt_primitive θ hy).differentiableAt.restrictScalars ℝ).differentiableWithinAt
  have hd' : DifferentiableOn ℝ (fun y => primitive θ (moebius (ι t⁻¹) y)) upperHalfPlaneSet :=
    fun y hy => (((hasDerivAt_primitive θ (moebius_mem _ hy)).comp y
      (hasDerivAt_moebius _ hy)).differentiableAt.restrictScalars ℝ).differentiableWithinAt
  refine ⟨fun y => ((primitive θ (moebius (ι t⁻¹) y) - primitive θ (moebius (ι t⁻¹) p)) -
    (primitive θ y - primitive θ p)).re, fun y hy => ?_, fun y hy F hF => ?_⟩
  · exact reCLM.differentiableAt.comp_differentiableWithinAt _ (((hd'.sub_const _).sub
      (hd.sub_const _)) y hy)
  · obtain ⟨F₁, h1⟩ := exists_hasMultiplier_sub hfree h (moebius_mem (ι t⁻¹) hy)
      (moebius_mem (ι t⁻¹) hp)
    obtain ⟨F₂, h2⟩ := exists_hasMultiplier_sub hfree h hy hp
    have h3 : F = F₁ * F₂⁻¹ := hF.unique h ((h1.mul h2.inv).congr fun z hz => by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, orbitDivisor_moebius t hy hz,
        orbitDivisor_moebius t hp hz]
      ring)
    rw [h3, MonoidHom.mul_apply, MonoidHom.inv_apply, hθ _ (moebius_mem _ hy) _ (moebius_mem _ hp)
      _ h1, hθ _ hy _ hp _ h2, ← Circle.exp_neg, ← Circle.exp_add, ← sub_eq_add_neg, ← sub_re]

end Cover

/-! ### General points of a torus -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] {g N : ℕ} [NeZero N]
  {ι : RelatorGroup g →* SL(2, ℝ)} {d : ZMod N} {ρ₀ : IrreducibleRep g N d} {x : Fin g × Fin 2}

/-- The characters of the entries off the diagonal do not belong to a family with one complex
parameter. -/
theorem ae_kerPhase_ne_exp (hg : 2 ≤ g) (hgN : ¬(g = 2 ∧ N = 2)) (hc : IsProperCocompact ι)
    (hρ : IsMonomial ρ₀ (rotationHom N x)) (form : V ≃ₗ[ℂ] permutedForms ι (rotationHom N x))
    {U : Set ℂ} {Φ : (rotationHom N x).ker → ℂ → ℝ} (hΦ : ∀ γ, DifferentiableOn ℝ (Φ γ) U) :
    ∀ᵐ a ∂μ, ∀ ha : IsIrreducible (torusTuple ρ₀ (form a)), ∀ i j, i ≠ j → ∀ y ∈ U,
      ∃ γ, kerPhase (isMonomial_torusRep hρ ha) i j γ ≠ Circle.exp (Φ γ y) := by
  have h1 : ∀ i j, i ≠ j → ∀ᵐ a ∂μ, ∀ ha : IsIrreducible (torusTuple ρ₀ (form a)), ∀ y ∈ U,
      ∃ γ, kerPhase (isMonomial_torusRep hρ ha) i j γ ≠ Circle.exp (Φ γ y) := fun i j hij => by
    have := FiniteDimensional.complexToReal V
    obtain ⟨γ, hγ, hL⟩ := exists_surjective_phaseDifference hc hg hgN x hij
    choose s hs using fun l => Circle.exp_surjective (kerPhase hρ i j ⟨γ l, hγ l⟩)
    have h2 := measure_setOf_exists_exp_eq μ (L := (LinearMap.pi fun l => phaseDifference (γ l) i j)
      ∘ₗ (form.toLinearMap.restrictScalars ℝ)) (hL.comp form.surjective) (U := U)
      (Φ := fun y l => Φ ⟨γ l, hγ l⟩ y - s l)
      (differentiableOn_pi.2 fun l => (hΦ _).sub_const _)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with a ha ha' y hy
    by_contra! h3
    refine ha ⟨y, hy, fun l => ?_⟩
    rw [Circle.exp_sub, ← h3, hs, eq_div_iff_mul_eq']
    refine Circle.ext ?_
    rw [Circle.coe_mul, coe_kerPhase, coe_kerPhase, entryFactor_torusRep hρ ha' (hγ l)]
    rfl
  simp only [← ae_all_iff] at h1
  filter_upwards [h1] with a h1 ha i j hij using h1 i j hij ha

/-- **The first condition at general points**: the character of an entry off the diagonal is not the
multiplier of the quotient of a function with at most one zero and one given pole and its image
under a given transformation. -/
theorem ae_not_hasMultiplier (hg : 2 ≤ g) (hgN : ¬(g = 2 ∧ N = 2)) (hc : IsProperCocompact ι)
    (hρ : IsMonomial ρ₀ (rotationHom N x)) (form : V ≃ₗ[ℂ] permutedForms ι (rotationHom N x))
    {ι' : RelatorGroup g →* SL(2, ℝ)} (hι' : IsProperCocompact ι')
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι' γ) z = z → γ = 1) (t : RelatorGroup g)
    {p : ℂ} (hp : p ∈ upperHalfPlaneSet) {K : Subgroup (RelatorGroup g)}
    (hK : K = (rotationHom N x).ker) :
    ∀ᵐ a ∂μ, IsIrreducible (torusTuple ρ₀ (form a)) → ∀ i j, i ≠ j → ∀ F : K →* Circle,
      (∀ γ : K, (F γ : ℂ) = entryFactor (torusRep ρ₀ (form a)) (rotationHom N x) γ i j) →
      ∀ E : ℂ → ℤ, (E = 0 ∨ ∃ y ∈ upperHalfPlaneSet, E = orbitDivisor (ι'.comp K.subtype) y) →
        ¬HasMultiplier (ι'.comp K.subtype) (fun z =>
          (E - orbitDivisor (ι'.comp K.subtype) p) (moebius (ι' t) z) -
            (E - orbitDivisor (ι'.comp K.subtype) p) z) F := by
  subst hK
  have hc' := isProperCocompact_comp_subtype hι' (rotationHom N x).ker
  have hfree' : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      moebius (ι'.comp (rotationHom N x).ker.subtype γ) z = z → γ = 1 := fun γ z hz h =>
    Subtype.ext (hfree γ z hz h)
  choose Φ hΦ hF using exists_differentiableOn_phase hc' hfree' t hp
  have hS : {F | HasMultiplier (ι'.comp (rotationHom N x).ker.subtype) (fun z =>
      (0 - orbitDivisor (ι'.comp (rotationHom N x).ker.subtype) p) (moebius (ι' t) z) -
        (0 - orbitDivisor (ι'.comp (rotationHom N x).ker.subtype) p) z) F}.Subsingleton :=
    fun F h F' h' => h.unique hc' h'
  filter_upwards [ae_kerPhase_ne_exp μ hg hgN hc hρ form hΦ,
    ae_kerPhase_notMem μ hg hc hρ form hS.countable] with a h1 h2 ha i j hij F hFa E hE h
  obtain rfl : F = kerPhase (isMonomial_torusRep hρ ha) i j :=
    MonoidHom.ext fun γ => Circle.ext ((hFa γ).trans (coe_kerPhase _ _ _ _).symm)
  rcases hE with rfl | ⟨y, hy, rfl⟩
  · exact h2 ha i j hij h
  · obtain ⟨γ, hγ⟩ := h1 ha i j hij y hy
    exact hγ (hF γ y hy _ h)

/-- The quotients of the characters of a general line are the characters of the entries. -/
theorem coe_lineCharacter_div {ρ : IrreducibleRep g N d} (hρ : IsMonomial ρ (rotationHom N x))
    (i j k : Fin N) (γ : (exponentSum N x).ker) :
    ((lineCharacter hρ i k / lineCharacter hρ j k) γ : ℂ) =
      entryFactor ρ (rotationHom N x) γ i j := by
  obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ γ.1
  rw [MonoidHom.div_apply, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj,
    coe_lineCharacter, coe_lineCharacter, ← hw, entryFactor_mk hρ, entryFactor_mk hρ,
    entryFactor_mk hρ, map_mul, Complex.conj_conj, mul_mul_mul_comm,
    (mul_comm _ _).trans (holonomy_mul_conj_self hρ w k), mul_one]

/-- **The lines through general points of a torus are general.** -/
theorem ae_isGeneralLine (hg : 2 ≤ g) (hgN : ¬(g = 2 ∧ N = 2)) (hc : IsProperCocompact ι)
    (hρ : IsMonomial ρ₀ (rotationHom N x)) (form : V ≃ₗ[ℂ] permutedForms ι (rotationHom N x))
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    ∀ᵐ a ∂μ, ∀ ha : IsIrreducible (torusTuple ρ₀ (form a)), ∀ p,
      IsGeneralLine h (isMonomial_torusRep hρ ha) p := by
  have hι := isProperCocompact_mirrorHom hg hh
  let k (p : {p : Fin N × Fin N // p.1 ≠ p.2}) : ZMod N :=
    ZMod.finEquiv N p.1.1 - ZMod.finEquiv N p.1.2
  have ht : ∀ p, ∃ t, (exponentSum N x t).toAdd = -k p := fun p =>
    ⟨PresentedGroup.of x ^ (-k p).val, by
      rw [map_pow, exponentSum_of, if_pos rfl, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val,
        toAdd_ofAdd]⟩
  choose t ht using ht
  have h1 := ae_all_iff.2 fun p => ae_not_hasMultiplier μ hg hgN hc hρ form hι (fun γ z hz hγ =>
    eq_one_of_moebius_eq_self hι (fun _ => isOfFinOrder_relatorGroup hg) hz hγ) (t p)
    (by simp [upperHalfPlaneSet] : I ∈ upperHalfPlaneSet) (ker_exponentSum x)
  have h2 := ae_all_iff.2 fun p => ae_prod_lineCharacter_ne μ hg hc hρ form p (k p)
  filter_upwards [h1, h2] with a h1 h2 ha p
  exact ⟨⟨t p, ht p, fun c hc hc0 E hE => h1 p ha _ _ (fun h => hc0 (by simpa [lineSheet] using h))
    _ (coe_lineCharacter_div _ _ _ _) E hE⟩, h2 p ha⟩

end LaszloRigidity

end
