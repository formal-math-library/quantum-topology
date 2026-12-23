/-
General points of a surface and general points of a torus of monomial representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.GeneralPoint
import Canon.Lemmas.FurtherProofs.LaszloRigidity.LineEndomorphism
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Phases
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Torus

/-!
# General position

At all but countably many points of a surface some differential has a simple zero, and some has no
zero.  Along a torus of monomial representations the characters of the entries avoid a countable set
for almost all parameters.  So at almost all of them no endomorphism obstructs the lines.

## Main results

* `LaszloRigidity.exists_countable_differentials`: general marked points.
* `LaszloRigidity.ae_kerPhase_notMem`: general points of a torus.
* `LaszloRigidity.ae_hasNoLineEndomorphism`: the lines through general points.
-/

open Complex Set Filter Topology FlatConnection Matrix QuantumRep.SUn MeasureTheory
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open FurtherProofs.LaszloSection LaszloRoute
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace LaszloRigidity

/-- The pullback of a differential under a transformation, for the conjugate group. -/
theorem exists_differentials_comp {Γ : Type*} [Group Γ] {ι ι' : Γ →* SL(2, ℝ)} {s : SL(2, ℝ)}
    (hs : ∀ γ, s * ι' γ = ι γ * s) (ω : differentials ι) :
    ∃ ω' : differentials ι', ∀ z ∈ upperHalfPlaneSet,
      ω'.1 z = deriv (moebius s) z * ω.1 (moebius s z) := by
  let f : ℂ → ℂ := fun z => deriv (moebius s) z * ω.1 (moebius s z)
  refine ⟨⟨upperHalfPlaneSet.indicator f, ?_, fun γ z hz => ?_, fun z hz =>
    indicator_of_notMem hz f⟩, fun z hz => indicator_of_mem hz f⟩
  · refine DifferentiableOn.congr (f := f) (fun z hz => ?_) fun z hz => indicator_of_mem hz f
    exact ((analyticAt_moebius s hz).1.deriv.differentiableAt.mul
      ((analyticAt_differentials ω (moebius_mem s hz)).differentiableAt.comp z
        (analyticAt_moebius s hz).1.differentiableAt)).differentiableWithinAt
  · have hz' := moebius_mem (ι' γ) hz
    rw [indicator_of_mem hz', indicator_of_mem hz]
    simp only [f]
    rw [← moebius_mul _ _ hz, hs, moebius_mul _ _ hz, ω.2.2.1 γ _ (moebius_mem s hz)]
    have h1 := (hasDerivAt_moebius s hz').comp z (hasDerivAt_moebius (ι' γ) hz)
    have h2 := (hasDerivAt_moebius (ι γ) (moebius_mem s hz)).comp z (hasDerivAt_moebius s hz)
    have h3 : moebius s ∘ moebius (ι' γ) =ᶠ[𝓝 z] moebius (ι γ) ∘ moebius s := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
      rw [Function.comp_apply, Function.comp_apply, ← moebius_mul _ _ hw, hs, moebius_mul _ _ hw]
    have h4 := (h1.congr_of_eventuallyEq h3.symm).unique h2
    rw [deriv_moebius_eq _ hz', deriv_moebius_eq _ hz]
    have h5 := automorphyFactor_ne_zero (ι' γ) hz
    have h6 := automorphyFactor_ne_zero (ι γ) (moebius_mem s hz)
    have h7 : (automorphyFactor s (moebius (ι' γ) z) ^ 2)⁻¹ * (automorphyFactor (ι' γ) z ^ 2)⁻¹ =
      (automorphyFactor (ι γ) (moebius s z) ^ 2)⁻¹ * (automorphyFactor s z ^ 2)⁻¹ := h4
    rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero 2 h5)] at h7
    rw [h7]
    field_simp

variable {g N : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- **General marked points.** If a marking is conjugated so that another point becomes the marked
one, differentials with a simple zero and with no zero there exist for all but countably many
points. -/
theorem exists_countable_differentials (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) :
    ∃ B : Set ℂ, B.Countable ∧ ∀ (t : SL(2, ℝ)) (h' : SurfaceGroupExtension g →* SL(2, ℝ)),
      IsTeichmullerPoint h' → (∀ x, markedGenerator h' x = t⁻¹ * markedGenerator h x * t) →
      moebius t I ∉ B → (∃ ω : differentials (mirrorHom h'), meromorphicOrderAt ω.1 I = 1) ∧
        ∃ ω : differentials (mirrorHom h'), ω.1 I ≠ 0 := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hc := isProperCocompact_mirrorHom hg hh
  have : Nontrivial (differentials (mirrorHom h)) := Module.nontrivial_of_finrank_pos (R := ℂ) (by
    rw [finrank_differentials hc]
    omega)
  obtain ⟨ω₀, h0⟩ := exists_ne (0 : differentials (mirrorHom h))
  obtain ⟨ω₁, hω⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℂ) (by
    rw [finrank_differentials hc]
    omega) h0
  refine ⟨mirror ⁻¹' {z ∈ upperHalfPlaneSet | ¬IsGeneral 1 ω₀ ω₁ z},
    (countable_setOf_not_isGeneral hω 1).preimage mirror.injective, fun t h' hh' ht htB => ?_⟩
  have hs : ∀ γ, reflectConj t * mirrorHom h' γ = mirrorHom h γ * reflectConj t := fun γ => by
    rw [show mirrorHom h' = (MulAut.conj (reflectConj t)⁻¹).toMonoidHom.comp (mirrorHom h) from
      PresentedGroup.ext fun x => by
        rw [MonoidHom.comp_apply, mirrorHom_of hg hh', mirrorHom_of hg hh]
        refine (congrArg reflectConj (ht x)).trans ?_
        simp only [map_mul, map_inv, MulEquiv.coe_toMonoidHom]
        rfl]
    simp [mul_assoc]
  have h1 : moebius (reflectConj t) I = mirror (moebius t I) := by
    rw [moebius_reflectConj, mirror_I]
  have h2 := moebius_mem (reflectConj t) hI
  have h3 : IsGeneral 1 ω₀ ω₁ (moebius (reflectConj t) I) := by
    by_contra hn
    exact htB ⟨h1 ▸ h2, h1 ▸ hn⟩
  have h4 : deriv (moebius (reflectConj t)) I ≠ 0 := (analyticAt_moebius _ hI).2
  constructor
  · obtain ⟨ω, hω⟩ := h3.exists_eq_one
    obtain ⟨ω', hω'⟩ := exists_differentials_comp hs ω
    refine ⟨ω', ?_⟩
    rw [meromorphicOrderAt_congr (f₂ := deriv (moebius (reflectConj t)) *
      ω.1 ∘ moebius (reflectConj t)) (nhdsWithin_le_nhds (by
        filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hI] with z hz using hω' z hz)),
      meromorphicOrderAt_mul_of_ne_zero (analyticAt_moebius _ hI).1.deriv h4,
      meromorphicOrderAt_comp_of_deriv_ne_zero (analyticAt_moebius _ hI).1 h4, hω]
  · obtain ⟨ω', hω'⟩ := exists_differentials_comp hs ω₀
    exact ⟨ω', by rw [hω' I hI]; exact mul_ne_zero h4 h3.left⟩

/-! ### General points of a torus -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

/-- The phase of a real functional that is not zero has a given value on a null set. -/
theorem measure_setOf_exp_eq {L : V →ₗ[ℝ] ℝ} (hL : L ≠ 0) (c : ℂ) :
    μ {a | exp (L a * I) = c} = 0 := by
  have := FiniteDimensional.complexToReal V
  have h1 : ∀ r, μ {a | L a = r} = 0 := fun r => by
    rcases Set.eq_empty_or_nonempty {a | L a = r} with h | ⟨b, hb⟩
    · rw [h, measure_empty]
    · have h2 := Measure.addHaar_submodule μ L.ker fun h => hL (LinearMap.ker_eq_top.1 h)
      rw [← measure_preimage_add_right μ (-b)] at h2
      refine (congrArg μ (Set.ext fun a => ?_)).trans h2
      change L a = r ↔ L (a + -b) = 0
      rw [map_add, map_neg, show L b = r from hb, ← sub_eq_add_neg, sub_eq_zero]
  rcases Set.eq_empty_or_nonempty {a | exp (L a * I) = c} with h | ⟨b, hb⟩
  · rw [h, measure_empty]
  · refine measure_mono_null (t := ⋃ m : ℤ, {a | L a = L b + m * (2 * Real.pi)}) (fun a ha => ?_)
      (measure_iUnion_null fun m => h1 _)
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 (Eq.trans ha hb.symm)
    refine mem_iUnion.2 ⟨m, ?_⟩
    have h2 := congrArg im hm
    simpa using h2

variable {ι : RelatorGroup g →* SL(2, ℝ)} {σ : RelatorGroup g →* Equiv.Perm (Fin N)}
  {d : ZMod N} {ρ₀ : IrreducibleRep g N d}

/-- The factor of an entry along a torus, on the kernel of the permutations. -/
theorem entryFactor_torusRep (hρ : IsMonomial ρ₀ σ) {q : permutedForms ι σ}
    (hq : IsIrreducible (torusTuple ρ₀ q)) {γ : RelatorGroup g} (hγ : σ γ = 1) (i j : Fin N) :
    entryFactor (torusRep ρ₀ q) σ γ i j =
      exp (phaseDifference γ i j q * I) * entryFactor ρ₀ σ γ i j := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
  rw [entryFactor_mk (isMonomial_torusRep hρ hq), entryFactor_mk hρ, hγ, Equiv.Perm.one_apply,
    Equiv.Perm.one_apply, holonomy_torusRep hρ hq, phaseMatrix, diagonal_mul, diagonal_mul, map_mul,
    ← exp_conj]
  change _ = exp ((formPhase q (PresentedGroup.mk _ w) i - formPhase q (PresentedGroup.mk _ w) j :
    ℝ) * I) * _
  rw [ofReal_sub, sub_mul, exp_sub, div_eq_mul_inv, ← exp_neg]
  simp only [map_mul, conj_ofReal, conj_I, mul_neg]
  ring

/-- **General points of a torus**: the characters of the entries off the diagonal are not in a given
countable set. -/
theorem ae_kerPhase_notMem [NeZero N] (hg : 2 ≤ g) (hc : IsProperCocompact ι) {x : Fin g × Fin 2}
    (hρ : IsMonomial ρ₀ (rotationHom N x)) (form : V ≃ₗ[ℂ] permutedForms ι (rotationHom N x))
    {S : Set ((rotationHom N x).ker →* Circle)} (hS : S.Countable) :
    ∀ᵐ a ∂μ, ∀ ha : IsIrreducible (torusTuple ρ₀ (form a)), ∀ i j, i ≠ j →
      kerPhase (isMonomial_torusRep hρ ha) i j ∉ S := by
  obtain ⟨l, hl⟩ : ∃ l : Fin g, l ≠ x.1 := by
    have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.2 hg
    exact exists_ne x.1
  have hσ : ∀ y, y ≠ x → rotationHom N x (PresentedGroup.of y) = 1 := fun y hy =>
    Equiv.ext fun m => (ZMod.finEquiv N).injective (by
      rw [finEquiv_rotationHom, exponentSum_of, if_neg hy, toAdd_one, add_zero,
        Equiv.Perm.one_apply])
  have hγ := hσ (l, 0) fun h => hl (congrArg Prod.fst h)
  let L (i j : Fin N) : V →ₗ[ℝ] ℝ := (phaseDifference (PresentedGroup.of (l, 0)) i j).comp
    (form.toLinearMap.restrictScalars ℝ)
  have hL : ∀ i j, i ≠ j → L i j ≠ 0 := fun i j hij h0 => by
    obtain ⟨q, hq⟩ := exists_form_sub_eq (σ := rotationHom N x) hc x.1
      (fun i y hi => hσ _ fun h => hi (congrArg Prod.fst h)) (Equiv.ext fun m =>
        (ZMod.finEquiv N).injective (by
          simp only [Equiv.Perm.mul_apply, finEquiv_rotationHom]
          ring)) fun _ => Pi.single i 1
    have h1 := (congrArg (· (form.symm q)) h0).symm.trans
      ((congrArg (phaseDifference (PresentedGroup.of (l, 0)) i j) (form.apply_symm_apply q)).trans
        (hq l 0 hl i j))
    simp [hij.symm] at h1
  have := hS.to_subtype
  have h1 : ∀ᵐ a ∂μ, ∀ (F : S) (i j : Fin N), i ≠ j → exp (L i j a * I) ≠
      F.1 ⟨PresentedGroup.of (l, 0), hγ⟩ / entryFactor ρ₀ (rotationHom N x)
        (PresentedGroup.of (l, 0)) i j := by
    simp only [eventually_countable_forall]
    exact fun F i j hij => ae_iff.2 (by simpa using measure_setOf_exp_eq μ (hL i j hij) _)
  filter_upwards [h1] with a h1 ha i j hij hF
  refine h1 ⟨_, hF⟩ i j hij ((eq_div_iff fun h0 => ?_).2 ?_)
  · simpa [h0] using norm_entryFactor hρ (PresentedGroup.of (l, 0)) i j
  · exact (entryFactor_torusRep hρ ha hγ i j).symm.trans
      (coe_kerPhase (isMonomial_torusRep hρ ha) i j ⟨_, hγ⟩).symm

/-- **At general points of a torus no endomorphism obstructs the lines.** -/
theorem ae_hasNoLineEndomorphism [NeZero N] (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hω : ∃ ω : differentials (mirrorHom h), meromorphicOrderAt ω.1 I = 1)
    (hω' : ∃ ω : differentials (mirrorHom h), ω.1 I ≠ 0) (hc : IsProperCocompact ι)
    {x : Fin g × Fin 2} (hρ : IsMonomial ρ₀ (rotationHom N x))
    (form : V ≃ₗ[ℂ] permutedForms ι (rotationHom N x)) :
    ∀ᵐ a ∂μ, IsIrreducible (torusTuple ρ₀ (form a)) → ∀ p,
      HasNoLineEndomorphism (mirrorMarking h) (values (tuple (torusRep ρ₀ (form a)))) p := by
  obtain ⟨ω, hω⟩ := hω
  obtain ⟨ω', hω'⟩ := hω'
  obtain ⟨S, hS, h1⟩ := exists_finite_hasNoLineEndomorphism hg hh (exists_rotationHom_eq x)
    (fun r s => ⟨(ZMod.finEquiv N).toEquiv.trans ((Equiv.addRight (ZMod.finEquiv N s -
      ZMod.finEquiv N r)).trans (ZMod.finEquiv N).toEquiv.symm), fun γ t =>
        (ZMod.finEquiv N).injective (by simp [finEquiv_rotationHom]; ring), by simp⟩) hω hω'
  filter_upwards [ae_kerPhase_notMem μ hg hc hρ form hS.countable] with a h2 ha
  exact h1 _ (isMonomial_torusRep hρ ha) (h2 ha)

end LaszloRigidity
