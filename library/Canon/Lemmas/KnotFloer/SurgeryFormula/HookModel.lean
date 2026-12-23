/-
The model of a class of a large surgery on the hook of a knot complex.
-/
import Canon.Lemmas.FloerAnalysis.ALG.MinusEquivalence
import Canon.Lemmas.KnotFloer.SurgeryFormula.LargePlus

/-!
# The hook of a knot complex as a model

The maps over `F₂[U]` into the knot complex of level at most `s` are those that factor through the
inclusion `v ↦ U ^ max 0 (A v - s) v`, and they factor uniquely.  So a chain map of a class of a
surgery onto the knot complex is a chain map into the free complex `hookDifferential C s` followed
by the inclusion, and its part onto the hook is the constant part of that factor.  A bijection on
the homology of the hook is therefore one on hat homology into the model, and it propagates along
a step: if the maps of two neighbouring complexes agree up to homotopy after a map between them
and the new complex has no more homology, bijectivity of the old gives that of the new.

## Main definitions

* `KnotFloer.SurgeryFormula.hookInclusion A s`: the inclusion of the model.
* `KnotFloer.SurgeryFormula.hookFactor A s f`: the factor of a map of level at most `s`.
* `KnotFloer.SurgeryFormula.hookDifferential C s`: the differential of the model.

## Main results

* `KnotFloer.SurgeryFormula.hookInclusion_comp_hookFactor`: the factorisation.
* `KnotFloer.SurgeryFormula.hookPart_eq_constantPart`, `hookPart_comp`: the part onto the hook.
* `KnotFloer.SurgeryFormula.hookFactor_comm`: the factor of a chain map is one.
* `KnotFloer.SurgeryFormula.bijective_homologyMap_of_step`: one step.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis

namespace KnotFloer.SurgeryFormula

variable {G X X' : Type*}

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
private abbrev FU : Type := MvPolynomial (Fin 1) (ZMod 2)

variable (A : G → ℤ) (s : ℤ)

/-- The exponent of the hook over a generator. -/
def hookExponent (v : G) : Fin 1 →₀ ℕ := single 0 (A v - s).toNat

/-- The inclusion of the model: over `v` multiplication by `U ^ max 0 (A v - s)`. -/
def hookInclusion : (G →₀ FU) →ₗ[FU] (G →₀ FU) :=
  linearCombination FU fun v => single v (MvPolynomial.monomial (hookExponent A s v) 1)

/-- The factor of a map through the model: its entries divided by the power of the hook. -/
def hookFactor (f : (X →₀ FU) →ₗ[FU] (G →₀ FU)) : (X →₀ FU) →ₗ[FU] (G →₀ FU) :=
  linearCombination FU fun x => (f (single x 1)).sum fun v p =>
    single v (p.divMonomial (hookExponent A s v))

variable {A s}

/-- The inclusion on an element. -/
theorem hookInclusion_apply (u : G →₀ FU) (v : G) :
    hookInclusion A s u v = MvPolynomial.monomial (hookExponent A s v) 1 * u v := by
  classical
  rw [hookInclusion, linearCombination_apply, Finsupp.sum_apply]
  refine (Finsupp.sum_eq_single v (fun w _ hw => ?_) fun _ => ?_).trans ?_
  · simp [hw.symm]
  · simp
  · simp [mul_comm]

/-- The inclusion is injective. -/
theorem hookInclusion_injective : Function.Injective (hookInclusion A s) := fun u u' h =>
  Finsupp.ext fun v => by
    have := DFunLike.congr_fun h v
    simp only [hookInclusion_apply] at this
    simpa using congrArg (fun p : FU => p.divMonomial (hookExponent A s v)) this

/-- The entries of the factor. -/
theorem hookFactor_single (f : (X →₀ FU) →ₗ[FU] (G →₀ FU)) (x : X) (v : G) :
    hookFactor A s f (single x 1) v = (f (single x 1) v).divMonomial (hookExponent A s v) := by
  classical
  rw [hookFactor, linearCombination_single, one_smul, Finsupp.sum_apply]
  refine (Finsupp.sum_eq_single v (fun w _ hw => ?_) fun _ => ?_).trans single_eq_same
  · exact single_eq_of_ne hw.symm
  · simp

/-- The factor of a map through the model is that map. -/
theorem hookFactor_hookInclusion_comp (h : (X →₀ FU) →ₗ[FU] (G →₀ FU)) :
    hookFactor A s (hookInclusion A s ∘ₗ h) = h :=
  Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun v => by
    simp only [LinearMap.comp_apply, lsingle_apply, hookFactor_single, hookInclusion_apply]
    simp)

/-- A map through the model has level at most `s`. -/
theorem hasLevelLE_hookInclusion_comp (h : (X →₀ FU) →ₗ[FU] (G →₀ FU)) :
    HasLevelLE (hookInclusion A s ∘ₗ h) A s := fun x v μ hμ => by
  classical
  rw [LinearMap.comp_apply, hookInclusion_apply, MvPolynomial.mem_support_iff,
    MvPolynomial.coeff_monomial_mul'] at hμ
  split_ifs at hμ with hle
  · have := hle 0
    simp only [hookExponent, single_eq_same] at this
    omega
  · exact absurd rfl hμ

/-- The inclusion has level at most `s`. -/
theorem hasLevelLE_hookInclusion : HasLevelLE (hookInclusion A s) A s := by
  simpa using hasLevelLE_hookInclusion_comp (A := A) (s := s) LinearMap.id

/-- **The factorisation** of a map of level at most `s`. -/
theorem hookInclusion_comp_hookFactor {f : (X →₀ FU) →ₗ[FU] (G →₀ FU)} (hf : HasLevelLE f A s) :
    hookInclusion A s ∘ₗ hookFactor A s f = f :=
  Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun v => MvPolynomial.ext _ _
    fun μ => by
      classical
      simp only [LinearMap.comp_apply, lsingle_apply, hookFactor_single, hookInclusion_apply,
        MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_divMonomial, one_mul]
      split_ifs with hle
      · rw [add_tsub_cancel_of_le hle]
      · by_contra hne
        refine hle fun i => ?_
        have := hf x v μ (MvPolynomial.mem_support_iff.2 (Ne.symm hne))
        rw [Subsingleton.elim i 0, hookExponent, single_eq_same]
        omega)

/-- **The part onto the hook** is the constant part of the factor. -/
theorem hookPart_eq_constantPart (f : (X →₀ FU) →ₗ[FU] (G →₀ FU)) :
    hookPart f A s = constantPart (hookFactor A s f) :=
  Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun v => by
    simp only [LinearMap.comp_apply, lsingle_apply, hookPart_single, constantPart_single,
      constantTerms, Finsupp.mapRange.addMonoidHom_apply, mapRange_apply, hookFactor_single,
      RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, MvPolynomial.constantCoeff_eq,
      MvPolynomial.coeff_divMonomial, add_zero, hookExponent])

/-- The inclusion is the identity onto the hook. -/
theorem hookPart_hookInclusion : hookPart (hookInclusion A s) A s = LinearMap.id := by
  rw [hookPart_eq_constantPart, ← LinearMap.comp_id (hookInclusion A s),
    hookFactor_hookInclusion_comp, constantPart_id]

/-- The part onto the hook of a composite: only the constant part of the first map matters. -/
theorem hookPart_comp {f : (X' →₀ FU) →ₗ[FU] (G →₀ FU)} (hf : HasLevelLE f A s)
    (E : (X →₀ FU) →ₗ[FU] (X' →₀ FU)) :
    hookPart (f ∘ₗ E) A s = hookPart f A s ∘ₗ constantPart E := by
  conv_lhs => rw [← hookInclusion_comp_hookFactor hf, LinearMap.comp_assoc]
  rw [hookPart_eq_constantPart, hookFactor_hookInclusion_comp, constantPart_comp,
    ← hookPart_eq_constantPart]

section Complex

variable {C : KnotComplex G}

/-- The differential keeps the bound on the level. -/
theorem hasLevelLE_differential_comp {f : (X →₀ FU) →ₗ[FU] (G →₀ FU)}
    (hf : HasLevelLE f C.alexander s) : HasLevelLE (C.differential ∘ₗ f) C.alexander s := by
  classical
  intro x v μ hμ
  rw [LinearMap.comp_apply, ← Finsupp.sum_single (f (single x 1)), Finsupp.sum] at hμ
  simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at hμ
  obtain ⟨w, -, hw⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hμ)
  rw [← smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul] at hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hw)
  have h₁ := hf x w a ha
  have h₂ := C.alexander_differential w v b hb
  simp only [Finsupp.add_apply, Nat.cast_add]
  omega

variable (C s)

/-- The differential of the model. -/
def hookDifferential : (G →₀ FU) →ₗ[FU] (G →₀ FU) :=
  hookFactor C.alexander s (C.differential ∘ₗ hookInclusion C.alexander s)

/-- The inclusion of the model is a chain map. -/
theorem hookInclusion_comp_hookDifferential :
    hookInclusion C.alexander s ∘ₗ hookDifferential s C =
      C.differential ∘ₗ hookInclusion C.alexander s :=
  hookInclusion_comp_hookFactor (hasLevelLE_differential_comp hasLevelLE_hookInclusion)

/-- The model squares to zero. -/
theorem hookDifferential_sq : hookDifferential s C ∘ₗ hookDifferential s C = 0 :=
  LinearMap.ext fun u => hookInclusion_injective (by
    have h := LinearMap.congr_fun (hookInclusion_comp_hookDifferential s C)
    have hsq := LinearMap.congr_fun C.differential_sq (hookInclusion C.alexander s u)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h hsq ⊢
    rw [h, h, hsq, map_zero])

variable {C s}

/-- The factor of a chain map of level at most `s` is a chain map into the model. -/
theorem hookFactor_comm {f : (X →₀ FU) →ₗ[FU] (G →₀ FU)} (hf : HasLevelLE f C.alexander s)
    {δ : (X →₀ FU) →ₗ[FU] (X →₀ FU)} (hfd : f ∘ₗ δ = C.differential ∘ₗ f) :
    hookFactor C.alexander s f ∘ₗ δ = hookDifferential s C ∘ₗ hookFactor C.alexander s f :=
  LinearMap.ext fun u => hookInclusion_injective (by
    have h := LinearMap.congr_fun (hookInclusion_comp_hookFactor hf)
    have hD := LinearMap.congr_fun (hookInclusion_comp_hookDifferential s C)
    have hf' := LinearMap.congr_fun hfd
    simp only [LinearMap.comp_apply] at h hD hf' ⊢
    rw [h, hD, h, hf'])

/-- The part onto the hook of a chain map is a chain map. -/
theorem hookPart_comm {f : (X →₀ FU) →ₗ[FU] (G →₀ FU)} (hf : HasLevelLE f C.alexander s)
    {δ : (X →₀ FU) →ₗ[FU] (X →₀ FU)} (hfd : f ∘ₗ δ = C.differential ∘ₗ f) :
    hookPart f C.alexander s ∘ₗ constantPart δ =
      constantPart (hookDifferential s C) ∘ₗ hookPart f C.alexander s := by
  rw [hookPart_eq_constantPart, ← constantPart_comp, ← constantPart_comp, hookFactor_comm hf hfd]

end Complex

section Step

variable {U V W : Type*} [AddCommGroup U] [Module (ZMod 2) U] [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W] {δU : U →ₗ[ZMod 2] U} {δV : V →ₗ[ZMod 2] V}
  {δW : W →ₗ[ZMod 2] W}

/-- **One step.**  If `Ψ' ∘ E` is homotopic to `Ψ`, the latter is bijective on homology and the
middle complex has no more homology than the first, then `Ψ'` is bijective on homology. -/
theorem bijective_homologyMap_of_step [Module.Finite (ZMod 2) V] {Ψ : U →ₗ[ZMod 2] W}
    (hΨ : Ψ ∘ₗ δU = δW ∘ₗ Ψ) {E : U →ₗ[ZMod 2] V} (hE : E ∘ₗ δU = δV ∘ₗ E)
    {Ψ' : V →ₗ[ZMod 2] W} (hΨ' : Ψ' ∘ₗ δV = δW ∘ₗ Ψ') {H : U →ₗ[ZMod 2] W}
    (hH : δW ∘ₗ H + H ∘ₗ δU = Ψ' ∘ₗ E - Ψ) (hb : Function.Bijective (homologyMap Ψ hΨ))
    (hle : Module.finrank (ZMod 2) (differentialHomology δV) ≤
      Module.finrank (ZMod 2) (differentialHomology δU)) :
    Function.Bijective (homologyMap Ψ' hΨ') := by
  have hcomp : homologyMap Ψ' hΨ' ∘ₗ homologyMap E hE = homologyMap Ψ hΨ := by
    rw [← homologyMap_comp]
    exact homologyMap_eq_of_homotopic _ _ H hH
  have hs : Function.Surjective (homologyMap Ψ' hΨ') := fun c => by
    obtain ⟨a, rfl⟩ := hb.2 c
    exact ⟨homologyMap E hE a, LinearMap.congr_fun hcomp a⟩
  have := finite_differentialHomology δV
  have : Module.Finite (ZMod 2) (differentialHomology δW) := Module.Finite.of_surjective _ hs
  have heq := (LinearEquiv.ofBijective _ hb).finrank_eq
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm (hle.trans_eq heq)
    (LinearMap.finrank_le_finrank_of_surjective hs))).2 hs, hs⟩

end Step

end KnotFloer.SurgeryFormula

end
