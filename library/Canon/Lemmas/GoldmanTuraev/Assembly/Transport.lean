/-
Operations given on classes, seen through an expansion.
-/
import Canon.Lemmas.GoldmanTuraev.Bridge.Exponential
import Canon.Lemmas.GoldmanTuraev.Completion.Carries
import Canon.Lemmas.GoldmanTuraev.Completion.Induced
import Canon.Lemmas.GoldmanTuraev.Solutions.Fits

/-!
# Transport of operations given on classes

When a tuple `u` fits the special expansion `θ`, the value of `θ` at a word in the generators is
`exp (-u)` of the exponential one.  An operation on `K|π|` is transported exactly as soon as it is
so on the classes of a family that covers all free classes.

## Main results

* `GoldmanTuraev.apply_lift_eq_tanExp_thetaExp`, `GoldmanTuraev.exists_isSpecialExpansion_tanExp`
* `GoldmanTuraev.extendLoops_bracket_of_values`, `GoldmanTuraev.pairCoeff_cobracket_iff`
-/

open scoped TensorProduct

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

open KV GradedCompletion

variable {K : Type*} [Field K] {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}

section Fits

variable [CharZero K] {θ : P.Pi →* Ass K (Fin n)} {u : Fin n → Ass K (Fin n)}

/-- A tangential automorphism as a homomorphism of the multiplicative monoids. -/
def tanExpHom (u : Fin n → Ass K (Fin n)) : Ass K (Fin n) →* Ass K (Fin n) where
  toFun := tanExp u
  map_one' := (isFilteredAlgHom_tanExp u).1
  map_mul' := (isFilteredAlgHom_tanExp u).2.1

/-- The values at the generators of a fitting special expansion. -/
theorem apply_eq_tanExp_exp_gen (hθ : IsSpecialExpansion γ θ)
    (hfit : ∀ i, tanExp (-u) (Ass.gen i) = log (θ (γ i))) (i : Fin n) :
    θ (γ i) = tanExp (-u) (exp (Ass.gen i)) := by
  rw [(isFilteredAlgHom_tanExp (-u)).map_exp (by simp [Ass.coeff_gen]), hfit, exp_log_apply hθ]

/-- A fitting special expansion at a word in the generators. -/
theorem apply_lift_eq_tanExp_thetaExp (hθ : IsSpecialExpansion γ θ)
    (hfit : ∀ i, tanExp (-u) (Ass.gen i) = log (θ (γ i))) (g : FreeGroup (Fin n)) :
    θ (FreeGroup.lift γ g) = tanExp (-u) (thetaExp g) := by
  have h : (θ.comp (FreeGroup.lift γ)).toHomUnits =
      ((tanExpHom (-u)).comp thetaExp).toHomUnits :=
    FreeGroup.ext_hom _ _ fun i => Units.ext (by
      simp only [MonoidHom.coe_toHomUnits, MonoidHom.comp_apply, FreeGroup.lift_apply_of,
        thetaExp_of]
      exact apply_eq_tanExp_exp_gen hθ hfit i)
  exact congrArg (fun e : FreeGroup (Fin n) →* (Ass K (Fin n))ˣ =>
    ((e g : (Ass K (Fin n))ˣ) : Ass K (Fin n))) h

/-- A tuple of Lie series that solves the first equation has a special expansion with the values
`exp (-u) (e^{xᵢ})`, and it fits this expansion. -/
theorem exists_isSpecialExpansion_tanExp (hγ : P.IsStandardSystem γ)
    (hu : ∀ i, u i ∈ lie K (Fin n)) (hsum : tanExp u (∑ i, Ass.gen i) = bchList n) :
    ∃ θ : P.Pi →* Ass K (Fin n), IsSpecialExpansion γ θ ∧
      (∀ i, θ (γ i) = tanExp (-u) (exp (Ass.gen i))) ∧
      ∀ i, tanExp (-u) (Ass.gen i) = log (θ (γ i)) := by
  obtain ⟨θ, hθ, hv⟩ := exists_isSpecialExpansion hγ
    (fun i => exists_tanExp_exp_gen_eq_exp_conj (a := -u)
      (fun j => (lie K (Fin n)).neg_mem (hu j)) i) (tanExp_neg_prod_exp_gen hsum)
  refine ⟨θ, hθ, hv, fun i => ?_⟩
  have h0 : Ass.coeff [] (Ass.gen i : Ass K (Fin n)) = 0 := by simp [Ass.coeff_gen]
  have hT := isFilteredAlgHom_tanExp (-u)
  rw [hv, hT.map_exp h0, log_exp (Ass.component_zero_eq_zero_iff.2 (hT.coeff_nil h0))]

end Fits

section Values

variable {X : Type*} {c : X → Goldman.FreeLoopClass P.carrier}
  {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)} {T : X → CyclicSeries K (Fin n)}

/-- A bracket that is transported exactly on classes is so everywhere. -/
theorem extendLoops_bracket_of_values (hc : Function.Surjective c) (hT : ∀ x, f (c x) = T x)
    {br : LoopModule K P →ₗ[K] LoopModule K P →ₗ[K] LoopModule K P} {cb : X → X → (X →₀ K)}
    {β : Cycle (Fin n) → Cycle (Fin n) → Cycle (Fin n) → K}
    (hbr : ∀ x y, br (Finsupp.single (c x) 1) (Finsupp.single (c y) 1) =
      Finsupp.mapDomain c (cb x y))
    (hcb : ∀ x y, Finsupp.linearCombination K T (cb x y) = extendBracket β (T x) (T y))
    (a b : LoopModule K P) :
    extendLoops f (br a b) = extendBracket β (extendLoops f a) (extendLoops f b) := by
  obtain ⟨B, hB⟩ := exists_extendBracket_linear β
  have h : br.compr₂ (extendLoops f) = B.compl₁₂ (extendLoops f) (extendLoops f) := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.lhom_ext' fun q =>
      LinearMap.ext_ring ?_)
    obtain ⟨x, rfl⟩ := hc p
    obtain ⟨y, rfl⟩ := hc q
    have e : f ∘ c = T := funext hT
    simp [hB, hbr, extendLoops, Finsupp.linearCombination_mapDomain, e, hcb, hT]
  exact (LinearMap.congr_fun₂ h a b).trans (hB _ _)

/-- The coefficient of a pair of cyclic words in a combination of pairs of classes. -/
theorem pairCoeff_linearCombination_tmul (hT : ∀ x, f (c x) = T x)
    (cd : Cycle (Fin n) × Cycle (Fin n)) (z : X × X →₀ K) :
    pairCoeff f cd (Finsupp.linearCombination K
        (fun p : X × X => Finsupp.single (c p.1) (1 : K) ⊗ₜ[K] Finsupp.single (c p.2) (1 : K)) z) =
      Finsupp.linearCombination K (fun p : X × X => T p.1 cd.1 * T p.2 cd.2) z := by
  rw [Finsupp.apply_linearCombination]
  congr 2
  funext p
  simp [pairCoeff, extendLoops, hT]

/-- A cobracket is transported exactly if and only if it is so on classes. -/
theorem pairCoeff_cobracket_iff (hc : Function.Surjective c) (hT : ∀ x, f (c x) = T x)
    {δ : LoopModule K P →ₗ[K] LoopModule K P ⊗[K] LoopModule K P} {cc : X → (X × X →₀ K)}
    {ρ : Cycle (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K}
    (hδ : ∀ x, δ (Finsupp.single (c x) 1) = Finsupp.linearCombination K
      (fun p : X × X => Finsupp.single (c p.1) (1 : K) ⊗ₜ[K] Finsupp.single (c p.2) (1 : K))
      (cc x))
    (cd : Cycle (Fin n) × Cycle (Fin n)) :
    (∀ a, pairCoeff f cd (δ a) = extendCobracket ρ (extendLoops f a) cd) ↔
      ∀ x, Finsupp.linearCombination K (fun p : X × X => T p.1 cd.1 * T p.2 cd.2) (cc x) =
        extendCobracket ρ (T x) cd := by
  refine ⟨fun h x => ?_, fun h a => ?_⟩
  · have := h (Finsupp.single (c x) 1)
    rwa [hδ, pairCoeff_linearCombination_tmul hT, extendLoops,
      Finsupp.linearCombination_single, one_smul, hT] at this
  · induction a using Finsupp.induction_linear with
    | zero => simp [extendCobracket]
    | add a b ha hb =>
      simp only [map_add, ha, hb, extendCobracket, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    | single p r =>
      obtain ⟨x, rfl⟩ := hc p
      have := h x
      rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, hδ,
        pairCoeff_linearCombination_tmul hT, this]
      simp [extendLoops, hT, extendCobracket, Finset.mul_sum, mul_assoc]

end Values

end GoldmanTuraev

end
