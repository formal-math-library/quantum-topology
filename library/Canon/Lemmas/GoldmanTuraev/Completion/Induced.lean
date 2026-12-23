/-
Expansions from their values, and their maps of free classes.
-/
import Canon.Lemmas.GoldmanTuraev.ExpansionLeading
import Canon.Lemmas.KashiwaraVergne.Friedrichs

/-!
# Expansions from their values

Free classes of based loops agree exactly for conjugate loops, so a homomorphism to series induces
a map of free classes, unique when every free class comes from a based loop.  A special expansion
is given by the values at free generators.  The pairs with a trivial loop are those that carry no
coefficient at pairs of nonempty cyclic words.

## Main results

* `GoldmanTuraev.exists_isInducedMap`, `GoldmanTuraev.IsInducedMap.unique`
* `GoldmanTuraev.exists_isSpecialExpansion`, `GoldmanTuraev.hom_eq_of_forall_apply_eq`
* `GoldmanTuraev.pairCoeff_eq_zero_of_mem_trivialPairs`,
  `GoldmanTuraev.wordLift_tmul_mem_trivialPairs`
-/

open scoped TensorProduct

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

open KV GradedCompletion

variable {K : Type*} [Field K] {n : ℕ} {P : PlanarSurface n}

/-- A homomorphism to series induces a map of free classes. -/
theorem exists_isInducedMap (hc : Function.Surjective P.classOf) (θ : P.Pi →* Ass K (Fin n)) :
    ∃ f, IsInducedMap θ f := by
  refine ⟨fun x => Ass.cyclicClass (θ (Function.surjInv hc x)), fun α => ?_⟩
  obtain ⟨c, hα⟩ := exists_eq_conj_of_classOf_eq (Function.surjInv_eq hc (P.classOf α))
  show _ = Ass.cyclicClass (θ α)
  conv_rhs => rw [hα, θ.map_mul, θ.map_mul, Ass.cyclicClass_mul_comm, ← mul_assoc, ← θ.map_mul,
    inv_mul_cancel, θ.map_one, one_mul]

/-- A homomorphism on a group to a monoid is determined by its values at generators. -/
theorem hom_eq_of_forall_apply_eq {γ : Fin n → P.Pi}
    (hγ : Function.Surjective (FreeGroup.lift γ)) {θ θ' : P.Pi →* Ass K (Fin n)}
    (h : ∀ i, θ (γ i) = θ' (γ i)) : θ = θ' := by
  have key : θ.toHomUnits.comp (FreeGroup.lift γ) = θ'.toHomUnits.comp (FreeGroup.lift γ) :=
    FreeGroup.ext_hom _ _ fun i => Units.ext (by simpa using h i)
  refine MonoidHom.ext fun g => ?_
  obtain ⟨w, rfl⟩ := hγ g
  exact congrArg (fun e : FreeGroup (Fin n) →* (Ass K (Fin n))ˣ => ((e w : (Ass K (Fin n))ˣ) :
    Ass K (Fin n))) key

/-- The lift of the empty word is the trivial loop. -/
theorem wordLift_eq_trivialLoop (γ : Fin n → P.Pi) {c : Cycle (Fin n)} (hc : c.length = 0) :
    wordLift γ c = trivialLoop K P := by
  have : cycleWord c = [] := List.length_eq_zero_iff.1 (by rw [length_cycleWord, hc])
  rw [wordLift, this, List.map_nil, List.prod_nil, MonoidAlgebra.one_def,
    MonoidAlgebra.coeff_single, Finsupp.mapDomain_single, trivialLoop]

/-- A pair with a trivial loop has no coefficient at pairs of nonempty cyclic words. -/
theorem pairCoeff_eq_zero_of_mem_trivialPairs {θ : P.Pi →* Ass K (Fin n)}
    {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)} (hf : IsInducedMap θ f)
    {z : LoopModule K P ⊗[K] LoopModule K P} (hz : z ∈ trivialPairs K P)
    {cd : Cycle (Fin n) × Cycle (Fin n)} (hcd : cd.1.length ≠ 0 ∧ cd.2.length ≠ 0) :
    pairCoeff f cd z = 0 := by
  have h1 : ∀ c : Cycle (Fin n), c.length ≠ 0 → extendLoops f (trivialLoop K P) c = 0 := by
    intro c hc
    rw [trivialLoop, extendLoops, Finsupp.linearCombination_single, one_smul, hf, map_one]
    have := Ass.cyclicClass_prod_gen (K := K) ([] : List (Fin n)) c
    rw [List.map_nil, List.prod_nil] at this
    rw [this, if_neg]
    rintro rfl
    exact hc rfl
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · simp [pairCoeff, h1 _ hcd.1]
    · simp [pairCoeff, h1 _ hcd.2]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

/-- The lifts of a pair with an empty word form a pair with a trivial loop. -/
theorem wordLift_tmul_mem_trivialPairs (γ : Fin n → P.Pi)
    {cd : Cycle (Fin n) × Cycle (Fin n)}
    (hcd : cd ∉ {cd : Cycle (Fin n) × Cycle (Fin n) | cd.1.length ≠ 0 ∧ cd.2.length ≠ 0}) :
    wordLift γ cd.1 ⊗ₜ[K] wordLift γ cd.2 ∈ trivialPairs K P := by
  simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hcd
  rcases hcd with h | h <;> rw [wordLift_eq_trivialLoop γ h]
  · exact Submodule.subset_span (Or.inl ⟨_, rfl⟩)
  · exact Submodule.subset_span (Or.inr ⟨_, rfl⟩)

variable [CharZero K]

/-- Values at free generators conjugate to the `e^{xᵢ}` whose product is `e^{x₁ + ⋯ + xₙ}` define
a special expansion. -/
theorem exists_isSpecialExpansion {γ : Fin n → P.Pi} (hγ : P.IsStandardSystem γ)
    {a : Fin n → Ass K (Fin n)}
    (ha : ∀ i, ∃ v ∈ lie K (Fin n), a i = exp v * exp (Ass.gen i) * exp (-v))
    (hprod : (List.ofFn a).prod = exp (∑ i, Ass.gen i)) :
    ∃ θ : P.Pi →* Ass K (Fin n), IsSpecialExpansion γ θ ∧ ∀ i, θ (γ i) = a i := by
  have h0 : ∀ {u : Ass K (Fin n)}, u ∈ lie K (Fin n) →
      component (FreeAlgebra.gradedPart K (Fin n)) 0 u = 0 :=
    fun hu => Ass.component_zero_eq_zero_iff.2 (coeff_nil_of_mem_lie hu)
  have hmul : ∀ {u v : Ass K (Fin n)}, u ∈ lie K (Fin n) → v ∈ lie K (Fin n) →
      exp (ch u v) = exp u * exp v := fun hu hv => exp_log (by
    rw [component_zero_mul, component_zero_exp, component_zero_exp, one_mul])
  have hval : ∀ i, ∃ u ∈ lie K (Fin n), a i = exp u := fun i => by
    obtain ⟨v, hv, e⟩ := ha i
    have hg := gen_mem_lie (K := K) i
    have hg' := ch_mem_lie hv hg
    exact ⟨_, ch_mem_lie hg' (neg_mem hv), by rw [hmul hg' (neg_mem hv), hmul hv hg, e]⟩
  choose u hu hau using hval
  let g : Fin n → (Ass K (Fin n))ˣ := fun i =>
    ⟨exp (u i), exp (-u i), GradedCompletion.exp_mul_exp_neg (h0 (hu i)), by
      simpa using exp_mul_exp_neg (x := -u i) (by rw [map_neg, h0 (hu i), neg_zero])⟩
  let e := MulEquiv.ofBijective (FreeGroup.lift γ) hγ.1
  let θ : P.Pi →* Ass K (Fin n) :=
    (Units.coeHom _).comp ((FreeGroup.lift g).comp e.symm.toMonoidHom)
  have hθ : ∀ i, θ (γ i) = a i := fun i => by
    have : e.symm (γ i) = FreeGroup.of i :=
      e.symm_apply_eq.2 (FreeGroup.lift_apply_of (f := γ)).symm
    simp [θ, this, g, hau i]
  have hexp : ∀ α, ∃ v ∈ lie K (Fin n), θ α = exp v := fun α => by
    show ∃ v ∈ lie K (Fin n), ((FreeGroup.lift g (e.symm α) : (Ass K (Fin n))ˣ) :
      Ass K (Fin n)) = exp v
    induction e.symm α using FreeGroup.induction_on with
    | C1 => exact ⟨0, zero_mem _, by rw [map_one, Units.val_one, exp_zero]⟩
    | of i => exact ⟨u i, hu i, by simp [g]⟩
    | inv_of i hi => exact ⟨-u i, neg_mem (hu i), by simp [g]⟩
    | mul x y hx hy =>
      obtain ⟨v, hv, hxv⟩ := hx
      obtain ⟨w, hw, hyw⟩ := hy
      exact ⟨ch v w, ch_mem_lie hv hw, by rw [map_mul, Units.val_mul, hxv, hyw, hmul hv hw]⟩
  refine ⟨θ, ⟨hexp, fun i => hθ i ▸ ha i, ?_, hγ,
    coeff_singleton_apply_lift hexp fun i => hθ i ▸ ha i⟩, hθ⟩
  · rw [map_list_prod, List.map_ofFn, ← hprod]
    exact congrArg (fun l => (List.ofFn l).prod) (funext hθ)

end GoldmanTuraev

end
