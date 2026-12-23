/-
The operations of a planar surface with their formulas.
-/
import Canon.Lemmas.GoldmanTuraev.Assembly.Homomorphic
import Canon.Lemmas.GoldmanTuraev.Geometry.CrossingFormulas

/-!
# The operations and their formulas

For a standard system Goldman's bracket, the framed cobracket and the unframed one exist, are
unique and have the formulas of the free group on the classes of the words.

So every special expansion carries the bracket of loops to the necklace bracket, and it carries
the framed cobracket to `δ^alg` when it is fitted by a tuple with a Duflo function.

## Main results

* `GoldmanTuraev.exists_operations_hasFormulas`, `GoldmanTuraev.exists_hasFormulas`
* `GoldmanTuraev.IsSpecialExpansion.carriesBracket_necklace`
* `GoldmanTuraev.IsSpecialExpansion.carriesFramed_divCobracket`
-/

open scoped TensorProduct

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

/-- **The operations exist, are unique and have the formulas of the free group.** -/
theorem exists_operations_hasFormulas (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (P : PlanarSurface n) {γ : Fin n → P.Pi} (hγ : P.IsStandardSystem γ) :
    ∃ br δ c, IsGoldmanBracket K br ∧ (∀ br', IsGoldmanBracket K br' → br' = br) ∧
      IsFramedTuraevCobracket K δ ∧ (∀ δ', IsFramedTuraevCobracket K δ' → δ' = δ) ∧
      HasFormulas K γ br δ c ∧
      IsTuraevCobracket K ((trivialPairs K P).mkQ ∘ₗ δ) ∧
      ((trivialPairs K P).mkQ ∘ₗ δ) (trivialLoop K P) = 0 ∧
      ∀ δ', IsTuraevCobracket K δ' → δ' = (trivialPairs K P).mkQ ∘ₗ δ := by
  obtain ⟨br, δ, hbr, hbrU, hδ, hδU, h0, hT, hTU, hb, hc⟩ := exists_operations K hγ
  refine ⟨br, δ, classMap (FreeGroup.lift γ), hbr, hbrU, hδ, hδU,
    ⟨hγ.1.2, fun g => rfl, hb, hc⟩, hT, ?_, hTU⟩
  rw [LinearMap.comp_apply, h0, map_zero]

open KV GradedCompletion

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}

variable (K) in
/-- The defined operations have the formulas of the free group. -/
theorem exists_hasFormulas (hγ : P.IsStandardSystem γ) :
    ∃ c, HasFormulas K γ (goldmanBracket K P) (framedTuraevCobracket K P) c ∧
      turaevCobracket K P = (trivialPairs K P).mkQ ∘ₗ framedTuraevCobracket K P := by
  obtain ⟨br, δ, c, -, hbrU, -, hδU, hF, -, -, hTU⟩ := exists_operations_hasFormulas K P hγ
  obtain rfl : goldmanBracket K P = br :=
    hbrU _ (existsUnique_isGoldmanBracket K P).exists.choose_spec
  obtain rfl : framedTuraevCobracket K P = δ :=
    hδU _ (existsUnique_isFramedTuraevCobracket K P).exists.choose_spec
  exact ⟨c, hF, hTU _ (existsUnique_isTuraevCobracket K P).exists.choose_spec⟩

variable {θ : P.Pi →* Ass K (Fin n)} {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}

/-- Every special expansion transports the bracket of loops to the necklace bracket. -/
theorem IsSpecialExpansion.extendLoops_curveBracket (hθ : IsSpecialExpansion γ θ)
    (hf : IsInducedMap θ f) (x y : LoopModule K P) :
    extendLoops f (curveBracket K P x y) =
      necklaceBracket (extendLoops f x) (extendLoops f y) := by
  obtain ⟨c, hF, -⟩ := exists_hasFormulas K hθ.2.2.2.1
  obtain ⟨u, hu, hfit⟩ := exists_tanExp_neg_gen_eq_log hθ
  have h := extendLoops_bracket_of_values hF.surjective (hF.apply_class hθ hfit hf) hF.bracket
    (fun x y => (linearCombination_classBracket (fun k => coeff_nil_of_mem_lie (hu k))
      (tanExp_sum_eq_bchList_of_fits hθ hfit) x y).trans (congrFun₂ neg_necklaceBracket _ _)) x y
  rw [curveBracket, LinearMap.neg_apply, LinearMap.neg_apply, map_neg, h, ← neg_necklaceBracket,
    Pi.neg_apply, Pi.neg_apply, neg_neg]

/-- **Every special expansion carries the bracket of loops to the necklace bracket.** -/
theorem IsSpecialExpansion.carriesBracket_necklace (hθ : IsSpecialExpansion γ θ)
    (hf : IsInducedMap θ f) : CarriesBracket γ θ f necklaceBracket :=
  carriesBracket_of_transport hθ.isGroupLike hf (hθ.extendLoops_curveBracket hf)

/-- The associated graded bracket is the necklace bracket. -/
theorem IsSpecialExpansion.gradedBracket_eq (hθ : IsSpecialExpansion γ θ) (hf : IsInducedMap θ f) :
    gradedBracket hθ hf = necklaceBracket :=
  hθ.isGroupLike.leadingBracket_eq hf (hθ.extendLoops_curveBracket hf)

/-- **A fitting tuple with a Duflo function**: the expansion transports `δ⁺` to `δ^alg`. -/
theorem IsSpecialExpansion.pairCoeff_framedCobracket (hθ : IsSpecialExpansion γ θ)
    (hf : IsInducedMap θ f) {u : Fin n → Ass K (Fin n)} (hu : ∀ i, u i ∈ lie K (Fin n))
    (hfit : ∀ i, tanExp (-u) (Ass.gen i) = log (θ (γ i))) (hD : HasDufloFunction u)
    (a : LoopModule K P) (cd : Cycle (Fin n) × Cycle (Fin n)) :
    pairCoeff f cd (framedTuraevCobracket K P a) = divCobracket (extendLoops f a) cd := by
  obtain ⟨c, hF, -⟩ := exists_hasFormulas K hθ.2.2.2.1
  exact (hF.transport hθ hu hfit
    ((hasDufloFunction_iff hu (tanExp_sum_eq_bchList_of_fits hθ hfit)).1 hD) hf).2 a cd

/-- With exact transport of `δ⁺` the expansion carries it to `δ^alg`. -/
theorem IsSpecialExpansion.carriesFramed_of_transport (hθ : IsSpecialExpansion γ θ)
    (hf : IsInducedMap θ f)
    (h : ∀ a cd, pairCoeff f cd (framedTuraevCobracket K P a) =
      divCobracket (extendLoops f a) cd) :
    CarriesFramedCobracket γ θ f divCobracket :=
  ⟨hθ.isGroupLike, hf, carriesModulo_of_transport hθ.isGroupLike hf
    (fun z hz cd _ => by rw [(Submodule.mem_bot K).1 hz, map_zero])
    (fun _ hcd => absurd trivial hcd) fun x a ha cd _ => by
      obtain rfl : a = framedTuraevCobracket K P x :=
        sub_eq_zero.1 ((Submodule.mem_bot K).1 ((Submodule.Quotient.eq ⊥).1 ha))
      exact h x cd⟩

/-- **A fitting tuple with a Duflo function makes the expansion carry `δ⁺` to `δ^alg`.** -/
theorem IsSpecialExpansion.carriesFramed_divCobracket (hθ : IsSpecialExpansion γ θ)
    (hf : IsInducedMap θ f) {u : Fin n → Ass K (Fin n)} (hu : ∀ i, u i ∈ lie K (Fin n))
    (hfit : ∀ i, tanExp (-u) (Ass.gen i) = log (θ (γ i))) (hD : HasDufloFunction u) :
    CarriesFramedCobracket γ θ f divCobracket :=
  hθ.carriesFramed_of_transport hf (hθ.pairCoeff_framedCobracket hf hu hfit hD)

/-- A carried framed cobracket is transported exactly. -/
theorem CarriesFramedCobracket.pairCoeff_cobracket
    {D : CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K}
    (h : CarriesFramedCobracket γ θ f D) (a : LoopModule K P)
    (cd : Cycle (Fin n) × Cycle (Fin n)) :
    pairCoeff f cd (framedTuraevCobracket K P a) = D (extendLoops f a) cd :=
  h.2.2.pairCoeff_cobracket h.1 h.2.1 rfl (Set.mem_univ cd)

/-- An expansion that carries `δ⁺` to `δ^alg` has this as associated graded framed cobracket. -/
theorem IsSpecialExpansion.gradedFramedCobracket_eq (hθ : IsSpecialExpansion γ θ)
    (hf : IsInducedMap θ f) (h : CarriesFramedCobracket γ θ f divCobracket) :
    gradedFramedCobracket hθ hf = divCobracket := by
  funext s cd
  exact hθ.isGroupLike.leadingCobracket_eq (S := Set.univ)
    (δ := (⊥ : Submodule K _).mkQ ∘ₗ framedTuraevCobracket K P) hf
    (fun x a ha cd hcd => h.2.2.pairCoeff_cobracket h.1 h.2.1 ha hcd) (fun _ => rfl) s
    (Set.mem_univ cd)

/-- An expansion that carries `δ⁺` to `δ^alg` carries Turaev's cobracket to its associated graded
cobracket. -/
theorem IsSpecialExpansion.carriesTuraev_graded (hθ : IsSpecialExpansion γ θ)
    (hf : IsInducedMap θ f) (h : CarriesFramedCobracket γ θ f divCobracket) :
    CarriesTuraevCobracket γ θ f (gradedCobracket hθ hf) := by
  obtain ⟨c, -, hT⟩ := exists_hasFormulas K hθ.2.2.2.1
  have htriv : ∀ x a, (trivialPairs K P).mkQ a = turaevCobracket K P x →
      ∀ cd ∈ {cd : Cycle (Fin n) × Cycle (Fin n) | cd.1.length ≠ 0 ∧ cd.2.length ≠ 0},
        pairCoeff f cd a = divCobracket (extendLoops f x) cd := fun x a ha cd hcd => by
    rw [hT] at ha
    have hz := pairCoeff_eq_zero_of_mem_trivialPairs hf ((Submodule.Quotient.eq _).1 ha) hcd
    rw [map_sub, sub_eq_zero] at hz
    exact hz.trans (h.pairCoeff_cobracket x cd)
  refine ⟨hθ.isGroupLike, hf, (carriesModulo_of_transport hθ.isGroupLike hf
    (fun _ hz _ hcd => pairCoeff_eq_zero_of_mem_trivialPairs hf hz hcd)
    (fun _ hcd => wordLift_tmul_mem_trivialPairs γ hcd) htriv).congr fun s cd hcd => ?_⟩
  exact (if_neg (not_or.2 hcd)).trans
    (hθ.isGroupLike.leadingCobracket_eq hf htriv (fun _ => Quotient.out_eq _) s hcd)

end GoldmanTuraev

end
