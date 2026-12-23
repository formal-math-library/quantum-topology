/-
What a group-like expansion carries along with given operations.
-/
import Canon.GoldmanTuraev.Expansion.Basic
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedTransfers
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.InducedCobracket

/-!
# The other transferred operations

A group-like expansion that carries the framed cobracket `δ⁺` to `D` carries Turaev's cobracket,
the residue of `δ⁺`, to `D` as well.  It carries the double bracket `κ` of based loops to a `κ_θ`
that induces the transferred bracket, and the self-intersection map `μ` to a `μ_θ` that induces the
transferred framed cobracket.

## Main results

* `FurtherTheory.exists_extension_mkQ`: an extension to completions, modulo a submodule.
* `FurtherTheory.carriesTuraevCobracket_of_framed`: Turaev's cobracket is carried with `δ⁺`.
* `FurtherTheory.exists_carriesDoubleBracket_induces`,
  `FurtherTheory.exists_carriesSelfIntersectionMap_induces`: what `κ_θ` and `μ_θ` induce.
-/

open scoped TensorProduct

noncomputable section

set_option maxSynthPendingDepth 3

open GoldmanTuraev GradedCompletion KV

namespace FurtherTheory

section Words

variable {α R : Type*} [DecidableEq α] [AddCommMonoid R] (c : Cycle α)

/-- The sum over the pairs of words with product in a cyclic word, by the cuts of its words. -/
theorem finsum_append_eq (F : List α × List α → R) :
    ∑ᶠ (p : List α × List α) (_ : ↑(p.1 ++ p.2) = c), F p =
      ∑ w ∈ c.lists.toFinset, ∑ i ∈ Finset.range (w.length + 1), F (w.take i, w.drop i) := by
  let cut : (_ : List α) × ℕ → List α × List α := fun x => (x.1.take x.2, x.1.drop x.2)
  rw [Finset.sum_sigma', ← Finset.sum_image (g := cut) (f := F),
    finsum_cond_eq_sum_of_cond_iff _ fun {p} _ => ⟨?_, fun h => ?_⟩]
  · rintro rfl
    exact Finset.mem_image.2 ⟨⟨p.1 ++ p.2, p.1.length⟩, Finset.mem_sigma.2
      ⟨Multiset.mem_toFinset.2 (Cycle.mem_lists_iff_coe_eq.2 rfl), by simp⟩, by simp [cut]⟩
  · obtain ⟨⟨w, i⟩, hi, rfl⟩ := Finset.mem_image.1 h
    simpa [cut] using Cycle.mem_lists_iff_coe_eq.1
      (Multiset.mem_toFinset.1 (Finset.mem_sigma.1 hi).1)
  · rintro ⟨w, i⟩ hi ⟨v, j⟩ hj e
    obtain ⟨h1, h2⟩ := Prod.mk.inj e
    obtain rfl : w = v := by
      rw [← List.take_append_drop i w, ← List.take_append_drop j v]
      exact congrArg₂ _ h1 h2
    have hi' := Finset.mem_range.1 (Finset.mem_sigma.1 hi).2
    have hj' := Finset.mem_range.1 (Finset.mem_sigma.1 hj).2
    have := congrArg List.length h1
    simp only [List.length_take] at this hi' hj'
    obtain rfl : i = j := by omega
    rfl

/-- The sum over the words in a cyclic word. -/
theorem finsum_coe_eq (F : List α → R) :
    ∑ᶠ (w : List α) (_ : ↑w = c), F w = ∑ w ∈ c.lists.toFinset, F w :=
  finsum_cond_eq_sum_of_cond_iff _ fun _ => by
    rw [Multiset.mem_toFinset, Cycle.mem_lists_iff_coe_eq]

end Words

section Completion

variable {R M W ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
  {F : ℕ → Submodule R M} {G : ℕ → Submodule R W} {δ : M →ₗ[R] W} {ℓ : ι → ℕ}
  {p : ι → W →ₗ[R] R} {D : filtrationCompletion F → ι → R}
  {δ' : filtrationCompletion F →ₗ[R] filtrationCompletion fun m =>
    (G m).map (⊥ : Submodule R W).mkQ}

/-- A map that extends to the completions does so modulo a submodule `N` too, and functionals that
vanish on `N` and on the high steps are read off both extensions in the same way. -/
theorem exists_extension_mkQ (N : Submodule R W) {S : Set ι}
    (hN : ∀ i ∈ S, N ≤ LinearMap.ker (p i)) (hG : ∀ m i, ℓ i < m → G m ≤ LinearMap.ker (p i))
    (h1 : ∀ x, δ' (filtrationCompletion.of F x) =
      filtrationCompletion.of _ ((⊥ : Submodule R W).mkQ (δ x)))
    (h2 : ∀ s m, s ∈ filtrationCompletion.filtration F m →
      δ' s ∈ filtrationCompletion.filtration _ (m - 1))
    (h3 : ∀ s m i, ℓ i < m → ∀ a,
      ((G m).map (⊥ : Submodule R W).mkQ).mkQ ((⊥ : Submodule R W).mkQ a) = (δ' s).1 m →
        p i a = D s i) :
    ∃ ψ : filtrationCompletion F →ₗ[R] filtrationCompletion fun m => (G m).map N.mkQ,
      (∀ x, ψ (filtrationCompletion.of F x) = filtrationCompletion.of _ (N.mkQ (δ x))) ∧
      (∀ s m, s ∈ filtrationCompletion.filtration F m →
        ψ s ∈ filtrationCompletion.filtration _ (m - 1)) ∧
      ∀ s m i, i ∈ S → ℓ i < m → ∀ a, ((G m).map N.mkQ).mkQ (N.mkQ a) = (ψ s).1 m →
        p i a = D s i := by
  let G₀ := fun m => (G m).map (⊥ : Submodule R W).mkQ
  let G₁ := fun m => (G m).map N.mkQ
  let q : (W ⧸ (⊥ : Submodule R W)) →ₗ[R] W ⧸ N := (⊥ : Submodule R W).mapQ N LinearMap.id bot_le
  have hq : ∀ m, G₀ m ≤ (G₁ m).comap q := fun m => by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  let φ : filtrationCompletion G₀ →ₗ[R] filtrationCompletion G₁ :=
    ((LinearMap.pi fun m => (G₀ m).mapQ (G₁ m) q (hq m) ∘ₗ LinearMap.proj m) ∘ₗ
      (filtrationCompletion G₀).subtype).codRestrict (filtrationCompletion G₁) fun x m m' => by
        obtain ⟨a, ha, ha'⟩ := x.2 m m'
        refine ⟨q a, ?_, ?_⟩ <;>
          simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply,
            Submodule.subtype_apply, ← ha, ← ha', Submodule.mkQ_apply, Submodule.mapQ_apply]
  refine ⟨φ ∘ₗ δ', fun x => Subtype.ext (funext fun m => ?_), fun s m hs => ?_,
    fun s m i hi hl a ha => ?_⟩
  · show (G₀ m).mapQ (G₁ m) q (hq m) ((δ' (filtrationCompletion.of _ x)).1 m) = _
    rw [h1]
    rfl
  · have h0 : (δ' s).1 (m - 1) = 0 := LinearMap.mem_ker.1 (h2 s m hs)
    refine LinearMap.mem_ker.2 ?_
    show (G₀ (m - 1)).mapQ (G₁ (m - 1)) q (hq _) ((δ' s).1 (m - 1)) = 0
    rw [h0, map_zero]
  · obtain ⟨z, hz⟩ := (G₀ m).mkQ_surjective ((δ' s).1 m)
    obtain ⟨b, rfl⟩ := (⊥ : Submodule R W).mkQ_surjective z
    rw [← h3 s m i hl b hz, ← sub_eq_zero, ← map_sub]
    have hab : (G₁ m).mkQ (N.mkQ (a - b)) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero, ha]
      show (G₀ m).mapQ (G₁ m) q (hq m) ((δ' s).1 m) = _
      rw [← hz]
      rfl
    obtain ⟨c, hc, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 hab
    have := LinearMap.mem_ker.1 (hN i hi ((Submodule.Quotient.eq N).1 e.symm))
    rwa [map_sub, LinearMap.mem_ker.1 (hG m i hl hc), sub_zero] at this

end Completion

section Loops

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
  {θ : P.Pi →* Ass K (Fin n)} {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}
  {B : CyclicSeries K (Fin n) → CyclicSeries K (Fin n) → CyclicSeries K (Fin n)}
  {D : CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K}

omit [CharZero K] in
/-- The trivial loop has no coefficient at a nonempty cyclic word. -/
theorem extendLoops_trivialLoop (hf : IsInducedMap θ f) {c : Cycle (Fin n)} (hc : c.length ≠ 0) :
    extendLoops f (trivialLoop K P) c = 0 := by
  rw [extendLoops, trivialLoop, Finsupp.linearCombination_single, one_smul, hf, map_one]
  have := Ass.cyclicClass_prod_gen (K := K) ([] : List (Fin n)) c
  rw [List.map_nil, List.prod_nil] at this
  rw [this, if_neg]
  rintro rfl
  exact hc rfl

/-- Turaev's cobracket is the residue of the framed one, so it is carried to the same `D`. -/
theorem carriesTuraevCobracket_of_framed (h : CarriesFramedCobracket γ θ f D) :
    CarriesTuraevCobracket γ θ f D := by
  obtain ⟨hθ, hf, δ', h1, h2, h3⟩ := h
  refine ⟨hθ, hf, ?_⟩
  rw [CarriesModulo, (operations_classMap K hθ.2.1).2.2.2]
  refine exists_extension_mkQ (ℓ := fun cd => cd.1.length + cd.2.length) _
    (fun cd hcd => Submodule.span_le.2 ?_) (fun m cd hm => Submodule.span_le.2 ?_) h1 h2
    fun s m cd => h3 s m cd trivial
  · rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · simp [pairCoeff, extendLoops_trivialLoop hf hcd.1]
    · simp [pairCoeff, extendLoops_trivialLoop hf hcd.2]
  · rintro _ ⟨a, b, x, y, rfl, hx, hy, rfl⟩
    by_cases hc : cd.1.length < a
    · simp [pairCoeff, extendLoops_eq_zero hf (coeff_nil_of_exp hθ.1) hx hc]
    · simp [pairCoeff, extendLoops_eq_zero hf (coeff_nil_of_exp hθ.1) hy (c := cd.2) (by omega)]

/-- The terms of length at most one of a group-like expansion at the standard loops. -/
theorem coeff_of_isGroupLikeExpansion (h : IsGroupLikeExpansion γ θ) (i : Fin n) :
    Ass.coeff [] (θ (γ i)) = 1 ∧ ∀ j, Ass.coeff [j] (θ (γ i)) = if i = j then 1 else 0 :=
  ⟨coeff_nil_of_exp h.1 _, fun j => by simpa using h.2.2 (FreeGroup.of i) j⟩

/-- The double bracket of based loops is carried to an operation that induces the transferred
bracket: the product of its two entries has the class of the bracket. -/
theorem exists_carriesDoubleBracket_induces (h : CarriesBracket γ θ f B) :
    ∃ κθ, CarriesDoubleBracket θ κθ ∧ ∀ a b c,
      B (Ass.cyclicClass a) (Ass.cyclicClass b) c =
        ∑ᶠ (uv : List (Fin n) × List (Fin n)) (_ : ↑(uv.1 ++ uv.2) = c), κθ a b uv := by
  obtain ⟨T, hT, hdeg⟩ := exists_carriesDoubleBracket h.1.2.1 (coeff_of_isGroupLikeExpansion h.1)
  refine ⟨T, hT, fun a b c => ?_⟩
  obtain ⟨κ, hκ, hT, -⟩ := hT
  obtain ⟨hl, hr, hof⟩ := (isDoubleBracket_iff h.1.2.1).1 hκ
  rw [finsum_append_eq, carriesBracket_cyclicClass h hl hr hof hT hdeg]

/-- The self-intersection map of based loops is carried to a map that induces the transferred
framed cobracket. -/
theorem exists_carriesSelfIntersectionMap_induces (h : CarriesFramedCobracket γ θ f D) :
    ∃ μθ, CarriesSelfIntersectionMap θ μθ ∧ ∀ a c d,
      D (Ass.cyclicClass a) (c, d) =
        -(∑ᶠ (v : List (Fin n)) (_ : ↑v = d), μθ a (c, v) -
            ∑ᶠ (v : List (Fin n)) (_ : ↑v = c), μθ a (d, v)) +
          ((if d = Cycle.nil then Ass.cyclicClass a c else 0) -
            if c = Cycle.nil then Ass.cyclicClass a d else 0) := by
  obtain ⟨T, hT, hdeg⟩ :=
    exists_carriesSelfIntersectionMap h.1.2.1 (coeff_of_isGroupLikeExpansion h.1)
  refine ⟨T, hT, fun a c d => ?_⟩
  obtain ⟨μ, hμ, hT⟩ := CarriesSelfIntersectionMap.exists_apply_eq h.2.1 hT
  rw [finsum_coe_eq, finsum_coe_eq, carriesFramedCobracket_cyclicClass h
    (framedTuraevCobracket_eq_of_isSelfIntersectionMap hμ) hT hdeg]

end Loops

end FurtherTheory

end
