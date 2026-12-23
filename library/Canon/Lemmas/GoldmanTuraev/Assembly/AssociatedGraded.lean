/-
The associated graded framed cobracket of a planar surface.
-/
import Canon.Lemmas.GoldmanTuraev.Assembly.ExpansionOperations
import Canon.Lemmas.GoldmanTuraev.Solutions.Iterated

/-!
# The framed cobracket on the associated graded space

The framed cobracket of a planar surface lowers the filtration by one, so it induces a map of the
associated graded spaces. A special expansion identifies these with the cyclic words and the pairs
of cyclic words, and all special expansions give the same identification. The induced map is
`GoldmanTuraev.gradedFramedCobracket`, and on words it is `δ^alg`.

## Main results

* `GoldmanTuraev.framedTuraevCobracket_mem_pairFiltration`: the framed cobracket has filtration
  degree `-1`.
* `GoldmanTuraev.IsSpecialExpansion.gradedFramedCobracket_extendLoops`: the associated graded framed
  cobracket is the map induced by the framed cobracket.
* `GoldmanTuraev.IsSpecialExpansion.gradedFramedCobracket_eq_divCobracket`: it is `δ^alg` for every
  special expansion.
-/

open scoped TensorProduct

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

open KV GradedCompletion

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
  {θ θ' : P.Pi →* Ass K (Fin n)}
  {f f' : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}

/-- Some special expansion transports the framed cobracket to `δ^alg`. -/
theorem exists_pairCoeff_framedCobracket (K : Type*) [Field K] [CharZero K] {γ : Fin n → P.Pi}
    (hγ : P.IsStandardSystem γ) :
    ∃ (θ : P.Pi →* Ass K (Fin n)) (f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)),
      IsGroupLikeExpansion γ θ ∧ IsInducedMap θ f ∧ ∀ a cd,
        pairCoeff f cd (framedTuraevCobracket K P a) = divCobracket (extendLoops f a) cd := by
  obtain ⟨_, hΦ⟩ := exists_isDrinfeldSeries K
  obtain ⟨_, _, hv⟩ := exists_isAlekseevTorossianPair hΦ
  obtain ⟨u, -, -, hU⟩ := exists_isKVSolution_iteratedInverse n hv
  have hu := mem_tangentialDerivations_iff.1 hU.1
  obtain ⟨θ, hθ, -, hfit⟩ := exists_isSpecialExpansion_tanExp hγ hu hU.2.1
  obtain ⟨f, hf⟩ := exists_isInducedMap P.classOf_surjective θ
  exact ⟨θ, f, hθ.isGroupLike, hf, hθ.pairCoeff_framedCobracket hf hu hfit hU.2.2⟩

/-- **The framed cobracket has filtration degree `-1`.** -/
theorem framedTuraevCobracket_mem_pairFiltration (hγ : P.IsStandardSystem γ) {m : ℕ}
    {x : LoopModule K P} (hx : x ∈ loopFiltration K P m) :
    framedTuraevCobracket K P x ∈ pairFiltration K P (m - 1) := by
  obtain ⟨θ, f, hθ, hf, h⟩ := exists_pairCoeff_framedCobracket K hγ
  have := hθ.mem_pairFiltration_sup hf hγ.1.2 P.classOf_surjective (N := ⊥) (S := Set.univ)
    (m := m - 1) (z := framedTuraevCobracket K P x) (fun z hz cd _ => by
      rw [(Submodule.mem_bot K).1 hz, map_zero]) (fun cd hcd => absurd trivial hcd)
    fun cd _ hl => (h x cd).trans <| Finset.sum_eq_zero fun u hu => by
      rw [hθ.extendLoops_eq_zero_of_mem hf hx (by rw [mem_cyclicWords.1 hu]; omega), zero_mul]
  rwa [sup_bot_eq] at this

/-- All expansions have the same lowest coefficients at pairs of words. -/
theorem IsGroupLikeExpansion.pairCoeff_eq_of_mem (hθ : IsGroupLikeExpansion γ θ)
    (hf : IsInducedMap θ f) (hθ' : IsGroupLikeExpansion γ θ') (hf' : IsInducedMap θ' f')
    {cd : Cycle (Fin n) × Cycle (Fin n)} {z : LoopModule K P ⊗[K] LoopModule K P}
    (hz : z ∈ pairFiltration K P (cd.1.length + cd.2.length)) :
    pairCoeff f cd z = pairCoeff f' cd z := by
  obtain ⟨s, hs, r, hr, rfl⟩ := Submodule.mem_sup.1 (pairFiltration_le_span_sup hθ.2.1.1.2 _ hz)
  rw [map_add, map_add, hθ.pairCoeff_eq_zero_of_mem hf hr (Nat.lt_succ_self _),
    hθ'.pairCoeff_eq_zero_of_mem hf' hr (Nat.lt_succ_self _), add_zero, add_zero]
  refine LinearMap.eqOn_span (f := pairCoeff f cd) (g := pairCoeff f' cd) ?_ hs
  rintro _ ⟨cd', hcd, rfl⟩
  exact (hθ.pairCoeff_pairLift hf hcd.symm).trans (hθ'.pairCoeff_pairLift hf' hcd.symm).symm

/-- A cobracket of degree `-1` on the lift of a cyclic word. -/
theorem IsGroupLikeExpansion.extendCobracket_wordLift (hθ : IsGroupLikeExpansion γ θ)
    (hf : IsInducedMap θ f) (β : Cycle (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K)
    {u : Cycle (Fin n)} {cd : Cycle (Fin n) × Cycle (Fin n)}
    (hu : u.length = cd.1.length + cd.2.length + 1) :
    extendCobracket β (extendLoops f (wordLift γ u)) cd = β u cd := by
  obtain ⟨w, rfl⟩ : ∃ w : List (Fin n), (↑w : Cycle (Fin n)) = u := ⟨_, coe_cycleWord u⟩
  refine (Finset.sum_eq_single (↑w : Cycle (Fin n)) (fun v hv hne => ?_)
    fun h => absurd (mem_cyclicWords.2 hu) h).trans ?_
  · rw [hθ.extendLoops_wordLift hf w (by rw [mem_cyclicWords.1 hv]; exact hu.ge),
      if_neg hne.symm, zero_mul]
  · rw [hθ.extendLoops_wordLift hf w le_rfl, if_pos rfl, one_mul]

/-- **The associated graded framed cobracket is the map induced by the framed cobracket**: if `x`
lies in the step `m` of the filtration, it sends the part of length `m` of the image of `x` to the
part of total length `m - 1` of the image of the framed cobracket of `x`. -/
theorem IsSpecialExpansion.gradedFramedCobracket_extendLoops (hθ : IsSpecialExpansion γ θ)
    (hf : IsInducedMap θ f) {cd : Cycle (Fin n) × Cycle (Fin n)} {x : LoopModule K P}
    (hx : x ∈ loopFiltration K P (cd.1.length + cd.2.length + 1)) :
    gradedFramedCobracket hθ hf (extendLoops f x) cd =
      pairCoeff f cd (framedTuraevCobracket K P x) := by
  let k := cd.1.length + cd.2.length
  let L : LoopModule K P →ₗ[K] K := ∑ u ∈ cyclicWords n (k + 1),
    (LinearMap.proj u ∘ₗ extendLoops f).smulRight
      (pairCoeff f cd (framedTuraevCobracket K P (wordLift γ u)))
  have hL : ∀ x, gradedFramedCobracket hθ hf (extendLoops f x) cd = L x := fun x => by
    simp only [L, LinearMap.sum_apply]
    rfl
  have hγ := hθ.2.2.2.1
  obtain ⟨s, hs, r, hr, rfl⟩ := Submodule.mem_sup.1 (loopFiltration_le_span_sup hγ.1.2 _ hx)
  have h0 : L r = 0 := (hL r).symm.trans <| Finset.sum_eq_zero fun u hu => by
    rw [hθ.isGroupLike.extendLoops_eq_zero_of_mem hf hr (by rw [mem_cyclicWords.1 hu]; omega),
      zero_mul]
  have h1 := hθ.isGroupLike.pairCoeff_eq_zero_of_mem hf (cd := cd)
    (framedTuraevCobracket_mem_pairFiltration hγ hr) (by omega)
  rw [hL, map_add, map_add, map_add, h0, h1, add_zero, add_zero]
  refine LinearMap.eqOn_span (f := L) (g := pairCoeff f cd ∘ₗ framedTuraevCobracket K P) ?_ hs
  rintro _ ⟨u, hu, rfl⟩
  exact (hL _).symm.trans (hθ.isGroupLike.extendCobracket_wordLift hf
    (fun u cd => pairCoeff f cd (framedTuraevCobracket K P (wordLift γ u))) hu)

/-- **The associated graded framed cobracket is `δ^alg`**, for every special expansion. -/
theorem IsSpecialExpansion.gradedFramedCobracket_eq_divCobracket (hθ : IsSpecialExpansion γ θ)
    (hf : IsInducedMap θ f) : gradedFramedCobracket hθ hf = divCobracket := by
  have hγ := hθ.2.2.2.1
  obtain ⟨θ', f', hθ', hf', h⟩ := exists_pairCoeff_framedCobracket K hγ
  funext s cd
  refine Finset.sum_congr rfl fun u hu => congrArg (s u * ·) ?_
  have hu := mem_cyclicWords.1 hu
  have hz := framedTuraevCobracket_mem_pairFiltration hγ (wordLift_mem_loopFiltration (K := K) γ u)
  rw [hu, Nat.add_sub_cancel] at hz
  exact (hθ.isGroupLike.pairCoeff_eq_of_mem hf hθ' hf' hz).trans
    ((h _ _).trans (hθ'.extendCobracket_wordLift hf' _ hu))

end GoldmanTuraev

end
