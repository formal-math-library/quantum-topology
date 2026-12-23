/-
The lowest part of a transferred framed cobracket.
-/
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.CarriedBracket

/-!
# The lowest part of the transferred framed cobracket

A framed cobracket transferred by a group-like expansion lowers the length of a cyclic word by one,
up to longer words, and this lowest part is the same for all group-like expansions.

## Main results

* `FurtherTheory.carriesFramedCobracket_lowest`
-/

open KV GradedCompletion GoldmanTuraev
open scoped TensorProduct

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
  {θ θ' : P.Pi →* Ass K (Fin n)}
  {f f' : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}
  {D D' : CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K}

omit [CharZero K] in
/-- A map that is linear on representatives is linear. -/
theorem isLinearMap_of_representatives {M V S C : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup V] [Module K V] [AddCommGroup S] [Module K S] [AddCommGroup C] [Module K C]
    {q : M →ₗ[K] V} (hq : Function.Surjective q) {r : S →ₗ[K] V} {φ : M →ₗ[K] K} (Φ : S ≃ₗ[K] C)
    {g : C → K} (hg : ∀ s a, q a = r s → φ a = g (Φ s)) : IsLinearMap K g := by
  refine ⟨fun s t => ?_, fun c s => ?_⟩
  · obtain ⟨s, rfl⟩ := Φ.surjective s
    obtain ⟨t, rfl⟩ := Φ.surjective t
    obtain ⟨a, ha⟩ := hq (r s)
    obtain ⟨b, hb⟩ := hq (r t)
    rw [← map_add, ← hg s a ha, ← hg t b hb, ← map_add]
    exact (hg (s + t) (a + b) (by rw [map_add, map_add, ha, hb])).symm
  · obtain ⟨s, rfl⟩ := Φ.surjective s
    obtain ⟨a, ha⟩ := hq (r s)
    rw [← map_smul, ← hg s a ha, ← map_smul]
    exact (hg (c • s) (c • a) (by rw [map_smul, map_smul, ha])).symm

/-- **A transferred framed cobracket is linear and has degree `-1`.** -/
theorem isLinearMap_of_carriesFramedCobracket (h : CarriesFramedCobracket γ θ f D)
    (cd : Cycle (Fin n) × Cycle (Fin n)) :
    IsLinearMap K (fun s => D s cd) ∧
      ∀ s p, (∀ u : Cycle (Fin n), u.length < p → s u = 0) →
        cd.1.length + cd.2.length + 1 < p → D s cd = 0 := by
  obtain ⟨hθ, hf, δ, -, hdeg, hD⟩ := h
  obtain ⟨Φ, e, -⟩ := hθ.exists_completedLoops_equiv hf
  let m := cd.1.length + cd.2.length + 1
  let N : Submodule K (LoopModule K P ⊗[K] LoopModule K P) := ⊥
  let G := fun m => (pairFiltration K P m).map N.mkQ
  refine ⟨isLinearMap_of_representatives (q := (G m).mkQ ∘ₗ N.mkQ)
    ((G m).mkQ_surjective.comp N.mkQ_surjective)
    (r := LinearMap.proj m ∘ₗ (filtrationCompletion G).subtype ∘ₗ δ) (φ := pairCoeff f cd) Φ
    fun s a ha => ?_, fun s p hs hp => ?_⟩
  · rw [e]
    exact hD s m cd trivial (Nat.lt_succ_self _) a ha
  · obtain ⟨s, rfl⟩ := Φ.surjective s
    have hs' : s ∈ filtrationCompletion.filtration (loopFiltration K P) p :=
      (hθ.mem_filtration_iff hf s p).2 fun c hc => by rw [← e]; exact hs c hc
    have h0 := hD s (p - 1) cd trivial (by omega) 0 (hdeg s p hs').symm
    rw [e, ← h0, map_zero]

/-- The lowest terms of a combination of pairs of classes do not depend on the group-like
expansion. -/
theorem pairCoeff_eq_of_mem (h : IsGroupLikeExpansion γ θ) (hf : IsInducedMap θ f)
    (h' : IsGroupLikeExpansion γ θ') (hf' : IsInducedMap θ' f') {m : ℕ}
    {z : LoopModule K P ⊗[K] LoopModule K P} (hz : z ∈ pairFiltration K P m)
    {cd : Cycle (Fin n) × Cycle (Fin n)} (hcd : cd.1.length + cd.2.length ≤ m) :
    pairCoeff f cd z = pairCoeff f' cd z := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, b, x, y, hab, hx, hy, rfl⟩ := hz
    rw [pairCoeff_tmul, pairCoeff_tmul]
    rcases lt_or_ge cd.1.length a with hl | hl
    · rw [h.extendLoops_eq_zero_of_mem hf hx hl, h'.extendLoops_eq_zero_of_mem hf' hx hl, zero_mul,
        zero_mul]
    rcases lt_or_ge cd.2.length b with hl' | hl'
    · rw [h.extendLoops_eq_zero_of_mem hf hy hl', h'.extendLoops_eq_zero_of_mem hf' hy hl',
        mul_zero, mul_zero]
    · rw [h.extendLoops_eq_of_mem hf h' hf' hx (by omega),
        h.extendLoops_eq_of_mem hf h' hf' hy (by omega)]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul r x _ hx => rw [map_smul, map_smul, hx]

/-- The framed cobracket lowers the filtration of the loops by at most one. -/
theorem framedTuraevCobracket_mem (h : CarriesFramedCobracket γ θ f D) {m : ℕ}
    {x : LoopModule K P} (hx : x ∈ loopFiltration K P m) :
    framedTuraevCobracket K P x ∈ pairFiltration K P (m - 1) := by
  obtain ⟨-, -, δ, hδ, hdeg, -⟩ := h
  have h1 := hdeg (filtrationCompletion.of _ x) m ((Submodule.Quotient.mk_eq_zero _).2 hx)
  rw [hδ] at h1
  obtain ⟨z, hz, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 h1
  rwa [← sub_eq_zero.1 ((Submodule.mem_bot K).1 ((Submodule.Quotient.eq _).1 e))]

/-- **The lowest part of the transferred framed cobracket does not depend on the group-like
expansion**: if `a` has no words shorter than `p`, two transferred cobrackets of `a` agree on the
pairs of total length up to `p - 1`, the lowest one. -/
theorem carriesFramedCobracket_lowest (h : CarriesFramedCobracket γ θ f D)
    (h' : CarriesFramedCobracket γ θ' f' D') {a : CyclicSeries K (Fin n)} {p : ℕ}
    (ha : ∀ u : Cycle (Fin n), u.length < p → a u = 0) {cd : Cycle (Fin n) × Cycle (Fin n)}
    (hcd : cd.1.length + cd.2.length < p) : D a cd = D' a cd := by
  obtain ⟨x, hx⟩ := h.1.exists_extendLoops_eq h.2.1 a (p + 1)
  have hxp : x ∈ loopFiltration K P p :=
    (h.1.mem_loopFiltration_iff h.2.1 h.1.2.1.1.2 P.classOf_surjective).2 fun c hc => by
      rw [hx c (by omega), ha c hc]
  have key : ∀ {θ : P.Pi →* Ass K (Fin n)} {g D}, CarriesFramedCobracket γ θ g D →
      D a cd = pairCoeff g cd (framedTuraevCobracket K P x) := fun {_ g D} h₁ => by
    obtain ⟨hlin, hdeg⟩ := isLinearMap_of_carriesFramedCobracket h₁ cd
    have e := hdeg (a - extendLoops g x) (p + 1) (fun u hu => by
      rw [Pi.sub_apply, h₁.1.extendLoops_eq_of_mem h₁.2.1 h.1 h.2.1 hxp (by omega), hx u hu,
        sub_self]) (by omega)
    rw [h₁.pairCoeff_cobracket, ← sub_eq_zero]
    exact (hlin.map_sub _ _).symm.trans e
  rw [key h, key h', pairCoeff_eq_of_mem h.1 h.2.1 h'.1 h'.2.1 (framedTuraevCobracket_mem h hxp)
    (by omega)]

end FurtherTheory

end
