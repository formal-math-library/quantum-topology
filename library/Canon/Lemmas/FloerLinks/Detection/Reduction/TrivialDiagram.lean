/-
The module of a diagram without crossings.
-/
import Canon.Lemmas.FloerLinks.Detection.Reduction.RankOne
import Canon.Lemmas.Diagram.Component

/-!
# Diagrams without crossings have rank one

A diagram without crossings has one state and the differential zero, so its homology is spanned
by the labellings of its circles, one for each component, and the product of the points sends
the labelling by `1` to the labelling by `x`.

## Main results

* `FloerLinks.Detection.Reduction.hasRankOne_of_numCrossings_eq_zero`: rank one.
-/

namespace FloerLinks.Detection.Reduction

open KhovanovB Diagram Diagram.PD MvPolynomial

/-- **A diagram without crossings has rank one.** -/
theorem hasRankOne_of_numCrossings_eq_zero (K : Type) [Field K] {D : PD} {m : ℕ}
    (h0 : D.numCrossings = 0) {e : D.Component ≃ Fin m} {p : Fin m → D.Edge}
    (hp : IsBasepointFamily D e p) : HasRankOne K D p := by
  classical
  have hc : IsEmpty D.Crossing := ⟨fun c => by
    have := (c : Fin D.numCrossings).isLt
    omega⟩
  have hdart : IsEmpty D.Dart := ⟨fun d => hc.false d.1⟩
  have hd : differential K D = 0 := LinearMap.ext fun f => funext fun z => by
    rw [differential_apply, LinearMap.zero_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    have h : incidence D x z = 0 := by
      show ∑ c : D.Crossing, _ = (0 : ℤ)
      exact Fintype.sum_empty _
    rw [h, Int.cast_zero, mul_zero]
  -- the classes are the chains
  let mk : (EnhancedState D → K) →ₗ[K] TotalHomology K D :=
    TotalHomology.mk K D ∘ₗ LinearMap.codRestrict _ LinearMap.id fun f => by simp [hd]
  have hmk : Function.Bijective mk := by
    constructor
    · refine (injective_iff_map_eq_zero mk).2 fun f hf => ?_
      obtain ⟨g, hg⟩ := (Submodule.Quotient.mk_eq_zero _).1 hf
      simpa [hd] using hg.symm
    · intro c
      obtain ⟨z, rfl⟩ := TotalHomology.mk_surjective K D c
      exact ⟨z.1, rfl⟩
  have hedge : ∀ a : D.Edge, ∃ l, a = Sum.inr l := fun a => by
    induction a using D.edge_cases with
    | dart d => exact isEmptyElim d
    | loop l => exact ⟨l, rfl⟩
  have hbij : Function.Bijective p := by
    refine ⟨fun i j hij => by rw [← hp i, ← hp j, hij], fun a => ⟨e (D.edgeComponent a), ?_⟩⟩
    obtain ⟨l, rfl⟩ := hedge a
    obtain ⟨l', hl'⟩ := hedge (p (e (D.edgeComponent (Sum.inr l))))
    have h := hp (e (D.edgeComponent (Sum.inr l)))
    rw [hl'] at h ⊢
    have h' : (Sum.inr l' : D.Component) = Sum.inr l := e.injective h
    exact congrArg Sum.inr (Sum.inr.inj h')
  have hcirc : ∀ s, Function.Bijective (D.circleOf s) := fun s => by
    refine ⟨fun a b hab => ?_, D.circleOf_surjective s⟩
    obtain ⟨l, rfl⟩ := hedge a
    obtain ⟨l', rfl⟩ := hedge b
    exact congrArg Sum.inr (D.loopCircle_injective s hab)
  let s₀ : D.State := fun _ => false
  have hcard : Fintype.card (EnhancedState D) = 2 ^ m := by
    have e' : EnhancedState D ≃ (D.Circle s₀ → Bool) :=
      { toFun := fun x => Eq.mp (by rw [Subsingleton.elim x.state s₀]) x.label
        invFun := fun ℓ => ⟨s₀, ℓ⟩
        left_inv := fun x => by
          obtain ⟨s, ℓ⟩ := x
          obtain rfl : s = s₀ := Subsingleton.elim _ _
          rfl
        right_inv := fun ℓ => rfl }
    rw [Fintype.card_congr e', Fintype.card_fun, Fintype.card_bool,
      ← Fintype.card_congr (Equiv.ofBijective _ ((hcirc s₀).comp hbij)), Fintype.card_fin]
  refine ⟨?_, fun htop => ?_⟩
  · rw [← (LinearEquiv.ofBijective mk hmk).finrank_eq, Module.finrank_fintype_fun_eq_card, hcard,
      Fintype.card_fin]
  -- the product sends the state labelled by `1` to the one labelled by `x`
  let δ : Finset (Fin m) → EnhancedState D → K := fun T z =>
    if ∀ i, z.label (D.circleOf z.state (p i)) = decide (i ∈ T) then 1 else 0
  have hact : ∀ T, basepointHom K D p (∏ i ∈ T, X i) (mk (δ ∅)) = mk (δ T) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert k T hk ih =>
      rw [Finset.prod_insert hk, map_mul, Module.End.mul_apply, ih, basepointHom_X]
      show basepointAction K D (p k) (TotalHomology.mk K D _) = _
      rw [basepointAction_mk]
      refine congrArg (TotalHomology.mk K D) (Subtype.ext (funext fun z => ?_))
      show basepointMap K D (p k) (δ T) z = δ (insert k T) z
      rw [basepointMap_apply]
      have hne : ∀ i, i ≠ k → D.circleOf z.state (p i) ≠ D.circleOf z.state (p k) :=
        fun i hi he => hi (hbij.1 ((hcirc _).1 he))
      by_cases hz : z.label (D.circleOf z.state (p k)) = true
      · rw [if_pos hz]
        refine if_congr ⟨fun h i => ?_, fun h i => ?_⟩ rfl rfl
        · by_cases hi : i = k
          · simp [hi, hz]
          · have h' := h i
            dsimp only at h'
            rw [Function.update_of_ne (hne i hi)] at h'
            simp [h', hi]
        · dsimp only
          by_cases hi : i = k
          · simp [hi, hk]
          · rw [Function.update_of_ne (hne i hi)]
            simp [h i, hi]
      · rw [if_neg hz]
        exact (if_neg fun h => hz (by simpa using h k)).symm
  have h1 := hact Finset.univ
  rw [htop, LinearMap.zero_apply] at h1
  have h2 := congrFun (hmk.1 (h1.symm.trans (map_zero mk).symm))
    (⟨s₀, fun _ => true⟩ : EnhancedState D)
  simp [δ] at h2

end FloerLinks.Detection.Reduction
