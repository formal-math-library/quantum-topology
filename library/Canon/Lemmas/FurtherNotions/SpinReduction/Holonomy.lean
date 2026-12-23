/-
The holonomy of double coverings with an action of a group.
-/
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Mathlib.Topology.Algebra.MulAction

/-!
# Holonomy of coverings and lifts of free loops

Let `φ : P → X` be the quotient covering map of an action of a discrete group `G`.  An element of
the fundamental group of `X` that represents a free loop has trivial holonomy exactly when the
free loop lifts to a free loop of `P`.

Let now a topological group `S` act from the right on `P` and on `X`, let `φ` be equivariant, and
let `G = {1, -1}` act on `P` through central elements of `S` to which every element of `S` is
joined.  Then two such coverings of `X` with the same holonomy are isomorphic by an equivariant
homeomorphism.

## Main results

* `FurtherNotions.SpinReduction.holonomy_eq_one_iff_exists_lift`: trivial holonomy and lifts of free
  loops.
* `FurtherNotions.SpinReduction.exists_homeomorph_of_holonomy_eq`: coverings with the same holonomy.
-/

open Set Topology MulOpposite unitInterval FundamentalGroup

namespace FurtherNotions.SpinReduction

section FreeLoops

variable {P X G : Type*} [TopologicalSpace P] [TopologicalSpace X] [Group G] [MulAction G P]
  {φ : P → X}

/-- If a free loop lifts to a covering, then so does every freely homotopic loop. -/
theorem exists_lift_of_homotopic (hφ : IsCoveringMap φ) {ℓ ℓ' : C(Circle, X)}
    (h : ℓ.Homotopic ℓ') (hℓ : ∃ m : C(Circle, P), ∀ z, φ (m z) = ℓ z) :
    ∃ m : C(Circle, P), ∀ z, φ (m z) = ℓ' z := by
  obtain ⟨H⟩ := h
  obtain ⟨m, hm⟩ := hℓ
  have h0 : ∀ z, H.toContinuousMap (0, z) = φ (m z) := fun z => (H.apply_zero z).trans (hm z).symm
  refine ⟨(hφ.liftHomotopy H.toContinuousMap m h0).comp
    (ContinuousMap.prodMk (ContinuousMap.const _ 1) (ContinuousMap.id _)), fun z => ?_⟩
  exact (congrFun (hφ.liftHomotopy_lifts H.toContinuousMap m h0) (1, z)).trans (H.apply_one z)

/-- An element of the fundamental group that represents a free loop has trivial holonomy in a
quotient covering exactly when the free loop lifts to the covering. -/
theorem holonomy_eq_one_iff_exists_lift (hφ : IsQuotientCoveringMap φ G) {x : X}
    (e : φ ⁻¹' {x}) {h : FundamentalGroup X x} {ℓ : C(Circle, X)} (hℓ : RepresentsLoop h ℓ) :
    hφ.fundamentalGroupToMulOpposite e h = 1 ↔ ∃ m : C(Circle, P), ∀ z, φ (m z) = ℓ z := by
  obtain ⟨p, ℓ', rfl, hp, hℓ'⟩ := representsLoop_iff_exists_homotopic.1 hℓ
  have hcov := hφ.isCoveringMap
  have h0 : (p : C(I, X)) 0 = φ e := p.source.trans e.2.symm
  rw [hφ.fundamentalGroupToMulOpposite_eq_one_iff]
  constructor
  · intro h
    refine exists_lift_of_homotopic hcov hℓ' ?_
    let Γ : Path (e : P) e :=
      { toContinuousMap := hcov.liftPath p e h0
        source' := hcov.liftPath_zero p e h0
        target' := congrArg Subtype.val h }
    obtain ⟨m, hm⟩ := exists_circleMap Γ
    refine ⟨m, fun z => ?_⟩
    obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    rw [hm]
    exact (congrFun (hcov.liftPath_lifts p e h0) t).trans (hp t)
  · intro h
    obtain ⟨m, hm⟩ := exists_lift_of_homotopic hcov hℓ'.symm h
    obtain ⟨g, hg⟩ : (e : P) ∈ MulAction.orbit G (m 1) := by
      refine hφ.apply_eq_iff_mem_orbit.1 ?_
      rw [hm, ← h0]
      exact (hp 0).trans (circleLoop ℓ').source
    refine Subtype.ext ((hcov.monodromy_mk_eq_of_lift p e
      (Γ := fun t => g • m (Circle.exp (2 * Real.pi * t))) ?_ (fun t => ?_) ?_).trans ?_)
    · exact (hφ.continuous_const_smul g).comp (by fun_prop)
    · rw [hφ.map_smul, hm]
      exact (hp t).symm
    · simpa using hg
    · simpa using hg

end FreeLoops

section Action

variable {P P' X S : Type*} [TopologicalSpace P] [TopologicalSpace P'] [TopologicalSpace X]
  [TopologicalSpace S] [Group S] [MulAction Sᵐᵒᵖ P] [MulAction Sᵐᵒᵖ P'] [MulAction Sᵐᵒᵖ X]
  [ContinuousSMul Sᵐᵒᵖ P] [ContinuousSMul Sᵐᵒᵖ P'] [MulAction ℤˣ P] [MulAction ℤˣ P']
  {κ : ℤˣ →* S} {φ : P → X} {φ' : P' → X}

/-- Let `δ` be a path from `1` to `-1` in the group `S`.  The free loop of translates of a point
`x` by the elements of `δ` does not lift to a double covering on whose total space `S` acts with
`-1` exchanging the sheets. -/
theorem not_exists_lift_orbit (hP : ∀ (ε : ℤˣ) (p : P), ε • p = op (κ ε) • p)
    (hφ : IsQuotientCoveringMap φ ℤˣ) (hS : ∀ (g : S) (p : P), φ (op g • p) = op g • φ p)
    (δ : Path (1 : S) (κ (-1))) {x : X} {ℓ : C(Circle, X)}
    (hℓ : ∀ t : I, ℓ (Circle.exp (2 * Real.pi * t)) = op (δ t) • x) :
    ¬ ∃ m : C(Circle, P), ∀ z, φ (m z) = ℓ z := by
  rintro ⟨m, hm⟩
  have hx : φ (m 1) = x := by simpa [hm] using hℓ 0
  have h1 : (fun t : I => m (Circle.exp (2 * Real.pi * t))) = fun t => op (δ t) • m 1 :=
    hφ.isCoveringMap.eq_of_comp_eq (by fun_prop) (by fun_prop)
      (funext fun t => by rw [Function.comp_apply, hm, hℓ, Function.comp_apply, hS, hx]) 0
      (by simp)
  have h2 : m 1 = (-1 : ℤˣ) • m 1 := by
    have h3 := congrFun h1 1
    simp only [Icc.coe_one, mul_one, Circle.exp_two_pi, δ.target] at h3
    rw [hP]
    exact h3
  have := hφ.isCancelSMul
  exact absurd (IsCancelSMul.right_cancel (1 : ℤˣ) (-1) (m 1) (by rw [one_smul]; exact h2))
    (by decide)

/-- Let `S` act on the total spaces of two double coverings of `X` with the sheets exchanged by
`-1`.  A map over `X` from one to the other that commutes with the exchange of the sheets commutes
with the action of `S`. -/
theorem map_op_smul (hκ : ∀ g : S, ∃ ε, Joined (κ ε) g)
    (hP : ∀ (ε : ℤˣ) (p : P), ε • p = op (κ ε) • p)
    (hP' : ∀ (ε : ℤˣ) (p : P'), ε • p = op (κ ε) • p) (hφ' : IsCoveringMap φ')
    (hS : ∀ (g : S) (p : P), φ (op g • p) = op g • φ p)
    (hS' : ∀ (g : S) (p : P'), φ' (op g • p) = op g • φ' p) {f : P → P'} (hf : Continuous f)
    (hfφ : ∀ p, φ' (f p) = φ p) (hfε : ∀ (ε : ℤˣ) (p : P), f (ε • p) = ε • f p) (g : S) (p : P) :
    f (op g • p) = op g • f p := by
  obtain ⟨ε, ⟨δ⟩⟩ := hκ g
  have h1 : (fun t : I => f (op (δ t) • p)) = fun t => op (δ t) • f p :=
    hφ'.eq_of_comp_eq (hf.comp (by fun_prop)) (by fun_prop)
      (funext fun t => by simp only [Function.comp_apply, hfφ, hS, hS']) 0
      (by simp only [δ.source, ← hP, ← hP', hfε])
  have h2 := congrFun h1 1
  simp only [δ.target] at h2
  exact h2

/-- Two double coverings of `X` with the same holonomy, on whose total spaces `S` acts with the
sheets exchanged by `-1`, are isomorphic by an equivariant homeomorphism over `X`. -/
theorem exists_homeomorph_of_holonomy_eq [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hκ : ∀ g : S, ∃ ε, Joined (κ ε) g)
    (hP : ∀ (ε : ℤˣ) (p : P), ε • p = op (κ ε) • p)
    (hP' : ∀ (ε : ℤˣ) (p : P'), ε • p = op (κ ε) • p)
    (hφ : IsQuotientCoveringMap φ ℤˣ) (hφ' : IsQuotientCoveringMap φ' ℤˣ)
    (hS : ∀ (g : S) (p : P), φ (op g • p) = op g • φ p)
    (hS' : ∀ (g : S) (p : P'), φ' (op g • p) = op g • φ' p)
    {x : X} (e : φ ⁻¹' {x}) (e' : φ' ⁻¹' {x})
    (h : hφ.fundamentalGroupToMulOpposite e = hφ'.fundamentalGroupToMulOpposite e') :
    ∃ ψ : P ≃ₜ P', (∀ p, φ' (ψ p) = φ p) ∧ ∀ (g : S) (p : P), ψ (op g • p) = op g • ψ p := by
  obtain ⟨f, hf, hfφ, hfε, hfe⟩ := hφ.exists_equivariant_map hφ' e e' h
  obtain ⟨f', hf', hfφ', hfε', hfe'⟩ := hφ'.exists_equivariant_map hφ e' e h.symm
  have h1 : f' ∘ f = id := hφ.eq_of_equivariant hφ (hf'.comp hf) continuous_id
    (fun a => (hfφ' _).trans (hfφ a)) (fun _ => rfl) (fun ε a => by simp [hfε, hfε'])
    (fun _ _ => rfl) (e := e) (by simp [hfe, hfe'])
  have h2 : f ∘ f' = id := hφ'.eq_of_equivariant hφ' (hf.comp hf') continuous_id
    (fun a => (hfφ _).trans (hfφ' a)) (fun _ => rfl) (fun ε a => by simp [hfε, hfε'])
    (fun _ _ => rfl) (e := e') (by simp [hfe, hfe'])
  exact ⟨⟨⟨f, f', congrFun h1, congrFun h2⟩, hf, hf'⟩, hfφ,
    map_op_smul hκ hP hP' hφ'.isCoveringMap hS hS' hf hfφ hfε⟩

end Action

end FurtherNotions.SpinReduction
