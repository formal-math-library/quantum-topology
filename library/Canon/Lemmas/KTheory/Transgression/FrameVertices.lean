/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.ClassUnique
import Canon.Lemmas.KTheory.Transgression.FrameAtlas
import Canon.Lemmas.KTheory.Transgression.FrameCochains
import Canon.Lemmas.KTheory.Transgression.ZigZag

/-!
# The lifting class in terms of an atlas

The lifting class of a bundle of frames has a cocycle whose value on a small simplex is the integer
of an atlas for the members of the cover at the four vertices.

## Main results

* `Supplements.IsLiftingClass.exists_cocycle_eq_number`
-/

open AlgebraicTopology SingularSimplex

noncomputable section

namespace Supplements

/-- The coboundary of a cochain on the simplex of a map. -/
theorem singularCoboundary_ofMap {Z : Type} [TopologicalSpace Z] {n : ℕ} (φ : singularCochain Z ℤ n)
    (x : C(stdSimplex ℝ (Fin (n + 2)), Z)) : singularCoboundary ℤ Z ℤ n φ (ofMap x) =
      ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) • φ (ofMap (x.comp (simplexFace k))) :=
  rfl

/-- A continuous function with integral values on a connected space is constant. -/
theorem eq_of_continuous_of_int {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z] {g : Z → ℝ}
    (hg : Continuous g) (h : ∀ z, ∃ N : ℤ, (N : ℝ) = g z) (z z' : Z) : g z = g z' := by
  choose N hN using h
  have hN' : Continuous N := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2
    (hg.congr fun z => (hN z).symm)
  rw [← hN z, ← hN z', PreconnectedSpace.constant inferInstance hN' (x := z) (y := z')]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  {Q Y I : Type} [TopologicalSpace Q] [TopologicalSpace Y] {q : C(Q, Y)}
  {a : C(Q × StrongUnitary H, Q)} {U : I → Set Y}

/-- The integers of an atlas are constant along simplices. -/
theorem FrameAtlas.number_eq (F : FrameAtlas q a U) {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), Y))
    {i j k l : I} (hi : ∀ t, σ t ∈ U i) (hj : ∀ t, σ t ∈ U j) (hk : ∀ t, σ t ∈ U k)
    (hl : ∀ t, σ t ∈ U l) (t t' : stdSimplex ℝ (Fin (n + 1))) :
    F.number i j k l (σ t) = F.number i j k l (σ t') := by
  have hc : ∀ {i j k : I}, (∀ t, σ t ∈ U i) → (∀ t, σ t ∈ U j) → (∀ t, σ t ∈ U k) →
      Continuous fun t => F.phase i j k (σ t) := fun {i j k} hi hj hk =>
    (F.continuousOn_phase i j k).comp_continuous σ.continuous fun t => ⟨⟨hi t, hj t⟩, hk t⟩
  have : PreconnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
  have e := eq_of_continuous_of_int (((hc hj hk hl).sub (hc hi hk hl)).add (hc hi hj hl) |>.sub
    (hc hi hj hk)) (fun t => ⟨_, F.coe_number (hi t) (hj t) (hk t) (hl t)⟩) t t'
  exact Int.cast_injective (α := ℝ) ((F.coe_number (hi t) (hj t) (hk t) (hl t)).trans
    (e.trans (F.coe_number (hi t') (hj t') (hk t') (hl t')).symm))

open Classical in
/-- **The lifting class in terms of an atlas**: it has a cocycle whose value on a small simplex is
the integer of the atlas for the members of the cover at the vertices.  Here `r` numbers the members
of the cover by points, and a set of `𝒲` lies in the members of all its points. -/
theorem IsLiftingClass.exists_cocycle_eq_number (h : IsFrameBundle q a)
    {c : singularCohomologyB ℤ Y ℤ 3} (hc : IsLiftingClass q a c) (F : FrameAtlas q a U)
    {r : Y → I} {𝒲 : Set (Set Y)} (hU : ∀ W ∈ 𝒲, ∀ y ∈ W, W ⊆ U (r y)) :
    ∃ ω : singularCocyclesB ℤ Y ℤ 3, Submodule.Quotient.mk ω = c ∧
      ∀ σ : C(stdSimplex ℝ (Fin 4), Y), (∃ W ∈ 𝒲, ∀ t, σ t ∈ W) → ∀ t,
        ω.1 (ofMap σ) = F.number (r (σ (stdSimplex.vertex 0))) (r (σ (stdSimplex.vertex 1)))
          (r (σ (stdSimplex.vertex 2))) (r (σ (stdSimplex.vertex 3))) (σ t) := by
  obtain ⟨ω, β, α, ρ, hβ, hα, h₁, hρ, hαρ⟩ := h.exists_cochains_phase
  have hω : Submodule.Quotient.mk ω = c := IsLiftingClass.unique h ⟨ω, β, α, rfl, hβ, hα, h₁⟩ hc
  -- the local cochains
  let μ : I → C(stdSimplex ℝ (Fin 3), Y) → ℤ := fun i τ =>
    if h : Continuous fun t => F.frame i (τ t) then β (ofMap ⟨_, h⟩) else 0
  let ν : I → I → C(stdSimplex ℝ (Fin 2), Y) → ℤ := fun i j τ =>
    if h : Continuous fun t => (F.frame i (τ t), F.transition i j (τ t)) then α (ofMap ⟨_, h⟩)
    else 0
  have hl : ∀ i j k y, ∃ N : ℤ, y ∈ U i → y ∈ U j → y ∈ U k →
      (N : ℝ) = F.phase i j k y + ρ (F.frame i y) (F.transition i k y) -
        (ρ (F.frame i y) (F.transition i j y) + ρ (F.frame j y) (F.transition j k y)) :=
    fun i j k y => by
      by_cases hy : y ∈ U i ∧ y ∈ U j ∧ y ∈ U k
      · obtain ⟨N, hN⟩ := hρ (F.frame i y) _ _ _ _ (F.transition_mul hy.1 hy.2.1 hy.2.2)
        rw [F.act_transition hy.1 hy.2.1] at hN
        exact ⟨N, fun _ _ _ => hN⟩
      · exact ⟨0, fun hi hj hk => absurd ⟨hi, hj, hk⟩ hy⟩
  choose l hl using hl
  have hcs : ∀ {n : ℕ} i (τ : C(stdSimplex ℝ (Fin n), Y)), (∀ t, τ t ∈ U i) →
      Continuous fun t => F.frame i (τ t) := fun i τ hτ =>
    (F.continuousOn_frame i).comp_continuous τ.continuous hτ
  have hcu : ∀ {n : ℕ} i j (τ : C(stdSimplex ℝ (Fin n), Y)), (∀ t, τ t ∈ U i) → (∀ t, τ t ∈ U j) →
      Continuous fun t => F.transition i j (τ t) := fun i j τ hτ hτ' =>
    (F.continuousOn_transition i j).comp_continuous τ.continuous fun t => ⟨hτ t, hτ' t⟩
  have hμ : ∀ i (τ : C(stdSimplex ℝ (Fin 3), Y)) (h : Continuous fun t => F.frame i (τ t)),
      μ i τ = β (ofMap ⟨_, h⟩) := fun i τ h => dif_pos h
  have hν : ∀ i j (τ : C(stdSimplex ℝ (Fin 2), Y)) (h : Continuous fun t => F.frame i (τ t))
      (h' : Continuous fun t => F.transition i j (τ t)),
      ν i j τ = α (ofMap (ContinuousMap.prodMk ⟨_, h⟩ ⟨_, h'⟩)) := fun i j τ h h' =>
    dif_pos (h.prodMk h')
  have hact : ∀ {n : ℕ} i j (σ : C(stdSimplex ℝ (Fin n), Y)) (hσ : ∀ t, σ t ∈ U i)
      (hσ' : ∀ t, σ t ∈ U j), a.comp (ContinuousMap.prodMk ⟨_, hcs i σ hσ⟩ ⟨_, hcu i j σ hσ hσ'⟩) =
        ⟨_, hcs j σ hσ'⟩ := fun i j σ hσ hσ' =>
    ContinuousMap.ext fun t => F.act_transition (hσ t) (hσ' t)
  have e₁ : ∀ i (σ : C(stdSimplex ℝ (Fin 4), Y)), (∀ t, σ t ∈ U i) →
      ω.1 (ofMap σ) = ∑ k : Fin 4, (-1 : ℤ) ^ (k : ℕ) • μ i (σ.comp (simplexFace k)) :=
      fun i σ hσ => by
    have e := congrFun hβ (ofMap ⟨_, hcs i σ hσ⟩)
    have e' : q.comp ⟨_, hcs i σ hσ⟩ = σ := ContinuousMap.ext fun t => F.proj_frame (hσ t)
    rw [singularCoboundary_ofMap] at e
    refine Eq.trans ?_ (e.symm.trans (Finset.sum_congr rfl fun k _ => ?_))
    · exact congrArg (fun τ => ω.1 (ofMap τ)) e'.symm
    · rw [hμ i _ (hcs i (σ.comp (simplexFace k)) fun t => hσ _)]
      rfl
  have e₂ : ∀ i j (σ : C(stdSimplex ℝ (Fin 3), Y)), (∀ t, σ t ∈ U i) → (∀ t, σ t ∈ U j) →
      μ j σ - μ i σ = ∑ k : Fin 3, (-1 : ℤ) ^ (k : ℕ) • ν i j (σ.comp (simplexFace k)) :=
    fun i j σ hσ hσ' => by
      have e := congrFun hα (ofMap (ContinuousMap.prodMk ⟨_, hcs i σ hσ⟩ ⟨_, hcu i j σ hσ hσ'⟩))
      rw [singularCoboundary_ofMap] at e
      rw [hμ i _ (hcs i σ hσ), hμ j _ (hcs j σ hσ'), ← hact i j σ hσ hσ']
      refine e.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
      rw [hν i j _ (hcs i (σ.comp (simplexFace k)) fun t => hσ _)
        (hcu i j (σ.comp (simplexFace k)) (fun t => hσ _) fun t => hσ' _)]
      rfl
  have e₃ : ∀ i j k (σ : C(stdSimplex ℝ (Fin 2), Y)), (∀ t, σ t ∈ U i) → (∀ t, σ t ∈ U j) →
      (∀ t, σ t ∈ U k) → ν i j σ + ν j k σ - ν i k σ =
        l i j k (σ (stdSimplex.vertex 1)) - l i j k (σ (stdSimplex.vertex 0)) :=
    fun i j k σ hσ hσ' hσ'' => by
      have hcf : Continuous fun t => F.phase i j k (σ t) :=
        (F.continuousOn_phase i j k).comp_continuous σ.continuous fun t =>
          ⟨⟨hσ t, hσ' t⟩, hσ'' t⟩
      have e := hαρ ⟨_, hcs i σ hσ⟩ ⟨_, hcu i j σ hσ hσ'⟩ ⟨_, hcu j k σ hσ' hσ''⟩
        ⟨_, hcu i k σ hσ hσ''⟩ ⟨_, hcf⟩
        (ContinuousMap.ext fun t => F.transition_mul (hσ t) (hσ' t) (hσ'' t))
      rw [hact i j σ hσ hσ', ← hν i j σ, ← hν j k σ, ← hν i k σ] at e
      refine Int.cast_injective (α := ℝ) ?_
      push_cast
      refine e.trans ?_
      rw [hl i j k _ (hσ _) (hσ' _) (hσ'' _), hl i j k _ (hσ _) (hσ' _) (hσ'' _)]
      simp only [rise, ContinuousMap.coe_mk, F.act_transition (hσ _) (hσ' _)]
  obtain ⟨ψ, hψ⟩ := exists_cochain_of_zigzag hU (fun y => μ (r y)) (fun y y' => ν (r y) (r y'))
    (fun y y' y'' => l (r y) (r y') (r y'')) (fun y => e₁ (r y)) (fun y y' => e₂ (r y) (r y'))
    fun y y' y'' => e₃ (r y) (r y') (r y'')
  have hψ₀ : singularCoboundary ℤ Y ℤ 2 ψ ∈ singularCocyclesB ℤ Y ℤ 3 :=
    mem_singularCocycles_iff.2 (singularCoboundary_sq_apply ℤ Y ℤ 2 ψ)
  refine ⟨ω - ⟨_, hψ₀⟩, Eq.trans (singularCohomologyB.mk_eq_mk_iff.2 ⟨-ψ, ?_⟩) hω, ?_⟩
  · rw [map_neg]
    change _ = ω.1 - singularCoboundary ℤ Y ℤ 2 ψ - ω.1
    abel
  rintro σ ⟨W, hW, hσ⟩ t
  have hx : ∀ k t, σ t ∈ U (r (σ (stdSimplex.vertex k))) := fun k t => hU W hW _ (hσ _) (hσ t)
  refine (hψ σ ⟨W, hW, hσ⟩ _ _ _ _ rfl rfl rfl rfl).trans ?_
  rw [F.number_eq σ (hx 0) (hx 1) (hx 2) (hx 3) t (stdSimplex.vertex 3)]
  refine Int.cast_injective (α := ℝ) ?_
  rw [F.coe_number (hx 0 _) (hx 1 _) (hx 2 _) (hx 3 _)]
  push_cast
  rw [hl _ _ _ _ (hx 1 _) (hx 2 _) (hx 3 _), hl _ _ _ _ (hx 0 _) (hx 2 _) (hx 3 _),
    hl _ _ _ _ (hx 0 _) (hx 1 _) (hx 3 _), hl _ _ _ _ (hx 0 _) (hx 1 _) (hx 2 _)]
  ring

end Supplements
