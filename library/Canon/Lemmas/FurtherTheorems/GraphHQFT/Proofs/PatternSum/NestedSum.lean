/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.ImageTransfer
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.MarkTransfer
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.Union
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.UnionAbsorb

/-!
# The sum of a union with a weight of both parts

The state sum of a union of two systems, with a weight that sees the labels and states of both, is a
sum over those of the first part of sums over those of the second.

## Main results

* `FurtherTheorems.GraphHQFT.systemSumWith_union_nested`: the sum of a union, in turn.
-/

open Function Set StateSum DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT
  FieldTheoryResults.RimSystem
open scoped Classical

universe w'

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {W W₁ W₂ : Type} [TopologicalSpace W] [TopologicalSpace W₁] [TopologicalSpace W₂]
  {B : Set W} {B₁ : Set W₁} {B₂ : Set W₂} {G : Type w'} [Group G] {ρ : PathDegree W G}
  {ρ₁ : PathDegree W₁ G} {ρ₂ : PathDegree W₂ G} {k : Type*} [Field k] {J I₀ : Type*}
  (gp gn : TetWeights k J I₀) (col : G → Finset J) (st : J → J → J → Finset I₀) (d : J → k) (c : k)

/-- **A function of admissible labels and states** as a sum over all of them. -/
theorem assignSum_frozenAt (T : TetraSystem W B) (b : W → J) (b' : W → I₀) {χ : W → J} {s : W → I₀}
    (hχ : ∀ p ∈ T.edgeCentres, χ p ∈ col (colourDeg ρ T p))
    (hs : ∀ p ∈ T.faceCentres, s p ∈ stateSet T st χ p) {Φ : (W → J) → (W → I₀) → k}
    (hΦ : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑T.edgeCentres → EqOn s s' ↑T.faceCentres → Φ χ s = Φ χ' s') :
    (assignSum (fun p => col (colourDeg ρ T p)) T.edgeCentres b fun κ =>
      assignSum (stateSet T st κ) T.faceCentres b' fun τ =>
        frozenAt T.edgeCentres T.faceCentres κ τ χ s * Φ κ τ) = Φ χ s := by
  have hχ₀ : EqOn χ (fun x => if x ∈ T.edgeCentres then χ x else b x) ↑T.edgeCentres :=
    fun x hx => (if_pos hx).symm
  have hs₀ : EqOn s (fun x => if x ∈ T.faceCentres then s x else b' x) ↑T.faceCentres :=
    fun x hx => (if_pos hx).symm
  set χ₀ := fun x => if x ∈ T.edgeCentres then χ x else b x
  set s₀ := fun x => if x ∈ T.faceCentres then s x else b' x
  have key := assignSum_ite_eq_single (col := fun p => col (colourDeg ρ T p)) (E := T.edgeCentres)
    (b := b) (κ := χ₀) (fun κ => assignSum (stateSet T st κ) T.faceCentres b' fun τ =>
      if ∀ x ∈ T.faceCentres, τ x = s₀ x then Φ κ τ else 0)
    (fun x hx => hχ₀ hx ▸ hχ x hx) fun x hx => if_neg hx
  have key' := assignSum_ite_eq_single (col := stateSet T st χ₀) (E := T.faceCentres) (b := b')
    (κ := s₀) (fun τ => Φ χ₀ τ) (fun x hx => hs₀ hx ▸
      stateSet_congr_edgeCentres st hχ₀ hx ▸ hs x hx) fun x hx => if_neg hx
  rw [hΦ hχ₀ hs₀, ← key', ← key]
  refine assignSum_congr fun κ _ _ => ?_
  have hiff : (∀ x ∈ T.edgeCentres, χ x = κ x) ↔ ∀ x ∈ T.edgeCentres, κ x = χ₀ x :=
    forall₂_congr fun x hx => by rw [hχ₀ hx, eq_comm]
  by_cases h : ∀ x ∈ T.edgeCentres, κ x = χ₀ x
  · rw [if_pos h]
    refine assignSum_congr fun τ _ _ => ?_
    rw [frozenAt, ite_mul, one_mul, zero_mul]
    exact if_congr ((and_iff_right (hiff.2 h)).trans (forall₂_congr fun x hx => by
      rw [hs₀ hx, eq_comm])) rfl rfl
  · rw [if_neg h]
    refine (assignSum_congr (F' := fun _ => 0) fun τ _ _ => ?_).trans
      (Finset.sum_eq_zero fun _ _ => rfl)
    rw [frozenAt, if_neg fun h' => h (hiff.1 h'.1), zero_mul]

variable [Nonempty J] [Nonempty I₀]

/-- The sum of a system with a sum of weights over assignments. -/
theorem systemSumWith_assignSum (T : TetraSystem W B) {V L : Type*} (col' : V → Finset L)
    (E : Finset V) (b : V → L) (Φ : (V → L) → (W → J) → (W → I₀) → k) :
    systemSumWith ρ T gp gn col st d c (fun χ s => assignSum col' E b fun κ => Φ κ χ s) =
      assignSum col' E b fun κ => systemSumWith ρ T gp gn col st d c (Φ κ) := by
  simpa only [assignSum, one_mul] using systemSumWith_sum_mul ρ gp gn col st d c (T := T)
    (E.pi col') (fun _ => 1) fun f => Φ fun x => if h : x ∈ E then f x h else b x

/-- A constant factor of the weight. -/
theorem systemSumWith_mul_const (T : TetraSystem W B) (a : k) (Φ : (W → J) → (W → I₀) → k) :
    systemSumWith ρ T gp gn col st d c (fun χ s => Φ χ s * a) =
      systemSumWith ρ T gp gn col st d c Φ * a := by
  simpa [mul_comm] using systemSumWith_sum_mul ρ gp gn col st d c (T := T) {()} (fun _ => a)
    fun _ => Φ

/-- Two nested sums over assignments in the other order. -/
theorem assignSum_nested_comm {V V' Z Z' L L' N N' M : Type*} [AddCommMonoid M]
    {c₁ : V → Finset L} {t₁ : (V → L) → V' → Finset L'} {c₂ : Z → Finset N}
    {t₂ : (Z → N) → Z' → Finset N'} (E₁ : Finset V) (F₁ : Finset V') (E₂ : Finset Z)
    (F₂ : Finset Z') (b₁ : V → L) (b₁' : V' → L') (b₂ : Z → N) (b₂' : Z' → N')
    (H : (V → L) → (V' → L') → (Z → N) → (Z' → N') → M) :
    (assignSum c₁ E₁ b₁ fun κ => assignSum (t₁ κ) F₁ b₁' fun τ =>
        assignSum c₂ E₂ b₂ fun κ' => assignSum (t₂ κ') F₂ b₂' fun τ' => H κ τ κ' τ') =
      assignSum c₂ E₂ b₂ fun κ' => assignSum (t₂ κ') F₂ b₂' fun τ' =>
        assignSum c₁ E₁ b₁ fun κ => assignSum (t₁ κ) F₁ b₁' fun τ => H κ τ κ' τ' := by
  refine (assignSum_congr fun κ _ _ => assignSum_comm _ _ _ _ _).trans
    ((assignSum_comm _ _ _ _ _).trans (assignSum_congr fun κ' _ _ => ?_))
  exact (assignSum_congr fun κ _ _ => assignSum_comm _ _ _ _ _).trans (assignSum_comm _ _ _ _ _)

/-- The sum over all labels and states of the frozen sums of a system. -/
theorem assignSum_systemSumWith (T : TetraSystem W B) (b : W → J) (b' : W → I₀)
    (F : (W → J) → (W → I₀) → k) {K : (W → J) → (W → I₀) → k}
    (hK : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑T.edgeCentres → EqOn s s' ↑T.faceCentres → K χ s = K χ' s') :
    (assignSum (fun p => col (colourDeg ρ T p)) T.edgeCentres b fun κ =>
      assignSum (stateSet T st κ) T.faceCentres b' fun τ =>
        systemSumWith ρ T gp gn col st d c (fun χ s =>
          F χ s * frozenAt T.edgeCentres T.faceCentres κ τ χ s) * K κ τ) =
      systemSumWith ρ T gp gn col st d c fun χ s => F χ s * K χ s := by
  refine Eq.symm ((systemSumWith_congr _ _ _ _ _ _ _ _ fun χ s hχ hs => ?_).trans
    ((systemSumWith_assignSum gp gn col st d c T (fun p => col (colourDeg ρ T p)) T.edgeCentres b
      fun κ χ s => assignSum (stateSet T st κ) T.faceCentres b' fun τ =>
        F χ s * frozenAt T.edgeCentres T.faceCentres κ τ χ s * K κ τ).trans
          (assignSum_congr fun κ _ _ => ?_)))
  · rw [← assignSum_frozenAt col st T b b' hχ hs hK, mul_assignSum]
    refine assignSum_congr fun κ _ _ => ?_
    rw [mul_assignSum]
    exact assignSum_congr fun τ _ _ => (mul_assoc _ _ _).symm
  · rw [systemSumWith_assignSum]
    exact assignSum_congr fun τ _ _ => systemSumWith_mul_const ..

variable {T₁ : TetraSystem W₁ B₁} {T₂ : TetraSystem W₂ B₂} {U : TetraSystem W B} {i₁ : C(W₁, W)}
  {i₂ : C(W₂, W)} {ι₁ : Fin T₁.card → Fin U.card} {ι₂ : Fin T₂.card → Fin U.card}

/-- **The sum of a union with a weight of both parts**, in turn. -/
theorem systemSumWith_union_nested (e : Fin T₁.card ⊕ Fin T₂.card ≃ Fin U.card)
    (he₁ : ∀ t, e (Sum.inl t) = ι₁ t) (he₂ : ∀ t, e (Sum.inr t) = ι₂ t)
    (h₁ : IsPart T₁ U i₁ ι₁) (h₂ : IsPart T₂ U i₂ ι₂) (hU : U.IsGlued)
    (hρ₁ : ∀ {x y : W₁} (p : Path x y), ρ₁.deg p = ρ.deg (p.map i₁.continuous))
    (hρ₂ : ∀ {x y : W₂} (p : Path x y), ρ₂.deg p = ρ.deg (p.map i₂.continuous))
    (hc : c ≠ 0) (hd : ∀ a, ∀ j ∈ col a, d j ≠ 0)
    {Φ : (W₁ → J) → (W₁ → I₀) → (W₂ → J) → (W₂ → I₀) → k}
    (hΦ₁ : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑T₁.edgeCentres → EqOn s s' ↑T₁.faceCentres →
      Φ χ s = Φ χ' s')
    (hΦ₂ : ∀ χ₁ s₁ ⦃χ χ' s s'⦄, EqOn χ χ' ↑T₂.edgeCentres → EqOn s s' ↑T₂.faceCentres →
      Φ χ₁ s₁ χ s = Φ χ₁ s₁ χ' s') :
    systemSumWith ρ U gp gn col st d c (fun χ s => Φ (χ ∘ i₁) (s ∘ i₁) (χ ∘ i₂) (s ∘ i₂)) =
      assignSum (fun p => col (colourDeg ρ U p))
        (T₁.edgeCentres.image i₁ ∩ T₂.edgeCentres.image i₂) (fun _ => Classical.arbitrary J)
        fun κ => assignSum (stateSet U st κ)
          (T₁.faceCentres.image i₁ ∩ T₂.faceCentres.image i₂) (fun _ => Classical.arbitrary I₀)
          fun τ =>
            c ^ (T₁.vertexPoints.image i₁ ∩ T₂.vertexPoints.image i₂).card *
                (∏ p ∈ T₁.edgeCentres.image i₁ ∩ T₂.edgeCentres.image i₂, d (κ p))⁻¹ *
              systemSumWith ρ₁ T₁ gp gn col st d c fun χ s =>
                frozenAt (T₁.edgeCentres.filter fun x => i₁ x ∈ T₂.edgeCentres.image i₂)
                    (T₁.faceCentres.filter fun x => i₁ x ∈ T₂.faceCentres.image i₂)
                    (κ ∘ i₁) (τ ∘ i₁) χ s *
                  systemSumWith ρ₂ T₂ gp gn col st d c fun χ' s' =>
                    frozenAt (T₂.edgeCentres.filter fun x => i₂ x ∈ T₁.edgeCentres.image i₁)
                      (T₂.faceCentres.filter fun x => i₂ x ∈ T₁.faceCentres.image i₁)
                      (κ ∘ i₂) (τ ∘ i₂) χ' s' * Φ χ s χ' s' := by
  obtain ⟨hE, hF, -⟩ := image_union_eq e he₁ he₂ h₁ h₂
  have hmemE : ∀ p ∈ T₁.edgeCentres, i₁ p ∈ U.edgeCentres := fun p hp =>
    hE ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
  have hmemF : ∀ p ∈ T₁.faceCentres, i₁ p ∈ U.faceCentres := fun p hp =>
    hF ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
  have hfro : ∀ κ τ ⦃χ χ' : W₁ → J⦄ ⦃s s' : W₁ → I₀⦄, EqOn χ χ' ↑T₁.edgeCentres →
      EqOn s s' ↑T₁.faceCentres → (frozenAt T₁.edgeCentres T₁.faceCentres κ τ χ s : k) =
        frozenAt T₁.edgeCentres T₁.faceCentres κ τ χ' s' := fun κ τ χ χ' s s' hχ hs =>
    if_congr (and_congr (forall₂_congr fun x hx => by rw [hχ hx])
      (forall₂_congr fun x hx => by rw [hs hx])) rfl rfl
  refine (systemSumWith_congr _ _ _ _ _ _ _ _ fun χ s hχ hs =>
    (assignSum_frozenAt col st T₁ (ρ := ρ₁) (fun _ => Classical.arbitrary J)
      (fun _ => Classical.arbitrary I₀) (χ := χ ∘ i₁) (s := s ∘ i₁) (fun p hp => ?_)
      (fun p hp => ?_) (Φ := fun κ τ => Φ κ τ (χ ∘ i₂) (s ∘ i₂))
      fun _ _ _ _ he hf => congrFun₂ (hΦ₁ he hf) _ _).symm).trans ?_
  · rw [← h₁.colourDeg_eq hρ₁ hU hp]
    exact hχ _ (hmemE p hp)
  · rw [← h₁.stateSet_eq st χ hp]
    exact hs _ (hmemF p hp)
  rw [systemSumWith_assignSum]
  simp only [systemSumWith_assignSum]
  refine (assignSum_congr fun κ _ _ => assignSum_congr fun τ _ _ =>
    systemSumWith_union gp gn col st d c e he₁ he₂ h₁ h₂ hU hρ₁ hρ₂
      hc hd (hfro κ τ) (hΦ₂ κ τ)).trans ?_
  rw [assignSum_nested_comm]
  refine assignSum_congr fun κ' _ _ => assignSum_congr fun τ' _ _ => ?_
  set q := c ^ (T₁.vertexPoints.image i₁ ∩ T₂.vertexPoints.image i₂).card *
    (∏ p ∈ T₁.edgeCentres.image i₁ ∩ T₂.edgeCentres.image i₂, d (κ' p))⁻¹
  refine Eq.trans ?_ (congrArg (q * ·) (assignSum_systemSumWith gp gn col st d c T₁ (ρ := ρ₁)
    (fun _ => Classical.arbitrary J) (fun _ => Classical.arbitrary I₀) _ (K := fun χ s =>
      systemSumWith ρ₂ T₂ gp gn col st d c fun χ' s' => _ * Φ χ s χ' s') fun _ _ _ _ he hf => ?_))
  · rw [mul_assignSum]
    refine assignSum_congr fun κ _ _ => ?_
    rw [mul_assignSum]
    exact assignSum_congr fun τ _ _ => mul_assoc _ _ _
  · rw [hΦ₁ he hf]

end FurtherTheorems.GraphHQFT

end
