/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.LensSum
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Frozen

/-!
# The state sum of a system with an attached one

A system of tetrahedra is attached to another one, and points of it may be identified where it is
attached.  The sum of both is that of the other system, with the sum of the attached one as weight.

## Main results

* `FurtherTheorems.GraphHQFT.systemSumWith_union_collar`: the sum of both systems.
* `FurtherTheorems.GraphHQFT.collarKernel_eq_systemSumWith`: the sum of the attached one.
-/

open Function Set StateSum DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem
  FieldTheoryResults.RimSystem
open scoped Classical

universe w'

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {W W₁ V : Type} [TopologicalSpace W] [TopologicalSpace W₁] [TopologicalSpace V]
  {B : Set W} {B₁ : Set W₁} {B₂ : Set V} {G : Type w'} [Group G] {ρ : PathDegree W G}
  {ρ₁ : PathDegree W₁ G} {k : Type*} [Field k] {J I₀ : Type*} (gp gn : TetWeights k J I₀)
  (col : G → Finset J) (st : J → J → J → Finset I₀) (d : J → k) (q : k)

section
variable [Nonempty J] [Nonempty I₀] {T : TetraSystem W₁ B₁} {i : C(W₁, W)} {A : TetraSystem V B₂}
  {j : C(V, W)} {U : TetraSystem W B}

/-- **The sum of a system and an attached one**, with a weight of both. -/
theorem systemSumWith_union_collar (hj : IsAlone (fun _ : Unit => A) fun _ => j) (hA : A.IsGlued)
    (hU : U.IsGlued)
    (e : Fin T.card ⊕ Fin (imageSystem (fun _ : Unit => A) (fun _ => j) hj).card ≃ Fin U.card)
    (h₁ : IsPart T U i (e ∘ Sum.inl))
    (h₂ : IsPart (imageSystem (fun _ : Unit => A) (fun _ => j) hj) U
      ⟨Subtype.val, continuous_subtype_val⟩ (e ∘ Sum.inr))
    (hρ₁ : ∀ {x y : W₁} (p : Path x y), ρ₁.deg p = ρ.deg (p.map i.continuous))
    (hq : q ≠ 0) (hd : ∀ a, ∀ l ∈ col a, d l ≠ 0) (inner : Set V)
    (hsep : ∀ v ∉ inner, ∀ v', j v = j v' → v = v')
    (hinV : ∀ v ∈ A.vertexPoints, j v ∈ T.vertexPoints.image i ↔ v ∈ inner)
    (hinE : ∀ v ∈ A.edgeCentres, j v ∈ T.edgeCentres.image i ↔ v ∈ inner)
    (hinF : ∀ v ∈ A.faceCentres, j v ∈ T.faceCentres.image i ↔ v ∈ inner)
    {Φ : (W₁ → J) → (W₁ → I₀) → (V → J) → (V → I₀) → k}
    (hΦ₁ : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑T.edgeCentres → EqOn s s' ↑T.faceCentres → Φ χ s = Φ χ' s')
    (hΦ₂ : ∀ χ s ⦃μ μ' r r'⦄, EqOn μ μ' ↑A.edgeCentres → EqOn r r' ↑A.faceCentres →
      Φ χ s μ r = Φ χ s μ' r') (κ₀ : (W₁ → J) → V → J) (τ₀ : (W₁ → I₀) → V → I₀)
    (hκ₀ : ∀ χ, ∀ x ∈ T.edgeCentres, ∀ v ∈ A.edgeCentres, j v = i x → κ₀ χ v = χ x)
    (hτ₀ : ∀ s, ∀ x ∈ T.faceCentres, ∀ v ∈ A.faceCentres, j v = i x → τ₀ s v = s x) :
    systemSumWith ρ U gp gn col st d q (fun χ s => Φ (χ ∘ i) (s ∘ i) (χ ∘ j) (s ∘ j)) =
      systemSumWith ρ₁ T gp gn col st d q fun χ s =>
        collarKernel A inner (ρ.comap j) gp gn col st d q (Φ χ s) (κ₀ χ) (τ₀ s) := by
  obtain ⟨hE, hF, -⟩ := image_union_eq e (fun _ => rfl) (fun _ => rfl) h₁ h₂
  have hfro : ∀ κ τ ⦃χ χ' : W₁ → J⦄ ⦃s s' : W₁ → I₀⦄, EqOn χ χ' ↑T.edgeCentres →
      EqOn s s' ↑T.faceCentres → (frozenAt T.edgeCentres T.faceCentres κ τ χ s : k) =
        frozenAt T.edgeCentres T.faceCentres κ τ χ' s' := fun κ τ χ χ' s s' hχ hs =>
    if_congr (and_congr (forall₂_congr fun x hx => by rw [hχ hx])
      (forall₂_congr fun x hx => by rw [hs hx])) rfl rfl
  refine (systemSumWith_congr _ _ _ _ _ _ _ _ fun χ s hχ hs =>
    (assignSum_frozenAt col st T (ρ := ρ₁) (fun _ => Classical.arbitrary J)
      (fun _ => Classical.arbitrary I₀) (χ := χ ∘ i) (s := s ∘ i) (fun p hp => ?_)
      (fun p hp => ?_) (Φ := fun κ τ => Φ κ τ (χ ∘ j) (s ∘ j))
      fun _ _ _ _ he hf => congrFun₂ (hΦ₁ he hf) _ _).symm).trans ?_
  · rw [← h₁.colourDeg_eq hρ₁ hU hp]
    exact hχ _ (hE ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
  · rw [← h₁.stateSet_eq st χ hp]
    exact hs _ (hF ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
  have key := fun κ τ => systemSumWith_union_collars_mul (fun _ : Unit => A) (fun _ => j) hj
    (ρ₁ := ρ₁) (ρ := ρ) (ρc := fun _ => ρ.comap j) gp gn col st d q (fun _ => hA) hU e
    (fun _ => rfl) (fun _ => rfl) h₁ h₂ hρ₁ (fun _ _ _ _ => rfl) hq hd (fun _ => inner)
    (fun _ v _ v' hv h => by rw [hsep v hv v' h]) (fun _ => hinV) (fun _ => hinE) (fun _ => hinF)
    (Φ₁ := frozenAt T.edgeCentres T.faceCentres κ τ) (hfro κ τ) (K := Unit) (fun _ _ => Φ κ τ)
    (fun _ _ => hΦ₂ κ τ) (fun χ _ => κ₀ χ) (fun s _ => τ₀ s) (fun χ _ => hκ₀ χ) fun s _ => hτ₀ s
  simp only [Finset.univ_unique, Finset.sum_singleton, Finset.prod_singleton] at key
  refine Eq.trans ?_ (systemSumWith_congr _ _ _ _ _ _ _ _ fun χ s hχ hs =>
    assignSum_frozenAt col st T (fun _ => Classical.arbitrary J) (fun _ => Classical.arbitrary I₀)
      hχ hs (Φ := fun κ τ =>
        collarKernel A inner (ρ.comap j) gp gn col st d q (Φ κ τ) (κ₀ χ) (τ₀ s))
        fun _ _ _ _ he hf => by rw [hΦ₁ he hf])
  simp only [systemSumWith_assignSum, key]
  rfl

/-- **The sum of an attached system** is that with the values where it is attached frozen. -/
theorem collarKernel_eq_systemSumWith {σ : PathDegree V G} (hq : q ≠ 0) (inner : Set V) {κ₀ : V → J}
    {τ₀ : V → I₀} (hκ₀ : ∀ v ∈ A.edgeCentres.filter (· ∈ inner), κ₀ v ∈ col (colourDeg σ A v))
    (hd : ∀ v ∈ A.edgeCentres.filter (· ∈ inner), d (κ₀ v) ≠ 0)
    (hτ₀ : ∀ χ : V → J, (∀ v ∈ A.edgeCentres.filter (· ∈ inner), χ v = κ₀ v) →
      ∀ v ∈ A.faceCentres.filter (· ∈ inner), τ₀ v ∈ stateSet A st χ v)
    {Φ : (V → J) → (V → I₀) → k}
    (hΦ : ∀ ⦃μ μ' r r'⦄, EqOn μ μ' ↑A.edgeCentres → EqOn r r' ↑A.faceCentres → Φ μ r = Φ μ' r') :
    collarKernel A inner σ gp gn col st d q Φ κ₀ τ₀ =
      q ^ (A.vertexPoints.filter (· ∈ inner)).card *
        (∏ v ∈ A.edgeCentres.filter (· ∈ inner), d (κ₀ v))⁻¹ *
        systemSumWith σ A gp gn col st d q fun μ r =>
          (if (∀ v ∈ A.edgeCentres.filter (· ∈ inner), μ v = κ₀ v) ∧
            ∀ v ∈ A.faceCentres.filter (· ∈ inner), r v = τ₀ v then 1 else 0) * Φ μ r := by
  have hF : ∀ S : Finset V, S.filter (· ∉ inner) = S \ S.filter (· ∈ inner) :=
    fun S => Finset.filter_not _ _
  have hV : q ^ (A.vertexPoints.filter (· ∈ inner)).card * q⁻¹ ^ A.vertexPoints.card =
      q⁻¹ ^ (A.vertexPoints \ A.vertexPoints.filter (· ∈ inner)).card := by
    rw [← Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (· ∈ inner) A.vertexPoints),
      pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hq, one_pow, mul_one]
  rw [systemSumWith_ite gp gn col st d q A (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    hκ₀ hτ₀ hΦ, collarKernel, hF, hF, hF, mul_mul_mul_comm, hV]
  refine congrArg (_ * ·) (Eq.symm ((mul_assignSum _ _).trans (assignSum_congr fun χ _ hχ => ?_)))
  rw [← mul_assoc, ← Finset.prod_sdiff (Finset.filter_subset (· ∈ inner) A.edgeCentres),
    Finset.prod_congr (g := fun v => d (κ₀ v)) rfl fun v hv => congrArg d
      (hχ v fun h => (Finset.mem_sdiff.1 h).2 hv), mul_comm (_⁻¹),
    mul_inv_cancel_right₀ (Finset.prod_ne_zero_iff.2 hd)]

end

end FurtherTheorems.GraphHQFT

end
