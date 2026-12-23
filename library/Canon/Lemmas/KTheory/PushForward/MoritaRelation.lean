/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.CommonMultiples
import Canon.Lemmas.KTheory.PushForward.FiniteAbsorption
import Canon.Lemmas.KTheory.PushForward.FramedBundles
import Canon.Lemmas.KTheory.PushForward.Morita

/-!
# Morita equivalence is transitive

Two stabilisations of a bundle have a common stabilisation, so bundles that are Morita equivalent to
one are Morita equivalent.  For a finite group a bundle is Morita equivalent to its tensor product
with the compact operators of any representation.

## Main results

* `KTheory.CompactOperatorBundle.exists_stabilization_of_pairing`: tensor products with twistings of
  the point.
* `KTheory.CompactOperatorBundle.MoritaEquivalence.nonempty_trans`: transitivity.
* `KTheory.CompactOperatorBundle.Stabilization.nonempty_moritaEquivalence`: a bundle and its
  stabilisations.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle

section stabilization

variable {G X H H₁ H₂ K P P₁ P₂ R : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P₁] [MulAction G P₁]
  [TopologicalSpace P₂] [MulAction G P₂] [TopologicalSpace R] [MulAction G R]
  {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}
  {ρ : CompactOperatorBundle G X H P}
  {A : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K R}

/-- The algebra of the compact operators of a representation has the class of the trivial
representation. -/
theorem IsFramedBy.exists_isSplitRepresentationClass {κ : G →* unitary (K →L[ℂ] K)}
    {r : WithTrivialAction G PUnit.{1} → R} (h : A.IsFramedBy κ r)
    (hκ : ∀ v : K, Continuous fun g => (κ g : K →L[ℂ] K) v) :
    ∃ c, A.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c :=
  CompactOperatorBundle.exists_isSplitRepresentationClass (p := r default) hκ
    (fun g => (h.smul_frame g default).trans (by rw [Subsingleton.elim (g • default) default]))
    (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const

/-- **A tensor product with a twisting of the point** that has the class of the trivial
representation is a stabilisation, and two bundles with the same one are Morita equivalent. -/
theorem exists_stabilization_of_pairing {c : equivariantK0 A.action}
    (hc : A.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c)
    (μ : Pairing σ A ρ EquivariantMap.fst) :
    Nonempty (Stabilization σ ρ) ∧
      (Nonempty (Pairing τ A ρ EquivariantMap.fst) → Nonempty (MoritaEquivalence σ τ)) := by
  obtain ⟨p, π, W, -, -, -, hW⟩ :=
    IsSplitRepresentationClass.exists_isRepresentationClass (c := ⟨c, hc.augmentation_eq_zero⟩) hc
  let s : Stabilization σ ρ :=
    { Space := K
      Frames := R
      point := A
      frame := p
      character := W
      unit := _
      isRepresentationClass_unit := hW
      pairing := μ }
  exact ⟨⟨s⟩, fun ⟨ν⟩ => ⟨{ Fibre := H, Frames := P, stable := ρ, left := s, pairing := ν }⟩⟩

end stabilization

section relation

variable {G X H₁ H₂ H₃ P₁ P₂ P₃ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃] [Nontrivial H₃]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P₃] [MulAction G P₃] {σ : CompactOperatorBundle G X H₁ P₁}
  {τ : CompactOperatorBundle G X H₂ P₂} {υ : CompactOperatorBundle G X H₃ P₃}

/-- **Morita equivalence is transitive.** -/
theorem MoritaEquivalence.nonempty_trans (e : MoritaEquivalence σ τ) (e' : MoritaEquivalence τ υ) :
    Nonempty (MoritaEquivalence σ υ) := by
  have hf : IsHomeomorph (EquivariantMap.fst : EquivariantMap G
      (WithTrivialAction G PUnit.{1} × WithTrivialAction G PUnit.{1}) _).1 :=
    (Homeomorph.prodUnique _ _).isHomeomorph
  obtain ⟨K, _, _, _, _, T, hT, hd⟩ := exists_tensorSpace e.left.Space e'.left.Space
  obtain ⟨R, _, _, C, ⟨κ⟩⟩ := exists_pairing_of_tensor e.left.point e'.left.point hT hd
    EquivariantMap.fst hf
  obtain ⟨c, -, hc⟩ := κ.exists_isProduct_one hf
    e.left.isRepresentationClass_unit.isSplitRepresentationClass_one
    e'.left.isRepresentationClass_unit.isSplitRepresentationClass_one
  obtain ⟨L, _, _, _, _, S, hS, hS'⟩ := exists_tensorSpace e.Fibre e'.left.Space
  obtain ⟨P, _, _, ρ, ⟨ν⟩⟩ := exists_pairing_of_tensor e.stable e'.left.point hS hS'
    EquivariantMap.fst (Homeomorph.prodUnique _ _).isHomeomorph
  let α : Pairing e'.left.point e.left.point C EquivariantMap.fst :=
    κ.exchange fun _ _ => Subsingleton.elim _ _
  obtain ⟨μ, -⟩ := Pairing.exists_isAssociated e.left.pairing ν κ (g' := EquivariantMap.fst) hf
    fun _ _ _ => rfl
  obtain ⟨ν', -⟩ := Pairing.exists_of_commonMultiple e.pairing ν κ e'.left.pairing α
  obtain ⟨μ', -⟩ := Pairing.exists_isAssociated e'.pairing ν' α (g' := EquivariantMap.fst) hf
    fun _ _ _ => rfl
  exact (exists_stabilization_of_pairing hc μ).2 ⟨μ'⟩

/-- **A bundle is Morita equivalent to its stabilisations**, for a finite group. -/
theorem Stabilization.nonempty_moritaEquivalence [Finite G] [DiscreteTopology G]
    (s : Stabilization σ τ) : Nonempty (MoritaEquivalence σ τ) := by
  have := Fintype.ofFinite G
  obtain ⟨p, π, _, _, -, hp, -⟩ := s.isRepresentationClass_unit.isSplitRepresentationClass_one
  have hV : s.point.IsFramedBy π fun _ => p :=
    ⟨continuous_const, fun _ => Subsingleton.elim _ _, fun g _ => hp g⟩
  obtain ⟨K, _, _, _, _, T, hT, hd⟩ := exists_tensor_absorbing s.Space
  obtain ⟨S, hS, hS', hSπ⟩ := exists_tensor_translation π hT hd
  have hc : ∀ v : PiLp 2 fun _ : G => K, Continuous fun g =>
      (translation G K g : (PiLp 2 fun _ : G => K) →L[ℂ] PiLp 2 fun _ : G => K) v := fun _ =>
    continuous_of_discreteTopology
  let A := ofRep (WithTrivialAction G PUnit.{1}) hc
  have hA : A.IsFramedBy (translation G K) _ := isFramedBy_ofRep hc
  obtain ⟨α⟩ := hV.nonempty_pairing hA hA hS hS' hSπ
  obtain ⟨L, _, _, _, _, U, hU, hU'⟩ := exists_tensorSpace H₁ (PiLp 2 fun _ : G => K)
  obtain ⟨P, _, _, ρ, ⟨μ⟩⟩ := exists_pairing_of_tensor σ A hU hU' EquivariantMap.fst
    (Homeomorph.prodUnique _ _).isHomeomorph
  obtain ⟨μ', -⟩ := Pairing.exists_of_commonMultiple σ.unitPairing μ
    (A.unitPairing.exchange fun _ _ => Subsingleton.elim _ _) s.pairing α
  obtain ⟨c, hc'⟩ := hA.exists_isSplitRepresentationClass hc
  exact (exists_stabilization_of_pairing hc' μ).2 ⟨μ'⟩

end relation

end KTheory.CompactOperatorBundle
