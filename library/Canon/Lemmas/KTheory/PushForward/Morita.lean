/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing.MoritaEquivalence.Isomorphism
import Canon.Lemmas.KTheory.FHT.PairingTransport
import Canon.Lemmas.KTheory.FHT.ProductAssoc
import Canon.Lemmas.KTheory.PushForward.PulledProducts
import Canon.Lemmas.KTheory.PushForward.UnitPairing

/-!
# Morita equivalences from isomorphisms of twistings

Every twisting is a stabilisation of itself, with the one-dimensional trivial representation.  So
isomorphic twistings are Morita equivalent.

## Main definitions

* `KTheory.CompactOperatorBundle.Stabilization.refl`: a twisting as its own stabilisation.
* `KTheory.CompactOperatorBundle.MoritaEquivalence.ofIsBundleMap`: the Morita equivalence of an
  isomorphism.
* `KTheory.CompactOperatorBundle.MoritaEquivalence.symm`: the inverse.

## Main results

* `KTheory.CompactOperatorBundle.MoritaEquivalence.equiv_ofIsBundleMap`: its isomorphism of twisted
  groups.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

variable {G : Type} {X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (σ : CompactOperatorBundle G X H P)

variable [IsTopologicalGroup G] [CompactSpace G]

/-- A twisting as its own stabilisation. -/
def Stabilization.refl : Stabilization σ σ where
  Space := ℂ
  Frames := (trivialProjectiveRep G ℂ).Frames (WithTrivialAction G PUnit.{1})
  point := trivialTwisting G (WithTrivialAction G PUnit.{1}) ℂ
  frame := (default, Frame.one)
  character := scalarCharacter _ _
  unit := ⟨oneClass _ (isSection_one _), of_idempotentOfSection_mem_twistedK _ _ _ _⟩
  isRepresentationClass_unit := isRepresentationClass_scalarCharacter _ _ _
  pairing := σ.unitPairing

/-- The tensor product with the compact operators of a Hilbert space with trivial action. -/
def Stabilization.ofTrivial {K H' P' : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Nontrivial K] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] [Nontrivial H'] [TopologicalSpace P'] [MulAction G P']
    {σ : CompactOperatorBundle G X H P} {ρ : CompactOperatorBundle G X H' P'}
    (μ : Pairing σ (trivialTwisting G (WithTrivialAction G PUnit.{1}) K) ρ EquivariantMap.fst) :
    Stabilization σ ρ where
  Space := K
  Frames := (trivialProjectiveRep G K).Frames (WithTrivialAction G PUnit.{1})
  point := trivialTwisting G (WithTrivialAction G PUnit.{1}) K
  frame := (exists_isRepresentationClass_trivialTwisting G K).choose
  character := (exists_isRepresentationClass_trivialTwisting G K).choose_spec.choose
  unit := (exists_isRepresentationClass_trivialTwisting G K).choose_spec.choose_spec.choose
  isRepresentationClass_unit :=
    (exists_isRepresentationClass_trivialTwisting G K).choose_spec.choose_spec.choose_spec
  pairing := μ

/-- The isomorphism of a stabilisation is the exterior product with the class of the trivial
representation. -/
theorem Stabilization.equiv_eq_iff {H' P' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] [Nontrivial H'] [TopologicalSpace P'] [MulAction G P']
    {σ : CompactOperatorBundle G X H P} {ρ : CompactOperatorBundle G X H' P'}
    (s : Stabilization σ ρ) (x : σ.twistedK) (z : ρ.twistedK) :
    s.equiv x = z ↔ s.pairing.IsProduct x.1 s.unit.1 z.1 :=
  Pairing.exteriorProduct_eq_iff _ _ x s.unit z

section comap

variable {H' P' Q : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [Nontrivial H'] [TopologicalSpace P'] [MulAction G P'] [TopologicalSpace Q] [MulAction G Q]
  {σ : CompactOperatorBundle G X H P} {τ : CompactOperatorBundle G X H Q}
  {ρ : CompactOperatorBundle G X H' P'} {F : P → Q} (s : Stabilization τ ρ)
  (hF : IsBundleMap σ τ id F)

/-- A stabilisation of a twisting is one of every isomorphic twisting. -/
def Stabilization.comap : Stabilization σ ρ where
  Space := s.Space
  Frames := s.Frames
  point := s.point
  frame := s.frame
  character := s.character
  unit := s.unit
  isRepresentationClass_unit := s.isRepresentationClass_unit
  pairing :=
    { tensor := s.pairing.tensor
      inner_tensor := s.pairing.inner_tensor
      dense_tensor := s.pairing.dense_tensor
      left := s.pairing.left
      left_tensor := s.pairing.left_tensor
      right := s.pairing.right
      right_tensor := s.pairing.right_tensor
      frame := fun p q => s.pairing.frame (F p) q
      continuous_frame := s.pairing.continuous_frame.comp
        ((hF.continuous_map.comp continuous_fst).prodMk continuous_snd)
      proj_frame := fun p q => (s.pairing.proj_frame (F p) q).trans (hF.proj_map p)
      frame_smul := fun g p q => (congrArg (fun r => s.pairing.frame r (g • q))
        (hF.map_smul g p)).trans (s.pairing.frame_smul g (F p) q)
      frame_act_left := fun p q u => hF.map_act p u ▸ s.pairing.frame_act_left (F p) q u
      frame_act_right := fun p q v => s.pairing.frame_act_right (F p) q v }

variable [T2Space X]

/-- Its isomorphism of twisted groups is that of the given one after the isomorphism. -/
theorem Stabilization.comap_equiv (x : σ.twistedK) :
    (s.comap hF).equiv x = s.equiv ⟨hF.push IsOpenEmbedding.id x.1, hF.push_mem_twistedK _ x.2⟩ := by
  refine Eq.symm ((s.equiv_eq_iff _ _).2 ?_)
  have h := ((s.comap hF).equiv_eq_iff x _).1 rfl
  have h₂ : IsBundleMap s.point s.point id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h₀ : IsBundleMap ρ ρ id id := ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hp := h.push (μ' := s.pairing) hF h₂ h₀ IsOpenEmbedding.id IsOpenEmbedding.id
    IsOpenEmbedding.id rfl rfl (fun _ _ => rfl)
    (Homeomorph.prodUnique X (WithTrivialAction G PUnit.{1})).isHomeomorph fun _ => rfl
  exact (congrArg₂ (fun u w => s.pairing.IsProduct _ u w) (h₂.push_eq_self .id (fun _ => rfl) _)
    (h₀.push_eq_self .id (fun _ => rfl) _)).mp hp

end comap

section equivalence

/-- The isomorphism of a twisting as its own stabilisation is the identity. -/
theorem Stabilization.refl_equiv (x : σ.twistedK) : (Stabilization.refl σ).equiv x = x := by
  let s := Stabilization.refl σ
  have h := (s.equiv_eq_iff x _).1 rfl
  have h' := (s.equiv_eq_iff (s.equiv x) _).1 rfl
  have h₁ := Pairing.isProduct_oneClass (h := isSection_one _)
    (unitPairing (trivialTwisting G (WithTrivialAction G PUnit.{1}) ℂ)) isHomeomorph_fst_punit
    (isSection_one _) (isSection_one _)
  refine s.equiv.injective ((s.equiv_eq_iff x _).2 ?_).symm
  exact Pairing.IsProduct.assoc σ.isAssociated_unitPairing isHomeomorph_fst_punit h h₁ h'

end equivalence

namespace MoritaEquivalence

variable {H₁ H₂ P₁ P₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [Nontrivial H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [Nontrivial H₂] [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}

/-- The inverse of a Morita equivalence. -/
def symm (e : MoritaEquivalence σ τ) : MoritaEquivalence τ σ where
  Fibre := e.Fibre
  Frames := e.Frames
  stable := e.stable
  left := e.right
  pairing := e.left.pairing

/-- Its isomorphism of twisted groups is the inverse one. -/
theorem equiv_symm (e : MoritaEquivalence σ τ) : e.symm.equiv = e.equiv.symm :=
  rfl

variable {H P : Type} {Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {τ : CompactOperatorBundle G X H Q} {ρ : CompactOperatorBundle G X H P} {F : Q → P}
  (hF : IsBundleMap τ ρ id F)

/-- An isomorphism of twistings is a Morita equivalence. -/
def ofIsBundleMap : MoritaEquivalence τ ρ where
  Fibre := H
  Frames := P
  stable := ρ
  left := (Stabilization.refl ρ).comap hF
  pairing := ρ.unitPairing

/-- Its isomorphism of twisted groups is the map of classes. -/
theorem equiv_ofIsBundleMap [T2Space X] (x : τ.twistedK) : (ofIsBundleMap hF).equiv x =
    ⟨hF.push IsOpenEmbedding.id x.1, hF.push_mem_twistedK _ x.2⟩ := by
  refine (AddEquiv.symm_apply_eq (Stabilization.refl ρ).equiv).2 ?_
  rw [Stabilization.refl_equiv]
  exact (Stabilization.comap_equiv _ hF x).trans (Stabilization.refl_equiv ρ _)

end MoritaEquivalence

end KTheory.CompactOperatorBundle
