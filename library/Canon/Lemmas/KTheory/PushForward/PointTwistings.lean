/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Exchange
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.FramesProduct

/-!
# Twistings of points with an invariant frame

## Main results

* `KTheory.CompactOperatorBundle.exists_isBundleMap_of_smul_eq`: twistings of points with invariant
  frames are isomorphic.
* `KTheory.CompactOperatorBundle.exists_commonMultiple`: common multiples of twistings of the point.
-/

open Set Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G Y Y' K P P' : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace Y] [Subsingleton Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Y'] [Subsingleton Y'] [MulAction G Y'] [ContinuousSMul G Y']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']

/-- **Twistings of points with an invariant frame** are isomorphic. -/
theorem exists_isBundleMap_of_smul_eq (σ : CompactOperatorBundle G Y K P)
    (σ' : CompactOperatorBundle G Y' K P') {q : P} (hq : ∀ g : G, g • q = q) {q' : P'}
    (hq' : ∀ g : G, g • q' = q') (j : Y → Y') :
    ∃ F : P → P', IsBundleMap σ σ' j F ∧ F q = q' := by
  have hu : ∀ p, ∃ u, σ.act q u = p := fun p => σ.exists_act_eq q p (Subsingleton.elim _ _)
  choose u hu using hu
  have hF : ∀ w, σ'.act q' (u (σ.act q w)) = σ'.act q' w := fun w => by
    obtain ⟨e, he⟩ := σ.exists_phase_of_act_eq (hu (σ.act q w))
    rw [he, σ'.act_phase_mul]
  refine ⟨fun p => σ'.act q' (u p), ⟨continuous_iff_continuousAt.2 fun p₀ => ?_,
    fun p => Subsingleton.elim _ _, fun p v => ?_, fun g p => ?_⟩, ?_⟩
  · obtain ⟨O, hO, hpO, -, w, hw, hw'⟩ := σ.exists_act_lift_near (f := id) (g := fun _ => q)
      isOpen_univ continuous_id.continuousOn continuousOn_const
      (fun _ _ => Subsingleton.elim _ _) (mem_univ p₀)
    refine ((σ'.continuousOn_act_of_strong hw (continuousOn_const (c := q'))).congr fun p hp => ?_
      ).continuousAt (hO.mem_nhds hpO)
    exact (congrArg (fun p => σ'.act q' (u p)) (hw' p hp)).symm.trans (hF _)
  · rw [← hu p, σ.act_mul, hF, hF, σ'.act_mul]
  · rw [← hu p, σ.smul_act, hq, hF, σ'.smul_act, hq']
  · have h := hF 1
    rwa [σ.act_one, σ'.act_one] at h

section products

variable {G K₁ K Q₁ Q₂ Q₃ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁] [Nontrivial K₁]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace Q₁] [MulAction G Q₁] [TopologicalSpace Q₂] [MulAction G Q₂]
  [TopologicalSpace Q₃] [MulAction G Q₃]

/-- **Common multiples of twistings of the point**: a twisting `E` has a multiple `W` that is also
one of two twistings with invariant frames, with one factor. -/
theorem exists_commonMultiple (E : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K₁ Q₁)
    (A : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₂)
    (B : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₃)
    {a : Q₂} (ha : ∀ g : G, g • a = a) {b : Q₃} (hb : ∀ g : G, g • b = b)
    {T : K₁ →ₗ[ℂ] K →ₗ[ℂ] K}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (range fun q : K₁ × K => T q.1 q.2)).topologicalClosure = ⊤)
    {T' : K →ₗ[ℂ] K →ₗ[ℂ] K}
    (hT' : ∀ v v' w w', inner ℂ (T' v w) (T' v' w') = inner ℂ v v' * inner ℂ w w')
    (hd' : (Submodule.span ℂ (range fun q : K × K => T' q.1 q.2)).topologicalClosure = ⊤)
    {e : equivariantK0 E.action} (he : E.IsSplitRepresentationClass
      (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) e)
    {c : equivariantK0 A.action} (hc : A.IsSplitRepresentationClass
      (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c)
    {c' : equivariantK0 B.action}
    (hc' : B.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c') :
    ∃ (R : Type) (_ : TopologicalSpace R) (_ : MulAction G R)
      (ρ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K R) (r : equivariantK0 ρ.action)
      (S : Type) (_ : TopologicalSpace S) (_ : MulAction G S)
      (σ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K S) (s : equivariantK0 σ.action)
      (V : Type) (_ : TopologicalSpace V) (_ : MulAction G V)
      (W : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K V) (w : equivariantK0 W.action)
      (κ : Pairing E ρ W EquivariantMap.fst) (α : Pairing A σ W EquivariantMap.fst)
      (β : Pairing B σ W EquivariantMap.fst),
      ρ.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) r ∧
      σ.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) s ∧
      κ.IsProduct e r w ∧ α.IsProduct c s w ∧ β.IsProduct c' s w := by
  have hp : IsHomeomorph (EquivariantMap.fst : EquivariantMap G
      (WithTrivialAction G PUnit.{1} × WithTrivialAction G PUnit.{1}) _).1 :=
    (Homeomorph.prodUnique _ _).isHomeomorph
  obtain ⟨S, _, _, σ, ⟨μ⟩⟩ := exists_pairing_of_tensor E A hT hd EquivariantMap.fst hp
  obtain ⟨V, _, _, W, ⟨α⟩⟩ := exists_pairing_of_tensor A σ hT' hd' EquivariantMap.fst hp
  obtain ⟨R, _, _, ρ, ⟨μ'⟩⟩ := exists_pairing_of_tensor A A hT' hd' EquivariantMap.fst hp
  obtain ⟨κ, -⟩ := Pairing.exists_isAssociated μ
    (α.exchange (f' := EquivariantMap.fst) fun _ _ => Subsingleton.elim _ _) μ'
    (g' := EquivariantMap.fst) hp fun _ _ _ => rfl
  obtain ⟨F, hF, -⟩ := exists_isBundleMap_of_smul_eq B A hb ha id
  obtain ⟨s, -, hs⟩ := μ.exists_isProduct_one hp he hc
  obtain ⟨r, -, hr⟩ := μ'.exists_isProduct_one hp hc hc
  obtain ⟨w, hw, hw₁⟩ := α.exists_isProduct_one hp hc hs
  obtain ⟨w', hw', hw₂⟩ := κ.exists_isProduct_one hp he hr
  obtain ⟨w'', hw'', hw₃⟩ := (α.mapSource hF (σ.isBundleMap_id) (f' := EquivariantMap.fst)
    fun _ => rfl).exists_isProduct_one hp hc' hs
  have hu := W.existsUnique_isSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ)
    continuous_const
  obtain rfl := hu.unique hw₂ hw₁
  obtain rfl := hu.unique hw₃ hw₁
  exact ⟨R, _, _, ρ, r, S, _, _, σ, s, V, _, _, W, _, κ, α, _, hr, hs, hw', hw, hw''⟩

end products

end KTheory.CompactOperatorBundle
