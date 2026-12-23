/-
Existence of the data for the number of solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Surfaces
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Thin

/-!
# Existence of the data for the number

For each list of places there are insertions at them in general position, if there is a connection
for which the index is twice the number of places.

## Main results

* `FurtherProofs.PropertyP.exists_isAt`: insertions at given places.
* `FurtherProofs.PropertyP.exists_isCountData_off`: data for the number which do not meet a given
  compact set.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace} {l : List (Place X.toPiece)}

/-- The covering of a connected space is free. -/
theorem TwistedSpace.IsConnected.isFreePart (hX : X.IsConnected) : IsFreePart X 0 univ :=
  ⟨isOpen_univ, hX.preconnectedSpace_carrier.isPreconnected_univ, fun _ _ _ => mem_univ _,
    disjoint_empty _, 0, subset_univ _⟩

/-- **Insertions at given places** in general position.  The regions lie in a given free part, and
the perturbation consists of small terms on an end after a late time. -/
theorem exists_isAt (hX : X.IsConnected) (hl : IsSeparated l)
    {Q : Perturbation (I := 𝓡 4) X.frame pairTwist} {W : Set X} (hW : IsFreePart X Q W)
    {N : Fin l.length → Set X} (hN : ∀ i, IsOpen (N i))
    (hGN : ∀ i (g : Fin 2 → ℤˣ), ∀ x ∈ N i, g • x ∈ N i)
    (hlN : ∀ i, (l.get i).zeros ⊆ N i ∩ W) (k : Fin X.card) (T₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : ℝ) (κ : Type) (_ : Fintype κ) (P : Perturbation (I := 𝓡 4) X.frame pairTwist)
      (C : Insertions X.frame (Fin 2 → ℤˣ) (Fin l.length) κ ℂ) (K : Fin l.length → Set X), T₀ < T ∧
        C.IsThin P k K (fun i => (l.get i).toFun) ε T ∧ C.IsAt l ∧
          ∀ i, C.domain i ⊆ N i ∧ C.region i ⊆ W ∩ {x | X.time x < T} := by
  obtain ⟨E₀, hE₀⟩ := exists_isThin hX l.length
  have hGo : ∀ i, IsOpen (N i ∩ W ∩ (l.get i).region) := fun i =>
    ((hN i).inter hW.isOpen).inter (l.get i).isOpen_region
  have hGg : ∀ i (g : Fin 2 → ℤˣ), ∀ x ∈ N i ∩ W ∩ (l.get i).region,
      g • x ∈ N i ∩ W ∩ (l.get i).region := fun i g x hx =>
    ⟨⟨hGN i g x hx.1.1, hW.smul_mem g hx.1.2⟩, (l.get i).smul_mem g hx.2⟩
  have hlG : ∀ i, (l.get i).zeros ⊆ N i ∩ W ∩ (l.get i).region := fun i x hx => ⟨hlN i hx, hx.1⟩
  obtain ⟨U, hU, hUd⟩ := hl.exists_nhds hGo hGg hlG
  have hUG : ∀ i, U i ⊆ N i ∩ W ∩ (l.get i).region := fun i => subset_closure.trans (hU i).2.2.2.2
  obtain ⟨-, R, T, hT, -, hR, -⟩ := hW.exists_isTubeSystem hX (L := fun i => (l.get i).zeros)
    (D := fun i => N i ∩ W ∩ (l.get i).region) (L' := fun i => (l.get i).zeros) (U := U)
    (fun i => (l.get i).isCompact) hlG hGo (fun i x hx => hx.1.2) hGg
    (fun i => (l.get i).isCompact) (fun i => (hU i).2.1) (fun i => (hU i).1) hUG
    (fun i => (hU i).2.2.1) E₀ T₀
  obtain ⟨κ, _, C, P, hCR, hCD, hC⟩ := hE₀ (Fintype.card_fin _) hR le_rfl hUd hGo
    (K := fun i => closure (U i)) (D := fun i => U i ∩ R i) (p := fun i => (l.get i).toFun)
    (fun i => (l.get i).contMDiffOn.mono inter_subset_right)
    (fun i g x hx => (l.get i).apply_smul g hx.2) (fun i => (hU i).2.2.2.1)
    (fun i => (hU i).2.2.2.2) (fun i => (hU i).1.inter (hR.isOpen i))
    (fun i g x hx => ⟨(hU i).2.2.1 g x hx.1, hR.smul_mem i g hx.2⟩)
    (fun i x hx => ⟨subset_closure hx.1, hx.2⟩)
    (fun i x hx hx0 => ⟨(hU i).2.1 ⟨((hU i).2.2.2.2 hx).2, hx0⟩,
      hR.subset i ⟨((hU i).2.2.2.2 hx).2, hx0⟩⟩) k (T + 1) ε hε
  have hD : ∀ i, C.domain i = U i ∩ R i := congrFun hCD
  have hCR' : ∀ i, C.region i = R i := congrFun hCR
  refine ⟨T + 1, κ, inferInstance, P, C, _, hT.trans_lt (lt_add_one T), hC,
    { smul_mem_region := fun i g x hx => ?_
      smul_mem_domain := fun i g x hx => ?_
      domain_subset := fun i => ?_
      zeros_subset := fun i => ?_
      apply_smul := hC.apply_smul
      isCompact := hC.isCompact
      disjoint_domain := fun {i j} hij => ?_
      disjoint_region := fun {i j} hij => ?_ }, fun i => ⟨?_, ?_⟩⟩
  · rw [hCR' i] at hx ⊢
    exact hR.smul_mem i g hx
  · rw [hD i] at hx ⊢
    exact ⟨(hU i).2.2.1 g x hx.1, hR.smul_mem i g hx.2⟩
  · rw [hD i]
    exact fun x hx => (hUG i hx.1).2
  · rw [hD i]
    exact subset_inter (hU i).2.1 (hR.subset i)
  · rw [hD i, hD j]
    exact (hUd hij).mono inter_subset_left inter_subset_left
  · have h1 : ∀ i, R i \ (U i ∩ R i) ⊆ R i \ U i := fun i x hx =>
      ⟨hx.1, fun h => hx.2 ⟨h, hx.1⟩⟩
    rw [hD i, hD j, hCR' i, hCR' j]
    exact (hR.disjoint hij).mono (h1 i) (h1 j)
  · rw [hD i]
    exact fun x hx => (hUG i hx.1).1.1
  · rw [hCR' i]
    exact fun x hx => ⟨hR.closure_subset i (subset_closure hx), (hR.lt i hx).trans (lt_add_one T)⟩

namespace Insertions.IsThin

variable {κ : Type} [Fintype κ] {P : Perturbation (I := 𝓡 4) X.frame pairTwist}
  {C : Insertions X.frame (Fin 2 → ℤˣ) (Fin l.length) κ ℂ} {A₀ : Fin 4 → X → ℍ[ℝ]}
  {K : Fin l.length → Set X} {p : Fin l.length → X → ℂ} {k : Fin X.card} {T ε : ℝ}
  (h : C.IsThin P k K p ε T) (hT : 0 < T) (hCT : ∀ i, C.region i ⊆ {x | X.time x < T})
  (hX : X.IsConnected)
include h hT hCT hX

theorem exists_isFreePart : ∃ W, IsFreePart X P W ∧ ∀ i, C.domain i ⊆ W := by
  obtain ⟨W, -, hW, hfree⟩ := hX.isFreePart.exists_of_isExtended h.isExtended le_rfl
    (subset_univ _) hT
  exact ⟨W, hfree P fun x hx => .inr ⟨hx, id⟩, fun i x hx =>
    hW x (mem_univ x) (hCT i (h.isAdmissible.domain_subset i hx))⟩

/-- Thin insertions are data for the number. -/
theorem isCountData (hC : C.IsAt l) (hA₀ : IsTrivialFarOut X A₀)
    (hind : ∃ D, IsLinearization X.isLocalFrameOn
      (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A₀ D ∧ D.toLinearMap.index = 2 * l.length) :
    IsCountData X l P C A₀ where
  hasCompactDomain := h.hasCompactDomain
  exists_isSlicedBy := h.exists_isSlicedBy hT
  isAdmissible := h.isAdmissible
  isAt := hC
  exists_isFreePart := h.exists_isFreePart hT hCT hX
  isInGeneralPosition := h.isInGeneralPosition
  isTrivialFarOut := hA₀
  exists_index_eq := hind

end Insertions.IsThin

/-- **Data off a compact set** which does not separate. -/
theorem exists_isCountData_off (hX : X.IsConnected) (hl : IsSeparated l) {K : Set X}
    (hK : IsCompact K) (hGK : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ K, g • x ∈ K) (hKc : IsPreconnected Kᶜ)
    (hlK : ∀ i, Disjoint (l.get i).zeros K) {A₀ : Fin 4 → X → ℍ[ℝ]} (hA₀ : IsTrivialFarOut X A₀)
    (hind : ∃ D, IsLinearization X.isLocalFrameOn
      (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A₀ D ∧ D.toLinearMap.index = 2 * l.length)
    (T : ℝ) : ∃ (κ : Type) (_ : Fintype κ) (P : Perturbation (I := 𝓡 4) X.frame pairTwist)
      (C : Insertions X.frame (Fin 2 → ℤˣ) (Fin l.length) κ ℂ), IsCountData X l P C A₀ ∧
        Disjoint P.support K ∧ (∀ i, Disjoint (C.region i) K) ∧
        (∃ (r a b : ℝ) (hr : 0 ≤ r) (ha : r < a), T ≤ r ∧ P.IsSlicedBy
          ((default : Slicing (Fin 2 → ℤˣ) X.isLocalFrameOn X.time r).withEnds
            X.isEndSystem.toIsTorusTime hr ha b)) ∧
          ∀ i k, (C.path i k).RunsIn (C.region i) := by
  obtain ⟨S, hS⟩ := (hK.image X.isEndSystem.contMDiff.continuous).bddAbove
  have hKS : ∀ x ∈ K, X.time x ≤ S := fun x hx => hS ⟨x, hx, rfl⟩
  have hGK' : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ Kᶜ, g • x ∈ Kᶜ := fun g x hx h => hx (by
    have h1 := hGK g⁻¹ _ h
    rwa [inv_smul_smul] at h1)
  have hW : IsFreePart X 0 Kᶜ := ⟨hK.isClosed.isOpen_compl, hKc, fun g x => hGK' g x,
    disjoint_empty _, S, fun x hx h => (hKS x h).not_gt hx⟩
  obtain ⟨T₁, κ, _, P, C, N, hT₁, hC, hat, h⟩ := exists_isAt hX hl hW (N := fun _ => univ)
    (fun i => isOpen_univ) (fun i g x _ => mem_univ _)
    (fun i x hx => ⟨mem_univ x, disjoint_left.1 (hlK i) hx⟩) ⟨0, hX.1⟩ (max (max T 0) S) one_pos
  have h0 : max T 0 < T₁ := (le_max_left _ _).trans_lt hT₁
  have h1 : 0 < T₁ := (le_max_right T 0).trans_lt h0
  obtain ⟨b, hb⟩ :=
    hC.isExtended.exists_forall_isSlicedBy (S := default) (le_max_right T 0) h0 .zero
  refine ⟨κ, inferInstance, P, C, hC.isCountData h1 (fun i x hx => ((h i).2 hx).2) hX hat hA₀ hind,
    disjoint_left.2 fun x hx hx' => ?_, fun i => disjoint_left.2 fun x hx => ((h i).2 hx).1,
    ⟨_, _, b, le_max_right T 0, h0, le_max_left _ _, hb b le_rfl⟩, hC.runsIn⟩
  exact (((hC.isExtended.mem_or_le_time h1 hx).resolve_left id).trans (hKS x hx')).not_gt
    ((le_max_right _ _).trans_lt hT₁)

end FurtherProofs.PropertyP
