/-
Locally constant signs on the halves of twisted spaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Counting
import Mathlib.GroupTheory.Index

/-!
# Locally constant signs

A connection on the union of two halves is not determined by its parts on the halves, if the neck is
not connected: one part may be changed by a sign on each component of the neck.  Signs which come
from the halves do not matter.

## Main definitions

* `FurtherProofs.PropertyP.signFunctions M`: the invariant locally constant signs.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_finset_signFunctions`: the number of signs
  on the neck which do not come from the halves.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Topology

noncomputable section

namespace FurtherProofs.PropertyP

/-- Invariant functions with the values `1` and `-1`. -/
def signFunctions (M : Type*) [TopologicalSpace M] [MulAction (Fin 2 → ℤˣ) M] :
    Subgroup (M → ℤˣ) where
  carrier := {γ | Continuous γ ∧ ∀ (g : Fin 2 → ℤˣ) x, γ (g • x) = γ x}
  mul_mem' := fun h h' => ⟨h.1.mul h'.1, fun g x => by simp [h.2 g x, h'.2 g x]⟩
  one_mem' := ⟨continuous_const, fun _ _ => rfl⟩
  inv_mem' := fun h => ⟨h.1.inv, fun g x => by simp [h.2 g x]⟩

/-- There are finitely many signs on a compact manifold. -/
theorem finite_signFunctions (M : Type*) [TopologicalSpace M] [MulAction (Fin 2 → ℤˣ) M]
    [CompactSpace M] [LocallyConnectedSpace M] : Finite (signFunctions M) := by
  have := ConnectedComponents.discreteTopology_iff.2 fun x : M => isOpen_connectedComponent
  have : Finite (ConnectedComponents M) := finite_of_compact_of_discrete
  refine Finite.of_injective
    (fun γ : signFunctions M => γ.2.1.connectedComponentsLift) fun γ γ' h => Subtype.ext ?_
  have h1 := congrArg (· ∘ ((↑) : M → ConnectedComponents M)) h
  simpa only [Continuous.connectedComponentsLift_comp_coe] using h1

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

namespace TwistedHalf

variable (L : TwistedHalf f A c)

theorem mem_neck_source {t : ℝ} (ht : 0 < t) (y : N) : (t, y) ∈ L.neck.source := by
  rw [L.isProductEnd.source_eq]
  exact ⟨ht, trivial⟩

include L in
/-- The slice of a neck is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace N := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 4)) L.toPiece
  refine locallyConnectedSpace_iff_subsets_isOpen_isConnected.2 fun y U hU => ?_
  set W := L.neck.target ∩ L.neck.symm ⁻¹' (univ ×ˢ interior U)
  have hW : IsOpen W := L.neck.isOpen_inter_preimage_symm (isOpen_univ.prod isOpen_interior)
  have hy := L.mem_neck_source one_pos y
  have hyW : L.neck (1, y) ∈ W := ⟨L.neck.map_source hy, by
    rw [mem_preimage, L.neck.left_inv hy]
    exact ⟨trivial, mem_interior_iff_mem_nhds.2 hU⟩⟩
  have hC : connectedComponentIn W (L.neck (1, y)) ⊆ W := connectedComponentIn_subset _ _
  refine ⟨(fun x => (L.neck.symm x).2) '' connectedComponentIn W (L.neck (1, y)), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact interior_subset (hC hx).2.2
  · have h := isOpenMap_snd _ (L.neck.symm.isOpen_image_of_subset_source hW.connectedComponentIn
      (hC.trans inter_subset_left))
    rwa [image_image] at h
  · exact ⟨_, mem_connectedComponentIn hyW, congrArg Prod.snd (L.neck.left_inv hy)⟩
  · exact (isConnected_connectedComponentIn_iff.2 hyW).image _ (continuous_snd.comp_continuousOn
      (L.neck.symm.continuousOn.mono (hC.trans inter_subset_left)))

/-- Signs on a half do not depend on the time of the neck. -/
theorem apply_neck_eq {α : L.toPiece → ℤˣ} (hα : Continuous α) {t : ℝ} (ht : 0 < t) (y : N) :
    α (L.neck (t, y)) = α (L.neck (1, y)) := by
  have h : ContinuousOn (fun t : ℝ => α (L.neck (t, y))) (Ioi 0) := hα.comp_continuousOn
    (L.neck.continuousOn.comp (Continuous.prodMk_left y).continuousOn fun t ht =>
      L.mem_neck_source ht y)
  exact isPreconnected_Ioi.constant h ht (mem_Ioi.2 one_pos)

/-- The signs on the slice of the neck given by signs on a half. -/
def neckSign : signFunctions L.toPiece →* signFunctions N where
  toFun α := ⟨fun y => α.1 (L.neck (1, y)),
    α.2.1.comp (L.neck.continuousOn.comp_continuous (Continuous.prodMk_right 1) fun y =>
      L.mem_neck_source one_pos y), fun g y =>
        (congrArg α.1 (L.isProductEnd.smul g 1 y one_pos)).trans (α.2.2 g _)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable {L} {R : TwistedHalf f' A' c} {X : TwistedSpace}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ}

/-- Signs on both halves which agree on the neck are constant. -/
theorem IsUnion.exists_forall_eq (h : TwistedHalf.IsUnion L R X i k T) (hX : X.IsConnected)
    [Nonempty N] {α : signFunctions L.toPiece} {β : signFunctions R.toPiece}
    (hαβ : L.neckSign α = R.neckSign β) : ∃ ε : ℤˣ, (∀ x, α.1 x = ε) ∧ ∀ x, β.1 x = ε := by
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hT := h.one_le
  have hβ : ∀ t y, 0 < t → β.1 (R.neck (t, y)) = α.1 (L.neck (1, y)) := fun t y ht =>
    (R.apply_neck_eq β.2.1 ht y).trans (congrFun (congrArg Subtype.val hαβ) y).symm
  have hα : ∀ t y, 0 < t → α.1 (L.neck (t, y)) = α.1 (L.neck (1, y)) := fun t y ht =>
    L.apply_neck_eq α.2.1 ht y
  have hiS : ∀ x, x ∈ i.source ↔ L.neckTime x < 2 * T := fun x => by
    rw [hσ.left.source_eq]
    rfl
  have hkS : ∀ x, x ∈ k.source ↔ R.neckTime x < 2 * T := fun x => by
    rw [hσ.right.source_eq]
    rfl
  set ξ : X → ℤˣ := neckGlue i k σ α.1 β.1
  have hξL : ∀ x ∈ i.source, ξ (i x) = α.1 x := fun x hx =>
    neckGlue_left (X := X.toPiece) hσ h.apply_neck hα hβ hx
  have hξR : ∀ x ∈ k.source, ξ (k x) = β.1 x := fun x hx =>
    neckGlue_right (X := X.toPiece) hσ h.apply_neck hα hβ hx
  have hcover : ∀ z, z ∈ i.target ∨ z ∈ k.target := fun z => by
    rw [hσ.left.target_eq, hσ.right.target_eq]
    rcases le_total (σ z) 0 with hz | hz
    · exact .inl (show σ z < T by linarith)
    · exact .inr (show -σ z < T by linarith)
  have hξ : Continuous ξ := continuous_iff_continuousAt.2 fun z => by
    rcases hcover z with hz | hz
    · refine (α.2.1.continuousAt.comp (i.continuousAt_symm hz)).congr ?_
      filter_upwards [i.open_target.mem_nhds hz] with w hw
      exact (hξL _ (i.map_target hw)).symm.trans (congrArg ξ (i.right_inv hw))
    · refine (β.2.1.continuousAt.comp (k.continuousAt_symm hz)).congr ?_
      filter_upwards [k.open_target.mem_nhds hz] with w hw
      exact (hξR _ (k.map_target hw)).symm.trans (congrArg ξ (k.right_inv hw))
  have hξG : ∀ (g : Fin 2 → ℤˣ) z, ξ (g • z) = ξ z := fun g z => by
    rcases hcover z with hz | hz
    · have h1 := i.map_target hz
      rw [← i.right_inv hz, ← hσ.left.map_smul g _ ((hiS _).1 h1), hξL _ h1, hξL, α.2.2]
      rwa [hiS, L.isNeckTimeFunction.smul, ← hiS]
    · have h1 := k.map_target hz
      rw [← k.right_inv hz, ← hσ.right.map_smul g _ ((hkS _).1 h1), hξR _ h1, hξR, β.2.2]
      rwa [hkS, R.isNeckTimeFunction.smul, ← hkS]
  obtain ⟨y⟩ := ‹Nonempty N›
  have hc : ∀ z, ξ z = ξ (i (L.neck (1, y))) := fun z => by
    have h1 := hX.2 {z | ξ z = ξ (i (L.neck (1, y)))}
      ((isClopen_discrete {ξ (i (L.neck (1, y)))}).preimage hξ)
      (fun g x hx => (hξG g x).trans hx) ⟨_, rfl⟩
    exact h1.ge (mem_univ z)
  have hL : ∀ y, L.neck (1, y) ∈ i.source := fun y => by
    rw [hiS, L.isProductEnd.height _ one_pos]
    linarith
  have hR : ∀ y, R.neck (1, y) ∈ k.source := fun y => by
    rw [hkS, R.isProductEnd.height _ one_pos]
    linarith
  refine ⟨ξ (i (L.neck (1, y))), fun x => ?_, fun x => ?_⟩
  · by_cases hx : x ∈ i.source
    · rw [← hξL x hx, hc]
    · have h1 : 0 < L.neckTime x := by
        rw [hiS, not_lt] at hx
        linarith
      obtain ⟨y', hy'⟩ := L.isProductEnd.isNeckEnd.exists_eq x h1
      rw [← hy', hα _ _ h1, ← hξL _ (hL y'), hc]
  · by_cases hx : x ∈ k.source
    · rw [← hξR x hx, hc]
    · have h1 : 0 < R.neckTime x := by
        rw [hkS, not_lt] at hx
        linarith
      obtain ⟨y', hy'⟩ := R.isProductEnd.isNeckEnd.exists_eq x h1
      rw [← hy', R.apply_neck_eq β.2.1 h1, ← hξR _ (hR y'), hc]

/-- **Signs on the neck.**  Up to signs which come from the halves there are finitely many signs on
the neck, and their number is given by those of all signs. -/
theorem IsUnion.exists_finset_signFunctions [CompactSpace N] [Nonempty N]
    (h : TwistedHalf.IsUnion L R X i k T) (hX : X.IsConnected) :
    Finite (signFunctions N) ∧ Finite (signFunctions L.toPiece) ∧
    Finite (signFunctions R.toPiece) ∧
    ∃ F : Finset (N → ℤˣ), ↑F ⊆ (signFunctions N : Set (N → ℤˣ)) ∧
      (∀ γ ∈ signFunctions N, ∃! γ', γ' ∈ F ∧ ∃ α ∈ signFunctions L.toPiece,
        ∃ β ∈ signFunctions R.toPiece, ∀ y, γ y = α (L.neck (1, y)) * β (R.neck (1, y)) * γ' y) ∧
      F.card * Nat.card (signFunctions L.toPiece) * Nat.card (signFunctions R.toPiece) =
        2 * Nat.card (signFunctions N) := by
  classical
  have := L.locallyConnectedSpace
  have hN : Finite (signFunctions N) := finite_signFunctions N
  obtain ⟨y₀⟩ := ‹Nonempty N›
  have hL : Function.Injective L.neckSign := (injective_iff_map_eq_one _).2 fun α hα => by
    obtain ⟨ε, h1, h2⟩ := h.exists_forall_eq hX (α := α) (β := 1) (hα.trans (map_one _).symm)
    have h3 : ε = 1 := (h2 (R.neck (1, y₀))).symm
    exact Subtype.ext (funext fun x => (h1 x).trans h3)
  have hR : Function.Injective R.neckSign := (injective_iff_map_eq_one _).2 fun β hβ => by
    obtain ⟨ε, h1, h2⟩ := h.exists_forall_eq hX (α := 1) (β := β) ((map_one _).trans hβ.symm)
    have h3 : ε = 1 := (h1 (L.neck (1, y₀))).symm
    exact Subtype.ext (funext fun x => (h2 x).trans h3)
  have hL' := Finite.of_injective _ hL
  have hR' := Finite.of_injective _ hR
  let φ : signFunctions L.toPiece × signFunctions R.toPiece →* signFunctions N :=
    L.neckSign.coprod R.neckSign
  have hker : Nat.card φ.ker = 2 := by
    let ψ : ℤˣ → φ.ker := fun ε => ⟨(⟨fun _ => ε, continuous_const, fun _ _ => rfl⟩,
      ⟨fun _ => ε, continuous_const, fun _ _ => rfl⟩), Subtype.ext (funext fun _ =>
        Int.units_mul_self ε)⟩
    have hψ : Function.Bijective ψ := by
      refine ⟨fun ε ε' h => ?_, fun ⟨⟨α, β⟩, h1⟩ => ?_⟩
      · exact congrFun (congrArg (fun p : φ.ker => p.1.1.1) h) (L.neck (1, y₀))
      · obtain ⟨ε, h2, h3⟩ := h.exists_forall_eq hX (α := α) (β := β⁻¹) (by
          rw [map_inv]
          exact eq_inv_of_mul_eq_one_left h1)
        refine ⟨ε, Subtype.ext (Prod.ext (Subtype.ext (funext fun x => (h2 x).symm))
          (Subtype.ext (funext fun x => ?_)))⟩
        have h4 : (β.1 x)⁻¹ = ε := h3 x
        rw [← h4, Int.units_inv_eq_self]
    rw [← Nat.card_congr (Equiv.ofBijective ψ hψ), Nat.card_eq_fintype_card, Fintype.card_units_int]
  have := Fintype.ofFinite (signFunctions N ⧸ φ.range)
  refine ⟨hN, hL', hR', Finset.univ.image fun q : signFunctions N ⧸ φ.range => (q.out).1,
    ?_, fun γ hγ => ?_, ?_⟩
  · simp only [Finset.coe_image, image_subset_iff]
    exact fun q _ => q.out.2
  · have key : ∀ γ' : signFunctions N, (∃ α ∈ signFunctions L.toPiece,
        ∃ β ∈ signFunctions R.toPiece,
          ∀ y, γ y = α (L.neck (1, y)) * β (R.neck (1, y)) * γ'.1 y) ↔
          (γ' : signFunctions N ⧸ φ.range) = (⟨γ, hγ⟩ : signFunctions N) := fun γ' => by
      rw [QuotientGroup.eq]
      constructor
      · rintro ⟨α, hα, β, hβ, h1⟩
        refine ⟨(⟨α, hα⟩, ⟨β, hβ⟩), Subtype.ext (funext fun y => ?_)⟩
        show α (L.neck (1, y)) * β (R.neck (1, y)) = (γ'.1 y)⁻¹ * γ y
        rw [h1, mul_comm _ (γ'.1 y), inv_mul_cancel_left]
      · rintro ⟨⟨α, β⟩, h1⟩
        refine ⟨α.1, α.2, β.1, β.2, fun y => ?_⟩
        have h2 : α.1 (L.neck (1, y)) * β.1 (R.neck (1, y)) = (γ'.1 y)⁻¹ * γ y :=
          congrFun (congrArg Subtype.val h1) y
        rw [h2, mul_comm, mul_inv_cancel_left]
    refine ⟨_, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ ((⟨γ, hγ⟩ : signFunctions N) :
      signFunctions N ⧸ φ.range)), (key _).2 (QuotientGroup.out_eq' _)⟩, ?_⟩
    rintro _ ⟨h1, h2⟩
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 h1
    rw [← (key q.out).1 h2, QuotientGroup.out_eq']
  · have h1 := φ.range.card_eq_card_quotient_mul_card_subgroup
    have h2 := φ.ker.card_mul_index
    rw [Subgroup.index_ker, hker, Nat.card_prod] at h2
    have h3 : Function.Injective fun q : signFunctions N ⧸ φ.range => (q.out).1 := fun q q' h =>
      Quotient.out_injective (Subtype.ext h)
    rw [Finset.card_image_of_injective _ h3, Finset.card_univ, ← Nat.card_eq_fintype_card,
      mul_assoc, ← h2, h1]
    ring

end TwistedHalf

end FurtherProofs.PropertyP
