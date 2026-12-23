/-
The forms of two crossing surfaces with one edge have the same signature.
-/
import Canon.Lemmas.GordonLitherland.Colouring
import Canon.Lemmas.GordonLitherland.Complement
import Canon.Lemmas.GordonLitherland.Loops.Position
import Canon.Lemmas.GordonLitherland.SignatureOfBlocks
import Canon.Lemmas.GordonLitherland.TransferLinear
import Canon.Lemmas.GordonLitherland.TransferPairing
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The key comparison

Let `F` and `S` be a crossed pair, coloured by `B` and `C`.  Weights on spanning loops of the two
surfaces pair with a closed curve off both by the difference of linking numbers.  The weights
that pair to zero with the curves in `C`, and those that do so with the curves in `B`, are
isotropic for the difference of the two forms; both contain the weights of the edge and of the
circles, and every functional that comes from both colours comes from these.  So the forms have
the same signature.

## Main results

* `Knot.GordonLitherland.IsCrossedPair.isSymm_and_signature_eq`.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Matrix

noncomputable section

namespace Knot.GordonLitherland

variable {n m : ℕ} {L : Link (𝓡 3) E3 n} {c : Link (𝓡 3) E3 m} {F S B C : Set E3}

/-- Rational weights become integral after multiplication by a nonzero integer. -/
private theorem exists_integral_multiple {ν : Type*} [Fintype ν] (u : ν → ℚ) :
    ∃ (D : ℤ) (k : ν → ℤ), D ≠ 0 ∧ ∀ j, (k j : ℚ) = D * u j := by
  classical
  refine ⟨∏ j, ((u j).den : ℤ), fun j => (u j).num * ∏ i ∈ Finset.univ.erase j, ((u i).den : ℤ),
    Finset.prod_ne_zero_iff.2 fun j _ => by exact_mod_cast (u j).den_nz, fun j => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  push_cast
  rw [mul_comm ((u j).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
  ring

section

variable {ι κ : Type} [Fintype ι] [Fintype κ] {a : ι → ℝ → E3} {b : κ → ℝ → E3}

/-- The pairing of weights on two families of loops with a closed curve. -/
private def pairing (a : ι → ℝ → E3) (b : κ → ℝ → E3) (z : ℝ → E3) :
    Module.Dual ℚ (ι ⊕ κ → ℚ) :=
  ∑ i, (curveLinkingNumber (a i) z : ℚ) • LinearMap.proj (Sum.inl i) -
    ∑ k, (curveLinkingNumber (b k) z : ℚ) • LinearMap.proj (Sum.inr k)

/-- The value of the functional of a curve on a vector of coefficients. -/
private theorem pairing_apply (z : ℝ → E3) (u : ι ⊕ κ → ℚ) :
    pairing a b z u = ∑ i, u (.inl i) * curveLinkingNumber (a i) z -
      ∑ k, u (.inr k) * curveLinkingNumber (b k) z := by
  simp [pairing, LinearMap.sum_apply, mul_comm]

/-- The functionals of the closed curves in a set. -/
private def pairingSpan (a : ι → ℝ → E3) (b : κ → ℝ → E3) (A : Set E3) :
    Submodule ℚ (Module.Dual ℚ (ι ⊕ κ → ℚ)) :=
  Submodule.span ℚ (range fun z : {z : ℝ → E3 // IsLoopIn A z} => pairing a b z)

/-- A vector kills the functionals of the curves in a set iff its pairing with each of them
vanishes. -/
private theorem mem_coannihilator {A : Set E3} {u : ι ⊕ κ → ℚ} :
    u ∈ (pairingSpan a b A).dualCoannihilator ↔ ∀ z, IsLoopIn A z → pairing a b z u = 0 := by
  rw [Submodule.mem_dualCoannihilator]
  refine ⟨fun hu z hz => hu _ (Submodule.subset_span ⟨⟨z, hz⟩, rfl⟩), fun hu φ hφ => ?_⟩
  induction hφ using Submodule.span_induction with
  | mem φ hφ => obtain ⟨⟨z, hz⟩, rfl⟩ := hφ; exact hu z hz
  | zero => rfl
  | add φ φ' _ _ e e' => simp [e, e']
  | smul r φ _ e => simp [e]

/-- A functional in the span is a finite combination. -/
private theorem exists_combination {A : Set E3} {f : Module.Dual ℚ (ι ⊕ κ → ℚ)}
    (hf : f ∈ pairingSpan a b A) :
    ∃ (α : Type) (_ : Fintype α) (z : α → ℝ → E3) (w : α → ℚ),
      (∀ i, IsLoopIn A (z i)) ∧ ∀ u, f u = ∑ i, w i * pairing a b (z i) u := by
  obtain ⟨w, hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
  refine ⟨w.support, inferInstance, fun i => i.1.1, fun i => w i.1, fun i => i.1.2, fun u => ?_⟩
  rw [← hw, Finsupp.sum, LinearMap.sum_apply, ← Finset.sum_coe_sort]
  rfl

end

/-- **The key comparison.**  The transfer matrices of spanning loops of the two surfaces of a
crossed pair are symmetric and have the same signature. -/
theorem IsCrossedPair.isSymm_and_signature_eq (h : IsCrossedPair L c F S)
    {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {a : ι → ℝ → E3} {b : κ → ℝ → E3}
    (ha : IsLinkingSpanning F a) (hb : IsLinkingSpanning S b) {G : Matrix ι ι ℤ}
    {G₂ : Matrix κ κ ℤ} (hG : IsTransferMatrix F a G) (hG₂ : IsTransferMatrix S b G₂) :
    G.IsSymm ∧ G₂.IsSymm ∧ (G.map (Int.cast : ℤ → ℝ)).signature =
      (G₂.map (Int.cast : ℤ → ℝ)).signature := by
  have hFedge := h.isSurfaceWithEdgeAt_left
  have hSedge := h.swap.isSurfaceWithEdgeAt_left
  have hGs : G.IsSymm := Matrix.IsSymm.ext fun i j =>
    ((h.isTransferLinkingNumber_symm (ha.1 i) (ha.1 j) (hG i j)).unique
      h.isSurfaceAt_left hFedge (ha.1 i).mem (hG j i))
  have hG₂s : G₂.IsSymm := Matrix.IsSymm.ext fun i j =>
    ((h.swap.isTransferLinkingNumber_symm (hb.1 i) (hb.1 j) (hG₂ i j)).unique
      h.isSurfaceAt_right hSedge (hb.1 i).mem (hG₂ j i))
  refine ⟨hGs, hG₂s, ?_⟩
  obtain ⟨B, C, hc⟩ := h.exists_isColouring
  have hc' : IsColouring F S C B := ⟨hc.isOpen_right, hc.isOpen_left, hc.disjoint.symm,
    by rw [union_comm]; exact hc.union_eq, fun p hp => (hc.flip_left p hp).symm,
    fun p hp => (hc.flip_right p hp).symm⟩
  -- the edge and the circles as loops of both surfaces
  set d : Fin m ⊕ Fin n → ℝ → E3 := commonCurve L c with hd
  have hdloop : ∀ j, IsLoopIn F (d j) ∧ IsLoopIn S (d j) := h.isLoopIn_commonCurve
  choose p hp using fun j => ha.2 (d j) (hdloop j).1
  choose q hq using fun j => hb.2 (d j) (hdloop j).2
  set w : Fin m ⊕ Fin n → ι ⊕ κ → ℚ := fun j => Sum.elim (p j) (q j) with hw
  have hoff : ∀ {A : Set E3}, A ⊆ (F ∪ S)ᶜ → ∀ {z}, IsLoopIn A z →
      IsLoopIn Fᶜ z ∧ IsLoopIn Sᶜ z := fun hA z hz =>
    ⟨⟨hz.contDiff, hz.periodic, fun t ht => hA (hz.mem t) (.inl ht)⟩,
      ⟨hz.contDiff, hz.periodic, fun t ht => hA (hz.mem t) (.inr ht)⟩⟩
  have hBsub : B ⊆ (F ∪ S)ᶜ := hc.union_eq ▸ subset_union_left
  have hCsub : C ⊆ (F ∪ S)ᶜ := hc.union_eq ▸ subset_union_right
  set P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℚ :=
    fromBlocks (G.map (Int.cast : ℤ → ℚ)) 0 0 (-G₂.map (Int.cast : ℤ → ℚ)) with hP
  have hval : ∀ u v : ι ⊕ κ → ℚ, u ⬝ᵥ P *ᵥ v =
      ∑ i, ∑ j, u (.inl i) * v (.inl j) * G i j - ∑ i, ∑ j, u (.inr i) * v (.inr j) * G₂ i j := by
    intro u v
    simp [hP, dotProduct, mulVec, Fintype.sum_sum_type, Finset.mul_sum, mul_comm, mul_left_comm,
      sub_eq_add_neg]
  -- the weights of the edge and the circles lie in both subspaces
  have hN : ∀ {A : Set E3}, A ⊆ (F ∪ S)ᶜ →
      Submodule.span ℚ (range w) ≤ (pairingSpan a b A).dualCoannihilator := by
    intro A hA
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine mem_coannihilator.2 fun z hz => ?_
    rw [pairing_apply]
    simp only [hw, Sum.elim_inl, Sum.elim_inr, ← hp j z (hoff hA hz).1, ← hq j z (hoff hA hz).2,
      sub_self]
  -- isotropy
  have hiso : ∀ {B' C' : Set E3}, IsColouring F S B' C' →
      ∀ u ∈ (pairingSpan a b C').dualCoannihilator,
      ∀ v ∈ (pairingSpan a b C').dualCoannihilator, u ⬝ᵥ P *ᵥ v = 0 := by
    intro B' C' hc'' u hu v hv
    obtain ⟨D, k, hD, hk⟩ := exists_integral_multiple u
    obtain ⟨D', k', hD', hk'⟩ := exists_integral_multiple v
    have hzero : ∀ {D : ℤ} {k : ι ⊕ κ → ℤ} {u : ι ⊕ κ → ℚ}, (∀ j, (k j : ℚ) = D * u j) →
        u ∈ (pairingSpan a b C').dualCoannihilator → ∀ z, IsLoopIn C' z →
        ∑ i, k (.inl i) * curveLinkingNumber (a i) z -
          ∑ l, k (.inr l) * curveLinkingNumber (b l) z = 0 := by
      intro D k u hk hu z hz
      have h1 := mem_coannihilator.1 hu z hz
      rw [pairing_apply] at h1
      have h2 : (D : ℚ) * (∑ i, u (.inl i) * curveLinkingNumber (a i) z -
          ∑ l, u (.inr l) * curveLinkingNumber (b l) z) = 0 := by rw [h1, mul_zero]
      simp only [mul_sub, Finset.mul_sum, ← mul_assoc, ← hk] at h2
      exact_mod_cast h2
    have hkey := h.transfer_sum_eq_zero hc'' ha.1 hb.1 (p := fun i => k (.inl i))
      (p' := fun i => k' (.inl i)) (q := fun i => k (.inr i)) (q' := fun i => k' (.inr i))
      (hzero hk hu) (hzero hk' hv) hG hG₂
    have hkey' := congrArg (Int.cast : ℤ → ℚ) hkey
    push_cast at hkey'
    simp only [hk, hk'] at hkey'
    rw [hval]
    have hDD : ((D : ℚ) * D') ≠ 0 := by simp [hD, hD']
    refine (mul_eq_zero.1 ?_).resolve_left hDD
    rw [← hkey', mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> rw [Finset.mul_sum] <;>
      exact Finset.sum_congr rfl fun j _ => by ring
  refine signature_eq_of_isotropic_sup hGs hG₂s hP (Submodule.span ℚ (range w))
    (pairingSpan a b C).dualCoannihilator (pairingSpan a b B).dualCoannihilator
    (hN hCsub) (hN hBsub) (hiso hc) (hiso hc') fun u hu => ?_
  -- the orthogonal complement
  by_contra hnot
  obtain ⟨f, hfu, hfR⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hkill : ∀ v ∈ (pairingSpan a b C).dualCoannihilator ⊔
      (pairingSpan a b B).dualCoannihilator, f v = 0 := fun v hv =>
    (Submodule.eq_bot_iff _).1 hfR _ (Submodule.mem_map_of_mem hv)
  have hfspan : ∀ A : Set E3, (∀ v ∈ (pairingSpan a b A).dualCoannihilator, f v = 0) →
      f ∈ pairingSpan a b A := fun A hA => by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := pairingSpan a b A)]
    exact (Submodule.mem_dualAnnihilator f).2 hA
  obtain ⟨α, _, zB, wB, hzB, hfB⟩ := exists_combination
    (hfspan B fun v hv => hkill v (Submodule.mem_sup_right hv))
  obtain ⟨β, _, zC, wC, hzC, hfC⟩ := exists_combination
    (hfspan C fun v hv => hkill v (Submodule.mem_sup_left hv))
  classical
  have hFw : ∀ i, ∑ l, wB l * (curveLinkingNumber (a i) (zB l) : ℚ) =
      ∑ l, wC l * (curveLinkingNumber (a i) (zC l) : ℚ) := fun i => by
    have e := (hfB (Pi.single (.inl i) 1)).symm.trans (hfC (Pi.single (.inl i) 1))
    simpa [pairing_apply, Pi.single_apply] using e
  have hSw : ∀ k, ∑ l, wB l * (curveLinkingNumber (b k) (zB l) : ℚ) =
      ∑ l, wC l * (curveLinkingNumber (b k) (zC l) : ℚ) := fun k => by
    have e := (hfB (Pi.single (.inr k) 1)).symm.trans (hfC (Pi.single (.inr k) 1))
    simpa [pairing_apply, Pi.single_apply] using e
  obtain ⟨r, hrF, hrS⟩ := h.exists_rat_sum_transfer_eq hc hzB hzC wB wC
    (fun x hx => by
      obtain ⟨e, he⟩ := ha.2 x hx
      simp only [fun l => he _ (hoff hBsub (hzB l)).1, fun l => he _ (hoff hCsub (hzC l)).1,
        Finset.mul_sum, ← mul_assoc, mul_comm _ (e _)]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      simp only [mul_assoc, ← Finset.mul_sum, hFw])
    (fun x hx => by
      obtain ⟨e, he⟩ := hb.2 x hx
      simp only [fun l => he _ (hoff hBsub (hzB l)).2, fun l => he _ (hoff hCsub (hzC l)).2,
        Finset.mul_sum, ← mul_assoc, mul_comm _ (e _)]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      simp only [mul_assoc, ← Finset.mul_sum, hSw])
  choose TF hTF using fun x y => exists_isTransferLinkingNumber h.isCompact_left
    h.isSurfaceAt_left hFedge (ha.1 x).contDiff (ha.1 x).periodic (ha.1 x).mem
    (hdloop y).1.contDiff (hdloop y).1.periodic (hdloop y).1.mem
  choose TS hTS using fun x y => exists_isTransferLinkingNumber h.isCompact_right
    h.isSurfaceAt_right hSedge (hb.1 x).contDiff (hb.1 x).periodic (hb.1 x).mem
    (hdloop y).2.contDiff (hdloop y).2.periodic (hdloop y).2.mem
  have hlinF : ∀ j i, (TF i j : ℚ) = ∑ l, p j l * (G l i : ℚ) := fun j i =>
    transferLinkingNumber_eq_sum h.isCompact_left h.isSurfaceAt_left hFedge (ha.1 i) (hp j)
      (h.isTransferLinkingNumber_symm (ha.1 i) (hdloop j).1 (hTF i j)) fun l => hG l i
  have hlinS : ∀ j i, (TS i j : ℚ) = ∑ l, q j l * (G₂ l i : ℚ) := fun j i =>
    transferLinkingNumber_eq_sum h.isCompact_right h.isSurfaceAt_right hSedge (hb.1 i) (hq j)
      (h.swap.isTransferLinkingNumber_symm (hb.1 i) (hdloop j).2 (hTS i j)) fun l => hG₂ l i
  refine hfu ?_
  have hu0 : ∀ j, ∑ i, u (.inl i) * (TF i j : ℚ) - ∑ i, u (.inr i) * (TS i j : ℚ) = 0 := fun j => by
    have e := hu (w j) (Submodule.subset_span ⟨j, rfl⟩)
    rw [hval, Finset.sum_comm] at e
    conv at e => lhs; arg 2; rw [Finset.sum_comm]
    simp only [hlinF, hlinS, Finset.mul_sum]
    rw [← e]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_ <;>
      simp only [hw, Sum.elim_inl, Sum.elim_inr] <;> ring
  rw [hfB u]
  calc ∑ l, wB l * pairing a b (zB l) u
      = ∑ i, u (.inl i) * ∑ l, wB l * (curveLinkingNumber (a i) (zB l) : ℚ) -
          ∑ k, u (.inr k) * ∑ l, wB l * (curveLinkingNumber (b k) (zB l) : ℚ) := by
        simp only [pairing_apply, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
        congr 1 <;> rw [Finset.sum_comm] <;>
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ i, u (.inl i) * ∑ j, r j * (TF i j : ℚ) -
          ∑ k, u (.inr k) * ∑ j, r j * (TS k j : ℚ) := by
        simp only [fun i => hrF _ _ (ha.1 i) (hTF i), fun k => hrS _ _ (hb.1 k) (hTS k)]
    _ = ∑ j, r j * (∑ i, u (.inl i) * (TF i j : ℚ) - ∑ k, u (.inr k) * (TS k j : ℚ)) := by
        simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
        congr 1 <;> rw [Finset.sum_comm] <;>
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    _ = 0 := by simp only [hu0, mul_zero, Finset.sum_const_zero]

end Knot.GordonLitherland
