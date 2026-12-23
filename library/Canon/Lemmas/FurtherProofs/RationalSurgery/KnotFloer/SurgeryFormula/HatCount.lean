/-
A twisted cone has no more hat classes than the surgery has generators.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.WeightedNaturality
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.CyclicLevels

/-!
# Counting hat classes of twisted cones

A cycle of a copy that no cycle of the middle complex reaches on homology gives a class of the
cone, one for each copy.  The hat complex of the surgery surjects on the homology of the cone, so
there are at most as many such copies as generators of the surgery.  With many copies this forces
the map into the far copies to be non-zero on hat homology.

## Main results

* `KnotFloer.SurgeryFormula.card_le_finrank_of_surjective_homology`: independent classes in the
  image of a map surjective on homology.
* `KnotFloer.SurgeryFormula.IsTwistedTriangle.hat_surjective`: the comparison is surjective on
  hat homology.
* `KnotFloer.SurgeryFormula.card_le_card_of_copies`: the bound on the unreached copies.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- **Independent classes in the image of a map surjective on homology.**  There are at most as
many as the dimension of the source. -/
theorem card_le_finrank_of_surjective_homology {V₁ V ι : Type*} [AddCommGroup V₁]
    [Module (ZMod 2) V₁] [FiniteDimensional (ZMod 2) V₁] [AddCommGroup V] [Module (ZMod 2) V]
    {d : Module.End (ZMod 2) V} (f : V₁ →ₗ[ZMod 2] V)
    (hsurj : ∀ w, d w = 0 → ∃ u, f u - w ∈ LinearMap.range d) (S : Finset ι) (z : ι → V)
    (hz : ∀ t ∈ S, d (z t) = 0)
    (hind : ∀ a : ι → ZMod 2, ∑ t ∈ S, a t • z t ∈ LinearMap.range d → ∀ t ∈ S, a t = 0) :
    S.card ≤ Module.finrank (ZMod 2) V₁ := by
  classical
  set q := (LinearMap.range d).mkQ
  let y : S → LinearMap.range (q ∘ₗ f) := fun t => ⟨q (z t), by
    obtain ⟨u, hu⟩ := hsurj (z t) (hz t t.2)
    exact ⟨u, (Submodule.Quotient.eq _).2 hu⟩⟩
  have hy : LinearIndependent (ZMod 2) y := by
    refine LinearIndependent.of_comp (LinearMap.range (q ∘ₗ f)).subtype
      (Fintype.linearIndependent_iff.2 fun g hg t => ?_)
    have := hind (fun t => if h : t ∈ S then g ⟨t, h⟩ else 0) (by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum, ← Finset.sum_coe_sort]
      simpa [y, q] using hg) t t.2
    simpa using this
  simpa using hy.fintype_card_le_finrank.trans (LinearMap.finrank_range_le _)

section Twisted

variable {G₁ G₂ Q : Type*} {D : Set ℤ} {g : G₁ ⊕ Q ≃ G₂} {c₁ : G₁ → G₁ → ℤ → ZMod 2}
  {c₂ : G₂ → G₂ → ℤ → ZMod 2} {cQ : Q → Q → ℤ → ZMod 2} {f₁ : G₁ → G₂ → ℤ → ZMod 2}
  {f₂ : G₂ → Q → ℤ → ZMod 2} {H : G₁ → Q → ℤ → ZMod 2} {P : Type*} [LinearOrder P] {A : G₂ → P}
  [Finite G₁] [Finite G₂] [Finite Q]

/-- Differences of hat levels are zero. -/
theorem sub_mem_of_hat (h0 : (0 : ℤ) ∈ D) :
    ∀ i ∈ Flavour.hat.levels, ∀ j ∈ Flavour.hat.levels, i - j ∈ D := by
  intro i (hi : i = 0) j (hj : j = 0)
  rwa [hi, hj, sub_self]

/-- **The comparison of a twisted triangle is surjective on hat homology.** -/
theorem IsTwistedTriangle.hat_surjective (h : IsTwistedTriangle D g c₁ c₂ cQ f₁ f₂ H A)
    (h0 : (0 : ℤ) ∈ D) (w : (G₂ ⊕ Q) × Flavour.hat.levels →₀ ZMod 2)
    (hw : levelMap (coneCoeff c₂ cQ f₂) Flavour.hat.levels w = 0) :
    ∃ u, levelMap c₁ Flavour.hat.levels u = 0 ∧
      levelMap (IsTwistedTriangle.comparison f₁ H) Flavour.hat.levels u - w ∈
        LinearMap.range (levelMap (coneCoeff c₂ cQ f₂) Flavour.hat.levels) := by
  have := ordConnected_levels Flavour.hat
  have hL : BddBelow Flavour.hat.levels := ⟨0, fun i (hi : i = 0) => hi.ge⟩
  obtain ⟨hf, hq⟩ := h.comparison_triangular hL
  exact (quasiIso_of_triangular
    (w := fun p : (G₂ ⊕ Q) × Flavour.hat.levels => toLex ((p.2 : ℤ), IsTwistedTriangle.coneWeight g
        A p.1))
    (IsTwistedTriangle.coneMatching g Flavour.hat.levels) (d := levelDifferential c₁
        Flavour.hat.levels) _
    (wellFounded_lt_of_levels hL _) (h.cone_differential_sq hL (sub_mem_of_hat h0))
    (fun v => LinearMap.congr_fun (h.comparison_comm hL (sub_mem_of_hat h0)) v) hf hq).2 w hw

end Twisted

section Copies

variable {G₁ X₂ XQ G₂ G₀ : Type*} {m : ℕ} {D : Set ℤ} {g : G₁ ⊕ XQ ≃ X₂}
  {c₁ : G₁ → G₁ → ℤ → ZMod 2} {b₂ : X₂ → X₂ → ℤ → ZMod 2} {bQ : XQ → XQ → ℤ → ZMod 2}
  {f₁ : G₁ → X₂ → ℤ → ZMod 2} {f₂ : X₂ → XQ → ℤ → ZMod 2} {Hn : G₁ → XQ → ℤ → ZMod 2}
  {P : Type*} [LinearOrder P] {A : X₂ → P} {c₂ : G₂ → G₂ → ℤ → ZMod 2}
  {c₀ : G₀ → G₀ → ℤ → ZMod 2} {f : G₂ → G₀ × ZMod m → ℤ → ZMod 2}
  {gm : X₂ → G₂ → ℤ → ZMod 2} {km : XQ → G₀ × ZMod m → ℤ → ZMod 2}
  {Hs : X₂ → G₀ × ZMod m → ℤ → ZMod 2}

/-- The part of a chain of the copies at the copy `t`. -/
def copyPart (L : Set ℤ) (t : ZMod m) :
    ((G₀ × ZMod m) × L →₀ ZMod 2) →ₗ[ZMod 2] (G₀ × L →₀ ZMod 2) :=
  lcomapDomain (Prod.map (fun y => (y, t)) id)
    (Function.Injective.prodMap (fun _ _ h => congrArg Prod.fst h) Function.injective_id)

/-- The chain placed in the copy `t`. -/
def copyPlace (L : Set ℤ) (t : ZMod m) :
    (G₀ × L →₀ ZMod 2) →ₗ[ZMod 2] ((G₀ × ZMod m) × L →₀ ZMod 2) :=
  lmapDomain (ZMod 2) (ZMod 2) (Prod.map (fun y => (y, t)) id)

variable [Finite G₀] [NeZero m]

/-- The differential of the copies works copy by copy. -/
theorem copyPart_levelMap {L : Set ℤ} (hc : IsSummable c₀ L) (t : ZMod m)
    (v : (G₀ × ZMod m) × L →₀ ZMod 2) :
    copyPart L t (levelMap (copiesCoeff c₀ m) L v) = levelMap c₀ L (copyPart L t v) := by
  classical
  have hC : IsSummable (copiesCoeff c₀ m) L := fun p q i hi =>
    Set.Finite.subset (hc p.1 q.1 i hi) fun n hn => by
      simp only [copiesCoeff, Set.mem_ofPred_eq] at hn ⊢
      split_ifs at hn with h
      · exact hn
      · simp at hn
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨⟨x, s⟩, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    rcases eq_or_ne s t with rfl | hs
    · rw [show copyPart L s (single ((x, s), i) r) = single (x, i) r from comapDomain_single
        (f := Prod.map (fun y => (y, s)) id) (a := (x, i)) (m := r) _,
        levelMap_single_apply hc]
      simp [copyPart, levelMap_single_apply hC, copiesCoeff]
    · rw [show copyPart L t (single ((x, s), i) r) = 0 from Finsupp.ext fun q =>
        single_eq_of_ne fun e => hs (congrArg (fun p => p.1.2) e).symm]
      simp [copyPart, levelMap_single_apply hC, copiesCoeff, hs]

variable [Finite G₁] [Finite X₂] [Finite XQ] [Finite G₂]

/-- **The bound on the unreached copies.**  Through a twisted triangle and a square bijective on
hat homology, if a functional vanishes on the boundaries of a copy, not on its cycle `z`, and on
the part at `t ∈ S` of the image of every cycle of the middle complex, then `S` has at most as
many elements as the surgery has generators. -/
theorem card_le_card_of_copies (h0 : (0 : ℤ) ∈ D)
    (T : IsTwistedTriangle D g c₁ b₂ bQ f₁ f₂ Hn A)
    (Sq : IsNaturalitySquare D b₂ bQ f₂ c₂ (copiesCoeff c₀ m) f gm km Hs)
    (hgm : IsHatBijective b₂ c₂ gm) (hkm : IsHatBijective bQ (copiesCoeff c₀ m) km)
    (φ : (G₀ × Flavour.hat.levels →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hφ : ∀ v, φ (levelMap c₀ Flavour.hat.levels v) = 0)
    {z : G₀ × Flavour.hat.levels →₀ ZMod 2} (hz : levelMap c₀ Flavour.hat.levels z = 0)
    (hφz : φ z = 1) (S : Finset (ZMod m))
    (hkill : ∀ u, levelMap c₂ Flavour.hat.levels u = 0 → ∀ t ∈ S,
      φ (copyPart Flavour.hat.levels t (levelMap f Flavour.hat.levels u)) = 0) :
    S.card ≤ Nat.card G₁ := by
  classical
  have := ordConnected_levels Flavour.hat
  have := Fintype.ofFinite G₁
  have : Finite Flavour.hat.levels := Set.finite_singleton (0 : ℤ) |>.to_subtype
  have := Fintype.ofFinite Flavour.hat.levels
  have hL : BddBelow Flavour.hat.levels := ⟨0, fun i (hi : i = 0) => hi.ge⟩
  have hD := sub_mem_of_hat h0
  have hnc : ∀ x y n, n < 0 → c₂ x y n = 0 := fun x y n hn => by
    simpa [coneCoeff] using Sq.neg_target (.inl x) (.inl y) n hn
  have hnd : ∀ x y n, n < 0 → copiesCoeff c₀ m x y n = 0 := fun x y n hn =>
    Sq.neg_target (.inr x) (.inr y) n hn
  have hnf : ∀ x y n, n < 0 → f x y n = 0 := fun x y n hn =>
    Sq.neg_target (.inl x) (.inr y) n hn
  have hn₀ : ∀ x y n, n < 0 → c₀ x y n = 0 := fun x y n hn => by
    simpa [copiesCoeff] using hnd (x, 0) (y, 0) n hn
  have hcone := cone_differential (isSummable_hat_plus hnc).1 (isSummable_hat_plus hnd).1
    (isSummable_hat_plus hnf).1
  have hpart := copyPart_levelMap (m := m) (isSummable_hat_plus hn₀).1
  have hplace : ∀ (s t : ZMod m), copyPart Flavour.hat.levels t
      (copyPlace Flavour.hat.levels s z) = if s = t then z else 0 := by
    intro s t
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    rcases eq_or_ne s t with rfl | hs
    · rw [if_pos rfl]
      exact mapDomain_apply ((Function.Injective.prodMap
        (fun _ _ h => congrArg Prod.fst h) Function.injective_id)) z (y, k)
    · rw [if_neg hs]
      exact mapDomain_of_notMem_range _ _ fun ⟨p, hp⟩ => hs (congrArg (fun q => q.1.2) hp)
  refine le_trans (card_le_finrank_of_surjective_homology
    (levelMap (squareCoeff gm km Hs) Flavour.hat.levels ∘ₗ
      levelMap (IsTwistedTriangle.comparison f₁ Hn) Flavour.hat.levels)
    (d := levelMap (coneCoeff c₂ (copiesCoeff c₀ m) f) Flavour.hat.levels) (fun w hw => ?_) S
    (fun t => coneInr (ZMod 2) G₂ (G₀ × ZMod m) Flavour.hat.levels
      (copyPlace Flavour.hat.levels t z)) (fun t _ => ?_)
    fun a ha t ht => ?_) ?_
  · obtain ⟨v, hv, b, hb⟩ := (Sq.isHatBijective_square h0 hgm hkm).2 w hw
    obtain ⟨u, -, b', hb'⟩ := T.hat_surjective h0 v hv
    refine ⟨u, b + levelMap (squareCoeff gm km Hs) Flavour.hat.levels b', ?_⟩
    have hcomm := LinearMap.congr_fun (Sq.square_comm hD hL) b'
    change levelMap _ _ (levelMap _ _ b') = levelMap _ _ (levelMap _ _ b') at hcomm
    rw [map_add, LinearMap.comp_apply, hb, ← hcomm, hb', map_sub]
    abel
  · refine cone_ext ?_ ?_
    · simp [(hcone _).1, cone_proj_incl.2.2.1]
    · rw [(hcone _).2, cone_proj_incl.2.2.1, cone_proj_incl.2.2.2, map_zero, zero_add, map_zero]
      refine Finsupp.ext fun ⟨⟨y, s⟩, k⟩ => ?_
      have e : copyPart Flavour.hat.levels s (levelMap (copiesCoeff c₀ m) Flavour.hat.levels
          (copyPlace Flavour.hat.levels t z)) = 0 := by
        rw [hpart, hplace]
        split_ifs <;> simp [hz]
      simpa [copyPart] using DFunLike.congr_fun e (y, k)
  · obtain ⟨u, hu⟩ := ha
    have h₁ := congrArg (coneFst (ZMod 2) G₂ (G₀ × ZMod m) Flavour.hat.levels) hu
    have h₂ := congrArg (coneSnd (ZMod 2) G₂ (G₀ × ZMod m) Flavour.hat.levels) hu
    simp only [(hcone _).1, (hcone _).2, map_sum, map_smul, cone_proj_incl.2.2.1,
      cone_proj_incl.2.2.2, smul_zero, Finset.sum_const_zero, ZModModule.neg_eq_self] at h₁ h₂
    have e := congrArg (fun v => φ (copyPart Flavour.hat.levels t v)) h₂
    simp only [map_add, map_sum, map_smul, hkill _ h₁ t ht, hpart, hφ, add_zero, hplace,
      apply_ite φ, map_zero, hφz, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', ht, if_true] at e
    exact e.symm
  · have hcard : Fintype.card Flavour.hat.levels = 1 :=
      Fintype.card_eq_one_iff.2 ⟨⟨0, rfl⟩, fun i => Subtype.ext i.2⟩
    simp [Module.finrank_finsupp_self, Fintype.card_prod, hcard, Nat.card_eq_fintype_card]

end Copies

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
