/-
Gluing of Hamiltonian algebras as reduction of a product.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Power
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.FieldTheory.Composite
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.FieldTheory.Twisted
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.FamilyOfTrinion

/-!
# Gluing along one leg of each of two algebras

Gluing two Hamiltonian algebras along one leg of each is the reduction of their product along these
two legs.  When the leg of the second is read through an involution of the group, this is the
twisted reduction.

## Main results

* `FurtherTheory.GinzburgKazhdan.isGluingAlong_iff`: gluing as a reduction.
* `FurtherTheory.GinzburgKazhdan.isGluingAlong_congr`: gluing isomorphic algebras.
* `FurtherTheory.GinzburgKazhdan.exists_isGluingAlong_twist_iff`: gluing through an involution as a
  twisted reduction.
-/

noncomputable section

open RightComodule GarsideBaxter.MooreTachikawa

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {α β γ γ' κ : Type}

/-- Isomorphic algebras have the same reductions. -/
theorem isReduction_congr {X X' : HamiltonianAlgebra fun _ : α ↦ G} (hX : X.Isomorphic X')
    {i j : κ → α} {e : γ → α} {Z : HamiltonianAlgebra fun _ : γ ↦ G} :
    IsReduction X i j e Z ↔ IsReduction X' i j e Z :=
  ⟨fun h ↦ h.of_isomorphic_source (isomorphic_symm hX), fun h ↦ h.of_isomorphic_source hX⟩

/-- A reduction up to the names of the factors left. -/
theorem isReduction_reindex_right_iff {X : HamiltonianAlgebra fun _ : α ↦ G} {i j : κ → α}
    {e : γ' → α} {Z : HamiltonianAlgebra fun _ : γ ↦ G} (u : γ' ≃ γ) :
    IsReduction X i j e (Z.reindex u) ↔ IsReduction X i j (e ∘ u.symm) Z := by
  refine ⟨fun h ↦ (h.reindex u.symm).of_isomorphic (Z' := Z) ?_, fun h ↦ ?_⟩
  · refine isomorphic_trans (reindex_reindex Z u u.symm) ?_
    rw [Equiv.symm_trans_self]
    exact isomorphic_symm (reindex_refl Z)
  · have := h.reindex u
    rwa [Function.comp_assoc, u.symm_comp_self, Function.comp_id] at this

/-- Reading the second leg through an involution. -/
theorem isTwistedReduction_prod_iff [DecidableEq β] {θ : GroupInvolution G}
    {X : HamiltonianAlgebra fun _ : α ↦ G} {Y : HamiltonianAlgebra fun _ : β ↦ G}
    {Z : HamiltonianAlgebra fun _ : γ ↦ G} {a : α} {b : β} {e : γ → α ⊕ β} :
    IsTwistedReduction θ (prod X Y) (fun _ : Unit ↦ Sum.inl a) (fun _ ↦ Sum.inr b) e Z ↔
      IsReduction (prod X (twist θ Y fun y ↦ decide (y = b))) (fun _ : Unit ↦ Sum.inl a)
        (fun _ ↦ Sum.inr b) e Z := by
  have h := twist_prod θ X Y (mark fun _ : Unit ↦ (Sum.inr b : α ⊕ β))
  rw [show mark (fun _ : Unit ↦ (Sum.inr b : α ⊕ β)) ∘ Sum.inr = fun y ↦ decide (y = b) from
    funext fun y ↦ decide_eq_decide.2 (by simp [eq_comm])] at h
  exact isReduction_congr (isomorphic_trans h (prod_congr
    (twist_of_eq_false θ X fun x ↦ mark_eq_false fun k ↦ Sum.inr_ne_inl) (isomorphic_refl _)))

variable [Algebra.Smooth ℂ G.functions] {μ : G.functions →ₗ[ℂ] ℂ}
  {X : HamiltonianAlgebra fun _ : α ↦ G} {Y : HamiltonianAlgebra fun _ : β ↦ G}
  {Z : HamiltonianAlgebra fun _ : γ ↦ G} {a : α} {b : β}

/-- Gluing along the legs `a` and `b` is the reduction of the product along them. -/
theorem isGluingAlong_iff (hμ : IsNormalizedIntegral μ) {u : {x // x ≠ a} ⊕ {y // y ≠ b} ≃ γ} :
    HamiltonianAlgebra.IsGluingAlong X Y Z a b u ↔
      IsReduction (prod X Y) (fun _ : Unit ↦ Sum.inl a) (fun _ ↦ Sum.inr b)
        (Sum.map Subtype.val Subtype.val ∘ u.symm) Z := by
  have hU {ι : Type} {H : ι → ComplexAlgebraicGroup} (W : HamiltonianAlgebra H) :
      W.underlying = W := by
    cases W
    first
    | rfl
    | (dsimp only [HamiltonianAlgebra.underlying]
       congr! <;> first | contradiction | exact funext fun h ↦ h.elim)
  have hR {ι : Type} {H K : ι → ComplexAlgebraicGroup} (h : H = K) (W : HamiltonianAlgebra H) :
      (h ▸ W : HamiltonianAlgebra K) ≍ W := by
    subst h
    exact HEq.rfl
  have hS {F : ComplexAlgebraicGroup} {ι ι' : Type}
      (W : HamiltonianAlgebra fun _ : ι ⊕ ι' ↦ F) : W.split ≍ W := by
    have hK : Sum.elim (fun _ : ι ↦ F) (fun _ : ι' ↦ F) = fun _ ↦ F := by
      funext x
      rcases x with _ | _ <;> rfl
    cases W
    dsimp only [HamiltonianAlgebra.split]
    congr! 1 <;> first
      | exact hK
      | contradiction
      | exact Function.hfunext rfl fun h ↦ False.elim h
      | (refine Function.hfunext rfl fun i j hij ↦ ?_
         obtain rfl := eq_of_heq hij
         rcases i with _ | _ <;> exact HEq.rfl)
  have hC {V₁ : HamiltonianAlgebra (Sum.elim (fun _ : {x // x ≠ a} ↦ G) fun _ : Unit ↦ G)}
      {V₂ : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : {y // y ≠ b} ↦ G)}
      {V₃ : HamiltonianAlgebra
        (Sum.elim (fun _ : {x // x ≠ a} ↦ G) fun _ : {y // y ≠ b} ↦ G)}
      (h₁ : V₁ ≍ X.reindex (HamiltonianAlgebra.factorLast a))
      (h₂ : V₂ ≍ Y.reindex ((Equiv.sumComm _ _).trans (HamiltonianAlgebra.factorLast b)))
      (h₃ : V₃ ≍ Z.reindex u) :
      HamiltonianAlgebra.IsComposite V₁ V₂ V₃ ↔
        HamiltonianAlgebra.IsComposite (X.reindex (HamiltonianAlgebra.factorLast a)).split
          (Y.reindex ((Equiv.sumComm _ _).trans (HamiltonianAlgebra.factorLast b))).split
          (Z.reindex u).split := by
    rw [eq_of_heq (h₁.trans (hS (X.reindex (HamiltonianAlgebra.factorLast a))).symm),
      eq_of_heq (h₂.trans (hS (Y.reindex
        ((Equiv.sumComm _ _).trans (HamiltonianAlgebra.factorLast b)))).symm),
      eq_of_heq (h₃.trans (hS (Z.reindex u)).symm)]
  have h₀ : HamiltonianAlgebra.IsGluingAlong X Y Z a b u ↔
      HamiltonianAlgebra.IsComposite (X.reindex (HamiltonianAlgebra.factorLast a)).split
        (Y.reindex ((Equiv.sumComm _ _).trans (HamiltonianAlgebra.factorLast b))).split
        (Z.reindex u).split := by
    constructor
    · rintro ⟨A, G', B, hX, hY, hZ, -, h⟩
      obtain rfl : A = fun _ ↦ G :=
        funext fun x ↦ by simpa [eq_comm] using congrFun hX (.inl x)
      obtain rfl : G = G' := by simpa [eq_comm] using congrFun hX (.inr ())
      obtain rfl : B = fun _ ↦ G :=
        funext fun x ↦ by simpa [eq_comm] using congrFun hY (.inr x)
      have h' := h not_false
      rw [hU, hU, hU] at h'
      refine (hC ?_ ?_ ?_).1 h' <;> first | exact hR _ _ | simp
    · intro h
      exact ⟨fun _ ↦ G, G, fun _ ↦ G, funext (by rintro (_ | _) <;> rfl),
        funext (by rintro (_ | _) <;> rfl), funext (by rintro (_ | _) <;> rfl),
        False.elim, fun _ ↦ by
          rw [hU, hU, hU]
          refine (hC ?_ ?_ ?_).2 h <;> first | exact hR _ _ | simp⟩
  have h₁ : HamiltonianAlgebra.IsGluingAlong X Y Z a b u ↔ IsReduction _ _ _ _ (Z.reindex u) :=
    h₀.trans (isComposite_split_iff hμ)
  rw [h₁, isReduction_reindex_right_iff, isReduction_congr (prod_reindex X Y
    (HamiltonianAlgebra.factorLast a)
    ((Equiv.sumComm _ _).trans (HamiltonianAlgebra.factorLast b))), isReduction_reindex_iff]
  refine iff_of_eq (congrArg (fun e ↦ IsReduction (prod X Y) (fun _ : Unit ↦ Sum.inl a)
    (fun _ ↦ Sum.inr b) e Z) (funext fun x ↦ ?_))
  simp only [Function.comp_apply]
  rcases u.symm x with y | y <;> rfl

/-- An algebra may be glued as every one isomorphic to it. -/
theorem isGluingAlong_congr (hμ : IsNormalizedIntegral μ) {Y' : HamiltonianAlgebra fun _ : β ↦ G}
    (hY : Y.Isomorphic Y') {u : {x // x ≠ a} ⊕ {y // y ≠ b} ≃ γ} :
    HamiltonianAlgebra.IsGluingAlong X Y Z a b u ↔
      HamiltonianAlgebra.IsGluingAlong X Y' Z a b u := by
  rw [isGluingAlong_iff hμ, isGluingAlong_iff hμ]
  exact isReduction_congr (prod_congr (isomorphic_refl X) hY)

/-- The legs left are those of a join. -/
theorem isJoinPairing_subtype (u : {x // x ≠ a} ⊕ {y // y ≠ b} ≃ γ) :
    IsJoinPairing a b (Sum.map Subtype.val Subtype.val ∘ u.symm) := by
  refine ⟨Function.Injective.sumElim ?_ ?_ fun c ↦ ?_, ?_⟩
  · exact (Subtype.val_injective.sumMap Subtype.val_injective).comp u.symm.injective
  · exact (Function.injective_of_subsingleton _).sumElim (Function.injective_of_subsingleton _)
      fun _ _ ↦ Sum.inl_ne_inr
  · obtain ⟨c, rfl⟩ := u.surjective c
    rintro (k | k) <;> rcases c with ⟨c, hc⟩ | ⟨c, hc⟩ <;> simp [hc]
  · rintro (x | y)
    · by_cases h : x = a
      · exact ⟨.inr (.inl ()), congrArg _ h.symm⟩
      · exact ⟨.inl (u (.inl ⟨x, h⟩)), by simp⟩
    · by_cases h : y = b
      · exact ⟨.inr (.inr ()), congrArg _ h.symm⟩
      · exact ⟨.inl (u (.inr ⟨y, h⟩)), by simp⟩

/-- Gluing with the second leg read through an involution is twisted reduction. -/
theorem exists_isGluingAlong_twist_iff [DecidableEq β] (hμ : IsNormalizedIntegral μ)
    {θ : GroupInvolution G} :
    (∃ u, HamiltonianAlgebra.IsGluingAlong X (twist θ Y fun y ↦ decide (y = b)) Z a b u) ↔
      ∃ e, IsJoinPairing a b e ∧
        IsTwistedReduction θ (prod X Y) (fun _ : Unit ↦ Sum.inl a) (fun _ ↦ Sum.inr b) e Z := by
  simp only [isGluingAlong_iff hμ, isTwistedReduction_prod_iff]
  refine ⟨fun ⟨u, h⟩ ↦ ⟨_, isJoinPairing_subtype u, h⟩, fun ⟨e, he, h⟩ ↦ ?_⟩
  obtain ⟨u, hu⟩ := (isJoinPairing_subtype (a := a) (b := b) (Equiv.refl _)).exists_equiv he
  refine ⟨u.symm, ?_⟩
  rw [Equiv.symm_symm]
  exact hu ▸ h

end FurtherTheory.GinzburgKazhdan
