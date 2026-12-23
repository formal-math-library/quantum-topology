/-
Contracting several pairs of legs of a surface value.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Assembly.Edge

/-!
# Gluing several pairs of legs of a surface value

## Main results

* `GarsideBaxter.MooreTachikawa.GluingFamily.IsSurfaceValue.exists_contraction`: contracting
  pairs of legs of a surface value gives the value on the joined components.
-/

noncomputable section

open scoped Classical

namespace GarsideBaxter.MooreTachikawa

variable {G : ComplexAlgebraicGroup}

section Pairing

variable {α β κ l : Type} {i j : κ → α} {e : β → α}

/-- Relabelling the pairs of a pairing. -/
theorem IsPairing.comp_equiv (h : IsPairing i j e) (ε : l ≃ κ) :
    IsPairing (i ∘ ε) (j ∘ ε) e := by
  show Function.Bijective _
  rw [show Sum.elim e (Sum.elim (i ∘ ε) (j ∘ ε)) =
      Sum.elim e (Sum.elim i j) ∘ (Equiv.sumCongr (Equiv.refl β) (ε.sumCongr ε)) from
    funext fun x ↦ by rcases x with x | x | x <;> rfl]
  exact h.comp (Equiv.bijective _)

variable {i j : Option κ → α}

/-- A pair of a pairing avoids the remaining factors. -/
theorem IsPairing.legs (h : IsPairing i j e) (y : β) : e y ≠ i none ∧ e y ≠ j none :=
  ⟨fun he ↦ Sum.inl_ne_inr (h.1 (a₁ := Sum.inl y) (a₂ := Sum.inr (Sum.inl none)) he),
    fun he ↦ Sum.inl_ne_inr (h.1 (a₁ := Sum.inl y) (a₂ := Sum.inr (Sum.inr none)) he)⟩

/-- A pair of a pairing avoids the other pairs. -/
theorem IsPairing.rest (h : IsPairing i j e) (k : κ) :
    (i (some k) ≠ i none ∧ i (some k) ≠ j none) ∧ j (some k) ≠ i none ∧ j (some k) ≠ j none := by
  refine ⟨⟨fun he ↦ ?_, fun he ↦ ?_⟩, fun he ↦ ?_, fun he ↦ ?_⟩
  · simpa using h.1 (a₁ := Sum.inr (Sum.inl (some k))) (a₂ := Sum.inr (Sum.inl none)) he
  · simpa using h.1 (a₁ := Sum.inr (Sum.inl (some k))) (a₂ := Sum.inr (Sum.inr none)) he
  · simpa using h.1 (a₁ := Sum.inr (Sum.inr (some k))) (a₂ := Sum.inr (Sum.inl none)) he
  · simpa using h.1 (a₁ := Sum.inr (Sum.inr (some k))) (a₂ := Sum.inr (Sum.inr none)) he

/-- One pair of a pairing with all other factors is a pairing. -/
theorem IsPairing.first (h : IsPairing i j e) :
    IsPairing (fun _ : Unit ↦ i none) (fun _ ↦ j none)
      (Subtype.val : {x // x ≠ i none ∧ x ≠ j none} → α) := by
  have hne : i none ≠ j none := fun he ↦ by
    simpa using h.1 (a₁ := Sum.inr (Sum.inl none)) (a₂ := Sum.inr (Sum.inr none)) he
  constructor
  · rintro (⟨y, hy⟩ | u | u) (⟨y', hy'⟩ | u' | u') heq <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at heq
    · exact congrArg Sum.inl (Subtype.ext heq)
    · exact absurd heq hy.1
    · exact absurd heq hy.2
    · exact absurd heq.symm hy'.1
    · rfl
    · exact absurd heq hne
    · exact absurd heq.symm hy'.2
    · exact absurd heq.symm hne
    · rfl
  · intro x
    by_cases h₁ : x = i none
    · exact ⟨Sum.inr (Sum.inl ()), h₁.symm⟩
    by_cases h₂ : x = j none
    · exact ⟨Sum.inr (Sum.inr ()), h₂.symm⟩
    exact ⟨Sum.inl ⟨x, h₁, h₂⟩, rfl⟩

/-- The other pairs of a pairing form a pairing of the factors outside one pair. -/
theorem IsPairing.tail (h : IsPairing i j e) :
    IsPairing (β := β) (fun k ↦ (⟨_, (h.rest k).1⟩ : {x // x ≠ i none ∧ x ≠ j none}))
      (fun k ↦ ⟨_, (h.rest k).2⟩) fun y ↦ ⟨_, h.legs y⟩ := by
  have hval : ∀ z, (Sum.elim (fun y ↦ (⟨_, h.legs y⟩ : {x // x ≠ i none ∧ x ≠ j none}))
      (Sum.elim (fun k ↦ ⟨_, (h.rest k).1⟩) fun k ↦ ⟨_, (h.rest k).2⟩) z).1 =
      Sum.elim e (Sum.elim i j) (Sum.map id (Sum.map some some) z) := by
    rintro (y | k | k) <;> rfl
  refine ⟨fun z z' hz ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have := h.1 ((hval z).symm.trans ((congrArg Subtype.val hz).trans (hval z')))
    exact Sum.map_injective.2 ⟨Function.injective_id, Sum.map_injective.2
      ⟨Option.some_injective κ, Option.some_injective κ⟩⟩ this
  · obtain ⟨y | (_ | k) | (_ | k), rfl⟩ := h.2 x
    exacts [⟨Sum.inl y, rfl⟩, absurd rfl hx.1, ⟨Sum.inr (Sum.inl k), rfl⟩, absurd rfl hx.2,
      ⟨Sum.inr (Sum.inr k), rfl⟩]

end Pairing

variable [Algebra.Smooth ℂ G.functions] {μ : G.functions →ₗ[ℂ] ℂ}

namespace GluingFamily

variable {F : GluingFamily G}

/-- Contracting pairs of legs of a surface value joins their components. -/
theorem IsSurfaceValue.exists_contraction (hμ : RightComodule.IsNormalizedIntegral μ) {κ : Type}
    [Fintype κ] {α β V : Type} [Finite α] [Finite β] [Fintype V] {v : α → V} {g : V → ℕ}
    {T : HamiltonianAlgebra fun _ : α ↦ G} (hT : F.IsSurfaceValue v g T) {i j : κ → α}
    {e : β → α} (he : IsPairing i j e) :
    ∃ (V' : Type) (_ : Fintype V') (π : V → V') (g' : V' → ℕ)
      (Z : HamiltonianAlgebra fun _ : β ↦ G), IsGenusQuotient (v ∘ i) (v ∘ j) g π g' ∧
        IsTwistedContraction F.involution T i j e Z ∧ F.IsSurfaceValue (π ∘ v ∘ e) g' Z := by
  suffices key : ∀ (κ : Type) [Finite κ], ∀ [Fintype κ] {α β V : Type} [Finite α] [Finite β]
      [Fintype V] {v : α → V} {g : V → ℕ} {T : HamiltonianAlgebra fun _ : α ↦ G},
      F.IsSurfaceValue v g T → ∀ {i j : κ → α} {e : β → α}, IsPairing i j e →
      ∃ (V' : Type) (_ : Fintype V') (π : V → V') (g' : V' → ℕ)
        (Z : HamiltonianAlgebra fun _ : β ↦ G), IsGenusQuotient (v ∘ i) (v ∘ j) g π g' ∧
          IsTwistedContraction F.involution T i j e Z ∧ F.IsSurfaceValue (π ∘ v ∘ e) g' Z from
    key κ hT he
  clear he hT
  intro κ _
  induction κ using Finite.induction_empty_option with
  | of_equiv ε ih =>
    intro _ α β V _ _ _ v g T hT i j e he
    let _ := Fintype.ofEquiv _ ε.symm
    obtain ⟨V', hV', π, g', Z, hq, hc, hval⟩ := ih hT (i := i ∘ ε) (j := j ∘ ε) (e := e)
      (he.comp_equiv ε)
    refine ⟨V', hV', π, g', Z, ?_, ?_, hval⟩
    · have := hq.comp_equiv ε.symm
      simpa only [Function.comp_assoc, ε.self_comp_symm, Function.comp_id] using this
    · have := hc.comp_equiv ε.symm
      simpa only [Function.comp_assoc, ε.self_comp_symm, Function.comp_id] using this
  | h_empty =>
    intro _ α β V _ _ _ v g T hT i j e he
    have := hT.isReduced
    have hbij : Function.Bijective e :=
      ⟨fun y y' h ↦ Sum.inl_injective (he.1 (a₁ := Sum.inl y) (a₂ := Sum.inl y') h), fun x ↦ by
        obtain ⟨y | k | k, rfl⟩ := he.2 x
        exacts [⟨y, rfl⟩, isEmptyElim k, isEmptyElim k]⟩
    exact ⟨V, inferInstance, id, g, T.reindex (Equiv.ofBijective e hbij), isGenusQuotient_id,
      isTwistedContraction_isEmpty T i j _, hT.reindex _ (Equiv.refl V) (fun _ ↦ rfl) fun _ ↦ rfl⟩
  | @h_option κ₀ _ ih =>
    intro _ α β V _ _ _ v g T hT i j e he
    let e₁ : {x // x ≠ i none ∧ x ≠ j none} → α := Subtype.val
    have he₁ : IsPairing (fun _ : Unit ↦ i none) (fun _ ↦ j none) e₁ := he.first
    obtain ⟨V₁, hV₁, π, g₁, Z₁, hq, hc, hval⟩ := hT.exists_contraction_unit he₁
    have hne : ∀ k : κ₀, (i (some k) ≠ i none ∧ i (some k) ≠ j none) ∧
        j (some k) ≠ i none ∧ j (some k) ≠ j none := fun k ↦ he.rest k
    have hne' : ∀ y, e y ≠ i none ∧ e y ≠ j none := he.legs
    let i' : κ₀ → {x // x ≠ i none ∧ x ≠ j none} := fun k ↦ ⟨_, (hne k).1⟩
    let j' : κ₀ → {x // x ≠ i none ∧ x ≠ j none} := fun k ↦ ⟨_, (hne k).2⟩
    let e' : β → {x // x ≠ i none ∧ x ≠ j none} := fun y ↦ ⟨_, hne' y⟩
    have he' : IsPairing i' j' e' := he.tail
    obtain ⟨V', hV', π', g', Z, hq', hc', hval'⟩ := ih hval (i := i') (j := j') (e := e') he'
    let ε : Option κ₀ ≃ Unit ⊕ κ₀ :=
      { toFun := fun o ↦ o.elim (Sum.inl ()) Sum.inr
        invFun := Sum.elim (fun _ ↦ none) some
        left_inv := by rintro (_ | c) <;> rfl
        right_inv := by rintro (⟨⟩ | c) <;> rfl }
    refine ⟨V', hV', π' ∘ π, g', Z, ?_, ?_, hval'⟩
    · have := (hq.comp (s' := v ∘ i ∘ some) (t' := v ∘ j ∘ some) hq').comp_equiv ε
      convert this using 1 <;> funext o <;> first | rfl | (cases o <;> rfl)
    · have := (hc.stages hμ he₁.1 he'.1 hc').comp_equiv ε
      convert this using 1 <;> funext o <;> first | rfl | (cases o <;> rfl)

end GluingFamily

end GarsideBaxter.MooreTachikawa
