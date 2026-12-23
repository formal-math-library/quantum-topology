/-
Contracting several pairs of legs of a surface value.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.FieldTheory.Edge
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Assembly.Contract

/-!
# Gluing several pairs of legs of a surface value

## Main results

* `FurtherTheory.GinzburgKazhdan.SurfaceFamily.IsSurfaceValue.exists_reduction`: contracting
  pairs of legs of a surface value gives the value on the joined components.
-/

noncomputable section

open GarsideBaxter.MooreTachikawa
open scoped Classical

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup}

variable [Algebra.Smooth ℂ G.functions] {μ : G.functions →ₗ[ℂ] ℂ}

namespace SurfaceFamily

variable {F : SurfaceFamily G}

/-- Reducing pairs of legs of a surface value joins their components. -/
theorem IsSurfaceValue.exists_reduction (hμ : RightComodule.IsNormalizedIntegral μ) {κ : Type}
    [Fintype κ] {α β V : Type} [Finite α] [Finite β] [Fintype V] {v : α → V} {g : V → ℕ}
    {T : HamiltonianAlgebra fun _ : α ↦ G} (hT : F.IsSurfaceValue v g T) {i j : κ → α}
    {e : β → α} (he : IsPairing i j e) :
    ∃ (V' : Type) (_ : Fintype V') (π : V → V') (g' : V' → ℕ)
      (Z : HamiltonianAlgebra fun _ : β ↦ G), IsGenusQuotient (v ∘ i) (v ∘ j) g π g' ∧
        IsTwistedReduction F.involution T i j e Z ∧ F.IsSurfaceValue (π ∘ v ∘ e) g' Z := by
  suffices key : ∀ (κ : Type) [Finite κ], ∀ [Fintype κ] {α β V : Type} [Finite α] [Finite β]
      [Fintype V] {v : α → V} {g : V → ℕ} {T : HamiltonianAlgebra fun _ : α ↦ G},
      F.IsSurfaceValue v g T → ∀ {i j : κ → α} {e : β → α}, IsPairing i j e →
      ∃ (V' : Type) (_ : Fintype V') (π : V → V') (g' : V' → ℕ)
        (Z : HamiltonianAlgebra fun _ : β ↦ G), IsGenusQuotient (v ∘ i) (v ∘ j) g π g' ∧
          IsTwistedReduction F.involution T i j e Z ∧ F.IsSurfaceValue (π ∘ v ∘ e) g' Z from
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
    have hbij : Function.Bijective e :=
      ⟨fun y y' h ↦ Sum.inl_injective (he.1 (a₁ := Sum.inl y) (a₂ := Sum.inl y') h), fun x ↦ by
        obtain ⟨y | k | k, rfl⟩ := he.2 x
        exacts [⟨y, rfl⟩, isEmptyElim k, isEmptyElim k]⟩
    exact ⟨V, inferInstance, id, g, T.reindex (Equiv.ofBijective e hbij), isGenusQuotient_id,
      isTwistedReduction_isEmpty T i j _, hT.reindex _ (Equiv.refl V) (fun _ ↦ rfl) fun _ ↦ rfl⟩
  | @h_option κ₀ _ ih =>
    intro _ α β V _ _ _ v g T hT i j e he
    let e₁ : {x // x ≠ i none ∧ x ≠ j none} → α := Subtype.val
    have he₁ : IsPairing (fun _ : Unit ↦ i none) (fun _ ↦ j none) e₁ := he.first
    obtain ⟨V₁, hV₁, π, g₁, Z₁, hq, hc, hval⟩ := hT.exists_reduction_unit he₁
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

end SurfaceFamily

end FurtherTheory.GinzburgKazhdan
