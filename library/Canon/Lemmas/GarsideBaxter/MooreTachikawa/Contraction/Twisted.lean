/-
Contractions with the second factor of each pair twisted.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Cover
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Twist

/-!
# Twisted contractions

For an involution `θ` of the group a twisted contraction glues the factor `i k` to the factor
`j k` read through `θ`: it is the contraction of the algebra twisted at the factors `j k`.  Which
factor of a pair is twisted does not matter, and twisted contractions compose in stages.

## Main definitions

* `GarsideBaxter.MooreTachikawa.IsTwistedContraction θ X i j e Z`: the twisted contraction.

## Main results

* `GarsideBaxter.MooreTachikawa.IsTwistedContraction.stages`: contraction in stages.
* `GarsideBaxter.MooreTachikawa.IsTwistedContraction.swap`: either factor of a pair may be twisted.
* `GarsideBaxter.MooreTachikawa.HasTameCover.twist`: twists keep tame covers.
-/

noncomputable section

open RightComodule
open scoped Classical

namespace GarsideBaxter.MooreTachikawa

variable {G : ComplexAlgebraicGroup} {α α' β β' γ κ κ' : Type}

/-- The indicator of the range of `j`. -/
def mark (j : κ → α) (a : α) : Bool :=
  decide (∃ k, j k = a)

/-- A factor in the range is marked. -/
@[simp]
theorem mark_apply (j : κ → α) (k : κ) : mark j (j k) = true :=
  decide_eq_true ⟨k, rfl⟩

/-- A factor outside the range is not marked. -/
theorem mark_eq_false {j : κ → α} {a : α} (h : ∀ k, j k ≠ a) : mark j a = false :=
  decide_eq_false fun ⟨k, hk⟩ ↦ h k hk

/-- Marks only depend on the range. -/
theorem mark_congr {j : κ → α} {j' : κ' → α'} {a : α} {a' : α'}
    (h : (∃ k, j k = a) ↔ ∃ k, j' k = a') : mark j a = mark j' a' :=
  decide_eq_decide.2 h

variable (θ : GroupInvolution G)

/-- The Hamiltonian algebra `Z` is the contraction of `X`, twisted at the factors `j k`, along the
pairs `(i k, j k)`. -/
def IsTwistedContraction (X : HamiltonianAlgebra fun _ : α ↦ G) (i j : κ → α) (e : β → α)
    (Z : HamiltonianAlgebra fun _ : β ↦ G) : Prop :=
  IsContraction (twist θ X (mark j)) i j e Z

variable {θ} {X X' : HamiltonianAlgebra fun _ : α ↦ G} {i j : κ → α} {e : β → α}
  {Z Z' : HamiltonianAlgebra fun _ : β ↦ G}

/-- An injective pairing leaves the first factors and the factors left unmarked. -/
theorem mark_of_injective (he : Function.Injective (Sum.elim e (Sum.elim i j))) :
    (∀ k, mark j (i k) = false) ∧ ∀ b, mark j (e b) = false :=
  ⟨fun k ↦ mark_eq_false fun l h ↦
      Sum.inl_ne_inr ((injective_pairs he) (a₁ := Sum.inl k) (a₂ := Sum.inr l) h.symm),
    fun b ↦ mark_eq_false fun k ↦ (leg_ne he b k).2.symm⟩

/-- Twisted contractions are unique up to isomorphism. -/
theorem IsTwistedContraction.isomorphic (h : IsTwistedContraction θ X i j e Z)
    (h' : IsTwistedContraction θ X i j e Z') : Z.Isomorphic Z' :=
  IsContraction.isomorphic h h'

/-- A twisted contraction of an isomorphic algebra, up to isomorphism. -/
theorem IsTwistedContraction.of_isomorphic (h : IsTwistedContraction θ X i j e Z)
    (hZ : Z.Isomorphic Z') : IsTwistedContraction θ X i j e Z' :=
  IsContraction.of_isomorphic h hZ

/-- Twisted contractions respect isomorphisms. -/
theorem IsTwistedContraction.of_isomorphic_source (h : IsTwistedContraction θ X i j e Z)
    (hX : X'.Isomorphic X) : IsTwistedContraction θ X' i j e Z :=
  IsContraction.of_isomorphic_source h (isomorphic_twist θ hX _)

/-- Relabelling a twisted contraction. -/
theorem IsTwistedContraction.reindex (h : IsTwistedContraction θ X i j e Z) (τ : β' ≃ β) :
    IsTwistedContraction θ X i j (e ∘ τ) (Z.reindex τ) :=
  IsContraction.reindex h τ

/-- Contracting a relabelled algebra. -/
theorem isTwistedContraction_reindex_iff (σ : α' ≃ α) {i j : κ → α'} {e : β → α'} :
    IsTwistedContraction θ (X.reindex σ) i j e Z ↔
      IsTwistedContraction θ X (σ ∘ i) (σ ∘ j) (σ ∘ e) Z := by
  unfold IsTwistedContraction
  rw [show mark j = mark (σ ∘ j) ∘ σ from funext fun a ↦ mark_congr
    (exists_congr fun k ↦ σ.injective.eq_iff.symm), ← twist_reindex, isContraction_reindex_iff]

/-- The pairs of a twisted contraction may be relabelled. -/
theorem IsTwistedContraction.comp_equiv {l : Type} (h : IsTwistedContraction θ X i j e Z)
    (ε : l ≃ κ) : IsTwistedContraction θ X (i ∘ ε) (j ∘ ε) e Z := by
  unfold IsTwistedContraction
  rw [show mark (j ∘ ε) = mark j from funext fun a ↦
    mark_congr (ε.surjective.exists (p := fun k ↦ j k = a)).symm]
  exact IsContraction.comp_equiv h ε

/-- Contracting no pair of a reduced algebra relabels it. -/
theorem isTwistedContraction_isEmpty [IsEmpty κ] (X : HamiltonianAlgebra fun _ : α ↦ G)
    [IsReduced X.carrier] (i j : κ → α) (σ : β ≃ α) :
    IsTwistedContraction θ X i j σ (X.reindex σ) :=
  IsContraction.of_isomorphic_source (isContraction_isEmpty X i j σ)
    (twist_of_eq_false θ X fun _ ↦ mark_eq_false fun k ↦ isEmptyElim k)

/-- A twisted contraction is reduced. -/
theorem IsTwistedContraction.isReduced (h : IsTwistedContraction θ X i j e Z) :
    IsReduced Z.carrier :=
  IsContraction.isReduced h

/-- The twisted contraction of the first factor of a product. -/
theorem IsTwistedContraction.prod_left {Z : HamiltonianAlgebra fun _ : γ ↦ G} {e : γ → α}
    (h : IsTwistedContraction θ X i j e Z) (Y : HamiltonianAlgebra fun _ : β ↦ G)
    [IsReduced Y.carrier] [Algebra.FiniteType ℂ Y.carrier] :
    IsTwistedContraction θ (prod X Y) (Sum.inl ∘ i) (Sum.inl ∘ j) (Sum.map e id) (prod Z Y) := by
  refine IsContraction.of_isomorphic_source (IsContraction.prod_left h Y)
    (isomorphic_trans (twist_prod θ X Y _) (prod_congr ?_ (twist_of_eq_false θ Y fun b ↦
      mark_eq_false fun k ↦ Sum.inl_ne_inr)))
  rw [show mark (Sum.inl ∘ j) ∘ (Sum.inl : α → α ⊕ β) = mark j from funext fun a ↦ mark_congr
    (exists_congr fun k ↦ Sum.inl_injective.eq_iff)]
  exact isomorphic_refl _

/-- The twisted contraction of the second factor of a product. -/
theorem IsTwistedContraction.prod_right {Z : HamiltonianAlgebra fun _ : γ ↦ G} {e : γ → α}
    (h : IsTwistedContraction θ X i j e Z) (Y : HamiltonianAlgebra fun _ : β ↦ G)
    [IsReduced Y.carrier] [Algebra.FiniteType ℂ Y.carrier] :
    IsTwistedContraction θ (prod Y X) (Sum.inr ∘ i) (Sum.inr ∘ j) (Sum.map id e) (prod Y Z) := by
  refine IsTwistedContraction.of_isomorphic ?_ (isomorphic_symm (prod_comm Y Z))
  refine IsTwistedContraction.of_isomorphic_source ?_ (prod_comm Y X)
  rw [isTwistedContraction_reindex_iff]
  have h' := (h.prod_left Y).reindex (Equiv.sumComm β γ)
  rwa [show (Equiv.sumComm β α) ∘ Sum.map id e = Sum.map e id ∘ (Equiv.sumComm β γ) from
    funext fun x ↦ by cases x <;> rfl]

/-- Either factor of a pair may be twisted. -/
theorem IsTwistedContraction.swap (he : Function.Injective (Sum.elim e (Sum.elim i j)))
    (h : IsTwistedContraction θ X i j e Z) : IsTwistedContraction θ X j i e Z := by
  have hij : ∀ k, i k ≠ j k := fun k hk ↦
    Sum.inl_ne_inr ((injective_pairs he) (a₁ := Sum.inl k) (a₂ := Sum.inr k) hk)
  have hei : ∀ b, mark i (e b) = false := fun b ↦ mark_eq_false fun k ↦ (leg_ne he b k).1.symm
  refine IsContraction.swap (IsContraction.of_isomorphic (h.twist_congr θ (s := fun _ ↦ false)
    (fun k ↦ ?_) fun b ↦ ?_) (twist_of_eq_false θ Z fun _ ↦ rfl)) hij
  · rw [mark_apply, mark_apply, (mark_of_injective he).1, mark_eq_false (j := i) (a := j k)
      fun l h ↦
      Sum.inl_ne_inr ((injective_pairs he) (a₁ := Sum.inl l) (a₂ := Sum.inr k) h)]
    rfl
  · rw [(mark_of_injective he).2, hei]
    rfl

section

variable [Algebra.Smooth ℂ G.functions] {μ : G.functions →ₗ[ℂ] ℂ}

/-- Twisted contractions exist. -/
theorem exists_isTwistedContraction (θ : GroupInvolution G)
    {X : HamiltonianAlgebra fun _ : α ↦ G}
    (he : Function.Injective (Sum.elim e (Sum.elim i j))) :
    ∃ Z, IsTwistedContraction θ X i j e Z :=
  exists_isContraction he

/-- A twisted contraction of a finitely generated algebra is finitely generated. -/
theorem IsTwistedContraction.finiteType [Finite κ] [Algebra.FiniteType ℂ X.carrier]
    (hμ : IsNormalizedIntegral μ) (hij : Function.Injective (Sum.elim i j))
    (h : IsTwistedContraction θ X i j e Z) : Algebra.FiniteType ℂ Z.carrier :=
  IsContraction.finiteType hμ hij h

/-- Twisted contraction in stages. -/
theorem IsTwistedContraction.stages [Finite κ] [Finite κ'] (hμ : IsNormalizedIntegral μ)
    (he : Function.Injective (Sum.elim e (Sum.elim i j))) {i' j' : κ' → β} {e' : γ → β}
    (he' : Function.Injective (Sum.elim e' (Sum.elim i' j')))
    {W : HamiltonianAlgebra fun _ : γ ↦ G}
    (hZ : IsTwistedContraction θ X i j e Z) (hW : IsTwistedContraction θ Z i' j' e' W) :
    IsTwistedContraction θ X (Sum.elim i (e ∘ i')) (Sum.elim j (e ∘ j')) (e ∘ e') W := by
  obtain ⟨hi, hl⟩ := mark_of_injective he
  have hall := injective_stages he he'
  have heinj : Function.Injective e := he.comp Sum.inl_injective
  refine (hZ.twist_congr θ (s := mark j') (fun k ↦ ?_) fun b ↦ ?_).stages hμ he he' hW
  · rw [hi, mark_apply, show j k = Sum.elim j (e ∘ j') (Sum.inl k) from rfl, mark_apply,
      show i k = Sum.elim i (e ∘ i') (Sum.inl k) from rfl, (mark_of_injective hall).1]
    rfl
  · rw [hl, Bool.false_xor]
    refine mark_congr ⟨?_, fun ⟨k, hk⟩ ↦ ⟨Sum.inr k, congrArg e hk⟩⟩
    rintro ⟨k | k, hk⟩
    · exact absurd hk (leg_ne he b k).2.symm
    · exact ⟨k, heinj hk⟩

omit [Algebra.Smooth ℂ G.functions] in
/-- A twist of a tame algebra is tame. -/
theorem IsTame.twist {P : HamiltonianAlgebra fun _ : α ↦ G} (hP : IsTame P) (t : α → Bool) :
    IsTame (MooreTachikawa.twist θ P t) := by
  have key : ∀ (φ : P.carrier →ₗ[ℂ] ℂ) (c : α → G.LieAlg → ℂ),
      (∀ a ξ, φ (((MooreTachikawa.twist θ P t).action a).comoment ξ) = c a ξ) →
        ∀ a ξ, φ ((P.action a).comoment ξ) = c a (cond (t a) (θ.lie ξ) ξ) := fun φ c h a ξ ↦ by
    rw [← h a, twistIf_comoment, cond_involutive _ θ.lie_lie]
  refine fun χ v hv hμ f hf ↦ hP χ v hv (key v (fun _ _ ↦ 0) hμ) f fun χ' hχ' ↦
    hf χ' fun a ξ ↦ ?_
  rw [twistIf_comoment]
  exact hχ' a _

omit [Algebra.Smooth ℂ G.functions] in
/-- A twist of an algebra with a tame cover has one. -/
theorem HasTameCover.twist (θ : GroupInvolution G) {X : HamiltonianAlgebra fun _ : α ↦ G}
    (hX : HasTameCover X) (t : α → Bool) : HasTameCover (MooreTachikawa.twist θ X t) := by
  obtain ⟨δ, ν, hδ, hν, P, i, j, e, h₁, h₂, h₃, h₄, h₅⟩ := hX
  let t' : δ → Bool := Function.extend e t fun _ ↦ false
  have ht : ∀ k, t' (i k) = false ∧ t' (j k) = false := fun k ↦
    ⟨Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ (leg_ne h₄ a k).1 ha,
      Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ (leg_ne h₄ a k).2 ha⟩
  have h := h₅.twist θ t' fun k ↦ (ht k).1.trans (ht k).2.symm
  have he : Function.Injective e := h₄.comp Sum.inl_injective
  rw [show t' ∘ e = t from funext fun a ↦ he.extend_apply t (fun _ ↦ false) a] at h
  exact ⟨δ, ν, hδ, hν, _, i, j, e, ⟨h₁.1.twist t', h₁.2⟩, h₂, h₃, h₄, h⟩

/-- A twisted contraction of an algebra with a tame cover has one. -/
theorem HasTameCover.twistedContract [Finite κ] (hμ : IsNormalizedIntegral μ)
    {X : HamiltonianAlgebra fun _ : α ↦ G} (hX : HasTameCover X) {e : β → α}
    (he : Function.Injective (Sum.elim e (Sum.elim i j)))
    (h : IsTwistedContraction θ X i j e Z) : HasTameCover Z :=
  (hX.twist θ _).contract hμ he h

end

end GarsideBaxter.MooreTachikawa
