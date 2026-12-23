/-
Reductions with the second factor of each pair twisted.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.FieldTheory.Product
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.FieldTheory.Stages
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Twisted

/-!
# Twisted reductions

For an involution `θ` of the group a twisted reduction glues the factor `i k` to the factor `j k`
read through `θ`, the zero fibre of the moment maps being taken scheme-theoretically.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.IsTwistedReduction θ X i j e Z`: the twisted reduction.

## Main results

* `FurtherTheory.GinzburgKazhdan.IsTwistedReduction.stages`: reduction in stages.
-/

noncomputable section

open RightComodule GarsideBaxter.MooreTachikawa
open scoped Classical

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {α α' β β' γ κ κ' : Type} (θ : GroupInvolution G)

/-- Twists commute with reduction along pairs of which both or neither factor is twisted. -/
theorem IsReduction.twist {X : HamiltonianAlgebra fun _ : α ↦ G}
    {Z : HamiltonianAlgebra fun _ : β ↦ G} {i j : κ → α} {e : β → α}
    (h : IsReduction X i j e Z) (t : α → Bool) (ht : ∀ k, t (i k) = t (j k)) :
    IsReduction (GarsideBaxter.MooreTachikawa.twist θ X t) i j e
      (GarsideBaxter.MooreTachikawa.twist θ Z (t ∘ e)) := by
  obtain ⟨π, hπ⟩ := h
  have hI := pairIdeal_twist θ X t ht
  have hS := pairInvariants_twist θ X t ht
  let φ : pairInvariants (GarsideBaxter.MooreTachikawa.twist θ X t) i j →ₐ[ℂ]
      pairInvariants X i j :=
    Subalgebra.inclusion (S := pairInvariants (GarsideBaxter.MooreTachikawa.twist θ X t) i j) hS.le
  have hv : ∀ z, (φ z : X.carrier) = z := fun z ↦ Subalgebra.coe_inclusion (h := hS.le) z
  have hφ : Function.Surjective φ := fun z ↦ ⟨⟨z.1, hS.ge z.2⟩, Subtype.ext (hv _)⟩
  refine ⟨π.comp φ, ⟨hπ.isInvariantQuotient.1.comp hφ, fun x ↦
    (hπ.isInvariantQuotient.2 (φ x)).trans (by rw [hv, hI])⟩, fun x y ↦ ?_, fun b g x ↦ ?_,
    fun b ξ ↦ ?_⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.bracket (φ x) (φ y)
    obtain ⟨r, rfl⟩ := hφ r
    rw [hv, hv, hv] at hr
    exact ⟨r, hr, hr'⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.act b (cond (t (e b)) (θ.point g) g) (φ x)
    obtain ⟨r, rfl⟩ := hφ r
    rw [hv, hv] at hr
    exact ⟨r, hr.trans (DFunLike.congr_fun (twistIf_act ..) _).symm,
      hr'.trans (DFunLike.congr_fun (twistIf_act ..) _).symm⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.comoment b (cond (t (e b)) (θ.lie ξ) ξ)
    obtain ⟨r, rfl⟩ := hφ r
    rw [hv] at hr
    exact ⟨r, hr.trans (twistIf_comoment ..).symm, hr'.trans (twistIf_comoment ..).symm⟩

/-- Reduction only depends on how the twists of the two factors of each pair differ. -/
theorem IsReduction.twist_congr {X : HamiltonianAlgebra fun _ : α ↦ G}
    {Z : HamiltonianAlgebra fun _ : β ↦ G} {i j : κ → α} {e : β → α} {t t' : α → Bool}
    (h : IsReduction (GarsideBaxter.MooreTachikawa.twist θ X t) i j e Z)
    (ht : ∀ k, (t (i k) ^^ t' (i k)) = (t (j k) ^^ t' (j k))) {s : β → Bool}
    (hs : ∀ b, (t (e b) ^^ t' (e b)) = s b) :
    IsReduction (GarsideBaxter.MooreTachikawa.twist θ X t') i j e
      (GarsideBaxter.MooreTachikawa.twist θ Z s) := by
  have h' := IsReduction.of_isomorphic_source (h.twist θ (fun a ↦ t a ^^ t' a) ht)
    (isomorphic_symm (twist_twist θ X t fun a ↦ t a ^^ t' a))
  have he : (fun a ↦ t a ^^ (t a ^^ t' a)) = t' :=
    funext fun a ↦ by cases t a <;> cases t' a <;> rfl
  rw [he, show (fun a ↦ t a ^^ t' a) ∘ e = s from funext hs] at h'
  exact h'

/-- The Hamiltonian algebra `Z` is the reduction of `X`, twisted at the factors `j k`, along the
pairs `(i k, j k)`. -/
def IsTwistedReduction (X : HamiltonianAlgebra fun _ : α ↦ G) (i j : κ → α) (e : β → α)
    (Z : HamiltonianAlgebra fun _ : β ↦ G) : Prop :=
  IsReduction (twist θ X (mark j)) i j e Z

variable {θ} {X X' : HamiltonianAlgebra fun _ : α ↦ G} {i j : κ → α} {e : β → α}
  {Z Z' : HamiltonianAlgebra fun _ : β ↦ G}

/-- Twisted reductions are unique up to isomorphism. -/
theorem IsTwistedReduction.isomorphic (h : IsTwistedReduction θ X i j e Z)
    (h' : IsTwistedReduction θ X i j e Z') : Z.Isomorphic Z' :=
  IsReduction.isomorphic h h'

/-- A twisted reduction of an isomorphic algebra, up to isomorphism. -/
theorem IsTwistedReduction.of_isomorphic (h : IsTwistedReduction θ X i j e Z)
    (hZ : Z.Isomorphic Z') : IsTwistedReduction θ X i j e Z' :=
  IsReduction.of_isomorphic h hZ

/-- Twisted reductions respect isomorphisms. -/
theorem IsTwistedReduction.of_isomorphic_source (h : IsTwistedReduction θ X i j e Z)
    (hX : X'.Isomorphic X) : IsTwistedReduction θ X' i j e Z :=
  IsReduction.of_isomorphic_source h (isomorphic_twist θ hX _)

/-- Relabelling a twisted reduction. -/
theorem IsTwistedReduction.reindex (h : IsTwistedReduction θ X i j e Z) (τ : β' ≃ β) :
    IsTwistedReduction θ X i j (e ∘ τ) (Z.reindex τ) :=
  IsReduction.reindex h τ

/-- Reducing a relabelled algebra. -/
theorem isTwistedReduction_reindex_iff (σ : α' ≃ α) {i j : κ → α'} {e : β → α'} :
    IsTwistedReduction θ (X.reindex σ) i j e Z ↔
      IsTwistedReduction θ X (σ ∘ i) (σ ∘ j) (σ ∘ e) Z := by
  unfold IsTwistedReduction
  rw [show mark j = mark (σ ∘ j) ∘ σ from funext fun a ↦ mark_congr
    (exists_congr fun k ↦ σ.injective.eq_iff.symm), ← twist_reindex, isReduction_reindex_iff]

/-- The pairs of a twisted reduction may be relabelled. -/
theorem IsTwistedReduction.comp_equiv {l : Type} (h : IsTwistedReduction θ X i j e Z)
    (ε : l ≃ κ) : IsTwistedReduction θ X (i ∘ ε) (j ∘ ε) e Z := by
  unfold IsTwistedReduction
  rw [show mark (j ∘ ε) = mark j from funext fun a ↦
    mark_congr (ε.surjective.exists (p := fun k ↦ j k = a)).symm]
  exact IsReduction.comp_equiv h ε

/-- Reducing along no pair relabels the algebra. -/
theorem isTwistedReduction_isEmpty [IsEmpty κ] (X : HamiltonianAlgebra fun _ : α ↦ G)
    (i j : κ → α) (σ : β ≃ α) :
    IsTwistedReduction θ X i j σ (X.reindex σ) :=
  IsReduction.of_isomorphic_source (isReduction_isEmpty X i j σ)
    (twist_of_eq_false θ X fun _ ↦ mark_eq_false fun k ↦ isEmptyElim k)

/-- The twisted reduction of the first factor of a product. -/
theorem IsTwistedReduction.prod_left {Z : HamiltonianAlgebra fun _ : γ ↦ G} {e : γ → α}
    (h : IsTwistedReduction θ X i j e Z) (Y : HamiltonianAlgebra fun _ : β ↦ G) :
    IsTwistedReduction θ (prod X Y) (Sum.inl ∘ i) (Sum.inl ∘ j) (Sum.map e id) (prod Z Y) := by
  refine IsReduction.of_isomorphic_source (IsReduction.prod_left h Y)
    (isomorphic_trans (twist_prod θ X Y _) (prod_congr ?_ (twist_of_eq_false θ Y fun b ↦
      mark_eq_false fun k ↦ Sum.inl_ne_inr)))
  rw [show mark (Sum.inl ∘ j) ∘ (Sum.inl : α → α ⊕ β) = mark j from funext fun a ↦ mark_congr
    (exists_congr fun k ↦ Sum.inl_injective.eq_iff)]
  exact isomorphic_refl _

/-- The twisted reduction of the second factor of a product. -/
theorem IsTwistedReduction.prod_right {Z : HamiltonianAlgebra fun _ : γ ↦ G} {e : γ → α}
    (h : IsTwistedReduction θ X i j e Z) (Y : HamiltonianAlgebra fun _ : β ↦ G) :
    IsTwistedReduction θ (prod Y X) (Sum.inr ∘ i) (Sum.inr ∘ j) (Sum.map id e) (prod Y Z) := by
  refine IsTwistedReduction.of_isomorphic ?_ (isomorphic_symm (prod_comm Y Z))
  refine IsTwistedReduction.of_isomorphic_source ?_ (prod_comm Y X)
  rw [isTwistedReduction_reindex_iff]
  have h' := (h.prod_left Y).reindex (Equiv.sumComm β γ)
  rwa [show (Equiv.sumComm β α) ∘ Sum.map id e = Sum.map e id ∘ (Equiv.sumComm β γ) from
    funext fun x ↦ by cases x <;> rfl]

section

variable [Algebra.Smooth ℂ G.functions] {μ : G.functions →ₗ[ℂ] ℂ}

/-- Twisted reductions exist. -/
theorem exists_isTwistedReduction (θ : GroupInvolution G)
    {X : HamiltonianAlgebra fun _ : α ↦ G}
    (he : Function.Injective (Sum.elim e (Sum.elim i j))) :
    ∃ Z, IsTwistedReduction θ X i j e Z :=
  exists_isReduction he

/-- A twisted reduction of a finitely generated algebra is finitely generated. -/
theorem IsTwistedReduction.finiteType [Finite κ] [Algebra.FiniteType ℂ X.carrier]
    (hμ : IsNormalizedIntegral μ) (hij : Function.Injective (Sum.elim i j))
    (h : IsTwistedReduction θ X i j e Z) : Algebra.FiniteType ℂ Z.carrier :=
  IsReduction.finiteType hμ hij h

/-- Twisted reduction in stages. -/
theorem IsTwistedReduction.stages [Finite κ] [Finite κ'] (hμ : IsNormalizedIntegral μ)
    (he : Function.Injective (Sum.elim e (Sum.elim i j))) {i' j' : κ' → β} {e' : γ → β}
    (he' : Function.Injective (Sum.elim e' (Sum.elim i' j')))
    {W : HamiltonianAlgebra fun _ : γ ↦ G}
    (hZ : IsTwistedReduction θ X i j e Z) (hW : IsTwistedReduction θ Z i' j' e' W) :
    IsTwistedReduction θ X (Sum.elim i (e ∘ i')) (Sum.elim j (e ∘ j')) (e ∘ e') W := by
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

end

end FurtherTheory.GinzburgKazhdan
