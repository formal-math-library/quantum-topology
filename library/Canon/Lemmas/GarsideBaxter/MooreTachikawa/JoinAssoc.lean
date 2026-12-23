/-
Associativity of joins.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Join
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Assoc

/-!
# Associativity of joins

Joining three algebras in a row is contracting two pairs of their product, in either order.

## Main results

* `GarsideBaxter.MooreTachikawa.exists_isJoin`: joins exist.
* `GarsideBaxter.MooreTachikawa.IsJoin.assoc`: joins are associative.
-/

noncomputable section

open RightComodule TensorProduct

namespace GarsideBaxter.MooreTachikawa

variable {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions] {α β δ γ ν ω κ κ' : Type}

/-- Joins exist. -/
theorem exists_isJoin (θ : GroupInvolution G) (X : HamiltonianAlgebra fun _ : α ↦ G)
    (Y : HamiltonianAlgebra fun _ : β ↦ G) {a : α} {b : β} {e : γ → α ⊕ β}
    (he : Function.Injective (Sum.elim e (Sum.elim (fun _ : Unit ↦ Sum.inl a)
      fun _ : Unit ↦ Sum.inr b))) :
    ∃ Z, IsJoin θ X Y a b e Z :=
  exists_isTwistedContraction θ he

variable {θ : GroupInvolution G} {μ : G.functions →ₗ[ℂ] ℂ} {X : HamiltonianAlgebra fun _ : α ↦ G}
  {Y : HamiltonianAlgebra fun _ : β ↦ G} {W : HamiltonianAlgebra fun _ : δ ↦ G}
  {U : HamiltonianAlgebra fun _ : ν ↦ G} {V : HamiltonianAlgebra fun _ : ω ↦ G}
  {P Q : HamiltonianAlgebra fun _ : γ ↦ G} {a : α} {b : β} {c : β} {d : δ}
  {e : ν → α ⊕ β} {f : ω → β ⊕ δ} {u : ν} {v : ω} {g : γ → ν ⊕ δ} {h : γ → α ⊕ ω}

/-- Joins are associative: the leg of `Y` joined second on the left is the one joined first on
the right, and the legs of the outcomes agree in the triple product. -/
theorem IsJoin.assoc (hμ : IsNormalizedIntegral μ)
    [Algebra.FiniteType ℂ X.carrier]
    [Algebra.FiniteType ℂ W.carrier] [IsReduced X.carrier] [IsReduced W.carrier]
    (hU : IsJoin θ X Y a b e U) (hP : IsJoin θ U W u d g P)
    (hV : IsJoin θ Y W c d f V) (hQ : IsJoin θ X V a v h Q)
    (hu : e u = Sum.inr c) (hv : f v = Sum.inl b)
    (he : Function.Injective (Sum.elim e (Sum.elim (fun _ : Unit ↦ Sum.inl a)
      fun _ : Unit ↦ Sum.inr b)))
    (hg : Function.Injective (Sum.elim g (Sum.elim (fun _ : Unit ↦ Sum.inl u)
      fun _ : Unit ↦ Sum.inr d)))
    (hf : Function.Injective (Sum.elim f (Sum.elim (fun _ : Unit ↦ Sum.inl c)
      fun _ : Unit ↦ Sum.inr d)))
    (hh : Function.Injective (Sum.elim h (Sum.elim (fun _ : Unit ↦ Sum.inl a)
      fun _ : Unit ↦ Sum.inr v)))
    (hlegs : ∀ x, Equiv.sumAssoc α β δ ((g x).map e id) = (h x).map id f) :
    P.Isomorphic Q := by
  have h₁ := (hU.prod_left W).stages hμ (injective_prod_left he) hg hP
  have h₂ := (hV.prod_right X).stages hμ (injective_prod_right hf) hh hQ
  have h₄ : IsTwistedContraction θ ((prod X (prod Y W)).reindex (Equiv.sumAssoc α β δ))
      (Sum.elim (fun _ : Unit ↦ Sum.inl (Sum.inr c)) fun _ : Unit ↦ Sum.inl (Sum.inl a))
      (Sum.elim (fun _ : Unit ↦ Sum.inr d) fun _ : Unit ↦ Sum.inl (Sum.inr b))
      (fun x ↦ (g x).map e id) Q := by
    rw [isTwistedContraction_reindex_iff]
    convert h₂ using 1
    · funext k; rcases k with _ | _ <;> rfl
    · funext k
      rcases k with _ | _
      · rfl
      · simp [hv]
    · funext x
      exact hlegs x
  have h₅ := (IsTwistedContraction.of_isomorphic_source h₄ (prod_assoc X Y W)).comp_equiv
    (Equiv.sumComm Unit Unit)
  refine IsTwistedContraction.isomorphic (θ := θ) (X := prod (prod X Y) W) ?_ h₅
  convert h₁ using 1
  · funext k
    rcases k with _ | _
    · rfl
    · simp [hu]
  · funext k; rcases k with _ | _ <;> rfl
  · rfl

end GarsideBaxter.MooreTachikawa
