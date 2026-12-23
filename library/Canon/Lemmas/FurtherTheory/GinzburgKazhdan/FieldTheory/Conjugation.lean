/-
Gluing and field theories for conjugate involutions.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.FieldTheory.GluingAlong
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.FieldTheory.OfSequence
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.TwistConjugation

/-!
# Conjugate involutions glue alike

Let symmetric Hamiltonian algebras `A n` of `G^n` glue through an involution of the group, `A 2`
being the cotangent bundle when one leg is read through it.  The same then holds for every conjugate
involution, and for each of them there is a field theory.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_isFieldTheory_of_conjugation`: the cotangent bundle, the
  gluings and the field theory of a conjugate involution.
-/

noncomputable section

open scoped Manifold ContDiff
open CategoryTheory BordismB RightComodule HopfAlgebra GarsideBaxter.MooreTachikawa

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup}

/-- A leg read through an involution, in a relabelled algebra. -/
theorem twist_reindex_isRight (θ : GroupInvolution G) (X : HamiltonianAlgebra fun _ : Fin 2 ↦ G)
    (u : Unit ⊕ Unit ≃ Fin 2) :
    (twist θ X fun i ↦ decide (i = u (.inr ()))).reindex u =
      twist θ (X.reindex u) Sum.isRight := by
  rw [twist_reindex, show (fun i ↦ decide (i = u (.inr ()))) ∘ u = Sum.isRight from
    funext fun x ↦ by rcases x with ⟨⟩ | ⟨⟩ <;> simp]

/-- A symmetric algebra of two legs is the cotangent bundle whichever leg is read through an
involution or a conjugate of it. -/
theorem exists_isCotangent_twist {X : HamiltonianAlgebra fun _ : Fin 2 ↦ G}
    (hX : X.IsSymmetric) {θ θ' : GroupInvolution G} {g : G.Point}
    (hg : ∀ a, θ'.hom a = pointConjugation g (θ.hom a)) {u : Unit ⊕ Unit ≃ Fin 2}
    (hu : (twist θ (X.reindex u) Sum.isRight).split.IsCotangent) (j : Fin 2) :
    ∃ u' : Unit ⊕ Unit ≃ Fin 2, u' (.inr ()) = j ∧
      (twist θ' (X.reindex u') Sum.isRight).split.IsCotangent := by
  let σ := Equiv.swap (u (.inr ())) j
  have hj : (u.trans σ) (.inr ()) = j := Equiv.swap_apply_left _ _
  refine ⟨u.trans σ, hj, isCotangent_split_of_isomorphic (isomorphic_trans ?_
    (twist_reindex_isRight θ' X (u.trans σ) ▸ isomorphic_reindex
      (isomorphic_twist_of_conjugation hg X ((u.trans σ) (.inr ()))) (u.trans σ))) hu⟩
  rw [twist_reindex_isRight]
  exact isomorphic_twist θ (isomorphic_trans
    (isomorphic_reindex (isomorphic_reindex_of_isSymmetric hX σ) u) (reindex_reindex X σ u)) _

/-- Symmetric algebras `A n` that glue through an involution, `A 2` being the cotangent bundle when
one leg is read through it, glue through every conjugate involution, and give a field theory. -/
theorem exists_isFieldTheory_of_conjugation [Algebra.Smooth ℂ G.functions]
    {μ : G.functions →ₗ[ℂ] ℂ} (hμ : IsNormalizedIntegral μ) {θ θ' : GroupInvolution G} {g : G.Point}
    (hg : ∀ a, θ'.hom a = pointConjugation g (θ.hom a))
    {A : ∀ n : ℕ, HamiltonianAlgebra fun _ : Fin n ↦ G} (hA : ∀ n, 1 ≤ n → (A n).IsSymmetric)
    {u : Unit ⊕ Unit ≃ Fin 2} (hcot : (twist θ ((A 2).reindex u) Sum.isRight).split.IsCotangent)
    (hglue : ∀ m n, 1 ≤ m → 1 ≤ n → 3 ≤ m + n → ∀ (i : Fin m) (j : Fin n),
      ∃ e, IsJoinPairing i j e ∧ IsTwistedReduction θ (prod (A m) (A n)) (fun _ : Unit ↦ Sum.inl i)
        (fun _ ↦ Sum.inr j) e (A (m + n - 2))) (k : Fin 2) :
    (∃ u, (twist θ' (A 2) fun i ↦ decide (i = k)).IsCotangentAlong u) ∧
    (∀ m n, 1 ≤ m → 1 ≤ n → 3 ≤ m + n → ∀ (i : Fin m) (j : Fin n), ∃ u,
      HamiltonianAlgebra.IsGluingAlong (A m) (twist θ' (A n) fun y ↦ decide (y = j))
        (A (m + n - 2)) i j u) ∧
    ∃ Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
        fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G,
      HamiltonianAlgebra.IsFieldTheory Z False ∧
        ((∀ n, 1 ≤ n → Algebra.FiniteType ℂ (A n).carrier) →
          ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), Algebra.FiniteType ℂ (Z f).carrier) ∧
        HamiltonianAlgebra.IsCapValue Z ((A 1).reindex finOneEquiv.symm) ∧
        (∃ u, (twist θ' (A 2) fun i ↦ decide (i = k)).IsIsomorphicAlong (Z (𝟙 circle)) u) ∧
        HamiltonianAlgebra.IsPantsValue Z (A 3) := by
  obtain ⟨v, rfl, hv⟩ := exists_isCotangent_twist (hA 2 one_le_two) hg hcot k
  have hglue' : ∀ m n, 1 ≤ m → 1 ≤ n → 3 ≤ m + n → ∀ (i : Fin m) (j : Fin n), ∃ u,
      HamiltonianAlgebra.IsGluingAlong (A m) (twist θ' (A n) fun y ↦ decide (y = j))
        (A (m + n - 2)) i j u := fun m n hm hn hmn i j ↦ by
    obtain ⟨u, hu⟩ := (exists_isGluingAlong_twist_iff hμ).2 (hglue m n hm hn hmn i j)
    exact ⟨u, (isGluingAlong_congr hμ (isomorphic_twist_of_conjugation hg (A n) j)).1 hu⟩
  obtain ⟨Z, hZ, hfin, hcap, hcyl, -, hpants⟩ := exists_isFieldTheory_of_gluing hμ θ' A
    (fun n hn ↦ isomorphic_reindex_of_isSymmetric (hA n hn)) (fun m n hm hn hmn i j ↦
      (exists_isGluingAlong_twist_iff hμ).1 (hglue' m n hm hn hmn i j)) hv
  refine ⟨⟨v, ?_⟩, hglue', Z, hZ, hfin, hcap, ⟨v.symm.trans cylinderEnds, ?_⟩, hpants⟩
  · show ((twist θ' (A 2) fun i ↦ decide (i = v (.inr ()))).reindex v).split.IsCotangent
    rwa [twist_reindex_isRight]
  · rw [← twist_reindex_isRight] at hcyl
    have h := isomorphic_trans (isomorphic_reindex hcyl v.symm) (reindex_reindex _ _ _)
    refine isomorphic_trans ?_ h
    refine isomorphic_trans ?_ (isomorphic_symm (reindex_reindex _ v v.symm))
    rw [Equiv.symm_trans_self]
    exact reindex_refl _

end FurtherTheory.GinzburgKazhdan
