import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Action
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.BracketGenerators
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Interface

/-!
# Symmetries of a Hamiltonian algebra from its generators

An algebra map that carries the action and the comoment map of one factor to those of another
carries the brackets with the comoments of that factor along.  So a permutation of the factors is
a symmetry as soon as an algebra map realises it on generators and respects the brackets of those
generators that are not comoments.

## Main results

* `GarsideBaxter.MooreTachikawa.map_bracket_comoment`: brackets with a comoment.
* `GarsideBaxter.MooreTachikawa.intertwines_of_generators`: a permutation from generators.
* `GarsideBaxter.MooreTachikawa.isomorphic_reindex_of_generators`: the symmetry.
-/

noncomputable section

open HopfAlgebra RightComodule
open HamiltonianAlgebra (isomorphic_iff)

namespace GarsideBaxter.MooreTachikawa

variable {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]

/-- An intertwining algebra map respects the bracket with a comoment. -/
theorem map_bracket_comoment {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {P : PoissonAlgebra ℂ A} {Q : PoissonAlgebra ℂ B} (a : HamiltonianAction P G)
    (b : HamiltonianAction Q G) {f : A →ₐ[ℂ] B} (hf : ∀ g x, f (a.act g x) = b.act g (f x))
    {ξ : G.LieAlg} (hc : f (a.comoment ξ) = b.comoment ξ) (x : A) :
    f (P.bracket (a.comoment ξ) x) = Q.bracket (f (a.comoment ξ)) (f x) := by
  have he : a.coaction.IsEquivariant b.coaction f.toLinearMap :=
    isEquivariant_of_forall_point fun g m ↦ by
      simpa only [← HamiltonianAction.act_eq_reynolds, AlgHom.toLinearMap_apply] using hf g m
  rw [hc, a.bracket_comoment_eq_infinitesimal, b.bracket_comoment_eq_infinitesimal]
  exact he.infinitesimal_apply _ _

variable {α κ : Type} {Q : HamiltonianAlgebra fun _ : α ↦ G}

/-- An algebra map that realises a permutation of the factors on generators, the brackets of the
generators other than comoments being respected, intertwines the brackets and the actions. -/
theorem intertwines_of_generators (σ : Equiv.Perm α) (τ : κ → Q.carrier)
    (hgen : Algebra.adjoin ℂ
      (Set.range (fun p : α × G.LieAlg ↦ (Q.action p.1).comoment p.2) ∪ Set.range τ) = ⊤)
    (f : Q.carrier →ₐ[ℂ] Q.carrier)
    (hc : ∀ b ξ, f ((Q.action b).comoment ξ) = (Q.action (σ b)).comoment ξ)
    (hact : ∀ b g u, f ((Q.action b).act g (τ u)) = (Q.action (σ b)).act g (f (τ u)))
    (hbr : ∀ u w, f (Q.poisson.bracket (τ u) (τ w)) = Q.poisson.bracket (f (τ u)) (f (τ w))) :
    (∀ x y, f (Q.poisson.bracket x y) = Q.poisson.bracket (f x) (f y)) ∧
      ∀ b g x, f ((Q.action b).act g x) = (Q.action (σ b)).act g (f x) := by
  classical
  have hfact : ∀ b g x, f ((Q.action b).act g x) = (Q.action (σ b)).act g (f x) := fun b g ↦
    DFunLike.congr_fun <| AlgHom.ext_of_adjoin_eq_top
      (φ₁ := f.comp ((Q.action b).act g)) (φ₂ := ((Q.action (σ b)).act g).comp f) hgen <| by
      rintro _ (⟨⟨b', ξ⟩, rfl⟩ | ⟨u, rfl⟩)
      · simp only [AlgHom.comp_apply, hc]
        by_cases h : b = b'
        · subst h
          rw [HamiltonianAction.act_comoment_adjoint, HamiltonianAction.act_comoment_adjoint, hc]
        · rw [Q.act_comoment b b' h, Q.act_comoment _ _ (σ.injective.ne h), hc]
      · exact hact b g u
  have hcom : ∀ b ξ x, f (Q.poisson.bracket ((Q.action b).comoment ξ) x) =
      Q.poisson.bracket (f ((Q.action b).comoment ξ)) (f x) := fun b ξ x ↦
    map_bracket_comoment (Q.action b) (Q.action (σ b)) (hfact b) (hc b ξ) x
  refine ⟨map_bracket_of_adjoin_eq_top _ _ f hgen ?_, hfact⟩
  rintro _ (⟨p, rfl⟩ | ⟨u, rfl⟩) y hy
  · exact hcom _ _ y
  · rcases hy with ⟨p, rfl⟩ | ⟨w, rfl⟩
    · rw [Q.poisson.bracket_swap (τ u), map_neg, hcom, ← Q.poisson.bracket_swap (f (τ u))]
    · exact hbr u w

/-- An involutive permutation of the factors that an algebra map realises on generators, the
brackets of the generators other than comoments being respected, is a symmetry. -/
theorem isomorphic_reindex_of_generators (σ : Equiv.Perm α) (hσ : ∀ b, σ (σ b) = b)
    (τ : κ → Q.carrier)
    (hgen : Algebra.adjoin ℂ
      (Set.range (fun p : α × G.LieAlg ↦ (Q.action p.1).comoment p.2) ∪ Set.range τ) = ⊤)
    (f : Q.carrier →ₐ[ℂ] Q.carrier)
    (hc : ∀ b ξ, f ((Q.action b).comoment ξ) = (Q.action (σ b)).comoment ξ)
    (hτ : ∀ u, f (f (τ u)) = τ u)
    (hact : ∀ b g u, f ((Q.action b).act g (τ u)) = (Q.action (σ b)).act g (f (τ u)))
    (hbr : ∀ u w, f (Q.poisson.bracket (τ u) (τ w)) = Q.poisson.bracket (f (τ u)) (f (τ w))) :
    Q.Isomorphic (Q.reindex σ) := by
  classical
  have hinv : f.comp f = AlgHom.id ℂ Q.carrier := AlgHom.ext_of_adjoin_eq_top hgen <| by
    rintro _ (⟨p, rfl⟩ | ⟨u, rfl⟩)
    · simp [hc, hσ]
    · simp [hτ]
  obtain ⟨hfb, hfact⟩ := intertwines_of_generators σ τ hgen f hc hact hbr
  exact isomorphic_iff.2
    ⟨AlgEquiv.ofAlgHom f f hinv hinv, hfb, fun b g a ↦ hfact b g a, fun b ξ ↦ hc b ξ⟩

end GarsideBaxter.MooreTachikawa
