import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.Lemmas.Port.CharacterVariety.CharacterRigidity.GenericPoint
import Canon.Lemmas.Port.Combinatorics.SurfaceWord.Abelianization

/-!
# Surface groups

`Port.CharacterVariety.CharacterRigidity.SurfaceGroup g` is the group of `g` pairs of generators
with one relation, the product of their commutators.  The official predicate `IsSurfaceGroup` says
that a group is isomorphic to such a group of genus at least two.

## Main results

* `Published2.Links.CharacterVariety.existsUnique_surfaceGroup_equiv`: the two standard groups of
  genus `g` are the same.
* `Published2.Links.CharacterVariety.isSurfaceGroup_iff`: the official predicate in terms of the
  groups of the proofs.
* `Published2.Links.CharacterVariety.isSurfaceGroup_surfaceGroup_iff`: the genera for which the
  group of the proofs is an official surface group.
-/

open Port.CharacterVariety Port.SurfaceWord

namespace Published2.Links.CharacterVariety

/-- The pairs of generators of a surface group, listed in two ways. -/
private def pairs (g : ℕ) : Fin g × Fin 2 ≃ Fin g ⊕ Fin g where
  toFun p := ![Sum.inl p.1, Sum.inr p.1] p.2
  invFun := Sum.elim (fun i => (i, 0)) fun i => (i, 1)
  left_inv := by rintro ⟨i, j⟩; fin_cases j <;> rfl
  right_inv := by rintro (i | i) <;> rfl

/-- **The standard surface groups.**  For every genus `g` exactly one isomorphism carries the
standard generators of the surface group of the proofs to the official ones. -/
theorem existsUnique_surfaceGroup_equiv (g : ℕ) :
    ∃! e : CharacterRigidity.SurfaceGroup g ≃* SurfaceGroup g, ∀ i,
      e (PresentedGroup.of (i, 0)) = PresentedGroup.of (Sum.inl i) ∧
        e (PresentedGroup.of (i, 1)) = PresentedGroup.of (Sum.inr i) := by
  have h : FreeGroup.freeGroupCongr (pairs g) '' {orientableWord g} =
      {SurfaceGroup.relator g} := by
    simp [pairs, orientableWord, SurfaceGroup.relator, map_list_prod, List.map_ofFn,
      Function.comp_def, commutatorElement_def]
  have key : ∃ e : CharacterRigidity.SurfaceGroup g ≃* PresentedGroup {SurfaceGroup.relator g},
      ∀ x, e (PresentedGroup.of x) = PresentedGroup.of (pairs g x) :=
    h ▸ ⟨PresentedGroup.equivPresentedGroup _ (pairs g), fun x => rfl⟩
  obtain ⟨e, he⟩ := key
  refine ⟨e, fun i => ⟨he (i, 0), he (i, 1)⟩, fun f hf => ?_⟩
  refine MulEquiv.toMonoidHom_injective (PresentedGroup.ext fun ⟨i, j⟩ => ?_)
  fin_cases j
  · exact (hf i).1.trans (he (i, 0)).symm
  · exact (hf i).2.trans (he (i, 1)).symm

/-- **Surface groups.**  A group is an official surface group exactly when it is isomorphic to a
surface group of the proofs of genus at least two. -/
theorem isSurfaceGroup_iff (π : Type*) [Group π] :
    IsSurfaceGroup π ↔ ∃ g : ℕ, 2 ≤ g ∧ Nonempty (π ≃* CharacterRigidity.SurfaceGroup g) := by
  refine exists_congr fun g => and_congr_right fun _ => ?_
  obtain ⟨e, -⟩ := existsUnique_surfaceGroup_equiv g
  exact ⟨fun ⟨f⟩ => ⟨f.trans e.symm⟩, fun ⟨f⟩ => ⟨f.trans e⟩⟩

/-- **The genus.**  The surface group of the proofs of genus `g` is an official surface group
exactly when `g` is at least two. -/
theorem isSurfaceGroup_surfaceGroup_iff (g : ℕ) :
    IsSurfaceGroup (CharacterRigidity.SurfaceGroup g) ↔ 2 ≤ g := by
  rw [isSurfaceGroup_iff]
  refine ⟨fun ⟨h, hh, ⟨e⟩⟩ => ?_, fun h => ⟨g, h, ⟨MulEquiv.refl _⟩⟩⟩
  obtain ⟨a⟩ := nonempty_addEquiv_abelianization_orientableWord g
  obtain ⟨b⟩ := nonempty_addEquiv_abelianization_orientableWord h
  have key := (a.symm.trans ((MulEquiv.toAdditive e.abelianizationCongr).trans
    b)).toIntLinearEquiv.finrank_eq
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at key
  omega

end Published2.Links.CharacterVariety
