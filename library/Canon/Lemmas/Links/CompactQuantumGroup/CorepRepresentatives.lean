import Canon.Lemmas.Links.CompactQuantumGroup.Equivalence
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.CorepIso
import Canon.Published.CompactQuantumGroup.RepresentativeSystem
import Canon.QuantumGroup.Corepresentation

/-!
# Representatives of the irreducible corepresentations in the category of corepresentations

The irreducible corepresentations of a compact matrix quantum group are given by matrices or as
objects of the category of unitary corepresentations. A family of objects represents the classes of
irreducible corepresentations exactly when its members are irreducible, no two of them are
isomorphic, and every irreducible object is isomorphic to a member.

* `Published.CompactQuantumGroup.isRepresentativeSystem_mat_iff`: the two descriptions agree.
* `Published.CompactQuantumGroup.nonempty_iso_trivial_of_exists_hom`: a labelling by the natural
  numbers in which `u (k + 2)` occurs in `u (k + 1) ⊗ u 1` begins with the trivial corepresentation.
-/

open Matrix FreeOrth CategoryTheory CompactMatrixQuantumGroup Published.QuantumGroup

universe u

namespace Published.CompactQuantumGroup

variable {n : ℕ} {G : CompactMatrixQuantumGroup.{u} n}

/-- Two unitary corepresentations are isomorphic exactly when their matrices are unitarily
equivalent. -/
theorem nonempty_iso_iff_isUnitarilyEquivalent {V W : UnitaryCorep G} :
    Nonempty (V ≅ W) ↔ IsUnitarilyEquivalent V.mat W.mat := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨U, hU, h₁, h₂⟩ := exists_unitary_intertwiner V.mat_mem_unitary W.mat_mem_unitary
      (T := UnitaryCorep.Hom.matrix e.hom) e.hom.2 (S := UnitaryCorep.Hom.matrix e.inv)
      (congrArg UnitaryCorep.Hom.matrix e.hom_inv_id)
      (congrArg UnitaryCorep.Hom.matrix e.inv_hom_id)
    exact ⟨U, h₁, h₂, hU⟩
  · rintro ⟨U, h₁, h₂, hU⟩
    exact ⟨isoOfUnitary U hU h₁ h₂⟩

/-- A unitary corepresentation is irreducible exactly when its matrix is. -/
theorem isIrreducible_iff_isIrreducibleMatrix {V : UnitaryCorep G} :
    V.IsIrreducible ↔ IsIrreducibleMatrix V.mat := by
  refine and_congr Nat.pos_iff_ne_zero.symm ⟨fun h T hT => ?_, fun h f => ?_⟩
  · obtain ⟨c, hc⟩ := h ⟨T, hT⟩
    exact ⟨c, congrArg UnitaryCorep.Hom.matrix hc⟩
  · obtain ⟨c, hc⟩ := h f.1 f.2
    exact ⟨c, UnitaryCorep.hom_ext hc⟩

/-- A family of unitary corepresentations represents the classes of irreducible ones exactly when
its members are irreducible, no two of them are isomorphic, and every irreducible corepresentation
is isomorphic to a member. -/
theorem isRepresentativeSystem_mat_iff {ι : Type*} {u : ι → UnitaryCorep G} :
    IsRepresentativeSystem G.comul (fun x => (u x).mat) ↔
      (∀ x, (u x).IsIrreducible) ∧ (Pairwise fun x y => IsEmpty (u x ≅ u y)) ∧
        ∀ V : UnitaryCorep G, V.IsIrreducible → ∃ x, Nonempty (V ≅ u x) := by
  simp only [isIrreducible_iff_isIrreducibleMatrix, ← not_nonempty_iff,
    nonempty_iso_iff_isUnitarilyEquivalent]
  constructor
  · rintro ⟨⟨-, h₁, h₂⟩, h₃⟩
    exact ⟨h₁, h₂, fun V hV => h₃ ⟨V.mat_mem_unitary, V.comul_mat⟩ hV⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨fun x => ⟨(u x).mat_mem_unitary, (u x).comul_mat⟩, h₁, h₂⟩,
      fun {m v} hv hi => h₃ ⟨m, v, hv.mem_unitary, hv.comul_apply⟩ hi⟩

/-- **Schur's lemma.** Two irreducible unitary corepresentations with a nonzero intertwiner are
isomorphic. -/
theorem nonempty_iso_of_ne_zero {V W : UnitaryCorep G} (hV : V.IsIrreducible)
    (hW : W.IsIrreducible) {f : V ⟶ W} (hf : f ≠ 0) : Nonempty (V ≅ W) :=
  nonempty_iso_iff_isUnitarilyEquivalent.2 (isUnitarilyEquivalent_of_ne_zero V.mat_mem_unitary
    W.mat_mem_unitary (isIrreducible_iff_isIrreducibleMatrix.1 hV)
    (isIrreducible_iff_isIrreducibleMatrix.1 hW) f.2 fun h => hf (UnitaryCorep.hom_ext h))

/-- The trivial corepresentation is irreducible. -/
theorem isIrreducible_trivial : (UnitaryCorep.trivial G).IsIrreducible := by
  refine ⟨Nat.one_ne_zero, fun f => ?_⟩
  let T : Matrix (Fin 1) (Fin 1) ℂ := UnitaryCorep.Hom.matrix f
  refine ⟨T 0 0, UnitaryCorep.hom_ext (show T = T 0 0 • 1 from Matrix.ext fun i j => ?_)⟩
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one]

/-- Let `u 0, u 1, …` represent the classes of irreducible corepresentations. If `u (k + 2)` occurs
in `u (k + 1) ⊗ u 1` for every `k`, then `u 0` is trivial, since a trivial `u (k + 1)` would make
`u (k + 2)` isomorphic to `u 1`. -/
theorem nonempty_iso_trivial_of_exists_hom {u : ℕ → UnitaryCorep G}
    (hu : IsRepresentativeSystem G.comul fun k => (u k).mat)
    (h : ∀ k, ∃ f : u (k + 2) ⟶ (u (k + 1)).tensor (u 1), f ≠ 0) :
    Nonempty (u 0 ≅ UnitaryCorep.trivial G) := by
  obtain ⟨h₁, h₂, h₃⟩ := isRepresentativeSystem_mat_iff.1 hu
  obtain ⟨_ | k, ⟨e⟩⟩ := h₃ _ isIrreducible_trivial
  · exact ⟨e.symm⟩
  · obtain ⟨f, hf⟩ := h k
    let i : (u (k + 1)).tensor (u 1) ≅ u 1 :=
      MonoidalCategory.tensorIso e.symm (Iso.refl (u 1)) ≪≫ MonoidalCategory.leftUnitor (u 1)
    obtain ⟨j⟩ := nonempty_iso_of_ne_zero (h₁ (k + 2)) (h₁ 1) (f := f ≫ i.hom) fun h0 =>
      hf (by rw [← Category.comp_id f, ← i.hom_inv_id, ← Category.assoc, h0, Limits.zero_comp])
    exact ((h₂ (by omega : k + 2 ≠ 1)).false j).elim

end Published.CompactQuantumGroup
