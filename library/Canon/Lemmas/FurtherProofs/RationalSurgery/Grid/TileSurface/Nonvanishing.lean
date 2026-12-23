/-
Lemmas only: a nonzero signed count of top states gives hat homology in the greatest grading.
-/
import Canon.KnotFloer.HatHomology
import Canon.Lemmas.Grid.EulerCharacteristicKnot
import Mathlib.RingTheory.LocalRing.Defs

/-!
# Nonvanishing from layers of tiles

A *top family* (`Grid.Diagram.IsTopFamily`) of an Alexander grading `s` is a set of forbidden
cells with a set of states, reached from the decorations and the states of grading `s` by finitely
many layers of tiles.  If its signed count of states is not zero, the tilde homology is not zero
in grading `s`, so neither is the hat homology in some grading at least `s`.

With the bound of a tiled surface this gives the greatest grading of hat homology: a tiled surface
of `R` tiles with `R - n + 1 = 2 g` and a top family of grading `g` of nonzero count make `g` the
greatest grading of nonzero hat homology, on every diagram of the knot
(`Grid.Diagram.IsTiling.isGreatest_nontrivial_hatHomology`).
-/

open scoped DirectSum

namespace FurtherProofs.RationalSurgery

/-- A direct sum of abelian groups is nontrivial exactly if one of them is. -/
theorem DirectSum.nontrivial_iff_exists {ι : Type*} [DecidableEq ι] (β : ι → Type*)
    [∀ i, AddCommGroup (β i)] : Nontrivial (⨁ i, β i) ↔ ∃ i, Nontrivial (β i) := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    refine not_subsingleton (⨁ i, β i) ⟨fun a b => DFinsupp.ext fun i => ?_⟩
    exact (hc i).elim _ _
  · rintro ⟨i, hi⟩
    exact (DirectSum.of_injective (β := β) i).nontrivial

end FurtherProofs.RationalSurgery

namespace FurtherProofs.RationalSurgery.Grid.Diagram

open _root_.Grid

variable {n : ℕ} {G : Diagram n}

variable {s : ℤ}

/-- On a knot diagram the hat knot Floer group of the choice `i` is the grid homology with the
variable of column `i` set to zero. -/
theorem nonempty_hatHomology_addEquiv_gridHomology_singleton
    (hG : ∀ i j, G.comp i = G.comp j) (S : SignAssignment n) (i : Fin n) (d s : ℤ) :
    Nonempty (KnotFloer.hatHomology G S ⟨fun _ => i, fun c => by
        obtain ⟨j, rfl⟩ := G.comp_surjective c
        exact hG i j⟩ (d : ℚ) s ≃+
      G.gridHomology ℤ S.sign {i} d fun _ => (s : ℚ)) := by
  classical
  have := G.subsingleton_component_of_forall_comp_eq hG
  have hcard : Fintype.card G.Component = 1 :=
    le_antisymm (Fintype.card_le_one_iff_subsingleton.2 this)
      (Fintype.card_pos_iff.2 ⟨G.comp i⟩)
  set P := {p : ℤ × (G.Component → ℚ) //
    (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = d ∧ ∑ c, p.2 c = (s : ℚ)}
  set p₀ : P := ⟨(d, fun _ => (s : ℚ)), by rw [hcard]; norm_num, by simp [hcard]⟩
  have huniq : ∀ p : P, p = p₀ := by
    rintro ⟨⟨e, b⟩, he, hb⟩
    rw [hcard] at he
    norm_num at he
    refine Subtype.ext (Prod.ext he (funext fun c => ?_))
    rw [Fintype.sum_subsingleton _ c] at hb
    exact hb
  have himg : Finset.univ.image (fun _ : G.Component => i) = {i} := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨G.comp i, h.symm⟩⟩
  rw [← himg]
  let β : P → Type _ := fun p => KnotFloer.hatLinkHomology G S ⟨fun _ => i, fun c => by
    obtain ⟨j, rfl⟩ := G.comp_surjective c
    exact hG i j⟩ p.1.1 p.1.2
  change Nonempty ((⨁ p : P, β p) ≃+ β p₀)
  exact ⟨{
    toFun := fun f => f p₀
    invFun := fun a => DirectSum.of β p₀ a
    left_inv := fun f => DFinsupp.ext fun p => by rw [huniq p]; exact DirectSum.of_eq_same p₀ _
    right_inv := fun a => DirectSum.of_eq_same p₀ a
    map_add' := fun f g => DirectSum.add_apply f g p₀ }⟩

end FurtherProofs.RationalSurgery.Grid.Diagram
