/-
Bare annuli born along different components commute.
-/
import Canon.Lemmas.FurtherNotions.Models.Shapes.BornShift
import Canon.Models.StatementNotions.Shapes.BareMap

/-!
# Annuli along different components

The stacks of two bare annuli along different components, in either order, may both be moved to
two annuli born at the same time, so their maps agree.

## Main results

* `Lasagna.Theory.bareMap_bareMap_of_ne`: the maps of bare annuli commute.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} (T : Knot.Tube L)
  {R : Type w} [CommRing R] {N : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)} {i j : Fin m}

/-- The stack of two bare annuli along different components has the map of two annuli born at
once. -/
theorem Theory.exists_bornTogether (A : Theory.{v} R N) (hij : i ≠ j) {ε : ℝ} (hε : 0 < ε)
    (hεi : ε < Shape.endWidth T k i) (hεj : ε < Shape.endWidth T (addPair k i) j) :
    ∃ D : Diagram (fun _ : Unit => cable T k) (cable T (addPair (addPair k i) j)),
      (∀ x, (D.ball ()).toFun x = (1 / 4 : ℝ) • x) ∧
      D.surface.HasShape T (Shape.strands k (Shape.constPath k) (Icc (1 / 4) 1) ∪
        (Shape.bornShape k i ε (1 / 2) ∪ Shape.bornShape k j ε (1 / 2))) ∧
      A.totalMap D = A.bareMap T (addPair k i) j ∘ₗ A.bareMap T k i := by
  have hε' : ε < 1 / 4 := hεi.trans_le (Shape.endWidth_spec T k i).2
  obtain ⟨B₁, hb₁, hS₁⟩ := Shape.exists_bareLayer T k i hε hε'
  obtain ⟨B₂, hb₂, hS₂⟩ := Shape.exists_bareLayer T (addPair k i) j hε hε'
  obtain ⟨D, hb, hS⟩ := Shape.exists_twoBornLayer T k i j (r := 1 / 4) (c := 1 / 2) (c' := 1)
    (by norm_num) hε hε' (by norm_num) (by norm_num) le_rfl (by norm_num)
  obtain ⟨D', hb', hS'⟩ := Shape.exists_twoBornLayer T k i j (r := 1 / 4) (c := 1 / 2)
    (c' := 1 / 2) (by norm_num) hε hε' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Shape.bornShape_addPair_of_ne k j hij.symm] at hS'
  refine ⟨D', hb', hS', ?_⟩
  rw [← A.totalMap_eq_bareMap ⟨hε, hεi⟩ B₁ hb₁ hS₁, ← A.totalMap_eq_bareMap ⟨hε, hεj⟩ B₂ hb₂ hS₂,
    ← A.totalMap_comp B₁ B₂ D hb₁ hb₂ (fun x => by rw [hb]; norm_num) hS₁ hS₂ hS
      (Shape.stack_bare k i j hε hε').symm]
  rw [Shape.bornShape_addPair_of_ne k j hij.symm, ← union_assoc] at hS
  rw [← union_assoc] at hS'
  refine A.totalMap_eq_of_bornShift D D' (by norm_num) hε hε' (by norm_num) (by norm_num) hb hb'
    hS hS' (C := (fun a : Strand k => a.point) '' {a | a.1 = j})
    ((Set.toFinite _).image _).isClosed ?_ ?_ ?_
  · rintro t ht ⟨a, ha, e⟩
    exact Shape.bornArc_ne_point k j a ha ht e.symm
  · rintro p v (⟨a, ρ, -, s, -, e⟩ | ⟨u, -, s, -, e⟩) <;>
      simp only [Prod.mk.injEq] at e <;> obtain ⟨ha, rfl, -⟩ := e
    · exact ⟨a, ha.symm, rfl⟩
    · exact absurd ha.symm hij
  · rintro l p v (h | h)
    · exact Shape.strands_pos_and_re (fun ρ hρ => by linarith [hρ.1]) h
    · exact Shape.bornShape_pos_and_re hε hε' (by norm_num) h

/-- **The maps of bare annuli along different components commute.** -/
theorem Theory.bareMap_bareMap_of_ne (A : Theory.{v} R N) (T : Knot.Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) (hij : i ≠ j)
    (v : ⨁ d, A.space (cable T k) d) :
    (⟨addPair (addPair k j) i, A.bareMap T (addPair k j) i (A.bareMap T k j v)⟩ :
        Σ l, ⨁ d, A.space (cable T l) d) =
      ⟨addPair (addPair k i) j, A.bareMap T (addPair k i) j (A.bareMap T k i v)⟩ := by
  set δ := min (min (Shape.endWidth T k i) (Shape.endWidth T (addPair k i) j))
    (min (Shape.endWidth T k j) (Shape.endWidth T (addPair k j) i))
  have hδ : 0 < δ := lt_min (lt_min (Shape.endWidth_spec T _ _).1 (Shape.endWidth_spec T _ _).1)
    (lt_min (Shape.endWidth_spec T _ _).1 (Shape.endWidth_spec T _ _).1)
  obtain ⟨ε, hε, hεδ⟩ := exists_between hδ
  simp only [δ, lt_min_iff] at hεδ
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hεδ
  obtain ⟨D, hb, hS, hD⟩ := A.exists_bornTogether T hij hε h₁ h₂
  obtain ⟨D', hb', hS', hD'⟩ := A.exists_bornTogether T hij.symm hε h₃ h₄
  rw [union_comm (Shape.bornShape k j ε _)] at hS'
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← hD, ← hD']
  clear hD hD'
  have he : addPair (addPair k j) i = addPair (addPair k i) j :=
    Prod.ext (add_right_comm k.1 _ _) (add_right_comm k.2 _ _)
  generalize addPair (addPair k j) i = l at he D' hb' hS' ⊢
  subst he
  rw [A.totalMap_eq_of_hasShape D D' hb hb' hS hS']

end Lasagna

end
