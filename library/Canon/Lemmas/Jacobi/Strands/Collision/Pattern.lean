/-
Limit configurations with collapsed edges on separated lines.
-/
import Canon.Lemmas.Jacobi.Strands.Collision.Count
import Canon.Lemmas.Jacobi.Strands.Collision.Reflection

/-!
# Collapsed limit configurations

The pattern of slopes is the set of edges that are collapsed in their configuration.  The slopes of
a given pattern whose configuration satisfies one more equation that the collapsed directions do
not keep are a null set.  At a parameter where the lines are separated clustered legs lie on lines
of the same velocity, so the parameter moves and its level is a null set.

## Main definitions

* `Jacobi.Strands.Separated`: no two lines of different velocity meet at the parameter.
* `Jacobi.Strands.pattern`: the collapsed edges.

## Main results

* `Jacobi.Strands.volume_pattern`
* `Jacobi.Strands.volume_pattern_unbalanced`
* `Jacobi.Strands.exists_parameter_of_separated`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set

noncomputable section

namespace Jacobi.Strands

variable {t s n : ℕ} (p v : Feet n) (col : Fin s → Fin n) (root : Fin s)
  (D : Diagram (Fin t) (Fin s))

/-- At the parameter `c` lines of different velocity stand on different feet. -/
def Separated (c : ℝ) : Prop := ∀ i j, p i + c • v i = p j + c • v j → v i = v j

open Classical in
/-- The half-edges whose edge is collapsed in the configuration with slopes `u`. -/
def pattern (u : Coord t s) : Finset (HalfEdge (Fin t) (Fin s)) :=
  Finset.univ.filter fun h =>
    (system p v col root D).den h ((system p v col root D).solve u) = 0

variable {p v col root D}

/-- Membership in the pattern. -/
theorem mem_pattern {u : Coord t s} {h : HalfEdge (Fin t) (Fin s)} :
    h ∈ pattern p v col root D u ↔
      (system p v col root D).den h ((system p v col root D).solve u) = 0 := by
  simp [pattern]

/-- The pattern consists of edges. -/
theorem pair_mem_pattern {u : Coord t s} {h : HalfEdge (Fin t) (Fin s)}
    (hh : h ∈ pattern p v col root D u) : D.pair h ∈ pattern p v col root D u := by
  rw [mem_pattern] at hh ⊢
  simpa [system, tailOf_pair] using hh

/-- The edges of the pattern have length zero. -/
theorem edgeMap_eq_zero_of_mem_pattern {u : Coord t s}
    (hu : ((system p v col root D).matrix u).det ≠ 0) {h : HalfEdge (Fin t) (Fin s)}
    (hh : h ∈ pattern p v col root D u) (i : Fin 3) :
    edgeMap p v col root D h i ((system p v col root D).solve u) = 0 := by
  set x := (system p v col root D).solve u
  have key : ∀ g ∈ pattern p v col root D u, (system p v col root D).num g x = 0 := fun g hg => by
    rw [((system p v col root D).mulVec_eq_target_iff u x).1
      ((system p v col root D).mulVec_solve hu) g, mem_pattern.1 hg, mul_zero]
  have h2 : edgeMap p v col root D (tailOf D h) 2 x = 0 := mem_pattern.1 hh
  have ht := tailOf_mem (fun g hg => pair_mem_pattern hg) hh
  obtain ⟨e1, e2⟩ := tailOf_tail D (tailOf_mem_edgeTails D h)
  have h0 : edgeMap p v col root D (tailOf D h) 0 x = 0 := by
    simpa [system, e1, tailOf_mem_edgeTails] using key _ ht
  have h1 : edgeMap p v col root D (tailOf D h) 1 x = 0 := by
    have := key _ (pair_mem_pattern ht)
    simp only [system, e2, if_neg ((Invariance.isEdgeDirection_edgeTails D _).1
      (tailOf_mem_edgeTails D h))] at this
    exact this
  have hall : edgeMap p v col root D (tailOf D h) i x = 0 := by
    fin_cases i <;> assumption
  rw [edgeMap_tailOf, mul_eq_zero] at hall
  exact hall.resolve_left (left_ne_zero_of_mul_eq_one (tailSign_mul_self D h))

/-- In a collapsed configuration clustered vertices coincide. -/
theorem pointMap_eq_of_clustered {Z : Finset (HalfEdge (Fin t) (Fin s))} {x : Coord t s}
    (hx : ∀ h ∈ Z, ∀ i, edgeMap p v col root D h i x = 0) {a b : Fin t ⊕ Fin s}
    (hab : Clustered D Z a b) (i : Fin 3) :
    pointMap p v col root a i x = pointMap p v col root b i x := by
  induction hab with
  | rel a b h =>
    obtain ⟨h, hh, rfl, rfl⟩ := h
    have := hx h hh i
    simp only [edgeMap, AffineMap.coe_sub, Pi.sub_apply] at this
    linarith
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **At a separated parameter the parameter moves with the collapsed configurations.** -/
theorem exists_parameter_of_separated {u : Coord t s}
    (hu : ((system p v col root D).matrix u).det ≠ 0)
    (hsep : Separated p v ((system p v col root D).solve u (Sum.inr root))) :
    ∃ x ∈ collapsed v col root D (pattern p v col root D u), x (Sum.inr root) = 1 := by
  refine exists_collapsed_parameter fun l l' hll => hsep _ _ (funext fun i => ?_)
  have key := pointMap_eq_of_clustered (x := (system p v col root D).solve u)
    (fun h hh i => edgeMap_eq_zero_of_mem_pattern hu hh i) hll i.castSucc
  fin_cases i <;>
    simpa [pointMap, coordinate, mul_comm] using key

variable (p v col root D)

/-- The slopes of one pattern whose configuration satisfies an equation that the collapsed
directions do not keep are a null set. -/
theorem volume_pattern (Z : Finset (HalfEdge (Fin t) (Fin s))) (f : Coord t s →ᵃ[ℝ] ℝ) (c : ℝ)
    (hf : ∃ x ∈ collapsed v col root D Z, f.linear x ≠ 0) :
    volume {u | ((system p v col root D).matrix u).det ≠ 0 ∧ pattern p v col root D u = Z ∧
      f ((system p v col root D).solve u) = c} = 0 := by
  set S := system p v col root D
  rcases eq_empty_or_nonempty
    {u | (S.matrix u).det ≠ 0 ∧ pattern p v col root D u = Z ∧ f (S.solve u) = c} with
    he | ⟨u₁, hu₁, hp₁, hf₁⟩
  · rw [he, measure_empty]
  set V' : Submodule ℝ (Coord t s) := collapsed v col root D Z ⊓ LinearMap.ker f.linear
  set W := AffineSubspace.mk' (S.solve u₁) V'
  have hlt : V' < collapsed v col root D Z :=
    lt_of_le_of_ne inf_le_left fun e => by
      obtain ⟨x, hx, hfx⟩ := hf
      rw [← e] at hx
      exact hfx (LinearMap.mem_ker.1 hx.2)
  have hZ : ∀ h ∈ Z, D.pair h ∈ Z := fun h hh => hp₁ ▸ pair_mem_pattern (hp₁.symm ▸ hh)
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 : finrank ℝ (collapsed v col root D Z) + Z.card ≤ _ :=
    S.finrank_add_card_le Z hu₁ _ (collapsed_system p hZ)
  refine measure_mono_null ?_ (S.volume_collapsed Z W (by
    rw [AffineSubspace.direction_mk']
    change finrank ℝ V' + _ < _
    omega))
  rintro u ⟨hu, hp, hfu⟩
  refine ⟨hu, ⟨?_, ?_⟩, fun h hh e => hh (hp ▸ mem_pattern.2 e)⟩
  · exact sub_mem_collapsed p (fun h hh i => edgeMap_eq_zero_of_mem_pattern hu (hp ▸ hh) i)
      (fun h hh i => edgeMap_eq_zero_of_mem_pattern hu₁ (hp₁ ▸ hh) i)
  · refine LinearMap.mem_ker.2 ((f.linearMap_vsub _ _).trans ?_)
    rw [vsub_eq_sub, hfu, hf₁, sub_self]

/-- The slopes of one pattern whose collapsed directions do not have the largest dimension are a
null set. -/
theorem volume_pattern_unbalanced (Z : Finset (HalfEdge (Fin t) (Fin s)))
    (hdim : finrank ℝ (collapsed v col root D Z) + Z.card <
      Fintype.card (HalfEdge (Fin t) (Fin s))) :
    volume {u | ((system p v col root D).matrix u).det ≠ 0 ∧
      pattern p v col root D u = Z} = 0 := by
  set S := system p v col root D
  rcases eq_empty_or_nonempty
    {u | (S.matrix u).det ≠ 0 ∧ pattern p v col root D u = Z} with he | ⟨u₁, hu₁, hp₁⟩
  · rw [he, measure_empty]
  refine measure_mono_null ?_ (S.volume_collapsed Z
    (AffineSubspace.mk' (S.solve u₁) (collapsed v col root D Z))
    (by rw [AffineSubspace.direction_mk']; exact hdim))
  rintro u ⟨hu, hp⟩
  exact ⟨hu, sub_mem_collapsed p (fun h hh i => edgeMap_eq_zero_of_mem_pattern hu (hp ▸ hh) i)
    (fun h hh i => edgeMap_eq_zero_of_mem_pattern hu₁ (hp₁ ▸ hh) i),
    fun h hh e => hh (hp ▸ mem_pattern.2 e)⟩

end Jacobi.Strands

end
