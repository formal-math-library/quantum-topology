/-
The colours of a graph along the dual of a triangulation at the ends of the bordism.
-/
import Canon.DefectTQFT.Orbifold.DualGraph.Ribbonisation
import Canon.DefectTQFT.Proofs.PL.FullBordism
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Filling
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Sums.Proofs.LineEnd

/-!
# The colours at the ends

A ribbon graph may lie along some of the lines dual to a triangulation of a bordism.  The colours
of these lines are those of the marked points at the ends of the bordism: a line at an end has a
ribbon exactly when it ends at a marked point.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isFree`: a ribbon on a line at an end has a free end.
* `FurtherTheorems.GeneralisedOrbifolds.colour_eq_of_marks`: the colours at the ends.
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR DefectTQFT
open DefectTQFT.SpecialOrbifoldDatum
open scoped Manifold

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {S S' : DecoratedSurface V} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'} {G : CobordismGraph W}
  {line : Fin G.diagram.graph.ribbons → t.toTriangulation.Simplex 2}
  {point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}

/-- **A ribbon on the line of a triangle in one tetrahedron only has a free end.** -/
theorem exists_isFree (hG : IsAlongDual t G line point) (hline : Function.Injective line)
    {ρ : Fin G.diagram.graph.ribbons} {q : t.toTriangulation.Simplex 3}
    (hq : ∀ s : t.toTriangulation.Simplex 3, (line ρ).1 ⊆ s.1 ↔ s = q) :
    ∃ e, G.diagram.graph.IsFree (ρ, e) := by
  obtain ⟨φ, r, -, -, -, hl, -⟩ := hG
  obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq ((hq q).2 rfl)
  obtain ⟨top, htop⟩ : ∃ top, i ∈ legFaces (t.sign q) top := by
    rcases Int.units_eq_one_or (t.sign q) with h | h <;> rw [h] <;> fin_cases i <;> decide
  obtain ⟨c, rfl⟩ := point.surjective q
  have hmem : line ρ ∈ (G.diagram.graph.legs c top).map fun b => line b.1 := by
    rw [(hl c top).1, ← hi]
    exact List.mem_filter.2 ⟨List.mem_map_of_mem htop, by simp [hi]⟩
  obtain ⟨⟨ρ', e⟩, hb, hρ⟩ := List.mem_map.1 hmem
  obtain rfl : ρ' = ρ := hline hρ
  refine ⟨!e, Bool.eq_false_iff.2 fun h => G.diagram.graph.annular_not_leg ρ' e c top h hb,
    fun c' top' hb' => ?_⟩
  have hmem' := List.mem_map_of_mem (f := fun b => line b.1) hb'
  rw [(hl c' top').1] at hmem'
  obtain ⟨i', hi', h⟩ := List.mem_map.1 (List.mem_filter.1 hmem').1
  obtain rfl : c' = c := point.injective ((hq _).1 (h ▸ Finset.erase_subset _ _))
  obtain rfl : i' = i := (point c').face_injective (h.trans hi.symm)
  have hd : ∀ (i : Fin 4) (top top' : Bool), (i ∈ legFaces 1 top → i ∈ legFaces 1 top' →
      top = top') ∧ (i ∈ legFaces (-1) top → i ∈ legFaces (-1) top' → top = top') := by decide
  obtain rfl : top' = top := by
    rcases Int.units_eq_one_or (t.sign (point c')) with hε | hε <;> rw [hε] at htop hi'
    exacts [(hd _ _ _).1 hi' htop, (hd _ _ _).2 hi' htop]
  have h1 := (hl c' top').2 _ hb
  have h2 := (hl c' top').2 _ hb'
  unfold upward at h1 h2
  cases e <;> simp_all

variable {x₀ : τ.toTriangulation.Simplex 2 → Option V}
  {x₁ : τ'.toTriangulation.Simplex 2 → Option V} {x : t.toTriangulation.Simplex 2 → Option V}

/-- A ribbon with a free end is on the line of a triangle of an end with a marked point. -/
theorem exists_of_isFree (hG : IsAlongDual t G line point)
    (h₀ : S.marks = {p | ∃ s, ∃ X ∈ x₀ s, p = dualPuncture τ s X})
    (h₁ : S'.marks = {p | ∃ s, ∃ X ∈ x₁ s, p = dualPuncture τ' s X})
    {ρ : Fin G.diagram.graph.ribbons} {e : Bool} (h : G.diagram.graph.IsFree (ρ, e)) :
    (∃ s, (x₀ s).isSome ∧ (line ρ).1 = s.1.image t.inVertex) ∨
      ∃ s, (x₁ s).isSome ∧ (line ρ).1 = s.1.image t.outVertex := by
  obtain ⟨top, a, ha, -, -, h3, -⟩ := G.diagram.free_end _ h
  cases top
  · obtain ⟨p, hp, hρ⟩ := exists_mem_marks_in h3
    obtain ⟨s, X, hX, rfl⟩ := h₀.subset hp
    exact .inl ⟨s, Option.isSome_iff_exists.2 ⟨X, hX⟩, congrArg Subtype.val
      (line_eq_of_endsAt_in hG (f := ⟨_, t.inVertex_mem _ s.2.1, (Finset.card_image_of_injective _
        t.strictMono_inVertex.injective).trans s.2.2⟩) rfl hρ rfl)⟩
  · obtain ⟨p, hp, hρ⟩ := exists_mem_marks_out h3
    obtain ⟨s, X, hX, rfl⟩ := h₁.subset hp
    exact .inr ⟨s, Option.isSome_iff_exists.2 ⟨X, hX⟩, congrArg Subtype.val
      (line_eq_of_endsAt_out hG (f := ⟨_, t.outVertex_mem _ s.2.1, (Finset.card_image_of_injective _
        t.strictMono_outVertex.injective).trans s.2.2⟩) rfl hρ rfl)⟩

/-- **The colours at the ends.** The lines of the triangles of the two ends have the colours `x₀`
and `x₁` of the marked points there, or none. -/
theorem colour_eq_of_marks (hG : IsAlongDual t G line point) (hline : Function.Injective line)
    (h₀ : S.marks = {p | ∃ s, ∃ X ∈ x₀ s, p = dualPuncture τ s X})
    (h₁ : S'.marks = {p | ∃ s, ∃ X ∈ x₁ s, p = dualPuncture τ' s X})
    (hx : ∀ ρ, x (line ρ) = some (G.diagram.colouring.ribbon ρ))
    (hx' : ∀ F ∉ range line, x F = none) :
    (∀ s F, F.1 = s.1.image t.inVertex → x₀ s = x F) ∧
      ∀ s F, F.1 = s.1.image t.outVertex → x₁ s = x F := by
  classical
  have hne : ∀ (s : τ.toTriangulation.Simplex 2) (s' : τ'.toTriangulation.Simplex 2),
      s.1.image t.inVertex ≠ s'.1.image t.outVertex := fun s s' h => by
    obtain ⟨v, hv⟩ := τ.toTriangulation.nonempty_of_mem s.1 s.2.1
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem t.inVertex hv)
    exact t.inVertex_ne_outVertex v w hw.symm
  constructor
  · intro s F hF
    cases hs : x₀ s with
    | some X =>
      obtain ⟨ρ, hρ⟩ := exists_endsAt_in G (h₀.symm.subset ⟨s, X, hs, rfl⟩)
      obtain rfl := line_eq_of_endsAt_in hG hF hρ rfl
      rw [hx, hρ.colour_eq]
      rfl
    | none =>
      refine (hx' F ?_).symm
      rintro ⟨ρ, rfl⟩
      obtain ⟨q, hq, -⟩ := t.existsUnique_of_inVertex s
      obtain ⟨e, he⟩ := exists_isFree hG hline (hF ▸ hq)
      obtain ⟨s', h1, h2⟩ | ⟨s', -, h2⟩ := exists_of_isFree hG h₀ h₁ he
      · obtain rfl : s = s' := Subtype.ext (Finset.image_injective
          t.strictMono_inVertex.injective (hF.symm.trans h2))
        simp [hs] at h1
      · exact hne s s' (hF.symm.trans h2)
  · intro s F hF
    cases hs : x₁ s with
    | some X =>
      obtain ⟨ρ, hρ⟩ := exists_endsAt_out G (h₁.symm.subset ⟨s, X, hs, rfl⟩)
      obtain rfl := line_eq_of_endsAt_out hG hF hρ rfl
      rw [hx, hρ.colour_eq]
      rfl
    | none =>
      refine (hx' F ?_).symm
      rintro ⟨ρ, rfl⟩
      obtain ⟨q, hq, -⟩ := t.existsUnique_of_outVertex s
      obtain ⟨e, he⟩ := exists_isFree hG hline (hF ▸ hq)
      obtain ⟨s', -, h2⟩ | ⟨s', h1, h2⟩ := exists_of_isFree hG h₀ h₁ he
      · exact hne s' s (h2.symm.trans hF)
      · obtain rfl : s = s' := Subtype.ext (Finset.image_injective
          t.strictMono_outVertex.injective (hF.symm.trans h2))
        simp [hs] at h1

end FurtherTheorems.GeneralisedOrbifolds

end
