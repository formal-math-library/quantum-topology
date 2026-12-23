import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.BlockElimination
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedPullback

/-!
# Block elimination on closed substacks

Let some rows vanish in the columns that are eliminated. Then the elimination does not change the
other entries of these rows. The elimination is smooth on the closed substack where they vanish.

## Main definitions

* `WebsterWilliamson.Web.IsCut.equations h hE k`: the closed substack of the cell.

## Main results

* `WebsterWilliamson.Web.IsCut.points_elimination_apply`: the other entries.
* `WebsterWilliamson.Web.IsCut.isSmooth_elimination_comp_inclusion`: the elimination is smooth on
  the closed substack.
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {N : ℕ}

/-- The elimination does not change a row that vanishes in the columns of the corner. -/
theorem eliminateBlock_apply {D : Set (Fin N)} {A : Type*} [CommRing A]
    {M : Matrix (Fin N) (Fin N) A} {i j : Fin N} (hi : i ∉ D) (hj : j ∉ D)
    (h : ∀ l ∈ D, M i l = 0) : eliminateBlock (coordinateProjector D A) M i j = M i j := by
  have h₁ (l : Fin N) : (M * coordinateProjector D A) i l = 0 := by
    rw [coordinateProjector, mul_diagonal]
    by_cases hl : l ∈ D
    · rw [h l hl, zero_mul]
    · simp [hl]
  rw [eliminateBlock, one_sub_coordinateProjector, Matrix.add_apply,
    coordinateProjector_mul_mul_apply, coordinateProjector_mul_mul_apply, Matrix.sub_apply,
    mul_assoc (M * _), mul_assoc (M * _), mul_apply]
  simp [hi, hj, h₁]

namespace Web.IsCut

variable {V : Web N} {D : V.Vertex → Set (Fin N)} (h : V.IsCut D) [Fintype V.Vertex]
  {E : V.Vertex → Set (Fin N × Fin N)} (hE : V.IsBlockUnion E) (k : Type)

/-- The elimination does not change a row that vanishes in the columns that are eliminated. -/
theorem points_elimination_apply [CommRing k] {A : Type} [CommRing A] [Algebra k A]
    (x : (h.cell k).Points A) {a : V.Vertex} {i j : Fin N} (hi : i ∉ D a) (hj : j ∉ D a)
    (hx : ∀ l ∈ D a, (V.points A x.1 a).1.1 i l = 0) :
    (h.web.points A ((h.elimination k).onPoints x) a).1.1 i j = (V.points A x.1 a).1.1 i j :=
  eliminateBlock_apply hi hj hx

/-- The entries in a union of blocks, as equations of a closed substack of the cell. -/
abbrev equations [CommRing k] : Equations (h.cell k) :=
  (entryEquations hE k).comap (h.entry k).openPart.inclusion

variable {R : V.Vertex → Set (Fin N)} (hR : ∀ a, Disjoint (R a) (D a))
  (hER : ∀ a i j, (i, j) ∈ E a ↔ i ∈ R a ∧ j ∈ D a)

include hR hER

/-- The elimination is smooth on the closed substack where some rows of the columns in the sets are
zero. -/
theorem isSmooth_elimination_comp_inclusion [Field k] :
    ((h.elimination k).comp (h.equations hE k).inclusion).IsSmooth := by
  obtain rfl : E = fun a ↦ {p | p.1 ∈ R a ∧ p.2 ∈ D a} :=
    funext fun a ↦ Set.ext fun p ↦ hER a p.1 p.2
  refine QuotientStack.Map.IsSmooth.of_exists_lift
    (φ := (h.elimination k).comp (h.equations hE k).inclusion) (fun A _ _ I hI x y hxy ↦ ?_)
    fun A _ _ I hI t ↦ h.web.surjective_mapGroup hI t
  classical
  obtain ⟨v, hv⟩ := h.exists_fill_eq x.1
  have hv₀ (p : Rest V D) (hp : p.1.2.1 ∈ R p.1.1 ∧ p.1.2.2 ∈ D p.1.1) : v p = 0 := by
    have h₁ := h.entryIdeal_fill ((h.elimination k).onPoints x.1) v hR
    rw [hv] at h₁
    exact Ideal.span_eq_bot.1 (h₁.symm.trans x.2) _ (Set.mem_image_of_mem v hp)
  choose u hu using fun p ↦ Ideal.Quotient.mk_surjective (v p)
  let v' (p : Rest V D) : A := if p.1.2.1 ∈ R p.1.1 ∧ p.1.2.2 ∈ D p.1.1 then 0 else u p
  have hv' : Ideal.Quotient.mkₐ k I ∘ v' = v := funext fun p ↦ by
    by_cases hp : p.1.2.1 ∈ R p.1.1 ∧ p.1.2.2 ∈ D p.1.1
    · simp [v', hp, hv₀]
    · simp [v', hp, hu]
  refine ⟨⟨h.fill y v', (h.entryIdeal_fill y v' hR).trans (Ideal.span_eq_bot.2 ?_)⟩, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact if_pos hp
  · exact Subtype.ext ((h.mapPoint_fill y v' (Ideal.Quotient.mkₐ k I)).trans
      ((congrArg₂ h.fill hxy.symm hv').trans hv))
  · exact h.elimination_fill y v'

end Web.IsCut

end WebsterWilliamson
