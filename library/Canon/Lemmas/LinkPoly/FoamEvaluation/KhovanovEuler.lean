/-
Euler characteristics of Khovanov's foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovSpace

/-!
# Euler characteristics of Khovanov's foams

## Main results

* `KhovanovFoam.IsComplex.even_card_singularCurve_add_eulerChar`: the parity of the number of
  singular curves of a closed foam is that of its Euler characteristic.
* `KhovanovFoam.Foam.eulerChar_univ_stack`, `KhovanovFoam.Foam.degree_stack`: the Euler
  characteristic and the degree of a composite.
-/

namespace KhovanovFoam

open GlFoam GlFoam.Triangulation LinkPoly.FoamEvaluation

variable {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ}

/-- The number of singular curves of a closed foam and its Euler characteristic have the same
parity. -/
theorem IsComplex.even_card_singularCurve_add_eulerChar (h : IsComplex vertex)
    (hc : ∀ s, ¬ IsBoundary vertex s) :
    Even ((Nat.card (SingularCurve vertex) : ℤ) + eulerChar vertex Finset.univ) := by
  classical
  obtain ⟨l, hl⟩ := h.exists_isLabelling hc
  have h2 := hl.two_mul_sum_one_sub_genus h hc (fun _ => 0)
    (c := Quot.lift l fun t t' htt => hl.isColouring.eq_of_facetOf_eq (Quot.sound htt))
    (hl.annulus_injective hl.isColouring) 2
  obtain ⟨m, hm⟩ := h.even_eulerChar_pairSurface hc hl.isColouring (show (0 : Fin 3) ≠ 1 by decide)
  have hop : ∀ s, IsRegular vertex s → l (opposite vertex s).1 = l s.1 := fun s hs =>
    (hl.isColouring s _ (opposite_spec hs).1.symm (opposite_spec hs).2.1).1 hs
  have hsum : eulerChar vertex Finset.univ = eulerChar vertex (pairSurface l 0 1) +
      eulerChar vertex (Finset.univ.filter fun t => l t = 2) := by
    rw [← h.eulerChar_union hc (fun s hs => by simp [pairSurface, hop s hs])
      (fun s hs => by simp [hop s hs])]
    · congr 1
      ext t
      have : l t = 0 ∨ l t = 1 ∨ l t = 2 := by omega
      simpa [pairSurface, or_assoc] using this
    · exact Finset.disjoint_filter.2 fun t _ ht ht' => by omega
  change 2 * _ = eulerChar vertex (Finset.univ.filter fun t => l t = 2) + _ at h2
  rw [hsum, hm, Int.even_iff]
  omega

namespace Foam

variable {Γ₀ Γ₁ Γ₂ : Web} (U : Foam Γ₀ Γ₁) (V : Foam Γ₁ Γ₂)

/-- What is read off the sides of a stack is read off those of the two foams. -/
theorem image_stackSide {X : Type*} [DecidableEq X]
    (f : Fin (U.numTriangles + V.numTriangles) × Fin 3 → X) :
    Finset.univ.image f = (Finset.univ.image fun s => f (U.lowerSide V s)) ∪
      Finset.univ.image fun s => f (U.upperSide V s) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, fun h => h.elim (fun ⟨s, hs⟩ => ⟨_, hs⟩) fun ⟨s, hs⟩ => ⟨_, hs⟩⟩
  rintro ⟨s, rfl⟩
  induction s using stackSide_induction with
  | lower s => exact Or.inl ⟨s, rfl⟩
  | upper s => exact Or.inr ⟨s, rfl⟩

/-- The Euler characteristic of a composite is the sum of those of the two foams less that of the
web between them. -/
theorem eulerChar_univ_stack : GlFoam.eulerChar (U.stack V).vertex Finset.univ =
    GlFoam.eulerChar U.vertex Finset.univ + GlFoam.eulerChar V.vertex Finset.univ -
      Γ₁.eulerChar := by
  classical
  have hV : ((Finset.univ.image fun s => tail (U.stackVertex V) (U.lowerSide V s)) ∩
      Finset.univ.image fun s => tail (U.stackVertex V) (U.upperSide V s)) =
      (Finset.univ.image Γ₁.tail ∪ Finset.univ.image Γ₁.head).image fun p => (p, (1 / 2 : ℝ)) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
      tail_lowerSide, tail_upperSide]
    constructor
    · rintro ⟨⟨s, rfl⟩, s', hs'⟩
      have h := (FoamBetween.heights_of_lowerHalf_eq (U.height_tail s) (V.height_tail s')
        hs'.symm).1
      obtain ⟨e, he⟩ := U.isBetween.top_point s.1 s.2 h
      exact ⟨(tail U.vertex s).1, he.imp (fun h => ⟨e, h⟩) fun h => ⟨e, h⟩,
        Prod.ext rfl (by simp [lowerHalf, h])⟩
    · have hU : ∀ e, tail U.vertex ((U.topSide e).1, (U.topSide e).2 + 1) = (Γ₁.head e, 1) :=
        fun e => U.head_topSide e
      have hV : ∀ e, tail V.vertex ((V.bottomSide e).1, (V.bottomSide e).2 + 1) = (Γ₁.tail e, 0) :=
        fun e => V.head_bottomSide e
      rintro ⟨p, ⟨e, rfl⟩ | ⟨e, rfl⟩, rfl⟩
      · exact ⟨⟨U.topSide e, by simp [lowerHalf]⟩, _,
          (congrArg upperHalf (hV e)).trans (by simp [upperHalf])⟩
      · exact ⟨⟨_, (congrArg lowerHalf (hU e)).trans (by simp [lowerHalf])⟩, V.bottomSide e,
          by simp [upperHalf]⟩
  have hE : ((Finset.univ.image fun s => edge (U.stackVertex V) (U.lowerSide V s)) ∩
      Finset.univ.image fun s => edge (U.stackVertex V) (U.upperSide V s)) =
      Finset.univ.image fun e => edge (U.stackVertex V) (U.lowerSide V (U.topSide e)) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨s, rfl⟩, s', hs'⟩
      obtain ⟨e, rfl, -⟩ := (edge_lowerSide_eq_upperSide U V).1 hs'.symm
      exact ⟨e, rfl⟩
    · rintro ⟨e, rfl⟩
      exact ⟨⟨_, rfl⟩, _, ((edge_lowerSide_eq_upperSide U V).2 ⟨e, rfl, rfl⟩).symm⟩
  have hV' := Finset.card_union_add_card_inter
    (Finset.univ.image fun s => tail (U.stackVertex V) (U.lowerSide V s))
    (Finset.univ.image fun s => tail (U.stackVertex V) (U.upperSide V s))
  have hE' := Finset.card_union_add_card_inter
    (Finset.univ.image fun s => edge (U.stackVertex V) (U.lowerSide V s))
    (Finset.univ.image fun s => edge (U.stackVertex V) (U.upperSide V s))
  have hc : ∀ {A B C : Type} [Fintype A] [DecidableEq B] [DecidableEq C] (f : A → B) {g : B → C},
      Function.Injective g →
        (Finset.univ.image fun s => g (f s)).card = (Finset.univ.image f).card := fun f g hg => by
    rw [← Finset.card_image_of_injective (Finset.univ.image f) hg, Finset.image_image]
    rfl
  have hinj : Function.Injective fun e => edge (U.stackVertex V) (U.lowerSide V (U.topSide e)) :=
    fun e e' h => by
      have h := (U.edge_lowerSide_inj V).1 h
      simp only [edge, tail_topSide, head_topSide] at h
      exact Γ₁.eq_of_ends (Sym2.map.injective (f := fun p : ℝ × ℝ => (p, (1 : ℝ)))
        (fun _ _ h => congrArg Prod.fst h) h)
  rw [hV, Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h,
    ← image_stackSide U V (tail (U.stackVertex V))] at hV'
  rw [hE, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
    ← image_stackSide U V (edge (U.stackVertex V))] at hE'
  simp only [tail_lowerSide, tail_upperSide, edge_lowerSide, edge_upperSide,
    hc _ lowerHalf_injective, hc _ upperHalf_injective,
    hc _ (Sym2.map.injective lowerHalf_injective),
    hc _ (Sym2.map.injective upperHalf_injective)] at hV' hE'
  unfold GlFoam.eulerChar Web.eulerChar
  simp only [Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin]
  change ((Finset.univ.image (tail (U.stackVertex V))).card : ℤ) -
      (Finset.univ.image (edge (U.stackVertex V))).card + (U.numTriangles + V.numTriangles : ℕ) =
    (Finset.univ.image (tail U.vertex)).card - (Finset.univ.image (edge U.vertex)).card +
      U.numTriangles + ((Finset.univ.image (tail V.vertex)).card -
        (Finset.univ.image (edge V.vertex)).card + V.numTriangles) - _
  push_cast
  omega

/-- The degree of a composite is the sum of the degrees. -/
theorem degree_stack : (U.stack V).degree = U.degree + V.degree := by
  have h : ∑ t, ((U.stack V).dots t : ℤ) = ∑ t, (U.dots t : ℤ) + ∑ t, (V.dots t : ℤ) := by
    refine (Fin.sum_univ_add _).trans ?_
    simp [stack]
  rw [degree, degree, degree, eulerChar_univ_stack, h]
  ring

end Foam

end KhovanovFoam
