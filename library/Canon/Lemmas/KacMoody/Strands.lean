/-
Diagrams of strands with weights and diagrams without weights.
-/
import Canon.KacMoody.Strands
import Canon.Lemmas.Bicategory.PresentedCharacter
import Canon.Lemmas.Bicategory.PresentedSubst
import Canon.Lemmas.KLR.BraidCorrection
import Canon.Lemmas.KacMoody.Half
import Canon.Lemmas.KacMoody.Unweigh

/-!
# Strands with weights

The 2-category `KacMoody.Strands k α R` is presented by dots and crossings that carry the weight
of the region on their right, with relations `R` that are written without weights.

* `KacMoody.weigh_mem_cells`, `KacMoody.weigh_mem_ideal`: a diagram without weights becomes a
  diagram over every base weight, and a relation of `R` a relation there.
* `KacMoody.unweigh_weigh`, `KacMoody.unweigh_mem_ideal_weigh`: forgetting the weights undoes
  `KacMoody.weigh` and sends relations to relations, so a 2-morphism of `KacMoody.Strands k α R`
  that is zero stays zero in the 2-category with one object presented by `R`.
* `KacMoody.Strands.dot_eq_cell`, `KacMoody.Strands.cross_eq_cell`: the dot and the crossing
  between two words are the classes of their diagrams; the quiver Hecke relations between them
  hold in `KacMoody.Strands k α R` when `R` contains `KacMoody.halfRel`.
* `KacMoody.Strands.quotient`: the strict 2-functor that imposes more relations.
-/

universe u v w

open PresentedBicategory CategoryTheory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}

/-- A word of strands adds the sum of the weights of its strands. -/
theorem wordAct_add_eq (α : I → X) (w : List I) (lam : X) :
    wordAct (fun i mu => mu + α i) w lam = lam + (w.map α).sum := by
  induction w with
  | nil => simp [wordAct]
  | cons i w ih =>
    rw [wordAct_cons, ih, List.map_cons, List.sum_cons]
    abel

/-- A word of strands of weights `-α i` subtracts the sum of the `α i`. -/
theorem wordAct_neg_eq (α : I → X) (w : List I) (lam : X) :
    wordAct (fun i mu => mu + -α i) w lam = lam - (w.map α).sum := by
  induction w with
  | nil => simp [wordAct]
  | cons i w ih =>
    rw [wordAct_cons, ih, List.map_cons, List.sum_cons]
    abel

/-- The two ends of a dot or of a crossing have the same weight. -/
theorem wordAct_dom_eq_wordAct_cod (α : I → X) (g : HalfGen I) (mu : X) :
    wordAct (fun i mu => mu + α i) g.dom mu = wordAct (fun i mu => mu + α i) g.cod mu := by
  rcases g with ⟨s, _ | t⟩
  · rfl
  · simp [HalfGen.dom, HalfGen.cod, wordAct, add_right_comm]

/-- Placing a layer over the base weight `lam`. -/
@[simp]
theorem weigh_ι (lam : X) (l : Layer I (HalfGen I)) :
    weigh k α lam (FreeAlgebra.ι k l) =
      FreeAlgebra.ι k (l.1, (l.2.1, wordAct (fun i mu => mu + α i) l.2.2 lam), l.2.2) := by
  simp [weigh]

/-- A diagram without weights, with the weights of the regions written in, is a diagram over
every base weight. -/
theorem isDiag_weigh (lam : X) {x y : List I} {d : List (Layer I (HalfGen I))}
    (hd : IsDiag (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
      () x y d) :
    IsDiag (fun i mu => mu + α i) (Prod.snd : HalfGen I × X → X) (fun g => g.1.dom)
      (fun g => g.1.cod) lam x y
      (d.map fun l => (l.1, (l.2.1, wordAct (fun i mu => mu + α i) l.2.2 lam), l.2.2)) := by
  induction d generalizing x with
  | nil => exact hd
  | cons l d ih =>
    obtain ⟨-, -, h3, h4⟩ := hd
    exact ⟨rfl, wordAct_dom_eq_wordAct_cod α _ _, h3, ih h4⟩

/-- A span of diagrams without weights becomes a span of diagrams over every base weight. -/
theorem weigh_mem_cells (lam : X) {x y : List I} {ρ : PreCell k I (HalfGen I)}
    (hρ : ρ ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () x y) :
    weigh k α lam ρ ∈ cells k (fun i mu => mu + α i) (Prod.snd : HalfGen I × X → X)
      (fun g => g.1.dom) (fun g => g.1.cod) lam x y := by
  have key : cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () x y ≤
      (cells k (fun i mu => mu + α i) (Prod.snd : HalfGen I × X → X)
        (fun g => g.1.dom) (fun g => g.1.cod) lam x y).comap (weigh k α lam).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨d, hd, rfl⟩
    have h := prod_mem_cells (k := k) (isDiag_weigh (α := α) lam hd)
    simpa [map_list_prod, List.map_map, Function.comp_def] using h
  exact key hρ

/-- A relation of `R` that is a span of diagrams is a relation of the 2-category of strands
over every base weight. -/
theorem weigh_mem_ideal {R : List I → List I → Set (PreCell k I (HalfGen I))} (lam : X)
    {x y : List I} {ρ : PreCell k I (HalfGen I)} (hR : ρ ∈ R x y)
    (hρ : ρ ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () x y) :
    weigh k α lam ρ ∈ ideal k (fun i mu => mu + α i) (Prod.snd : HalfGen I × X → X)
      (fun g => g.1.dom) (fun g => g.1.cod) (fun lam x y => weigh k α lam '' R x y) lam x y :=
  mem_ideal_of_mem (Set.mem_image_of_mem _ hR) (weigh_mem_cells lam hρ)

/-- Forgetting the weights undoes `KacMoody.weigh`. -/
@[simp]
theorem unweigh_weigh (lam : X) (m : PreCell k I (HalfGen I)) :
    unweigh k I X (weigh k α lam m) = m := by
  have h : (unweigh k I X).comp (weigh k α lam) = AlgHom.id k _ := by
    ext l
    simp
  exact DFunLike.congr_fun h m

/-- Forgetting the weights sends the relations of the 2-category of strands into the relations
of the 2-category with one object presented by `R`. -/
theorem unweigh_mem_ideal_weigh {R : List I → List I → Set (PreCell k I (HalfGen I))} {lam : X}
    {x y : List I} {m : PreCell k I (HalfGen I × X)}
    (hm : m ∈ ideal k (fun i mu => mu + α i) (Prod.snd : HalfGen I × X → X)
      (fun g => g.1.dom) (fun g => g.1.cod) (fun lam x y => weigh k α lam '' R x y) lam x y) :
    unweigh k I X m ∈ ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
      HalfGen.dom HalfGen.cod (fun _ x y => R x y) () x y :=
  unweigh_mem_ideal (fun _ _ _ ρ hρ => by
    obtain ⟨ρ0, h0, rfl⟩ := hρ
    rw [unweigh_weigh]
    exact h0) hm

namespace Strands

variable {R : List I → List I → Set (PreCell k I (HalfGen I))}

/-- The word of the 1-morphism of a word. -/
@[simp]
theorem word_ofWord (w : List I) {a b : Strands k α R}
    (h : Leads w a b) : word (ofWord w h) = w :=
  rfl

/-- The dot between two words is the class of its diagram. -/
theorem dot_eq_cell (u : List I) (i : I) (v : List I) {a b : Strands k α R}
    (h : Leads (u ++ [i] ++ v) a b) :
    dot u i v h = cell (ofWord (u ++ [i] ++ v) h) (ofWord (u ++ [i] ++ v) h)
      (weigh k α a.1 (halfDot k u i v)) (weigh_mem_cells a.1 (halfDot_mem_cells u i v)) :=
  dif_pos _

/-- The crossing between two words is the class of its diagram. -/
theorem cross_eq_cell (u : List I) (i j : I) (v : List I) {a b : Strands k α R}
    (h : Leads (u ++ [i, j] ++ v) a b) :
    cross u i j v h = cell (ofWord (u ++ [i, j] ++ v) h)
      (ofWord (u ++ [j, i] ++ v) h.swap)
      (weigh k α a.1 (halfCross k u i j v))
      (weigh_mem_cells a.1 (halfCross_mem_cells u i j v)) :=
  dif_pos _

section Relations

variable {Q : I → I → MvPolynomial (Fin 2) k} (hR : ∀ x y, halfRel k Q x y ⊆ R x y)
include hR

/-- A quiver Hecke relation holds over every base weight. -/
theorem weigh_halfRel_mem_ideal (lam : X) {x y : List I} {ρ : PreCell k I (HalfGen I)}
    (hρ : ρ ∈ halfRel k Q x y) :
    weigh k α lam ρ ∈ ideal k (fun i mu => mu + α i) (Prod.snd : HalfGen I × X → X)
      (fun g => g.1.dom) (fun g => g.1.cod) (fun lam x y => weigh k α lam '' R x y) lam x y :=
  weigh_mem_ideal lam (hR _ _ hρ) (halfRel_subset_cells Q x y hρ)

/-- Two strands of one colour that cross twice give zero. -/
theorem cross_comp_cross_self (i : I) {a b : Strands k α R}
    (h : Leads [i, i] a b) :
    cross [] i i [] h ≫ cross [] i i [] h = 0 := by
  simp only [cross_eq_cell]
  erw [cell_comp_cell, cell_eq_zero_iff]
  rw [← map_mul]
  exact weigh_halfRel_mem_ideal hR a.1 (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))

/-- On two strands of one colour: the dot on the first strand followed by the crossing, minus
the crossing followed by the dot on the second strand, is the identity. -/
theorem dot_comp_cross_self (i : I) {a b : Strands k α R}
    (h : Leads [i, i] a b) :
    (dot [] i [i] h ≫ cross [] i i [] h : ofWord [i, i] h ⟶ ofWord [i, i] h) -
      (cross [] i i [] h ≫ dot [i] i [] h : ofWord [i, i] h ⟶ ofWord [i, i] h) = 𝟙 _ := by
  simp only [dot_eq_cell, cross_eq_cell]
  erw [cell_comp_cell, cell_comp_cell, ← cell_sub, id_eq_cell, cell_eq_cell_iff]
  have h1 := weigh_halfRel_mem_ideal (α := α) hR a.1
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))))
  simp only [map_sub, map_mul, map_one] at h1
  exact h1

/-- On two strands of one colour: the dot on the second strand followed by the crossing, minus
the crossing followed by the dot on the first strand, is minus the identity. -/
theorem dot_comp_cross_self' (i : I) {a b : Strands k α R}
    (h : Leads [i, i] a b) :
    (dot [i] i [] h ≫ cross [] i i [] h : ofWord [i, i] h ⟶ ofWord [i, i] h) -
      (cross [] i i [] h ≫ dot [] i [i] h : ofWord [i, i] h ⟶ ofWord [i, i] h) = -𝟙 _ := by
  rw [eq_neg_iff_add_eq_zero]
  simp only [dot_eq_cell, cross_eq_cell]
  erw [cell_comp_cell, cell_comp_cell, ← cell_sub, id_eq_cell, ← cell_add, cell_eq_zero_iff]
  have h1 := weigh_halfRel_mem_ideal (α := α) hR a.1
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))))
  simp only [map_sub, map_add, map_mul, map_one] at h1
  exact h1

/-- A dot on the first of two strands of different colours slides through their crossing. -/
theorem dot_comp_cross {i j : I} (hij : i ≠ j) {a b : Strands k α R}
    (h : Leads [i, j] a b) :
    dot [] i [j] h ≫ cross [] i j [] h = cross [] i j [] h ≫ dot [j] i [] _ := by
  simp only [dot_eq_cell, cross_eq_cell]
  erw [cell_comp_cell, cell_comp_cell, cell_eq_cell_iff]
  have h1 := weigh_halfRel_mem_ideal (α := α) hR a.1
    (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)))
  simp only [map_sub, map_mul] at h1
  exact h1

/-- A dot on the second of two strands of different colours slides through their crossing. -/
theorem dot_comp_cross' {i j : I} (hij : i ≠ j) {a b : Strands k α R}
    (h : Leads [i, j] a b) :
    dot [i] j [] h ≫ cross [] i j [] h = cross [] i j [] h ≫ dot [] j [i] _ := by
  simp only [dot_eq_cell, cross_eq_cell]
  erw [cell_comp_cell, cell_comp_cell, cell_eq_cell_iff]
  have h1 := weigh_halfRel_mem_ideal (α := α) hR a.1
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩))))
  simp only [map_sub, map_mul] at h1
  exact h1

/-- Two strands of different colours `i`, `j` that cross twice give the value of `Q i j` at the
dot on the first strand and the dot on the second: the sum over the monomials `c u^p v^q` of
`Q i j` of `c` times `p` dots on the first strand followed by `q` dots on the second. -/
theorem cross_comp_cross {i j : I} (hij : i ≠ j) {a b : Strands k α R}
    (h : Leads [i, j] a b) :
    (cross [] i j [] h ≫ cross [] j i [] _ : ofWord [i, j] h ⟶ ofWord [i, j] h) =
      ∑ m ∈ (Q i j).support, (Q i j).coeff m •
        ((End.of (dot [] i [j] h : ofWord [i, j] h ⟶ ofWord [i, j] h) ^ m 0) ≫
          (End.of (dot [i] j [] h : ofWord [i, j] h ⟶ ofWord [i, j] h) ^ m 1)) := by
  have h1 := weigh_halfRel_mem_ideal (α := α) hR a.1 (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)
  rw [map_sub, map_mul, KLRAlgebra.map_evalTwo, map_one] at h1
  have hx := weigh_mem_cells (α := α) a.1 (halfDot_mem_cells (k := k) [] i [j])
  have hy := weigh_mem_cells (α := α) a.1 (halfDot_mem_cells (k := k) [i] j [])
  rw [dot_eq_cell [] i [j] h, dot_eq_cell [i] j [] h]
  refine Eq.trans ?_ (cell_evalTwo (f := ofWord [i, j] h) (Q i j) hx hy
    (Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _
      (mul_mem_cells (mul_mem_cells (one_mem_cells _ _) (pow_mem_cells hx _))
        (pow_mem_cells hy _))))
  simp only [cross_eq_cell]
  erw [cell_comp_cell, cell_eq_cell_iff]
  exact h1

/-- When `Q i j = u + v`, two strands of different colours `i`, `j` that cross twice give the sum
of the dot on the first strand and the dot on the second. -/
theorem cross_comp_cross_of_eq_X_add_X {i j : I} (hij : i ≠ j)
    (hQ : Q i j = MvPolynomial.X 0 + MvPolynomial.X 1) {a b : Strands k α R}
    (h : Leads [i, j] a b) :
    (cross [] i j [] h ≫ cross [] j i [] h.swap : ofWord [i, j] h ⟶ ofWord [i, j] h) =
      HAdd.hAdd (α := ofWord [i, j] h ⟶ ofWord [i, j] h) (β := ofWord [i, j] h ⟶ ofWord [i, j] h)
        (dot [] i [j] h) (dot [i] j [] h) := by
  have h1 := weigh_halfRel_mem_ideal (α := α) hR a.1 (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)
  rw [hQ, KLRAlgebra.evalTwo_add, KLRAlgebra.evalTwo_X_zero, KLRAlgebra.evalTwo_X_one, one_mul,
    one_mul, map_sub, map_mul, map_add] at h1
  simp only [dot_eq_cell, cross_eq_cell]
  erw [cell_comp_cell, ← cell_add, cell_eq_cell_iff]
  exact h1

/-- When `Q i j = 1`, two strands of different colours `i`, `j` that cross twice give the
identity. -/
theorem cross_comp_cross_of_eq_one {i j : I} (hij : i ≠ j) (hQ : Q i j = 1)
    {a b : Strands k α R} (h : Leads [i, j] a b) :
    (cross [] i j [] h ≫ cross [] j i [] h.swap : ofWord [i, j] h ⟶ ofWord [i, j] h) = 𝟙 _ := by
  have h1 := weigh_halfRel_mem_ideal (α := α) hR a.1 (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)
  rw [hQ, KLRAlgebra.evalTwo_one, map_sub, map_mul, map_one] at h1
  simp only [cross_eq_cell]
  erw [cell_comp_cell, id_eq_cell, cell_eq_cell_iff]
  exact h1

/-- The two ways of crossing three strands of colours `i`, `j`, `l` agree when `i ≠ l`, and when
the three colours are equal. -/
theorem cross_braid {i j l : I} (hijl : i ≠ l ∨ (i = j ∧ j = l)) {a b : Strands k α R}
    (h : Leads [i, j, l] a b) :
    (cross [] i j [l] h ≫ cross [j] i l [] _ ≫ cross [] j l [i] _ :
        ofWord [i, j, l] h ⟶ ofWord [l, j, i] _) =
      cross [i] j l [] h ≫ cross [] i l [j] _ ≫ cross [l] i j [] _ := by
  simp only [cross_eq_cell]
  erw [cell_comp_cell, cell_comp_cell, cell_eq_cell_iff]
  have h1 := weigh_halfRel_mem_ideal (α := α) hR a.1
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, l, hijl, rfl, rfl, rfl⟩)))))))
  simp only [map_sub, map_mul, mul_assoc] at h1
  exact h1

/-- When `Q i j = u + v`, the two ways of crossing three strands of colours `i`, `j`, `i` with
`i ≠ j` differ by the identity. -/
theorem cross_braid_of_eq_X_add_X {i j : I} (hij : i ≠ j)
    (hQ : Q i j = MvPolynomial.X 0 + MvPolynomial.X 1) {a b : Strands k α R}
    (h : Leads [i, j, i] a b) :
    (cross [] i j [i] h ≫ cross [j] i i [] _ ≫ cross [] j i [i] _ :
        ofWord [i, j, i] h ⟶ ofWord [i, j, i] h) -
      (cross [i] j i [] h ≫ cross [] i i [j] _ ≫ cross [i] i j [] _ :
        ofWord [i, j, i] h ⟶ ofWord [i, j, i] h) = 𝟙 _ := by
  have h1 := weigh_halfRel_mem_ideal (α := α) hR a.1
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hij, rfl, rfl, rfl⟩)))))))
  rw [hQ, KLRAlgebra.divDiff_add, KLRAlgebra.divDiff_X_zero, KLRAlgebra.divDiff_X_one,
    add_zero] at h1
  simp only [map_sub, map_mul, map_one, mul_assoc] at h1
  simp only [cross_eq_cell]
  erw [cell_comp_cell, cell_comp_cell, ← cell_sub, id_eq_cell, cell_eq_cell_iff]
  exact h1

end Relations

/-- A 2-morphism of the 2-category of strands is not zero when, with its weights forgotten, it
is not a relation of the 2-category with one object presented by `R`. -/
theorem cell_ne_zero {a b : Strands k α R} {f g : a ⟶ b} {m : PreCell k I (HalfGen I × X)}
    (hm : m ∈ cells k (fun i mu => mu + α i) (Prod.snd : HalfGen I × X → X)
      (fun g => g.1.dom) (fun g => g.1.cod) a.1 f.1 g.1)
    (h : unweigh k I X m ∉ ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
      HalfGen.dom HalfGen.cod (fun _ x y => R x y) () f.1 g.1) :
    cell f g m hm ≠ 0 :=
  fun h0 => h (unweigh_mem_ideal_weigh (cell_eq_zero_iff.1 h0))

section OneColour

variable [Nontrivial k] {α : Unit → X} (Q : Unit → Unit → MvPolynomial (Fin 2) k)

/-- For one colour over a nontrivial ring, the identity of two strands is not zero. -/
theorem id_ofWord_two_ne_zero {a b : Strands k α (halfRel k Q)}
    (h : Leads [(), ()] a b) : 𝟙 (ofWord [(), ()] h) ≠ 0 := by
  rw [id_eq_cell]
  exact cell_ne_zero _ (by rw [map_one]; exact one_notMem_ideal_two Q)

/-- For one colour over a nontrivial ring, the crossing of two strands is not zero. -/
theorem cross_ne_zero {a b : Strands k α (halfRel k Q)}
    (h : Leads [(), ()] a b) : cross [] () () [] h ≠ 0 := by
  rw [cross_eq_cell]
  exact cell_ne_zero _ (by
    rw [unweigh_weigh]
    intro hmem
    exact halfCrossCell_ne_zero Q (by rw [halfCrossCell, cell_eq_zero_iff]; exact hmem))

/-- For one colour over a nontrivial ring, the dot on a strand is not a multiple of the
identity. -/
theorem dot_ne_smul_id (r : k) {a b : Strands k α (halfRel k Q)}
    (h : Leads [()] a b) : dot [] () [] h ≠ r • 𝟙 _ := by
  intro h0
  have h1 : weigh k α a.1 (halfDot k [] () []) - r • 1 ∈
      ideal k (fun i mu => mu + α i) (Prod.snd : HalfGen Unit × X → X) (fun g => g.1.dom)
        (fun g => g.1.cod) (fun lam x y => weigh k α lam '' halfRel k Q x y) a.1 [()] [()] := by
    rw [dot_eq_cell, id_eq_cell, ← cell_smul, cell_eq_cell_iff] at h0
    exact h0
  have h2 := unweigh_mem_ideal_weigh h1
  rw [map_sub, unweigh_weigh, map_smul, map_one] at h2
  have h3 := twoStrand_eq_zero_of_mem_ideal Q rfl (whisk_mem_ideal [] [()] h2)
  have h4 := congrFun (congrFun h3 0) 1
  simp [twoStrand, twoStrandLayer, halfDot, whisk_ι, twoX] at h4

end OneColour

/-- Without relations, over a nontrivial ring, two strands of one colour that cross twice do
not give zero. -/
theorem cross_comp_cross_self_ne_zero [Nontrivial k] (i : I)
    {a b : Strands k α (fun _ _ => (∅ : Set (PreCell k I (HalfGen I))))}
    (h : Leads [i, i] a b) :
    cross [] i i [] h ≫ cross [] i i [] h ≠ 0 := by
  intro h0
  simp only [cross_eq_cell] at h0
  erw [cell_comp_cell, cell_eq_zero_iff] at h0
  have h1 := charHom_eq_zero_of_mem_ideal (S := Set.univ) (val := fun _ => (1 : k))
    (fun _ _ _ ρ hρ _ _ _ => by simp at hρ) (supported_univ _ _) (supported_univ _ _) h0
  simp [layerVal, supported_univ, halfCross] at h1

/-- Without relations, over a nontrivial ring, no dot is zero. -/
theorem dot_ne_zero_of_free [Nontrivial k] (u : List I) (i : I) (v : List I)
    {a b : Strands k α (fun _ _ => (∅ : Set (PreCell k I (HalfGen I))))}
    (h : Leads (u ++ [i] ++ v) a b) : dot u i v h ≠ 0 := by
  intro h0
  rw [dot_eq_cell, cell_eq_zero_iff] at h0
  have h1 := charHom_eq_zero_of_mem_ideal (S := Set.univ) (val := fun _ => (1 : k))
    (fun _ _ _ ρ hρ _ _ _ => by simp at hρ) (supported_univ _ _) (supported_univ _ _) h0
  simp [layerVal, supported_univ, halfDot] at h1

/-- Without relations, over a nontrivial ring, no crossing is zero. -/
theorem cross_ne_zero_of_free [Nontrivial k] (u : List I) (i j : I) (v : List I)
    {a b : Strands k α (fun _ _ => (∅ : Set (PreCell k I (HalfGen I))))}
    (h : Leads (u ++ [i, j] ++ v) a b) : cross u i j v h ≠ 0 := by
  intro h0
  rw [cross_eq_cell, cell_eq_zero_iff] at h0
  have h1 := charHom_eq_zero_of_mem_ideal (S := Set.univ) (val := fun _ => (1 : k))
    (fun _ _ _ ρ hρ _ _ _ => by simp at hρ) (supported_univ _ _) (supported_univ _ _) h0
  simp [layerVal, supported_univ, halfCross] at h1

section Quotient

variable {R' : List I → List I → Set (PreCell k I (HalfGen I))} (hR : ∀ x y, R x y ⊆ R' x y)

/-- The strict 2-functor from the 2-category of strands with the relations `R` to the one with
more relations `R'`: the identity on weights and on words, and on 2-morphisms the class of a
span of diagrams goes to its class modulo `R'`. -/
def quotient : StrictPseudofunctor (Strands k α R) (Strands k α R') :=
  substFunctor (fun g => FreeAlgebra.ι k (([] : List I), g, ([] : List I)))
    (fun g => ι_mem_cells
      ⟨rfl, wordAct_dom_eq_wordAct_cod α _ _, by simp, by simp [isDiag_nil_iff]⟩)
    (fun a x y ρ hρ hρc => by
      rw [subst_ι_self]
      obtain ⟨ρ0, h0, rfl⟩ := hρ
      exact mem_ideal_of_mem ⟨ρ0, hR _ _ h0, rfl⟩ hρc)

/-- The quotient 2-functor sends the class of a span of diagrams to its class. -/
theorem quotient_map₂_cell {a b : Strands k α R} (f g : a ⟶ b)
    {m : PreCell k I (HalfGen I × X)}
    (hm : m ∈ cells k (fun i mu => mu + α i) (Prod.snd : HalfGen I × X → X)
      (fun g => g.1.dom) (fun g => g.1.cod) a.1 f.1 g.1) :
    (quotient hR).map₂ (cell f g m hm) =
      cell ((quotient hR).map f) ((quotient hR).map g) m hm :=
  (substFunctor_map₂_cell _ _ _ f g hm).trans (cell_congr (subst_ι_self m))

/-- The quotient 2-functor sends a dot to the dot. -/
theorem quotient_map₂_dot (u : List I) (i : I) (v : List I) {a b : Strands k α R}
    (h : Leads (u ++ [i] ++ v) a b) :
    (quotient hR).map₂ (dot u i v h) =
      dot u i v (a := (quotient hR).obj a) (b := (quotient hR).obj b) h := by
  rw [dot_eq_cell]
  exact (quotient_map₂_cell hR _ _ _).trans
    (dot_eq_cell u i v (a := (quotient hR).obj a) (b := (quotient hR).obj b) h).symm

/-- The quotient 2-functor sends a crossing to the crossing. -/
theorem quotient_map₂_cross (u : List I) (i j : I) (v : List I) {a b : Strands k α R}
    (h : Leads (u ++ [i, j] ++ v) a b) :
    (quotient hR).map₂ (cross u i j v h) =
      cross u i j v (a := (quotient hR).obj a) (b := (quotient hR).obj b) h := by
  rw [cross_eq_cell]
  exact (quotient_map₂_cell hR _ _ _).trans
    (cross_eq_cell u i j v (a := (quotient hR).obj a) (b := (quotient hR).obj b) h).symm

/-- Every 2-morphism between the images of two 1-morphisms comes from a 2-morphism between
them. -/
theorem quotient_map₂_surjective {a b : Strands k α R} (f g : a ⟶ b) :
    Function.Surjective fun η : f ⟶ g => (quotient hR).map₂ η := by
  intro η
  obtain ⟨m, hm, rfl⟩ := exists_cell η
  exact ⟨cell f g m hm, quotient_map₂_cell hR f g hm⟩

end Quotient

end Strands

end KacMoody
