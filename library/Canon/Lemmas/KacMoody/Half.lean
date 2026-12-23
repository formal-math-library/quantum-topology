/-
The relations of Rouquier's monoidal category of quiver Hecke algebras as equalities of arrows,
and a model on two strands.
-/
import Canon.KacMoody.Half
import Canon.Bicategory.Presented.Graded
import Canon.Lemmas.Bicategory.PresentedCell
import Canon.Lemmas.KLR.NilIdempotent
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-!
# Relations, a two-strand model and the nilHecke idempotents of the category `B`

* `KacMoody.halfRel_subset_cells`, `KacMoody.halfRel_mem_ideal`: the quiver Hecke relations are
  spans of diagrams, so each of them holds in the presented 2-category.
* `KacMoody.halfCross_comp_self`, `KacMoody.halfDot_cross_sub`, `KacMoody.halfDot_cross_sub'`:
  the relations on two strands of one colour as equalities of 2-morphisms.
* `KacMoody.twoStrand`: for one colour, the algebra map to `2 × 2` matrices that reads a diagram
  on two strands through `x₁ ↦ X`, `x₂ ↦ -X`, `τ ↦ T` with `T² = 0` and `X T + T X = 1`.
* `KacMoody.twoStrand_eq_zero_of_mem_ideal`: it kills the relations on two strands, so the
  identity of `E E` is not zero over a nontrivial ring (`KacMoody.one_notMem_ideal_two`).
* `KacMoody.isNilHecke_cls`: on `n` strands of one colour the classes of the dots and of the
  crossings satisfy the relations of the nilHecke ring.
* `KacMoody.halfDivCell_comp_self`: the endomorphism `b_n` is an idempotent, and
  `KacMoody.halfStair_mul_halfLong_mem_homogeneousPart`: it is homogeneous of degree zero.
* `KacMoody.halfCross_comp_cross`, `KacMoody.halfDot_comp_cross`, `KacMoody.halfCross_braid`,
  `KacMoody.halfCross_braid_sub`: the relations on two and three strands of several colours as
  equalities of 2-morphisms.
* `KacMoody.halfCross_comp_split`, `KacMoody.halfSplit_comp_cross`: on two strands of one
  colour, the complement of `b_2 = x₁ ; τ` factors through `b_2` by `τ` and `-(x₁ ; τ ; x₂)`.
-/

universe u w

open PresentedBicategory CategoryTheory Bicategory

namespace KacMoody

variable {I : Type u} {k : Type w} [CommRing k]

/-- A polynomial in two spans of diagrams of `B` from a word to itself is such a span. -/
theorem halfEvalTwo_mem_cells (p : MvPolynomial (Fin 2) k) {x : List I}
    {m n : PreCell k I (HalfGen I)}
    (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () x x)
    (hn : n ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () x x) :
    KLRAlgebra.evalTwo p 1 m n ∈ cells k (fun (_ : I) (a : Unit) => a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod () x x :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _
    (mul_mem_cells (mul_mem_cells (one_mem_cells () x) (pow_mem_cells hm _)) (pow_mem_cells hn _))

/-- The divided difference of a polynomial at three spans of diagrams of `B` from a word to
itself is such a span. -/
theorem halfDivDiff_mem_cells (p : MvPolynomial (Fin 2) k) {x : List I}
    {m n o : PreCell k I (HalfGen I)}
    (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () x x)
    (hn : n ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () x x)
    (ho : o ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () x x) :
    KLRAlgebra.divDiff p 1 m n o ∈ cells k (fun (_ : I) (a : Unit) => a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod () x x :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun _ _ =>
    mul_mem_cells (mul_mem_cells (mul_mem_cells (one_mem_cells () x) (pow_mem_cells hm _))
      (pow_mem_cells ho _)) (pow_mem_cells hn _)

/-- Every quiver Hecke relation of `B` is a span of diagrams between its two words. -/
theorem halfRel_subset_cells (Q : I → I → MvPolynomial (Fin 2) k) (x y : List I)
    {ρ : PreCell k I (HalfGen I)} (hρ : ρ ∈ halfRel k Q x y) :
    ρ ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () x y := by
  rcases hρ with ⟨s, t, -, rfl, rfl, rfl⟩ | ⟨s, rfl, rfl, rfl⟩ | ⟨s, t, -, rfl, rfl, rfl⟩ |
    ⟨s, t, -, rfl, rfl, rfl⟩ | ⟨s, rfl, rfl, rfl⟩ | ⟨s, rfl, rfl, rfl⟩ |
    ⟨s, t, u, -, rfl, rfl, rfl⟩ | ⟨s, t, -, rfl, rfl, rfl⟩
  · exact sub_mem (mul_mem_cells (halfCross_mem_cells [] s t []) (halfCross_mem_cells [] t s []))
      (halfEvalTwo_mem_cells _ (halfDot_mem_cells [] s [t]) (halfDot_mem_cells [s] t []))
  · exact mul_mem_cells (halfCross_mem_cells [] s s []) (halfCross_mem_cells [] s s [])
  · exact sub_mem (mul_mem_cells (halfDot_mem_cells [] s [t]) (halfCross_mem_cells [] s t []))
      (mul_mem_cells (halfCross_mem_cells [] s t []) (halfDot_mem_cells [t] s []))
  · exact sub_mem (mul_mem_cells (halfDot_mem_cells [s] t []) (halfCross_mem_cells [] s t []))
      (mul_mem_cells (halfCross_mem_cells [] s t []) (halfDot_mem_cells [] t [s]))
  · exact sub_mem (sub_mem
      (mul_mem_cells (halfDot_mem_cells [] s [s]) (halfCross_mem_cells [] s s []))
      (mul_mem_cells (halfCross_mem_cells [] s s []) (halfDot_mem_cells [s] s [])))
      (one_mem_cells _ _)
  · exact add_mem (sub_mem
      (mul_mem_cells (halfDot_mem_cells [s] s []) (halfCross_mem_cells [] s s []))
      (mul_mem_cells (halfCross_mem_cells [] s s []) (halfDot_mem_cells [] s [s])))
      (one_mem_cells _ _)
  · exact sub_mem
      (mul_mem_cells (mul_mem_cells (halfCross_mem_cells [] s t [u])
        (halfCross_mem_cells [t] s u [])) (halfCross_mem_cells [] t u [s]))
      (mul_mem_cells (mul_mem_cells (halfCross_mem_cells [s] t u [])
        (halfCross_mem_cells [] s u [t])) (halfCross_mem_cells [u] s t []))
  · exact sub_mem (sub_mem
      (mul_mem_cells (mul_mem_cells (halfCross_mem_cells [] s t [s])
        (halfCross_mem_cells [t] s s [])) (halfCross_mem_cells [] t s [s]))
      (mul_mem_cells (mul_mem_cells (halfCross_mem_cells [s] t s [])
        (halfCross_mem_cells [] s s [t])) (halfCross_mem_cells [s] s t [])))
      (halfDivDiff_mem_cells _ (halfDot_mem_cells [] s [t, s]) (halfDot_mem_cells [s] t [s])
        (halfDot_mem_cells [s, t] s []))

variable {R : Unit → List I → List I → Set (PreCell k I (HalfGen I))}

/-- A quiver Hecke relation holds in every presented 2-category whose relations contain
them. -/
theorem halfRel_mem_ideal {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ x y, halfRel k Q x y ⊆ R () x y) {x y : List I} {ρ : PreCell k I (HalfGen I)}
    (hρ : ρ ∈ halfRel k Q x y) :
    ρ ∈ ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod R () x y :=
  mem_ideal_of_mem (hR _ _ hρ) (halfRel_subset_cells Q x y hρ)

/-- The crossing of two strands of the same colour squares to zero. -/
theorem halfCross_comp_self {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ x y, halfRel k Q x y ⊆ R () x y) (s : I) :
    (halfCrossCell s s : (halfWord [s] ≫ halfWord [s] : ((PresentedBicategory.mk ()) :
        PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶
        (PresentedBicategory.mk ())) ⟶ halfWord [s] ≫ halfWord [s]) ≫ halfCrossCell s s = 0 := by
  simp only [halfCrossCell, cell_comp_cell, cell_eq_zero_iff]
  exact halfRel_mem_ideal hR (Or.inr (Or.inl ⟨s, rfl, rfl, rfl⟩))

/-- On two strands of the same colour: the dot on the first strand followed by the crossing,
minus the crossing followed by the dot on the second strand, is the identity. -/
theorem halfDot_cross_sub {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ x y, halfRel k Q x y ⊆ R () x y) (s : I) :
    ((halfWord [s] : ((PresentedBicategory.mk ()) : PresentedBicategory k (fun (_ : I) (a : Unit) =>
        a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶ (PresentedBicategory.mk ())) ◁
          halfDotCell s) ≫
        halfCrossCell s s - halfCrossCell s s ≫ (halfDotCell s ▷ halfWord [s]) = 𝟙 _ := by
  simp only [halfCrossCell, halfDotCell, whiskerLeft_cell, cell_whiskerRight, cell_comp_cell,
    id_eq_cell, ← cell_sub, cell_eq_cell_iff]
  have h := halfRel_mem_ideal hR (Q := Q) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨s, rfl, rfl, rfl⟩)))))
  simpa [halfDot, halfCross, halfWord, whisk_ι] using h

/-- On two strands of the same colour: the dot on the second strand followed by the crossing,
minus the crossing followed by the dot on the first strand, is minus the identity. -/
theorem halfDot_cross_sub' {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ x y, halfRel k Q x y ⊆ R () x y) (s : I) :
    (halfDotCell s ▷ (halfWord [s] : ((PresentedBicategory.mk ()) : PresentedBicategory k (fun (_ :
        I) (a : Unit) => a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶ (PresentedBicategory.mk ()))) ≫
        halfCrossCell s s - halfCrossCell s s ≫ (halfWord [s] ◁ halfDotCell s) = -𝟙 _ := by
  rw [eq_neg_iff_add_eq_zero]
  simp only [halfCrossCell, halfDotCell, whiskerLeft_cell, cell_whiskerRight, cell_comp_cell,
    id_eq_cell, ← cell_sub, ← cell_add, cell_eq_zero_iff]
  have h := halfRel_mem_ideal hR (Q := Q) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨s, rfl, rfl, rfl⟩))))))
  simpa [halfDot, halfCross, halfWord, whisk_ι] using h

/-- On no strand, `b_0` is the identity. -/
theorem halfDivCell_zero (s : I) :
    (halfDivCell s 0 : (halfWord (List.replicate 0 s) : ((PresentedBicategory.mk ()) :
        PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶
        (PresentedBicategory.mk ())) ⟶ halfWord (List.replicate 0 s)) = 𝟙 _ := by
  rw [halfDivCell, id_eq_cell]
  exact cell_congr (by simp [halfStair, halfLong])

/-- On one strand, `b_1` is the identity. -/
theorem halfDivCell_one (s : I) :
    (halfDivCell s 1 : (halfWord (List.replicate 1 s) : ((PresentedBicategory.mk ()) :
        PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶
        (PresentedBicategory.mk ())) ⟶ halfWord (List.replicate 1 s)) = 𝟙 _ := by
  rw [halfDivCell, id_eq_cell]
  exact cell_congr (by simp [halfStair, halfLong])

/-- On two strands, `b_2` is the dot on the first strand followed by the crossing. -/
theorem halfDivCell_two (s : I) :
    (halfDivCell s 2 : (halfWord (List.replicate 2 s) : ((PresentedBicategory.mk ()) :
        PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶
        (PresentedBicategory.mk ())) ⟶ halfWord (List.replicate 2 s)) =
      (halfWord [s] ◁ halfDotCell s) ≫ halfCrossCell s s := by
  simp only [halfDivCell, halfCrossCell, halfDotCell, whiskerLeft_cell, cell_comp_cell]
  exact cell_congr (by simp [halfStair, halfLong, halfDot, halfCross, halfWord, whisk_ι,
    List.range_succ])

section Homogeneous

/-- A dot has degree `c s s`. -/
theorem halfDot_mem_homogeneousPart (c : I → I → ℤ) (u : List I) (s : I) (v : List I) :
    halfDot k u s v ∈ PreCell.homogeneousPart k (halfDeg c) (c s s) :=
  ι_mem_homogeneousPart (u, (s, none), v)

/-- A crossing of `E_s` and `E_t` has degree `-c s t`. -/
theorem halfCross_mem_homogeneousPart (c : I → I → ℤ) (u : List I) (s t : I) (v : List I) :
    halfCross k u s t v ∈ PreCell.homogeneousPart k (halfDeg c) (-c s t) :=
  ι_mem_homogeneousPart (u, (s, some t), v)

end Homogeneous

section Length

/-- A diagram of `B` goes between words of the same length. -/
theorem isDiag_length_eq {x y : List I} {d : List (Layer I (HalfGen I))}
    (hd : IsDiag (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
      () x y d) : x.length = y.length := by
  induction d generalizing x with
  | nil =>
    rw [isDiag_nil_iff] at hd
    rw [hd]
  | cons l d ih =>
    obtain ⟨-, -, h3, h4⟩ := hd
    rw [← ih h4, h3]
    rcases l with ⟨u, ⟨s, (_ | t)⟩, v⟩ <;> simp [HalfGen.dom, HalfGen.cod]

/-- There is no nonzero span of diagrams of `B` between words of different lengths. -/
theorem eq_zero_of_mem_cells_of_length_ne {x y : List I} (h : x.length ≠ y.length)
    {m : PreCell k I (HalfGen I)}
    (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () x y) : m = 0 := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    exact absurd (isDiag_length_eq hd) h
  | zero => rfl
  | add _ _ _ _ ih ih' => rw [ih, ih', add_zero]
  | smul c _ _ ih => rw [ih, smul_zero]

end Length

section TwoStrand

variable (k)

/-- The matrix of the dot on the first strand in the two-strand model. -/
def twoX : Matrix (Fin 2) (Fin 2) k := !![0, 1; 0, 0]

/-- The matrix of the crossing in the two-strand model. -/
def twoT : Matrix (Fin 2) (Fin 2) k := !![0, 0; 1, 0]

/-- In the two-strand model the crossing squares to zero. -/
theorem twoT_mul_twoT : twoT k * twoT k = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoT, Matrix.mul_apply, Fin.sum_univ_two]

/-- In the two-strand model `X T + T X = 1`. -/
theorem twoX_mul_twoT_add : twoX k * twoT k + twoT k * twoX k = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoX, twoT]

/-- The matrix of a layer in the two-strand model, for one colour: a dot with one strand to its
right is `X`, a dot with one strand to its left is `-X`, a crossing with no other strand is `T`,
and every other layer is zero. -/
def twoStrandLayer (l : Layer Unit (HalfGen Unit)) : Matrix (Fin 2) (Fin 2) k :=
  match l.2.1.2 with
  | none =>
    if l.1.length = 0 ∧ l.2.2.length = 1 then twoX k
    else if l.1.length = 1 ∧ l.2.2.length = 0 then -twoX k else 0
  | some _ => if l.1.length = 0 ∧ l.2.2.length = 0 then twoT k else 0

/-- The two-strand model for one colour: the algebra map from the free algebra on the layers to
the `2 × 2` matrices given by `KacMoody.twoStrandLayer`. -/
def twoStrand : PreCell k Unit (HalfGen Unit) →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  FreeAlgebra.lift k (twoStrandLayer k)

variable {k}

/-- The two-strand model kills the relations of `B` between words of length two. -/
theorem twoStrand_eq_zero_of_mem_ideal (Q : Unit → Unit → MvPolynomial (Fin 2) k)
    {x y : List Unit} (hx : x.length = 2) {m : PreCell k Unit (HalfGen Unit)}
    (hm : m ∈ ideal k (fun (_ : Unit) (a : Unit) => a) (fun _ : HalfGen Unit => ()) HalfGen.dom
      HalfGen.cod (fun _ x y => halfRel k Q x y) () x y) : twoStrand k m = 0 := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨u, v, x', y', ρ, α, β, hR, hρ, hα, hβ, rfl⟩ := hm
    rw [map_mul, map_mul]
    by_cases hlen : (u ++ x' ++ v).length = 2
    · have key : twoStrand k (whisk k u v ρ) = 0 := by
        rcases hR with hR | hR
        · rcases hR with ⟨s, t, hst, rfl, rfl, rfl⟩ | ⟨s, rfl, rfl, rfl⟩ |
            ⟨s, t, hst, rfl, rfl, rfl⟩ | ⟨s, t, hst, rfl, rfl, rfl⟩ | ⟨s, rfl, rfl, rfl⟩ |
            ⟨s, rfl, rfl, rfl⟩ | ⟨s, t, u', -, rfl, rfl, rfl⟩ | ⟨s, t, hst, rfl, rfl, rfl⟩
          · exact absurd (Subsingleton.elim s t) hst
          · simp only [List.length_append, List.length_cons, List.length_nil] at hlen
            obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (by omega)
            obtain rfl : v = [] := List.eq_nil_of_length_eq_zero (by omega)
            simp [twoStrand, twoStrandLayer, halfCross, twoT_mul_twoT]
          · exact absurd (Subsingleton.elim s t) hst
          · exact absurd (Subsingleton.elim s t) hst
          · simp only [List.length_append, List.length_cons, List.length_nil] at hlen
            obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (by omega)
            obtain rfl : v = [] := List.eq_nil_of_length_eq_zero (by omega)
            have h := twoX_mul_twoT_add k
            simp [twoStrand, twoStrandLayer, halfCross, halfDot]
            rw [← h]
            exact sub_self _
          · simp only [List.length_append, List.length_cons, List.length_nil] at hlen
            obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (by omega)
            obtain rfl : v = [] := List.eq_nil_of_length_eq_zero (by omega)
            have h := twoX_mul_twoT_add k
            simp [twoStrand, twoStrandLayer, halfCross, halfDot]
            rw [← h]
            abel
          · simp only [List.length_append, List.length_cons, List.length_nil] at hlen
            omega
          · exact absurd (Subsingleton.elim s t) hst
        · obtain ⟨p, g, q, g', r, h1, -, rfl⟩ := hR
          have hx' : x' = p ++ HalfGen.dom g ++ (q ++ HalfGen.dom g' ++ r) := h1.2.2.1
          subst hx'
          rcases g with ⟨s, (_ | t)⟩ <;> rcases g' with ⟨s', (_ | t')⟩ <;>
            simp only [HalfGen.dom, List.length_append, List.length_cons, List.length_nil]
              at hlen
          · obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (by omega)
            obtain rfl : v = [] := List.eq_nil_of_length_eq_zero (by omega)
            obtain rfl : p = [] := List.eq_nil_of_length_eq_zero (by omega)
            obtain rfl : q = [] := List.eq_nil_of_length_eq_zero (by omega)
            obtain rfl : r = [] := List.eq_nil_of_length_eq_zero (by omega)
            simp [twoStrand, twoStrandLayer, HalfGen.dom, HalfGen.cod]
          all_goals omega
      rw [key, mul_zero, zero_mul]
    · have hα0 : α = 0 := eq_zero_of_mem_cells_of_length_ne (by rw [hx]; exact Ne.symm hlen) hα
      rw [hα0, map_zero, zero_mul, zero_mul]
  | zero => exact map_zero _
  | add _ _ _ _ ih ih' => rw [map_add, ih, ih', add_zero]
  | smul c _ _ ih => rw [map_smul, ih, smul_zero]

/-- Over a nontrivial ring, the empty diagram on two strands of one colour is not a relation of
`B`. -/
theorem one_notMem_ideal_two [Nontrivial k] (Q : Unit → Unit → MvPolynomial (Fin 2) k) :
    (1 : PreCell k Unit (HalfGen Unit)) ∉ ideal k (fun (_ : Unit) (a : Unit) => a)
      (fun _ : HalfGen Unit => ()) HalfGen.dom HalfGen.cod (fun _ x y => halfRel k Q x y) ()
      [(), ()] [(), ()] := by
  intro h
  have h1 := twoStrand_eq_zero_of_mem_ideal Q rfl h
  rw [map_one] at h1
  exact one_ne_zero h1

/-- For one colour over a nontrivial ring, the identity of `E E` is not zero. -/
theorem halfId_two_ne_zero [Nontrivial k] (Q : Unit → Unit → MvPolynomial (Fin 2) k) :
    𝟙 ((halfWord [()] : ((PresentedBicategory.mk ()) : PresentedBicategory k (fun (_ : Unit) (a :
        Unit) => a)
      (fun _ : HalfGen Unit => ()) HalfGen.dom HalfGen.cod fun _ x y => halfRel k Q x y) ⟶
        (PresentedBicategory.mk ())) ≫ halfWord [()]) ≠ 0 := by
  intro h
  rw [id_eq_cell, cell_eq_zero_iff] at h
  exact one_notMem_ideal_two Q h

/-- For one colour over a nontrivial ring, the dot is not zero. -/
theorem halfDotCell_ne_zero [Nontrivial k] (Q : Unit → Unit → MvPolynomial (Fin 2) k) :
    (halfDotCell () : (halfWord [()] : ((PresentedBicategory.mk ()) : PresentedBicategory k
      (fun (_ : Unit) (a : Unit) => a) (fun _ : HalfGen Unit => ()) HalfGen.dom HalfGen.cod
      fun _ x y => halfRel k Q x y) ⟶ (PresentedBicategory.mk ())) ⟶ halfWord [()]) ≠ 0 := by
  intro h
  rw [halfDotCell, cell_eq_zero_iff] at h
  have h1 := twoStrand_eq_zero_of_mem_ideal Q rfl (whisk_mem_ideal [] [()] h)
  have h2 := congrFun (congrFun h1 0) 1
  simp [twoStrand, twoStrandLayer, halfDot, whisk_ι, twoX] at h2

/-- For one colour over a nontrivial ring, the crossing is not zero. -/
theorem halfCrossCell_ne_zero [Nontrivial k] (Q : Unit → Unit → MvPolynomial (Fin 2) k) :
    (halfCrossCell () () : (halfWord [()] ≫ halfWord [()] : ((PresentedBicategory.mk ()) :
        PresentedBicategory k
      (fun (_ : Unit) (a : Unit) => a) (fun _ : HalfGen Unit => ()) HalfGen.dom HalfGen.cod
      fun _ x y => halfRel k Q x y) ⟶ (PresentedBicategory.mk ())) ⟶ halfWord [()] ≫ halfWord [()])
          ≠ 0 := by
  intro h
  rw [halfCrossCell, cell_eq_zero_iff] at h
  have h1 := twoStrand_eq_zero_of_mem_ideal Q rfl h
  have h2 := congrFun (congrFun h1 1) 0
  simp [twoStrand, twoStrandLayer, halfCross, twoT] at h2

/-- For one colour over a ring in which `2` is not zero, `b_2` is not the dot on the second
strand followed by the crossing: the staircase of dots starts on the first strand. -/
theorem halfDivCell_two_ne (h2 : (2 : k) ≠ 0) (Q : Unit → Unit → MvPolynomial (Fin 2) k) :
    (halfDivCell () 2 : (halfWord (List.replicate 2 ()) : ((PresentedBicategory.mk ()) :
        PresentedBicategory k
      (fun (_ : Unit) (a : Unit) => a) (fun _ : HalfGen Unit => ()) HalfGen.dom HalfGen.cod
      fun _ x y => halfRel k Q x y) ⟶ (PresentedBicategory.mk ())) ⟶ halfWord (List.replicate 2 ()))
          ≠
      (halfDotCell () ▷ halfWord [()]) ≫ halfCrossCell () () := by
  intro h
  simp only [halfDivCell, halfCrossCell, halfDotCell, cell_whiskerRight, cell_comp_cell] at h
  have h1 := twoStrand_eq_zero_of_mem_ideal Q (x := [(), ()]) (y := [(), ()]) rfl
    ((cell_eq_cell_iff (f := halfWord (List.replicate 2 ()))
      (g := halfWord (List.replicate 2 ()))).1 h)
  have h3 := congrFun (congrFun h1 0) 0
  simp [twoStrand, twoStrandLayer, halfStair, halfLong, halfDot, halfCross, halfWord, whisk_ι,
    twoX, twoT, List.range_succ] at h3
  exact h2 (by rw [← h3]; ring)

end TwoStrand

section ConstForm

variable {I : Type u} (k : Type w) [CommRing k]

/-- The constant term of a span of diagrams: the coefficient of the empty diagram. -/
noncomputable def constForm : PreCell k I (HalfGen I) →ₐ[k] k :=
  FreeAlgebra.lift k fun _ => 0

variable {k}

/-- The constant term of a layer is zero. -/
theorem constForm_ι (l : Layer I (HalfGen I)) : constForm k (FreeAlgebra.ι k l) = 0 := by
  simp [constForm]

/-- Whiskering does not change the constant term. -/
theorem constForm_whisk (u v : List I) (m : PreCell k I (HalfGen I)) :
    constForm k (whisk k u v m) = constForm k m := by
  have h : (constForm k).comp (whisk k u v) = constForm (I := I) k :=
    FreeAlgebra.hom_ext (funext fun l => by simp [whisk, constForm])
  exact DFunLike.congr_fun h m

/-- A span of diagrams between two different words has no constant term. -/
theorem constForm_eq_zero_of_mem_cells_of_ne {x y : List I} (h : x ≠ y)
    {m : PreCell k I (HalfGen I)}
    (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () x y) : constForm k m = 0 := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    cases d with
    | nil => exact absurd (isDiag_nil_iff.1 hd) h
    | cons l d => rw [List.map_cons, List.prod_cons, map_mul, constForm_ι, zero_mul]
  | zero => exact map_zero _
  | add _ _ _ _ ih ih' => rw [map_add, ih, ih', add_zero]
  | smul c _ _ ih => rw [map_smul, ih, smul_zero]

/-- An interchange element has no constant term. -/
theorem constForm_eq_zero_of_mem_exch {x y : List I} {ρ : PreCell k I (HalfGen I)}
    (hρ : ρ ∈ exch k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () x y) : constForm k ρ = 0 := by
  obtain ⟨p, g, q, g', r, -, -, rfl⟩ := hρ
  simp [constForm_ι]

/-- The constant term vanishes on the relations from a word `w` to itself as soon as it
vanishes on every generating relation whose source word, with the words written around it, is
`w`. -/
theorem constForm_eq_zero_of_mem_ideal
    {R : Unit → List I → List I → Set (PreCell k I (HalfGen I))} {w : List I}
    (hw : ∀ (u v x' y' : List I) (ρ : PreCell k I (HalfGen I)), ρ ∈ R () x' y' →
      u ++ x' ++ v = w → constForm k ρ = 0)
    {m : PreCell k I (HalfGen I)}
    (hm : m ∈ ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod R () w w) : constForm k m = 0 := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨u, v, x', y', ρ, α, β, hR, hρ, hα, hβ, rfl⟩ := hm
    rw [map_mul, map_mul, constForm_whisk]
    by_cases e : u ++ x' ++ v = w
    · rcases hR with hR | hR
      · rw [hw u v x' y' ρ hR e, mul_zero, zero_mul]
      · rw [constForm_eq_zero_of_mem_exch hR, mul_zero, zero_mul]
    · rw [constForm_eq_zero_of_mem_cells_of_ne (Ne.symm e) hα, zero_mul, zero_mul]
  | zero => exact map_zero _
  | add _ _ _ _ ih ih' => rw [map_add, ih, ih', add_zero]
  | smul c _ _ ih => rw [map_smul, ih, smul_zero]

/-- The relations of `B` do not start from the empty word. -/
theorem ne_nil_of_mem_halfRel {Q : I → I → MvPolynomial (Fin 2) k} {x y : List I}
    {ρ : PreCell k I (HalfGen I)} (hρ : ρ ∈ halfRel k Q x y) : x ≠ [] := by
  rcases hρ with ⟨s, t, -, rfl, -, -⟩ | ⟨s, rfl, -, -⟩ | ⟨s, t, -, rfl, -, -⟩ |
    ⟨s, t, -, rfl, -, -⟩ | ⟨s, rfl, -, -⟩ | ⟨s, rfl, -, -⟩ | ⟨s, t, u, -, rfl, -, -⟩ |
    ⟨s, t, -, rfl, -, -⟩ <;> exact List.cons_ne_nil _ _

/-- The constant term vanishes on the relations of `B` from the empty word to itself. -/
theorem constForm_eq_zero_of_mem_ideal_nil (Q : I → I → MvPolynomial (Fin 2) k)
    {m : PreCell k I (HalfGen I)}
    (hm : m ∈ ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod (fun _ x y => halfRel k Q x y) () [] []) : constForm k m = 0 := by
  refine constForm_eq_zero_of_mem_ideal (fun u v x' y' ρ hρ e => ?_) hm
  have h1 : x' = [] := by
    have h2 := congrArg List.length e
    simp only [List.length_append, List.length_nil] at h2
    exact List.eq_nil_of_length_eq_zero (by omega)
  exact absurd h1 (ne_nil_of_mem_halfRel hρ)

/-- For two colours, the constant term vanishes on the relations of `B` from the word `[0, 1]`
to itself as soon as `Q 0 1` has no constant term. -/
theorem constForm_eq_zero_of_mem_ideal_zero_one (Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k)
    (hQ : (Q 0 1).coeff 0 = 0) {m : PreCell k (Fin 2) (HalfGen (Fin 2))}
    (hm : m ∈ ideal k (fun (_ : Fin 2) (a : Unit) => a) (fun _ : HalfGen (Fin 2) => ())
      HalfGen.dom HalfGen.cod (fun _ x y => halfRel k Q x y) () [0, 1] [0, 1]) :
    constForm k m = 0 := by
  refine constForm_eq_zero_of_mem_ideal (fun u v x' y' ρ hρ e => ?_) hm
  have hlen := congrArg List.length e
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have two : ∀ a b : Fin 2, x' = [a, b] → a = 0 ∧ b = 1 := by
    intro a b hx
    subst hx
    simp only [List.length_cons, List.length_nil] at hlen
    obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain rfl : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [List.nil_append, List.append_nil, List.cons.injEq, and_true] at e
    exact e
  have three : ∀ a b c : Fin 2, x' = [a, b, c] → False := by
    intro a b c hx
    subst hx
    simp only [List.length_cons, List.length_nil] at hlen
    omega
  rcases hρ with ⟨s, t, -, h, -, rfl⟩ | ⟨s, h, -, -⟩ | ⟨s, t, -, -, -, rfl⟩ |
    ⟨s, t, -, -, -, rfl⟩ | ⟨s, h, -, -⟩ | ⟨s, h, -, -⟩ | ⟨s, t, u', -, h, -, -⟩ |
    ⟨s, t, -, h, -, -⟩
  · obtain ⟨rfl, rfl⟩ := two s t h
    rw [map_sub, map_mul, halfCross, constForm_ι, zero_mul, zero_sub, neg_eq_zero,
      KLRAlgebra.map_evalTwo, map_one, halfDot, halfDot, constForm_ι, constForm_ι,
      KLRAlgebra.evalTwo]
    refine Finset.sum_eq_zero fun m hm => ?_
    by_cases h0 : m 0 = 0
    · by_cases h1 : m 1 = 0
      · rw [show m = 0 from Finsupp.ext (Fin.forall_fin_two.2 ⟨h0, h1⟩), hQ, zero_smul]
      · rw [zero_pow h1, mul_zero, smul_zero]
    · rw [zero_pow h0, mul_zero, zero_mul, smul_zero]
  · exact absurd ((two s s h).1.symm.trans (two s s h).2) (by decide)
  · simp [halfCross, halfDot, constForm_ι]
  · simp [halfCross, halfDot, constForm_ι]
  · exact absurd ((two s s h).1.symm.trans (two s s h).2) (by decide)
  · exact absurd ((two s s h).1.symm.trans (two s s h).2) (by decide)
  · exact (three s t u' h).elim
  · exact (three s t s h).elim

/-- For two colours over a nontrivial ring, the identity of `E_0 E_1` is not zero as soon as
`Q 0 1` has no constant term. -/
theorem halfId_zero_one_ne_zero [Nontrivial k] (Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k)
    (hQ : (Q 0 1).coeff 0 = 0) :
    𝟙 ((halfWord [1] : ((PresentedBicategory.mk ()) : PresentedBicategory k (fun (_ : Fin 2) (a :
        Unit) => a)
      (fun _ : HalfGen (Fin 2) => ()) HalfGen.dom HalfGen.cod fun _ x y => halfRel k Q x y) ⟶
        (PresentedBicategory.mk ())) ≫ halfWord [0]) ≠ 0 := by
  intro h
  rw [id_eq_cell, cell_eq_zero_iff] at h
  have h1 := constForm_eq_zero_of_mem_ideal_zero_one Q hQ h
  rw [map_one] at h1
  exact one_ne_zero h1

end ConstForm

section NilHecke

variable {I : Type u} {k : Type w} [CommRing k]
  {R : Unit → List I → List I → Set (PreCell k I (HalfGen I))}

/-- Two generators of `B` side by side whose source and target words agree commute modulo the
relations. -/
theorem halfExch_mem_ideal (p q r : List I) (g g' : HalfGen I)
    (hg : HalfGen.cod g = HalfGen.dom g) (hg' : HalfGen.cod g' = HalfGen.dom g') :
    FreeAlgebra.ι k (p, g, q ++ HalfGen.dom g' ++ r) *
        FreeAlgebra.ι k (p ++ HalfGen.dom g ++ q, g', r) -
      FreeAlgebra.ι k (p ++ HalfGen.dom g ++ q, g', r) *
        FreeAlgebra.ι k (p, g, q ++ HalfGen.dom g' ++ r) ∈
      ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R ()
        (p ++ HalfGen.dom g ++ (q ++ HalfGen.dom g' ++ r))
        (p ++ HalfGen.dom g ++ (q ++ HalfGen.dom g' ++ r)) := by
  apply mem_ideal_of_mem_exch
  refine ⟨p, g, q, g', r, ?_, ?_, ?_⟩
  · simp [IsDiag, hg, hg', List.append_assoc]
  · simp [IsDiag, hg, hg', List.append_assoc]
  · rw [hg, hg']

variable (k) in
/-- The dot on the strand `a` of `a + 1 + c` strands of colour `s`. -/
def oneDot (s : I) (a c : ℕ) : PreCell k I (HalfGen I) :=
  halfDot k (List.replicate a s) s (List.replicate c s)

variable (k) in
/-- The crossing of the strands `a` and `a + 1` of `a + 2 + c` strands of colour `s`. -/
def oneCross (s : I) (a c : ℕ) : PreCell k I (HalfGen I) :=
  halfCross k (List.replicate a s) s s (List.replicate c s)

/-- A dot on one of `n` strands of one colour is a diagram. -/
theorem oneDot_mem_cells (s : I) {a c n : ℕ} (h : a + 1 + c = n) :
    oneDot k s a c ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
      HalfGen.dom HalfGen.cod () (List.replicate n s) (List.replicate n s) := by
  have h1 := halfDot_mem_cells (k := k) (List.replicate a s) s (List.replicate c s)
  have e : List.replicate a s ++ [s] ++ List.replicate c s = List.replicate n s := by
    subst h
    simp [List.replicate_add]
  rw [e] at h1
  exact h1

/-- A crossing of two neighbours among `n` strands of one colour is a diagram. -/
theorem oneCross_mem_cells (s : I) {a c n : ℕ} (h : a + 2 + c = n) :
    oneCross k s a c ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
      HalfGen.dom HalfGen.cod () (List.replicate n s) (List.replicate n s) := by
  have h1 := halfCross_mem_cells (k := k) (List.replicate a s) s s (List.replicate c s)
  have e : List.replicate a s ++ [s, s] ++ List.replicate c s = List.replicate n s := by
    subst h
    simp [List.replicate_add]
  rw [e] at h1
  exact h1

/-- Two dots on different strands commute. -/
theorem oneDot_comm (s : I) (a q c : ℕ) {n : ℕ} (h : a + 1 + q + 1 + c = n) :
    oneDot k s a (q + 1 + c) * oneDot k s (a + 1 + q) c -
        oneDot k s (a + 1 + q) c * oneDot k s a (q + 1 + c) ∈
      ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R ()
        (List.replicate n s) (List.replicate n s) := by
  have h1 := halfExch_mem_ideal (k := k) (R := R) (List.replicate a s) (List.replicate q s)
    (List.replicate c s) (s, none) (s, none) rfl rfl
  have e1 : List.replicate q s ++ HalfGen.dom ((s, none) : HalfGen I) ++ List.replicate c s =
      List.replicate (q + 1 + c) s := by simp [HalfGen.dom, List.replicate_add]
  have e2 : List.replicate a s ++ HalfGen.dom ((s, none) : HalfGen I) ++ List.replicate q s =
      List.replicate (a + 1 + q) s := by simp [HalfGen.dom, List.replicate_add]
  have e3 : List.replicate a s ++ HalfGen.dom ((s, none) : HalfGen I) ++
      List.replicate (q + 1 + c) s = List.replicate n s := by
    subst h
    simp [HalfGen.dom, List.replicate_add]
  rw [e1, e2, e3] at h1
  exact h1

/-- Two crossings of disjoint pairs of strands commute. -/
theorem oneCross_comm (s : I) (a q c : ℕ) {n : ℕ} (h : a + 2 + q + 2 + c = n) :
    oneCross k s a (q + 2 + c) * oneCross k s (a + 2 + q) c -
        oneCross k s (a + 2 + q) c * oneCross k s a (q + 2 + c) ∈
      ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R ()
        (List.replicate n s) (List.replicate n s) := by
  have h1 := halfExch_mem_ideal (k := k) (R := R) (List.replicate a s) (List.replicate q s)
    (List.replicate c s) (s, some s) (s, some s) rfl rfl
  have e1 : List.replicate q s ++ HalfGen.dom ((s, some s) : HalfGen I) ++
      List.replicate c s = List.replicate (q + 2 + c) s := by
    simp [HalfGen.dom, List.replicate_add]
  have e2 : List.replicate a s ++ HalfGen.dom ((s, some s) : HalfGen I) ++
      List.replicate q s = List.replicate (a + 2 + q) s := by
    simp [HalfGen.dom, List.replicate_add]
  have e3 : List.replicate a s ++ HalfGen.dom ((s, some s) : HalfGen I) ++
      List.replicate (q + 2 + c) s = List.replicate n s := by
    subst h
    simp [HalfGen.dom, List.replicate_add]
  rw [e1, e2, e3] at h1
  exact h1

/-- A dot commutes with a crossing of two strands to its right. -/
theorem oneDot_oneCross_comm (s : I) (a q c : ℕ) {n : ℕ} (h : a + 1 + q + 2 + c = n) :
    oneDot k s a (q + 2 + c) * oneCross k s (a + 1 + q) c -
        oneCross k s (a + 1 + q) c * oneDot k s a (q + 2 + c) ∈
      ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R ()
        (List.replicate n s) (List.replicate n s) := by
  have h1 := halfExch_mem_ideal (k := k) (R := R) (List.replicate a s) (List.replicate q s)
    (List.replicate c s) (s, none) (s, some s) rfl rfl
  have e1 : List.replicate q s ++ HalfGen.dom ((s, some s) : HalfGen I) ++
      List.replicate c s = List.replicate (q + 2 + c) s := by
    simp [HalfGen.dom, List.replicate_add]
  have e2 : List.replicate a s ++ HalfGen.dom ((s, none) : HalfGen I) ++
      List.replicate q s = List.replicate (a + 1 + q) s := by
    simp [HalfGen.dom, List.replicate_add]
  have e3 : List.replicate a s ++ HalfGen.dom ((s, none) : HalfGen I) ++
      List.replicate (q + 2 + c) s = List.replicate n s := by
    subst h
    simp [HalfGen.dom, List.replicate_add]
  rw [e1, e2, e3] at h1
  exact h1

/-- A crossing commutes with a dot on a strand to its right. -/
theorem oneCross_oneDot_comm (s : I) (a q c : ℕ) {n : ℕ} (h : a + 2 + q + 1 + c = n) :
    oneCross k s a (q + 1 + c) * oneDot k s (a + 2 + q) c -
        oneDot k s (a + 2 + q) c * oneCross k s a (q + 1 + c) ∈
      ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R ()
        (List.replicate n s) (List.replicate n s) := by
  have h1 := halfExch_mem_ideal (k := k) (R := R) (List.replicate a s) (List.replicate q s)
    (List.replicate c s) (s, some s) (s, none) rfl rfl
  have e1 : List.replicate q s ++ HalfGen.dom ((s, none) : HalfGen I) ++
      List.replicate c s = List.replicate (q + 1 + c) s := by
    simp [HalfGen.dom, List.replicate_add]
  have e2 : List.replicate a s ++ HalfGen.dom ((s, some s) : HalfGen I) ++
      List.replicate q s = List.replicate (a + 2 + q) s := by
    simp [HalfGen.dom, List.replicate_add]
  have e3 : List.replicate a s ++ HalfGen.dom ((s, some s) : HalfGen I) ++
      List.replicate (q + 1 + c) s = List.replicate n s := by
    subst h
    simp [HalfGen.dom, List.replicate_add]
  rw [e1, e2, e3] at h1
  exact h1

section Relations

variable {Q : I → I → MvPolynomial (Fin 2) k} (hR : ∀ x y, halfRel k Q x y ⊆ R () x y)

include hR

/-- A crossing of two strands of one colour squares to zero. -/
theorem oneCross_sq (s : I) (a c : ℕ) {n : ℕ} (h : a + 2 + c = n) :
    oneCross k s a c * oneCross k s a c ∈
      ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R ()
        (List.replicate n s) (List.replicate n s) := by
  have h1 := whisk_mem_ideal (a := ()) (List.replicate a s) (List.replicate c s)
    (halfRel_mem_ideal hR (Q := Q) (Or.inr (Or.inl ⟨s, rfl, rfl, rfl⟩)))
  have e : List.replicate a s ++ [s, s] ++ List.replicate c s = List.replicate n s := by
    subst h
    simp [List.replicate_add]
  rw [e] at h1
  simpa only [map_mul, halfCross, oneCross, whisk_ι, List.append_nil, List.nil_append] using h1

/-- On strands of one colour, `x_{a+1} τ_a - τ_a x_a + 1 = 0`. -/
theorem oneDot_succ_oneCross_sub (s : I) (a c : ℕ) {n : ℕ} (h : a + 2 + c = n) :
    oneDot k s (a + 1) c * oneCross k s a c - oneCross k s a c * oneDot k s a (c + 1) + 1 ∈
      ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R ()
        (List.replicate n s) (List.replicate n s) := by
  have h1 := whisk_mem_ideal (a := ()) (List.replicate a s) (List.replicate c s)
    (halfRel_mem_ideal hR (Q := Q) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨s, rfl, rfl, rfl⟩)))))))
  have e : List.replicate a s ++ [s, s] ++ List.replicate c s = List.replicate n s := by
    subst h
    simp [List.replicate_add]
  have e1 : List.replicate a s ++ [s] = List.replicate (a + 1) s :=
    (List.replicate_succ' ..).symm
  have e2 : [s] ++ List.replicate c s = List.replicate (c + 1) s := rfl
  rw [e] at h1
  simpa only [map_mul, map_sub, map_add, map_one, halfCross, halfDot, oneCross, oneDot, whisk_ι,
    List.append_nil, List.nil_append, e1, e2] using h1

/-- On strands of one colour, `x_a τ_a - τ_a x_{a+1} - 1 = 0`. -/
theorem oneDot_oneCross_sub (s : I) (a c : ℕ) {n : ℕ} (h : a + 2 + c = n) :
    oneDot k s a (c + 1) * oneCross k s a c - oneCross k s a c * oneDot k s (a + 1) c - 1 ∈
      ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R ()
        (List.replicate n s) (List.replicate n s) := by
  have h1 := whisk_mem_ideal (a := ()) (List.replicate a s) (List.replicate c s)
    (halfRel_mem_ideal hR (Q := Q) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨s, rfl, rfl, rfl⟩))))))
  have e : List.replicate a s ++ [s, s] ++ List.replicate c s = List.replicate n s := by
    subst h
    simp [List.replicate_add]
  have e1 : List.replicate a s ++ [s] = List.replicate (a + 1) s :=
    (List.replicate_succ' ..).symm
  have e2 : [s] ++ List.replicate c s = List.replicate (c + 1) s := rfl
  rw [e] at h1
  simpa only [map_mul, map_sub, map_add, map_one, halfCross, halfDot, oneCross, oneDot, whisk_ι,
    List.append_nil, List.nil_append, e1, e2] using h1

/-- The braid relation for three neighbouring strands of one colour. -/
theorem oneCross_braid (s : I) (a c : ℕ) {n : ℕ} (h : a + 3 + c = n) :
    oneCross k s a (c + 1) * oneCross k s (a + 1) c * oneCross k s a (c + 1) -
        oneCross k s (a + 1) c * oneCross k s a (c + 1) * oneCross k s (a + 1) c ∈
      ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R ()
        (List.replicate n s) (List.replicate n s) := by
  have h1 := whisk_mem_ideal (a := ()) (List.replicate a s) (List.replicate c s)
    (halfRel_mem_ideal hR (Q := Q) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨s, s, s, Or.inr ⟨rfl, rfl⟩, rfl, rfl, rfl⟩))))))))
  have e : List.replicate a s ++ [s, s, s] ++ List.replicate c s = List.replicate n s := by
    subst h
    simp [List.replicate_add]
  have e1 : List.replicate a s ++ [s] = List.replicate (a + 1) s :=
    (List.replicate_succ' ..).symm
  have e2 : [s] ++ List.replicate c s = List.replicate (c + 1) s := rfl
  rw [e] at h1
  simpa only [map_mul, map_sub, map_add, map_one, halfCross, halfDot, oneCross, oneDot, whisk_ι,
    List.append_nil, List.nil_append, e1, e2] using h1

end Relations

section Class

variable (R) in
open Classical in
/-- The class of a span of diagrams from the word `w` to itself, in the opposite of the ring
of endomorphisms of `w`, so that products are taken in the order of the diagrams; it is zero on
the elements that are not such spans. -/
noncomputable def cls (w : List I) (m : PreCell k I (HalfGen I)) :
    (End (halfWord w : ((PresentedBicategory.mk ()) : PresentedBicategory k (fun (_ : I) (a : Unit)
        => a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶ (PresentedBicategory.mk ())))ᵐᵒᵖ :=
  if h : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () w w then MulOpposite.op (cell _ _ m h) else 0

variable {w : List I} {m m' : PreCell k I (HalfGen I)}

theorem cls_of_mem (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
    HalfGen.dom HalfGen.cod () w w) :
    cls R w m = MulOpposite.op (cell (halfWord w) (halfWord w) m hm) :=
  dif_pos hm

theorem cls_one : cls R w (1 : PreCell k I (HalfGen I)) = 1 :=
  cls_of_mem (one_mem_cells _ _)

theorem cls_mul (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
    HalfGen.dom HalfGen.cod () w w)
    (hm' : m' ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
      HalfGen.dom HalfGen.cod () w w) :
    cls R w (m * m') = cls R w m * cls R w m' := by
  rw [cls_of_mem (mul_mem_cells hm hm'), cls_of_mem hm, cls_of_mem hm']
  rfl

theorem cls_add (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
    HalfGen.dom HalfGen.cod () w w)
    (hm' : m' ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
      HalfGen.dom HalfGen.cod () w w) :
    cls R w (m + m') = cls R w m + cls R w m' := by
  rw [cls_of_mem (add_mem hm hm'), cls_of_mem hm, cls_of_mem hm', ← MulOpposite.op_add]
  rfl

theorem cls_eq_of_sub_mem (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a)
    (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod () w w)
    (hm' : m' ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
      HalfGen.dom HalfGen.cod () w w)
    (h : m - m' ∈ ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod R () w w) : cls R w m = cls R w m' := by
  rw [cls_of_mem hm, cls_of_mem hm']
  exact congrArg MulOpposite.op (cell_eq_cell_iff.2 h)

theorem cls_eq_zero (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a)
    (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod () w w)
    (h : m ∈ ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod R () w w) : cls R w m = 0 := by
  rw [cls_of_mem hm]
  exact congrArg MulOpposite.op (cell_eq_zero_iff.2 h)

theorem cls_pow (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
    HalfGen.dom HalfGen.cod () w w) (e : ℕ) : cls R w (m ^ e) = cls R w m ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, cls_one]
  | succ e ih => rw [pow_succ, pow_succ, cls_mul (pow_mem_cells hm e) hm, ih]

theorem cls_list_prod (l : List (PreCell k I (HalfGen I)))
    (hl : ∀ x ∈ l, x ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
      HalfGen.dom HalfGen.cod () w w) :
    cls R w l.prod = (l.map (cls R w)).prod := by
  induction l with
  | nil => rw [List.prod_nil, List.map_nil, List.prod_nil, cls_one]
  | cons x l ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons,
      cls_mul (hl x List.mem_cons_self)
        (halfProd_mem_cells l fun y hy => hl y (List.mem_cons_of_mem _ hy)),
      ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]

end Class

section Idempotent

variable {Q : I → I → MvPolynomial (Fin 2) k} (hR : ∀ x y, halfRel k Q x y ⊆ R () x y)

include hR

/-- The classes of the dots and of the crossings of neighbours on `n` strands of one colour
satisfy the relations of the nilHecke ring, for the product in the order of the diagrams. -/
theorem isNilHecke_cls (s : I) (n : ℕ) :
    KLRAlgebra.IsNilHecke (fun a => cls R (List.replicate n s) (oneDot k s a (n - 1 - a)))
      (fun a => cls R (List.replicate n s) (oneCross k s a (n - 2 - a))) n where
  dot_comm a b ha hb := by
    have ma := oneDot_mem_cells (k := k) s (a := a) (c := n - 1 - a) (n := n) (by omega)
    have mb := oneDot_mem_cells (k := k) s (a := b) (c := n - 1 - b) (n := n) (by omega)
    show cls R _ _ * cls R _ _ = cls R _ _ * cls R _ _
    rw [← cls_mul ma mb, ← cls_mul mb ma]
    refine cls_eq_of_sub_mem (mul_mem_cells ma mb) (mul_mem_cells mb ma) ?_
    rcases lt_trichotomy a b with h | h | h
    · have h1 := oneDot_comm (k := k) (R := R) s a (b - a - 1) (n - 1 - b) (n := n) (by omega)
      rw [show b - a - 1 + 1 + (n - 1 - b) = n - 1 - a by omega,
        show a + 1 + (b - a - 1) = b by omega] at h1
      exact h1
    · subst h
      rw [sub_self]
      exact zero_mem _
    · have h1 := oneDot_comm (k := k) (R := R) s b (a - b - 1) (n - 1 - a) (n := n) (by omega)
      rw [show a - b - 1 + 1 + (n - 1 - a) = n - 1 - b by omega,
        show b + 1 + (a - b - 1) = a by omega] at h1
      rw [← neg_sub]
      exact neg_mem h1
  cross_sq a ha := by
    have mt := oneCross_mem_cells (k := k) s (a := a) (c := n - 2 - a) (n := n) (by omega)
    show cls R _ _ * cls R _ _ = 0
    rw [← cls_mul mt mt]
    exact cls_eq_zero (mul_mem_cells mt mt) (oneCross_sq hR s a (n - 2 - a) (by omega))
  cross_comm a b hab hb := by
    have ma := oneCross_mem_cells (k := k) s (a := a) (c := n - 2 - a) (n := n) (by omega)
    have mb := oneCross_mem_cells (k := k) s (a := b) (c := n - 2 - b) (n := n) (by omega)
    show cls R _ _ * cls R _ _ = cls R _ _ * cls R _ _
    rw [← cls_mul ma mb, ← cls_mul mb ma]
    refine cls_eq_of_sub_mem (mul_mem_cells ma mb) (mul_mem_cells mb ma) ?_
    have h1 := oneCross_comm (k := k) (R := R) s a (b - a - 2) (n - 2 - b) (n := n) (by omega)
    rw [show b - a - 2 + 2 + (n - 2 - b) = n - 2 - a by omega,
      show a + 2 + (b - a - 2) = b by omega] at h1
    exact h1
  cross_dot a b ha hb hba hba' := by
    have mt := oneCross_mem_cells (k := k) s (a := a) (c := n - 2 - a) (n := n) (by omega)
    have mx := oneDot_mem_cells (k := k) s (a := b) (c := n - 1 - b) (n := n) (by omega)
    show cls R _ _ * cls R _ _ = cls R _ _ * cls R _ _
    rw [← cls_mul mt mx, ← cls_mul mx mt]
    refine cls_eq_of_sub_mem (mul_mem_cells mt mx) (mul_mem_cells mx mt) ?_
    rcases lt_or_gt_of_ne hba with h | h
    · have h1 := oneDot_oneCross_comm (k := k) (R := R) s b (a - b - 1) (n - 2 - a) (n := n)
        (by omega)
      rw [show a - b - 1 + 2 + (n - 2 - a) = n - 1 - b by omega,
        show b + 1 + (a - b - 1) = a by omega] at h1
      rw [← neg_sub]
      exact neg_mem h1
    · have h1 := oneCross_oneDot_comm (k := k) (R := R) s a (b - a - 2) (n - 1 - b) (n := n)
        (by omega)
      rw [show b - a - 2 + 1 + (n - 1 - b) = n - 2 - a by omega,
        show a + 2 + (b - a - 2) = b by omega] at h1
      exact h1
  cross_dot_lo a ha := by
    have mt := oneCross_mem_cells (k := k) s (a := a) (c := n - 2 - a) (n := n) (by omega)
    have mx := oneDot_mem_cells (k := k) s (a := a) (c := n - 1 - a) (n := n) (by omega)
    have mx' := oneDot_mem_cells (k := k) s (a := a + 1) (c := n - 2 - a) (n := n) (by omega)
    show cls R _ _ * cls R _ _ = cls R _ (oneDot k s (a + 1) (n - 1 - (a + 1))) * cls R _ _ + 1
    rw [show n - 1 - (a + 1) = n - 2 - a by omega, ← cls_one (R := R) (w := List.replicate n s),
      ← cls_mul mt mx, ← cls_mul mx' mt, ← cls_add (mul_mem_cells mx' mt) (one_mem_cells _ _)]
    refine cls_eq_of_sub_mem (mul_mem_cells mt mx)
      (add_mem (mul_mem_cells mx' mt) (one_mem_cells _ _)) ?_
    have h1 := oneDot_succ_oneCross_sub hR s a (n - 2 - a) (n := n) (by omega)
    rw [show n - 2 - a + 1 = n - 1 - a by omega] at h1
    have h2 := neg_mem h1
    convert h2 using 1
    abel
  dot_cross_lo a ha := by
    have mt := oneCross_mem_cells (k := k) s (a := a) (c := n - 2 - a) (n := n) (by omega)
    have mx := oneDot_mem_cells (k := k) s (a := a) (c := n - 1 - a) (n := n) (by omega)
    have mx' := oneDot_mem_cells (k := k) s (a := a + 1) (c := n - 2 - a) (n := n) (by omega)
    show cls R _ _ * cls R _ _ = cls R _ _ * cls R _ (oneDot k s (a + 1) (n - 1 - (a + 1))) + 1
    rw [show n - 1 - (a + 1) = n - 2 - a by omega, ← cls_one (R := R) (w := List.replicate n s),
      ← cls_mul mx mt, ← cls_mul mt mx', ← cls_add (mul_mem_cells mt mx') (one_mem_cells _ _)]
    refine cls_eq_of_sub_mem (mul_mem_cells mx mt)
      (add_mem (mul_mem_cells mt mx') (one_mem_cells _ _)) ?_
    have h1 := oneDot_oneCross_sub hR s a (n - 2 - a) (n := n) (by omega)
    rw [show n - 2 - a + 1 = n - 1 - a by omega] at h1
    convert h1 using 1
    abel
  braid a ha := by
    have mt := oneCross_mem_cells (k := k) s (a := a) (c := n - 2 - a) (n := n) (by omega)
    have mt' := oneCross_mem_cells (k := k) s (a := a + 1) (c := n - 3 - a) (n := n) (by omega)
    show cls R _ _ * cls R _ (oneCross k s (a + 1) (n - 2 - (a + 1))) * cls R _ _ =
      cls R _ (oneCross k s (a + 1) (n - 2 - (a + 1))) * cls R _ _ *
        cls R _ (oneCross k s (a + 1) (n - 2 - (a + 1)))
    rw [show n - 2 - (a + 1) = n - 3 - a by omega, ← cls_mul mt mt',
      ← cls_mul (mul_mem_cells mt mt') mt, ← cls_mul mt' mt, ← cls_mul (mul_mem_cells mt' mt) mt']
    refine cls_eq_of_sub_mem (mul_mem_cells (mul_mem_cells mt mt') mt)
      (mul_mem_cells (mul_mem_cells mt' mt) mt') ?_
    have h1 := oneCross_braid hR s a (n - 3 - a) (n := n) (by omega)
    rw [show n - 3 - a + 1 = n - 2 - a by omega] at h1
    exact h1

/-- The class of the staircase of dots is the staircase of the classes of the dots. -/
theorem cls_halfStair (s : I) (n : ℕ) :
    cls R (List.replicate n s) (halfStair k s n) =
      KLRAlgebra.nilStair (fun a => cls R (List.replicate n s) (oneDot k s a (n - 1 - a))) n := by
  rw [KLRAlgebra.nilStair_eq_prod _ n (isNilHecke_cls hR s n).dot_comm n le_rfl]
  unfold halfStair
  rw [cls_list_prod _ (fun x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact pow_mem_cells (oneDot_mem_cells s (by have := List.mem_range.1 hr; omega)) _),
    List.map_map]
  refine congrArg List.prod (List.map_congr_left fun r hr => ?_)
  exact cls_pow (oneDot_mem_cells s (by have := List.mem_range.1 hr; omega)) _

omit hR in
/-- The class of the crossing of all the strands is the longest word in the classes of the
crossings. -/
theorem cls_halfLong (s : I) (n : ℕ) :
    cls R (List.replicate n s) (halfLong k s n) =
      KLRAlgebra.nilLong (fun a => cls R (List.replicate n s) (oneCross k s a (n - 2 - a))) n := by
  rw [KLRAlgebra.nilLong_eq_prod]
  unfold halfLong
  have hmem : ∀ j ∈ List.range n, ∀ x ∈ (List.range j).map fun r =>
      halfCross k (List.replicate (j - 1 - r) s) s s (List.replicate (n - 1 - (j - r)) s),
      x ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
        HalfGen.cod () (List.replicate n s) (List.replicate n s) := by
    intro j hj x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    have hj' := List.mem_range.1 hj
    have hr' := List.mem_range.1 hr
    exact oneCross_mem_cells s (by omega)
  rw [cls_list_prod _ (fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact halfProd_mem_cells _ (hmem j hj)), List.map_map]
  refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
  rw [KLRAlgebra.nilCyc_eq_prod]
  show cls R _ (List.prod _) = _
  rw [cls_list_prod _ (hmem j hj), List.map_map]
  refine congrArg List.prod (List.map_congr_left fun r hr => ?_)
  have hr' := List.mem_range.1 hr
  show cls R _ (halfCross k _ s s (List.replicate (n - 1 - (j - r)) s)) =
    cls R _ (halfCross k _ s s (List.replicate (n - 2 - (j - 1 - r)) s))
  rw [show n - 1 - (j - r) = n - 2 - (j - 1 - r) by omega]

/-- On `n` strands of one colour, the endomorphism `b_n`, the staircase of dots followed by
the crossing of all the strands, is an idempotent. -/
theorem halfDivCell_comp_self (s : I) (n : ℕ) :
    (halfDivCell s n : (halfWord (List.replicate n s) : ((PresentedBicategory.mk ()) :
        PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶
        (PresentedBicategory.mk ())) ⟶ halfWord (List.replicate n s)) ≫ halfDivCell s n =
            halfDivCell s n := by
  have h := (isNilHecke_cls hR s n).stair_mul_long_mul_self (le_refl n)
  rw [← cls_halfStair hR, ← cls_halfLong,
    ← cls_mul (halfStair_mem_cells s n) (halfLong_mem_cells s n),
    cls_of_mem (mul_mem_cells (halfStair_mem_cells s n) (halfLong_mem_cells s n))] at h
  exact MulOpposite.op_injective h

/-- On `n` strands of one colour, the crossing of all the strands, then the staircase of dots,
then the crossing of all the strands again is the crossing of all the strands. -/
theorem halfLong_mul_halfStair_mul_halfLong (s : I) (n : ℕ) :
    (cell (halfWord (List.replicate n s)) (halfWord (List.replicate n s))
        (halfLong k s n * halfStair k s n * halfLong k s n)
        (mul_mem_cells (mul_mem_cells (halfLong_mem_cells s n) (halfStair_mem_cells s n))
          (halfLong_mem_cells s n)) :
      (halfWord (List.replicate n s) : (PresentedBicategory.mk () : PresentedBicategory k
        (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶
          PresentedBicategory.mk ()) ⟶ halfWord (List.replicate n s)) =
      cell (halfWord (List.replicate n s)) (halfWord (List.replicate n s)) (halfLong k s n)
        (halfLong_mem_cells s n) := by
  have h := (isNilHecke_cls hR s n).mul_nilStair_mul_nilLong (le_refl n)
    (KLRAlgebra.nilLong (fun a => cls R (List.replicate n s) (oneCross k s a (n - 2 - a))) n)
    fun a ha => (isNilHecke_cls hR s n).nilLong_mul_cross ha (le_refl n)
  rw [← cls_halfStair hR, ← cls_halfLong,
    ← cls_mul (halfLong_mem_cells s n) (halfStair_mem_cells s n),
    ← cls_mul (mul_mem_cells (halfLong_mem_cells s n) (halfStair_mem_cells s n))
      (halfLong_mem_cells s n),
    cls_of_mem (mul_mem_cells (mul_mem_cells (halfLong_mem_cells s n) (halfStair_mem_cells s n))
      (halfLong_mem_cells s n)), cls_of_mem (halfLong_mem_cells s n)] at h
  exact MulOpposite.op_injective h

/-- On `n` strands of one colour, the crossing of all the strands followed by the staircase of
dots, which is `b_n` turned upside down, is an idempotent. -/
theorem halfLong_mul_halfStair_comp_self (s : I) (n : ℕ) :
    (cell (halfWord (List.replicate n s)) (halfWord (List.replicate n s))
        (halfLong k s n * halfStair k s n)
        (mul_mem_cells (halfLong_mem_cells s n) (halfStair_mem_cells s n)) :
      (halfWord (List.replicate n s) : (PresentedBicategory.mk () : PresentedBicategory k
        (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶
          PresentedBicategory.mk ()) ⟶ halfWord (List.replicate n s)) ≫
        cell (halfWord (List.replicate n s)) (halfWord (List.replicate n s))
          (halfLong k s n * halfStair k s n)
          (mul_mem_cells (halfLong_mem_cells s n) (halfStair_mem_cells s n)) =
      cell (halfWord (List.replicate n s)) (halfWord (List.replicate n s))
        (halfLong k s n * halfStair k s n)
        (mul_mem_cells (halfLong_mem_cells s n) (halfStair_mem_cells s n)) := by
  have h := congrArg (· ≫ cell (halfWord (List.replicate n s)) (halfWord (List.replicate n s))
    (halfStair k s n) (halfStair_mem_cells s n)) (halfLong_mul_halfStair_mul_halfLong hR s n)
  exact (cell_congr (mul_assoc _ _ _).symm).trans h

omit hR in
/-- On two strands, `b_2` turned upside down is the crossing followed by the dot on the first
strand. -/
theorem halfLong_mul_halfStair_two (s : I) :
    (cell (halfWord (List.replicate 2 s)) (halfWord (List.replicate 2 s))
        (halfLong k s 2 * halfStair k s 2)
        (mul_mem_cells (halfLong_mem_cells s 2) (halfStair_mem_cells s 2)) :
      (halfWord (List.replicate 2 s) : (PresentedBicategory.mk () : PresentedBicategory k
        (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶
          PresentedBicategory.mk ()) ⟶ halfWord (List.replicate 2 s)) =
      halfCrossCell s s ≫ (halfWord [s] ◁ halfDotCell s) := by
  simp only [halfCrossCell, halfDotCell, whiskerLeft_cell, cell_comp_cell]
  exact cell_congr (by simp [halfStair, halfLong, halfDot, halfCross, halfWord, whisk_ι,
    List.range_succ])

end Idempotent

section Degree

/-- A product of homogeneous spans of diagrams is homogeneous of the sum of the degrees. -/
theorem halfProd_mem_homogeneousPart {α : Type*} (gdeg : HalfGen I → ℤ) (l : List α)
    (f : α → PreCell k I (HalfGen I)) (d : α → ℤ)
    (h : ∀ x ∈ l, f x ∈ PreCell.homogeneousPart k gdeg (d x)) :
    (l.map f).prod ∈ PreCell.homogeneousPart k gdeg (l.map d).sum := by
  induction l with
  | nil => simpa using one_mem_homogeneousPart (k := k) (gdeg := gdeg)
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact mul_mem_homogeneousPart (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The degrees of the staircase of dots and of the crossing of all the strands cancel. -/
theorem stair_long_degree (p : ℤ) (n : ℕ) :
    ((List.range n).map fun r => ((n - 1 - r : ℕ) : ℤ) * p).sum +
      ((List.range n).map fun j => ((List.range j).map fun _ => -p).sum).sum = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ((List.range (n + 1)).map fun r => ((n + 1 - 1 - r : ℕ) : ℤ) * p).sum =
        (n : ℤ) * p + ((List.range n).map fun r => ((n - 1 - r : ℕ) : ℤ) * p).sum := by
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
      show ((n + 1 - 1 - (r + 1) : ℕ) : ℤ) * p = _
      congr 2
      omega
    have h2 : ((List.range (n + 1)).map fun j => ((List.range j).map fun _ => -p).sum).sum =
        ((List.range n).map fun j => ((List.range j).map fun _ => -p).sum).sum + (n : ℤ) * -p := by
      rw [List.range_succ, List.map_append, List.sum_append]
      simp
    rw [h1, h2]
    linear_combination ih

/-- The span of diagrams `b_n` is homogeneous of degree zero. -/
theorem halfStair_mul_halfLong_mem_homogeneousPart (c : I → I → ℤ) (s : I) (n : ℕ) :
    halfStair k s n * halfLong k s n ∈ PreCell.homogeneousPart k (halfDeg c) 0 := by
  have h1 : halfStair k s n ∈ PreCell.homogeneousPart k (halfDeg c)
      ((List.range n).map fun r => ((n - 1 - r : ℕ) : ℤ) * c s s).sum :=
    halfProd_mem_homogeneousPart _ _ _ _ fun r _ =>
      pow_mem_homogeneousPart (halfDot_mem_homogeneousPart c _ s _) _
  have h2 : halfLong k s n ∈ PreCell.homogeneousPart k (halfDeg c)
      ((List.range n).map fun j => ((List.range j).map fun _ => -c s s).sum).sum :=
    halfProd_mem_homogeneousPart _ _ _ _ fun j _ =>
      halfProd_mem_homogeneousPart _ _ _ _ fun r _ => halfCross_mem_homogeneousPart c _ s s _
  exact mem_homogeneousPart_of_eq (mul_mem_homogeneousPart h1 h2) (stair_long_degree _ n)

/-- The degree of the staircase of dots on `n` strands. -/
theorem stair_degree (p : ℤ) (n : ℕ) :
    ((List.range n).map fun r => ((n - 1 - r : ℕ) : ℤ) * p).sum = (n.choose 2 : ℤ) * p := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ((List.range (n + 1)).map fun r => ((n + 1 - 1 - r : ℕ) : ℤ) * p).sum =
        (n : ℤ) * p + ((List.range n).map fun r => ((n - 1 - r : ℕ) : ℤ) * p).sum := by
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
      show ((n + 1 - 1 - (r + 1) : ℕ) : ℤ) * p = _
      congr 2
      omega
    rw [h1, ih, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    ring

/-- The staircase of dots on `n` strands of colour `s` is homogeneous of degree
`n (n - 1) / 2` times the degree of a dot. -/
theorem halfStair_mem_homogeneousPart (c : I → I → ℤ) (s : I) (n : ℕ) :
    halfStair k s n ∈ PreCell.homogeneousPart k (halfDeg c) ((n.choose 2 : ℤ) * c s s) :=
  mem_homogeneousPart_of_eq
    (halfProd_mem_homogeneousPart _ _ _ _ fun _ _ =>
      pow_mem_homogeneousPart (halfDot_mem_homogeneousPart c _ s _) _)
    (stair_degree (c s s) n)

/-- The crossing of all of `n` strands of colour `s` is homogeneous of degree `n (n - 1) / 2`
times the degree of a crossing. -/
theorem halfLong_mem_homogeneousPart (c : I → I → ℤ) (s : I) (n : ℕ) :
    halfLong k s n ∈ PreCell.homogeneousPart k (halfDeg c) (-((n.choose 2 : ℤ) * c s s)) :=
  mem_homogeneousPart_of_eq
    (halfProd_mem_homogeneousPart _ _ _ _ fun _ _ =>
      halfProd_mem_homogeneousPart _ _ _ _ fun _ _ => halfCross_mem_homogeneousPart c _ s s _)
    (by linear_combination stair_long_degree (c s s) n - stair_degree (c s s) n)

end Degree

end NilHecke

section CellAlgebra

variable {X : Type*} {L : Type*} {G : Type*} {k : Type*} [CommRing k] {act : L → X → X}
  {reg : G → X} {dom cod : G → List L} {R : X → List L → List L → Set (PreCell k L G)}
  {a b : PresentedBicategory k act reg dom cod R}

/-- The class of a finite sum of spans of diagrams is the sum of the classes. -/
theorem cell_finsetSum {f g : a ⟶ b} {ι : Type*} (s : Finset ι) (m : ι → PreCell k L G)
    (hm : ∀ i, m i ∈ cells k act reg dom cod a.as f.1 g.1) :
    cell f g (∑ i ∈ s, m i) (Submodule.sum_mem _ fun i _ => hm i) =
      ∑ i ∈ s, cell f g (m i) (hm i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ((cell_congr Finset.sum_empty).trans (cell_zero f g)).trans Finset.sum_empty.symm
  | insert i s hi ih =>
    exact ((cell_congr (Finset.sum_insert hi)).trans
      (cell_add (hm i) (Submodule.sum_mem _ fun i _ => hm i))).trans
        ((congrArg (cell f g (m i) (hm i) + ·) ih).trans
          (Finset.sum_insert (f := fun i => cell f g (m i) (hm i)) hi).symm)

/-- The class of the value of a polynomial in two variables at two spans of diagrams from a
word to itself is the sum over the monomials `c u^p v^q` of `c` times the `p`-th power of the
first class followed by the `q`-th power of the second. -/
theorem cell_evalTwo (p : MvPolynomial (Fin 2) k) {f : a ⟶ b} {x y : PreCell k L G}
    (hx : x ∈ cells k act reg dom cod a.as f.1 f.1)
    (hy : y ∈ cells k act reg dom cod a.as f.1 f.1)
    (h : KLRAlgebra.evalTwo p 1 x y ∈ cells k act reg dom cod a.as f.1 f.1) :
    cell f f (KLRAlgebra.evalTwo p 1 x y) h =
      ∑ m ∈ p.support,
        p.coeff m • ((End.of (cell f f x hx) ^ m 0) ≫ (End.of (cell f f y hy) ^ m 1)) := by
  refine (cell_finsetSum p.support (fun m => p.coeff m • (1 * x ^ m 0 * y ^ m 1))
    fun m => Submodule.smul_mem _ _ (mul_mem_cells (mul_mem_cells (one_mem_cells _ _)
      (pow_mem_cells hx _)) (pow_mem_cells hy _))).trans ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [cell_pow, cell_pow]
  exact (cell_congr (by rw [one_mul])).trans
    (congrArg (p.coeff m • ·) (cell_comp_cell (pow_mem_cells hx _) (pow_mem_cells hy _)).symm)

/-- The class of the divided difference of a polynomial in two variables at three spans of
diagrams from a word to itself: the monomial `c u^p v^q` contributes `c` times the sum over
`j < p` of the `j`-th power of the first class, the `(p - 1 - j)`-th power of the third and the
`q`-th power of the second, in this order. -/
theorem cell_divDiff (p : MvPolynomial (Fin 2) k) {f : a ⟶ b} {x y z : PreCell k L G}
    (hx : x ∈ cells k act reg dom cod a.as f.1 f.1)
    (hy : y ∈ cells k act reg dom cod a.as f.1 f.1)
    (hz : z ∈ cells k act reg dom cod a.as f.1 f.1)
    (h : KLRAlgebra.divDiff p 1 x y z ∈ cells k act reg dom cod a.as f.1 f.1) :
    cell f f (KLRAlgebra.divDiff p 1 x y z) h =
      ∑ m ∈ p.support, p.coeff m • ∑ j ∈ Finset.range (m 0),
        (End.of (cell f f x hx) ^ j) ≫ (End.of (cell f f z hz) ^ (m 0 - 1 - j)) ≫
          (End.of (cell f f y hy) ^ m 1) := by
  have hj : ∀ (m : Fin 2 →₀ ℕ) (j : ℕ), 1 * x ^ j * z ^ (m 0 - 1 - j) * y ^ m 1 ∈
      cells k act reg dom cod a.as f.1 f.1 := fun m j =>
    mul_mem_cells (mul_mem_cells (mul_mem_cells (one_mem_cells _ _) (pow_mem_cells hx _))
      (pow_mem_cells hz _)) (pow_mem_cells hy _)
  refine (cell_finsetSum p.support (fun m => p.coeff m • ∑ j ∈ Finset.range (m 0),
    1 * x ^ j * z ^ (m 0 - 1 - j) * y ^ m 1)
    fun m => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => hj m j)).trans ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  refine congrArg (p.coeff m • ·) ((cell_finsetSum (Finset.range (m 0))
    (fun j => 1 * x ^ j * z ^ (m 0 - 1 - j) * y ^ m 1) (hj m)).trans ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cell_pow, cell_pow, cell_pow]
  exact (cell_congr (by rw [one_mul, mul_assoc])).trans
    ((cell_comp_cell (pow_mem_cells hx _)
      (mul_mem_cells (pow_mem_cells hz _) (pow_mem_cells hy _))).symm.trans
        (congrArg (cell f f (x ^ j) (pow_mem_cells hx _) ≫ ·)
          (cell_comp_cell (pow_mem_cells hz _) (pow_mem_cells hy _)).symm))

end CellAlgebra

section TwoColour

variable {I : Type u} {k : Type w} [CommRing k]
  {R : Unit → List I → List I → Set (PreCell k I (HalfGen I))}
  {Q : I → I → MvPolynomial (Fin 2) k} (hR : ∀ x y, halfRel k Q x y ⊆ R () x y)

/-- The dot on the first of two strands `E_s E_t` is the class of its diagram. -/
theorem whiskerLeft_halfDotCell (s t : I) :
    (halfWord [t] : ((PresentedBicategory.mk ()) : PresentedBicategory k (fun (_ : I) (a : Unit) =>
        a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶ (PresentedBicategory.mk ())) ◁
          halfDotCell s =
      cell (halfWord [t] ≫ halfWord [s]) (halfWord [t] ≫ halfWord [s]) (halfDot k [] s [t])
        (halfDot_mem_cells [] s [t]) := by
  rw [halfDotCell, whiskerLeft_cell]
  exact cell_congr (by simp [halfDot, halfWord, whisk_ι])

/-- The dot on the second of two strands `E_s E_t` is the class of its diagram. -/
theorem halfDotCell_whiskerRight (s t : I) :
    halfDotCell t ▷ (halfWord [s] : ((PresentedBicategory.mk ()) : PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶
        (PresentedBicategory.mk ())) =
      cell (halfWord [t] ≫ halfWord [s]) (halfWord [t] ≫ halfWord [s]) (halfDot k [s] t [])
        (halfDot_mem_cells [s] t []) := by
  rw [halfDotCell, cell_whiskerRight]
  exact cell_congr (by simp [halfDot, halfWord, whisk_ι])

include hR

/-- On two strands of different colours `s`, `t`, the crossing `τ_st` followed by `τ_ts` is the
class of the value of `Q s t` at the dots on the first and on the second strand. -/
theorem halfCross_comp_cross_eq_cell {s t : I} (hst : s ≠ t) :
    (halfCrossCell s t : (halfWord [t] ≫ halfWord [s] : ((PresentedBicategory.mk ()) :
        PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶
        (PresentedBicategory.mk ())) ⟶ halfWord [s] ≫ halfWord [t]) ≫ halfCrossCell t s =
      cell (halfWord [t] ≫ halfWord [s]) (halfWord [t] ≫ halfWord [s])
        (KLRAlgebra.evalTwo (Q s t) 1 (halfDot k [] s [t]) (halfDot k [s] t []))
        (halfEvalTwo_mem_cells _ (halfDot_mem_cells [] s [t]) (halfDot_mem_cells [s] t [])) :=
  cell_eq_cell_iff.2 (halfRel_mem_ideal hR (Q := Q) (Or.inl ⟨s, t, hst, rfl, rfl, rfl⟩))

/-- On two strands `E_s E_t` of different colours, the crossing `τ_st` followed by `τ_ts` is
`Q_st(x₁, x₂)`: the sum over the monomials `c u^p v^q` of `Q s t` of `c` times `p` dots on the
first strand followed by `q` dots on the second strand. -/
theorem halfCross_comp_cross {s t : I} (hst : s ≠ t) :
    (halfCrossCell s t : (halfWord [t] ≫ halfWord [s] : ((PresentedBicategory.mk ()) :
        PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶
        (PresentedBicategory.mk ())) ⟶ halfWord [s] ≫ halfWord [t]) ≫ halfCrossCell t s =
      ∑ m ∈ (Q s t).support, (Q s t).coeff m •
        ((End.of (halfWord [t] ◁ halfDotCell s) ^ m 0) ≫
          (End.of (halfDotCell t ▷ halfWord [s]) ^ m 1)) := by
  refine (halfCross_comp_cross_eq_cell hR hst).trans ?_
  rw [whiskerLeft_halfDotCell, halfDotCell_whiskerRight]
  exact cell_evalTwo (f := halfWord [t] ≫ halfWord [s]) (Q s t) (halfDot_mem_cells [] s [t])
    (halfDot_mem_cells [s] t []) _

/-- On two strands `E_s E_t` of different colours with `Q s t = u`, the crossing `τ_st`
followed by `τ_ts` is the dot on the first strand. -/
theorem halfCross_comp_cross_of_eq_X {s t : I} (hst : s ≠ t) (hQ : Q s t = MvPolynomial.X 0) :
    (halfCrossCell s t : (halfWord [t] ≫ halfWord [s] : ((PresentedBicategory.mk ()) :
        PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶
        (PresentedBicategory.mk ())) ⟶ halfWord [s] ≫ halfWord [t]) ≫ halfCrossCell t s =
      halfWord [t] ◁ halfDotCell s :=
  (halfCross_comp_cross_eq_cell hR hst).trans
    ((cell_congr (by rw [hQ, KLRAlgebra.evalTwo_X_zero, one_mul])).trans
      (whiskerLeft_halfDotCell s t).symm)

/-- On two strands `E_s E_t` of different colours with `Q s t = u + v`, the crossing `τ_st`
followed by `τ_ts` is the sum of the dot on the first strand and the dot on the second. -/
theorem halfCross_comp_cross_of_eq_add {s t : I} (hst : s ≠ t)
    (hQ : Q s t = MvPolynomial.X 0 + MvPolynomial.X 1) :
    (halfCrossCell s t : (halfWord [t] ≫ halfWord [s] : ((PresentedBicategory.mk ()) :
        PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶
        (PresentedBicategory.mk ())) ⟶ halfWord [s] ≫ halfWord [t]) ≫ halfCrossCell t s =
      halfWord [t] ◁ halfDotCell s + halfDotCell t ▷ halfWord [s] := by
  refine (halfCross_comp_cross_eq_cell hR hst).trans ?_
  rw [whiskerLeft_halfDotCell, halfDotCell_whiskerRight]
  refine (cell_congr ?_).trans
    (cell_add (f := halfWord [t] ≫ halfWord [s]) (g := halfWord [t] ≫ halfWord [s])
      (halfDot_mem_cells [] s [t]) (halfDot_mem_cells [s] t []))
  rw [hQ, KLRAlgebra.evalTwo_add, KLRAlgebra.evalTwo_X_zero, KLRAlgebra.evalTwo_X_one, one_mul,
    one_mul]

/-- On two strands `E_s E_t` of different colours with `Q s t = 1`, the crossing `τ_st`
followed by `τ_ts` is the identity. -/
theorem halfCross_comp_cross_of_eq_one {s t : I} (hst : s ≠ t) (hQ : Q s t = 1) :
    (halfCrossCell s t : (halfWord [t] ≫ halfWord [s] : ((PresentedBicategory.mk ()) :
        PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶
        (PresentedBicategory.mk ())) ⟶ halfWord [s] ≫ halfWord [t]) ≫ halfCrossCell t s = 𝟙 _ :=
  (halfCross_comp_cross_eq_cell hR hst).trans
    (cell_congr (by rw [hQ, KLRAlgebra.evalTwo_one]))

/-- A dot on the first of two strands of different colours slides through the crossing. -/
theorem halfDot_comp_cross {s t : I} (hst : s ≠ t) :
    ((halfWord [t] : ((PresentedBicategory.mk ()) : PresentedBicategory k (fun (_ : I) (a : Unit) =>
        a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶ (PresentedBicategory.mk ())) ◁
          halfDotCell s) ≫
        halfCrossCell s t = halfCrossCell s t ≫ (halfDotCell s ▷ halfWord [t]) := by
  simp only [halfCrossCell, halfDotCell, whiskerLeft_cell, cell_whiskerRight, cell_comp_cell,
    cell_eq_cell_iff]
  have h := halfRel_mem_ideal hR (Q := Q) (Or.inr (Or.inr (Or.inl ⟨s, t, hst, rfl, rfl, rfl⟩)))
  simpa [halfDot, halfCross, halfWord, whisk_ι] using h

/-- A dot on the second of two strands of different colours slides through the crossing. -/
theorem halfDot_comp_cross' {s t : I} (hst : s ≠ t) :
    (halfDotCell t ▷ (halfWord [s] : ((PresentedBicategory.mk ()) : PresentedBicategory k (fun (_ :
        I) (a : Unit) => a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶ (PresentedBicategory.mk ()))) ≫
        halfCrossCell s t = halfCrossCell s t ≫ (halfWord [s] ◁ halfDotCell t) := by
  simp only [halfCrossCell, halfDotCell, whiskerLeft_cell, cell_whiskerRight, cell_comp_cell,
    cell_eq_cell_iff]
  have h := halfRel_mem_ideal hR (Q := Q)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, t, hst, rfl, rfl, rfl⟩))))
  simpa [halfDot, halfCross, halfWord, whisk_ι] using h

/-- The two ways of crossing three strands `E_s E_t E_u` agree when `s ≠ u` or `s = t = u`. -/
theorem halfCross_braid {s t u : I} (h : s ≠ u ∨ (s = t ∧ t = u)) :
    (halfWord [u] : ((PresentedBicategory.mk ()) : PresentedBicategory k (fun (_ : I) (a : Unit) =>
        a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶ (PresentedBicategory.mk ())) ◁
          halfCrossCell s t ≫
        (α_ _ _ _).inv ≫ halfCrossCell s u ▷ halfWord [t] ≫ (α_ _ _ _).hom ≫
          halfWord [s] ◁ halfCrossCell t u =
      (α_ _ _ _).inv ≫ halfCrossCell t u ▷ halfWord [s] ≫ (α_ _ _ _).hom ≫
        halfWord [t] ◁ halfCrossCell s u ≫ (α_ _ _ _).inv ≫ halfCrossCell s t ▷ halfWord [u] ≫
          (α_ _ _ _).hom := by
  have hρ := halfRel_mem_ideal hR (Q := Q) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨s, t, u, h, rfl, rfl, rfl⟩)))))))
  simp only [halfCrossCell, whiskerLeft_cell, cell_whiskerRight, associator_hom_eq_cell,
    associator_inv_eq_cell, cell_comp_cell, cell_eq_cell_iff]
  simpa [halfCross, halfWord, whisk_ι, mul_assoc] using hρ

/-- On three strands `E_s E_t E_s` with `s ≠ t`, the two ways of crossing all the strands
differ by the divided difference `(Q_st(x₁, x₂) - Q_st(x₃, x₂)) / (x₁ - x₃)`: the monomial
`c u^p v^q` of `Q s t` contributes `c` times the sum over `j < p` of `x₁^j x₃^(p - 1 - j) x₂^q`,
where `x₁`, `x₂`, `x₃` are the dots on the three strands. -/
theorem halfCross_braid_sub {s t : I} (hst : s ≠ t) :
    (halfWord [s] : ((PresentedBicategory.mk ()) : PresentedBicategory k (fun (_ : I) (a : Unit) =>
        a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶ (PresentedBicategory.mk ())) ◁
          halfCrossCell s t ≫
        (α_ _ _ _).inv ≫ halfCrossCell s s ▷ halfWord [t] ≫ (α_ _ _ _).hom ≫
          halfWord [s] ◁ halfCrossCell t s -
      (α_ _ _ _).inv ≫ halfCrossCell t s ▷ halfWord [s] ≫ (α_ _ _ _).hom ≫
        halfWord [t] ◁ halfCrossCell s s ≫ (α_ _ _ _).inv ≫ halfCrossCell s t ▷ halfWord [s] ≫
          (α_ _ _ _).hom =
      ∑ m ∈ (Q s t).support, (Q s t).coeff m • ∑ j ∈ Finset.range (m 0),
        (End.of (halfWord [s] ◁ (halfWord [t] ◁ halfDotCell s)) ^ j) ≫
          (End.of (halfDotCell s ▷ (halfWord [t] ≫ halfWord [s])) ^ (m 0 - 1 - j)) ≫
            (End.of (halfWord [s] ◁ (halfDotCell t ▷ halfWord [s])) ^ m 1) := by
  have hρ := halfRel_mem_ideal hR (Q := Q) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr ⟨s, t, hst, rfl, rfl, rfl⟩)))))))
  have e1 : (halfWord [s] : ((PresentedBicategory.mk ()) : PresentedBicategory k (fun (_ : I) (a :
      Unit) => a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶ (PresentedBicategory.mk ())) ◁
          halfCrossCell s t ≫
        (α_ _ _ _).inv ≫ halfCrossCell s s ▷ halfWord [t] ≫ (α_ _ _ _).hom ≫
          halfWord [s] ◁ halfCrossCell t s -
      (α_ _ _ _).inv ≫ halfCrossCell t s ▷ halfWord [s] ≫ (α_ _ _ _).hom ≫
        halfWord [t] ◁ halfCrossCell s s ≫ (α_ _ _ _).inv ≫ halfCrossCell s t ▷ halfWord [s] ≫
          (α_ _ _ _).hom =
      cell (halfWord [s] ≫ halfWord [t] ≫ halfWord [s]) (halfWord [s] ≫ halfWord [t] ≫ halfWord [s])
        (KLRAlgebra.divDiff (Q s t) 1 (halfDot k [] s [t, s]) (halfDot k [s] t [s])
          (halfDot k [s, t] s []))
        (halfDivDiff_mem_cells _ (halfDot_mem_cells [] s [t, s]) (halfDot_mem_cells [s] t [s])
          (halfDot_mem_cells [s, t] s [])) := by
    simp only [halfCrossCell, whiskerLeft_cell, cell_whiskerRight, associator_hom_eq_cell,
      associator_inv_eq_cell, cell_comp_cell, ← cell_sub, cell_eq_cell_iff]
    simpa [halfCross, halfWord, whisk_ι, mul_assoc] using hρ
  have h1 : (halfWord [s] : ((PresentedBicategory.mk ()) : PresentedBicategory k (fun (_ : I) (a :
      Unit) => a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶ (PresentedBicategory.mk ())) ◁
        (halfWord [t] ◁ halfDotCell s) =
      cell (halfWord [s] ≫ halfWord [t] ≫ halfWord [s])
        (halfWord [s] ≫ halfWord [t] ≫ halfWord [s]) (halfDot k [] s [t, s])
        (halfDot_mem_cells [] s [t, s]) := by
    rw [halfDotCell, whiskerLeft_cell, whiskerLeft_cell]
    exact cell_congr (by simp [halfDot, halfWord, whisk_ι])
  have h2 : (halfWord [s] : ((PresentedBicategory.mk ()) : PresentedBicategory k (fun (_ : I) (a :
      Unit) => a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶ (PresentedBicategory.mk ())) ◁
        (halfDotCell t ▷ halfWord [s]) =
      cell (halfWord [s] ≫ halfWord [t] ≫ halfWord [s])
        (halfWord [s] ≫ halfWord [t] ≫ halfWord [s]) (halfDot k [s] t [s])
        (halfDot_mem_cells [s] t [s]) := by
    rw [halfDotCell, cell_whiskerRight, whiskerLeft_cell]
    exact cell_congr (by simp [halfDot, halfWord, whisk_ι])
  have h3 : halfDotCell s ▷ ((halfWord [t] : ((PresentedBicategory.mk ()) : PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶
        (PresentedBicategory.mk ())) ≫ halfWord [s]) =
      cell (halfWord [s] ≫ halfWord [t] ≫ halfWord [s])
        (halfWord [s] ≫ halfWord [t] ≫ halfWord [s]) (halfDot k [s, t] s [])
        (halfDot_mem_cells [s, t] s []) := by
    rw [halfDotCell, cell_whiskerRight]
    exact cell_congr (by simp [halfDot, halfWord, whisk_ι])
  rw [e1, h1, h2, h3]
  exact cell_divDiff (f := halfWord [s] ≫ halfWord [t] ≫ halfWord [s]) (Q s t)
    (halfDot_mem_cells [] s [t, s]) (halfDot_mem_cells [s] t [s])
    (halfDot_mem_cells [s, t] s []) _

end TwoColour

section TwoSplit

variable {I : Type u} {k : Type w} [CommRing k]
  {R : Unit → List I → List I → Set (PreCell k I (HalfGen I))}
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- On two strands of the same colour, with `x₁`, `x₂` the dots on the first and the second
strand and `τ` the crossing: `-(x₁ ; τ ; x₂) ; τ = x₁ ; τ`. -/
theorem halfSplit_comp_cross (hR : ∀ x y, halfRel k Q x y ⊆ R () x y) (s : I) :
    (-(((halfWord [s] : ((PresentedBicategory.mk ()) : PresentedBicategory k (fun (_ : I) (a : Unit)
        => a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶ (PresentedBicategory.mk ())) ◁
          halfDotCell s) ≫
        halfCrossCell s s ≫ (halfDotCell s ▷ halfWord [s]))) ≫ halfCrossCell s s =
      (halfWord [s] ◁ halfDotCell s) ≫ halfCrossCell s s := by
  have h4 := halfDot_cross_sub' hR s
  have h0 := halfCross_comp_self hR s
  rw [sub_eq_iff_eq_add] at h4
  rw [Preadditive.neg_comp, Category.assoc, Category.assoc, h4, Preadditive.comp_add,
    Preadditive.comp_add, Preadditive.comp_neg, Preadditive.comp_neg, Category.comp_id,
    ← Category.assoc (halfCrossCell s s), h0, Limits.zero_comp, Limits.comp_zero]
  abel

/-- On two strands of the same colour: `τ ; -(x₁ ; τ ; x₂) = 1 - x₁ ; τ`. -/
theorem halfCross_comp_split (hR : ∀ x y, halfRel k Q x y ⊆ R () x y) (s : I) :
    (halfCrossCell s s : (halfWord [s] ≫ halfWord [s] : ((PresentedBicategory.mk ()) :
        PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶
        (PresentedBicategory.mk ())) ⟶ _) ≫ (-((halfWord [s] ◁ halfDotCell s) ≫ halfCrossCell s s ≫
          (halfDotCell s ▷ halfWord [s]))) =
      𝟙 _ - (halfWord [s] ◁ halfDotCell s) ≫ halfCrossCell s s := by
  have h3 := halfDot_cross_sub hR s
  have h0 := halfCross_comp_self hR s
  have h3' := sub_eq_iff_eq_add.1 h3
  rw [Preadditive.comp_neg, ← Category.assoc (_ ◁ _), h3', Preadditive.add_comp,
    Preadditive.comp_add, Category.id_comp, Category.assoc, ← Category.assoc (halfCrossCell s s),
    h0, Limits.zero_comp, add_zero]
  abel

end TwoSplit

namespace B

variable {I : Type u} (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- The endomorphism `b_n` of `E_s^n` in the category `B` is an idempotent. -/
theorem divIdem_comp_divIdem (s : I) (n : ℕ) :
    divIdem k Q s n ≫ divIdem k Q s n = divIdem k Q s n :=
  halfDivCell_comp_self (Q := Q) (fun _ _ => subset_rfl) s n

end B

end KacMoody
