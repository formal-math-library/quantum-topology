/-
Elements of a quiver Hecke algebra as operators on upward strands inside a word.
-/
import Canon.Lemmas.KacMoody.Spanning.UpOp
import Canon.Lemmas.KacMoody.HalfKLRGraded

/-!
# The quiver Hecke algebra acting on a window of upward strands

Upward strands with the letters of `ν`, standing between the words `ur.reverse` and `v` over the
weight `a`, carry an action of the opposite of `R(ν)` on the families of 2-morphisms: an element
acts by the operators of the arrows of `B` of its corners (`FoamCat.windowOp`).  The action
respects sums, multiples and products; the unit acts as the projection onto the words of the
window.

## Main results

* `FoamCat.homArrow`: the arrow of `B` of a corner of an element.
* `FoamCat.windowOp`: the action, with its values on idempotents, dots and crossings
  (`FoamCat.windowOp_wordIdem`, `FoamCat.windowOp_idem_mul_dotAt`,
  `FoamCat.windowOp_idem_mul_crossAt`).
-/

universe u v w

open PresentedBicategory KacMoody KLRAlgebra MulOpposite

namespace FoamCat

noncomputable section

section Corner

variable {I : Type u} {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
  {ν : Multiset I}

/-- The arrow of `B` between two words with the letters of `ν` whose element is the corner of
`r` cut out by the two words. -/
def homArrow (x y : WordOf ν) (r : (KLRAlgebra Q ν)ᵐᵒᵖ) : HalfHom Q x.1 y.1 :=
  (exists_homKLR_eq x.2 y.2 (unop r)).choose

/-- The element of the arrow of a corner. -/
theorem homKLR_homArrow (x y : WordOf ν) (r : (KLRAlgebra Q ν)ᵐᵒᵖ) :
    homKLR Q ν x.1 y.1 (homArrow x y r) =
      wordIdem Q ν y.1 * unop r * wordIdem Q ν x.1 :=
  (exists_homKLR_eq x.2 y.2 (unop r)).choose_spec

/-- An arrow with the element of the corner is the arrow of the corner. -/
theorem homArrow_eq {x y : WordOf ν} {r : (KLRAlgebra Q ν)ᵐᵒᵖ} {η : HalfHom Q x.1 y.1}
    (h : homKLR Q ν x.1 y.1 η = wordIdem Q ν y.1 * unop r * wordIdem Q ν x.1) :
    homArrow x y r = η :=
  homKLR_injective x.2 y.2 ((homKLR_homArrow x y r).trans h.symm)

/-- The arrows of the corners between two words depend linearly on the element. -/
def homArrowLin (x y : WordOf ν) : (KLRAlgebra Q ν)ᵐᵒᵖ →ₗ[k] HalfHom Q x.1 y.1 where
  toFun := homArrow x y
  map_add' r s := homArrow_eq (by
    rw [map_add, homKLR_homArrow, homKLR_homArrow, unop_add, mul_add, add_mul])
  map_smul' c r := homArrow_eq (by
    rw [RingHom.id_apply, map_smul, homKLR_homArrow, unop_smul, mul_smul_comm, smul_mul_assoc])

/-- The linear map has the value `FoamCat.homArrow`. -/
@[simp] theorem homArrowLin_apply (x y : WordOf ν) (r : (KLRAlgebra Q ν)ᵐᵒᵖ) :
    homArrowLin x y r = homArrow x y r :=
  rfl

/-- The composite of the arrows of two corners is the arrow of the product through the word
between. -/
theorem comp_homArrow (x y z : WordOf ν) (r s : (KLRAlgebra Q ν)ᵐᵒᵖ) :
    Hom₂.comp (homArrow x y r) (homArrow y z s) =
      homArrow x z (r * op (wordIdem Q ν y.1) * s) := by
  refine (homArrow_eq ?_).symm
  rw [homKLR_comp, homKLR_homArrow, homKLR_homArrow, unop_mul, unop_mul, unop_op]
  simp only [mul_assoc]
  rw [← mul_assoc (wordIdem Q ν y.1) (wordIdem Q ν y.1), wordIdem_mul_self]

/-- The arrow of a homogeneous element is homogeneous of the same degree. -/
theorem homArrow_mem_halfDegree {c : I → I → ℤ} [Fact (IsHomogeneous c Q)]
    (hc : ∀ s t, c s t = c t s) (x y : WordOf ν) {r : (KLRAlgebra Q ν)ᵐᵒᵖ} {n : ℤ}
    (hr : unop r ∈ grading c Q ν n) : homArrow x y r ∈ halfDegree Q c x.1 y.1 n := by
  refine mem_halfDegree_of_homKLR_mem_grading c hc x.2 y.2 ?_
  rw [homKLR_homArrow]
  exact Eq.subst (motive := fun e => _ ∈ grading c Q ν e) (by ring)
    (mul_mem_grading c Q ν (mul_mem_grading c Q ν (wordIdem_mem_grading c y.1) hr)
      (wordIdem_mem_grading c x.1) : _ ∈ grading c Q ν (0 + n + 0))

end Corner

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k} {ν : Multiset I}

/-- The projections onto the entries at different words multiply to zero. -/
theorem P_mul_P_of_ne (a : X) (ur : List (Letter I)) {w w' : List (Letter I)} (h : w ≠ w') :
    (P a ur w * P a ur w' : Module.End k (UFam k α R a)) = 0 := by
  classical
  ext f : 1
  funext z z'
  rw [Module.End.mul_apply, P, P, wordProj_apply]
  by_cases hz : z = ur.reverse ++ w
  · rw [if_pos hz, wordProj_apply, if_neg fun e => h (List.append_cancel_left (hz ▸ e))]
    rfl
  · rw [if_neg hz]
    rfl

/-- Two sequences of colours with the same word of upward strands are equal. -/
theorem upWord_injective : Function.Injective (upWord : List I → List (Letter I)) :=
  List.map_injective_iff.2 fun _ _ e => (Prod.ext_iff.1 e).2

variable [HasCoreRel α Q R] (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  [Fintype (WordOf ν)] (a : X) (ur v : List (Letter I))

/-- The linear map underlying `FoamCat.windowOp`. -/
def windowLin : (KLRAlgebra Q ν)ᵐᵒᵖ →ₗ[k] Module.End k (UFam k α R a) :=
  ∑ x : WordOf ν, ∑ y : WordOf ν, (upOp hQ0 hQs a ur v x.1 y.1).comp (homArrowLin x y)

/-- The value of the linear map. -/
theorem windowLin_apply (r : (KLRAlgebra Q ν)ᵐᵒᵖ) :
    (windowLin hQ0 hQs a ur v r : Module.End k (UFam k α R a)) =
      ∑ x : WordOf ν, ∑ y : WordOf ν, upOp hQ0 hQs a ur v x.1 y.1 (homArrow x y r) := by
  simp [windowLin, LinearMap.sum_apply]

/-- Operators of arrows through different words compose to zero. -/
theorem upOp_mul_upOp_of_ne {x y y' z : List I} (h : y ≠ y') (f : HalfHom Q x y)
    (g : HalfHom Q y' z) :
    (upOp hQ0 hQs a ur v x y f * upOp hQ0 hQs a ur v y' z g : Module.End k (UFam k α R a)) =
      0 := by
  rw [← upOp_mul_P hQ0 hQs a ur v f, ← P_mul_upOp hQ0 hQs a ur v g, mul_assoc,
    ← mul_assoc (P a ur _),
    P_mul_P_of_ne a ur fun e => h (upWord_injective (List.append_cancel_right e)), zero_mul,
    mul_zero]

/-- An element of the opposite of `R(ν)` acting on upward strands with the letters of `ν`
between the words `ur.reverse` and `v` over the weight `a`. -/
def windowOp : (KLRAlgebra Q ν)ᵐᵒᵖ →ₙₐ[k] Module.End k (UFam k α R a) where
  toFun := windowLin hQ0 hQs a ur v
  map_smul' := (windowLin hQ0 hQs a ur v).map_smul
  map_zero' := (windowLin hQ0 hQs a ur v).map_zero
  map_add' := (windowLin hQ0 hQs a ur v).map_add
  map_mul' r s := by
    rw [windowLin_apply, windowLin_apply, windowLin_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have h1 : ∀ y y' z : WordOf ν, y' ≠ y →
        (upOp hQ0 hQs a ur v x.1 y.1 (homArrow x y r) *
          upOp hQ0 hQs a ur v y'.1 z.1 (homArrow y' z s) : Module.End k (UFam k α R a)) = 0 :=
      fun y y' z hy => upOp_mul_upOp_of_ne hQ0 hQs a ur v (fun e => hy (Subtype.ext e).symm) _ _
    rw [Finset.sum_comm]
    calc ∑ z : WordOf ν, upOp hQ0 hQs a ur v x.1 z.1 (homArrow x z (r * s))
        = ∑ z : WordOf ν, ∑ y : WordOf ν,
            upOp hQ0 hQs a ur v x.1 y.1 (homArrow x y r) *
              upOp hQ0 hQs a ur v y.1 z.1 (homArrow y z s) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          simp only [← upOp_comp, ← map_sum]
          refine congrArg _ ?_
          simp only [comp_homArrow]
          simp only [← homArrowLin_apply, ← map_sum, ← Finset.sum_mul, ← Finset.mul_sum,
            ← Finset.op_sum, sum_wordIdem, op_one, mul_one]
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single y (fun y' _ hy => Finset.sum_eq_zero fun z _ => h1
              y' y z hy.symm)
            (fun h => absurd (Finset.mem_univ y) h)]

/-- The value of the action. -/
theorem windowOp_apply (r : (KLRAlgebra Q ν)ᵐᵒᵖ) :
    (windowOp hQ0 hQs a ur v r : Module.End k (UFam k α R a)) =
      ∑ x : WordOf ν, ∑ y : WordOf ν, upOp hQ0 hQs a ur v x.1 y.1 (homArrow x y r) :=
  windowLin_apply hQ0 hQs a ur v r

/-- An element in the corner of two words acts by the operator of its arrow. -/
theorem windowOp_of_mem {x y : WordOf ν} {r : (KLRAlgebra Q ν)ᵐᵒᵖ}
    (h1 : op (wordIdem Q ν x.1) * r = r) (h2 : r * op (wordIdem Q ν y.1) = r) :
    (windowOp hQ0 hQs a ur v r : Module.End k (UFam k α R a)) =
      upOp hQ0 hQs a ur v x.1 y.1 (homArrow x y r) := by
  classical
  have e1 : unop r * wordIdem Q ν x.1 = unop r := congrArg unop h1
  have e2 : wordIdem Q ν y.1 * unop r = unop r := congrArg unop h2
  have hne : ∀ {z z' : WordOf ν}, z ≠ z' → wordIdem Q ν z.1 * wordIdem Q ν z'.1 = 0 :=
    fun h => wordIdem_mul_wordIdem_of_ne fun e => h (Subtype.ext e)
  have hx : ∀ x' y', x' ≠ x → homArrow x' y' r = 0 := fun x' y' h => homArrow_eq (by
    rw [map_zero, ← e1, mul_assoc, mul_assoc, hne h.symm, mul_zero, mul_zero])
  have hy : ∀ x' y', y' ≠ y → homArrow x' y' r = 0 := fun x' y' h => homArrow_eq (by
    rw [map_zero, ← e2, ← mul_assoc (wordIdem Q ν y'.1), hne h, zero_mul, zero_mul])
  rw [windowOp_apply, Finset.sum_eq_single x
      (fun x' _ h => Finset.sum_eq_zero fun y' _ => by rw [hx x' y' h, map_zero])
      (fun h => absurd (Finset.mem_univ x) h),
    Finset.sum_eq_single y (fun y' _ h => by rw [hy x y' h, map_zero])
      (fun h => absurd (Finset.mem_univ y) h)]

/-- The idempotent of a word acts as the projection onto the word. -/
theorem windowOp_wordIdem {w : List I} (hw : (w : Multiset I) = ν) :
    (windowOp hQ0 hQs a ur v (op (wordIdem Q ν w)) : Module.End k (UFam k α R a)) =
      P a ur (upWord w ++ v) := by
  have h := (op_mul _ _).symm.trans (congrArg op (wordIdem_mul_self (Q := Q) (ν := ν) w))
  rw [windowOp_of_mem hQ0 hQs a ur v (x := ⟨w, hw⟩) (y := ⟨w, hw⟩) h h,
    ← upOp_one hQ0 hQs a ur v w]
  exact congrArg _ (homArrow_eq (x := ⟨w, hw⟩) (y := ⟨w, hw⟩) (by
    rw [Hom₂.one, homKLR_mk, diagKLR_one, mul_one, unop_op, wordIdem_mul_self, wordIdem_mul_self]))

/-- A dot on a word of the window acts as the operator of the dot. -/
theorem windowOp_idem_mul_dotAt {w x₁ x₂ : List I} {s : I} (hw : (w : Multiset I) = ν)
    (e : x₁ ++ s :: x₂ = w) {n : ℕ} (hn : x₁.length = n) :
    (windowOp hQ0 hQs a ur v (op (wordIdem Q ν w) * op (dotAt Q ν n)) :
        Module.End k (UFam k α R a)) =
      Zdot a ((upWord x₁).reverse ++ ur) s (upWord x₂ ++ v) := by
  subst hn e
  have hb : x₁.length < Multiset.card ν := by rw [card_of_word hw]; simp
  have h0 : op (wordIdem Q ν (x₁ ++ s :: x₂)) * op (dotAt Q ν x₁.length) =
      op (dot Q ⟨x₁.length, hb⟩ (Seq.ofWord _ hw)) := by
    rw [← op_mul, dotAt_of_lt Q hb, wordIdem_of_eq hw, dotSum_mul_idem]
  rw [h0, windowOp_of_mem hQ0 hQs a ur v (x := ⟨_, hw⟩) (y := ⟨_, hw⟩)
      (by rw [← op_mul, wordIdem_of_eq hw, dot_mul_idem])
      (by rw [← op_mul, wordIdem_of_eq hw, idem_mul_dot])]
  have h1 := upCellOp_halfDot_mul (α := α) (R := R) a ur v x₁ s x₂ (1 : PreCell k I (HalfGen I))
  rw [mul_one, upCellOp_one] at h1
  refine Eq.trans ?_ (h1.trans ?_)
  · rw [← upOp_mk hQ0 hQs a ur v (halfDot_mem_halfCells x₁ s x₂)]
    exact congrArg _ (homArrow_eq (x := ⟨_, hw⟩) (y := ⟨_, hw⟩) (by
      rw [homKLR_mk_halfDot hw ⟨_, hb⟩ rfl, unop_op, wordIdem_of_eq hw, idem_mul_dot,
        dot_mul_idem]))
  · ext f : 1
    rw [Module.End.mul_apply, Zdot_P a _ _ _ _ _ (by simp)]

/-- A crossing on a word of the window acts as the operator of the crossing. -/
theorem windowOp_idem_mul_crossAt {w x₁ x₂ : List I} {s t : I} (hw : (w : Multiset I) = ν)
    (e : x₁ ++ s :: t :: x₂ = w) {n : ℕ} (hn : x₁.length = n) :
    (windowOp hQ0 hQs a ur v (op (wordIdem Q ν w) * op (crossAt Q ν n)) :
        Module.End k (UFam k α R a)) =
      Zcross a ((upWord x₁).reverse ++ ur) s t (upWord x₂ ++ v) := by
  subst hn e
  have ha := length_lt_card_sub_one hw
  have hw' : ((x₁ ++ t :: s :: x₂ : List I) : Multiset I) = ν := coe_swap_mid rfl rfl hw
  have h0 : op (wordIdem Q ν (x₁ ++ s :: t :: x₂)) * op (crossAt Q ν x₁.length) =
      op (cross Q ⟨x₁.length, ha⟩ (Seq.ofWord _ hw)) := by
    rw [← op_mul, crossAt_of_lt Q ha, wordIdem_of_eq hw, crossSum_mul_idem]
  have h2 := idem_mul_cross Q ⟨x₁.length, ha⟩ (Seq.ofWord _ hw)
  rw [Seq.ofWord_swap hw hw' rfl rfl ⟨x₁.length, ha⟩ rfl] at h2
  rw [h0, windowOp_of_mem hQ0 hQs a ur v (x := ⟨_, hw⟩) (y := ⟨_, hw'⟩)
      (by rw [← op_mul, wordIdem_of_eq hw, cross_mul_idem])
      (by rw [← op_mul, wordIdem_of_eq hw', h2])]
  have h1 := upCellOp_halfCross_mul (α := α) (R := R) a ur v x₁ s t x₂
    (1 : PreCell k I (HalfGen I))
  rw [mul_one, upCellOp_one] at h1
  refine Eq.trans ?_ (h1.trans ?_)
  · rw [← upOp_mk hQ0 hQs a ur v (halfCross_mem_halfCells x₁ s t x₂)]
    exact congrArg _ (homArrow_eq (x := ⟨_, hw⟩) (y := ⟨_, hw'⟩) (by
      rw [homKLR_mk_halfCross hw ⟨_, ha⟩ rfl, unop_op, wordIdem_of_eq hw, wordIdem_of_eq hw',
        h2, cross_mul_idem]))
  · ext f : 1
    rw [Module.End.mul_apply, Zcross_P a _ _ _ _ _ _ (by simp)]

end

end FoamCat
