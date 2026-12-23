/-
The contraction maps of Khovanov's arc algebra are the values of his topological field theory.
-/
import Canon.Khovanov.ArcAlgebra.Algebra
import Canon.Lemmas.Khovanov.ArcAlgebra.ContractionSurface
import Canon.Lemmas.Khovanov.ArcAlgebra.SaddleTheory
import Canon.Lemmas.Khovanov.ArcAlgebra.SurfaceCoeff

/-!
# Contractions of matchings and Khovanov's field theory

The minimal cobordism that contracts a matching `c` against its mirror image has one saddle for each
arc of `c`.  Its components are the classes of the points on the closures, and the Euler
characteristic of a component is minus the number of its saddles.  The maps of these cobordisms are
their values under Khovanov's field theory.

## Main definitions

* `KhovanovArc.topContraction`, `KhovanovArc.bottomContraction`: the minimal cobordisms.

## Main results

* `KhovanovArc.weight_topContraction`, `KhovanovArc.weight_bottomContraction`: the Euler
  characteristics of their components.
* `KhovanovArc.leftMul_eq_khovanovTQFT`, `KhovanovArc.rightMul_eq_khovanovTQFT`: the actions of the
  arc algebras on the space of a resolution.
* `KhovanovArc.mul_eq_khovanovTQFT`: **the product of the arc algebra is the value of the minimal
  cobordism under Khovanov's field theory.**
-/

open TangleB BarNatan Finset

namespace KhovanovArc

section Surface

variable {C C' K : Type} [Fintype C] [Fintype C'] [DecidableEq C] [DecidableEq C'] [Fintype K]
  [DecidableEq K]

/-- The Euler characteristic of a component of a surface between circles. -/
theorem weight_surface (ι : C → K) (ο : C' → K) (g : K → ℕ) (x : Port (circles C) (circles C')) :
    (surface ι ο g).weight x = 2 - 2 * g (componentOf ι ο x) -
      (#{y | ι y = componentOf ι ο x} + #{y | ο y = componentOf ι ο x}) := by
  have h : circleCount (circles C) (circles C') ((surface ι ο g).cls x) =
      #{y | ι y = componentOf ι ο x} + #{y | ο y = componentOf ι ο x} := by
    refine (congrArg₂ (· + ·) (card_eq_zero.2 (image_eq_empty.2 (filter_eq_empty_iff.2
      fun i => i.elim0))) ?_).trans (zero_add _)
    rw [card_filter]
    refine (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) ?_ ?_)
    all_goals
      rw [card_filter]
      refine sum_congr rfl fun y _ => if_congr ?_ rfl rfl
      simp only [Cobordism.cls, mem_filter, mem_univ, true_and]
      exact eq_comm
  simp only [Cobordism.weight, partWeight, h, pointCount, univ_eq_empty, filter_empty, card_empty]
  simp [surface]

/-- The Euler characteristic of a component is minus the number of its saddles. -/
theorem weight_surface_genusOfSaddles {ι : C → K} {ο : C' → K} {s : K → ℕ}
    (S : EdgeProduct.Presentation ι ο s) (x : Port (circles C) (circles C')) :
    (surface ι ο (genusOfSaddles ι ο s)).weight x = -s (componentOf ι ο x) := by
  have h := S.two_mul_genus (componentOf ι ο x)
  rw [weight_surface]
  zify at h
  linarith

end Surface

variable {m n : ℕ} (D : PD (2 * n) (2 * m)) (s : D.State)

section Top

variable (a : Matching n) (c d : Matching m)

/-- The component of each circle of `W(d) c` and of `W(c) D(s) a` in the minimal cobordism. -/
def topIncoming : Circle (vertical m) (verticalState m) c d ⊕ Circle D s a c →
    Piece D (closing D s a c) (closing D s a d) :=
  Sum.elim (Quotient.map (toTop D) fun _ _ h => toTop_piece D s a c d h) (pieceOfFirst D _ _)

/-- The component of each circle of `W(d) D(s) a` in the minimal cobordism. -/
abbrev topOutgoing : Circle D s a d → Piece D (closing D s a c) (closing D s a d) :=
  pieceOfSecond D _ _

/-- The minimal cobordism from the circles of `W(d) c` and of `W(c) D(s) a` to those of
`W(d) D(s) a`, which contracts `c W(c)`. -/
def topContraction : Cobordism
    (circles (Circle (vertical m) (verticalState m) c d ⊕ Circle D s a c))
    (circles (Circle D s a d)) :=
  surface (topIncoming D s a c d) (topOutgoing D s a c d)
    (genusOfSaddles (topIncoming D s a c d) (topOutgoing D s a c d) (topSaddles D _ _))

/-- **The Euler characteristic of a component of the minimal cobordism** is minus the number of the
arcs that are contracted on it. -/
theorem weight_topContraction (x) : (topContraction D s a c d).weight x =
    -topSaddles D _ _ (componentOf (topIncoming D s a c d) (topOutgoing D s a c d) x) :=
  (nonempty_leftPresentation s a c d).elim fun S => weight_surface_genusOfSaddles S x

end Top

section Bottom

variable (a a' : Matching n) (c : Matching m)

/-- The component of each circle of `W(c) D(s) a'` and of `W(a') a` in the minimal cobordism. -/
def bottomIncoming : Circle D s a' c ⊕ Circle (vertical n) (verticalState n) a a' →
    Piece D (closing D s a' c) (closing D s a c) :=
  Sum.elim (pieceOfFirst D _ _) (Quotient.map (toBottom D) fun _ _ h =>
    toBottom_piece D s a a' c h)

/-- The component of each circle of `W(c) D(s) a` in the minimal cobordism. -/
abbrev bottomOutgoing : Circle D s a c → Piece D (closing D s a' c) (closing D s a c) :=
  pieceOfSecond D _ _

/-- The minimal cobordism from the circles of `W(c) D(s) a'` and of `W(a') a` to those of
`W(c) D(s) a`, which contracts `a' W(a')`. -/
def bottomContraction : Cobordism
    (circles (Circle D s a' c ⊕ Circle (vertical n) (verticalState n) a a'))
    (circles (Circle D s a c)) :=
  surface (bottomIncoming D s a a' c) (bottomOutgoing D s a a' c)
    (genusOfSaddles (bottomIncoming D s a a' c) (bottomOutgoing D s a a' c) (bottomSaddles D _ _))

/-- **The Euler characteristic of a component of the minimal cobordism** is minus the number of the
arcs that are contracted on it. -/
theorem weight_bottomContraction (x) : (bottomContraction D s a a' c).weight x =
    -bottomSaddles D _ _ (componentOf (bottomIncoming D s a a' c) (bottomOutgoing D s a a' c) x) :=
  (nonempty_rightPresentation s a a' c).elim fun S => weight_surface_genusOfSaddles S x

end Bottom

variable {D s} in
/-- A sum over the basis is one over the matchings and the labellings. -/
theorem sum_generator (f : Generator D s → ℤ) :
    ∑ v, f v = ∑ a, ∑ c, ∑ ℓ : Circle D s a c → Bool, f ⟨(a, c), ℓ⟩ :=
  (Fintype.sum_sigma f).trans (Fintype.sum_prod_type _)

/-- The value of Khovanov's field theory at a surface whose incoming circles come in two parts, on
a product of two functions of the labellings. -/
theorem sum_surfaceCoeff_eq_khovanovTQFT {A B C' K : Type} [Fintype A] [Fintype B] [Fintype C']
    [DecidableEq A] [DecidableEq B] [DecidableEq C'] [Fintype K] [DecidableEq K] (ι : A ⊕ B → K)
    (ο : C' → K) (g : K → ℕ) (x : (A → Bool) → ℤ) (y : (B → Bool) → ℤ) (ℓ' : C' → Bool) :
    ∑ ℓ₁, ∑ ℓ₂, x ℓ₁ * y ℓ₂ * surfaceCoeff ι ο g (Sum.elim ℓ₁ ℓ₂) ℓ' =
      (khovanovTQFT.map (Cob3l.homMk (surface ι ο g))).hom.hom (fun M : Finset (A ⊕ B) =>
        x (fun C => decide (Sum.inl C ∈ M)) * y fun C => decide (Sum.inr C ∈ M)) (marked ℓ') := by
  refine Eq.trans ?_ (surfaceMap_eq_khovanovTQFT _ _ _ _ _)
  rw [surfaceMap, Matrix.vecMulLinear_apply, ← Fintype.sum_prod_type',
    ← (Equiv.sumArrowEquivProdArrow _ _ _).sum_comp]
  refine sum_congr rfl fun ℓ _ => congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg x ?_)
    (congrArg y ?_)) (congrArg (surfaceCoeff _ _ _ · ℓ') (Sum.elim_comp_inl_inr ℓ))
  all_goals
    funext C
    simp [marked]

/-- **The action of the arc algebra from the left** is the value of the minimal cobordisms under
Khovanov's field theory. -/
theorem leftMul_eq_khovanovTQFT (x : Generator (vertical m) (verticalState m) → ℤ)
    (v : Generator D s → ℤ) (a : Matching n) (d : Matching m) (ℓ' : Circle D s a d → Bool) :
    leftMul D s x v ⟨(a, d), ℓ'⟩ = ∑ c,
      (khovanovTQFT.map (Cob3l.homMk (topContraction D s a c d))).hom.hom
        (fun M : Finset (Circle (vertical m) (verticalState m) c d ⊕ Circle D s a c) =>
          x ⟨(c, d), fun C => decide (Sum.inl C ∈ M)⟩ *
            v ⟨(a, c), fun C => decide (Sum.inr C ∈ M)⟩) (marked ℓ') := by
  refine Eq.trans ?_ (sum_congr rfl fun c _ => sum_surfaceCoeff_eq_khovanovTQFT _ _ _
    (fun ℓ₁ => x ⟨(c, d), ℓ₁⟩) (fun ℓ₂ => v ⟨(a, c), ℓ₂⟩) ℓ')
  refine (sum_generator fun p => ∑ q, x p * v q * leftCoeff D s p q ⟨(a, d), ℓ'⟩).trans
    (sum_congr rfl fun c _ => (sum_eq_single_of_mem d (mem_univ _) fun d' _ h =>
      sum_eq_zero fun ℓ₁ _ => sum_eq_zero fun q _ => mul_eq_zero_of_right _
        (dif_neg fun e => h e.2.2.symm)).trans (sum_congr rfl fun ℓ₁ _ => (sum_generator _).trans
    ((sum_eq_single_of_mem a (mem_univ _) fun a' _ h => sum_eq_zero fun c' _ => sum_eq_zero
      fun q _ => mul_eq_zero_of_right _ (dif_neg fun e => h e.2.1.symm)).trans
    ((sum_eq_single_of_mem c (mem_univ _) fun c' _ h => sum_eq_zero fun q _ =>
      mul_eq_zero_of_right _ (dif_neg fun e => h e.1)).trans
    (sum_congr rfl fun ℓ₂ _ => congrArg _ (dif_pos ⟨rfl, rfl, rfl⟩))))))

/-- **The action of the arc algebra from the right** is the value of the minimal cobordisms under
Khovanov's field theory. -/
theorem rightMul_eq_khovanovTQFT (v : Generator D s → ℤ)
    (x : Generator (vertical n) (verticalState n) → ℤ) (a : Matching n) (c : Matching m)
    (ℓ' : Circle D s a c → Bool) :
    rightMul D s v x ⟨(a, c), ℓ'⟩ = ∑ a',
      (khovanovTQFT.map (Cob3l.homMk (bottomContraction D s a a' c))).hom.hom
        (fun M : Finset (Circle D s a' c ⊕ Circle (vertical n) (verticalState n) a a') =>
          v ⟨(a', c), fun C => decide (Sum.inl C ∈ M)⟩ *
            x ⟨(a, a'), fun C => decide (Sum.inr C ∈ M)⟩) (marked ℓ') := by
  refine Eq.trans ?_ (sum_congr rfl fun a' _ => sum_surfaceCoeff_eq_khovanovTQFT _ _ _
    (fun ℓ₁ => v ⟨(a', c), ℓ₁⟩) (fun ℓ₂ => x ⟨(a, a'), ℓ₂⟩) ℓ')
  refine (sum_generator fun p => ∑ q, v p * x q * rightCoeff D s p q ⟨(a, c), ℓ'⟩).trans
    (sum_congr rfl fun a' _ => (sum_eq_single_of_mem c (mem_univ _) fun c' _ h =>
      sum_eq_zero fun ℓ₁ _ => sum_eq_zero fun q _ => mul_eq_zero_of_right _
        (dif_neg fun e => h e.2.2.symm)).trans (sum_congr rfl fun ℓ₁ _ => (sum_generator _).trans
    ((sum_eq_single_of_mem a (mem_univ _) fun b _ h => sum_eq_zero fun b' _ => sum_eq_zero
      fun q _ => mul_eq_zero_of_right _ (dif_neg fun e => h e.2.1.symm)).trans
    ((sum_eq_single_of_mem a' (mem_univ _) fun b' _ h => sum_eq_zero fun q _ =>
      mul_eq_zero_of_right _ (dif_neg fun e => h e.1)).trans
    (sum_congr rfl fun ℓ₂ _ => congrArg _ (dif_pos ⟨rfl, rfl, rfl⟩))))))

/-- **The product of Khovanov's arc algebra is the value of the minimal cobordism under his field
theory**: the part of `x * y` in `F(W(d) a)` is the sum over the matchings `c` of the values of the
cobordisms that contract `c W(c)`, on the parts of `x` in `F(W(d) c)` and of `y` in `F(W(c) a)`. -/
theorem mul_eq_khovanovTQFT {n : ℕ} (x y : ArcAlgebra n) (a d : Matching n)
    (ℓ' : Circle (vertical n) (verticalState n) a d → Bool) :
    (x * y) ⟨(a, d), ℓ'⟩ = ∑ c,
      (khovanovTQFT.map
        (Cob3l.homMk (topContraction (vertical n) (verticalState n) a c d))).hom.hom
          (fun M : Finset (Circle (vertical n) (verticalState n) c d ⊕
            Circle (vertical n) (verticalState n) a c) =>
              x ⟨(c, d), fun C => decide (Sum.inl C ∈ M)⟩ *
                y ⟨(a, c), fun C => decide (Sum.inr C ∈ M)⟩) (marked ℓ') :=
  leftMul_eq_khovanovTQFT (vertical n) (verticalState n) x y a d ℓ'

end KhovanovArc
