/-
Elementary foams as operators on functions of pairs of heights.
-/
import Canon.Lemmas.FoamCategories.Sl2.Webs.Composites

/-!
# Elementary foams on functions of pairs of heights

A pair of heights, one for each pigment, colours the web of its sum.  Elementary foams act on the
functions of all such pairs, whatever the web.  An operator depends only on the heights near the
brick where the foam is, up to a constant for the first pigment and an even one for the second.

* `FoamCat.Sl2.moveOp`: the operators, with `FoamCat.Sl2.moveOp_membrane_apply` and
  `FoamCat.Sl2.moveOp_dot_apply`.
* `FoamCat.Sl2.moveHom`: combinations of composites of them.
* `FoamCat.Sl2.commute_moveOp_membrane`, `FoamCat.Sl2.commute_moveOp_dot`: heights that
  change far away.
-/

open GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {H H' : ℤ × ℤ →₀ ℤ}
  {p : ℤ × ℤ} {c ε : ℤ} {N : ℕ}

/-- Across the sides of the brick `p` the heights of the pair `a` change like those of a web: none
of them by more than one, and never both in different directions. -/
def IsTame (p : ℤ × ℤ) (a : Fin 2 → ℤ × ℤ →₀ ℤ) : Prop :=
  ∀ s, leftBrick s = p ∨ rightBrick s = p →
    ∀ x, jump (a x) s = 0 ∨ jump (a x) s = (jump (∑ y, a y) s).sign

/-- The heights of the pigments in `S` change by `ε` at the brick `p`. -/
def raisePair (p : ℤ × ℤ) (ε : ℤ) (S : Finset (Fin 2)) (b : Fin 2 → ℤ × ℤ →₀ ℤ) :
    Fin 2 → ℤ × ℤ →₀ ℤ := fun x => b x + single p (if x ∈ S then ε else 0)

open Classical in
/-- The operator of an elementary foam on functions of pairs of heights. -/
def moveOp (φ : MvPolynomial (Fin 2) ℤ →+* K) :
    Move → Module.End K ((Fin 2 → ℤ × ℤ →₀ ℤ) → K)
  | .membrane p c => LinearMap.pi fun b => ∑ S : Finset (Fin 2) with S.card = c.natAbs ∧
      IsTame p (raisePair p c.sign S b), specialValue φ (stepWeight p b (raisePair p c.sign S b)) •
        LinearMap.proj (raisePair p c.sign S b)
  | .dot s => LinearMap.pi fun b => (∑ x, if jump (b x) s = 0 then 0 else φ (X x)) •
      LinearMap.proj b

/-- The sum of the heights of a raised pair. -/
theorem sum_raisePair (p : ℤ × ℤ) (ε : ℤ) (S : Finset (Fin 2)) (b : Fin 2 → ℤ × ℤ →₀ ℤ) :
    ∑ x, raisePair p ε S b x = ∑ x, b x + single p (S.card * ε) := by
  simp only [raisePair, Finset.sum_add_distrib, ← Finsupp.single_finsetSum]
  simp

/-- Which raised pairs colour the raised web. -/
theorem isHeightFamily_raisePair_iff (hc : c ≠ 0) (b : HeightFamily H 2) (S : Finset (Fin 2)) :
    IsHeightFamily (H + single p c) (raisePair p c.sign S b.1) ↔
      S.card = c.natAbs ∧ IsTame p (raisePair p c.sign S b.1) := by
  have hsum := sum_raisePair p c.sign S b.1
  rw [b.2.1] at hsum
  have hcard : H + single p (S.card * c.sign) = H + single p c ↔ S.card = c.natAbs := by
    rw [add_right_inj, (Finsupp.single_injective p).eq_iff]
    refine ⟨fun h => ?_, fun h => by rw [h, mul_comm, Int.sign_mul_natAbs]⟩
    have := congrArg Int.natAbs h
    rwa [Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hc, mul_one, Int.natAbs_natCast] at this
  refine ⟨fun h => ⟨hcard.1 (hsum.symm.trans h.1), fun s _ x => ?_⟩, fun h => ⟨?_, fun x s => ?_⟩⟩
  · rw [h.1]
    exact h.2 x s
  · exact hsum.trans (hcard.2 h.1)
  · by_cases hs : leftBrick s = p ∨ rightBrick s = p
    · have := h.2 s hs x
      rwa [hsum, hcard.2 h.1] at this
    · obtain ⟨hl, hr⟩ := not_or.1 hs
      rw [raisePair, jump_add, jump_add, jump_single_of_ne hl hr, jump_single_of_ne hl hr, add_zero,
        add_zero]
      exact b.2.2 x s

/-- **The operator of a membrane** on functions of the heights of a web is its matrix. -/
theorem moveOp_membrane_apply (hc : c ≠ 0) (hH' : H' = H + single p c)
    (v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K) (b : HeightFamily H 2) :
    moveOp φ (.membrane p c) v b.1 =
      ∑ a : HeightFamily H' 2, stepMatrix φ p c.sign H H' b a * v a.1 := by
  classical
  subst hH'
  have hε : c.sign ≠ 0 := mt Int.sign_eq_zero_iff_zero.1 hc
  have hmem : ∀ (S : Finset (Fin 2)) x, raisePair p c.sign S b.1 x p ≠ b.1 x p ↔ x ∈ S :=
    fun S x => by
      rw [raisePair, Finsupp.add_apply, Finsupp.single_eq_same]
      split_ifs with h <;> simp [h, hε]
  simp only [moveOp, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_subtype (p := fun S => IsHeightFamily (H + single p c)
    (raisePair p c.sign S b.1)) _ fun S => by
      rw [Finset.mem_filter, isHeightFamily_raisePair_iff hc]; simp]
  refine Fintype.sum_of_injective (fun S : {S // IsHeightFamily (H + single p c)
    (raisePair p c.sign S b.1)} => (⟨_, S.2⟩ : HeightFamily (H + single p c) 2))
    (fun S T h => Subtype.ext (Finset.ext fun x => ?_)) _ _ (fun a ha => ?_) fun S => ?_
  · have := congrArg (fun a : HeightFamily (H + single p c) 2 => a.1 x p) h
    rw [← hmem, ← hmem]
    exact iff_of_eq (congrArg (· ≠ b.1 x p) this)
  · rw [stepMatrix, if_neg, zero_mul]
    refine fun h => ha ?_
    have e : raisePair p c.sign (Finset.univ.filter fun x => a.1 x p ≠ b.1 x p) b.1 = a.1 :=
      funext fun x => by
        rw [h x, raisePair]
        simp
    exact ⟨⟨Finset.univ.filter fun x => a.1 x p ≠ b.1 x p, by rw [e]; exact a.2⟩, Subtype.ext e⟩
  · rw [stepMatrix, if_pos fun x => by simp only [hmem]; rfl]

/-- The operator of a dot. -/
theorem moveOp_dot_apply (s : Segment) (v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K)
    (b : Fin 2 → ℤ × ℤ →₀ ℤ) :
    moveOp φ (.dot s) v b = (∑ x, if jump (b x) s = 0 then 0 else φ (X x)) * v b := by
  simp [moveOp]

/-! ### Heights that change far away -/

/-- The pair `τ` is constant near the bricks with coordinates of absolute value at most `N`, with an
even constant for the second pigment. -/
def IsFlat (N : ℕ) (τ : Fin 2 → ℤ × ℤ →₀ ℤ) : Prop :=
  ∃ d : Fin 2 → ℤ, Even (d 1) ∧ ∀ x, ∀ q ∈ box (N + 1), τ x q = d x

/-- The neighbours of a brick. -/
theorem hexNeighbour_mem_box (hp : p ∈ box N) (k : Fin 6) : hexNeighbour p k ∈ box (N + 1) := by
  obtain ⟨h₁, h₂⟩ := hp
  rw [abs_le] at h₁ h₂
  refine ⟨abs_le.2 ?_, abs_le.2 ?_⟩ <;> fin_cases k <;> simp [hexNeighbour] <;> omega

/-- A brick is its own neighbour. -/
theorem box_subset_box_succ (N : ℕ) : box N ⊆ box (N + 1) := fun p ⟨h₁, h₂⟩ =>
  ⟨h₁.trans (by simp), h₂.trans (by simp)⟩

/-- The bricks at the sides of a brick. -/
theorem bricks_mem_box (hp : p ∈ box N) {s : Segment} (hs : leftBrick s = p ∨ rightBrick s = p) :
    leftBrick s ∈ box (N + 1) ∧ rightBrick s ∈ box (N + 1) := by
  obtain ⟨h₁, h₂⟩ := hp
  rw [abs_le] at h₁ h₂
  obtain ⟨⟨i, j⟩, k⟩ := s
  constructor <;> refine ⟨abs_le.2 ?_, abs_le.2 ?_⟩ <;> fin_cases k <;> rcases hs with rfl | rfl <;>
    simp [leftBrick, rightBrick] at h₁ h₂ ⊢ <;> omega

variable {τ : Fin 2 → ℤ × ℤ →₀ ℤ}

/-- The heights do not change differently across the sides of a brick. -/
theorem IsFlat.jump_eq_zero (hτ : IsFlat N τ) (x : Fin 2) {s : Segment}
    (hl : leftBrick s ∈ box (N + 1)) (hr : rightBrick s ∈ box (N + 1)) : jump (τ x) s = 0 := by
  obtain ⟨d, -, h⟩ := hτ
  rw [jump, h x _ hl, h x _ hr, sub_self]

/-- The weight of a step is the same. -/
theorem IsFlat.specialValue_stepWeight (hφ : φ (X 0) ≠ φ (X 1)) (hτ : IsFlat N τ) (hp : p ∈ box N)
    (b : Fin 2 → ℤ × ℤ →₀ ℤ) (S : Finset (Fin 2)) :
    specialValue φ (stepWeight p (b + τ) (raisePair p ε S b + τ)) =
      specialValue φ (stepWeight p b (raisePair p ε S b)) := by
  obtain ⟨d, ⟨e, he⟩, h⟩ := hτ
  have hn := hexNeighbour_mem_box hp
  have hp' := box_subset_box_succ N hp
  have hne : ∀ k, hexNeighbour p k ≠ p := fun k => by
    fin_cases k <;> simp [hexNeighbour, Prod.ext_iff]
  have ha : ∀ q k, raisePair p ε S b q (hexNeighbour p k) = b q (hexNeighbour p k) := fun q k => by
    rw [raisePair, Finsupp.add_apply, Finsupp.single_eq_of_ne (hne k), add_zero]
  rw [Brick.specialValue_stepWeight hφ (c := 0) (d := 0) ha (fun k => (add_zero _).symm)
      (fun k => by rw [mul_zero, add_zero]) (add_zero _).symm (by rw [mul_zero, add_zero])
      (add_zero _).symm (by rw [mul_zero, add_zero]),
    Brick.specialValue_stepWeight hφ (c := d 0) (d := e)
      (fun q k => by rw [Pi.add_apply, Pi.add_apply, Finsupp.add_apply, Finsupp.add_apply, ha])
      (fun k => congrArg (b 0 (hexNeighbour p k) + ·) (h 0 _ (hn k)))
      (fun k => congrArg (b 1 (hexNeighbour p k) + ·) ((h 1 _ (hn k)).trans (by rw [he]; ring)))
      (congrArg (b 0 p + ·) (h 0 _ hp'))
      (congrArg (b 1 p + ·) ((h 1 _ hp').trans (by rw [he]; ring)))
      (congrArg (raisePair p ε S b 0 p + ·) (h 0 _ hp'))
      (congrArg (raisePair p ε S b 1 p + ·) ((h 1 _ hp').trans (by rw [he]; ring)))]

/-- **Elementary foams do not see what happens far away.** -/
theorem commute_moveOp_membrane (hφ : φ (X 0) ≠ φ (X 1)) (hτ : IsFlat N τ) (hp : p ∈ box N)
    (c : ℤ) : Commute (moveOp φ (.membrane p c)) (LinearMap.funLeft K K (· + τ)) := by
  classical
  refine LinearMap.ext fun v => funext fun b => ?_
  have hraise : ∀ S, raisePair p c.sign S (b + τ) = raisePair p c.sign S b + τ := fun S =>
    funext fun x => by
      rw [raisePair, Pi.add_apply, Pi.add_apply, raisePair]
      abel
  have htame : ∀ a, IsTame p (a + τ) ↔ IsTame p a := fun a => by
    refine forall_congr' fun s => imp_congr_right fun hs => forall_congr' fun x => ?_
    obtain ⟨hl, hr⟩ := bricks_mem_box hp hs
    rw [Pi.add_apply, jump_add, hτ.jump_eq_zero x hl hr, add_zero, jump_sum, jump_sum]
    simp only [Pi.add_apply, jump_add, hτ.jump_eq_zero _ hl hr, add_zero]
  simp only [Module.End.mul_apply, LinearMap.funLeft_apply, moveOp, LinearMap.pi_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, hraise, htame,
    hτ.specialValue_stepWeight hφ hp]

/-- Dots do not see what happens far away. -/
theorem commute_moveOp_dot (hτ : IsFlat N τ) {s : Segment} (hl : leftBrick s ∈ box N)
    (hr : rightBrick s ∈ box N) :
    Commute (moveOp φ (.dot s)) (LinearMap.funLeft K K (· + τ)) := by
  refine LinearMap.ext fun v => funext fun b => ?_
  simp only [Module.End.mul_apply, LinearMap.funLeft_apply, moveOp_dot_apply, Pi.add_apply,
    jump_add, hτ.jump_eq_zero _ (box_subset_box_succ N hl) (box_subset_box_succ N hr), add_zero]

/-! ### Combinations -/

/-- The operator of a combination of composites of elementary foams. -/
def moveHom (φ : MvPolynomial (Fin 2) ℤ →+* K) :
    FreeAlgebra (SymPoly 2 ℤ) Move →+* Module.End K ((Fin 2 → ℤ × ℤ →₀ ℤ) → K) :=
  letI : Algebra (SymPoly 2 ℤ) (Module.End K ((Fin 2 → ℤ × ℤ →₀ ℤ) → K)) :=
    Algebra.compHom _ (φ.comp (algebraMap (SymPoly 2 ℤ) (MvPolynomial (Fin 2) ℤ)))
  (FreeAlgebra.lift (SymPoly 2 ℤ) (moveOp φ)).toRingHom

/-- The operator of an elementary foam. -/
theorem moveHom_ι (x : Move) : moveHom φ (FreeAlgebra.ι (SymPoly 2 ℤ) x) = moveOp φ x :=
  letI : Algebra (SymPoly 2 ℤ) (Module.End K ((Fin 2 → ℤ × ℤ →₀ ℤ) → K)) :=
    Algebra.compHom _ (φ.comp (algebraMap (SymPoly 2 ℤ) (MvPolynomial (Fin 2) ℤ)))
  FreeAlgebra.lift_ι_apply (moveOp φ) x

/-- Multiples. -/
theorem moveHom_smul (s : SymPoly 2 ℤ) (x : FreeAlgebra (SymPoly 2 ℤ) Move) :
    moveHom φ (s • x) = φ s.1 • moveHom φ x :=
  letI : Algebra (SymPoly 2 ℤ) (Module.End K ((Fin 2 → ℤ × ℤ →₀ ℤ) → K)) :=
    Algebra.compHom _ (φ.comp (algebraMap (SymPoly 2 ℤ) (MvPolynomial (Fin 2) ℤ)))
  map_smul (FreeAlgebra.lift (SymPoly 2 ℤ) (moveOp φ)) s x

end FoamCat.Sl2
