/-
Webs moved in the plane.
-/
import Canon.Lemmas.FoamCategories.Sl2.Webs.Strips

/-!
# Moving webs

The matrices of membranes and dots stay the same if the webs are moved by a vector of bricks.  So
isomorphic webs stay isomorphic, and a sum of shifts stays one.

* `FoamCat.Sl2.WebIso.moveHeight`, `FoamCat.Sl2.WebSplits.moveHeight`: in closed webs.
* `FoamCat.Sl2.StripIso.comp_add`, `FoamCat.Sl2.StripSplits.comp_add`: in strips.
-/

open GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {R : Set (ℤ × ℤ)}
  {H₀ H H' : ℤ × ℤ →₀ ℤ} {c p : ℤ × ℤ} {d : ℤ}

/-- The weight of a step depends on the heights at the brick and its neighbours only. -/
theorem stepWeight_congr {N : ℕ} {p p' : ℤ × ℤ} {b a b' a' : Fin N → ℤ × ℤ →₀ ℤ}
    (hp : ∀ x, b' x p' = b x p ∧ a' x p' = a x p)
    (hk : ∀ x k, b' x (hexNeighbour p' k) = b x (hexNeighbour p k) ∧
      a' x (hexNeighbour p' k) = a x (hexNeighbour p k)) :
    stepWeight p' b' a' = stepWeight p b a := by
  have hturn : ∀ g g' f f' : ℤ × ℤ →₀ ℤ, g' p' = g p → f' p' = f p →
      (∀ k, g' (hexNeighbour p' k) = g (hexNeighbour p k)) →
        stepTurn p' g' f' = stepTurn p g f := fun g g' f f' h₁ h₂ h₃ => by
    simp only [stepTurn, legCount_eq, h₁, h₂, h₃]
  rw [stepWeight, stepWeight]
  congr 1
  · simp only [stepSign]
    congr 1
    · exact Finset.sum_congr rfl fun x _ => by
        rw [hturn _ _ _ _ (hp x).1 (hp x).2 fun k => (hk x k).1]
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp only [oddStepEuler, IsOddBetween, (hp _).1, (hp _).2, (hk _ _).1, (hk _ _).2]
      congr
  · funext x y
    exact hturn _ _ _ _ (by simp [(hp _).1]) (by simp [(hp _).2]) fun k => by simp [(hk _ _).1]

/-- The heights moved by the vector `c`. -/
def moveHeight (c : ℤ × ℤ) (H : ℤ × ℤ →₀ ℤ) : ℤ × ℤ →₀ ℤ :=
  Finsupp.equivMapDomain (Equiv.addLeft c) H

/-- The value at a moved brick. -/
@[simp]
theorem moveHeight_add_apply (c p : ℤ × ℤ) (H : ℤ × ℤ →₀ ℤ) : moveHeight c H (c + p) = H p := by
  simp [moveHeight, Finsupp.equivMapDomain_apply]

/-- The value at a brick. -/
theorem moveHeight_apply (c p : ℤ × ℤ) (H : ℤ × ℤ →₀ ℤ) : moveHeight c H p = H (-c + p) := by
  simp [moveHeight, Finsupp.equivMapDomain_apply]

/-- Moving back. -/
@[simp]
theorem moveHeight_neg_moveHeight (c : ℤ × ℤ) (H : ℤ × ℤ →₀ ℤ) :
    moveHeight (-c) (moveHeight c H) = H := by
  ext p
  simp [moveHeight_apply]

/-- A step at a moved brick. -/
theorem moveHeight_add_single (c p : ℤ × ℤ) (H : ℤ × ℤ →₀ ℤ) (n : ℤ) :
    moveHeight c (H + single p n) = moveHeight c H + single (c + p) n := by
  ext q
  have h : p = -c + q ↔ c + p = q := by rw [eq_neg_add_iff_add_eq]
  simp [moveHeight_apply, Finsupp.single_apply, h]

/-- The neighbours of a moved brick. -/
theorem hexNeighbour_add (c p : ℤ × ℤ) (k : Fin 6) :
    hexNeighbour (c + p) k = c + hexNeighbour p k := by
  fin_cases k <;> simp [hexNeighbour, Prod.ext_iff] <;> (try constructor) <;> ring

/-- The bricks beside a moved segment. -/
theorem leftBrick_rightBrick_add (c : ℤ × ℤ) (s : Segment) :
    leftBrick (c + s.1, s.2) = c + leftBrick s ∧ rightBrick (c + s.1, s.2) = c + rightBrick s := by
  obtain ⟨q, k⟩ := s
  fin_cases k <;> simp [leftBrick, rightBrick, Prod.ext_iff] <;> (try constructor) <;> ring

/-- A moved web. -/
theorem IsPlaneWeb.comp_add {W : ℤ × ℤ → ℤ} (hW : IsPlaneWeb W) (v : ℤ × ℤ) :
    IsPlaneWeb fun z => W (v + z) := fun s => by
  have h := hW (v + s.1, s.2)
  rwa [(leftBrick_rightBrick_add v s).1, (leftBrick_rightBrick_add v s).2] at h

/-- The changes of moved heights. -/
theorem jump_moveHeight (c : ℤ × ℤ) (H : ℤ × ℤ →₀ ℤ) (s : Segment) :
    jump (moveHeight c H) (c + s.1, s.2) = jump H s := by
  simp [jump, leftBrick_rightBrick_add]

/-- Moved families of heights. -/
theorem IsHeightFamily.moveHeight {N : ℕ} {b : Fin N → ℤ × ℤ →₀ ℤ} (hb : IsHeightFamily H b)
    (c : ℤ × ℤ) : IsHeightFamily (moveHeight c H) fun x => Sl2.moveHeight c (b x) := by
  refine ⟨?_, fun x s => ?_⟩
  · ext p
    have := DFunLike.congr_fun hb.1 (-c + p)
    simp only [Finsupp.finsetSum_apply, moveHeight_apply] at this ⊢
    exact this
  · have h := hb.2 x (-c + s.1, s.2)
    have e : s = (c + (-c + s.1), s.2) := by simp
    rw [e, jump_moveHeight c _ (-c + s.1, s.2), jump_moveHeight c _ (-c + s.1, s.2)]
    exact h

/-- The families of heights of moved webs. -/
def familyEquiv (c : ℤ × ℤ) (H : ℤ × ℤ →₀ ℤ) :
    HeightFamily H 2 ≃ HeightFamily (moveHeight c H) 2 where
  toFun b := ⟨fun x => moveHeight c (b.1 x), IsHeightFamily.moveHeight b.2 c⟩
  invFun b := ⟨fun x => moveHeight (-c) (b.1 x), by
    simpa using IsHeightFamily.moveHeight b.2 (-c)⟩
  left_inv b := by simp
  right_inv b := Subtype.ext (funext fun x => by
    simpa using moveHeight_neg_moveHeight (-c) (b.1 x))

/-- The matrix of a moved membrane. -/
theorem stepMatrix_moveHeight (c p : ℤ × ℤ) (ε : ℤ) (H H' : ℤ × ℤ →₀ ℤ) :
    (stepMatrix φ p ε H H').submatrix (familyEquiv c H).symm (familyEquiv c H').symm =
      stepMatrix φ (c + p) ε (moveHeight c H) (moveHeight c H') := by
  ext b a
  obtain ⟨b, rfl⟩ := (familyEquiv c H).surjective b
  obtain ⟨a, rfl⟩ := (familyEquiv c H').surjective a
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  have hinj : Function.Injective (moveHeight c) := fun g g' h => by
    rw [← moveHeight_neg_moveHeight c g, h, moveHeight_neg_moveHeight]
  refine if_congr (forall_congr' fun x => ?_) (congrArg _ (stepWeight_congr (fun x => ?_)
    fun x k => ?_).symm) rfl
  · change _ ↔ moveHeight c (a.1 x) = moveHeight c (b.1 x) + single (c + p)
      (if moveHeight c (a.1 x) (c + p) ≠ moveHeight c (b.1 x) (c + p) then ε else 0)
    rw [moveHeight_add_apply, moveHeight_add_apply, ← moveHeight_add_single, hinj.eq_iff]
  · exact ⟨moveHeight_add_apply _ _ _, moveHeight_add_apply _ _ _⟩
  · rw [hexNeighbour_add]
    exact ⟨moveHeight_add_apply _ _ _, moveHeight_add_apply _ _ _⟩

/-- The matrix of a moved dot. -/
theorem dotMatrix_moveHeight (c : ℤ × ℤ) (s : Segment) (H : ℤ × ℤ →₀ ℤ) :
    (dotMatrix φ s H).submatrix (familyEquiv c H).symm (familyEquiv c H).symm =
      dotMatrix φ (c + s.1, s.2) (moveHeight c H) := by
  rw [dotMatrix, Matrix.submatrix_diagonal_equiv, dotMatrix]
  congr 1
  funext b
  obtain ⟨b, rfl⟩ := (familyEquiv c H).surjective b
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  exact Finset.sum_congr rfl fun x _ => by
    rw [show ((familyEquiv c H) b).1 x = moveHeight c (b.1 x) from rfl, jump_moveHeight]

/-- Moved movies. -/
theorem IsMovie.moveHeight (c : ℤ × ℤ) {M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K}
    (h : IsMovie φ R M d) : IsMovie φ ((c + ·) '' R)
      (M.submatrix (familyEquiv c H₀).symm (familyEquiv c H).symm) d := by
  induction h with
  | one =>
    rw [Matrix.submatrix_one_equiv]
    exact .one
  | @thick H H' M d ε p _ hp hε hH' ih =>
    have e := ih.thick (H' := Sl2.moveHeight c H') ⟨p, hp, rfl⟩ hε
      (by rw [hH', moveHeight_add_single])
    rwa [← stepMatrix_moveHeight, Matrix.submatrix_mul_equiv] at e
  | @thin H H' M d ε p _ hp hε hH' ih =>
    have e := ih.thin (H' := Sl2.moveHeight c H') ⟨p, hp, rfl⟩ hε
      (by rw [hH', moveHeight_add_single])
    rw [← stepMatrix_moveHeight, Matrix.submatrix_mul_equiv] at e
    have hd : thinDegree (Sl2.moveHeight c H) (c + p) = thinDegree H p := by
      simp only [thinDegree, hexNeighbour_add, moveHeight_add_apply]
    rwa [hd] at e
  | @dot H M d s _ hl hr ih =>
    have e := ih.dot (s := (c + s.1, s.2)) ⟨_, hl, (leftBrick_rightBrick_add c s).1.symm⟩
      ⟨_, hr, (leftBrick_rightBrick_add c s).2.symm⟩
    rwa [← dotMatrix_moveHeight, Matrix.submatrix_mul_equiv] at e

/-- Moved combinations. -/
theorem submatrix_mem_movieHom (c : ℤ × ℤ) {M : Matrix (HeightFamily H 2) (HeightFamily H' 2) K}
    (h : M ∈ movieHom φ R H H' d) : M.submatrix (familyEquiv c H).symm (familyEquiv c H').symm ∈
      movieHom φ ((c + ·) '' R) (moveHeight c H) (moveHeight c H') d := by
  induction h using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨M', e, s, k, hM', hs, hd, rfl⟩ := hM
    exact Submodule.subset_span ⟨_, e, s, k, hM'.moveHeight c, hs, hd, rfl⟩
  | zero => exact zero_mem _
  | add M M' _ _ h h' => exact add_mem h h'
  | smul a M _ h => exact Submodule.smul_mem _ a h

/-- **Moved webs stay isomorphic.** -/
theorem WebIso.moveHeight (c : ℤ × ℤ) (h : WebIso φ R H H') :
    WebIso φ ((c + ·) '' R) (moveHeight c H) (moveHeight c H') := by
  obtain ⟨F, hF, G, hG, h₁, h₂⟩ := h
  refine ⟨_, submatrix_mem_movieHom c hF, _, submatrix_mem_movieHom c hG, ?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, h₁, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, h₂, Matrix.submatrix_one_equiv]

/-- **Moved sums of shifts stay sums.** -/
theorem WebSplits.moveHeight (c : ℤ × ℤ) (h : WebSplits φ R H H') :
    WebSplits φ ((c + ·) '' R) (moveHeight c H) (moveHeight c H') := by
  obtain ⟨P, hP, Q, hQ, P', hP', Q', hQ', h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨_, submatrix_mem_movieHom c hP, _, submatrix_mem_movieHom c hQ, _,
    submatrix_mem_movieHom c hP', _, submatrix_mem_movieHom c hQ', ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, h₁, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, h₂, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, h₃, Matrix.submatrix_zero]
    rfl
  · rw [Matrix.submatrix_mul_equiv, h₄, Matrix.submatrix_zero]
    rfl
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.submatrix_one_equiv
      (familyEquiv c H).symm, ← h₅, Matrix.submatrix_add]
    rfl

/-- Moving a relation between webs in a strip. -/
theorem exists_box_comp_add {P : Set (ℤ × ℤ) → (ℤ × ℤ →₀ ℤ) → (ℤ × ℤ →₀ ℤ) → Prop}
    (hP : ∀ {R R' H H'}, R ⊆ R' → P R H H' → P R' H H') {W W' : ℤ × ℤ → ℤ} (v : ℤ × ℤ)
    (hm : ∀ {R H H'}, P R H H' → P ((-v + ·) '' R) (moveHeight (-v) H) (moveHeight (-v) H'))
    (h : ∃ N : ℕ, (∀ p ∉ box N, W' p = W p) ∧ ∀ (H H' : ℤ × ℤ →₀ ℤ) (c : ℤ), IsBounded 2 H →
      (∀ p ∈ box (N + 1), H p = c + W p) → (∀ p, H' p = H p + (W' p - W p)) → P (box N) H H') :
    ∃ N : ℕ, (∀ p ∉ box N, W' (v + p) = W (v + p)) ∧ ∀ (H H' : ℤ × ℤ →₀ ℤ) (c : ℤ),
      IsBounded 2 H → (∀ p ∈ box (N + 1), H p = c + W (v + p)) →
        (∀ p, H' p = H p + (W' (v + p) - W (v + p))) → P (box N) H H' := by
  obtain ⟨N, hN, h⟩ := h
  have hbox : ∀ {n p}, v + p ∈ box n → p ∈ box (n + v.1.natAbs + v.2.natAbs) := fun {n p} hp => by
    simp only [mem_box, Prod.fst_add, Prod.snd_add, Nat.cast_add] at hp ⊢
    omega
  refine ⟨N + v.1.natAbs + v.2.natAbs, fun p hp => hN _ fun h => hp (hbox h),
    fun H H' c hb hH hH' => ?_⟩
  have e := hm (h (moveHeight v H) (moveHeight v H') c (fun s => ?_) (fun p hp => ?_) fun p => ?_)
  · simp only [moveHeight_neg_moveHeight] at e
    refine hP ?_ e
    rintro _ ⟨p, hp, rfl⟩
    exact hbox (by simpa using hp)
  · have := hb (-v + s.1, s.2)
    rwa [← jump_moveHeight v, show (v + (-v + s.1, s.2).1, (-v + s.1, s.2).2) = s by simp] at this
  · rw [moveHeight_apply, hH _ (by
      have := hbox (n := N + 1) (p := -v + p) (by simpa using hp)
      rwa [show N + v.1.natAbs + v.2.natAbs + 1 = N + 1 + v.1.natAbs + v.2.natAbs by ring])]
    simp
  · rw [moveHeight_apply, hH', moveHeight_apply]
    simp

/-- **Moved webs in a strip** stay isomorphic. -/
theorem StripIso.comp_add {W W' : ℤ × ℤ → ℤ} (h : StripIso φ W W') (v : ℤ × ℤ) :
    StripIso φ (fun p => W (v + p)) fun p => W' (v + p) :=
  exists_box_comp_add (P := WebIso φ) (fun hR h => h.mono hR) v (fun h => h.moveHeight _) h

/-- **Moved sums of shifts in a strip** stay sums. -/
theorem StripSplits.comp_add {W W' : ℤ × ℤ → ℤ} (h : StripSplits φ W W') (v : ℤ × ℤ) :
    StripSplits φ (fun p => W (v + p)) fun p => W' (v + p) :=
  exists_box_comp_add (P := WebSplits φ) (fun hR h => h.mono hR) v (fun h => h.moveHeight _) h

end FoamCat.Sl2
