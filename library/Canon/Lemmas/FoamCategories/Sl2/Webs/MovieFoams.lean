/-
Matrices of movies of webs as combinations of foams that can be drawn in many webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.Webs.MoveValues

/-!
# Movies as combinations of foams

The matrix of a movie between two webs is the operator of a combination of composites of elementary
foams, which can be drawn in every web that is the same near the bricks of the movie.

* `FoamCat.Sl2.IsDrawnMovie`: combinations of foams with a given matrix.
* `FoamCat.Sl2.exists_isDrawnMovie`: every matrix of a movie has one.
* `FoamCat.Sl2.eq_of_movieHom_ne_zero`: the heights outside do not change.
-/

open GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {H₀ H H' : ℤ × ℤ →₀ ℤ}
  {p : ℤ × ℤ} {c d d' : ℤ} {N : ℕ} {R : Set (ℤ × ℤ)}

/-- The combination `F` of composites of elementary foams near some bricks has the matrix `M` between
the webs of `H₀` and `H`, and can be drawn in all webs that are like that of `H₀` there. -/
structure IsDrawnMovie (φ : MvPolynomial (Fin 2) ℤ →+* K) (N : ℕ) {H₀ H : ℤ × ℤ →₀ ℤ}
    (M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K) (d : ℤ)
    (F : FreeAlgebra (SymPoly 2 ℤ) Move) : Prop where
  /-- The matrix. -/
  apply_eq : ∀ (v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K) (b : HeightFamily H₀ 2),
    moveHom φ F v b.1 = ∑ a, M b a * v a.1
  /-- In other webs. -/
  exists_mem : ∀ (G G' : ℤ × ℤ →₀ ℤ) (c : ℤ), (∀ p ∈ box (N + 1), G p = c + H₀ p) →
    G' = G + (H - H₀) → ∃ f, (F, f) ∈ compositeValues (box N) G G' d

/-- The identity. -/
theorem IsDrawnMovie.one : IsDrawnMovie φ N (1 : Matrix (HeightFamily H₀ 2) (HeightFamily H₀ 2) K) 0
    1 where
  apply_eq v b := by simp [Matrix.one_apply]
  exists_mem G G' c _ hG' := by
    obtain rfl : G' = G := by rw [hG', sub_self, add_zero]
    exact ⟨_, Submodule.subset_span ⟨[], _, 0, 1, 0, .nil, MvPolynomial.isHomogeneous_one _ _,
      by simp, Prod.ext (by simp) rfl⟩⟩

/-- The matrix of a product. -/
theorem IsDrawnMovie.mul_apply {M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K}
    {F : FreeAlgebra (SymPoly 2 ℤ) Move} (h : IsDrawnMovie φ N M d F)
    {M' : Matrix (HeightFamily H 2) (HeightFamily H' 2) K} {F' : FreeAlgebra (SymPoly 2 ℤ) Move}
    (h' : IsDrawnMovie φ N M' d' F') (v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K) (b : HeightFamily H₀ 2) :
    moveHom φ (F * F') v b.1 = ∑ a, (M * M') b a * v a.1 := by
  rw [map_mul, Module.End.mul_apply, h.apply_eq]
  simp only [h'.apply_eq, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- A further elementary foam. -/
theorem IsDrawnMovie.mul_ι {M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K}
    {F : FreeAlgebra (SymPoly 2 ℤ) Move} (h : IsDrawnMovie φ N M d F) {x : Move}
    {M' : Matrix (HeightFamily H 2) (HeightFamily H' 2) K}
    (hM' : ∀ (v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K) (b : HeightFamily H 2),
      moveOp φ x v b.1 = ∑ a, M' b a * v a.1)
    (hx : ∀ (G G' : ℤ × ℤ →₀ ℤ) (c : ℤ), (∀ p ∈ box (N + 1), G p = c + H p) →
      G' = G + (H' - H) → ∃ T : Continuation G G', IsComposite (box N) [x] T d') :
    IsDrawnMovie φ N (M * M') (d + d') (F * FreeAlgebra.ι _ x) where
  apply_eq v b := by
    rw [map_mul, Module.End.mul_apply, h.apply_eq]
    simp only [moveHom_ι, hM', Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  exists_mem G G' c hG hG' := by
    obtain ⟨f, hf⟩ := h.exists_mem G (G + (H - H₀)) c hG rfl
    obtain ⟨T, hT⟩ := hx (G + (H - H₀)) G' c (fun p hp => by
      rw [Finsupp.add_apply, Finsupp.sub_apply, hG p hp]
      ring) (by rw [hG']; abel)
    exact exists_mul_mem_compositeValues hf (Submodule.subset_span ⟨[x], T, d', 1, 0, hT,
      MvPolynomial.isHomogeneous_one _ _, by simp, Prod.ext (by simp) rfl⟩)

/-- The degree of a membrane depends only on the heights near its brick. -/
theorem thinDegree_congr (hp : p ∈ box N) (h : ∀ q ∈ box (N + 1), H' q = c + H q) :
    thinDegree H' p = thinDegree H p := by
  simp only [thinDegree, h _ (hexNeighbour_mem_box hp _), add_sub_add_left_eq_sub]

/-- **The foams of a movie.** -/
theorem IsMovie.exists_isDrawnMovie {M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K}
    (h : IsMovie φ (box N) M d) : ∃ F, IsDrawnMovie φ N M d F := by
  have membrane : ∀ {H H' : ℤ × ℤ →₀ ℤ} {M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K}
      {p : ℤ × ℤ} {c d : ℤ}, (∃ F, IsDrawnMovie φ N M d F) → p ∈ box N → |c| = 1 ∨ |c| = 2 →
      H' = H + single p c → ∃ F, IsDrawnMovie φ N (M * stepMatrix φ p c.sign H H')
        (d + if |c| = 1 then thinDegree H p else 0) F := by
    rintro H H' M p c d ⟨F, hF⟩ hp hc hH'
    have hc₀ : c ≠ 0 := by
      rintro rfl
      simp at hc
    refine ⟨_, hF.mul_ι (x := .membrane p c) (moveOp_membrane_apply hc₀ hH')
      fun G G' e hG hG' => ?_⟩
    have hG'' : G' = G + single p c := by rw [hG', hH', add_sub_cancel_left]
    subst hG''
    obtain ⟨S, hS⟩ := exists_membrane G p hc₀
    have := (IsComposite.nil (R := box N)).membrane hp hc rfl hS
    rw [zero_add, thinDegree_congr hp hG] at this
    exact ⟨_, this⟩
  have h₂ : Int.sign 2 = 1 := rfl
  induction h with
  | one => exact ⟨1, .one⟩
  | @thick H H' M d ε p _ hp hε hH' ih =>
    have := membrane ih hp (c := ε * 2) (by rcases hε with rfl | rfl <;> simp) hH'
    rcases hε with rfl | rfl <;> simpa [h₂] using this
  | @thin H H' M d ε p _ hp hε hH' ih =>
    have := membrane ih hp (c := ε) (by rcases hε with rfl | rfl <;> simp) hH'
    rcases hε with rfl | rfl <;> simpa using this
  | @dot H M d s _ hl hr ih =>
    obtain ⟨F, hF⟩ := ih
    by_cases hs : jump H s = 0
    · have h0 : dotMatrix φ s H = 0 := by
        refine Matrix.diagonal_eq_zero.2 (funext fun b => Finset.sum_eq_zero fun x _ => if_pos ?_)
        have := b.2.2 x s
        rwa [hs, Int.sign_zero, or_self] at this
      exact ⟨0, fun v b => by simp [h0], fun _ _ _ _ _ => ⟨0, zero_mem _⟩⟩
    · refine ⟨_, hF.mul_ι (x := .dot s) (fun v b => ?_) fun G G' e hG hG' => ?_⟩
      · rw [moveOp_dot_apply, dotMatrix]
        simp [Matrix.diagonal_apply]
      · obtain rfl : G' = G := by rw [hG', sub_self, add_zero]
        obtain ⟨e, rfl⟩ := exists_segmentOf_eq (H := G') (s := s) (by
          rwa [jump, hG _ (box_subset_box_succ N hl), hG _ (box_subset_box_succ N hr),
            add_sub_add_left_eq_sub])
        exact ⟨_, by simpa using (IsComposite.nil (R := box N)).dot e hl hr⟩

/-- **The foams of combinations of movies.** -/
theorem exists_isDrawnMovie {M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K}
    (h : M ∈ movieHom φ (box N) H₀ H d) : ∃ F, IsDrawnMovie φ N M d F := by
  induction h using Submodule.span_induction with
  | mem M h =>
    obtain ⟨M, e, s, k, hM, hs, rfl, rfl⟩ := h
    obtain ⟨F, hF⟩ := hM.exists_isDrawnMovie
    refine ⟨s • F, fun v b => ?_, fun G G' c hG hG' => ?_⟩
    · rw [moveHom_smul, LinearMap.smul_apply, Pi.smul_apply, hF.apply_eq, Finset.smul_sum]
      simp only [Matrix.smul_apply, smul_mul_assoc]
    · obtain ⟨f, hf⟩ := hF.exists_mem G G' c hG hG'
      simpa [add_comm] using exists_mul_mem_compositeValues (d := 2 * k) (Submodule.subset_span
        ⟨[], _, 0, s, k, .nil, hs, zero_add _, rfl⟩) hf
  | zero => exact ⟨0, fun v b => by simp, fun _ _ _ _ _ => ⟨0, zero_mem _⟩⟩
  | add M M' _ _ h h' =>
    obtain ⟨F, hF⟩ := h
    obtain ⟨F', hF'⟩ := h'
    refine ⟨F + F', fun v b => ?_, fun G G' c hG hG' => ?_⟩
    · rw [map_add, LinearMap.add_apply, Pi.add_apply, hF.apply_eq, hF'.apply_eq,
        ← Finset.sum_add_distrib]
      simp only [Matrix.add_apply, add_mul]
    · obtain ⟨f, hf⟩ := hF.exists_mem G G' c hG hG'
      obtain ⟨f', hf'⟩ := hF'.exists_mem G G' c hG hG'
      exact ⟨f + f', add_mem hf hf'⟩
  | smul a M _ h =>
    obtain ⟨F, hF⟩ := h
    refine ⟨a • F, fun v b => ?_, fun G G' c hG hG' => ?_⟩
    · rw [map_zsmul, LinearMap.smul_apply, Pi.smul_apply, hF.apply_eq, Finset.smul_sum]
      simp only [Matrix.smul_apply, smul_mul_assoc]
    · obtain ⟨f, hf⟩ := hF.exists_mem G G' c hG hG'
      exact ⟨a • f, Submodule.smul_mem _ a hf⟩

/-- Movies in a set of bricks join only pairs of heights that are the same outside. -/
theorem IsMovie.eq_of_ne_zero {M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K}
    (h : IsMovie φ R M d) {b : HeightFamily H₀ 2} {a : HeightFamily H 2} (hM : M b a ≠ 0) (x : Fin 2)
    (hp : p ∉ R) : a.1 x p = b.1 x p := by
  have step : ∀ {H H' : ℤ × ℤ →₀ ℤ} {M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K} {q : ℤ × ℤ}
      {ε : ℤ} {a : HeightFamily H' 2}, (∀ {a : HeightFamily H 2}, M b a ≠ 0 → a.1 x p = b.1 x p) →
      q ∈ R → (M * stepMatrix φ q ε H H') b a ≠ 0 → a.1 x p = b.1 x p := by
    intro H H' M q ε a ih hq hM
    obtain ⟨a', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hM
    have h' : stepMatrix φ q ε H H' a' a ≠ 0 := right_ne_zero_of_mul h
    rw [stepMatrix] at h'
    split_ifs at h' with hx
    · rw [hx x, Finsupp.add_apply, Finsupp.single_eq_of_ne (by rintro rfl; exact hp hq), add_zero,
        ih (left_ne_zero_of_mul h)]
    · exact absurd rfl h'
  induction h with
  | one =>
    rw [Matrix.one_apply] at hM
    split_ifs at hM with h
    · rw [h]
    · exact absurd rfl hM
  | thick _ hq _ _ ih => exact step (fun h => ih h) hq hM
  | thin _ hq _ _ ih => exact step (fun h => ih h) hq hM
  | dot _ _ _ ih =>
    rw [dotMatrix, Matrix.mul_diagonal] at hM
    exact ih (left_ne_zero_of_mul hM)

/-- **Combinations of movies** in a set of bricks join only pairs of heights that are the same
outside. -/
theorem eq_of_movieHom_ne_zero {M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K}
    (h : M ∈ movieHom φ R H₀ H d) {b : HeightFamily H₀ 2} {a : HeightFamily H 2} (hM : M b a ≠ 0)
    (x : Fin 2) (hp : p ∉ R) : a.1 x p = b.1 x p := by
  by_contra hne
  refine hM ?_
  clear hM
  induction h using Submodule.span_induction with
  | mem M h =>
    obtain ⟨M, e, s, k, hM, -, -, rfl⟩ := h
    rw [Matrix.smul_apply, not_not.1 fun h => hne (hM.eq_of_ne_zero h x hp), smul_zero]
  | zero => rfl
  | add M M' _ _ h h' => rw [Matrix.add_apply, h, h', add_zero]
  | smul a M _ h => rw [Matrix.smul_apply, h, smul_zero]

end FoamCat.Sl2
