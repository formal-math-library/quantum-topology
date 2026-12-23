/-
Movies of plane webs given by heights, through their matrices on families of heights.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickStepValues

/-!
# Movies of webs

A plane web with labels `1` and `2` is given by heights on the bricks.  A foam between two such webs
that agree outside a set of bricks can be made of membranes, at which the height of one brick
changes, and of dots.  On families of two heights a membrane has a matrix with known entries.  So
combinations of foams in the set are matrices, and webs are isomorphic in the set if two such
matrices are inverse.

* `FoamCat.Sl2.IsMovie`: the matrices of membranes and dots in a set of bricks, with their degrees.
* `FoamCat.Sl2.movieHom`: combinations of them.
* `FoamCat.Sl2.WebIso`, `FoamCat.Sl2.WebSplits`: isomorphic webs, and a web that is the sum of two
  shifts of another one.
-/

open GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {R : Set (ℤ × ℤ)}
  {H₀ H H' H'' : ℤ × ℤ →₀ ℤ} {d d' : ℤ}

open Classical in
/-- The matrix of the membrane at the brick `p` between two webs, where `ε` is `1` if the brick is
raised and `-1` if it is lowered: every pigment of the membrane changes its height there by `ε`. -/
def stepMatrix (φ : MvPolynomial (Fin 2) ℤ →+* K) (p : ℤ × ℤ) (ε : ℤ) (H H' : ℤ × ℤ →₀ ℤ) :
    Matrix (HeightFamily H 2) (HeightFamily H' 2) K := fun b a =>
  if ∀ x, a.1 x = b.1 x + single p (if a.1 x p ≠ b.1 x p then ε else 0) then
    specialValue φ (stepWeight p b.1 a.1) else 0

open Classical in
/-- The matrix of a dot on a segment: the sum of the variables of its pigments. -/
def dotMatrix (φ : MvPolynomial (Fin 2) ℤ →+* K) (s : Segment) (H : ℤ × ℤ →₀ ℤ) :
    Matrix (HeightFamily H 2) (HeightFamily H 2) K :=
  Matrix.diagonal fun b => ∑ x : Fin 2, if jump (b.1 x) s = 0 then 0 else φ (X x)

/-- The degree of a membrane labelled `1`: half the number of lines labelled `1` that reach the
brick, less one. -/
def thinDegree (H : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) : ℤ :=
  ((Finset.univ.filter fun k : Fin 6 =>
    Odd (H (hexNeighbour p k) - H (hexNeighbour p (k - 1)))).card / 2 : ℕ) - 1

/-- The matrices of the foams that are made of membranes at bricks of a set and of dots on segments
between them, with their degrees. -/
inductive IsMovie (φ : MvPolynomial (Fin 2) ℤ →+* K) (R : Set (ℤ × ℤ)) {H₀ : ℤ × ℤ →₀ ℤ} :
    ∀ {H : ℤ × ℤ →₀ ℤ}, Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K → ℤ → Prop
  /-- Nothing happens. -/
  | one : IsMovie φ R (H := H₀) 1 0
  /-- A membrane labelled `2`. -/
  | thick {H H' : ℤ × ℤ →₀ ℤ} {M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K} {d ε : ℤ}
      {p : ℤ × ℤ} (h : IsMovie φ R M d) (hp : p ∈ R) (hε : ε = 1 ∨ ε = -1)
      (hH' : H' = H + single p (ε * 2)) : IsMovie φ R (M * stepMatrix φ p ε H H') d
  /-- A membrane labelled `1`. -/
  | thin {H H' : ℤ × ℤ →₀ ℤ} {M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K} {d ε : ℤ}
      {p : ℤ × ℤ} (h : IsMovie φ R M d) (hp : p ∈ R) (hε : ε = 1 ∨ ε = -1)
      (hH' : H' = H + single p ε) : IsMovie φ R (M * stepMatrix φ p ε H H') (d + thinDegree H p)
  /-- A dot on a segment labelled `1` or `2`. -/
  | dot {H : ℤ × ℤ →₀ ℤ} {M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K} {d : ℤ}
      {s : Segment} (h : IsMovie φ R M d) (hl : leftBrick s ∈ R) (hr : rightBrick s ∈ R) :
      IsMovie φ R (M * dotMatrix φ s H) (d + 2)

/-- The matrices of combinations of foams of degree `d` in a set of bricks, with coefficients in the
symmetric polynomials, the degree of a variable being `2`. -/
def movieHom (φ : MvPolynomial (Fin 2) ℤ →+* K) (R : Set (ℤ × ℤ)) (H₀ H : ℤ × ℤ →₀ ℤ) (d : ℤ) :
    Submodule ℤ (Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K) :=
  Submodule.span ℤ {M | ∃ (M' : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K) (e : ℤ)
    (s : SymPoly 2 ℤ) (k : ℕ), IsMovie φ R M' e ∧ s.1.IsHomogeneous k ∧ e + 2 * k = d ∧
      M = φ s.1 • M'}

/-- Two webs are isomorphic by foams of degree zero in a set of bricks. -/
def WebIso (φ : MvPolynomial (Fin 2) ℤ →+* K) (R : Set (ℤ × ℤ)) (H H' : ℤ × ℤ →₀ ℤ) : Prop :=
  ∃ F ∈ movieHom φ R H H' 0, ∃ G ∈ movieHom φ R H' H 0, F * G = 1 ∧ G * F = 1

/-- The web of `H` is the sum of the shifts by `1` and `-1` of that of `H'`, by foams in a set of
bricks. -/
def WebSplits (φ : MvPolynomial (Fin 2) ℤ →+* K) (R : Set (ℤ × ℤ)) (H H' : ℤ × ℤ →₀ ℤ) : Prop :=
  ∃ P ∈ movieHom φ R H H' 1, ∃ Q ∈ movieHom φ R H' H (-1), ∃ P' ∈ movieHom φ R H H' (-1),
    ∃ Q' ∈ movieHom φ R H' H 1, Q * P = 1 ∧ Q' * P' = 1 ∧ Q * P' = 0 ∧ Q' * P = 0 ∧
      P * Q + P' * Q' = 1

/-! ### Composites -/

/-- A movie after another one. -/
theorem IsMovie.mul {M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K}
    {M' : Matrix (HeightFamily H 2) (HeightFamily H' 2) K} (h : IsMovie φ R M d)
    (h' : IsMovie φ R M' d') : IsMovie φ R (M * M') (d + d') := by
  induction h' with
  | one => simpa using h
  | thick _ hp hε hH' ih => simpa only [Matrix.mul_assoc] using ih.thick hp hε hH'
  | thin _ hp hε hH' ih =>
    simpa only [Matrix.mul_assoc, add_assoc] using ih.thin hp hε hH'
  | dot _ hl hr ih => simpa only [Matrix.mul_assoc, add_assoc] using ih.dot hl hr

/-- A movie in a set is one in every larger set. -/
theorem IsMovie.mono {R' : Set (ℤ × ℤ)} (hR : R ⊆ R')
    {M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K} (h : IsMovie φ R M d) :
    IsMovie φ R' M d := by
  induction h with
  | one => exact .one
  | thick _ hp hε hH' ih => exact ih.thick (hR hp) hε hH'
  | thin _ hp hε hH' ih => exact ih.thin (hR hp) hε hH'
  | dot _ hl hr ih => exact ih.dot (hR hl) (hR hr)

/-- A movie is a combination of movies. -/
theorem IsMovie.mem_movieHom {M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K}
    (h : IsMovie φ R M d) : M ∈ movieHom φ R H₀ H d :=
  Submodule.subset_span ⟨M, d, 1, 0, h, MvPolynomial.isHomogeneous_one _ _, by simp, by simp⟩

/-- The identity. -/
theorem one_mem_movieHom (H : ℤ × ℤ →₀ ℤ) : 1 ∈ movieHom φ R H H 0 :=
  IsMovie.one.mem_movieHom

/-- Composites add degrees. -/
theorem mul_mem_movieHom {F : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K}
    {G : Matrix (HeightFamily H 2) (HeightFamily H' 2) K} (hF : F ∈ movieHom φ R H₀ H d)
    (hG : G ∈ movieHom φ R H H' d') : F * G ∈ movieHom φ R H₀ H' (d + d') := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨M, e, s, k, hM, hs, hd, rfl⟩ := hF
    induction hG using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨M', e', s', k', hM', hs', hd', rfl⟩ := hG
      refine Submodule.subset_span ⟨M * M', e + e', s * s', k + k', hM.mul hM', hs.mul hs',
        by push_cast; linarith, ?_⟩
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      exact congrArg (· • _) (map_mul φ s.1 s'.1).symm
    | zero => simp
    | add G G' _ _ h h' => rw [Matrix.mul_add]; exact add_mem h h'
    | smul a G _ h => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ a h
  | zero => simp
  | add F F' _ _ h h' => rw [Matrix.add_mul]; exact add_mem h h'
  | smul a F _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ a h

/-- Combinations in a set are combinations in every larger set. -/
theorem movieHom_mono {R' : Set (ℤ × ℤ)} (hR : R ⊆ R') :
    movieHom φ R H₀ H d ≤ movieHom φ R' H₀ H d :=
  Submodule.span_mono fun _ ⟨M, e, s, k, hM, h⟩ => ⟨M, e, s, k, hM.mono hR, h⟩

/-! ### Isomorphisms -/

/-- A web is isomorphic to itself. -/
theorem WebIso.refl (H : ℤ × ℤ →₀ ℤ) : WebIso φ R H H :=
  ⟨1, one_mem_movieHom H, 1, one_mem_movieHom H, by simp, by simp⟩

/-- Isomorphisms are symmetric. -/
theorem WebIso.symm (h : WebIso φ R H H') : WebIso φ R H' H := by
  obtain ⟨F, hF, G, hG, h₁, h₂⟩ := h
  exact ⟨G, hG, F, hF, h₂, h₁⟩

/-- Isomorphisms compose. -/
theorem WebIso.trans (h : WebIso φ R H H') (h' : WebIso φ R H' H'') : WebIso φ R H H'' := by
  obtain ⟨F, hF, G, hG, h₁, h₂⟩ := h
  obtain ⟨F', hF', G', hG', h₁', h₂'⟩ := h'
  refine ⟨F * F', by simpa using mul_mem_movieHom hF hF', G' * G,
    by simpa using mul_mem_movieHom hG' hG, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc F', h₁', Matrix.one_mul, h₁]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc G, h₂, Matrix.one_mul, h₂']

/-- Isomorphisms in a set are isomorphisms in every larger set. -/
theorem WebIso.mono {R' : Set (ℤ × ℤ)} (hR : R ⊆ R') (h : WebIso φ R H H') : WebIso φ R' H H' := by
  obtain ⟨F, hF, G, hG, h⟩ := h
  exact ⟨F, movieHom_mono hR hF, G, movieHom_mono hR hG, h⟩

/-- A web that is isomorphic to a sum of shifts is one. -/
theorem WebIso.splits (h : WebIso φ R H H') (h' : WebSplits φ R H' H'') : WebSplits φ R H H'' := by
  obtain ⟨F, hF, G, hG, e₁, e₂⟩ := h
  obtain ⟨P, hP, Q, hQ, P', hP', Q', hQ', h₁, h₂, h₃, h₄, h₅⟩ := h'
  have key : ∀ (A : Matrix (HeightFamily H'' 2) (HeightFamily H' 2) K)
      (B : Matrix (HeightFamily H' 2) (HeightFamily H'' 2) K), A * G * (F * B) = A * B :=
    fun A B => by rw [Matrix.mul_assoc, ← Matrix.mul_assoc G, e₂, Matrix.one_mul]
  refine ⟨F * P, by simpa using mul_mem_movieHom hF hP, Q * G,
    by simpa using mul_mem_movieHom hQ hG,
    F * P', by simpa using mul_mem_movieHom hF hP', Q' * G, by simpa using mul_mem_movieHom hQ' hG,
    (key _ _).trans h₁, (key _ _).trans h₂, (key _ _).trans h₃, (key _ _).trans h₄, ?_⟩
  calc F * P * (Q * G) + F * P' * (Q' * G) = F * (P * Q + P' * Q') * G := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 1 := by rw [h₅, Matrix.mul_one, e₁]

/-- Splittings in a set are splittings in every larger set. -/
theorem WebSplits.mono {R' : Set (ℤ × ℤ)} (hR : R ⊆ R') (h : WebSplits φ R H H') :
    WebSplits φ R' H H' := by
  obtain ⟨P, hP, Q, hQ, P', hP', Q', hQ', h⟩ := h
  exact ⟨P, movieHom_mono hR hP, Q, movieHom_mono hR hQ, P', movieHom_mono hR hP', Q',
    movieHom_mono hR hQ', h⟩

end FoamCat.Sl2
