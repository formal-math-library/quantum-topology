/-
The monomials of the frame of a square as minors of its arc matrices.
-/
import Canon.Lemmas.FurtherTheory.TriangleFrame.Monomials
import Canon.Lemmas.FurtherTheorems.SLnNaturality.FlagUnique
import Canon.Lemmas.FurtherTheorems.SLnNaturality.SquareTorus

/-!
# The frame of a square as minors

The monomials of the frame of a square are minors of its arc matrices.  The same minors of the
rotated arc matrices have rotated degrees.

## Main definitions

* `FurtherTheorems.SLnNaturality.frameValue`: the minors of the frame, for the four positions of the
  diagonal.

## Main results

* `FurtherTheorems.SLnNaturality.frameValue_zero`: the monomials.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open Skein SLnTriangle Surface SLnSkein Matrix QuantumGroup

section Minors

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B] {q : Rˣ}

/-- The degree of a quantum determinant. -/
theorem qdet_mem_graded {ι : Type*} [AddCommMonoid ι] {A : ι → Submodule R B}
    [SetLike.GradedMonoid A] {m : ℕ} {X : Fin m → Fin m → B} {α β : Fin m → ι}
    (h : ∀ r c, X r c ∈ A (α r + β c)) : qdet q X ∈ A (∑ r, α r + ∑ c, β c) := by
  refine sum_mem fun σ _ => Submodule.smul_mem _ _ ?_
  have h1 := SetLike.list_prod_ofFn_mem_graded (A := A) (fun a => α (σ a) + β a) _
    fun a => h (σ a) a
  rwa [List.sum_ofFn, Finset.sum_add_distrib, Equiv.sum_comp σ α] at h1

variable {n : ℕ} {X Y : Matrix (Fin n) (Fin n) B}

/-- The minors of the last rows and columns of a product with a triangular matrix. -/
theorem flagMinor_mul (hX : IsQMatrix q X) (hX0 : ∀ s t, t < s → X s t = 0)
    (h : ∀ i j k l, Commute (X i j) (Y k l)) {l : ℕ} (hl : n - l + l ≤ n) :
    flagMinor q (X * Y) hl = flagMinor q X hl * flagMinor q Y hl := by
  have hf : StrictMono fun r : Fin l => (⟨n - l + r, by omega⟩ : Fin n) :=
    fun _ _ hrs => Nat.add_lt_add_left hrs _
  rw [flagMinor, flagMinor, flagMinor, ← (hX.submatrix hf hf).qdet_mul_of_commute _
    fun _ _ _ _ => h _ _ _ _]
  congr 1
  funext r c
  rw [Matrix.mul_apply]
  refine (Fintype.sum_of_injective _ hf.injective _ _ (fun u hu => ?_) fun _ => rfl).symm
  rw [hX0 _ u, zero_mul]
  show (u : ℕ) < n - l + r
  by_contra hlt
  exact hu ⟨⟨u - (n - l), by omega⟩, Fin.ext (by dsimp only; omega)⟩

end Minors

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The minors of the arcs around a corner of a triangle are monomials. -/
theorem flagMinor_arcMatrix {B : Type*} [Ring B] [Algebra R B] {ω : Rˣ}
    {z : (SmallVertex n → ℤ) → B} (hz : IsQuiverFamily n ω z) (hn : 0 < n) (k : Fin 3) {i m : ℕ}
    (h : i + m ≤ n) :
    flagMinor (qParam n (ω ^ n))⁻¹ (arcMatrix z (k + 1) (k + 2)) h = z (cornerExponent k i m) := by
  have e := arcMatrix_succ z (k + 1)
  obtain ⟨e1, e2, -, -⟩ := SLnTriangle.fin_three_add k
  have hq : qParam n (ω ^ n) = ω ^ (2 * n ^ 2) := by
    rw [qParam, ← pow_mul]
    ring_nf
  rw [e1, e2] at e
  rw [e, hq, flagMinor, qdet_bottomMatrix_minor (hz.isMonomialFamily k) hn h, cornerFamily]
  refine congrArg z (funext fun b => ?_)
  have hs := SLnTriangle.coord_sum k b
  rw [onPoints_apply]
  show pathExponent n _ (n - b.1 (k + 1)) (b.1 (k + 2)) = _
  rw [pathExponent_framePath h (by omega) (by omega), cornerExponent]

variable {F : Type*} [Fintype F] (w : Rˣ) {f₁ f₂ : F} (k₁ k₂ : Fin 3)

variable (R f₁ f₂) in
/-- The minors of the frame of a square.  The number `d` counts the quarter turns. -/
def frameValue (d : Fin 4) :
    FrameIndex n f₁ f₂ → QuantumTorus R w (squareForm n f₁ f₂ k₁ k₂)
  | .left _ _ _ _ h => flagMinor (qParam n (w ^ n))⁻¹ (squareArc n R w f₁ f₂ k₁ k₂ d (d + 1)) h
  | .right _ _ _ _ h =>
    flagMinor (qParam n (w ^ n))⁻¹ (squareArc n R w f₁ f₂ k₁ k₂ (d + 2) (d + 3)) h
  | .diagonal l _ hl => flagMinor (qParam n (w ^ n))⁻¹ (squareArc n R w f₁ f₂ k₁ k₂ (d + 3) d)
    (show n - l + l ≤ n by omega)
  | .other f b h₁ h₂ => QuantumTorus.e w _
    ⟨singleFace f (Pi.single b 1), singleFace_mem_squareLattice h₁ h₂ k₁ k₂ _⟩

/-- The minors of the arc matrices in the torus of the faces. -/
theorem squareToFace_flagMinor (hf : f₁ ≠ f₂) {i j : Fin 4} (hij : i ≠ j) {a m : ℕ}
    (h : a + m ≤ n) : squareToFace n w f₁ f₂ k₁ k₂
        (flagMinor (qParam n (w ^ n))⁻¹ (squareArc n R w f₁ f₂ k₁ k₂ i j) h) =
      flagMinor (qParam n (w ^ n))⁻¹
        (squareMatrix (faceFamily n w f₁) (faceFamily n w f₂) k₁ k₂ i j) h := by
  rw [flagMinor, map_qdet]
  simp only [squareToFace_squareArc w k₁ k₂ hf hij]
  rfl

/-- **The monomials of the frame** of a square are the minors of its arc matrices. -/
theorem frameValue_zero (hn : 0 < n) (hf : f₁ ≠ f₂) (a : FrameIndex n f₁ f₂) :
    frameValue R w f₁ f₂ k₁ k₂ 0 a =
      QuantumTorus.e w _ ⟨frameExponent k₁ k₂ a, frameExponent_mem hf k₁ k₂ a⟩ := by
  refine squareToFace_injective w f₁ f₂ k₁ k₂ ?_
  rw [squareToFace_e]
  have hmap := fun {i j : Fin 4} => squareToFace_flagMinor (n := n) (R := R) w k₁ k₂ hf (i := i)
    (j := j)
  obtain ⟨i, m, -, -, h⟩ | ⟨i, m, -, -, h⟩ | ⟨l, -, hl⟩ | ⟨f, b, h₁, h₂⟩ := a
  · exact (hmap (by decide) h).trans
      (flagMinor_arcMatrix (isQuiverFamily_faceFamily w f₁) hn k₁ h)
  · exact (hmap (by decide) h).trans
      (flagMinor_arcMatrix (isQuiverFamily_faceFamily w f₂) hn k₂ h)
  · have hl' : n - l + l ≤ n := by omega
    refine (hmap (by decide) hl').trans ?_
    have hsq := isSquare_faceFamily (n := n) (R := R) w f₁ f₂ hf
    obtain ⟨a1, a2, a3, a4⟩ := SLnTriangle.fin_three_add k₁
    obtain ⟨b1, b2, b3, b4⟩ := SLnTriangle.fin_three_add k₂
    have e1 := flagMinor_arcMatrix hsq.right hn (k₂ + 1) hl'
    have e2 := flagMinor_arcMatrix hsq.left hn (k₁ + 2) hl'
    have e3 := isQMatrix_arcMatrix_succ hsq.right hn (k₂ + 2)
    have e4 : ∀ s t : Fin n, t < s →
        arcMatrix (faceFamily (R := R) n w f₂) (k₂ + 2) (k₂ + 2 + 1) s t = 0 := fun _ _ =>
      arcMatrix_succ_eq_zero _ _
    rw [b1, b2] at e1
    rw [a3, a4] at e2
    rw [b3] at e3 e4
    refine (flagMinor_mul (Y := arcMatrix (faceFamily n w f₁) k₁ (k₁ + 1)) e3 e4
      (hsq.symm.commute_arcMatrix _ _ _ _) hl').trans ?_
    rw [e1, e2, faceFamily, faceFamily, QuantumTorus.e_mul_e, faceForm_singleFace_of_ne hf.symm,
      zpow_zero, Units.val_one, one_smul, add_comm]
    rfl
  · exact squareToFace_e _ _ _ _ _ _

end FurtherTheorems.SLnNaturality
