/-
A marked strand among upward strands of one colour, as operators inside a word.
-/
import Canon.Lemmas.FoamCategories.Invariance.MarkedTransport
import Canon.Lemmas.FoamCategories.Invariance.WindowRep

/-!
# The marked window

`N` upward strands of colour `s` and one of colour `t`, between the words `ur.reverse` and `v`:
the projections onto the words `E_s^j E_t E_s^(N-j)`, the dots and the crossings, as operators on
families of 2-morphisms, satisfy the linear marked relations
(`FoamCat.isLinearMarked_window`), as these pass through maps that respect sums, multiples and
products (`FoamCat.IsLinearMarked.map`).

## Main results

* `FoamCat.IsLinearMarked.map`, `FoamCat.isLinearMarked_window`.
* `FoamCat.windowP_eq`, `FoamCat.windowP_mul_windowX`, `FoamCat.windowP_mul_windowT`: the values.
-/

universe u v w

open PresentedBicategory KacMoody KLRAlgebra MulOpposite

namespace FoamCat

section Map

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {p : MvPolynomial (Fin 2) k} {P X T : ℕ → A} {n : ℕ}

/-- A map that respects products sends a product with a power to the product with the power. -/
theorem nonUnital_map_mul_pow (φ : A →ₙₐ[k] B) (e x : A) (m : ℕ) :
    φ (e * x ^ m) = φ e * φ x ^ m := by
  induction m generalizing e with
  | zero => simp
  | succ m ih => rw [pow_succ', pow_succ', ← mul_assoc, ih, map_mul, mul_assoc]

/-- A map that respects sums, multiples and products respects values of polynomials in two
variables. -/
theorem nonUnital_map_evalTwo (φ : A →ₙₐ[k] B) (q : MvPolynomial (Fin 2) k) (e x y : A) :
    φ (evalTwo q e x y) = evalTwo q (φ e) (φ x) (φ y) := by
  simp only [evalTwo, map_sum, map_smul, nonUnital_map_mul_pow]

/-- A map that respects sums, multiples and products respects divided differences. -/
theorem nonUnital_map_divDiff (φ : A →ₙₐ[k] B) (q : MvPolynomial (Fin 2) k) (e x y z : A) :
    φ (divDiff q e x y z) = divDiff q (φ e) (φ x) (φ y) (φ z) := by
  simp only [divDiff, map_sum, map_smul, nonUnital_map_mul_pow]

/-- The relations of a marked strand pass through a map that respects sums, multiples and
products. -/
theorem isMarkedHecke_map (h : IsMarkedHecke p P X T n) (φ : A →ₙₐ[k] B) :
    IsMarkedHecke p (fun j => φ (P j)) (fun c => φ (X c)) (fun c => φ (T c)) n where
  idem j hj := by rw [← map_mul, h.idem j hj]
  dot_idem j a hj ha := by rw [← map_mul, h.dot_idem j a hj ha, map_mul]
  cross_idem j a hj ha h1 h2 := by rw [← map_mul, h.cross_idem j a hj ha h1 h2, map_mul]
  cross_idem_lo a ha := by rw [← map_mul, h.cross_idem_lo a ha, map_mul]
  cross_idem_hi a ha := by rw [← map_mul, h.cross_idem_hi a ha, map_mul]
  dot_comm a b ha hb := by rw [← map_mul, h.dot_comm a b ha hb, map_mul]
  cross_comm a b hab hb := by rw [← map_mul, h.cross_comm a b hab hb, map_mul]
  cross_dot a b ha hb h1 h2 := by rw [← map_mul, h.cross_dot a b ha hb h1 h2, map_mul]
  cross_sq j a hj ha h1 h2 := by
    rw [← map_mul, ← map_mul, h.cross_sq j a hj ha h1 h2, map_zero]
  cross_sq_lo a ha := by
    rw [← map_mul, ← map_mul, h.cross_sq_lo a ha, nonUnital_map_evalTwo]
  cross_sq_hi a ha := by
    rw [← map_mul, ← map_mul, h.cross_sq_hi a ha, nonUnital_map_evalTwo]
  cross_dot_lo j a hj ha h1 h2 := by
    have e := congrArg φ (h.cross_dot_lo j a hj ha h1 h2)
    simp only [mul_add, mul_one, map_add, map_mul] at e ⊢
    exact e
  dot_cross_lo j a hj ha h1 h2 := by
    have e := congrArg φ (h.dot_cross_lo j a hj ha h1 h2)
    simp only [mul_add, mul_one, map_add, map_mul] at e ⊢
    exact e
  braid j a hj ha h1 := by
    simpa only [map_mul] using congrArg φ (h.braid j a hj ha h1)
  braid_mid a ha := by
    simpa only [map_add, map_mul, nonUnital_map_divDiff] using congrArg φ (h.braid_mid a ha)

/-- The linear marked relations pass through a map that respects sums, multiples and
products. -/
theorem IsLinearMarked.map {a b : k} (h : IsLinearMarked a b P X T n) (φ : A →ₙₐ[k] B) :
    IsLinearMarked a b (fun j => φ (P j)) (fun c => φ (X c)) (fun c => φ (T c)) n where
  toIsMarkedHecke := isMarkedHecke_map h.toIsMarkedHecke φ
  dot_slide j c hc hjc := by simpa only [map_mul] using congrArg φ (h.dot_slide j c hc hjc)
  dot_slide' j c hc hjc := by simpa only [map_mul] using congrArg φ (h.dot_slide' j c hc hjc)

end Map

noncomputable section

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k} [HasCoreRel α Q R] (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (a : X) (ur v : List (Letter I)) (s t : I) (N : ℕ)

/-- There are finitely many words with given letters. -/
local instance fintypeWordOf (ν : Multiset I) : Fintype (WordOf ν) :=
  haveI := Fintype.ofFinite (Seq ν)
  Fintype.ofEquiv _ seqEquivWord

/-- The action of the opposite of `R(N s + t)` on the window. -/
def markedWindow :
    (KLRAlgebra Q (markedLetters s t N))ᵐᵒᵖ →ₙₐ[k] Module.End k (UFam k α R a) :=
  windowOp hQ0 hQs a ur v

/-- The projection onto the word of the window with the marked strand at the place `j`. -/
def windowP (j : ℕ) : Module.End k (UFam k α R a) :=
  markedWindow hQ0 hQs a ur v s t N (markedP Q s t N j)

/-- The operator of the dot at the place `c` of the window. -/
def windowX (c : ℕ) : Module.End k (UFam k α R a) :=
  markedWindow hQ0 hQs a ur v s t N (markedX Q s t N c)

/-- The operator of the crossing of the places `c` and `c + 1` of the window. -/
def windowT (c : ℕ) : Module.End k (UFam k α R a) :=
  markedWindow hQ0 hQs a ur v s t N (markedT Q s t N c)

/-- For a linear double crossing the projections, dots and crossings of a window satisfy the
linear marked relations. -/
theorem isLinearMarked_window {s t : I} (hst : s ≠ t) {p q : k}
    (hQ : Q s t = MvPolynomial.C p * MvPolynomial.X 0 + MvPolynomial.C q * MvPolynomial.X 1) :
    IsLinearMarked p q (windowP (α := α) (R := R) hQ0 hQs a ur v s t N)
      (windowX hQ0 hQs a ur v s t N) (windowT hQ0 hQs a ur v s t N) (N + 1) :=
  (isLinearMarked_markedLetters N hst hQ (hQs s t)).map (markedWindow hQ0 hQs a ur v s t N)

/-- The value of a projection. -/
theorem windowP_eq {j : ℕ} (hj : j ≤ N) :
    (windowP hQ0 hQs a ur v s t N j : Module.End k (UFam k α R a)) =
      P a ur (upWord (markedWord s t N j) ++ v) :=
  windowOp_wordIdem hQ0 hQs a ur v (coe_markedWord s t N hj)

/-- The value of a dot after a projection, in terms of the strands before and after it. -/
theorem windowP_mul_windowX {j c : ℕ} (hj : j ≤ N) {x₁ x₂ : List I} {r : I}
    (e : x₁ ++ r :: x₂ = markedWord s t N j) (hc : x₁.length = c) :
    (windowP hQ0 hQs a ur v s t N j * windowX hQ0 hQs a ur v s t N c :
        Module.End k (UFam k α R a)) =
      Zdot a ((upWord x₁).reverse ++ ur) r (upWord x₂ ++ v) := by
  rw [windowP, windowX, ← map_mul]
  exact windowOp_idem_mul_dotAt hQ0 hQs a ur v (coe_markedWord s t N hj) e hc

/-- The value of a crossing after a projection, in terms of the strands before and after it. -/
theorem windowP_mul_windowT {j c : ℕ} (hj : j ≤ N) {x₁ x₂ : List I} {r r' : I}
    (e : x₁ ++ r :: r' :: x₂ = markedWord s t N j) (hc : x₁.length = c) :
    (windowP hQ0 hQs a ur v s t N j * windowT hQ0 hQs a ur v s t N c :
        Module.End k (UFam k α R a)) =
      Zcross a ((upWord x₁).reverse ++ ur) r r' (upWord x₂ ++ v) := by
  rw [windowP, windowT, ← map_mul]
  exact windowOp_idem_mul_crossAt hQ0 hQs a ur v (coe_markedWord s t N hj) e hc

end

end FoamCat
