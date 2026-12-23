import Canon.Lemmas.FreeFermion.Phases
import Canon.Lemmas.FreeFermion.Norm
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The spectral localizer of a Laurent polynomial family of Hamiltonians

A band of Fourier coefficients `a` of a family on `X × S¹` gives, for weights on a window of
sites and a position profile, the block operator `[[A, D], [D, -A]]`. It is symmetric for the data
with one generator more, and invertible under explicit smallness conditions.
-/

namespace FreeFermion

open Matrix Finset
open scoped Kronecker

variable {G : Symm} {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)}
  {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- The window of sites `-M, …, M`. -/
abbrev Site (M : ℕ) : Type := ↥(Finset.Icc (-(M : ℤ)) M)

/-- A site as an integer. -/
abbrev Site.pos {M : ℕ} (i : Site M) : ℤ := (i : ℤ)

/-- A sign acts on the sites by reflection. -/
def siteAct {M : ℕ} (r : ℤˣ) (i : Site M) : Site M :=
  ⟨(r : ℤ) * i, by
    have := Finset.mem_Icc.1 i.2
    rcases Int.units_eq_one_or r with rfl | rfl <;> simp <;> omega⟩

/-- The position of a reflected site. -/
@[simp] lemma siteAct_pos {M : ℕ} (r : ℤˣ) (i : Site M) : (siteAct r i).pos = (r : ℤ) * i.pos := rfl

/-- Reflections are involutions. -/
@[simp] lemma siteAct_siteAct {M : ℕ} (r : ℤˣ) (i : Site M) : siteAct r (siteAct r i) = i := by
  refine Subtype.ext ?_
  show (r : ℤ) * ((r : ℤ) * i.pos) = i.pos
  rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

/-- The matrix of a reflection of the sites. -/
def siteMat (M : ℕ) (r : ℤˣ) : Matrix (Site M) (Site M) ℂ :=
  Matrix.of fun i l => if l = siteAct r i then 1 else 0

/-- Reflection matrices compose. -/
lemma siteMat_mul (M : ℕ) (r s : ℤˣ) : siteMat M r * siteMat M s = siteMat M (s * r) := by
  ext i l
  rw [mul_apply]
  simp only [siteMat, of_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  refine if_congr ?_ rfl rfl
  rw [show siteAct (s * r) i = siteAct s (siteAct r i) from Subtype.ext (by
    show ((s * r : ℤˣ) : ℤ) * i.pos = (s : ℤ) * ((r : ℤ) * i.pos)
    rw [Units.val_mul, mul_assoc])]

/-- The identity reflection. -/
lemma siteMat_one (M : ℕ) : siteMat M 1 = 1 := by
  ext i l
  have : siteAct 1 i = i := Subtype.ext (by show (((1 : ℤˣ) : ℤ)) * i.pos = i.pos; simp)
  simp [siteMat, one_apply, this, eq_comm]

/-- Reflection matrices are symmetric. -/
lemma siteMat_conjTranspose (M : ℕ) (r : ℤˣ) : (siteMat M r)ᴴ = siteMat M r := by
  ext i l
  have : i = siteAct r l ↔ l = siteAct r i :=
    ⟨fun h => by rw [h, siteAct_siteAct], fun h => by rw [h, siteAct_siteAct]⟩
  simp [siteMat, this, apply_ite]

/-- Reflection matrices are real. -/
lemma cj_siteMat (M : ℕ) (r : ℤˣ) (b : Bool) : cj b (siteMat M r) = siteMat M r := by
  cases b
  · rfl
  · ext i l; simp [cj, siteMat, apply_ite]

/-- Conjugation respects Kronecker products. -/
lemma cj_kronecker {l m p q : Type*} (b : Bool) (A : Matrix l m ℂ) (B : Matrix p q ℂ) :
    cj b (A ⊗ₖ B) = cj b A ⊗ₖ cj b B := by
  cases b
  · rfl
  · ext i j; simp [cj]

/-- The sign by which a generator reflects the sites. -/
def Symm.refl (G : Symm) (e : G.ι → ℤˣ) (i : G.ι) : ℤˣ := e i * G.phi i

/-- A representation on the sites. -/
def Rep.onSites (R : Rep G n) (e : G.ι → ℤˣ) (M : ℕ) : Rep G (n × Site M) where
  U i := R.U i ⊗ₖ siteMat M (G.refl e i)
  unitary i := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, R.unitary, siteMat_conjTranspose,
      siteMat_mul, Int.units_mul_self, siteMat_one, one_kronecker_one]
  sq_mul i := by
    rw [cj_kronecker, cj_siteMat, ← mul_kronecker_mul, R.sq_mul, siteMat_mul, Int.units_mul_self,
      siteMat_one, smul_kronecker, one_kronecker_one]
  comm i j := by
    rw [cj_kronecker, cj_kronecker, cj_siteMat, cj_siteMat, ← mul_kronecker_mul,
      ← mul_kronecker_mul, R.comm, siteMat_mul, siteMat_mul, smul_kronecker, mul_comm]

/-- Multiplying by a represented generator on the left. -/
lemma kronecker_siteMat_mul {M : ℕ} (A : Matrix n n ℂ) (r : ℤˣ)
    (B : Matrix (n × Site M) (n × Site M) ℂ) (a : n) (i : Site M) (q : n × Site M) :
    ((A ⊗ₖ siteMat M r) * B) (a, i) q = ∑ b, A a b * B (b, siteAct r i) q := by
  simp [mul_apply, Fintype.sum_prod_type, siteMat, ite_mul, mul_ite]

/-- Multiplying by a represented generator on the right. -/
lemma mul_kronecker_siteMat {M : ℕ} (A : Matrix n n ℂ) (r : ℤˣ)
    (B : Matrix (n × Site M) (n × Site M) ℂ) (p : n × Site M) (c : n) (l : Site M) :
    (B * (A ⊗ₖ siteMat M r)) p (c, l) = ∑ b, B p (b, siteAct r l) * A b c := by
  have : ∀ j : Site M, l = siteAct r j ↔ j = siteAct r l := fun j =>
    ⟨fun h => by rw [h, siteAct_siteAct], fun h => by rw [h, siteAct_siteAct]⟩
  simp [mul_apply, Fintype.sum_prod_type, siteMat, mul_ite, this]

/-- A representation doubled into one of the data with a generator more, which acts by the second
Pauli matrix. -/
noncomputable def Rep.double (S : Rep G k) (e : G.ι → ℤˣ) : Rep (G.ext e) (k ⊕ k) where
  U i := i.elim (fromBlocks 0 (-Complex.I • 1) (Complex.I • 1) 0)
    fun i => fromBlocks (S.U i) 0 0 (sgn (G.c i * G.refl e i) • S.U i)
  unitary i := by
    cases i with
    | none => simp [fromBlocks_conjTranspose, fromBlocks_multiply, smul_smul, ← fromBlocks_one]
    | some i =>
      rcases Int.units_eq_one_or (G.c i * G.refl e i) with h | h <;>
        simp [fromBlocks_conjTranspose, fromBlocks_multiply, S.unitary, h, ← fromBlocks_one]
  sq_mul i := by
    cases i with
    | none => simp [fromBlocks_multiply, smul_smul, ← fromBlocks_one, fromBlocks_smul]
    | some i =>
      rcases Int.units_eq_one_or (G.c i * G.refl e i) with h | h <;>
        simp [cj_fromBlocks, fromBlocks_multiply, S.sq_mul, cj_neg, h, ← fromBlocks_one,
          fromBlocks_smul]
  comm i j := by
    cases i with
    | none =>
      cases j with
      | none => simp
      | some j =>
        simp only [Symm.ext_anti, Symm.ext_rel, Option.elim]
        simp [cj_fromBlocks, fromBlocks_multiply, fromBlocks_smul, cj_smul, cj_neg, Symm.refl, Symm.phi]
        cases G.anti j <;>
          rcases Int.units_eq_one_or (G.c j) with h | h <;>
          rcases Int.units_eq_one_or (e j) with h' | h' <;> simp [h, h']
    | some i =>
      cases j with
      | none =>
        simp only [Symm.ext_anti, Symm.ext_rel, Option.elim]
        simp [cj_fromBlocks, fromBlocks_multiply, fromBlocks_smul, cj_smul, cj_neg, Symm.refl, Symm.phi]
        cases G.anti i <;>
          rcases Int.units_eq_one_or (G.c i) with h | h <;>
          rcases Int.units_eq_one_or (e i) with h' | h' <;> simp [h, h']
      | some j =>
        simp [cj_fromBlocks, fromBlocks_multiply, fromBlocks_smul, smul_smul, S.comm i j, mul_comm,
          mul_left_comm, mul_assoc]

/-- The action for the data with one generator more, which fixes every point. -/
def extAct (e : G.ι → ℤˣ) (τ : G.ι → C(X, X)) : (G.ext e).ι → C(X, X) :=
  fun i => i.elim (ContinuousMap.id X) τ

/-- The action for the data with one generator more commutes with forming cylinders. -/
lemma extAct_cylinderAct (e : G.ι → ℤˣ) (τ : G.ι → C(X, X)) :
    extAct e (cylinderAct τ) = cylinderAct (extAct e τ) := by
  funext i; cases i <;> ext p <;> rfl

/-- The block operator of a symmetric family and an odd profile is a Hamiltonian for the data with
one generator more. -/
lemma isHam_double {S : Rep G k} {e : G.ι → ℤˣ} {A D : X → Matrix k k ℂ}
    (hc : Continuous A) (hDc : Continuous D) (hA : ∀ x, (A x).IsHermitian)
    (hD : ∀ x, (D x).IsHermitian)
    (hu : ∀ x, IsUnit (fromBlocks (A x) (D x) (D x) (-A x)))
    (heq : ∀ i x, EquivAt S i (A x) (A (τ i x)))
    (hDeq : ∀ i x, S.U i * cj (G.anti i) (D x) = sgn (G.refl e i) • (D (τ i x) * S.U i)) :
    IsHam (S.double e) (extAct e τ) fun x => fromBlocks (A x) (D x) (D x) (-A x) where
  continuous := hc.matrix_fromBlocks hDc hDc hc.neg
  herm x := (hA x).fromBlocks (hD x) (hA x).neg
  unit := hu
  equiv i x := by
    cases i with
    | none =>
      simp [EquivAt, Rep.double, extAct, fromBlocks_multiply, fromBlocks_neg]
    | some i =>
      have h := heq i x
      simp only [EquivAt] at h
      simp only [EquivAt, Rep.double, extAct, Option.elim, Symm.ext_anti, Symm.ext_c,
        cj_fromBlocks, fromBlocks_multiply, fromBlocks_smul, cj_neg, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, h, hDeq i x, Matrix.zero_mul,
        Matrix.mul_zero, add_zero, zero_add, smul_smul, sgn_mul]
      rcases Int.units_eq_one_or (G.c i) with hc | hc <;>
        rcases Int.units_eq_one_or (G.refl e i) with hr | hr <;> simp [hc, hr]

/-- Fourier coefficients of a symmetric family: continuous, supported in `[-N, N]`, Hermitian as a
whole, and equivariant. -/
structure IsCoef (R : Rep G n) (τ : G.ι → C(X, X)) (e : G.ι → ℤˣ) (N : ℕ)
    (a : ℤ → X → Matrix n n ℂ) : Prop where
  /-- Continuity. -/
  continuous : ∀ d, Continuous (a d)
  /-- The band. -/
  band : ∀ d x, (N : ℤ) < |d| → a d x = 0
  /-- Hermitian symmetry. -/
  herm : ∀ d x, a (-d) x = (a d x)ᴴ
  /-- Equivariance. -/
  equiv : ∀ i d x, EquivAt R i (a d x) (a ((G.refl e i : ℤ) * d) (τ i x))

/-- Weights between sites: symmetric and invariant under reflection. -/
structure IsWeight {M : ℕ} (w : Site M → Site M → ℝ) : Prop where
  /-- Symmetry. -/
  symm : ∀ i l, w i l = w l i
  /-- Reflection invariance. -/
  refl : ∀ r i l, w (siteAct r i) (siteAct r l) = w i l

/-- The weighted compression of the convolution by the coefficients. -/
def locMat {M : ℕ} (a : ℤ → X → Matrix n n ℂ) (w : Site M → Site M → ℝ) (x : X) :
    Matrix (n × Site M) (n × Site M) ℂ :=
  Matrix.of fun p q => (w p.2 q.2 : ℂ) * a (p.2.pos - q.2.pos) x p.1 q.1

/-- The position operator of a profile. -/
def posMat (n : Type) [DecidableEq n] {M : ℕ} (δ : Site M → ℝ) :
    Matrix (n × Site M) (n × Site M) ℂ :=
  diagonal fun p => (δ p.2 : ℂ)

/-- The position operator is Hermitian. -/
lemma isHermitian_posMat {M : ℕ} (δ : Site M → ℝ) : (posMat n δ).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (funext fun _ => Complex.conj_ofReal _)

/-- The compression is Hermitian. -/
lemma IsCoef.isHermitian_locMat {R : Rep G n} {e : G.ι → ℤˣ} {N M : ℕ}
    {a : ℤ → X → Matrix n n ℂ} (ha : IsCoef R τ e N a) {w : Site M → Site M → ℝ}
    (hw : IsWeight w) (x : X) : (locMat a w x).IsHermitian := by
  ext p q
  simp only [locMat, conjTranspose_apply, of_apply, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  rw [hw.symm q.2 p.2, ← neg_sub q.2.pos p.2.pos, ha.herm]
  rfl

/-- The compression is equivariant. -/
lemma IsCoef.equivAt_locMat {R : Rep G n} {e : G.ι → ℤˣ} {N M : ℕ}
    {a : ℤ → X → Matrix n n ℂ} (ha : IsCoef R τ e N a) {w : Site M → Site M → ℝ}
    (hw : IsWeight w) (i : G.ι) (x : X) :
    EquivAt (R.onSites e M) i (locMat a w x) (locMat a w (τ i x)) := by
  ext ⟨s, p⟩ ⟨t, q⟩
  set r := G.refl e i
  have hcj : ∀ b l, cj (G.anti i) (locMat a w x) (b, l) (t, q) =
      (w l q : ℂ) * cj (G.anti i) (a (l.pos - q.pos) x) b t := fun b l => by
    cases G.anti i <;> simp [cj, locMat]
  simp only [Rep.onSites, Matrix.smul_apply]
  rw [kronecker_siteMat_mul, mul_kronecker_siteMat]
  have hw' : w (siteAct r p) q = w p (siteAct r q) := by
    conv_lhs => rw [← siteAct_siteAct r q, hw.refl]
  have hd : ((r : ℤ)) * ((siteAct r p).pos - q.pos) = p.pos - (siteAct r q).pos := by
    rw [siteAct_pos, siteAct_pos, mul_sub, ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_mul]
  have h := congrFun (congrFun (ha.equiv i ((siteAct r p).pos - q.pos) x) s) t
  rw [hd] at h
  simp only [mul_apply, Matrix.smul_apply, smul_eq_mul, mul_sum] at h
  rw [show G.refl e i = r from rfl]
  simp only [hcj, hw']
  simp only [locMat, of_apply, smul_eq_mul, mul_sum]
  calc ∑ b, R.U i s b * ((w p (siteAct r q) : ℂ) *
          cj (G.anti i) (a ((siteAct r p).pos - q.pos) x) b t)
      = (w p (siteAct r q) : ℂ) *
          ∑ b, R.U i s b * cj (G.anti i) (a ((siteAct r p).pos - q.pos) x) b t := by
        rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
    _ = _ := by rw [h, mul_sum]; exact sum_congr rfl fun b _ => by ring

/-- An odd profile intertwines the reflections up to their sign. -/
lemma posMat_equiv {M : ℕ} (R : Rep G n) (e : G.ι → ℤˣ) {δ : Site M → ℝ}
    (hδ : ∀ r i, δ (siteAct r i) = (r : ℤ) * δ i) (i : G.ι) :
    (R.onSites e M).U i * cj (G.anti i) (posMat n δ) =
      sgn (G.refl e i) • (posMat n δ * (R.onSites e M).U i) := by
  have hcj : cj (G.anti i) (posMat n δ) = posMat n δ := by
    cases G.anti i
    · rfl
    · ext p q; rcases eq_or_ne p q with rfl | h <;> simp [cj, posMat, *]
  ext ⟨s, p⟩ ⟨t, q⟩
  rw [hcj, Matrix.smul_apply]
  simp only [posMat, mul_diagonal, diagonal_mul, Rep.onSites, kroneckerMap_apply, siteMat, of_apply,
    smul_eq_mul]
  by_cases h : q = siteAct (G.refl e i) p
  · rw [if_pos h, h, hδ]; push_cast [sgn]; ring
  · simp [h]

end FreeFermion
