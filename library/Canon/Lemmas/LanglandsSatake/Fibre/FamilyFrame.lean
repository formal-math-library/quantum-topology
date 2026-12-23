import Canon.Lemmas.LanglandsSatake.Fibre.Window
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Frames of families of lattices and their graphs

Let `F` and `K` be monic, `B` and `B'` matrices of polynomials with `B' B = K`.  For
`F = f ^ 2` and `K = h ^ 2` the matrix `B / h` is the frame of a lattice between `h` and `1 / h`,
and multiplication by it relates the window of `f` to that of `h f`: a vector of polynomials
`P` gives the classes of `P` modulo `F` and of `B P` modulo `K F`.  With a basis `M` of the
classes of `B P` modulo `K` this relation is the span of the rows of `[1 X; 0 Y]`, `X` being
multiplication by `B` and `Y` being `M` times `F`, and the rows of `[X; Y]` are independent
over any ring.  So the formulas of grafting apply to families of frames over any base.

## Main definitions

* `LanglandsSatake.frameGraph`: the relation of a frame.
* `LanglandsSatake.frameWindow`: the classes of the lattice of a frame.
* `LanglandsSatake.frameRows`: the rows `[1 X; 0 Y]`.

## Main results

* `LanglandsSatake.range_frameRows`: the rows span the relation.
* `LanglandsSatake.exists_frame_rightInverse`: `[X; Y]` has a right inverse.
* `LanglandsSatake.mem_frameGraph_mul_iff`: translation of the first window.
-/

noncomputable section

open Polynomial Matrix

namespace LanglandsSatake

variable {R : Type*} [CommRing R] {n m l p d : ℕ}

/-- Multiplication by a matrix of polynomials, linearly over the constants. -/
def polyMulVec (B : Matrix (Fin n) (Fin n) R[X]) : (Fin n → R[X]) →ₗ[R] (Fin n → R[X]) :=
  (mulVecLin B).restrictScalars R

theorem polyMulVec_apply (B : Matrix (Fin n) (Fin n) R[X]) (P : Fin n → R[X]) :
    polyMulVec B P = B *ᵥ P :=
  rfl

/-- A product with a vector of multiples is a vector of multiples. -/
theorem dvd_mulVec_of_dvd {G : R[X]} (B : Matrix (Fin n) (Fin n) R[X]) {v : Fin n → R[X]}
    (h : ∀ c, G ∣ v c) (b : Fin n) : G ∣ (B *ᵥ v) b :=
  show G ∣ ∑ c, B b c * v c from Finset.dvd_sum fun c _ => (h c).mul_left _

/-- The relation of a frame: the classes of `P` modulo `F` and of `B P` modulo `K F`. -/
def frameGraph (F K : R[X]) (m p : ℕ) (B : Matrix (Fin n) (Fin n) R[X]) :
    Submodule R (Fin n × Fin m ⊕ Fin n × Fin p → R) :=
  LinearMap.range ((LinearEquiv.sumArrowLequivProdArrow _ _ R R).symm.toLinearMap ∘ₗ
    (windowRemainder F n m).prod (windowRemainder (K * F) n p ∘ₗ polyMulVec B))

theorem mem_frameGraph_iff {F K : R[X]} {B : Matrix (Fin n) (Fin n) R[X]}
    {x : Fin n × Fin m ⊕ Fin n × Fin p → R} :
    x ∈ frameGraph F K m p B ↔ ∃ P, windowRemainder F n m P = x ∘ Sum.inl ∧
      windowRemainder (K * F) n p (B *ᵥ P) = x ∘ Sum.inr := by
  simp only [frameGraph, LinearMap.mem_range]
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨P, funext fun _ => rfl, funext fun _ => rfl⟩
  · rintro ⟨P, h1, h2⟩
    refine ⟨P, funext fun q => ?_⟩
    rcases q with q | q
    · exact congrFun h1 q
    · exact congrFun h2 q

/-- The classes modulo `K` of the lattice of a frame. -/
def frameWindow (K : R[X]) (l : ℕ) (B : Matrix (Fin n) (Fin n) R[X]) :
    Submodule R (Fin n × Fin l → R) :=
  LinearMap.range (windowRemainder K n l ∘ₗ polyMulVec B)

/-- The upper rows of a frame: multiplication by `B` from the window of `F` to that of `K F`. -/
def frameRowsTop (F K : R[X]) (m p : ℕ) (B : Matrix (Fin n) (Fin n) R[X]) :
    Matrix (Fin n × Fin m) (Fin n × Fin p) R :=
  windowMatrix (K * F) m p B

/-- The lower rows of a frame: `M` times `F`. -/
def frameRowsBottom (F K : R[X]) (l p : ℕ) (M : Matrix (Fin d) (Fin n × Fin l) R) :
    Matrix (Fin d) (Fin n × Fin p) R :=
  M * windowMatrix (K * F) l p (F • (1 : Matrix (Fin n) (Fin n) R[X]))

theorem vecMul_frameRowsBottom (F K : R[X]) (M : Matrix (Fin d) (Fin n × Fin l) R)
    (c : Fin d → R) :
    c ᵥ* frameRowsBottom F K l p M =
      windowRemainder (K * F) n p (F • windowLift n l (c ᵥ* M)) := by
  rw [frameRowsBottom, ← Matrix.vecMul_vecMul, vecMul_windowMatrix, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- The rows `[1 X; 0 Y]` of a frame. -/
def frameRows (F K : R[X]) (m p : ℕ) (B : Matrix (Fin n) (Fin n) R[X])
    (M : Matrix (Fin d) (Fin n × Fin l) R) :
    Matrix ((Fin n × Fin m) ⊕ Fin d) (Fin n × Fin m ⊕ Fin n × Fin p) R :=
  Matrix.fromBlocks 1 (frameRowsTop F K m p B) 0 (frameRowsBottom F K l p M)

theorem vecMul_frameRows (F K : R[X]) (B : Matrix (Fin n) (Fin n) R[X])
    (M : Matrix (Fin d) (Fin n × Fin l) R) (x : Fin n × Fin m → R) (c : Fin d → R) :
    Sum.elim x c ᵥ* frameRows F K m p B M =
      Sum.elim x (windowRemainder (K * F) n p
        (B *ᵥ windowLift n m x + F • windowLift n l (c ᵥ* M))) := by
  rw [frameRows, Matrix.vecMul_fromBlocks, map_add, ← vecMul_windowMatrix,
    ← vecMul_frameRowsBottom]
  simp [frameRowsTop]

variable {F K : R[X]} (hF : F.Monic) (hm : F.natDegree = m) (hK : K.Monic)
  (hl : K.natDegree = l) (hp : (K * F).natDegree = p)

/-- The quotient by a monic polynomial, as a linear map. -/
def divMonicLinear {G : R[X]} (hG : G.Monic) : R[X] →ₗ[R] R[X] where
  toFun q := q /ₘ G
  map_add' a b := by
    nontriviality R
    refine (div_modByMonic_unique (f := a + b) _ (a %ₘ G + b %ₘ G) hG ⟨?_, ?_⟩).1
    · rw [mul_add, add_add_add_comm, modByMonic_add_div, modByMonic_add_div]
    · exact (degree_add_le _ _).trans_lt
        (max_lt (degree_modByMonic_lt a hG) (degree_modByMonic_lt b hG))
  map_smul' c a := by
    nontriviality R
    refine (div_modByMonic_unique (f := c • a) _ (c • (a %ₘ G)) hG ⟨?_, ?_⟩).1
    · rw [RingHom.id_apply, mul_smul_comm, ← smul_add, modByMonic_add_div a G]
    · exact (degree_smul_le c _).trans_lt (degree_modByMonic_lt a hG)

theorem divMonicLinear_apply {G : R[X]} (hG : G.Monic) (q : R[X]) :
    divMonicLinear hG q = q /ₘ G :=
  rfl

include hF hm hK hl hp in
/-- Vectors with the same class modulo `F` differ by a multiple of `F`, so their products with
`B` differ, in the window of `K F`, by `F` times the lattice of the frame. -/
theorem exists_windowRemainder_eq_add (B : Matrix (Fin n) (Fin n) R[X]) (P : Fin n → R[X]) :
    ∃ lam : Fin n → R[X], P = windowLift n m (windowRemainder F n m P) + F • lam ∧
      windowRemainder (K * F) n p (B *ᵥ P) = windowRemainder (K * F) n p
        (B *ᵥ windowLift n m (windowRemainder F n m P) +
          F • windowLift n l (windowRemainder K n l (B *ᵥ lam))) := by
  have hG : (K * F).Monic := hK.mul hF
  refine ⟨fun b => P b /ₘ F, funext fun b => ?_, ?_⟩
  · simp [windowLift_windowRemainder hF hm, modByMonic_add_div]
  set lam : Fin n → R[X] := fun b => P b /ₘ F
  have hP : P = windowLift n m (windowRemainder F n m P) + F • lam := funext fun b => by
    simp [lam, windowLift_windowRemainder hF hm, modByMonic_add_div]
  nth_rw 1 [hP]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  refine windowRemainder_congr hG hp fun b => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_add_left_eq_sub, ← mul_sub]
  rw [windowLift_windowRemainder hK hl]
  dsimp only
  rw [modByMonic_eq_sub_mul_div, sub_sub_cancel, mul_comm K F]
  exact mul_dvd_mul_left F (dvd_mul_right K _)

include hF hm hK hl hp in
/-- **The rows span the relation of the frame.** -/
theorem range_frameRows {B : Matrix (Fin n) (Fin n) R[X]}
    {M : Matrix (Fin d) (Fin n × Fin l) R}
    (hM : LinearMap.range M.vecMulLinear = frameWindow K l B) :
    LinearMap.range (frameRows F K m p B M).vecMulLinear = frameGraph F K m p B := by
  have hG : (K * F).Monic := hK.mul hF
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨z, rfl⟩
    rw [Matrix.vecMulLinear_apply, ← Sum.elim_comp_inl_inr z, vecMul_frameRows,
      mem_frameGraph_iff]
    obtain ⟨lam, hlam⟩ := hM.le ⟨z ∘ Sum.inr, rfl⟩
    refine ⟨windowLift n m (z ∘ Sum.inl) + F • lam, ?_, ?_⟩
    · rw [Sum.elim_comp_inl]
      refine (windowRemainder_congr hF hm fun b => ?_).trans
        (windowRemainder_windowLift hF hm _)
      exact ⟨lam b, by simp⟩
    · rw [Sum.elim_comp_inr, Matrix.mulVec_add, Matrix.mulVec_smul]
      refine windowRemainder_congr hG hp fun b => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_add_left_eq_sub, ← mul_sub,
        mul_comm K F]
      refine mul_dvd_mul_left F ?_
      rw [← Matrix.vecMulLinear_apply, ← hlam, LinearMap.comp_apply, polyMulVec_apply,
        windowLift_windowRemainder hK hl]
      dsimp only
      rw [modByMonic_eq_sub_mul_div, sub_sub_cancel]
      exact dvd_mul_right K _
  · obtain ⟨P, h1, h2⟩ := mem_frameGraph_iff.1 hx
    obtain ⟨lam, -, h⟩ := exists_windowRemainder_eq_add hF hm hK hl hp B P
    obtain ⟨c, hc⟩ := hM.ge ⟨lam, rfl⟩
    refine ⟨Sum.elim (x ∘ Sum.inl) c, ?_⟩
    rw [Matrix.vecMulLinear_apply, vecMul_frameRows, ← Matrix.vecMulLinear_apply, hc,
      LinearMap.comp_apply, polyMulVec_apply, ← h1, ← h, h1, h2, Sum.elim_comp_inl_inr]

/-- A linear left inverse of a matrix gives a right inverse matrix. -/
theorem exists_mul_eq_one_of_leftInverse {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (A : Matrix ι κ R) (L : (κ → R) →ₗ[R] (ι → R))
    (h : ∀ x, L (x ᵥ* A) = x) : ∃ D : Matrix κ ι R, A * D = 1 := by
  refine ⟨Matrix.of fun q i => L (Pi.single q 1) i, ?_⟩
  refine Matrix.ext fun i j => ?_
  have h1 := congrFun (h (Pi.single i 1)) j
  rw [Matrix.single_one_vecMul, ← Finset.univ_sum_single (A.row i), map_sum, Finset.sum_apply] at h1
  rw [Matrix.mul_apply, Matrix.one_apply]
  convert h1 using 1
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [← smul_eq_mul]
    conv_rhs => rw [← mul_one (A.row i q), ← smul_eq_mul, Pi.single_smul, map_smul]
    rfl
  · simp [Pi.single_apply, eq_comm]

include hF hm hK hl hp in
/-- **The rows `[X; Y]` of a frame have a right inverse.** -/
theorem exists_frame_rightInverse {B B' : Matrix (Fin n) (Fin n) R[X]}
    (hB'B : B' * B = K • 1) {M : Matrix (Fin d) (Fin n × Fin l) R}
    (hM : LinearMap.range M.vecMulLinear = frameWindow K l B)
    {D : Matrix (Fin n × Fin l) (Fin d) R} (hD : M * D = 1) :
    ∃ D' : Matrix (Fin n × Fin p) ((Fin n × Fin m) ⊕ Fin d) R,
      Matrix.fromRows (frameRowsTop F K m p B) (frameRowsBottom F K l p M) * D' = 1 := by
  classical
  have hG : (K * F).Monic := hK.mul hF
  let dF : (Fin n → R[X]) →ₗ[R] (Fin n → R[X]) :=
    LinearMap.pi fun b => divMonicLinear hF ∘ₗ LinearMap.proj b
  let dK : (Fin n → R[X]) →ₗ[R] (Fin n → R[X]) :=
    LinearMap.pi fun b => divMonicLinear hK ∘ₗ LinearMap.proj b
  let top : (Fin n × Fin p → R) →ₗ[R] (Fin n × Fin m → R) :=
    windowRemainder F n m ∘ₗ dK ∘ₗ polyMulVec B' ∘ₗ windowLift n p
  let rest : (Fin n × Fin p → R) →ₗ[R] (Fin n → R[X]) :=
    windowLift n p - polyMulVec B ∘ₗ windowLift n m ∘ₗ top
  let L : (Fin n × Fin p → R) →ₗ[R] ((Fin n × Fin m) ⊕ Fin d → R) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ R R).symm.toLinearMap ∘ₗ
      top.prod (D.vecMulLinear ∘ₗ windowRemainder K n l ∘ₗ dF ∘ₗ rest)
  refine exists_mul_eq_one_of_leftInverse _ L fun z => ?_
  obtain ⟨x, c, rfl⟩ : ∃ x c, z = Sum.elim x c := ⟨_, _, (Sum.elim_comp_inl_inr z).symm⟩
  set q := windowLift n l (c ᵥ* M) with hq
  set v := B *ᵥ windowLift n m x + F • q with hv
  have hz : Sum.elim x c ᵥ* Matrix.fromRows (frameRowsTop F K m p B) (frameRowsBottom F K l p M) =
      windowRemainder (K * F) n p v := by
    rw [Matrix.sumElim_vecMul_fromRows, hv, map_add, ← vecMul_windowMatrix, hq,
      ← vecMul_frameRowsBottom]
    rfl
  rw [hz]
  set z' := windowLift n p (windowRemainder (K * F) n p v) with hz'
  have hzv : z' = v - (K * F) • fun b => v b /ₘ (K * F) := funext fun b => by
    rw [hz', windowLift_windowRemainder hG hp]
    simp [modByMonic_eq_sub_mul_div]
  set e := fun b => v b /ₘ (K * F)
  obtain ⟨lam, hlam⟩ := hM.le ⟨c, rfl⟩
  have hqlam : q = B *ᵥ lam - K • fun b => (B *ᵥ lam) b /ₘ K := funext fun b => by
    rw [hq, ← Matrix.vecMulLinear_apply, ← hlam, LinearMap.comp_apply, polyMulVec_apply,
      windowLift_windowRemainder hK hl]
    simp [modByMonic_eq_sub_mul_div]
  set mu := fun b => (B *ᵥ lam) b /ₘ K
  have hB'z : B' *ᵥ z' = K • (windowLift n m x + F • (lam - B' *ᵥ mu - B' *ᵥ e)) := by
    rw [hzv, hv, hqlam]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      smul_sub, smul_add, hB'B, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
    rw [mul_comm K F]
    abel
  have htop : top (windowRemainder (K * F) n p v) = x := by
    have h1 : dK (B' *ᵥ z') = windowLift n m x + F • (lam - B' *ᵥ mu - B' *ᵥ e) := funext fun b => by
      change B' *ᵥ z' |> fun w => w b /ₘ K = _
      simp only [hB'z, Pi.smul_apply, smul_eq_mul]
      rw [mul_divByMonic_cancel_left _ hK]
    change windowRemainder F n m (dK (B' *ᵥ z')) = x
    rw [h1]
    refine (windowRemainder_congr hF hm fun b => ?_).trans (windowRemainder_windowLift hF hm x)
    exact ⟨(lam - B' *ᵥ mu - B' *ᵥ e) b, by simp⟩
  have hrest : dF (rest (windowRemainder (K * F) n p v)) = q - K • e := funext fun b => by
    change (z' - B *ᵥ windowLift n m (top _)) b /ₘ F = _
    rw [htop, hzv, hv, show B *ᵥ windowLift n m x + F • q - (K * F) • e - B *ᵥ windowLift n m x =
      F • (q - K • e) by rw [smul_sub, smul_smul, mul_comm K F]; abel]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_divByMonic_cancel_left _ hF]
  funext i
  rcases i with i | i
  · exact congrFun htop i
  · change (windowRemainder K n l (dF (rest _)) ᵥ* D) i = c i
    have h2 : windowRemainder K n l (q - K • e) = c ᵥ* M := by
      refine (windowRemainder_congr hK hl fun b => ?_).trans (windowRemainder_windowLift hK hl _)
      exact ⟨-e b, by simp [hq]⟩
    rw [hrest, h2, Matrix.vecMul_vecMul, hD, Matrix.vecMul_one]

include hF hm hK hp in
/-- The relation of `B C`, for `C` invertible modulo `K`, is the relation of `B` after
multiplication by `C` on the window of `F`. -/
theorem mem_frameGraph_mul_iff (B : Matrix (Fin n) (Fin n) R[X])
    {C C' : Matrix (Fin n) (Fin n) R[X]}
    (hC : ∀ a b, K ∣ (C * C') a b - (1 : Matrix (Fin n) (Fin n) R[X]) a b)
    {x : Fin n × Fin m ⊕ Fin n × Fin p → R} :
    x ∈ frameGraph F K m p (B * C) ↔
      Sum.elim ((x ∘ Sum.inl) ᵥ* windowMatrix F m m C) (x ∘ Sum.inr) ∈ frameGraph F K m p B := by
  have hG : (K * F).Monic := hK.mul hF
  rw [mem_frameGraph_iff, mem_frameGraph_iff, Sum.elim_comp_inl, Sum.elim_comp_inr,
    vecMul_windowMatrix]
  constructor
  · rintro ⟨P, h1, h2⟩
    refine ⟨C *ᵥ P, ?_, by rw [Matrix.mulVec_mulVec]; exact h2⟩
    refine windowRemainder_congr hF hm fun b => ?_
    rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
    refine dvd_mulVec_of_dvd C (fun c => ?_) b
    rw [← h1, Pi.sub_apply, windowLift_windowRemainder hF hm]
    dsimp only
    rw [modByMonic_eq_sub_mul_div, sub_sub_cancel]
    exact dvd_mul_right F _
  · rintro ⟨Q, h1, h2⟩
    set y := windowLift n m (x ∘ Sum.inl)
    have hdvd : ∀ b, F ∣ (Q - C *ᵥ y) b := fun b => by
      have h3 : windowRemainder F n m (Q - C *ᵥ y) = 0 := by rw [map_sub, h1, sub_self]
      exact (windowRemainder_eq_zero_iff hF hm _).1 h3 b
    choose nu hnu using hdvd
    refine ⟨y + F • (C' *ᵥ nu), ?_, ?_⟩
    · refine (windowRemainder_congr hF hm fun b => ?_).trans (windowRemainder_windowLift hF hm _)
      exact ⟨(C' *ᵥ nu) b, by simp [y]⟩
    · rw [← h2]
      refine windowRemainder_congr hG hp fun b => ?_
      have hQ : Q = C *ᵥ y + F • nu := funext fun b => by
        have := hnu b
        simp only [Pi.sub_apply] at this
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← this, add_sub_cancel]
      rw [hQ, ← Matrix.mulVec_mulVec, Matrix.mulVec_add C, Matrix.mulVec_smul C,
        Matrix.mulVec_mulVec _ C C', ← Pi.sub_apply, ← Matrix.mulVec_sub,
        add_sub_add_left_eq_sub, ← smul_sub, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        mul_comm K F]
      refine mul_dvd_mul_left F ?_
      refine dvd_mulVec_of_dvd B (fun c => ?_) b
      rw [show (C * C') *ᵥ nu - nu = (C * C' - 1) *ᵥ nu by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]]
      change K ∣ ∑ e, (C * C' - 1) c e * nu e
      exact Finset.dvd_sum fun e _ => Dvd.dvd.mul_right (hC c e) _

end LanglandsSatake

end
