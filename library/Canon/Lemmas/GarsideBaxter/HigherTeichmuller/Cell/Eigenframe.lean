/-
The eigenframe of a triangular class and the twist of two glued monodromies.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.Monodromy
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.LimitFlag
import Canon.FockGoncharov.HigherTeichmuller.Hitchin

/-!
# The eigenframe of a triangular class and the twist

An upper triangular matrix with distinct diagonal entries has one unitriangular matrix of
eigenvectors, given by a recursion along the superdiagonals and so continuous in the matrix.  In
the frames of eigenvectors of two monodromies the crossing matrices are the elements that carry
the first monodromy to the inverse of the second and exchange the attracting and repelling flags.

## Main definitions and statements

* `GarsideBaxter.HigherTeichmuller.eigenClass`: the eigenvectors of a class, from
  `GarsideBaxter.DonaldsonThomas.eigenMatrix`.
* `GarsideBaxter.HigherTeichmuller.eigenFrame`: a frame in which a monodromy is diagonal.
* `GarsideBaxter.HigherTeichmuller.continuous_twistClass`, `continuousAt_antiRatio`: continuity.
* `GarsideBaxter.HigherTeichmuller.twistClass`: the gluing element of a twist, with
  `GarsideBaxter.HigherTeichmuller.twistClass_conj` and
  `GarsideBaxter.HigherTeichmuller.antiRatio_twistClass`.
-/

open Matrix FockGoncharov GarsideBaxter.DonaldsonThomas
open scoped MatrixGroups Topology

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {K : Type*} [Field K] {m : ℕ}

/-! ### The eigenvectors of a triangular matrix -/

/-- The matrix of eigenvectors is upper triangular. -/
theorem isUpperTriangular_eigenMatrix (B : Matrix (Fin m) (Fin m) K) :
    (eigenMatrix B).IsUpperTriangular := fun _ _ h => eigenMatrix_of_lt B h

/-- The matrix of eigenvectors has determinant one. -/
theorem det_eigenMatrix (B : Matrix (Fin m) (Fin m) K) : (eigenMatrix B).det = 1 := by
  rw [det_of_isUpperTriangular (isUpperTriangular_eigenMatrix B)]
  exact Finset.prod_eq_one fun i _ => eigenMatrix_self B i

/-- Induction from the diagonal to the corner of the upper triangle. -/
theorem upper_induction {P : Fin m → Fin m → Prop}
    (h : ∀ i j : Fin m, (∀ k : Fin m, i < k → k ≤ j → P k j) → P i j) (i j : Fin m) : P i j := by
  suffices ∀ n, ∀ i j : Fin m, (j : ℕ) - i = n → P i j from this _ i j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i j hij
    refine h i j fun k hk hkj => ih ((j : ℕ) - k) ?_ k j rfl
    rw [Fin.lt_def] at hk
    rw [Fin.le_def] at hkj
    omega

/-- The eigenvectors do not see scalar factors. -/
theorem eigenMatrix_smul {c : K} (hc : c ≠ 0) (B : Matrix (Fin m) (Fin m) K) :
    eigenMatrix (c • B) = eigenMatrix B := by
  ext i j
  induction i, j using upper_induction with
  | h i j ih =>
    rcases lt_trichotomy i j with h | rfl | h
    · rw [eigenMatrix_apply, eigenMatrix_apply, if_neg h.ne, if_neg h.ne]
      simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sub]
      rw [Finset.sum_congr rfl fun k hk => by
        rw [ih k (Finset.mem_Ioc.1 hk).1 (Finset.mem_Ioc.1 hk).2, mul_assoc], ← Finset.mul_sum,
        mul_div_mul_left _ _ hc]
    · simp only [eigenMatrix_self]
    · rw [eigenMatrix_of_lt _ h, eigenMatrix_of_lt _ h]

/-- The unitriangular matrix of eigenvectors as an invertible matrix. -/
def eigenGL (B : Matrix (Fin m) (Fin m) K) : GL (Fin m) K :=
  GeneralLinearGroup.mkOfDetNeZero (eigenMatrix B) (by rw [det_eigenMatrix]; exact one_ne_zero)

/-- The matrix of `eigenGL`. -/
theorem val_eigenGL (B : Matrix (Fin m) (Fin m) K) :
    (eigenGL B : Matrix (Fin m) (Fin m) K) = eigenMatrix B :=
  rfl

/-- `eigenGL` is triangular. -/
theorem eigenGL_mem_borelUpper (B : Matrix (Fin m) (Fin m) K) :
    eigenGL B ∈ HigherTeichmuller.borelUpper m K :=
  isUpperTriangular_eigenMatrix B

/-! ### The eigenvectors of a class -/

/-- The class of the eigenvectors of a representative; it does not depend on the representative. -/
def eigenClass (A : PGL(m, K)) : PGL(m, K) :=
  ProjGenLinGroup.mk
    (eigenGL (Function.surjInv ProjGenLinGroup.mk_surjective A : GL (Fin m) K))

/-- The eigenvectors of a class are those of any representative. -/
theorem eigenClass_mk (B : GL (Fin m) K) :
    eigenClass (ProjGenLinGroup.mk B) =
      ProjGenLinGroup.mk (eigenGL (B : Matrix (Fin m) (Fin m) K)) := by
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.1
    (Function.surjInv_eq ProjGenLinGroup.mk_surjective (ProjGenLinGroup.mk B))
  rw [eigenClass]
  set B' := Function.surjInv ProjGenLinGroup.mk_surjective (ProjGenLinGroup.mk B)
  have e : (B : Matrix (Fin m) (Fin m) K) = (u : K) • (B' : Matrix (Fin m) (Fin m) K) := by
    rw [← hu, Units.val_mul, smul_eq_mul_diagonal]
    rfl
  refine congrArg _ (Units.ext ?_)
  rw [val_eigenGL, val_eigenGL, e, eigenMatrix_smul u.ne_zero]

/-- The eigenvectors fix the standard flag. -/
theorem eigenClass_smul_first (A : PGL(m, K)) :
    eigenClass A • ((1 : GL (Fin m) K) : Flag K m) = ((1 : GL (Fin m) K) : Flag K m) := by
  obtain ⟨B, rfl⟩ := ProjGenLinGroup.mk_surjective A
  rw [eigenClass_mk]
  change ((eigenGL (B : Matrix (Fin m) (Fin m) K) * 1 : GL (Fin m) K) : Flag K m) = _
  rw [QuotientGroup.eq, mul_one, mul_one]
  exact inv_mem (eigenGL_mem_borelUpper _)

/-- **A triangular class is diagonal in its eigenvectors.** -/
theorem exists_eigenClass_conj {A : PGL(m, K)} {d : Fin m → K} (h : IsTriangularClass A d)
    (hd : Function.Injective d) :
    ∃ D : GL (Fin m) K, (D : Matrix (Fin m) (Fin m) K) = diagonal d ∧
      (eigenClass A)⁻¹ * A * eigenClass A = ProjGenLinGroup.mk D := by
  obtain ⟨B, hB, rfl, hBd⟩ := h
  have hd' : (fun i => (B : Matrix (Fin m) (Fin m) K) i i) = d := funext hBd
  refine ⟨(eigenGL (B : Matrix (Fin m) (Fin m) K))⁻¹ * B *
    eigenGL (B : Matrix (Fin m) (Fin m) K), ?_, ?_⟩
  · rw [mul_assoc, Units.val_mul, Units.val_mul, val_eigenGL (B : Matrix (Fin m) (Fin m) K),
      mul_eigenMatrix hB (fun i j hij e => hij.ne (hd (by rw [← hd']; exact e))),
      ← Matrix.mul_assoc, ← val_eigenGL (B : Matrix (Fin m) (Fin m) K), ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.one_mul, hd']
  · rw [eigenClass_mk, map_mul, map_mul, map_inv]

/-! ### The frames and the twist -/

/-- The frame in which a monodromy is diagonal, from a frame in which it is triangular. -/
def eigenFrame (P X : PGL(m, K)) : PGL(m, K) :=
  (eigenClass (P * X * P⁻¹))⁻¹ * P

/-- The eigenframe sends the flag at which the monodromy is triangular to the standard one. -/
theorem eigenFrame_smul {P : PGL(m, K)} (X : PGL(m, K)) {F : Flag K m}
    (hP : P • F = ((1 : GL (Fin m) K) : Flag K m)) :
    eigenFrame P X • F = ((1 : GL (Fin m) K) : Flag K m) := by
  rw [eigenFrame, mul_smul, hP, inv_smul_eq_iff, eigenClass_smul_first]

/-- The monodromy is diagonal in its eigenframe. -/
theorem exists_eigenFrame_conj {P X : PGL(m, K)} {d : Fin m → K}
    (h : IsTriangularClass (P * X * P⁻¹) d) (hd : Function.Injective d) :
    ∃ D : GL (Fin m) K, (D : Matrix (Fin m) (Fin m) K) = diagonal d ∧
      eigenFrame P X * X * (eigenFrame P X)⁻¹ = ProjGenLinGroup.mk D := by
  obtain ⟨D, hD, e⟩ := exists_eigenClass_conj h hd
  refine ⟨D, hD, ?_⟩
  rw [← e, eigenFrame]
  group

/-- A crossing carries a diagonal class to the diagonal class of the inverse reversed diagonal. -/
theorem crossClass_conj_inv {D D' : GL (Fin m) K} {d d' : Fin m → K}
    (hD : (D : Matrix (Fin m) (Fin m) K) = diagonal d)
    (hD' : (D' : Matrix (Fin m) (Fin m) K) = diagonal d') {c : K}
    (hdd : ∀ i, d' i * d i.rev = c) (hm : 0 < m) {x : ℕ → K}
    (hx : ∀ a, 0 < a → a < m → x a ≠ 0) :
    (crossClass x : PGL(m, K)) * (ProjGenLinGroup.mk D)⁻¹ * (crossClass x)⁻¹ =
      ProjGenLinGroup.mk D' := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, crossClass,
    dif_pos (det_crossMatrix_ne_zero hx), ← map_mul, ← map_mul]
  refine (frameMatrix_eq_smul (κ := c) ?_ hm).symm
  rw [Units.val_mul, Units.val_mul, hD, hD', GeneralLinearGroup.val_mkOfDetNeZero]
  ext i j
  rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  simp only [crossMatrix, Matrix.of_apply]
  split_ifs with hij
  · rw [hij, ← hdd i]
    ring
  · simp

/-- The element that glues two monodromies `X`, `X'`, triangular in the frames `P`, `P'`, with
the twist `s`. -/
def twistClass (P X P' X' : PGL(m, K)) (s : ℕ → K) : PGL(m, K) :=
  (eigenFrame P' X')⁻¹ * crossClass s * eigenFrame P X

/-- **The twist conjugates the first monodromy to the inverse of the second.** -/
theorem twistClass_conj {P X P' X' : PGL(m, K)} {d d' : Fin m → K}
    (h : IsTriangularClass (P * X * P⁻¹) d) (hd : Function.Injective d)
    (h' : IsTriangularClass (P' * X' * P'⁻¹) d') (hd' : Function.Injective d') {c : K}
    (hdd : ∀ i, d' i * d i.rev = c) (hm : 0 < m) {s : ℕ → K}
    (hs : ∀ a, 0 < a → a < m → s a ≠ 0) :
    twistClass P X P' X' s * X⁻¹ * (twistClass P X P' X' s)⁻¹ = X' := by
  obtain ⟨D, hD, e⟩ := exists_eigenFrame_conj h hd
  obtain ⟨D', hD', e'⟩ := exists_eigenFrame_conj h' hd'
  have key := crossClass_conj_inv hD hD' hdd hm hs
  rw [← e, ← e'] at key
  rw [twistClass]
  calc _ = (eigenFrame P' X')⁻¹ * ((crossClass s : PGL(m, K)) *
        (eigenFrame P X * X * (eigenFrame P X)⁻¹)⁻¹ * (crossClass s)⁻¹) * eigenFrame P' X' := by
        group
    _ = X' := by
        rw [key]
        group

/-- The constant of two diagonals with reversed consecutive ratios. -/
theorem exists_mul_rev_eq {d d' : Fin m → K}
    (h : ∀ i j : Fin m, (j : ℕ) = i + 1 → d' i * d i.rev = d' j * d j.rev) :
    ∃ c, ∀ i, d' i * d i.rev = c := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, fun i => i.elim0⟩
  refine ⟨d' ⟨0, hm⟩ * d (⟨0, hm⟩ : Fin m).rev, fun i => ?_⟩
  obtain ⟨n, hn⟩ := i
  induction n with
  | zero => rfl
  | succ n ih => rw [← h ⟨n, by omega⟩ ⟨n + 1, hn⟩ rfl, ih]

/-! ### Reading the twist -/

/-- The ratio of two neighbouring antidiagonal entries of a class, read as an edge function. -/
def antiRatio (A : PGL(m, K)) (a : ℕ) : K :=
  if h : 0 < a ∧ a < m then
    let B : Matrix (Fin m) (Fin m) K :=
      (Function.surjInv ProjGenLinGroup.mk_surjective A : GL (Fin m) K);
    -(B (Fin.rev ⟨a, h.2⟩) ⟨a, h.2⟩ / B (Fin.rev ⟨a - 1, by omega⟩) ⟨a - 1, by omega⟩)
  else 1

/-- The ratio is read on any representative. -/
theorem antiRatio_mk (B : GL (Fin m) K) {a : ℕ} (ha : 0 < a) (ham : a < m) :
    antiRatio (ProjGenLinGroup.mk B) a =
      -((B : Matrix (Fin m) (Fin m) K) (Fin.rev ⟨a, ham⟩) ⟨a, ham⟩ /
        (B : Matrix (Fin m) (Fin m) K) (Fin.rev ⟨a - 1, by omega⟩) ⟨a - 1, by omega⟩) := by
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.1
    (Function.surjInv_eq ProjGenLinGroup.mk_surjective (ProjGenLinGroup.mk B))
  rw [antiRatio, dif_pos ⟨ha, ham⟩]
  set B' := Function.surjInv ProjGenLinGroup.mk_surjective (ProjGenLinGroup.mk B)
  have e : (B : Matrix (Fin m) (Fin m) K) = (u : K) • (B' : Matrix (Fin m) (Fin m) K) := by
    rw [← hu, Units.val_mul, smul_eq_mul_diagonal]
    rfl
  rw [e, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ u.ne_zero]

/-- The crossing gives back its edge functions. -/
theorem antiRatio_crossClass {x : ℕ → K} (hx : ∀ a, 0 < a → a < m → x a ≠ 0) {a : ℕ} (ha : 0 < a)
    (ham : a < m) : antiRatio (crossClass x : PGL(m, K)) a = x a := by
  rw [crossClass, dif_pos (det_crossMatrix_ne_zero hx), antiRatio_mk _ ha ham]
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  have hp : ∏ k ∈ Finset.range n, x (k + 1) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k hk =>
    hx _ k.succ_pos (by have := Finset.mem_range.1 hk; omega)
  simp only [GeneralLinearGroup.val_mkOfDetNeZero, crossMatrix, Matrix.of_apply, Fin.rev_rev,
    if_true, Nat.add_sub_cancel, Finset.prod_range_succ]
  have e : ((⟨n, by omega⟩ : Fin m).rev : ℕ) = (⟨n + 1, ham⟩ : Fin m).rev + 1 := by
    simp only [Fin.val_rev]
    omega
  rw [e, pow_succ]
  field_simp

/-- **The twist is read from the gluing element.** -/
theorem antiRatio_twistClass (P X P' X' : PGL(m, K)) {s : ℕ → K}
    (hs : ∀ a, 0 < a → a < m → s a ≠ 0) {a : ℕ} (ha : 0 < a) (ham : a < m) :
    antiRatio (eigenFrame P' X' * twistClass P X P' X' s * (eigenFrame P X)⁻¹) a = s a := by
  have e : eigenFrame P' X' * twistClass P X P' X' s * (eigenFrame P X)⁻¹ =
      crossClass s := by
    rw [twistClass]
    group
  rw [e, antiRatio_crossClass hs ha ham]

/-! ### Continuity -/

/-- The eigenvectors are continuous where the diagonal entries are distinct. -/
theorem continuousAt_eigenMatrix {B : Matrix (Fin m) (Fin m) ℝ}
    (hd : Function.Injective fun i => B i i) : ContinuousAt eigenMatrix B := by
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
  induction i, j using upper_induction with
  | h i j ih =>
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp only [eigenMatrix_apply _ i j, if_neg hij.ne]
      refine ContinuousAt.div ?_ ?_ (sub_ne_zero.2 fun e => hij.ne' (hd e))
      · exact tendsto_finsetSum _ fun k hk => ((continuous_id.matrix_elem i k).continuousAt).mul
          (ih k (Finset.mem_Ioc.1 hk).1 (Finset.mem_Ioc.1 hk).2)
      · exact ((continuous_id.matrix_elem j j).sub (continuous_id.matrix_elem i i)).continuousAt
    · simp only [eigenMatrix_self]
      exact continuousAt_const
    · simp only [eigenMatrix_of_lt _ hij]
      exact continuousAt_const

/-- The invertible matrix of eigenvectors is continuous. -/
theorem continuousAt_eigenGL {B : GL (Fin m) ℝ}
    (hd : Function.Injective fun i => (B : Matrix (Fin m) (Fin m) ℝ) i i) :
    ContinuousAt (fun A : GL (Fin m) ℝ => eigenGL (A : Matrix (Fin m) (Fin m) ℝ)) B := by
  have h : ContinuousAt (fun A : GL (Fin m) ℝ => eigenMatrix (A : Matrix (Fin m) (Fin m) ℝ)) B :=
    (continuousAt_eigenMatrix hd).comp Units.continuous_val.continuousAt
  refine Units.isInducing_embedProduct.continuousAt_iff.2 (h.prodMk ?_)
  refine MulOpposite.continuous_op.continuousAt.comp ?_
  have e : (fun A : GL (Fin m) ℝ =>
      ((eigenGL (A : Matrix (Fin m) (Fin m) ℝ))⁻¹ : GL (Fin m) ℝ).val) =
      fun A : GL (Fin m) ℝ => (eigenMatrix (A : Matrix (Fin m) (Fin m) ℝ)).adjugate := by
    funext A
    rw [Matrix.coe_units_inv, val_eigenGL, Matrix.inv_def, det_eigenMatrix, Ring.inverse_one,
      one_smul]
  rw [e]
  exact ((continuous_id (X := Matrix (Fin m) (Fin m) ℝ)).matrix_adjugate).continuousAt.comp h

/-- **The eigenvectors of a class are continuous** at a triangular class with distinct diagonal. -/
theorem continuousAt_eigenClass {A : RealPGL m} {d : Fin m → ℝ} (h : IsTriangularClass A d)
    (hd : Function.Injective d) :
    ContinuousAt (Y := RealPGL m) (fun A : RealPGL m => eigenClass A) A := by
  obtain ⟨B, -, rfl, hBd⟩ := h
  refine (QuotientGroup.isOpenQuotientMap_mk (G := GL (Fin m) ℝ)
    (N := Subgroup.center (GL (Fin m) ℝ))).continuousAt_comp_iff.1 ?_
  have e : (fun A : RealPGL m => show RealPGL m from eigenClass A) ∘ QuotientGroup.mk =
      fun B : GL (Fin m) ℝ =>
        ((eigenGL (B : Matrix (Fin m) (Fin m) ℝ) : GL (Fin m) ℝ) : RealPGL m) :=
    funext fun B => eigenClass_mk B
  rw [e]
  exact QuotientGroup.continuous_mk.continuousAt.comp
    (continuousAt_eigenGL ((funext hBd).symm ▸ hd))

variable {α : Type*} [TopologicalSpace α]

/-- **The eigenframe is continuous** in the frame and the monodromy. -/
theorem continuous_eigenFrame {P X : α → RealPGL m} (hP : Continuous P) (hX : Continuous X)
    (h : ∀ a, ∃ d, IsTriangularClass (P a * X a * (P a)⁻¹) d ∧ Function.Injective d) :
    Continuous (Y := RealPGL m) fun a => eigenFrame (P a) (X a) := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  obtain ⟨d, hd, hd'⟩ := h a
  have h1 : Continuous fun a => P a * X a * (P a)⁻¹ := (hP.mul hX).mul hP.inv
  have h2 : ContinuousAt (Y := RealPGL m) (fun a => eigenClass (P a * X a * (P a)⁻¹)) a :=
    ContinuousAt.comp (x := a) (g := fun A : RealPGL m => show RealPGL m from eigenClass A)
      (f := fun a => P a * X a * (P a)⁻¹) (continuousAt_eigenClass hd hd') h1.continuousAt
  exact h2.inv.mul hP.continuousAt

/-- **The twist is continuous.** -/
theorem continuous_twistClass {P X P' X' : α → RealPGL m} {s : α → ℕ → ℝ} (hP : Continuous P)
    (hX : Continuous X) (hP' : Continuous P') (hX' : Continuous X')
    (hs : Continuous (Y := RealPGL m) fun a => crossClass (s a))
    (h : ∀ a, ∃ d, IsTriangularClass (P a * X a * (P a)⁻¹) d ∧ Function.Injective d)
    (h' : ∀ a, ∃ d, IsTriangularClass (P' a * X' a * (P' a)⁻¹) d ∧ Function.Injective d) :
    Continuous (Y := RealPGL m) fun a => twistClass (P a) (X a) (P' a) (X' a) (s a) :=
  ((continuous_eigenFrame hP' hX' h').inv.mul hs).mul (continuous_eigenFrame hP hX h)

/-- The twist is read continuously near every crossing. -/
theorem continuousAt_antiRatio {x : ℕ → ℝ} (hx : ∀ a, 0 < a → a < m → x a ≠ 0) {a : ℕ}
    (ha : 0 < a) (ham : a < m) :
    ContinuousAt (fun A : RealPGL m => antiRatio A a) (crossClass x) := by
  rw [crossClass, dif_pos (det_crossMatrix_ne_zero hx)]
  refine (QuotientGroup.isOpenQuotientMap_mk (G := GL (Fin m) ℝ)
    (N := Subgroup.center (GL (Fin m) ℝ))).continuousAt_comp_iff.1 ?_
  have e : (fun A : RealPGL m => antiRatio A a) ∘ QuotientGroup.mk =
      fun B : GL (Fin m) ℝ => -((B : Matrix (Fin m) (Fin m) ℝ) (Fin.rev ⟨a, ham⟩) ⟨a, ham⟩ /
        (B : Matrix (Fin m) (Fin m) ℝ) (Fin.rev ⟨a - 1, by omega⟩) ⟨a - 1, by omega⟩) :=
    funext fun B => antiRatio_mk B ha ham
  rw [e]
  refine ((Units.continuous_val.matrix_elem _ _).continuousAt.div
    (Units.continuous_val.matrix_elem _ _).continuousAt ?_).neg
  simp only [GeneralLinearGroup.val_mkOfDetNeZero, crossMatrix, Matrix.of_apply, Fin.rev_rev,
    if_true]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.2 fun k hk =>
    hx _ k.succ_pos (by have := Finset.mem_range.1 hk; omega))

end GarsideBaxter.HigherTeichmuller
