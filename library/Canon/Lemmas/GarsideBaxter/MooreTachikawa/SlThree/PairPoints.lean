/-
The points of two glued trinions of SL₃ with regular semisimple glued moment.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Model

/-!
# Glued pairs of points with regular semisimple moment

Two translates of the plane whose glued moments are transposes of each other, with distinct
eigenvalues, give the four legs left frames with the same eigenvalues and the two contractions of
the glued index diagonal in these frames, the coefficients being subject to relations that do not
see the order of the legs.  Every such quadruple comes from a pair of points.  So each permutation
of the four legs is realised by a change of the pair of points: the standard pair with four frames
and a diagonal matrix on the glued leg has the values of any glued pair.

## Main definitions

* `SlThree.IsGluedPoint w z`: the glued moments of two points are transposes.
* `SlThree.gluedTensor`, `SlThree.gluedCotensor`, `SlThree.gluedMoment`: the values left.
* `SlThree.IsFourPoint`: values in the normal form.

## Main results

* `SlThree.exists_frames_of_glued`: the standard pair with the values of a given one.
* `SlThree.frames_perm`: the values of the standard pair with permuted frames.
-/

noncomputable section

open Matrix Function

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- The last moment of the first point is the transpose of the first moment of the second. -/
def IsGluedPoint (w z : Var → ℂ) : Prop :=
  ∀ i j, w (.moment 2 i j) = z (.moment 0 j i)

/-- The moments of the four legs left. -/
def gluedMoment (w z : Var → ℂ) (b : Fin 4) (i j : Fin 3) : ℂ :=
  ![w (.moment 0 i j), w (.moment 1 i j), z (.moment 1 i j), z (.moment 2 i j)] b

/-- The contraction of the glued index of the tensors. -/
def gluedTensor (w z : Var → ℂ) (u : Fin 4 → Fin 3) : ℂ :=
  ∑ k, w (.tensor ![u 0, u 1, k]) * z (.tensor ![k, u 2, u 3])

/-- The contraction of the glued index of the cotensors. -/
def gluedCotensor (w z : Var → ℂ) (u : Fin 4 → Fin 3) : ℂ :=
  ∑ k, w (.cotensor ![u 0, u 1, k]) * z (.cotensor ![k, u 2, u 3])

/-- The product of the coefficient of the tensor and of the cotensor. -/
def planeProduct (s : Fin 3 → ℂ) (m : Fin 3) : ℂ :=
  (s (m + 1) - s m) * (s m - s (m + 2))

/-- The product of the three coefficients of the tensor. -/
def planeVolume (s : Fin 3 → ℂ) : ℂ :=
  ∏ m, (s (m + 1) - s m)

/-- Values on the four legs that are diagonal in four frames with one set of eigenvalues. -/
def IsFourPoint (s : Fin 3 → ℂ) (M : Fin 4 → Fin 3 → Fin 3 → ℂ)
    (T P : (Fin 4 → Fin 3) → ℂ) : Prop :=
  ∃ (F : Fin 4 → SpecialLinearGroup (Fin 3) ℂ) (a b : Fin 3 → ℂ),
    (∀ m, a m * b m = planeProduct s m ^ 2) ∧ (∏ m, a m = planeVolume s ^ 2) ∧
    (∀ c i j, M c i j = ∑ m, (F c).1 i m * s m * (F c)⁻¹.1 m j) ∧
    (∀ u, T u = ∑ m, a m * ∏ c, (F c).1 (u c) m) ∧
    ∀ u, P u = ∑ m, b m * ∏ c, (F c)⁻¹.1 m (u c)

/-- Distinct eigenvalues give a non-zero coefficient. -/
theorem planeCoefficient_ne_zero {s : Fin 3 → ℂ} (hs : Injective s) (m : Fin 3) :
    s (m + 1) - s m ≠ 0 ∧ s m - s (m + 2) ≠ 0 :=
  ⟨sub_ne_zero.2 (hs.ne (by revert m; decide)), sub_ne_zero.2 (hs.ne (by revert m; decide))⟩

/-- A matrix of size three intertwining diagonal matrices with distinct entries is monomial. -/
theorem exists_perm_of_diagonal_comm {s s' : Fin 3 → ℂ} (hs : Injective s)
    {h : Matrix (Fin 3) (Fin 3) ℂ} (hdet : h.det ≠ 0)
    (hh : diagonal s * h = h * diagonal s') :
    ∃ σ : Equiv.Perm (Fin 3), (∀ m, s' (σ m) = s m) ∧ ∀ m n, n ≠ σ m → h m n = 0 := by
  have hz : ∀ m n, h m n ≠ 0 → s' n = s m := fun m n hmn ↦ by
    have := congrFun (congrFun hh m) n
    rw [diagonal_mul, mul_diagonal, mul_comm] at this
    exact (mul_left_cancel₀ hmn this).symm
  have hrow : ∀ m, ∃ n, h m n ≠ 0 := fun m ↦ by
    by_contra hc
    push Not at hc
    exact hdet (det_eq_zero_of_row_eq_zero m hc)
  choose f hf using hrow
  have hinj : Injective f := fun m m' e ↦
    hs ((hz m _ (hf m)).symm.trans ((congrArg s' e).trans (hz m' _ (hf m'))))
  have hbij : Bijective f := Finite.injective_iff_bijective.1 hinj
  refine ⟨Equiv.ofBijective f hbij, fun m ↦ hz m _ (hf m), fun m n hn ↦ by_contra fun hmn ↦ hn ?_⟩
  obtain ⟨k, rfl⟩ := hbij.2 n
  obtain rfl : k = m := hs ((hz k _ (hf k)).symm.trans (hz m _ hmn))
  rfl

/-- The coefficient products are carried along a permutation of the eigenvalues. -/
theorem planeProduct_perm (s : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3)) (m : Fin 3) :
    planeProduct (s ∘ σ.symm) (σ m) = planeProduct s m := by
  obtain ⟨a, rfl⟩ : ∃ a, σ.symm.symm = a := ⟨_, rfl⟩
  have h : ∀ (τ : Equiv.Perm (Fin 3)) m, (τ.symm (τ m + 1) = m + 1 ∧ τ.symm (τ m + 2) = m + 2) ∨
      (τ.symm (τ m + 1) = m + 2 ∧ τ.symm (τ m + 2) = m + 1) := by decide
  simp only [planeProduct, Function.comp_apply, Equiv.symm_apply_apply]
  rcases h σ m with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2]
  ring

/-- The volume changes by the sign of a permutation of the eigenvalues. -/
theorem planeVolume_perm (s : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3)) :
    planeVolume (s ∘ σ.symm) = (Equiv.Perm.sign σ : ℤ) * planeVolume s := by
  have h : ∀ τ : Equiv.Perm (Fin 3),
      (τ.symm 0 = 0 ∧ τ.symm 1 = 1 ∧ τ.symm 2 = 2 ∧ Equiv.Perm.sign τ = 1) ∨
      (τ.symm 0 = 1 ∧ τ.symm 1 = 2 ∧ τ.symm 2 = 0 ∧ Equiv.Perm.sign τ = 1) ∨
      (τ.symm 0 = 2 ∧ τ.symm 1 = 0 ∧ τ.symm 2 = 1 ∧ Equiv.Perm.sign τ = 1) ∨
      (τ.symm 0 = 1 ∧ τ.symm 1 = 0 ∧ τ.symm 2 = 2 ∧ Equiv.Perm.sign τ = -1) ∨
      (τ.symm 0 = 0 ∧ τ.symm 1 = 2 ∧ τ.symm 2 = 1 ∧ Equiv.Perm.sign τ = -1) ∨
      (τ.symm 0 = 2 ∧ τ.symm 1 = 1 ∧ τ.symm 2 = 0 ∧ Equiv.Perm.sign τ = -1) := by decide
  simp only [planeVolume, Fin.prod_univ_three, Function.comp_apply,
    show (0 : Fin 3) + 1 = 1 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
  rcases h σ with h | h | h | h | h | h <;> obtain ⟨h0, h1, h2, he⟩ := h <;>
    simp only [h0, h1, h2, he] <;> push_cast <;> ring

variable {g g' : Fin 3 → SpecialLinearGroup (Fin 3) ℂ} {s s' : Fin 3 → ℂ}

/-- A product over the three legs along an end. -/
theorem prod_vec (F : Fin 3 → Fin 3 → ℂ) (i j k : Fin 3) :
    ∏ l, F l (![i, j, k] l) = F 0 i * F 1 j * F 2 k := by
  simp [Fin.prod_univ_three]

/-- The contraction of an index of two sums along frames whose products are monomial. -/
theorem sum_contract (G H : Matrix (Fin 3) (Fin 3) ℂ) (X Y : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3))
    (hmono : ∀ m n, n ≠ σ m → (Gᵀ * H) m n = 0) :
    ∑ k, (∑ m, X m * G k m) * (∑ n, Y n * H k n) = ∑ m, X m * Y (σ m) * (Gᵀ * H) m (σ m) := by
  have h : ∑ k, (∑ m, X m * G k m) * (∑ n, Y n * H k n) =
      ∑ m, ∑ n, X m * Y n * (Gᵀ * H) m n := by
    simp only [Fin.sum_univ_three, mul_apply, transpose_apply]
    ring
  rw [h]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_eq_single _ (fun n _ hn ↦ ?_) (by simp)
  rw [hmono m n hn, mul_zero]

/-- The values left of a glued pair of points with distinct eigenvalues are in normal form. -/
theorem isFourPoint_of_glued (hs : Injective s)
    (h : IsGluedPoint (orbitPoint g s) (orbitPoint g' s')) :
    IsFourPoint s (gluedMoment (orbitPoint g s) (orbitPoint g' s'))
      (gluedTensor (orbitPoint g s) (orbitPoint g' s'))
      (gluedCotensor (orbitPoint g s) (orbitPoint g' s')) := by
  have hinv : ∀ x : SpecialLinearGroup (Fin 3) ℂ, x.1 * x⁻¹.1 = 1 ∧ x⁻¹.1 * x.1 = 1 := fun x ↦
    ⟨congrArg Subtype.val (mul_inv_cancel x), congrArg Subtype.val (inv_mul_cancel x)⟩
  -- the matrix between the frames
  set hm := (g 2).1ᵀ * (g' 0).1 with hmdef
  set hc := (g 2)⁻¹.1 * (g' 0)⁻¹.1ᵀ with hcdef
  have hcm : hc * hmᵀ = 1 := by
    rw [hcdef, hmdef, transpose_mul, transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (g' 0)⁻¹.1ᵀ, ← transpose_mul, (hinv _).1, transpose_one, Matrix.one_mul,
      (hinv _).2]
  have hmoment : (g 2).1 * diagonal s * (g 2)⁻¹.1 =
      ((g' 0).1 * diagonal s' * (g' 0)⁻¹.1)ᵀ := by
    ext i j
    have := h i j
    simp only [orbitPoint] at this
    rw [transpose_apply, mul_apply, mul_apply]
    simp only [mul_diagonal]
    exact this
  have hcomm : diagonal s * hc = hc * diagonal s' := by
    have := congrArg (fun X ↦ (g 2)⁻¹.1 * X * (g' 0)⁻¹.1ᵀ) hmoment
    simp only [transpose_mul, diagonal_transpose] at this
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (hinv _).2, Matrix.one_mul] at this
    rw [hcdef, ← Matrix.mul_assoc, this]
    simp only [Matrix.mul_assoc]
    rw [← transpose_mul, (hinv _).2, transpose_one, Matrix.mul_one]
  have hdetc : hc.det ≠ 0 := by
    rw [hcdef, det_mul, det_transpose, (g 2)⁻¹.2, (g' 0)⁻¹.2, one_mul]
    exact one_ne_zero
  obtain ⟨σ, hσ, hmono⟩ := exists_perm_of_diagonal_comm hs hdetc hcomm
  obtain rfl : s' = s ∘ σ.symm := funext fun n ↦ by
    rw [Function.comp_apply, ← hσ (σ.symm n), σ.apply_symm_apply]
  have hmono' : ∀ m n, n ≠ σ m → hm m n = 0 := fun m n hn ↦ by
    -- the row of the inverse
    have hmul : hmᵀ * hc = 1 := mul_eq_one_comm.1 hcm
    have hz : hc (σ.symm n) n ≠ 0 := fun e ↦ by
      have := congrFun (congrFun hmul n) n
      rw [mul_apply, one_apply_eq, Finset.sum_eq_zero fun k _ ↦ ?_] at this
      · exact zero_ne_one this
      · by_cases hk : n = σ k
        · subst hk; rw [σ.symm_apply_apply] at e; rw [e, mul_zero]
        · rw [hmono k n hk, mul_zero]
    have := congrFun (congrFun hcm (σ.symm n)) m
    rw [mul_apply, one_apply_ne (fun e ↦ hn (by rw [← e, σ.apply_symm_apply])),
      Finset.sum_eq_single n (fun k _ hk ↦ by
        rw [hmono _ k (by rwa [σ.apply_symm_apply]), zero_mul]) (by simp)] at this
    simpa using (mul_eq_zero.1 this).resolve_left hz
  set d := fun m ↦ hm m (σ m)
  set d' := fun m ↦ hc m (σ m)
  have hdd : ∀ m, d' m * d m = 1 := fun m ↦ by
    have := congrFun (congrFun hcm m) m
    rw [mul_apply, one_apply_eq, Finset.sum_eq_single (σ m) (fun k _ hk ↦ by
      rw [hmono m k hk, zero_mul]) (by simp)] at this
    simpa using this
  have hd : ∏ m, d m = (Equiv.Perm.sign σ : ℤ) := by
    have h1 : hm.det = 1 := by rw [hmdef, det_mul, det_transpose, (g 2).2, (g' 0).2, one_mul]
    have hm_eq : hm = diagonal d * (1 : Matrix (Fin 3) (Fin 3) ℂ).submatrix σ id := by
      ext m n
      rw [diagonal_mul, submatrix_apply, id]
      by_cases hn : n = σ m
      · subst hn; simp [d]
      · rw [hmono' m n hn, one_apply_ne (Ne.symm hn), mul_zero]
    rw [hm_eq, det_mul, det_diagonal, det_permute, det_one, mul_one] at h1
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e] at h1 ⊢ <;>
      push_cast at h1 ⊢
    · linear_combination h1
    · linear_combination -h1
  -- the frames of the legs left
  set ε : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hε : ε * ε = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [ε, e]
  let E : Fin 3 → ℂ := ![ε, 1, 1]
  have hE : ∀ m, E m * E m = 1 := fun m ↦ by fin_cases m <;> simp [E, hε]
  let N : SpecialLinearGroup (Fin 3) ℂ → SpecialLinearGroup (Fin 3) ℂ := fun x ↦
    ⟨x.1.submatrix id σ * diagonal E, by
      rw [det_mul, det_permute', det_diagonal, x.2, Fin.prod_univ_three]
      simpa [E, ε] using hε⟩
  have hN : ∀ x i m, (N x).1 i m = x.1 i (σ m) * E m := fun x i m ↦ by
    simp [N, mul_diagonal]
  have hNi : ∀ x m i, (N x)⁻¹.1 m i = E m * x⁻¹.1 (σ m) i := fun x m i ↦ by
    have e : (N x)⁻¹.1 = diagonal E * x⁻¹.1.submatrix σ id := by
      refine left_inv_eq_right_inv (hinv (N x)).2 ?_
      ext a b
      rw [show (N x).1 = x.1.submatrix id σ * diagonal E from rfl, Matrix.mul_assoc,
        ← Matrix.mul_assoc (diagonal E), diagonal_mul_diagonal, funext hE, diagonal_one,
        Matrix.one_mul, submatrix_mul_equiv, submatrix_id_id, (hinv x).1]
    rw [e, diagonal_mul, submatrix_apply, id]
  refine ⟨![g 0, g 1, N (g' 1), N (g' 2)],
    fun m ↦ (s (m + 1) - s m) * ((s ∘ σ.symm) (σ m + 1) - (s ∘ σ.symm) (σ m)) * d m,
    fun m ↦ (s m - s (m + 2)) * ((s ∘ σ.symm) (σ m) - (s ∘ σ.symm) (σ m + 2)) * d' m,
    fun m ↦ ?_, ?_, fun c i j ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · have h2 := planeProduct_perm s σ m
    simp only [planeProduct] at h2 ⊢
    linear_combination ((s (m + 1) - s m) * (s m - s (m + 2)) *
      (((s ∘ σ.symm) (σ m + 1) - (s ∘ σ.symm) (σ m)) *
        ((s ∘ σ.symm) (σ m) - (s ∘ σ.symm) (σ m + 2)))) * hdd m +
      (s (m + 1) - s m) * (s m - s (m + 2)) * h2
  · rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hd,
      Equiv.prod_comp σ fun n ↦ (s ∘ σ.symm) (n + 1) - (s ∘ σ.symm) n]
    show planeVolume s * planeVolume (s ∘ σ.symm) * _ = _
    rw [planeVolume_perm]
    linear_combination planeVolume s ^ 2 * hε
  · obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by revert c; decide
    · rfl
    · rfl
    all_goals
      simp only [gluedMoment, Matrix.cons_val, orbitPoint]
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hN, hNi, Function.comp_apply, σ.symm_apply_apply]
      linear_combination (-((g' _).1 i (σ m) * s m * (g' _)⁻¹.1 (σ m) j)) * hE m
  · have h0 : ∀ k m, ∏ l, (g l).1 (![u 0, u 1, k] l) m =
        (g 0).1 (u 0) m * (g 1).1 (u 1) m * (g 2).1 k m := fun k m ↦
      prod_vec (fun l i ↦ (g l).1 i m) _ _ _
    have h1 : ∀ k n, ∏ l, (g' l).1 (![k, u 2, u 3] l) n =
        (g' 1).1 (u 2) n * (g' 2).1 (u 3) n * (g' 0).1 k n := fun k n ↦
      (prod_vec (fun l i ↦ (g' l).1 i n) _ _ _).trans (by ring)
    simp only [gluedTensor, orbitPoint, h0, h1, ← mul_assoc, Fin.prod_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [sum_contract (g 2).1 (g' 0).1 _ _ σ hmono']
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hN, hN, Function.comp_apply, Function.comp_apply, σ.symm_apply_apply]
    linear_combination (-((s (m + 1) - s m) * (s (σ.symm (σ m + 1)) - s m) * d m *
      (g 0).1 (u 0) m * (g 1).1 (u 1) m * (g' 1).1 (u 2) (σ m) * (g' 2).1 (u 3) (σ m))) * hE m
  · have h0 : ∀ k m, ∏ l, (g l)⁻¹.1 m (![u 0, u 1, k] l) =
        (g 0)⁻¹.1 m (u 0) * (g 1)⁻¹.1 m (u 1) * (g 2)⁻¹.1 m k := fun k m ↦
      prod_vec (fun l i ↦ (g l)⁻¹.1 m i) _ _ _
    have h1 : ∀ k n, ∏ l, (g' l)⁻¹.1 n (![k, u 2, u 3] l) =
        (g' 1)⁻¹.1 n (u 2) * (g' 2)⁻¹.1 n (u 3) * (g' 0)⁻¹.1 n k := fun k n ↦
      (prod_vec (fun l i ↦ (g' l)⁻¹.1 n i) _ _ _).trans (by ring)
    simp only [gluedCotensor, orbitPoint, h0, h1, ← mul_assoc, Fin.prod_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine (sum_contract (g 2)⁻¹.1ᵀ (g' 0)⁻¹.1ᵀ _ _ σ hmono).trans ?_
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hNi, hNi, Function.comp_apply, Function.comp_apply, σ.symm_apply_apply, transpose_transpose,
      ← hcdef]
    linear_combination (-((s m - s (m + 2)) * (s m - s (σ.symm (σ m + 2))) * d' m *
      (g 0)⁻¹.1 m (u 0) * (g 1)⁻¹.1 m (u 1) * (g' 1)⁻¹.1 (σ m) (u 2) *
        (g' 2)⁻¹.1 (σ m) (u 3))) * hE m

/-- The standard points with four given frames are glued. -/
theorem isGluedPoint_frames (F : Fin 4 → SpecialLinearGroup (Fin 3) ℂ)
    {D : SpecialLinearGroup (Fin 3) ℂ} {d : Fin 3 → ℂ} (hD : D.1 = diagonal d) :
    IsGluedPoint (orbitPoint ![F 0, F 1, D] s) (orbitPoint ![1, F 2, F 3] s) := by
  intro i j
  have hi : ∀ m, D.1 i m * s m = s i * D.1 i m := fun m ↦ by
    rw [hD]
    by_cases h : i = m
    · subst h; ring
    · simp [h]
  have hinv : D.1 * D⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel D)
  have hz : (D.1 * D⁻¹.1) i j = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := by rw [hinv]
  simp only [orbitPoint, Matrix.cons_val_zero, Matrix.cons_val, inv_one,
    SpecialLinearGroup.coe_one, hi, mul_assoc (s i), ← Finset.mul_sum, ← mul_apply, hz]
  by_cases h : i = j
  · subst h; simp [one_apply]
  · simp [one_apply, h, Ne.symm h]

/-- The moments of the standard points. -/
theorem gluedMoment_frames (F : Fin 4 → SpecialLinearGroup (Fin 3) ℂ)
    (D : SpecialLinearGroup (Fin 3) ℂ) (c : Fin 4) (i j : Fin 3) :
    gluedMoment (orbitPoint ![F 0, F 1, D] s) (orbitPoint ![1, F 2, F 3] s) c i j =
      ∑ m, (F c).1 i m * s m * (F c)⁻¹.1 m j := by
  fin_cases c <;> rfl

/-- The contraction of the tensors of the standard points. -/
theorem gluedTensor_frames (F : Fin 4 → SpecialLinearGroup (Fin 3) ℂ)
    {D : SpecialLinearGroup (Fin 3) ℂ} {d : Fin 3 → ℂ} (hD : D.1 = diagonal d)
    (u : Fin 4 → Fin 3) :
    gluedTensor (orbitPoint ![F 0, F 1, D] s) (orbitPoint ![1, F 2, F 3] s) u =
      ∑ m, (s (m + 1) - s m) ^ 2 * d m * ∏ c, (F c).1 (u c) m := by
  have h0 : ∀ k m, ∏ l, (![F 0, F 1, D] l).1 (![u 0, u 1, k] l) m =
      (F 0).1 (u 0) m * (F 1).1 (u 1) m * D.1 k m := fun k m ↦
    prod_vec (fun l i ↦ (![F 0, F 1, D] l).1 i m) _ _ _
  have h1 : ∀ k n, ∏ l, (![1, F 2, F 3] l : SpecialLinearGroup (Fin 3) ℂ).1 (![k, u 2, u 3] l) n =
      (F 2).1 (u 2) n * (F 3).1 (u 3) n * (1 : SpecialLinearGroup (Fin 3) ℂ).1 k n := fun k n ↦
    (prod_vec (fun l i ↦ (![1, F 2, F 3] l : SpecialLinearGroup (Fin 3) ℂ).1 i n) _ _ _).trans
      (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
  simp only [gluedTensor, orbitPoint, h0, h1, ← mul_assoc]
  refine (sum_contract D.1 (1 : SpecialLinearGroup (Fin 3) ℂ).1 _ _ (Equiv.refl _)
    (fun m n hn ↦ ?_)).trans ?_
  · simp [hD, show m ≠ n from Ne.symm hn]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [Fin.prod_univ_four, hD]
  ring

/-- The contraction of the cotensors of the standard points. -/
theorem gluedCotensor_frames (F : Fin 4 → SpecialLinearGroup (Fin 3) ℂ)
    {D : SpecialLinearGroup (Fin 3) ℂ} {d : Fin 3 → ℂ} (hD : D.1 = diagonal d)
    (u : Fin 4 → Fin 3) :
    gluedCotensor (orbitPoint ![F 0, F 1, D] s) (orbitPoint ![1, F 2, F 3] s) u =
      ∑ m, (s m - s (m + 2)) ^ 2 * D⁻¹.1 m m * ∏ c, (F c)⁻¹.1 m (u c) := by
  have hinv : D.1 * D⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel D)
  have h0 : ∀ k m, ∏ l, (![F 0, F 1, D] l)⁻¹.1 m (![u 0, u 1, k] l) =
      (F 0)⁻¹.1 m (u 0) * (F 1)⁻¹.1 m (u 1) * D⁻¹.1 m k := fun k m ↦
    prod_vec (fun l i ↦ (![F 0, F 1, D] l)⁻¹.1 m i) _ _ _
  have h1 : ∀ k n,
      ∏ l, (![1, F 2, F 3] l : SpecialLinearGroup (Fin 3) ℂ)⁻¹.1 n (![k, u 2, u 3] l) =
        (F 2)⁻¹.1 n (u 2) * (F 3)⁻¹.1 n (u 3) * (1 : SpecialLinearGroup (Fin 3) ℂ).1 n k :=
    fun k n ↦ (prod_vec (fun l i ↦ (![1, F 2, F 3] l : SpecialLinearGroup (Fin 3) ℂ)⁻¹.1 n i)
      _ _ _).trans (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inv_one]; ring)
  simp only [gluedCotensor, orbitPoint, h0, h1, ← mul_assoc]
  refine (sum_contract D⁻¹.1ᵀ (1 : SpecialLinearGroup (Fin 3) ℂ).1ᵀ _ _ (Equiv.refl _)
    (fun m n hn ↦ ?_)).trans ?_
  · have hmn : m ≠ n := Ne.symm hn
    have hd : d m ≠ 0 := fun e ↦ by
      have := congrFun (congrFun hinv m) m
      simp [hD, e] at this
    have := congrFun (congrFun hinv m) n
    rw [hD, diagonal_mul, one_apply_ne hmn] at this
    simpa [mul_apply, transpose_apply, one_apply] using (mul_eq_zero.1 this).resolve_left hd
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Equiv.refl_apply, transpose_transpose, mul_apply, transpose_apply,
    Fin.prod_univ_four, SpecialLinearGroup.coe_one]
  rw [Finset.sum_eq_single m (fun k _ hk ↦ by simp [one_apply_ne (Ne.symm hk)]) (by simp),
    one_apply_eq]
  ring

/-- Permuted frames give permuted values. -/
theorem frames_perm (F : Fin 4 → SpecialLinearGroup (Fin 3) ℂ)
    {D : SpecialLinearGroup (Fin 3) ℂ} {d : Fin 3 → ℂ} (hD : D.1 = diagonal d)
    (σ : Equiv.Perm (Fin 4)) :
    (∀ c i j, gluedMoment (orbitPoint ![F (σ 0), F (σ 1), D] s)
          (orbitPoint ![1, F (σ 2), F (σ 3)] s) c i j =
        gluedMoment (orbitPoint ![F 0, F 1, D] s) (orbitPoint ![1, F 2, F 3] s) (σ c) i j) ∧
      (∀ u, gluedTensor (orbitPoint ![F (σ 0), F (σ 1), D] s)
          (orbitPoint ![1, F (σ 2), F (σ 3)] s) u =
        gluedTensor (orbitPoint ![F 0, F 1, D] s) (orbitPoint ![1, F 2, F 3] s) (u ∘ σ.symm)) ∧
      ∀ u, gluedCotensor (orbitPoint ![F (σ 0), F (σ 1), D] s)
          (orbitPoint ![1, F (σ 2), F (σ 3)] s) u =
        gluedCotensor (orbitPoint ![F 0, F 1, D] s) (orbitPoint ![1, F 2, F 3] s)
          (u ∘ σ.symm) := by
  refine ⟨fun c i j ↦ (gluedMoment_frames (F ∘ σ) D c i j).trans
      (gluedMoment_frames F D (σ c) i j).symm,
    fun u ↦ (gluedTensor_frames (F ∘ σ) hD u).trans ?_,
    fun u ↦ (gluedCotensor_frames (F ∘ σ) hD u).trans ?_⟩
  · rw [gluedTensor_frames F hD]
    refine Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_
    exact (show _ = ∏ c, (F (σ c)).1 ((u ∘ σ.symm) (σ c)) m by simp).trans
      (Equiv.prod_comp σ fun c ↦ (F c).1 ((u ∘ σ.symm) c) m)
  · rw [gluedCotensor_frames F hD]
    refine Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_
    exact (show _ = ∏ c, (F (σ c))⁻¹.1 m ((u ∘ σ.symm) (σ c)) by simp).trans
      (Equiv.prod_comp σ fun c ↦ (F c)⁻¹.1 m ((u ∘ σ.symm) c))

/-- A glued pair of points has the values of a standard pair. -/
theorem exists_frames_of_glued (hs : Injective s)
    (h : IsGluedPoint (orbitPoint g s) (orbitPoint g' s')) :
    ∃ (F : Fin 4 → SpecialLinearGroup (Fin 3) ℂ) (D : SpecialLinearGroup (Fin 3) ℂ)
      (d : Fin 3 → ℂ), D.1 = diagonal d ∧
      gluedMoment (orbitPoint ![F 0, F 1, D] s) (orbitPoint ![1, F 2, F 3] s) =
        gluedMoment (orbitPoint g s) (orbitPoint g' s') ∧
      gluedTensor (orbitPoint ![F 0, F 1, D] s) (orbitPoint ![1, F 2, F 3] s) =
        gluedTensor (orbitPoint g s) (orbitPoint g' s') ∧
      gluedCotensor (orbitPoint ![F 0, F 1, D] s) (orbitPoint ![1, F 2, F 3] s) =
        gluedCotensor (orbitPoint g s) (orbitPoint g' s') := by
  obtain ⟨F, a, b, hab, ha, hM, hT, hP⟩ := isFourPoint_of_glued hs h
  have hp : ∀ m, s (m + 1) - s m ≠ 0 := fun m ↦ (planeCoefficient_ne_zero hs m).1
  have hq : ∀ m, s m - s (m + 2) ≠ 0 := fun m ↦ (planeCoefficient_ne_zero hs m).2
  let d : Fin 3 → ℂ := fun m ↦ a m / (s (m + 1) - s m) ^ 2
  have hd : ∏ m, d m = 1 := by
    simp only [d, Finset.prod_div_distrib, Finset.prod_pow, ha]
    exact div_self (pow_ne_zero 2 (Finset.prod_ne_zero_iff.2 fun m _ ↦ hp m))
  have hd0 : ∀ m, d m ≠ 0 := fun m e ↦ by
    rw [Finset.prod_eq_zero (Finset.mem_univ m) e] at hd
    exact zero_ne_one hd
  let D : SpecialLinearGroup (Fin 3) ℂ := ⟨diagonal d, by rw [det_diagonal, hd]⟩
  have hDi : D⁻¹.1 = diagonal fun m ↦ (d m)⁻¹ := by
    refine left_inv_eq_right_inv (congrArg Subtype.val (inv_mul_cancel D)) ?_
    show diagonal d * _ = 1
    rw [diagonal_mul_diagonal, funext fun m ↦ mul_inv_cancel₀ (hd0 m), diagonal_one]
  refine ⟨F, D, d, rfl, funext fun c ↦ funext fun i ↦ funext fun j ↦ ?_, funext fun u ↦ ?_,
    funext fun u ↦ ?_⟩
  · rw [gluedMoment_frames, hM]
  · rw [gluedTensor_frames F (D := D) rfl, hT]
    exact Finset.sum_congr rfl fun m _ ↦ by simp only [d]; field_simp [hp m]
  · rw [gluedCotensor_frames F (D := D) rfl, hP, hDi]
    refine Finset.sum_congr rfl fun m _ ↦ congrArg (· * _) ?_
    have := hab m
    simp only [planeProduct] at this
    have ha0 : a m ≠ 0 := fun e ↦ hd0 m (by simp [d, e])
    rw [diagonal_apply_eq]
    simp only [d]
    field_simp [hp m]
    linear_combination -this

end GarsideBaxter.MooreTachikawa.SlThree
