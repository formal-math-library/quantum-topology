import Canon.Lemmas.FreeFermion.Classes

/-!
# Splitting pairs at a point into small models

A pair `(h, -h)` at a point is split into copies of small models by induction on the dimension,
the model at each step being spanned by a unit column and its images under the symmetries.

## Main results

* `FreeFermion.Point.mem_of_models`: a subgroup containing the models contains every class.
* `FreeFermion.Point.exists_unit_col`, `exists_unit_col_fixed`, `exists_unit_col_real`: the columns
  which start the models.
-/

namespace FreeFermion

open Matrix

namespace Point

variable {G : Symm} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- A flat pair splits off an embedded flat pair. -/
theorem exists_split_flat {R : Rep G n} {h : Matrix n n ℂ} (hf : IsFlat R h) {R₀ : Rep G m}
    {h₀ : Matrix m m ℂ} (hf₀ : IsFlat R₀ h₀) {W : Matrix n m ℂ} (hW : Wᴴ * W = 1)
    (hU : ∀ i, W * R₀.U i = R.U i * cj (G.anti i) W) (hh : W * h₀ = h * W) :
    ∃ (k : ℕ) (R' : Rep G (Fin k)) (h' : Matrix (Fin k) (Fin k) ℂ) (hf' : IsFlat R' h'),
      Fintype.card m + k = Fintype.card n ∧
        Phases.cls (flatData hf) = Phases.cls (flatData hf₀) + Phases.cls (flatData hf') := by
  have hP : ∀ i, R.U i * cj (G.anti i) (W * Wᴴ) = W * Wᴴ * R.U i := fun i => by
    have hc : cj (G.anti i) Wᴴ = (R₀.U i)ᴴ * (Wᴴ * R.U i) := by
      calc cj (G.anti i) Wᴴ = cj (G.anti i) Wᴴ * ((R.U i)ᴴ * R.U i) := by
            rw [R.unitary, Matrix.mul_one]
        _ = (R.U i * cj (G.anti i) W)ᴴ * R.U i := by
            rw [conjTranspose_mul, cj_conjTranspose, ← Matrix.mul_assoc]
        _ = _ := by rw [← hU, conjTranspose_mul, Matrix.mul_assoc]
    rw [cj_mul, ← Matrix.mul_assoc, ← hU, hc, Matrix.mul_assoc W, ← Matrix.mul_assoc (R₀.U i),
      R₀.unitary', Matrix.one_mul, ← Matrix.mul_assoc]
  have hh' : Wᴴ * h = h₀ * Wᴴ := by
    simpa [conjTranspose_mul, hf.herm.eq, hf₀.herm.eq] using (congrArg conjTranspose hh).symm
  have hc : h * (W * Wᴴ) = W * Wᴴ * h := by
    rw [← Matrix.mul_assoc, ← hh, Matrix.mul_assoc, ← hh', Matrix.mul_assoc]
  obtain ⟨k, W', hW', hWW', hcard, hP', h', h₀', hsplit⟩ :=
    exists_split (flatData hf) hW hP (fun _ => hc) fun _ => show -h * (W * Wᴴ) = W * Wᴴ * -h by
      rw [Matrix.neg_mul, Matrix.mul_neg, hc]
  have hflat : IsFlat (restrictData (flatData hf) hW' hP' h' h₀').rep (W'ᴴ * h * W') := by
    refine ⟨isHermitian_conjTranspose_mul_mul W' hf.herm, ?_,
      fun i => (restrictData (flatData hf) hW' hP' h' h₀').ham.equiv i ()⟩
    have hc' : h * (W' * W'ᴴ) = W' * W'ᴴ * h := h' ()
    rw [Matrix.mul_assoc, mul_compression hW' hc', ← Matrix.mul_assoc, Matrix.mul_assoc W'ᴴ,
      hf.mul_self, Matrix.mul_one, hW']
  refine ⟨k, _, _, hflat, hcard, ?_⟩
  rw [hsplit]
  congr 1
  · refine Phases.cls_eq_of_range hW hW rfl (R := R.U) (fun i => mul_restrictU hW hP i) hU
      (fun _ => mul_compression hW hc) (fun _ => hh) (fun _ => mul_compression hW ?_)
      fun _ => show W * -h₀ = -h * W by rw [Matrix.mul_neg, hh, Matrix.neg_mul]
    show -h * (W * Wᴴ) = W * Wᴴ * -h
    rw [Matrix.neg_mul, Matrix.mul_neg, hc]
  · simp [flatData, pair, restrictData]

/-- A subgroup containing a model inside every nonzero flat pair contains all phases. -/
theorem mem_of_models (S : AddSubgroup (PointPhases G))
    (hS : ∀ {k : ℕ} (R : Rep G (Fin k)) (h : Matrix (Fin k) (Fin k) ℂ), IsFlat R h → 0 < k →
      ∃ (l : Type) (_ : Fintype l) (_ : DecidableEq l) (W : Matrix (Fin k) l ℂ) (R₀ : Rep G l)
        (h₀ : Matrix l l ℂ) (hf₀ : IsFlat R₀ h₀), 0 < Fintype.card l ∧ Wᴴ * W = 1 ∧
          (∀ i, W * R₀.U i = R.U i * cj (G.anti i) W) ∧ W * h₀ = h * W ∧
          Phases.cls (flatData hf₀) ∈ S) (z : PointPhases G) : z ∈ S := by
  have key : ∀ (k : ℕ) (R : Rep G (Fin k)) (h : Matrix (Fin k) (Fin k) ℂ) (hf : IsFlat R h),
      Phases.cls (flatData hf) ∈ S := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro R h hf
      rcases k.eq_zero_or_pos with rfl | hk
      · rw [Phases.cls_eq_zero _ (funext fun _ => Subsingleton.elim _ _)]
        exact S.zero_mem
      · obtain ⟨l, _, _, W, R₀, h₀, hf₀, hl, hW, hU, hh, hmem⟩ := hS R h hf hk
        obtain ⟨j, R', h', hf', hcard, heq⟩ := exists_split_flat hf hf₀ hW hU hh
        rw [heq]
        exact S.add_mem hmem (ih j (by rw [Fintype.card_fin] at hcard; omega) R' h' hf')
  refine Phases.induction S.zero_mem (fun d => ?_) (fun a b => S.add_mem) z
  obtain ⟨k, R, h, hf, e⟩ := exists_flat d
  exact e ▸ key k R h hf

omit [DecidableEq n] in
/-- A nonzero column can be normalised by a real factor. -/
theorem exists_normalize {V : Matrix n Unit ℂ} (hV : V ≠ 0) :
    ∃ r : ℝ, ((r : ℂ) • V)ᴴ * ((r : ℂ) • V) = 1 := by
  obtain ⟨⟨a, ⟨⟩⟩, ha⟩ : ∃ p : n × Unit, V p.1 p.2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hV (Matrix.ext fun a u => hcon (a, u))
  have hpos : 0 < ∑ i, Complex.normSq (V i ()) :=
    Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
      ⟨a, Finset.mem_univ _, Complex.normSq_pos.2 ha⟩
  refine ⟨(Real.sqrt (∑ i, Complex.normSq (V i ())))⁻¹, ?_⟩
  ext ⟨⟩ ⟨⟩
  simp only [mul_apply, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq,
    Complex.star_def, map_mul, Complex.conj_ofReal]
  set r := (Real.sqrt (∑ i, Complex.normSq (V i ())))⁻¹
  have hr : r * r * ∑ i, Complex.normSq (V i ()) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  calc ∑ i, (r : ℂ) * (starRingEnd ℂ) (V i ()) * ((r : ℂ) * V i ())
      = ((r * r * ∑ i, Complex.normSq (V i ()) : ℝ) : ℂ) := by
        push_cast
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Complex.normSq_eq_conj_mul_self]; ring
    _ = 1 := by rw [hr, Complex.ofReal_one]

/-- An involution on a nonzero space has a unit eigencolumn. -/
theorem exists_unit_col [Nonempty n] {R : Rep G n} {h : Matrix n n ℂ} (hf : IsFlat R h) :
    ∃ (ε : ℤˣ) (V : Matrix n Unit ℂ), Vᴴ * V = 1 ∧ h * V = sgn ε • V := by
  obtain ⟨a⟩ := ‹Nonempty n›
  let e : Matrix n Unit ℂ := Matrix.of fun i _ => if i = a then 1 else 0
  suffices key : ∃ (ε : ℤˣ) (V : Matrix n Unit ℂ), V ≠ 0 ∧ h * V = sgn ε • V by
    obtain ⟨ε, V, hV, he⟩ := key
    obtain ⟨r, hr⟩ := exists_normalize hV
    exact ⟨ε, (r : ℂ) • V, hr, by rw [Matrix.mul_smul, he, smul_comm]⟩
  by_cases hp : e + h * e = 0
  · refine ⟨-1, e, fun h0 => by simpa [e] using congrFun₂ h0 a (), ?_⟩
    rw [sgn_neg_one, neg_smul, one_smul, eq_neg_of_add_eq_zero_right hp]
  · exact ⟨1, _, hp, by rw [Matrix.mul_add, ← Matrix.mul_assoc, hf.mul_self, Matrix.one_mul,
      sgn_one, one_smul, add_comm]⟩

omit [Fintype m] in
/-- The image of a unit column under a symmetry. -/
theorem isometry_image (R : Rep G n) (i : G.ι) {V : Matrix n m ℂ} (hV : Vᴴ * V = 1) :
    (R.U i * cj (G.anti i) V)ᴴ * (R.U i * cj (G.anti i) V) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (R.U i)ᴴ, R.unitary, Matrix.one_mul,
    ← cj_conjTranspose, ← cj_mul, hV, cj_one]

omit [Fintype m] [DecidableEq m] in
/-- The image of an eigencolumn under a symmetry. -/
theorem eigen_image {R : Rep G n} {h : Matrix n n ℂ} (hf : IsFlat R h) (i : G.ι) {ε : ℤˣ}
    {V : Matrix n m ℂ} (he : h * V = sgn ε • V) :
    h * (R.U i * cj (G.anti i) V) = sgn (G.c i * ε) • (R.U i * cj (G.anti i) V) := by
  have e : h * R.U i = sgn (G.c i) • (R.U i * cj (G.anti i) h) := by
    rw [hf.equiv i, smul_smul, sgn_mul_self, one_smul]
  rw [← Matrix.mul_assoc, e, Matrix.smul_mul, Matrix.mul_assoc, ← cj_mul, he, cj_sgn_smul,
    Matrix.mul_smul, smul_smul, sgn_mul]

/-- Where a generator anticommutes with `h` there is a unit column fixed by `h`. -/
theorem exists_unit_col_fixed [Nonempty n] {R : Rep G n} {h : Matrix n n ℂ} (hf : IsFlat R h)
    (i : G.ι) (hc : G.c i = -1) : ∃ V : Matrix n Unit ℂ, Vᴴ * V = 1 ∧ h * V = V := by
  obtain ⟨ε, V, hV, he⟩ := exists_unit_col hf
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨V, hV, by simpa using he⟩
  · refine ⟨_, isometry_image R i hV, ?_⟩
    rw [eigen_image hf i he, hc]; simp

/-- A commuting antiunitary involution has a fixed unit column in every nonzero eigenspace. -/
theorem exists_unit_col_real {R : Rep G n} {h : Matrix n n ℂ} (hf : IsFlat R h) {i : G.ι}
    (ha : G.anti i = true) (hs : G.sq i = 1) (hc : G.c i = 1) {ε : ℤˣ} {V : Matrix n Unit ℂ}
    (hV : Vᴴ * V = 1) (he : h * V = sgn ε • V) :
    ∃ W : Matrix n Unit ℂ, Wᴴ * W = 1 ∧ h * W = sgn ε • W ∧ R.U i * cj true W = W := by
  suffices key : ∃ W : Matrix n Unit ℂ, W ≠ 0 ∧ h * W = sgn ε • W ∧ R.U i * cj true W = W by
    obtain ⟨W, hW, hh, hT⟩ := key
    obtain ⟨r, hr⟩ := exists_normalize hW
    exact ⟨(r : ℂ) • W, hr, by rw [Matrix.mul_smul, hh, smul_comm],
      by rw [cj_real_smul, Matrix.mul_smul, hT]⟩
  have hTT : R.U i * cj true (R.U i * cj true V) = V := by
    rw [cj_mul, cj_cj, ← Matrix.mul_assoc, ← ha, R.sq_mul, hs, sgn_one, one_smul, Matrix.one_mul]
  have he' : h * (R.U i * cj true V) = sgn ε • (R.U i * cj true V) := by
    rw [← ha, eigen_image hf i he, hc, one_mul]
  by_cases hz : V + R.U i * cj true V = 0
  · refine ⟨Complex.I • V, fun h0 => ?_, by rw [Matrix.mul_smul, he, smul_comm], ?_⟩
    · have := congrFun₂ hV () ()
      rw [smul_eq_zero_iff_right Complex.I_ne_zero] at h0
      simp [h0] at this
    · rw [cj_smul, cond_true, Complex.conj_I, Matrix.mul_smul,
        eq_neg_of_add_eq_zero_right hz, smul_neg, neg_smul, neg_neg]
  · refine ⟨_, hz, by rw [Matrix.mul_add, he, he', smul_add], ?_⟩
    rw [cj_add, Matrix.mul_add, hTT, add_comm]

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- Eigencolumns of different eigenvalues are orthogonal. -/
theorem orth_of_eigen {l : Type} [Fintype l] {h : Matrix n n ℂ} (hh : h.IsHermitian)
    {V : Matrix n m ℂ} {W : Matrix n l ℂ} (hV : h * V = V) (hW : h * W = -W) :
    Vᴴ * W = 0 ∧ Wᴴ * V = 0 := by
  have e : Vᴴ * W = 0 := by
    have : Vᴴ * W = -(Vᴴ * W) := by
      calc Vᴴ * W = (h * V)ᴴ * W := by rw [hV]
        _ = _ := by rw [conjTranspose_mul, hh.eq, Matrix.mul_assoc, hW, Matrix.mul_neg]
    ext a b
    exact CharZero.eq_neg_self_iff.1 (congrFun₂ this a b)
  exact ⟨e, by rw [← conjTranspose_conjTranspose V, ← conjTranspose_mul, e, conjTranspose_zero]⟩

/-- A column is orthogonal to its image under an antiunitary generator of square `-1`. -/
theorem orth_of_kramers (R : Rep G n) {i : G.ι} (ha : G.anti i = true) (hs : G.sq i = -1)
    (V : Matrix n Unit ℂ) :
    Vᴴ * (R.U i * cj true V) = 0 ∧ (R.U i * cj true V)ᴴ * V = 0 := by
  have hsq : R.U i * cj true (R.U i) = -1 := by simpa [ha, hs] using R.sq_mul i
  have hc : cj true (R.U i) = -(R.U i)ᴴ := by
    calc cj true (R.U i) = (R.U i)ᴴ * (R.U i * cj true (R.U i)) := by
          rw [← Matrix.mul_assoc, R.unitary, Matrix.one_mul]
      _ = _ := by rw [hsq, Matrix.mul_neg, Matrix.mul_one]
  have ht : (R.U i)ᵀ = -R.U i := by
    ext a b
    have := congrArg (starRingEnd ℂ) (congrFun₂ hc b a)
    simp [cj, conjTranspose_apply] at this
    simp [transpose_apply, this]
  have e : Vᴴ * (R.U i * cj true V) = 0 := by
    have h1 : (Vᴴ * (R.U i * cj true V))ᵀ = -(Vᴴ * (R.U i * cj true V)) := by
      rw [transpose_mul, transpose_mul, ht]
      have h2 : (cj true V)ᵀ = Vᴴ := by ext a b; simp [cj, conjTranspose_apply]
      have h3 : (Vᴴ)ᵀ = cj true V := by ext a b; simp [cj, conjTranspose_apply]
      rw [h2, h3, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    ext ⟨⟩ ⟨⟩
    exact CharZero.eq_neg_self_iff.1 (congrFun₂ h1 () ())
  exact ⟨e, by rw [← conjTranspose_conjTranspose V, ← conjTranspose_mul,
    conjTranspose_conjTranspose, e, conjTranspose_zero]⟩

end Point

end FreeFermion
