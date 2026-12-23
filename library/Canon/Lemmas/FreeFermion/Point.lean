import Canon.Lemmas.FreeFermion.Flatten
import Canon.Lemmas.FreeFermion.Phases
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Phases at a point

Every class of phases at a point is a combination of pairs `(h, -h)` with `h` an equivariant
Hermitian involution, such a pair vanishes when an equivariant involution anticommutes with `h`,
and it splits along invariant isometric embeddings.

## Main results

* `FreeFermion.Point.exists_flat`: every pair is equivalent to a pair `(h, -h)`.
* `FreeFermion.Point.cls_eq_zero_of_anticommute`: the vanishing criterion.
* `FreeFermion.Point.exists_split`: splitting off an invariant subspace.
-/

namespace FreeFermion

open Matrix Polynomial
open scoped unitInterval

variable {G : Symm} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The trivial action on a point. -/
def pointAct (G : Symm) : G.ι → C(Unit, Unit) := fun _ => ContinuousMap.id Unit

/-- The phases at a point. -/
abbrev PointPhases (G : Symm) : Type := Phases G (pointAct G) (∅ : Set Unit)

namespace Point

/-- An equivariant Hermitian involution. -/
structure IsFlat (R : Rep G n) (h : Matrix n n ℂ) : Prop where
  /-- It is Hermitian. -/
  herm : h.IsHermitian
  /-- It squares to one. -/
  mul_self : h * h = 1
  /-- It is equivariant. -/
  equiv : ∀ i, EquivAt R i h h

/-- A constant Hamiltonian on a point. -/
theorem isHam_const {R : Rep G n} {h : Matrix n n ℂ} (hh : h.IsHermitian) (hu : IsUnit h)
    (he : ∀ i, EquivAt R i h h) : IsHam R (pointAct G) fun _ => h :=
  ⟨continuous_const, fun _ => hh, fun _ => hu, fun i _ => he i⟩

theorem IsFlat.isUnit {R : Rep G n} {h : Matrix n n ℂ} (hf : IsFlat R h) : IsUnit h :=
  ⟨⟨h, h, hf.mul_self, hf.mul_self⟩, rfl⟩

theorem IsFlat.neg {R : Rep G n} {h : Matrix n n ℂ} (hf : IsFlat R h) : IsFlat R (-h) :=
  ⟨hf.herm.neg, by rw [neg_mul_neg, hf.mul_self],
    fun i => by rw [EquivAt, cj_neg, Matrix.mul_neg, hf.equiv i, Matrix.neg_mul, smul_neg]⟩

/-- The pair `(h, k)` on a point. -/
def pair (R : Rep G n) (h k : Matrix n n ℂ) (hh : IsFlat R h) (hk : IsFlat R k) :
    Data G (pointAct G) (∅ : Set Unit) n where
  rep := R
  H _ := h
  H₀ _ := k
  ham := isHam_const hh.herm hh.isUnit hh.equiv
  ham₀ := isHam_const hk.herm hk.isUnit hk.equiv
  eqOn _ hx := hx.elim

/-- The pair `(h, -h)` on a point. -/
def flatData {R : Rep G n} {h : Matrix n n ℂ} (hf : IsFlat R h) :
    Data G (pointAct G) (∅ : Set Unit) n :=
  pair R h (-h) hf hf.neg

/-- Exchanging the signs negates the class. -/
theorem cls_flatData_neg {R : Rep G n} {h : Matrix n n ℂ} (hf : IsFlat R h) :
    Phases.cls (flatData hf.neg) = -Phases.cls (flatData hf) := by
  rw [← Phases.cls_swap]
  congr 1
  simp [flatData, pair, Data.swap]

/-- A nonzero real multiple of an invertible matrix is invertible. -/
theorem isUnit_real_smul {h : Matrix n n ℂ} (hu : IsUnit h) (s : ℝ) (hs : s ≠ 0) :
    IsUnit ((s : ℂ) • h) :=
  hu.smul (Units.mk0 (s : ℂ) (Complex.ofReal_ne_zero.2 hs))

/-- If an equivariant involution anticommutes with `h` then `(h, -h)` is zero. -/
theorem cls_eq_zero_of_anticommute {R : Rep G n} {h J : Matrix n n ℂ} (hf : IsFlat R h)
    (hJ : IsFlat R J) (hanti : h * J + J * h = 0) : Phases.cls (flatData hf) = 0 := by
  have key : ∀ {a b : Matrix n n ℂ} (ha : IsFlat R a) (hb : IsFlat R b), a * b + b * a = 0 →
      Phases.cls (flatData hf) = Phases.cls (pair R h (-h) hf hf.neg) ∧
        ∀ t : ℝ, IsUnit (((1 - t : ℝ) : ℂ) • a + ((t : ℝ) : ℂ) • b) := by
    intro a b ha hb hab
    refine ⟨rfl, fun t => ?_⟩
    have hsq : (((1 - t : ℝ) : ℂ) • a + ((t : ℝ) : ℂ) • b) *
        (((1 - t : ℝ) : ℂ) • a + ((t : ℝ) : ℂ) • b) =
        (((1 - t) * (1 - t) + t * t : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
      have hba : b * a = -(a * b) := eq_neg_of_add_eq_zero_right hab
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        ha.mul_self, hb.mul_self, hba, smul_neg]
      push_cast
      module
    have hne : (1 - t) * (1 - t) + t * t ≠ 0 := by nlinarith
    have := isUnit_real_smul (n := n) isUnit_one _ hne
    rw [← hsq] at this
    exact ((Commute.refl _).isUnit_mul_iff.1 this).1
  have h1 : Phases.cls (pair R h (-h) hf hf.neg) = Phases.cls (pair R J (-h) hJ hf.neg) :=
    Phases.cls_eq_of_segment rfl (fun _ t => (key hf hJ hanti).2 t) fun _ t => by
      rw [show (((1 - t : ℝ) : ℂ) • (pair R h (-h) hf hf.neg).H₀ ()) +
          ((t : ℝ) : ℂ) • (pair R J (-h) hJ hf.neg).H₀ () = -h from by
        simp only [pair]; push_cast; module]
      exact hf.neg.isUnit
  have hanti' : J * -h + -h * J = 0 := by
    rw [Matrix.mul_neg, Matrix.neg_mul, ← neg_add, add_comm, hanti, neg_zero]
  have h2 : Phases.cls (pair R J (-h) hJ hf.neg) = Phases.cls (pair R (-h) (-h) hf.neg hf.neg) :=
    Phases.cls_eq_of_segment rfl (fun _ t => (key hJ hf.neg hanti').2 t) fun _ t => by
      rw [show (((1 - t : ℝ) : ℂ) • (pair R J (-h) hJ hf.neg).H₀ ()) +
          ((t : ℝ) : ℂ) • (pair R (-h) (-h) hf.neg hf.neg).H₀ () = -h from by
        simp only [pair]; push_cast; module]
      exact hf.neg.isUnit
  exact (h1.trans h2).trans (Phases.cls_eq_zero _ rfl)

/-- A projection has an isometry onto its range. -/
theorem exists_isometry {P : Matrix n n ℂ} (hP : P.IsHermitian) (hP2 : P * P = P) :
    ∃ (k : ℕ) (W : Matrix n (Fin k) ℂ), Wᴴ * W = 1 ∧ W * Wᴴ = P := by
  set V : Matrix n n ℂ := (hP.eigenvectorUnitary : Matrix n n ℂ)
  have hV : Vᴴ * V = 1 := Unitary.coe_star_mul_self hP.eigenvectorUnitary
  have hspec : P = V * diagonal (RCLike.ofReal ∘ hP.eigenvalues) * Vᴴ := hP.spectral_theorem
  have hD : diagonal (RCLike.ofReal ∘ hP.eigenvalues : n → ℂ) = Vᴴ * P * V := by
    have h : Vᴴ * P * V = Vᴴ * (V * diagonal (RCLike.ofReal ∘ hP.eigenvalues) * Vᴴ) * V :=
      congrArg (fun M => Vᴴ * M * V) hspec
    rw [h, Matrix.mul_assoc, Matrix.mul_assoc (V * _), hV, Matrix.mul_one, ← Matrix.mul_assoc,
      hV, Matrix.one_mul]
  have h01 : ∀ i, hP.eigenvalues i = 0 ∨ hP.eigenvalues i = 1 := fun i => by
    have h : hP.eigenvalues i * hP.eigenvalues i = hP.eigenvalues i := by
      have := congrFun₂ (show diagonal (RCLike.ofReal ∘ hP.eigenvalues : n → ℂ) *
          diagonal (RCLike.ofReal ∘ hP.eigenvalues) = diagonal (RCLike.ofReal ∘ hP.eigenvalues) by
        have hVV : V * Vᴴ = 1 := mul_eq_one_comm.1 hV
        calc _ = Vᴴ * (P * (V * Vᴴ) * P) * V := by rw [hD]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [hVV, Matrix.mul_one, hP2, hD]) i i
      rw [diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq] at this
      exact Complex.ofReal_injective (by simpa using this)
    rcases mul_eq_zero.1 (show hP.eigenvalues i * (hP.eigenvalues i - 1) = 0 by linarith) with h | h
    exacts [Or.inl h, Or.inr (sub_eq_zero.1 h)]
  let e := Fintype.equivFin {i // hP.eigenvalues i = 1}
  refine ⟨_, V.submatrix id fun j => (e.symm j).1, ?_, ?_⟩
  · rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hV]
    exact submatrix_one _ (Subtype.val_injective.comp e.symm.injective)
  · refine Eq.trans ?_ hspec.symm
    ext a b
    simp only [mul_apply, conjTranspose_apply, submatrix_apply, id, diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Function.comp_apply]
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i => hP.eigenvalues i = 1)
      (f := fun i => V a i * (RCLike.ofReal (hP.eigenvalues i) : ℂ) * star (V b i))]
    · rw [Finset.sum_subtype (Finset.univ.filter fun i => hP.eigenvalues i = 1)
        (p := fun i => hP.eigenvalues i = 1) (by simp)]
      exact Finset.sum_congr rfl fun i _ => by simp [i.2]
    · intro i _ hne
      rcases h01 i with h | h
      · exact absurd (by simp [h]) hne
      · exact h

/-- The matrices induced on the range of an isometry. -/
noncomputable def restrictU (R : Rep G n) (W : Matrix n m ℂ) (i : G.ι) : Matrix m m ℂ :=
  Wᴴ * R.U i * cj (G.anti i) W

/-- An invariant range gives intertwining. -/
theorem mul_restrictU {R : Rep G n} {W : Matrix n m ℂ} (hW : Wᴴ * W = 1)
    (hP : ∀ i, R.U i * cj (G.anti i) (W * Wᴴ) = W * Wᴴ * R.U i) (i : G.ι) :
    W * restrictU R W i = R.U i * cj (G.anti i) W := by
  calc W * restrictU R W i = W * Wᴴ * R.U i * cj (G.anti i) W := by
        simp only [restrictU, Matrix.mul_assoc]
    _ = R.U i * cj (G.anti i) (W * (Wᴴ * W)) := by
        rw [← hP, Matrix.mul_assoc, ← cj_mul, Matrix.mul_assoc]
    _ = _ := by rw [hW, Matrix.mul_one]

omit [DecidableEq n] in
/-- A commuting range gives intertwining. -/
theorem mul_compression {W : Matrix n m ℂ} (hW : Wᴴ * W = 1) {h : Matrix n n ℂ}
    (hc : h * (W * Wᴴ) = W * Wᴴ * h) : W * (Wᴴ * h * W) = h * W :=
  calc W * (Wᴴ * h * W) = W * Wᴴ * h * W := by simp only [Matrix.mul_assoc]
    _ = h * (W * (Wᴴ * W)) := by rw [← hc]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hW, Matrix.mul_one]

/-- A pair restricted to an invariant subspace. -/
noncomputable def restrictData (d : Data G (pointAct G) (∅ : Set Unit) n) {W : Matrix n m ℂ}
    (hW : Wᴴ * W = 1) (hP : ∀ i, d.rep.U i * cj (G.anti i) (W * Wᴴ) = W * Wᴴ * d.rep.U i)
    (h : ∀ x, d.H x * (W * Wᴴ) = W * Wᴴ * d.H x)
    (h₀ : ∀ x, d.H₀ x * (W * Wᴴ) = W * Wᴴ * d.H₀ x) : Data G (pointAct G) (∅ : Set Unit) m where
  rep := d.rep.restrict W hW _ fun i => mul_restrictU hW hP i
  H x := Wᴴ * d.H x * W
  H₀ x := Wᴴ * d.H₀ x * W
  ham := d.ham.restrict W hW (mul_restrictU hW hP) fun x => mul_compression hW (h x)
  ham₀ := d.ham₀.restrict W hW (mul_restrictU hW hP) fun x => mul_compression hW (h₀ x)
  eqOn _ hx := hx.elim

/-- A pair splits along an invariant subspace and its complement. -/
theorem exists_split (d : Data G (pointAct G) (∅ : Set Unit) n) {W : Matrix n m ℂ}
    (hW : Wᴴ * W = 1) (hP : ∀ i, d.rep.U i * cj (G.anti i) (W * Wᴴ) = W * Wᴴ * d.rep.U i)
    (h : ∀ x, d.H x * (W * Wᴴ) = W * Wᴴ * d.H x)
    (h₀ : ∀ x, d.H₀ x * (W * Wᴴ) = W * Wᴴ * d.H₀ x) :
    ∃ (k : ℕ) (W' : Matrix n (Fin k) ℂ) (hW' : W'ᴴ * W' = 1),
      W' * W'ᴴ = 1 - W * Wᴴ ∧ Fintype.card m + k = Fintype.card n ∧
      ∃ (hP' : ∀ i, d.rep.U i * cj (G.anti i) (W' * W'ᴴ) = W' * W'ᴴ * d.rep.U i)
        (h' : ∀ x, d.H x * (W' * W'ᴴ) = W' * W'ᴴ * d.H x)
        (h₀' : ∀ x, d.H₀ x * (W' * W'ᴴ) = W' * W'ᴴ * d.H₀ x),
        Phases.cls d = Phases.cls (restrictData d hW hP h h₀) +
          Phases.cls (restrictData d hW' hP' h' h₀') := by
  have hPh : (1 - W * Wᴴ).IsHermitian :=
    isHermitian_one.sub (isHermitian_mul_conjTranspose_self W)
  have hPP : W * Wᴴ * (W * Wᴴ) = W * Wᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
  have hP2 : (1 - W * Wᴴ) * (1 - W * Wᴴ) = 1 - W * Wᴴ := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP]; simp
  obtain ⟨k, W', hW', hWW'⟩ := exists_isometry hPh hP2
  have hcard : Fintype.card m + k = Fintype.card n := by
    have e : (W' * W'ᴴ).trace = (1 - W * Wᴴ).trace := by rw [hWW']
    rw [trace_mul_comm, hW', trace_sub, trace_mul_comm W, hW, trace_one, trace_one, trace_one,
      Fintype.card_fin, eq_sub_iff_add_eq, add_comm] at e
    exact_mod_cast e
  have hP' : ∀ i, d.rep.U i * cj (G.anti i) (W' * W'ᴴ) = W' * W'ᴴ * d.rep.U i := fun i => by
    rw [hWW', cj_sub, cj_one, Matrix.mul_sub, hP, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
  have hc' : ∀ A : Matrix n n ℂ, A * (W * Wᴴ) = W * Wᴴ * A →
      A * (W' * W'ᴴ) = W' * W'ᴴ * A := fun A hA => by
    rw [hWW', Matrix.mul_sub, Matrix.sub_mul, hA, Matrix.mul_one, Matrix.one_mul]
  refine ⟨k, W', hW', hWW', hcard, hP', fun x => hc' _ (h x), fun x => hc' _ (h₀ x), ?_⟩
  rw [← Phases.cls_sum]
  have horth : Wᴴ * W' = 0 := by
    calc Wᴴ * W' = Wᴴ * (W' * W'ᴴ) * W' := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hW', Matrix.mul_one]
      _ = 0 := by rw [hWW', Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hW,
          Matrix.one_mul, sub_self, Matrix.zero_mul]
  have horth' : W'ᴴ * W = 0 := by
    rw [← conjTranspose_conjTranspose W, ← conjTranspose_mul, horth, conjTranspose_zero]
  refine Phases.cls_iso (W := fromCols W W') ⟨?_, ?_, fun i => ?_, fun x => ?_, fun x => ?_⟩
  · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols, hW, hW', horth,
      horth', fromBlocks_one]
  · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, hWW']
    abel
  · simp only [Data.sum_rep, restrictData, Rep.sum, Rep.restrict]
    have hcj : cj (G.anti i) (fromCols W W') =
        fromCols (cj (G.anti i) W) (cj (G.anti i) W') := by
      cases G.anti i
      · rfl
      · ext a (b | b) <;> rfl
    rw [hcj, fromCols_mul_fromBlocks, Matrix.mul_fromCols]
    simp [mul_restrictU hW hP, mul_restrictU hW' hP']
  · simp only [Data.sum_H, restrictData, fromCols_mul_fromBlocks, Matrix.mul_fromCols]
    simp [mul_compression hW (h x), mul_compression hW' (hc' _ (h x))]
  · simp only [Data.sum_H₀, restrictData, fromCols_mul_fromBlocks, Matrix.mul_fromCols]
    simp [mul_compression hW (h₀ x), mul_compression hW' (hc' _ (h₀ x))]

/-- Flattening does not change the class. -/
theorem cls_flatten (d : Data G (pointAct G) (∅ : Set Unit) n) :
    ∃ (h : IsFlat d.rep (flat (d.H ()))) (h₀ : IsFlat d.rep (flat (d.H₀ ()))),
      Phases.cls d = Phases.cls (pair d.rep _ _ h h₀) := by
  have hf : ∀ H : Unit → Matrix n n ℂ, IsHam d.rep (pointAct G) H →
      IsFlat d.rep (flat (H ())) := fun H hH =>
    ⟨isHermitian_flat (hH.herm _), flat_mul_flat (hH.herm _) (hH.unit _),
      fun i => equivAt_flat (hH.herm _) (hH.herm _) (hH.equiv i ())⟩
  refine ⟨hf _ d.ham, hf _ d.ham₀, Phases.cls_eq_of_segment rfl (fun _ t => ?_) fun _ t => ?_⟩
  · exact isUnit_segment_flat (d.ham.herm _) (d.ham.unit _) t t.2
  · exact isUnit_segment_flat (d.ham₀.herm _) (d.ham₀.unit _) t t.2

/-- Every pair is equivalent to a pair `(h, -h)`. -/
theorem exists_flat (d : Data G (pointAct G) (∅ : Set Unit) n) :
    ∃ (k : ℕ) (R : Rep G (Fin k)) (h : Matrix (Fin k) (Fin k) ℂ) (hf : IsFlat R h),
      Phases.cls d = Phases.cls (flatData hf) := by
  classical
  obtain ⟨hJ, hJ₀, he⟩ := cls_flatten d
  set e := pair d.rep _ _ hJ hJ₀ with hedef
  set J := flat (d.H ())
  set J₀ := flat (d.H₀ ())
  set A := J + J₀ with hAdef
  have hA : A.IsHermitian := hJ.herm.add hJ₀.herm
  let S := insert 0 (A.finite_real_spectrum.toFinset.image fun x => x * x)
  let r := specPoly (fun x => if x = 0 then 1 else 0) S
  have hr0 : r.eval 0 = 1 := (eval_specPoly _ (Finset.mem_insert_self _ _)).trans (if_pos rfl)
  have hr : ∀ x ∈ spectrum ℝ A, r.eval (x * x) = if x = 0 then 1 else 0 := fun x hx => by
    show (specPoly _ S).eval (x * x) = _
    rw [eval_specPoly _ (show x * x ∈ S from Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨x, A.finite_real_spectrum.mem_toFinset.2 hx, rfl⟩))]
    simp
  have hcomp : aeval (A * A) r = aeval A (r.comp (X * X)) := by
    rw [aeval_comp, map_mul, aeval_X]
  have hA2 : (A * A).IsHermitian := Commute.refl A |> (hA.commute_iff hA).1
  set P := aeval (A * A) r with hPdef
  have hPh : P.IsHermitian := isHermitian_aeval hA2 _
  have hPP : P * P = P := by
    rw [hcomp, ← map_mul]
    exact aeval_eq_aeval_of_spectrum hA fun x hx => by
      rw [eval_mul, eval_comp, eval_mul, eval_X, hr x hx]; split_ifs <;> simp
  have hAP : A * P = 0 := by
    calc A * P = aeval A (X * r.comp (X * X)) := by rw [hcomp, map_mul, aeval_X]
      _ = aeval A (0 : ℝ[X]) := aeval_eq_aeval_of_spectrum hA fun x hx => by
          rw [eval_mul, eval_comp, eval_mul, eval_X, hr x hx, eval_zero]
          split_ifs with h <;> simp [h]
      _ = 0 := map_zero _
  have hJA : J * A = A * J₀ := by
    rw [hAdef, Matrix.mul_add, Matrix.add_mul, hJ.mul_self, hJ₀.mul_self, add_comm]
  have hJ₀A : J₀ * A = A * J := by
    rw [hAdef, Matrix.mul_add, Matrix.add_mul, hJ.mul_self, hJ₀.mul_self, add_comm]
  have hJP : J * P = P * J := aeval_intertwine (W := J)
    (by rw [← Matrix.mul_assoc, hJA, Matrix.mul_assoc, hJ₀A, ← Matrix.mul_assoc]) r
  have hJ₀P : J₀ * P = P * J₀ := aeval_intertwine (W := J₀)
    (by rw [← Matrix.mul_assoc, hJ₀A, Matrix.mul_assoc, hJA, ← Matrix.mul_assoc]) r
  have hUP : ∀ i, d.rep.U i * cj (G.anti i) P = P * d.rep.U i := fun i => by
    rw [hPdef, cj_aeval]
    refine aeval_intertwine ?_ r
    have h : d.rep.U i * cj (G.anti i) A = sgn (G.c i) • (A * d.rep.U i) := by
      rw [hAdef, cj_add, Matrix.mul_add, hJ.equiv i, hJ₀.equiv i, Matrix.add_mul, smul_add]
    rw [cj_mul, ← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.mul_assoc, h, Matrix.mul_smul,
      smul_smul, sgn_mul_self, one_smul, Matrix.mul_assoc]
  obtain ⟨k, W, hW, hWP⟩ := exists_isometry hPh hPP
  have hUW : ∀ i, d.rep.U i * cj (G.anti i) (W * Wᴴ) = W * Wᴴ * d.rep.U i := fun i => by
    rw [hWP]; exact hUP i
  have hHW : ∀ x, e.H x * (W * Wᴴ) = W * Wᴴ * e.H x := fun _ => by rw [hWP]; exact hJP
  have hH₀W : ∀ x, e.H₀ x * (W * Wᴴ) = W * Wᴴ * e.H₀ x := fun _ => by rw [hWP]; exact hJ₀P
  obtain ⟨l, W', hW', hWW', -, hP', h', h₀', hcls⟩ := exists_split e hW hUW hHW hH₀W
  -- on the range of `P` the two signs are opposite
  have hflat : IsFlat (restrictData e hW hUW hHW hH₀W).rep (Wᴴ * J * W) :=
    ⟨(restrictData e hW hUW hHW hH₀W).ham.herm (), by
      rw [Matrix.mul_assoc, mul_compression hW (h := J) (hHW ()), ← Matrix.mul_assoc,
        Matrix.mul_assoc Wᴴ, hJ.mul_self, Matrix.mul_one, hW],
      fun i => (restrictData e hW hUW hHW hH₀W).ham.equiv i ()⟩
  have hneg : Wᴴ * J₀ * W = -(Wᴴ * J * W) := by
    have h : A * W = 0 := by
      calc A * W = A * (W * Wᴴ) * W := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hW, Matrix.mul_one]
        _ = 0 := by rw [hWP, hAP, Matrix.zero_mul]
    rw [eq_neg_iff_add_eq_zero, ← Matrix.add_mul, ← Matrix.mul_add, add_comm J₀ J,
      Matrix.mul_assoc, h, Matrix.mul_zero]
  refine ⟨k, (restrictData e hW hUW hHW hH₀W).rep, Wᴴ * J * W, hflat, ?_⟩
  have hfst : Phases.cls (restrictData e hW hUW hHW hH₀W) = Phases.cls (flatData hflat) := by
    congr 1
    simp only [flatData, pair, restrictData, hedef]
    congr 1
    funext _
    exact hneg
  -- on the complement the two signs are joined by a segment
  set g := restrictData e hW' hP' h' h₀'
  have hA'h : (g.H () + g.H₀ ()).IsHermitian := (g.ham.herm _).add (g.ham₀.herm _)
  have hinj : IsUnit (g.H () + g.H₀ ()) := by
    refine isUnit_of_injective fun v hv => ?_
    have hAw : A *ᵥ (W' *ᵥ v) = 0 := by
      rw [mulVec_mulVec, hAdef, Matrix.add_mul, ← mul_compression hW' (h := J) (h' ()),
        ← mul_compression hW' (h := J₀) (h₀' ()), ← Matrix.mul_add, ← mulVec_mulVec]
      exact (congrArg (W' *ᵥ ·) hv).trans (mulVec_zero _)
    have hPw : P *ᵥ (W' *ᵥ v) = W' *ᵥ v := by
      have : ∀ q : ℝ[X], aeval (A * A) q *ᵥ (W' *ᵥ v) = q.eval 0 • (W' *ᵥ v) := fun q => by
        induction q using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add, add_mulVec, hp, hq, eval_add, add_smul]
        | monomial j c =>
          rw [aeval_monomial, eval_monomial, ← Algebra.smul_def, smul_mulVec]
          rcases j with - | j
          · simp
          · rw [pow_succ, ← mulVec_mulVec, ← mulVec_mulVec, hAw]
            simp
      rw [hPdef, this, hr0, one_smul]
    have hPW : P * W' = 0 := by
      have : W' * W'ᴴ * W' = W' := by rw [Matrix.mul_assoc, hW', Matrix.mul_one]
      rw [hWW', hWP, Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at this
      exact this
    have hw0 : W' *ᵥ v = 0 := by rw [← hPw, mulVec_mulVec, hPW, zero_mulVec]
    simpa [mulVec_mulVec, hW'] using congrArg (W'ᴴ *ᵥ ·) hw0
  have hgsq : g.H () * g.H () = 1 ∧ g.H₀ () * g.H₀ () = 1 :=
    ⟨by
      show W'ᴴ * J * W' * (W'ᴴ * J * W') = 1
      rw [Matrix.mul_assoc, mul_compression hW' (h := J) (h' ()), ← Matrix.mul_assoc,
        Matrix.mul_assoc W'ᴴ, hJ.mul_self, Matrix.mul_one, hW'],
    by
      show W'ᴴ * J₀ * W' * (W'ᴴ * J₀ * W') = 1
      rw [Matrix.mul_assoc, mul_compression hW' (h := J₀) (h₀' ()), ← Matrix.mul_assoc,
        Matrix.mul_assoc W'ᴴ, hJ₀.mul_self, Matrix.mul_one, hW']⟩
  let d₁ : Data G (pointAct G) (∅ : Set Unit) (Fin l) :=
    ⟨g.rep, g.H₀, g.H₀, g.ham₀, g.ham₀, Set.eqOn_refl _ _⟩
  have hsnd : Phases.cls g = 0 := by
    refine (Phases.cls_eq_of_segment (d := g) (d' := d₁) rfl (fun x t => ?_) fun x t => ?_).trans
      (Phases.cls_eq_zero d₁ rfl)
    · set s : ℝ := (t : ℝ)
      have hs := t.2
      have key : (((1 - s : ℝ) : ℂ) • g.H x + (s : ℂ) • g.H₀ x) *
          (((1 - s : ℝ) : ℂ) • g.H x + (s : ℂ) • g.H₀ x) =
          aeval (g.H () + g.H₀ ()) (C ((1 - 2 * s) * (1 - 2 * s)) + C (s * (1 - s)) * (X * X)) := by
        simp only [map_add, map_mul, aeval_C, aeval_X,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hgsq.1, hgsq.2,
          ← Complex.coe_smul]
        push_cast
        module
      have hu : IsUnit (aeval (g.H () + g.H₀ ())
          (C ((1 - 2 * s) * (1 - 2 * s)) + C (s * (1 - s)) * (X * X))) := by
        refine isUnit_aeval hA'h fun y hy => ?_
        have hy0 : 0 < y * y := mul_self_pos.2 (ne_zero_of_mem_spectrum hinj hy)
        simp only [eval_add, eval_mul, eval_C, eval_X]
        rcases eq_or_ne (1 - 2 * s) 0 with h | h
        · rw [show s = 1 / 2 by linarith]
          nlinarith
        · nlinarith [mul_self_pos.2 h, mul_nonneg (mul_nonneg hs.1 (sub_nonneg.2 hs.2)) hy0.le]
      rw [← key] at hu
      exact ((Commute.refl _).isUnit_mul_iff.1 hu).1
    · rw [show ((1 - (t : ℝ) : ℝ) : ℂ) • g.H₀ x + ((t : ℝ) : ℂ) • d₁.H₀ x = g.H₀ x by
        simp only [d₁]; push_cast; module]
      exact g.ham₀.unit x
  rw [he, hcls, hfst, hsnd, add_zero]

end Point

end FreeFermion
