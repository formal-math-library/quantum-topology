import Canon.Lemmas.FreeFermion.Point

/-!
# The Morita reduction

Two anticommuting unitary involutions `Γ` and `S` which anticommute with the Hamiltonian generate
the algebra of two by two matrices.  Restricting to the range of the projection `(1 + i S Γ)/2`
removes both, and doubling is the inverse operation.

## Main definitions

* `FreeFermion.Symm.dbl`: symmetry data with the two involutions added.
* `FreeFermion.Morita.equiv`: the phases of the enlarged and of the original data agree.
-/

namespace FreeFermion

open Matrix
open scoped unitInterval

/-- The data with two anticommuting unitary involutions added (`Sum.inr true` and
`Sum.inr false`), both anticommuting with the Hamiltonian, whose exchange signs with the old
generator `i` are `g i` and `g i * G.phi i`. -/
@[simps]
def Symm.dbl (G : Symm) (g : G.ι → ℤˣ) : Symm where
  ι := G.ι ⊕ Bool
  anti := Sum.elim G.anti fun _ => false
  c := Sum.elim G.c fun _ => -1
  sq := Sum.elim G.sq fun _ => 1
  rel := Sum.elim (fun i => Sum.elim (G.rel i) fun b => bif b then g i else g i * G.phi i)
    fun b => Sum.elim (fun i => bif b then g i else g i * G.phi i) fun b' =>
      if b = b' then 1 else -1

variable {G : Symm} {g : G.ι → ℤˣ} {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)}
  {Y : Set X} {n m k l : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]

/-- The added involutions act trivially on the space. -/
def dblAct (g : G.ι → ℤˣ) (τ : G.ι → C(X, X)) : (G.dbl g).ι → C(X, X) :=
  Sum.elim τ fun _ => ContinuousMap.id X

/-- Adding involutions commutes with taking cylinders. -/
theorem dblAct_cylinder (g : G.ι → ℤˣ) (τ : G.ι → C(X, X)) :
    dblAct g (cylinderAct τ) = cylinderAct (dblAct g τ) :=
  funext (Sum.rec (fun _ => rfl) fun _ => rfl)

omit [DecidableEq n] in
/-- Pairs cut out by isometries with the same range have equal classes. -/
theorem Phases.cls_eq_of_range {V : Matrix n k ℂ} {V' : Matrix n l ℂ} (hV : Vᴴ * V = 1)
    (hV' : V'ᴴ * V' = 1) (hr : V * Vᴴ = V' * V'ᴴ) {R : G.ι → Matrix n n ℂ}
    {A B : X → Matrix n n ℂ} {e : Data G τ Y k} {e' : Data G τ Y l}
    (he : ∀ i, V * e.rep.U i = R i * cj (G.anti i) V)
    (he' : ∀ i, V' * e'.rep.U i = R i * cj (G.anti i) V')
    (hA : ∀ x, V * e.H x = A x * V) (hA' : ∀ x, V' * e'.H x = A x * V')
    (hB : ∀ x, V * e.H₀ x = B x * V) (hB' : ∀ x, V' * e'.H₀ x = B x * V') :
    Phases.cls e = Phases.cls e' := by
  have hWW : V * (Vᴴ * V') = V' := by
    rw [← Matrix.mul_assoc, hr, Matrix.mul_assoc, hV', Matrix.mul_one]
  refine Phases.cls_iso (W := Vᴴ * V') ⟨?_, ?_, fun i => ?_, fun x => ?_, fun x => ?_⟩
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hWW, hV']
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc V',
      ← hr, Matrix.mul_assoc V, hV, Matrix.mul_one, hV]
  all_goals refine Rep.isometry_cancel hV ?_
  · rw [← Matrix.mul_assoc, hWW, he', ← Matrix.mul_assoc, he, Matrix.mul_assoc, ← cj_mul, hWW]
  · rw [← Matrix.mul_assoc, hWW, hA', ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hWW]
  · rw [← Matrix.mul_assoc, hWW, hB', ← Matrix.mul_assoc, hB, Matrix.mul_assoc, hWW]

namespace Morita

section Projection

variable (R : Rep (G.dbl g) n)

/-- The involution `i S Γ`. -/
noncomputable def grading : Matrix n n ℂ :=
  Complex.I • (R.U (Sum.inr false) * R.U (Sum.inr true))

/-- The added generators are Hermitian. -/
theorem conjTranspose_inr (b : Bool) : (R.U (Sum.inr b))ᴴ = R.U (Sum.inr b) := by
  have h : R.U (Sum.inr b) * R.U (Sum.inr b) = 1 := by simpa using R.sq_mul (Sum.inr b)
  calc (R.U (Sum.inr b))ᴴ = (R.U (Sum.inr b))ᴴ * (R.U (Sum.inr b) * R.U (Sum.inr b)) := by
        rw [h, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, R.unitary (Sum.inr b), Matrix.one_mul]

/-- The added generators are involutions. -/
theorem inr_mul_self (b : Bool) : R.U (Sum.inr b) * R.U (Sum.inr b) = 1 := by
  simpa using R.sq_mul (Sum.inr b)

/-- The added generators anticommute. -/
theorem inr_anticomm :
    R.U (Sum.inr true) * R.U (Sum.inr false) = -(R.U (Sum.inr false) * R.U (Sum.inr true)) := by
  simpa using R.comm (Sum.inr true) (Sum.inr false)

theorem grading_mul_self : grading R * grading R = 1 := by
  rw [grading, smul_mul_smul_comm, Complex.I_mul_I, Matrix.mul_assoc,
    ← Matrix.mul_assoc (R.U (Sum.inr true)), inr_anticomm, Matrix.neg_mul, Matrix.mul_assoc,
    inr_mul_self R true, Matrix.mul_one, Matrix.mul_neg, inr_mul_self R false]
  module

theorem isHermitian_grading : (grading R).IsHermitian := by
  rw [IsHermitian, grading, conjTranspose_smul, conjTranspose_mul, conjTranspose_inr,
    conjTranspose_inr, inr_anticomm, Complex.star_def, Complex.conj_I]
  module

/-- The projection removed in the reduction. -/
noncomputable def proj : Matrix n n ℂ := (1 / 2 : ℂ) • (1 + grading R)

theorem isHermitian_proj : (proj R).IsHermitian := by
  rw [IsHermitian, proj, conjTranspose_smul, conjTranspose_add, conjTranspose_one,
    (isHermitian_grading R).eq]
  simp

theorem proj_mul_self : proj R * proj R = proj R := by
  rw [proj, smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul,
    Matrix.one_mul, Matrix.mul_one, grading_mul_self]
  module

/-- The projection commutes with the old generators. -/
theorem comm_proj (i : G.ι) :
    R.U (Sum.inl i) * cj (G.anti i) (proj R) = proj R * R.U (Sum.inl i) := by
  have hΓ : R.U (Sum.inl i) * cj (G.anti i) (R.U (Sum.inr true)) =
      sgn (g i) • (R.U (Sum.inr true) * R.U (Sum.inl i)) := by
    simpa using R.comm (Sum.inl i) (Sum.inr true)
  have hS : R.U (Sum.inl i) * cj (G.anti i) (R.U (Sum.inr false)) =
      sgn (g i * G.phi i) • (R.U (Sum.inr false) * R.U (Sum.inl i)) := by
    simpa using R.comm (Sum.inl i) (Sum.inr false)
  have hI : (bif G.anti i then (starRingEnd ℂ) Complex.I else Complex.I) *
      sgn (g i * G.phi i) * sgn (g i) = Complex.I := by
    rcases Int.units_eq_one_or (g i) with h | h <;> cases hb : G.anti i <;>
      simp [h, hb, Symm.phi]
  have hgr : R.U (Sum.inl i) * cj (G.anti i) (grading R) = grading R * R.U (Sum.inl i) := by
    rw [grading, cj_smul, Matrix.mul_smul, cj_mul, ← Matrix.mul_assoc, hS, Matrix.smul_mul,
      Matrix.mul_assoc, hΓ, Matrix.mul_smul, ← Matrix.mul_assoc, smul_smul, smul_smul, hI,
      Matrix.smul_mul]
  rw [proj, cj_smul, cj_add, cj_one, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hgr,
    Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul]
  cases G.anti i <;> simp [Complex.conj_ofNat]

/-- The first involution exchanges the range of the projection with its complement. -/
theorem inr_true_proj :
    proj R * R.U (Sum.inr true) = R.U (Sum.inr true) * (1 - proj R) := by
  have h : grading R * R.U (Sum.inr true) = -(R.U (Sum.inr true) * grading R) := by
    rw [grading, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc (R.U (Sum.inr true)),
      inr_anticomm, Matrix.neg_mul, smul_neg, neg_neg]
  rw [proj, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, h, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one]
  module

/-- The projection commutes with an equivariant Hamiltonian. -/
theorem ham_proj {H : X → Matrix n n ℂ} (h : IsHam R (dblAct g τ) H) (x : X) :
    H x * proj R = proj R * H x := by
  have e : ∀ b, R.U (Sum.inr b) * H x = -(H x * R.U (Sum.inr b)) := fun b => by
    simpa [EquivAt, dblAct] using h.equiv (Sum.inr b) x
  have hgr : grading R * H x = H x * grading R := by
    rw [grading, Matrix.smul_mul, Matrix.mul_assoc, e, Matrix.mul_neg, ← Matrix.mul_assoc, e,
      Matrix.neg_mul, neg_neg, Matrix.mul_smul, Matrix.mul_assoc]
  rw [proj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hgr, Matrix.mul_one,
    Matrix.one_mul]

/-- The projection is natural. -/
theorem proj_nat (S : Rep (G.dbl g) m) {W : Matrix n m ℂ}
    (h : ∀ i, W * S.U i = R.U i * cj ((G.dbl g).anti i) W) : W * proj S = proj R * W := by
  have h' : ∀ b, W * S.U (Sum.inr b) = R.U (Sum.inr b) * W := fun b => by
    simpa using h (Sum.inr b)
  rw [proj, proj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_one, grading, grading, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, h',
    Matrix.mul_assoc, h', ← Matrix.mul_assoc]

/-- The dimension of the range of the projection. -/
noncomputable def dim : ℕ :=
  (Point.exists_isometry (isHermitian_proj R) (proj_mul_self R)).choose

/-- An isometry onto the range of the projection. -/
noncomputable def incl : Matrix n (Fin (dim R)) ℂ :=
  (Point.exists_isometry (isHermitian_proj R) (proj_mul_self R)).choose_spec.choose

theorem incl_isometry : (incl R)ᴴ * incl R = 1 :=
  (Point.exists_isometry (isHermitian_proj R) (proj_mul_self R)).choose_spec.choose_spec.1

theorem incl_mul : incl R * (incl R)ᴴ = proj R :=
  (Point.exists_isometry (isHermitian_proj R) (proj_mul_self R)).choose_spec.choose_spec.2

/-- The representation on the range of the projection. -/
noncomputable def reduceRep : Rep G (Fin (dim R)) :=
  let R' : Rep G n :=
    { U := fun i => R.U (Sum.inl i)
      unitary := fun i => R.unitary _
      sq_mul := fun i => R.sq_mul (Sum.inl i)
      comm := fun i j => R.comm (Sum.inl i) (Sum.inl j) }
  R'.restrict (incl R) (incl_isometry R) _ fun i => Point.mul_restrictU (R := R') (incl_isometry R)
    (fun i => by rw [incl_mul]; exact comm_proj R i) i

theorem incl_reduceRep (i : G.ι) :
    incl R * (reduceRep R).U i = R.U (Sum.inl i) * cj (G.anti i) (incl R) :=
  Point.mul_restrictU (R :=
    { U := fun i => R.U (Sum.inl i)
      unitary := fun i => R.unitary _
      sq_mul := fun i => R.sq_mul (Sum.inl i)
      comm := fun i j => R.comm (Sum.inl i) (Sum.inl j) }) (incl_isometry R)
    (fun i => by rw [incl_mul]; exact comm_proj R i) i

theorem incl_compression {H : X → Matrix n n ℂ} (h : IsHam R (dblAct g τ) H) (x : X) :
    incl R * ((incl R)ᴴ * H x * incl R) = H x * incl R :=
  Point.mul_compression (incl_isometry R) (by rw [incl_mul]; exact ham_proj R h x)

/-- The compressed Hamiltonian. -/
theorem isHam_reduce {H : X → Matrix n n ℂ} (h : IsHam R (dblAct g τ) H) :
    IsHam (reduceRep R) τ fun x => (incl R)ᴴ * H x * incl R := by
  have hW := incl_isometry R
  refine ⟨(continuous_const.matrix_mul h.continuous).matrix_mul continuous_const,
    fun x => isHermitian_of_intertwine hW (incl_compression R h x) (h.herm x),
    fun x => isUnit_of_intertwine hW (incl_compression R h x) (h.unit x), fun i x => ?_⟩
  apply Rep.isometry_cancel hW
  have he : R.U (Sum.inl i) * cj (G.anti i) (H x) =
      sgn (G.c i) • (H (τ i x) * R.U (Sum.inl i)) := by
    simpa [EquivAt, dblAct] using h.equiv (Sum.inl i) x
  rw [← Matrix.mul_assoc, incl_reduceRep, Matrix.mul_assoc, ← cj_mul, incl_compression R h, cj_mul,
    ← Matrix.mul_assoc, he, Matrix.mul_smul, ← Matrix.mul_assoc (incl R), incl_compression R h,
    Matrix.mul_assoc (H (τ i x)) (incl R), incl_reduceRep, Matrix.smul_mul, Matrix.mul_assoc]

end Projection

/-- The reduced pair. -/
@[simps]
noncomputable def reduceData (d : Data (G.dbl g) (dblAct g τ) Y n) :
    Data G τ Y (Fin (dim d.rep)) where
  rep := reduceRep d.rep
  H x := (incl d.rep)ᴴ * d.H x * incl d.rep
  H₀ x := (incl d.rep)ᴴ * d.H₀ x * incl d.rep
  ham := isHam_reduce _ d.ham
  ham₀ := isHam_reduce _ d.ham₀
  eqOn x hx := by simp only [d.eqOn hx]

/-- The class of the reduced pair is computed by any isometry onto the range. -/
theorem cls_reduceData (d : Data (G.dbl g) (dblAct g τ) Y n) {V : Matrix n k ℂ}
    (hV : Vᴴ * V = 1) (hr : V * Vᴴ = proj d.rep) (e : Data G τ Y k)
    (he : ∀ i, V * e.rep.U i = d.rep.U (Sum.inl i) * cj (G.anti i) V)
    (hA : ∀ x, V * e.H x = d.H x * V) (hB : ∀ x, V * e.H₀ x = d.H₀ x * V) :
    Phases.cls (reduceData d) = Phases.cls e :=
  Phases.cls_eq_of_range (incl_isometry d.rep) hV ((incl_mul _).trans hr.symm)
    (R := fun i => d.rep.U (Sum.inl i)) (incl_reduceRep d.rep) he
    (incl_compression _ d.ham) hA (incl_compression _ d.ham₀) hB

/-- The doubled representation. -/
noncomputable def dblRep (g : G.ι → ℤˣ) (R : Rep G n) : Rep (G.dbl g) (n ⊕ n) where
  U := Sum.elim (fun i => fromBlocks (R.U i) 0 0 (sgn (g i) • R.U i)) fun b =>
    bif b then fromBlocks 0 1 1 0 else fromBlocks 0 (-(Complex.I • 1)) (Complex.I • 1) 0
  unitary := by
    rintro (i | b)
    · simp [fromBlocks_conjTranspose, fromBlocks_multiply, R.unitary,
        smul_smul, conjTranspose_smul]
    · cases b <;> simp [fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_smul,
        smul_smul]
  sq_mul := by
    rintro (i | b)
    · rcases Int.units_eq_one_or (g i) with h | h <;>
        simp [h, cj_fromBlocks, cj_neg, fromBlocks_multiply, R.sq_mul, fromBlocks_smul,
          ← fromBlocks_one]
    · cases b <;> simp [fromBlocks_multiply, smul_smul,
        ← fromBlocks_one]
  comm := by
    rintro (i | b) (j | b')
    · rcases Int.units_eq_one_or (g i) with h | h <;>
        rcases Int.units_eq_one_or (g j) with h' | h' <;>
          simp [h, h', cj_fromBlocks, cj_neg, fromBlocks_multiply, R.comm i j, fromBlocks_smul,
]
    · rcases Int.units_eq_one_or (g i) with h | h <;> cases b' <;> cases hb : G.anti i <;>
        simp [h, hb, Symm.phi, cj_fromBlocks, fromBlocks_multiply, cj_smul,
          cj_neg, fromBlocks_neg]
    · rcases Int.units_eq_one_or (g j) with h | h <;> cases b <;> cases hb : G.anti j <;>
        simp [h, hb, Symm.phi, cj_fromBlocks, fromBlocks_multiply, cj_smul,
          cj_neg, fromBlocks_neg]
    · cases b <;> cases b' <;>
        simp [fromBlocks_multiply, fromBlocks_neg]

/-- The grading of a doubled representation. -/
theorem proj_dblRep (R : Rep G n) : proj (dblRep g R) = fromBlocks 1 0 0 0 := by
  simp only [proj, grading, dblRep, Sum.elim_inr, cond_false, cond_true, fromBlocks_multiply,
    Matrix.mul_zero, Matrix.mul_one, zero_add,
    add_zero, ← fromBlocks_one (l := n) (m := n), fromBlocks_smul, fromBlocks_add, smul_neg,
    smul_zero,
    smul_smul, Complex.I_mul_I, neg_smul, one_smul, neg_neg]
  congr 1
  · module
  · module

/-- The doubled Hamiltonian. -/
theorem isHam_dbl {R : Rep G n} {H : X → Matrix n n ℂ} (h : IsHam R τ H) :
    IsHam (dblRep g R) (dblAct g τ) fun x => fromBlocks (H x) 0 0 (-H x) where
  continuous := h.continuous.matrix_fromBlocks continuous_const continuous_const h.continuous.neg
  herm x := (h.herm x).fromBlocks (by simp) (h.herm x).neg
  unit x := by
    rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁]
    exact ((isUnit_iff_isUnit_det _).1 (h.unit x)).mul ((isUnit_iff_isUnit_det _).1 (h.unit x).neg)
  equiv := by
    rintro (i | b) x
    · have := h.equiv i x
      simp only [EquivAt] at this ⊢
      simp [dblRep, dblAct, cj_fromBlocks, fromBlocks_multiply, fromBlocks_smul, cj_neg, this,
        smul_smul, mul_comm]
    · cases b <;>
        simp [EquivAt, dblRep, dblAct, fromBlocks_multiply, fromBlocks_neg,
]

/-- The doubled pair. -/
@[simps]
noncomputable def dblData (g : G.ι → ℤˣ) (d : Data G τ Y n) :
    Data (G.dbl g) (dblAct g τ) Y (n ⊕ n) where
  rep := dblRep g d.rep
  H x := fromBlocks (d.H x) 0 0 (-d.H x)
  H₀ x := fromBlocks (d.H₀ x) 0 0 (-d.H₀ x)
  ham := isHam_dbl d.ham
  ham₀ := isHam_dbl d.ham₀
  eqOn x hx := by simp only [d.eqOn hx]

/-- Reduction of phases. -/
noncomputable def reduce : Phases (G.dbl g) (dblAct g τ) Y →+ Phases G τ Y :=
  Phases.lift (fun d => Phases.cls (reduceData d))
    (fun {k l _ _ _ _ d d'} W h => by
      have hW : W * incl d'.rep * (W * incl d'.rep)ᴴ = proj d.rep := by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (incl d'.rep), incl_mul,
          ← Matrix.mul_assoc, proj_nat _ _ h.rep, Matrix.mul_assoc, h.coisometry, Matrix.mul_one]
      refine cls_reduceData d ?_ hW (reduceData d') (fun i => ?_) (fun x => ?_) fun x => ?_
      · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, h.isometry, Matrix.one_mul,
          incl_isometry]
      · have hr : W * d'.rep.U (Sum.inl i) = d.rep.U (Sum.inl i) * cj (G.anti i) W :=
          h.rep (Sum.inl i)
        rw [reduceData_rep, Matrix.mul_assoc, incl_reduceRep, ← Matrix.mul_assoc, hr,
          Matrix.mul_assoc, ← cj_mul]
      · rw [reduceData_H, Matrix.mul_assoc W, incl_compression _ d'.ham, ← Matrix.mul_assoc W,
          h.ham, Matrix.mul_assoc]
      · rw [reduceData_H₀, Matrix.mul_assoc W, incl_compression _ d'.ham₀, ← Matrix.mul_assoc W,
          h.ham₀, Matrix.mul_assoc])
    (fun d h => Phases.cls_eq_zero _ (funext fun x => by simp [h]))
    (fun d d' => by
      rw [← Phases.cls_sum]
      have hp : proj (d.rep.sum d'.rep) = fromBlocks (proj d.rep) 0 0 (proj d'.rep) := by
        simp [proj, grading, Rep.sum, fromBlocks_multiply, fromBlocks_smul, fromBlocks_add,
          ← fromBlocks_one]
      refine cls_reduceData _ (V := fromBlocks (incl d.rep) 0 0 (incl d'.rep)) ?_ ?_ _
        (fun i => ?_) (fun x => ?_) fun x => ?_
      · simp [fromBlocks_conjTranspose, fromBlocks_multiply, incl_isometry]
      · simp [fromBlocks_conjTranspose, fromBlocks_multiply, incl_mul, hp]
      · simp [Rep.sum, cj_fromBlocks, fromBlocks_multiply, incl_reduceRep]
      · simp [fromBlocks_multiply, incl_compression _ d.ham, incl_compression _ d'.ham]
      · simp [fromBlocks_multiply, incl_compression _ d.ham₀, incl_compression _ d'.ham₀])
    fun {k _ _} P =>
      Phases.cls_homotopy
        ({ rep := reduceRep P.rep
           H := fun p => (incl P.rep)ᴴ * P.H p * incl P.rep
           H₀ := fun p => (incl P.rep)ᴴ * P.H₀ p * incl P.rep
           ham := isHam_reduce (τ := cylinderAct τ) _ (by
             rw [dblAct_cylinder]; exact P.ham)
           ham₀ := isHam_reduce (τ := cylinderAct τ) _ (by
             rw [dblAct_cylinder]; exact P.ham₀)
           eqOn := fun p hp => by simp only [P.eqOn hp] } :
          Data G (cylinderAct τ) (Y ×ˢ Set.univ) (Fin (dim P.rep)))

/-- Doubling of phases. -/
noncomputable def double (g : G.ι → ℤˣ) : Phases G τ Y →+ Phases (G.dbl g) (dblAct g τ) Y :=
  Phases.lift (fun d => Phases.cls (dblData g d))
    (fun {k l _ _ _ _ d d'} W h => Phases.cls_iso (W := fromBlocks W 0 0 W)
      { isometry := by simp [fromBlocks_conjTranspose, fromBlocks_multiply, h.isometry]
        coisometry := by simp [fromBlocks_conjTranspose, fromBlocks_multiply, h.coisometry]
        rep := by
          rintro (i | b)
          · simp [dblRep, cj_fromBlocks, fromBlocks_multiply, h.rep i, Matrix.smul_mul,
              Matrix.mul_smul]
          · cases b <;> simp [dblRep, fromBlocks_multiply, Matrix.mul_smul, Matrix.smul_mul]
        ham := fun x => by simp [fromBlocks_multiply, h.ham x]
        ham₀ := fun x => by simp [fromBlocks_multiply, h.ham₀ x] })
    (fun d h => Phases.cls_eq_zero _ (funext fun x => by simp [h]))
    (fun {k l _ _ _ _} d d' => by
      rw [← Phases.cls_sum, ← Phases.cls_reindex _ (Equiv.sumSumSumComm k l k l)]
      congr 1
      simp only [dblData, Data.reindex, Data.sum, Data.mk.injEq]
      refine ⟨Rep.ext (funext fun i => ?_), funext fun x => ?_, funext fun x => ?_⟩
      · rcases i with i | b
        · ext (⟨a | a⟩ | ⟨a | a⟩) (⟨c | c⟩ | ⟨c | c⟩) <;>
            simp [dblRep, Rep.sum, Rep.reindex, Equiv.sumSumSumComm]
        · cases b <;> ext (⟨a | a⟩ | ⟨a | a⟩) (⟨c | c⟩ | ⟨c | c⟩) <;>
            simp [dblRep, Rep.sum, Rep.reindex, Equiv.sumSumSumComm, Matrix.one_apply]
      · ext (⟨a | a⟩ | ⟨a | a⟩) (⟨c | c⟩ | ⟨c | c⟩) <;> simp [Equiv.sumSumSumComm]
      · ext (⟨a | a⟩ | ⟨a | a⟩) (⟨c | c⟩ | ⟨c | c⟩) <;> simp [Equiv.sumSumSumComm])
    fun {k _ _} P => by
      have ha : ∀ {H : X × I → Matrix k k ℂ}, IsHam P.rep (cylinderAct τ) H →
          IsHam (dblRep g P.rep) (cylinderAct (dblAct g τ))
            fun p => fromBlocks (H p) 0 0 (-H p) := fun h => by
        rw [← dblAct_cylinder]; exact isHam_dbl h
      exact Phases.cls_homotopy
        ({ rep := dblRep g P.rep
           H := fun p => fromBlocks (P.H p) 0 0 (-P.H p)
           H₀ := fun p => fromBlocks (P.H₀ p) 0 0 (-P.H₀ p)
           ham := ha P.ham
           ham₀ := ha P.ham₀
           eqOn := fun p hp => by simp only [P.eqOn hp] } :
          Data (G.dbl g) (cylinderAct (dblAct g τ)) (Y ×ˢ Set.univ) (k ⊕ k))

/-- The reduction of a class. -/
theorem reduce_cls (d : Data (G.dbl g) (dblAct g τ) Y n) :
    reduce (Phases.cls d) = Phases.cls (reduceData d) :=
  Phases.lift_cls _ _ _ _ _ d

/-- The doubling of a class. -/
theorem double_cls (d : Data G τ Y n) : double g (Phases.cls d) = Phases.cls (dblData g d) :=
  Phases.lift_cls _ _ _ _ _ d

/-- Two anticommuting involutions that anticommute with the Hamiltonian can be removed. -/
noncomputable def equiv (g : G.ι → ℤˣ) : Phases (G.dbl g) (dblAct g τ) Y ≃+ Phases G τ Y :=
  AddMonoidHom.toAddEquiv reduce (double g)
    (Phases.hom_ext fun {k} d => by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, reduce_cls, double_cls]
      set V := incl d.rep
      set Γ := d.rep.U (Sum.inr true)
      have hV : Vᴴ * V = 1 := incl_isometry _
      have hP : proj d.rep * V = V := by
        rw [← incl_mul, Matrix.mul_assoc, hV, Matrix.mul_one]
      have hΓΓ : Γ * Γ = 1 := inr_mul_self _ _
      have hPΓ : proj d.rep * (Γ * V) = 0 := by
        rw [← Matrix.mul_assoc, inr_true_proj, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hP,
          sub_self, Matrix.mul_zero]
      have horth : Vᴴ * (Γ * V) = 0 := by
        calc Vᴴ * (Γ * V) = Vᴴ * (proj d.rep * (Γ * V)) := by
              rw [← incl_mul, Matrix.mul_assoc V, ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
          _ = 0 := by rw [hPΓ, Matrix.mul_zero]
      have horth' : (Γ * V)ᴴ * V = 0 := by
        rw [← conjTranspose_conjTranspose V, ← conjTranspose_mul, conjTranspose_conjTranspose,
          horth, conjTranspose_zero]
      have hSV : d.rep.U (Sum.inr false) * V = Complex.I • (Γ * V) := by
        have h : grading d.rep * V = V := by
          have h2 : grading d.rep = (2 : ℂ) • proj d.rep - 1 := by rw [proj]; module
          rw [h2, Matrix.sub_mul, Matrix.smul_mul, hP, Matrix.one_mul]; module
        calc d.rep.U (Sum.inr false) * V
            = Γ * Γ * (d.rep.U (Sum.inr false) * V) := by rw [hΓΓ]; simp
          _ = Complex.I • (Γ * (grading d.rep * V)) := by
              rw [grading, Matrix.mul_assoc Γ Γ, ← Matrix.mul_assoc Γ (d.rep.U (Sum.inr false)) V,
                inr_anticomm,
                Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, Matrix.neg_mul,
                Matrix.mul_neg]
              module
          _ = _ := by rw [h]
      refine (Phases.cls_iso (W := fromCols V (Γ * V)) ?_).symm
      refine ⟨?_, ?_, ?_, fun x => ?_, fun x => ?_⟩
      · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols, hV, horth,
          horth']
        rw [conjTranspose_mul, conjTranspose_inr, Matrix.mul_assoc, ← Matrix.mul_assoc Γ, hΓΓ,
          Matrix.one_mul, hV, fromBlocks_one]
      · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
          conjTranspose_mul, conjTranspose_inr, Matrix.mul_assoc Γ, ← Matrix.mul_assoc V,
          incl_mul, inr_true_proj, ← Matrix.mul_assoc, hΓΓ, Matrix.one_mul]
        abel
      · rintro (i | b)
        · have hg : d.rep.U (Sum.inl i) * cj (G.anti i) Γ =
              sgn (g i) • (Γ * d.rep.U (Sum.inl i)) := by
            simpa using d.rep.comm (Sum.inl i) (Sum.inr true)
          have hcj : cj (G.anti i) (fromCols V (Γ * V)) =
              fromCols (cj (G.anti i) V) (cj (G.anti i) (Γ * V)) := by
            cases G.anti i
            · rfl
            · ext a (c | c) <;> rfl
          simp only [dblData_rep, dblRep, Sum.elim_inl, Symm.dbl_anti, reduceData_rep]
          rw [hcj, fromCols_mul_fromBlocks, Matrix.mul_fromCols]
          simp [incl_reduceRep, cj_mul, V, ← Matrix.mul_assoc, hg, Matrix.mul_smul,
            Matrix.smul_mul]
          rw [Matrix.mul_assoc, incl_reduceRep, Matrix.mul_assoc]
        · have hSΓ : d.rep.U (Sum.inr false) * (Γ * V) = -(Complex.I • V) := by
            have h' : d.rep.U (Sum.inr false) * Γ = -(Γ * d.rep.U (Sum.inr false)) := by
              rw [inr_anticomm, neg_neg]
            rw [← Matrix.mul_assoc, h', Matrix.neg_mul, Matrix.mul_assoc, hSV, Matrix.mul_smul,
              ← Matrix.mul_assoc, hΓΓ, Matrix.one_mul]
          cases b <;>
            simp only [dblData_rep, dblRep, Sum.elim_inr, cond_false, cond_true, Symm.dbl_anti,
              cj_false, fromCols_mul_fromBlocks, Matrix.mul_fromCols, Matrix.mul_zero, zero_add,
              add_zero, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one]
          · rw [hSV, hSΓ]
          · rw [← Matrix.mul_assoc Γ, hΓΓ, Matrix.one_mul]
      · have hh : Γ * d.H x = -(d.H x * Γ) := by
          simpa [EquivAt, dblAct] using d.ham.equiv (Sum.inr true) x
        simp only [dblData_H, reduceData_H, fromCols_mul_fromBlocks, Matrix.mul_fromCols,
          Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg, V, incl_compression _ d.ham x]
        rw [Matrix.mul_assoc Γ, incl_compression _ d.ham x, ← Matrix.mul_assoc Γ, hh,
          Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      · have hh : Γ * d.H₀ x = -(d.H₀ x * Γ) := by
          simpa [EquivAt, dblAct] using d.ham₀.equiv (Sum.inr true) x
        simp only [dblData_H₀, reduceData_H₀, fromCols_mul_fromBlocks, Matrix.mul_fromCols,
          Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg, V, incl_compression _ d.ham₀ x]
        rw [Matrix.mul_assoc Γ, incl_compression _ d.ham₀ x, ← Matrix.mul_assoc Γ, hh,
          Matrix.neg_mul, neg_neg, Matrix.mul_assoc])
    (Phases.hom_ext fun {k} d => by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, reduce_cls, double_cls]
      refine cls_reduceData _ (V := fromRows (1 : Matrix (Fin k) (Fin k) ℂ) 0) ?_ ?_ _
        (fun i => ?_) (fun x => ?_) fun x => ?_
      · simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
      · rw [dblData_rep, proj_dblRep]
        ext (a | a) (c | c) <;> simp [Matrix.mul_apply, Matrix.one_apply]
      · cases hb : G.anti i <;>
          simp [dblRep, cj, fromRows_mul, fromBlocks_mul_fromRows, fromRows_map]
      · simp [fromRows_mul, fromBlocks_mul_fromRows]
      · simp [fromRows_mul, fromBlocks_mul_fromRows])

end Morita

end FreeFermion
