/-
The closed formulas for the differential of a knot in braid position.
-/
import Canon.Lemmas.KnotContact.ClosedBraidChords
import Canon.Lemmas.KnotContact.SliceGauge
import Canon.Lemmas.NgDGA.KnotDifferential
import Canon.Lemmas.NgDGA.StableTame

/-!
# The closed formulas for a knot in braid position

For the closure of a braid, the differential of the Reeb chords of the conormal lift has closed
formulas in matrices.  They determine the differential, and the algebra that they give is stably
tame isomorphic to Ng's at `U = V = 1`, once the signs of both variables are changed.

## Main results

* `KnotContact.IsClosedBraidDifferential`: the closed formulas.
* `KnotContact.existsUnique_isClosedBraidDifferential`: exactly one differential satisfies them.
* `KnotContact.isStableTameIsomorphic_closedBraidDifferential`: the comparison with Ng's.
-/

noncomputable section

namespace KnotContact

open NgDGA Matrix

variable {R : Type*} [CommRing R]

namespace ClosedBraidChord

variable {ι : Type*}

/-- The chords `e`, as a matrix. -/
def matE (R : Type*) [CommRing R] (ι : Type*) : Matrix ι ι (FreeAlgebra R (ClosedBraidChord ι)) :=
  of fun i j => FreeAlgebra.ι R (.e i j)

/-- The chords `e` have degree `2`. -/
theorem matHomog_matE : MatHomog degree 2 (matE R ι) :=
  fun i j => ι_mem_homog degree (ClosedBraidChord.e i j)

variable [Fintype ι]

/-- The map that multiplies the matrix of the chords `e` by a matrix of cords on the right. -/
def mulRight (M : Matrix ι ι (CordAlg R ι)) :
    FreeAlgebra R (ClosedBraidChord ι) →ₐ[R] FreeAlgebra R (ClosedBraidChord ι) :=
  FreeAlgebra.lift R fun
    | .e i j => (matE R ι * M.map ofCord) i j
    | g => FreeAlgebra.ι R g

/-- It fixes the cords. -/
theorem mulRight_ofCord (M : Matrix ι ι (CordAlg R ι)) (x : CordAlg R ι) :
    mulRight M (ofCord x) = ofCord x := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 p => simp [mulRight]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- Its value on the chords `e`. -/
theorem map_matE_mulRight (M : Matrix ι ι (CordAlg R ι)) :
    (matE R ι).map (mulRight M) = matE R ι * M.map ofCord := by
  ext i j; simp [matE, mulRight]

/-- Two multiplications one after the other. -/
theorem mulRight_mul (M N : Matrix ι ι (CordAlg R ι)) :
    mulRight M * mulRight N = mulRight (M * N) := by
  ext g
  cases g with
  | e i j =>
    have h : (matE R ι * N.map ofCord).map (mulRight M) = matE R ι * (M * N).map ofCord := by
      have hN : (N.map ofCord).map (mulRight M) = N.map ofCord := by
        ext i j; simp [mulRight_ofCord]
      rw [Matrix.map_mul, map_matE_mulRight, hN, Matrix.map_mul, Matrix.mul_assoc]
    simpa [mulRight] using congrFun (congrFun h i) j
  | _ => simp [mulRight]

variable [DecidableEq ι]

/-- Multiplication by the identity matrix. -/
theorem mulRight_one : mulRight (1 : Matrix ι ι (CordAlg R ι)) = 1 := by
  ext g
  cases g <;> simp [mulRight, matE]

/-- Multiplication by the matrix of a crossing is tame. -/
theorem mulRight_swapMat_mem_tame {p q : ι} (hpq : p ≠ q) (z : CordAlg R ι) :
    mulRight (swapMat p q z) ∈ tame R degree := by
  let P : FreeAlgebra R (ClosedBraidChord ι) →ₐ[R] FreeAlgebra R (ClosedBraidChord ι) :=
    FreeAlgebra.lift R fun
      | .e i j => FreeAlgebra.ι R (.e i (Equiv.swap p q j))
      | g => FreeAlgebra.ι R g
  let K : FreeAlgebra R (ClosedBraidChord ι) →ₐ[R] FreeAlgebra R (ClosedBraidChord ι) :=
    FreeAlgebra.lift R fun
      | .e i j => FreeAlgebra.ι R (.e i j) -
          if j = q then FreeAlgebra.ι R (.e i p) * ofCord z else 0
      | g => FreeAlgebra.ι R g
  have hP : P ∈ tame R degree := by
    let f : ClosedBraidChord ι → ClosedBraidChord ι
      | .e i j => .e i (Equiv.swap p q j)
      | g => g
    have hf : ∀ g, f (f g) = g := fun g => by cases g <;> simp [f]
    refine IsPermMap.mem_tame ⟨⟨f, f, hf, hf⟩, fun g => by cases g <;> rfl, fun g => ?_⟩
    cases g <;> simp [P, f]
  have hK : K ∈ tame R degree := by
    refine mem_tame_of_triangular (fun | .e _ j => if j = q then 1 else 0 | _ => 0) (fun g => ?_)
      fun g => ?_
    · cases g with
      | e i j =>
        have h := mul_mem_homog (ι_mem_homog (R := R) degree (ClosedBraidChord.e i p))
          (ofCord_mem_homog z)
        simp only [K, FreeAlgebra.lift_ι_apply]
        refine sub_mem (ι_mem_homog degree (ClosedBraidChord.e i j)) ?_
        split_ifs
        · exact h
        · exact zero_mem _
      | a x => simpa [K] using ι_mem_homog (R := R) degree (ClosedBraidChord.a x)
      | b x => simpa [K] using ι_mem_homog (R := R) degree (ClosedBraidChord.b x)
      | c i j => simpa [K] using ι_mem_homog (R := R) degree (ClosedBraidChord.c i j)
    · refine ⟨1, ?_⟩
      cases g with
      | e i j =>
        by_cases hj : j = q
        · have hz : ofCord z ∈ below R
              (fun | .e _ j => if j = q then 1 else 0 | _ => 0 : ClosedBraidChord ι → ℕ) 1 := by
            induction z using FreeAlgebra.induction with
            | grade0 c => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
            | grade1 x => rw [ofCord_ι]; exact ι_mem_below one_pos
            | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
            | add a b ha hb => rw [map_add]; exact add_mem ha hb
          simp only [K, FreeAlgebra.lift_ι_apply, hj, if_true, Units.val_one, one_smul,
            sub_sub_cancel_left]
          exact neg_mem (mul_mem (ι_mem_below (by simp [hpq])) hz)
        · simp [K, hj]
      | _ => simp [K]
  have h : mulRight (swapMat p q z) = K * P := by
    ext g
    cases g with
    | e i j =>
      have hj : Equiv.swap p q j = q ↔ j = p := by
        rw [← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_right]
      simp [mulRight, K, P, swapMat_map, mul_swapMat_apply, matE, hj]
    | _ => simp [mulRight, K, P]
  rw [h]
  exact mul_mem hK hP

/-- Multiplication by the right matrix of a braid is tame. -/
theorem mulRight_braidTwist_mem_tame {n : ℕ} (β : Braid.BraidGroup n)
    (φ : CordAlg R (Fin n) →ₐ[R] CordAlg R (Fin n)) :
    mulRight ((braidTwist R n β : Twist R (Fin n)).R'.map φ) ∈ tame R degree := by
  induction β using braid_induction generalizing φ with
  | h1 =>
    rw [map_one, Units.val_one, Twist.one_R', Matrix.map_one _ (map_zero _) (map_one _),
      mulRight_one]
    exact one_mem _
  | hmul a b ha hb =>
    rw [map_mul, Units.val_mul, Twist.mul_R', Matrix.map_mul, Matrix.map_map, ← mulRight_mul]
    exact mul_mem (ha φ) (hb (φ.comp (braidTwist R n a : Twist R (Fin n)).φ))
  | hσ i =>
    rw [braidTwist_σ, swapTwist, swapMat_map]
    exact mulRight_swapMat_mem_tame (by simp [Fin.ext_iff]) _
  | hσ' i =>
    rw [braidTwist_σ_inv, swapTwist, swapMat_map]
    exact mulRight_swapMat_mem_tame (by simp [Fin.ext_iff]) _

/-! ### The algebra of a twist and the closed formulas -/

section ClosedFormula

/-- Units of the ring as a diagonal matrix. -/
def diagUnits (v : ι → Rˣ) : Matrix ι ι (FreeAlgebra R (ClosedBraidChord ι)) :=
  diagonal fun i => algebraMap R _ (v i : R)

omit [Fintype ι] in
/-- The entries are constants, hence cords. -/
theorem diagUnits_eq (v : ι → Rˣ) :
    diagUnits v = (diagonal fun i => algebraMap R (CordAlg R ι) (v i)).map ofCord := by
  rw [Matrix.diagonal_map (map_zero _)]
  simp [diagUnits]

/-- The inverse of the diagonal matrix. -/
theorem diagUnits_mul_inv (v : ι → Rˣ) : diagUnits v * diagUnits v⁻¹ = 1 := by
  simp [diagUnits, ← map_mul]

/-- A matrix between the diagonal matrix and its inverse. -/
theorem diagUnits_mul_mul_inv_apply (v : ι → Rˣ)
    (X : Matrix ι ι (FreeAlgebra R (ClosedBraidChord ι))) (i j : ι) :
    (diagUnits v * X * diagUnits v⁻¹) i j = (v i * (v j)⁻¹) • X i j := by
  simp [diagUnits, Algebra.algebraMap_eq_smul_one, Units.smul_def, smul_smul, mul_comm]

variable (v : ι → Rˣ) (t : Twist R ι)

/-- The change of generators from the algebra of a twist to the closed formulas. -/
def rescaleMap : FreeAlgebra R (ClosedBraidChord ι) →ₐ[R] FreeAlgebra R (ClosedBraidChord ι) :=
  mulRight t.R' * FreeAlgebra.lift R fun
    | .a p => FreeAlgebra.ι R (.a p)
    | .b p => (-(v p.1.1 * (v p.1.2)⁻¹) : Rˣ) • FreeAlgebra.ι R (.b p)
    | .c i j => (v j)⁻¹ • FreeAlgebra.ι R (.c i j)
    | .e i j => (-(v i * (v j)⁻¹) : Rˣ) • FreeAlgebra.ι R (.e i j)

omit [DecidableEq ι] in
/-- The change of generators is tame. -/
theorem rescaleMap_mem_tame (ht : mulRight t.R' ∈ tame R degree) :
    rescaleMap v t ∈ tame R degree := by
  refine mul_mem ht (mem_tame_of_triangular (fun _ => 0) (fun g => ?_) fun g => ?_)
  · cases g with
    | a p => simpa using ι_mem_homog (R := R) degree (ClosedBraidChord.a p)
    | b p =>
      rw [FreeAlgebra.lift_ι_apply]
      exact Submodule.smul_mem _ _ (ι_mem_homog degree (ClosedBraidChord.b p))
    | c i j =>
      rw [FreeAlgebra.lift_ι_apply]
      exact Submodule.smul_mem _ _ (ι_mem_homog degree (ClosedBraidChord.c i j))
    | e i j =>
      rw [FreeAlgebra.lift_ι_apply]
      exact Submodule.smul_mem _ _ (ι_mem_homog degree (ClosedBraidChord.e i j))
  · cases g with
    | a p => exact ⟨1, by simp⟩
    | b p => exact ⟨-(v p.1.1 * (v p.1.2)⁻¹), by simp [Units.smul_def]⟩
    | c i j => exact ⟨(v j)⁻¹, by simp [Units.smul_def]⟩
    | e i j => exact ⟨-(v i * (v j)⁻¹), by simp [Units.smul_def]⟩

variable {v t}

omit [DecidableEq ι] in
/-- The change of generators fixes the cords. -/
theorem rescaleMap_ofCord (x : CordAlg R ι) : rescaleMap v t (ofCord x) = ofCord x := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 p => simp [rescaleMap, mulRight]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- The new chords `b`. -/
theorem map_matB_rescaleMap (W : Weight R ι) :
    (matB W).map (rescaleMap v t) = -(diagUnits v * matB W * diagUnits v⁻¹) := by
  ext i j
  rw [Matrix.neg_apply, diagUnits_mul_mul_inv_apply, Matrix.map_apply]
  by_cases h : i = j
  · simp [matB, weighted, h]
  · simp [matB, weighted, h, rescaleMap, mulRight, Units.smul_def, smul_smul, mul_comm]

/-- The new chords `c`. -/
theorem map_matC_rescaleMap :
    (matC R ι).map (rescaleMap v t) = matC R ι * diagUnits v⁻¹ := by
  ext i j
  simp [matC, diagUnits, rescaleMap, mulRight, Units.smul_def, Algebra.algebraMap_eq_smul_one]

/-- The new chords `e`. -/
theorem map_matE_rescaleMap : (matE R ι).map (rescaleMap v t) =
    -(diagUnits v * (matE R ι * t.R'.map ofCord) * diagUnits v⁻¹) := by
  ext i j
  rw [Matrix.neg_apply, diagUnits_mul_mul_inv_apply, Matrix.map_apply]
  simp [matE, rescaleMap, mulRight, Units.smul_def]

/-- The left matrix of the scaled twist. -/
theorem map_L_mul_scaleTwist : (t * scaleTwist (fun i => -v i)).L.map ofCord =
    -(diagUnits v * t.L.map ofCord) := by
  rw [Twist.mul_L, Matrix.map_mul, ← neg_mul]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [scaleTwist, diagUnits, h]

/-- The right matrix of the scaled twist. -/
theorem map_R'_mul_scaleTwist : (t * scaleTwist (fun i => -v i)).R'.map ofCord =
    -(t.R'.map ofCord * diagUnits v⁻¹) := by
  rw [Twist.mul_R', Matrix.map_mul, ← mul_neg]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [scaleTwist, diagUnits, h, inv_neg]

/-- The closed formulas give the algebra of the scaled twist. -/
theorem chainEquiv_twistGen {W : Weight R ι} (hβ : W.β = W.α) (hγ : W.γ = W.δ)
    (hα : ∀ i j, IsUnit (W.α i j)) (ht : t.IsValid W) (htame : mulRight t.R' ∈ tame R degree)
    {Ψ : Matrix ι ι (CordAlg R ι)} (hΨ : Ψ * t.R' = 1)
    {d : ClosedBraidChord ι → FreeAlgebra R (ClosedBraidChord ι)} (ha : ∀ p, d (.a p) = 0)
    (hb : weighted W.α 0 (fun p => d (.b p)) =
      -(diagUnits v⁻¹ * matA W * diagUnits v) + t.L.map ofCord * matA W * t.R'.map ofCord)
    (hc : (of fun i j => d (.c i j)) = matA W * diagUnits v + matA W * t.R'.map ofCord)
    (he : (of fun i j => d (.e i j)) = matB W * Ψ.map ofCord + matB W * diagUnits v⁻¹ -
      t.L.map ofCord * matC R ι * diagUnits v⁻¹ + diagUnits v⁻¹ * matC R ι * Ψ.map ofCord) :
    ChainEquiv degree d degree (twistGen W (t * scaleTwist fun i => -v i)) := by
  have hT := rescaleMap_mem_tame v t htame
  have hH : matH W = matA W := by rw [matH, matA, Weight.mH, Weight.mA, hβ, hγ]
  have hBH : matBH W = matB W := by rw [matBH, matB, hβ]
  have hcord : ∀ M : Matrix ι ι (CordAlg R ι),
      (M.map ofCord).map (rescaleMap v t) = M.map ofCord :=
    fun M => by ext i j; simp [rescaleMap_ofCord]
  have hΨ' : Ψ.map ofCord * t.R'.map ofCord = 1 := by
    rw [← Matrix.map_mul, hΨ, Matrix.map_one _ (map_zero _) (map_one _)]
  have hA : (matA W).map (rescaleMap v t) = matA W := hcord _
  have hR : ∀ {k : ℕ} {N : Matrix ι ι (FreeAlgebra R (ClosedBraidChord ι))}, MatHomog degree k N →
      (N * diagUnits v⁻¹).map (signedDer degree d) =
        N.map (signedDer degree d) * diagUnits v⁻¹ :=
    fun hN => by rw [diagUnits_eq]; exact map_mul_ofCord ha hN _
  have hL : ∀ N : Matrix ι ι (FreeAlgebra R (ClosedBraidChord ι)),
      (diagUnits v * N).map (signedDer degree d) = diagUnits v * N.map (signedDer degree d) :=
    fun N => by rw [diagUnits_eq]; exact map_ofCord_mul ha _ _
  have hC : (matC R ι).map (signedDer degree d) = of fun i j => d (.c i j) := by
    ext i j; simp [matC]
  have hE : (matE R ι).map (signedDer degree d) = of fun i j => d (.e i j) := by
    ext i j; simp [matE]
  have hvv := diagUnits_mul_inv (R := R) v
  refine ChainEquiv.of_tame hT (intertwine (tame_mem_homog hT) fun g => ?_)
  cases g with
  | a p => simp [rescaleMap, mulRight, twistGen, ha]
  | b p =>
    have h := congrFun (congrFun hb p.1.1) p.1.2
    have hφ : (t.L.map ofCord * matA W * t.R'.map ofCord) p.1.1 p.1.2 =
        W.α p.1.1 p.1.2 • ofCord (t.φ (FreeAlgebra.ι R p)) := by
      rw [matA, ← Matrix.map_mul, ← Matrix.map_mul, ← ht.mapA]
      simp [Weight.mA, weighted_ne _ _ _ p.2]
    have hdA : (diagUnits v⁻¹ * matA W * diagUnits v) p.1.1 p.1.2 =
        W.α p.1.1 p.1.2 • ((v p.1.1)⁻¹ * v p.1.2) • FreeAlgebra.ι R (ClosedBraidChord.a p) := by
      have := diagUnits_mul_mul_inv_apply v⁻¹ (matA W) p.1.1 p.1.2
      rw [inv_inv] at this
      rw [this, smul_comm]
      simp [matA, Weight.mA, weighted_ne _ _ _ p.2]
    rw [weighted_ne _ _ _ p.2, Matrix.add_apply, Matrix.neg_apply, hφ, hdA, ← smul_neg, ← smul_add,
      (hα _ _).smul_left_cancel] at h
    have hs : (t * scaleTwist (fun i => -v i)).φ (FreeAlgebra.ι R p) =
        ((v p.1.1 : R) * ((v p.1.2)⁻¹ : Rˣ)) • t.φ (FreeAlgebra.ι R p) := by
      simp [scaleTwist, inv_neg]
    rw [twistGen, rescaleMap_ofCord, hs]
    have h1 : (v p.1.1 : R) * ((v p.1.2)⁻¹ : Rˣ) * (((v p.1.1)⁻¹ : Rˣ) * v p.1.2) = 1 := by
      rw [mul_mul_mul_comm, Units.mul_inv, Units.inv_mul, one_mul]
    have hp : rescaleMap v t (FreeAlgebra.ι R (.b p)) =
        -(((v p.1.1 : R) * ((v p.1.2)⁻¹ : Rˣ)) • FreeAlgebra.ι R (.b p)) := by
      simp [rescaleMap, mulRight, Units.smul_def]
    rw [hp, map_neg, map_smul, signedDer_ι, h, map_sub, ofCord_ι, map_smul]
    simp only [Units.smul_def, Units.val_mul, smul_add, smul_neg, smul_smul, h1, one_smul]
    abel
  | c i j =>
    have h : ((matC R ι).map (rescaleMap v t)).map (signedDer degree d) =
        (matA W - matH W * (t * scaleTwist (fun i => -v i)).R'.map ofCord).map
          (rescaleMap v t) := by
      rw [map_matC_rescaleMap, hR matHomog_matC, hC, hc, Matrix.map_sub _ (map_sub _),
        Matrix.map_mul, hcord, hH, hA, map_R'_mul_scaleTwist, add_mul, Matrix.mul_assoc, hvv,
        Matrix.mul_one, Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_assoc]
    simpa [matC, twistGen] using congrFun (congrFun h i) j
  | e i j =>
    have hdeg : MatHomog degree (0 + (2 + 0)) (diagUnits v * (matE R ι * t.R'.map ofCord)) := by
      refine MatHomog.mul ?_ (matHomog_matE.mul (matHomog_ofCord _))
      rw [diagUnits_eq]
      exact matHomog_ofCord _
    have hP : ∀ X : Matrix ι ι (FreeAlgebra R (ClosedBraidChord ι)),
        Ψ.map ofCord * (t.R'.map ofCord * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hΨ', Matrix.one_mul]
    have hv : ∀ X : Matrix ι ι (FreeAlgebra R (ClosedBraidChord ι)),
        diagUnits v * (diagUnits v⁻¹ * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hvv, Matrix.one_mul]
    have h : ((matE R ι).map (rescaleMap v t)).map (signedDer degree d) =
        (matB W - matC R ι - (matBH W - (t * scaleTwist (fun i => -v i)).L.map ofCord * matC R ι) *
          (t * scaleTwist (fun i => -v i)).R'.map ofCord).map (rescaleMap v t) := by
      rw [map_matE_rescaleMap, Matrix.map_neg _ (map_neg _),
        hR hdeg, hL, map_mul_ofCord ha matHomog_matE, hE, he, Matrix.map_sub _ (map_sub _),
        Matrix.map_sub _ (map_sub _), Matrix.map_mul, hcord, Matrix.map_sub _ (map_sub _),
        Matrix.map_mul, hcord, hBH, map_matB_rescaleMap, map_matC_rescaleMap,
        map_R'_mul_scaleTwist, map_L_mul_scaleTwist]
      simp only [add_mul, sub_mul, mul_add, mul_sub, neg_mul, mul_neg, Matrix.mul_assoc, hP,
        hv]
      abel
    simpa [matE, twistGen] using congrFun (congrFun h i) j

end ClosedFormula

end ClosedBraidChord

open ClosedBraidChord

variable {n : ℕ}

/-- The closed formulas for the differential of the chords over the closure of a braid word. -/
def IsClosedBraidDifferential (w : List (Fin (n - 1) × Bool)) (lam μ : Rˣ)
    (d : ClosedBraidChord (Fin n) → FreeAlgebra R (ClosedBraidChord (Fin n))) : Prop :=
  let S := FreeAlgebra R (ClosedBraidChord (Fin n))
  let A : Matrix (Fin n) (Fin n) S :=
    triangleMatrix (1 : R) μ (1 + μ) fun p => FreeAlgebra.ι R (.a p)
  let B : Matrix (Fin n) (Fin n) S := triangleMatrix (1 : R) μ 0 fun p => FreeAlgebra.ι R (.b p)
  let C : Matrix (Fin n) (Fin n) S := of fun i j => FreeAlgebra.ι R (.c i j)
  let Λ : Matrix (Fin n) (Fin n) S := diagonal fun i => algebraMap R S (firstScale lam i : Rˣ)
  let Λ' : Matrix (Fin n) (Fin n) S := diagonal fun i => algebraMap R S ((firstScale lam i)⁻¹ : Rˣ)
  let L : Matrix (Fin n) (Fin n) S := (leftMatrix R n w).map ClosedBraidChord.ofCord
  let R' : Matrix (Fin n) (Fin n) S := (rightMatrix R n w).map ClosedBraidChord.ofCord
  (∀ p, d (.a p) = 0) ∧
    triangleMatrix (1 : R) μ 0 (fun p => d (.b p)) = -(Λ' * A * Λ) + L * A * R' ∧
    (of fun i j => d (.c i j)) = A * Λ + A * R' ∧
    (of fun i j => d (.e i j)) =
      B * Ring.inverse R' + B * Λ' - L * C * Λ' + Λ' * C * Ring.inverse R'

/-- The matrix of the chords `a` over a closed braid. -/
theorem matA_braidWeight (μ : Rˣ) : matA (braidWeight (1 : R) μ 1 μ n) =
    triangleMatrix (1 : R) μ (1 + μ) fun p => FreeAlgebra.ι R (.a p) := by
  rw [matA, Weight.mA, weighted_map]
  exact congrArg (weighted _ _) (funext fun p => ofCord_ι p)

/-- Matrices on the right of the formulas determine the differential. -/
theorem existsUnique_of_matrices {ι : Type*} [DecidableEq ι] {α : ι → ι → R}
    (hα : ∀ i j, IsUnit (α i j)) {M : Matrix ι ι (FreeAlgebra R (ClosedBraidChord ι))}
    (hM : ∀ i, M i i = 0) (N E : Matrix ι ι (FreeAlgebra R (ClosedBraidChord ι))) :
    ∃! d : ClosedBraidChord ι → FreeAlgebra R (ClosedBraidChord ι), (∀ p, d (.a p) = 0) ∧
      weighted α 0 (fun p => d (.b p)) = M ∧ (of fun i j => d (.c i j)) = N ∧
        (of fun i j => d (.e i j)) = E := by
  refine ⟨fun
    | .a _ => 0
    | .b p => (hα p.1.1 p.1.2).unit⁻¹ • M p.1.1 p.1.2
    | .c i j => N i j
    | .e i j => E i j, ⟨fun _ => rfl, ?_, rfl, rfl⟩, fun d ⟨ha, hb, hc, he⟩ => funext fun g => ?_⟩
  · ext i j
    by_cases h : i = j
    · subst h
      rw [weighted_self, map_zero, hM]
    · rw [weighted_ne _ _ _ h]
      change α i j • (hα i j).unit⁻¹ • M i j = M i j
      rw [Units.smul_def, smul_smul, IsUnit.mul_val_inv, one_smul]
  · cases g with
    | a p => exact ha p
    | b p =>
      have h := congrFun (congrFun hb p.1.1) p.1.2
      rw [weighted_ne _ _ _ p.2] at h
      change d (.b p) = (hα p.1.1 p.1.2).unit⁻¹ • M p.1.1 p.1.2
      rw [← h, Units.smul_def, smul_smul, IsUnit.val_inv_mul, one_smul]
    | c i j => exact congrFun (congrFun hc i) j
    | e i j => exact congrFun (congrFun he i) j

/-- The closed formulas determine the differential. -/
theorem existsUnique_isClosedBraidDifferential (w : List (Fin (n - 1) × Bool)) (lam μ : Rˣ) :
    ∃! d : ClosedBraidChord (Fin n) → FreeAlgebra R (ClosedBraidChord (Fin n)),
      IsClosedBraidDifferential w lam μ d := by
  refine existsUnique_of_matrices (α := fun i j => if i < j then 1 else (μ : R))
    (fun i j => by split_ifs; exacts [isUnit_one, μ.isUnit]) (fun i => ?_) _ _
  have ht := (braidTwist_isValid (1 : R) μ 1 μ (Braid.BraidGroup.mk n (FreeGroup.mk w))).mapA
  rw [braidTwist_mk] at ht
  have h := congrArg (fun M => M.map ClosedBraidChord.ofCord i i) ht
  rw [Matrix.map_mul, Matrix.map_mul, ← matA, matA_braidWeight] at h
  have hd : triangleMatrix (1 : R) μ (1 + μ) (fun p => FreeAlgebra.ι R (ClosedBraidChord.a p)) i i =
      algebraMap R _ (1 + μ : R) := by simp [triangleMatrix]
  rw [Matrix.add_apply, ← h, Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hd,
    ← map_mul, ← map_mul, mul_right_comm, Units.inv_mul, one_mul]
  simp [Weight.mA, braidWeight]

/-- The right matrix of a braid is invertible. -/
theorem exists_mul_rightMatrix (β : Braid.BraidGroup n) :
    ∃ Ψ : Matrix (Fin n) (Fin n) (CordAlg R (Fin n)),
      Ψ * (braidTwist R n β : Twist R (Fin n)).R' = 1 ∧
        (braidTwist R n β : Twist R (Fin n)).R' * Ψ = 1 := by
  refine ⟨((braidTwist R n β)⁻¹ : (Twist R (Fin n))ˣ).1.R'.map
    (braidTwist R n β : Twist R (Fin n)).φ, ?_, ?_⟩
  · have h := congrArg Twist.R' (braidTwist R n β).inv_mul
    have h' := congrArg Twist.φ (braidTwist R n β).mul_inv
    rw [Twist.mul_R', Twist.one_R'] at h
    have := congrArg (fun M => M.map (braidTwist R n β : Twist R (Fin n)).φ) h
    rw [Matrix.map_mul, Matrix.map_map, Matrix.map_one _ (map_zero _) (map_one _)] at this
    rw [Twist.mul_φ, Twist.one_φ] at h'
    rw [← AlgHom.coe_comp, h'] at this
    simpa using this
  · exact congrArg Twist.R' (braidTwist R n β).mul_inv

/-- The closed formulas give Ng's algebra at `U = V = 1`, with the signs of both variables
changed. -/
theorem isStableTameIsomorphic_closedBraidDifferential {w : List (Fin (n - 1) × Bool)}
    (hw : IsKnotWord n w) {lam μ : Rˣ}
    {d : ClosedBraidChord (Fin n) → FreeAlgebra R (ClosedBraidChord (Fin n))}
    (hd : IsClosedBraidDifferential w (lam * μ ^ Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) μ d) :
    IsStableTameIsomorphic ClosedBraidChord.degree d Generator.degree fun g =>
      differential n (-lam) (-μ) 1 1 w (FreeAlgebra.ι R g) := by
  set β := Braid.BraidGroup.mk n (FreeGroup.mk w) with hβ
  set e := Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) with he
  obtain ⟨ha, hb, hc, hE⟩ := hd
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_mul_rightMatrix (R := R) β
  have hw' : (braidTwist R n β : Twist R (Fin n)) =
      ⟨braidAction R n w, leftMatrix R n w, rightMatrix R n w⟩ := braidTwist_mk w
  have hL : (braidTwist R n β : Twist R (Fin n)).L = leftMatrix R n w := by rw [hw']
  have hR : (braidTwist R n β : Twist R (Fin n)).R' = rightMatrix R n w := by rw [hw']
  rw [hR] at hΨ hΨ'
  have hinv : Ring.inverse ((rightMatrix R n w).map ClosedBraidChord.ofCord) =
      Ψ.map ClosedBraidChord.ofCord := by
    let u : (Matrix (Fin n) (Fin n) (FreeAlgebra R (ClosedBraidChord (Fin n))))ˣ :=
      ⟨(rightMatrix R n w).map ClosedBraidChord.ofCord, Ψ.map ClosedBraidChord.ofCord,
        by rw [← Matrix.map_mul, hΨ', Matrix.map_one _ (map_zero _) (map_one _)],
        by rw [← Matrix.map_mul, hΨ, Matrix.map_one _ (map_zero _) (map_one _)]⟩
    exact Ring.inverse_unit u
  let W : Weight R (Fin n) := braidWeight (1 : R) μ 1 μ n
  have hA : matA W = _ := matA_braidWeight μ
  have h1 := chainEquiv_twistGen (v := firstScale (lam * μ ^ e)) (t := braidTwist R n β)
    (W := W) rfl rfl
    (fun i j => by dsimp [W, braidWeight]; split_ifs; exacts [isUnit_one, μ.isUnit])
    (braidTwist_isValid _ _ _ _ β)
    (by simpa using mulRight_braidTwist_mem_tame β (AlgHom.id R (CordAlg R (Fin n))))
    (by rw [hR]; exact hΨ) ha (by rw [hA, hL, hR]; exact hb) (by rw [hA, hR]; exact hc)
    (by rw [hL, ← hinv]; exact hE)
  have h2 := stableEquiv_twistGen (W := W)
    ((braidTwist_isValid (1 : R) μ 1 μ β).mul (scaleTwist_isValid W fun i =>
      -firstScale (lam * μ ^ e) i))
  have h3 := chainEquiv_differentialGen n (-lam) (-μ) 1 1 w
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hw.1
  have h4 : ∏ i : Fin (m + 1), -firstScale (lam * μ ^ e) i =
      ∏ i : Fin (m + 1), firstScale (longitudeUnit (-lam) (-μ) 1 1 (m + 1) e) i := by
    obtain ⟨k, hk⟩ := even_exponentSum_sub β hw.2
    have h1 : (-1 : Rˣ) ^ e = (-1) ^ m := by
      rw [show e = (k + k) + m by push_cast at hk; omega, zpow_add, (Even.add_self k).neg_one_zpow,
        one_mul, zpow_natCast]
    rw [prod_firstScale, Finset.prod_neg, prod_firstScale, Finset.card_univ, Fintype.card_fin,
      longitudeUnit, inv_one, mul_one, one_zpow, mul_one, neg_eq_neg_one_mul μ, mul_zpow, h1]
    generalize μ ^ e = x
    ext
    push_cast
    ring
  rw [knotGen, one_mul, neg_neg] at h3
  have h5 := chainEquiv_braidGen_prod (x := 1) (y := μ) (x' := 1) (y' := μ) hw.2 h4
  have h := ((h1.stableEquiv.trans h2.symm).trans (h5.trans h3).stableEquiv).isStableTameIsomorphic
  simpa only [differential, signedDer_ι] using h

end KnotContact

end
