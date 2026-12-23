/-
The algebra of a twist of the cords on four families of generators.
-/
import Canon.Lemmas.NgDGA.StableEquiv
import Canon.Lemmas.NgDGA.SwapTame

/-!
# The chords over a closed braid

The algebra of a twist has six families of generators.  Two of them cancel, and what remains is an
algebra on the Reeb chords over a closed braid: `a i j` and `b i j` for different strands, `c i j`
and `e i j` for all strands.

## Main results

* `KnotContact.ClosedBraidChord`: the chords.
* `KnotContact.ClosedBraidChord.stableEquiv_twistGen`: the cancellation.
-/

noncomputable section

namespace KnotContact

open NgDGA Matrix

variable {R : Type*} [CommRing R]

/-- The Reeb chords of the conormal lift of a closed braid with the strands `ι`. -/
inductive ClosedBraidChord (ι : Type*) where
  /-- A chord `a`, of degree `0`. -/
  | a (p : OffDiag ι)
  /-- A chord `b`, of degree `1`. -/
  | b (p : OffDiag ι)
  /-- A chord `c`, of degree `1`. -/
  | c (i j : ι)
  /-- A chord `e`, of degree `2`. -/
  | e (i j : ι)

namespace ClosedBraidChord

/-- The degree of a chord. -/
def degree {ι : Type*} : ClosedBraidChord ι → ℕ
  | .a _ => 0
  | .b _ => 1
  | .c _ _ => 1
  | .e _ _ => 2

instance {ι : Type*} [Finite ι] : Finite (ClosedBraidChord ι) :=
  Finite.of_injective
    (fun g : ClosedBraidChord ι => match g with
      | .a x => ((0 : Fin 4), x.1)
      | .b x => (1, x.1)
      | .c i j => (2, (i, j))
      | .e i j => (3, (i, j)))
    (by intro g h; cases g <;> cases h' : h <;> simp [Subtype.ext_iff])

variable {ι : Type*}

/-- The cords are the chords `a`. -/
def ofCord : CordAlg R ι →ₐ[R] FreeAlgebra R (ClosedBraidChord ι) :=
  FreeAlgebra.lift R fun p => FreeAlgebra.ι R (.a p)

/-- A cord as a chord. -/
@[simp]
theorem ofCord_ι (p : OffDiag ι) :
    ofCord (FreeAlgebra.ι R p) = FreeAlgebra.ι R (ClosedBraidChord.a p) := by
  simp [ofCord]

/-- Cords have degree `0`. -/
theorem ofCord_mem_homog (x : CordAlg R ι) : ofCord x ∈ homog R degree 0 := by
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact algebraMap_mem_homog r
  | grade1 p => rw [ofCord_ι]; exact ι_mem_homog degree (ClosedBraidChord.a p)
  | mul a b ha hb => rw [map_mul]; simpa using mul_mem_homog ha hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- A matrix of cords has degree `0`. -/
theorem matHomog_ofCord {l m : Type*} (M : Matrix l m (CordAlg R ι)) :
    MatHomog degree 0 (M.map ofCord) :=
  fun i j => ofCord_mem_homog (M i j)

section Derivation

variable {d : ClosedBraidChord ι → FreeAlgebra R (ClosedBraidChord ι)} (hd : ∀ p, d (.a p) = 0)

include hd

/-- The differential vanishes on the cords. -/
theorem signedDer_ofCord (x : CordAlg R ι) : signedDer degree d (ofCord x) = 0 :=
  signedDer_eq_zero_of_mem_homog_zero
    (fun g hg => by cases g <;> simp_all [degree]) (ofCord_mem_homog x)

variable [Fintype ι]

/-- The differential passes a matrix of cords on the left. -/
theorem map_ofCord_mul (M : Matrix ι ι (CordAlg R ι))
    (N : Matrix ι ι (FreeAlgebra R (ClosedBraidChord ι))) :
    (M.map ofCord * N).map (signedDer degree d) = M.map ofCord * N.map (signedDer degree d) := by
  have : (M.map ofCord).map (signedDer degree d) = 0 := by
    ext i j
    simp [signedDer_ofCord hd]
  rw [signedDer_matrix_mul (matHomog_ofCord M), this]
  simp

/-- The differential passes a matrix of cords on the right. -/
theorem map_mul_ofCord {k : ℕ} {N : Matrix ι ι (FreeAlgebra R (ClosedBraidChord ι))}
    (hN : MatHomog degree k N) (M : Matrix ι ι (CordAlg R ι)) :
    (N * M.map ofCord).map (signedDer degree d) = N.map (signedDer degree d) * M.map ofCord := by
  have : (M.map ofCord).map (signedDer degree d) = 0 := by
    ext i j
    simp [signedDer_ofCord hd]
  rw [signedDer_matrix_mul hN, this]
  simp

end Derivation

/-- The matrix `C`. -/
def matC (R : Type*) [CommRing R] (ι : Type*) : Matrix ι ι (FreeAlgebra R (ClosedBraidChord ι)) :=
  of fun i j => FreeAlgebra.ι R (.c i j)

/-- The matrix `C` has degree `1`. -/
theorem matHomog_matC : MatHomog degree 1 (matC R ι) :=
  fun i j => ι_mem_homog degree (ClosedBraidChord.c i j)

variable [DecidableEq ι] (W : Weight R ι)

/-- The cord matrix `A`. -/
def matA : Matrix ι ι (FreeAlgebra R (ClosedBraidChord ι)) := W.mA.map ofCord

/-- The cord matrix `Â`. -/
def matH : Matrix ι ι (FreeAlgebra R (ClosedBraidChord ι)) := W.mH.map ofCord

/-- The matrix `B`. -/
def matB : Matrix ι ι (FreeAlgebra R (ClosedBraidChord ι)) :=
  weighted W.α 0 fun p => FreeAlgebra.ι R (.b p)

/-- The matrix `B̂`. -/
def matBH : Matrix ι ι (FreeAlgebra R (ClosedBraidChord ι)) :=
  weighted W.β 0 fun p => FreeAlgebra.ι R (.b p)

/-- The matrix `B` has degree `1`. -/
theorem matHomog_matB : MatHomog degree 1 (matB W) := fun i j => by
  by_cases h : i = j
  · simp [matB, weighted, h]
  · simp only [matB, weighted, h, ↓reduceDIte]
    exact Submodule.smul_mem _ _ (ι_mem_homog degree (ClosedBraidChord.b ⟨(i, j), h⟩))

/-- The matrix `B̂` has degree `1`. -/
theorem matHomog_matBH : MatHomog degree 1 (matBH W) := fun i j => by
  by_cases h : i = j
  · simp [matBH, weighted, h]
  · simp only [matBH, weighted, h, ↓reduceDIte]
    exact Submodule.smul_mem _ _ (ι_mem_homog degree (ClosedBraidChord.b ⟨(i, j), h⟩))

variable [Fintype ι] (s : Twist R ι)

/-- The differential of a twist on the chords. -/
def twistGen : ClosedBraidChord ι → FreeAlgebra R (ClosedBraidChord ι)
  | .a _ => 0
  | .b p => ofCord (FreeAlgebra.ι R p - s.φ (FreeAlgebra.ι R p))
  | .c i j => (matA W - matH W * s.R'.map ofCord) i j
  | .e i j => (matB W - matC R ι - (matBH W - s.L.map ofCord * matC R ι) * s.R'.map ofCord) i j

variable {W s}

/-- The matrix `B̂ - L C` has degree `1`. -/
theorem matHomog_matBH_sub : MatHomog degree 1 (matBH W - s.L.map ofCord * matC R ι) := by
  have h := (matHomog_ofCord s.L).mul (matHomog_matC (R := R) (ι := ι))
  rw [Nat.zero_add] at h
  exact (matHomog_matBH W).sub h

/-- The differential lowers the degree by one. -/
theorem twistGen_mem_homog (g : ClosedBraidChord ι) :
    twistGen W s g ∈ homog R degree (g.degree - 1) := by
  cases g with
  | a p => exact zero_mem _
  | b p => exact ofCord_mem_homog _
  | c i j =>
    have h := (matHomog_ofCord W.mH).mul (matHomog_ofCord s.R')
    rw [Nat.add_zero] at h
    simpa only [twistGen, degree, Nat.sub_self, matA, matH] using ((matHomog_ofCord W.mA).sub h) i j
  | e i j =>
    have h := (matHomog_matBH_sub (W := W) (s := s)).mul (matHomog_ofCord s.R')
    rw [Nat.add_zero] at h
    simpa only [twistGen, degree] using (((matHomog_matB W).sub matHomog_matC).sub h) i j

/-- The differential of `B` is `A - φ(A)`. -/
theorem map_matB (hs : s.IsValid W) : (matB W).map (signedDer degree (twistGen W s)) =
    matA W - s.L.map ofCord * matA W * s.R'.map ofCord := by
  have h : matA W - s.L.map ofCord * matA W * s.R'.map ofCord =
      matA W - (W.mA.map s.φ).map ofCord := by
    rw [hs.mapA, Matrix.map_mul, Matrix.map_mul]; rfl
  rw [h]
  ext i j
  by_cases hij : i = j <;>
    simp [matB, matA, Weight.mA, weighted, hij, twistGen, smul_sub]

/-- The differential of `B̂` is `Â - φ(Â)`. -/
theorem map_matBH (hs : s.IsValid W) : (matBH W).map (signedDer degree (twistGen W s)) =
    matH W - s.L.map ofCord * matH W * s.R'.map ofCord := by
  have h : matH W - s.L.map ofCord * matH W * s.R'.map ofCord =
      matH W - (W.mH.map s.φ).map ofCord := by
    rw [hs.mapH, Matrix.map_mul, Matrix.map_mul]; rfl
  rw [h]
  ext i j
  by_cases hij : i = j <;>
    simp [matBH, matH, Weight.mH, weighted, hij, twistGen, smul_sub]

/-- The differential of `C` is `A - Â R`. -/
theorem map_matC : (matC R ι).map (signedDer degree (twistGen W s)) =
    matA W - matH W * s.R'.map ofCord := by
  ext i j
  simp [matC, twistGen]

/-- The differential squares to zero. -/
theorem signedDer_twistGen (hs : s.IsValid W) (g : ClosedBraidChord ι) :
    signedDer degree (twistGen W s) (twistGen W s g) = 0 := by
  have h0 : ∀ p, twistGen W s (.a p) = 0 := fun _ => rfl
  cases g with
  | a p => simp [twistGen]
  | b p => exact signedDer_ofCord h0 _
  | c i j =>
    exact signedDer_eq_zero_of_mem_homog_zero (deg := degree)
      (fun g hg => by cases g <;> simp_all [degree]) (twistGen_mem_homog (.c i j))
  | e i j =>
    have key : (matB W - matC R ι - (matBH W - s.L.map ofCord * matC R ι) * s.R'.map ofCord).map
        (signedDer degree (twistGen W s)) = 0 := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _),
        map_mul_ofCord h0 matHomog_matBH_sub, Matrix.map_sub _ (map_sub _),
        map_ofCord_mul h0, map_matB hs, map_matBH hs, map_matC]
      noncomm_ring
    exact congrFun (congrFun key i) j

/-- The generators of the algebra of a twist are the chords and two families that cancel. -/
def splitEquiv (ι : Type*) : ClosedBraidChord ι ⊕ ((ι × ι) ⊕ (ι × ι)) ≃ Gen ι where
  toFun
    | .inl (.a p) => .a p
    | .inl (.b p) => .b p
    | .inl (.c i j) => .d i j
    | .inl (.e i j) => .f i j
    | .inr (.inl p) => .e p.1 p.2
    | .inr (.inr p) => .c p.1 p.2
  invFun
    | .a p => .inl (.a p)
    | .b p => .inl (.b p)
    | .c i j => .inr (.inr (i, j))
    | .d i j => .inl (.c i j)
    | .e i j => .inr (.inl (i, j))
    | .f i j => .inl (.e i j)
  left_inv x := by rcases x with (_ | _ | _ | _) | _ | _ <;> rfl
  right_inv x := by cases x <;> rfl

variable (W s)

/-- The chain map that cancels two families. -/
def cancelMap : Alg R ι →ₐ[R] FreeAlgebra R (ClosedBraidChord ι) :=
  FreeAlgebra.lift R fun
    | .a p => FreeAlgebra.ι R (.a p)
    | .b p => FreeAlgebra.ι R (.b p)
    | .c i j => (matBH W - s.L.map ofCord * matC R ι) i j
    | .d i j => FreeAlgebra.ι R (.c i j)
    | .e _ _ => 0
    | .f i j => FreeAlgebra.ι R (.e i j)

variable {W s}

/-- The chain map keeps the cords. -/
theorem cancelMap_incl (x : CordAlg R ι) : cancelMap W s (incl x) = ofCord x := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 p => simp [cancelMap]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The chain map keeps the degrees. -/
theorem cancelMap_mem_homog (g : Gen ι) :
    cancelMap W s (FreeAlgebra.ι R g) ∈ homog R degree g.deg := by
  rw [cancelMap, FreeAlgebra.lift_ι_apply]
  cases g with
  | a p => exact ι_mem_homog degree (ClosedBraidChord.a p)
  | b p => exact ι_mem_homog degree (ClosedBraidChord.b p)
  | c i j => exact matHomog_matBH_sub i j
  | d i j => exact ι_mem_homog degree (ClosedBraidChord.c i j)
  | e i j => exact zero_mem _
  | f i j => exact ι_mem_homog degree (ClosedBraidChord.e i j)

/-- The chain map commutes with the differentials. -/
theorem cancelMap_dGen (hs : s.IsValid W) (g : Gen ι) : cancelMap W s (s.dGen W g) =
    signedDer degree (twistGen W s) (cancelMap W s (FreeAlgebra.ι R g)) := by
  have h0 : ∀ p, twistGen W s (.a p) = 0 := fun _ => rfl
  have hincl : ∀ M : Matrix ι ι (CordAlg R ι), (M.map incl).map (cancelMap W s) = M.map ofCord :=
    fun M => by ext i j; simp [cancelMap_incl]
  have hA : W.gA.map (cancelMap W s) = matA W := hincl _
  have hH : W.gH.map (cancelMap W s) = matH W := hincl _
  have hB : W.gB.map (cancelMap W s) = matB W := by
    rw [Weight.gB, weighted_map, matB]; congr 1; ext p; simp [cancelMap]
  have hBH : W.gBH.map (cancelMap W s) = matBH W := by
    rw [Weight.gBH, weighted_map, matBH]; congr 1; ext p; simp [cancelMap]
  have hC : gC.map (cancelMap W s) = matBH W - s.L.map ofCord * matC R ι := by
    ext i j; simp [gC, cancelMap]
  have hD : gD.map (cancelMap W s) = matC R ι := by
    ext i j; simp [gD, cancelMap, matC]
  cases g with
  | a p => simp [Twist.dGen, cancelMap, twistGen]
  | b p =>
    rw [Twist.dGen, cancelMap_incl, cancelMap, FreeAlgebra.lift_ι_apply, signedDer_ι]
    rfl
  | c i j =>
    have h : (W.gH - s.L.map incl * W.gA).map (cancelMap W s) =
        (matBH W - s.L.map ofCord * matC R ι).map (signedDer degree (twistGen W s)) := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, hincl, hA, hH, Matrix.map_sub _ (map_sub _),
        map_ofCord_mul h0, map_matBH hs, map_matC]
      noncomm_ring
    simpa [Twist.dGen, cancelMap] using congrFun (congrFun h i) j
  | d i j =>
    have h : (W.gA - W.gH * s.R'.map incl).map (cancelMap W s) =
        (matC R ι).map (signedDer degree (twistGen W s)) := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, hincl, hA, hH, map_matC]
    simpa [Twist.dGen, cancelMap, matC] using congrFun (congrFun h i) j
  | e i j =>
    have h : (W.gBH - gC - s.L.map incl * gD).map (cancelMap W s) = 0 := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), Matrix.map_mul, hincl, hBH,
        hC, hD]
      abel
    simpa [Twist.dGen, cancelMap] using congrFun (congrFun h i) j
  | f i j =>
    have h : (W.gB - gD - gC * s.R'.map incl).map (cancelMap W s) =
        matB W - matC R ι - (matBH W - s.L.map ofCord * matC R ι) * s.R'.map ofCord := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), Matrix.map_mul, hincl, hB,
        hC, hD]
    simpa [Twist.dGen, cancelMap, twistGen] using congrFun (congrFun h i) j

/-- **The algebra of a twist is stably equivalent to its algebra on the chords.** -/
theorem stableEquiv_twistGen (hs : s.IsValid W) :
    StableEquiv Gen.deg (s.dGen W) degree (twistGen W s) := by
  obtain ⟨F, hF, h⟩ := exists_tame_chain_of_cancellation_equiv (splitEquiv ι) (deg := Gen.deg)
    (degZ := degree) (k := fun _ => 1) (fun x => by rcases x with (_ | _ | _ | _) | _ | _ <;> rfl)
    (d := s.dGen W) (fun x => Twist.dGen_mem_homog x)
    (fun x => by
      have := Twist.diff_diff hs (FreeAlgebra.ι R x)
      rwa [Twist.diff, signedDer_ι] at this)
    (fun g hg => by cases g <;> simp_all [Gen.deg, Twist.dGen])
    (dZ := twistGen W s) twistGen_mem_homog (signedDer_twistGen hs)
    (fun g hg => by cases g <;> simp_all [degree, twistGen])
    (cancelMap W s) cancelMap_mem_homog (cancelMap_dGen hs)
    (fun p => by simp [splitEquiv, cancelMap])
    (fun z => by cases z <;> simp [splitEquiv, cancelMap])
    (fun | .c _ _ => 1 | _ => 0) (fun _ => -1) fun p => by
      have hz : ∀ g : Gen ι, (∀ i j, g ≠ .c i j) → FreeAlgebra.ι R g ∈
          below R (fun | .c _ _ => 1 | _ => 0 : Gen ι → ℕ) 1 := fun g hg => ι_mem_below (by
        cases g with
        | c i j => exact absurd rfl (hg i j)
        | _ => exact one_pos)
      have hincl : ∀ x : CordAlg R ι, incl x ∈ below R (fun | .c _ _ => 1 | _ => 0 : Gen ι → ℕ) 1 :=
        incl_mem_below fun _ => one_pos
      have h : s.dGen W (.e p.1 p.2) - ((-1 : Rˣ) : R) • FreeAlgebra.ι R (.c p.1 p.2) =
          W.gBH p.1 p.2 - ∑ k, incl (s.L p.1 k) * FreeAlgebra.ι R (.d k p.2) := by
        simp [Twist.dGen, gC, gD, Matrix.mul_apply]
        abel
      change s.dGen W (.e p.1 p.2) - ((-1 : Rˣ) : R) • FreeAlgebra.ι R (.c p.1 p.2) ∈ below R _ 1
      rw [h]
      refine sub_mem ?_ (sum_mem fun k _ => mul_mem (hincl _) (hz _ (by simp)))
      by_cases hp : p.1 = p.2
      · simp [Weight.gBH, weighted, hp]
      · simp only [Weight.gBH, weighted, hp, ↓reduceDIte]
        exact Subalgebra.smul_mem _ (hz _ (by simp)) _
  refine StableEquiv.of_chainEquiv_stab ((ChainEquiv.of_equiv (splitEquiv ι).symm (fun g => ?_)
    fun g => ?_).trans (ChainEquiv.of_tame hF h))
  · cases g <;> rfl
  · rw [Equiv.apply_symm_apply]

end ClosedBraidChord

end KnotContact

end
