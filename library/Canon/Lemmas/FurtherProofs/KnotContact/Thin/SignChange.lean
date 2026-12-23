/-
Signs of cords in the algebra of a twist.
-/
import Canon.Lemmas.NgDGA.StableEquiv
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Passage

/-!
# Signs in the algebra of a twist

The differential algebra of a twist does not change with the signs of the cords.  If the matrices of
the two half turns change by opposite signs, the strands are scaled by `-1`.

## Main results

* `NgDGA.chainEquiv_dGen_signTwist`
-/

noncomputable section

namespace NgDGA

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]

/-- The signs of the generators. -/
def Gen.sign (s : OffDiag ι → ℤˣ) (ε : ℤˣ) : Gen ι → ℤˣ
  | .a p => s p
  | .b p => s p
  | .c _ _ => -ε
  | .d _ _ => ε
  | .e _ _ => -ε
  | .f _ _ => ε

variable [Fintype ι] {w w' : Weight R ι} (s : OffDiag ι → ℤˣ) (ε : ℤˣ)

omit [Fintype ι] in
theorem signTwist_signTwist (x : CordAlg R ι) :
    (signTwist R s).φ ((signTwist R s).φ x) = x := by
  have h : (signTwist R s).φ.comp (signTwist R s).φ = AlgHom.id R _ := by
    ext p
    rcases Int.units_eq_one_or (s p) with h | h <;> simp [signTwist, h]
  exact DFunLike.congr_fun h x

/-- **Signs.**  The algebra of a twist does not change with the signs of the cords.  If the two half
turns have opposite signs, the strands are scaled by `-1`. -/
theorem chainEquiv_dGen_signTwist (hA : w.mA.map (signTwist R s).φ = (ε : ℤ) • w'.mA)
    (hH : w.mH.map (signTwist R s).φ = -((ε : ℤ) • w'.mH)) (t : Twist R ι) :
    ChainEquiv Gen.deg (t.dGen w) Gen.deg
      ((signTwist R s * t * signTwist R s * scaleTwist (-1)).dGen w') := by
  let F : Alg R ι →ₐ[R] Alg R ι :=
    FreeAlgebra.lift R fun x => (Gen.sign s ε x : ℤ) • FreeAlgebra.ι R x
  have hF : ∀ x, F (FreeAlgebra.ι R x) = (Gen.sign s ε x : ℤ) • FreeAlgebra.ι R x := fun x => by
    simp [F]
  have hFd : ∀ x, F (FreeAlgebra.ι R x) ∈ homog R Gen.deg x.deg := fun x => by
    rw [hF]
    exact zsmul_mem (ι_mem_homog Gen.deg x) _
  have hFi : ∀ x, F (incl x) = incl ((signTwist R s).φ x) := fun x => by
    have h : F.comp incl = incl.comp (signTwist R s).φ := by
      ext p
      simp [hF, signTwist, Gen.sign]
    exact DFunLike.congr_fun h x
  -- the other twist
  set t' := signTwist R s * t * signTwist R s * scaleTwist (-1) with ht'
  have ht1 : ∀ x, t'.φ x = (signTwist R s).φ (t.φ ((signTwist R s).φ x)) := fun x => by
    have h : (scaleTwist (-1) : Twist R ι).φ = AlgHom.id R _ := by
      ext p
      simp [scaleTwist]
    simp [ht', h]
  have ht2 : t'.L = -t.L.map (signTwist R s).φ := by
    have h : (scaleTwist (-1) : Twist R ι).L = -1 := by
      ext i j
      by_cases hij : i = j <;> simp [scaleTwist, hij]
    simp [ht', Twist.mul_L, h, signTwist, Matrix.map_neg]
  have ht3 : t'.R' = -t.R'.map (signTwist R s).φ := by
    have h : (scaleTwist (-1) : Twist R ι).R' = -1 := by
      ext i j
      by_cases hij : i = j <;> simp [scaleTwist, hij]
    simp [ht', Twist.mul_R', h, signTwist, Matrix.map_neg]
  -- the matrices
  have hθ : ∀ M : Matrix ι ι (CordAlg R ι),
      (M.map (signTwist R s).φ).map (signTwist R s).φ = M := fun M => by
    ext i j
    exact signTwist_signTwist s (M i j)
  have hFm : ∀ M : Matrix ι ι (CordAlg R ι),
      (M.map incl).map F = (M.map (signTwist R s).φ).map incl := fun M => by
    ext i j
    exact hFi (M i j)
  have hmat : ∀ (e : ℤˣ) (M N : Matrix ι ι (CordAlg R ι)),
      M.map (signTwist R s).φ = (e : ℤ) • N → (N.map incl).map F = (e : ℤ) • M.map incl :=
    fun e M N h => by
      have h1 : M = (e : ℤ) • N.map (signTwist R s).φ := by
        rw [← hθ M, h]
        ext i j
        exact map_zsmul (signTwist R s).φ _ _
      ext i j
      have h2 : (e : ℤ) • M i j = (signTwist R s).φ (N i j) := by
        rcases Int.units_eq_one_or e with rfl | rfl <;> simp [h1]
      exact (hFi _).trans ((congrArg incl h2.symm).trans (map_zsmul _ _ _))
  have hgen : ∀ (e : ℤˣ) (α α' : ι → ι → R) (δ δ' : R),
      (weighted α δ (FreeAlgebra.ι R)).map (signTwist R s).φ =
        (e : ℤ) • weighted α' δ' (FreeAlgebra.ι R) →
      (weighted α' 0 fun p => FreeAlgebra.ι R (Gen.b p)).map F =
        (e : ℤ) • weighted α 0 fun p => FreeAlgebra.ι R (Gen.b p) := fun e α α' δ δ' h => by
    ext i j
    by_cases hij : i = j
    · simp [weighted, hij]
    · have h1 : α i j * (s ⟨(i, j), hij⟩ : ℤ) = α' i j * (e : ℤ) := by
        simpa [weighted, hij, signTwist] using
          congrArg (FreeAlgebra.lift R fun _ => (1 : R)) (congrFun (congrFun h i) j)
      have h2 : F (FreeAlgebra.ι R (Gen.b ⟨(i, j), hij⟩)) =
          (s ⟨(i, j), hij⟩ : ℤ) • FreeAlgebra.ι R (Gen.b ⟨(i, j), hij⟩) := hF _
      have h3 : α' i j = α i j * (s ⟨(i, j), hij⟩ : ℤ) * (e : ℤ) := by
        rw [h1]
        rcases Int.units_eq_one_or e with rfl | rfl <;> simp
      simp only [Matrix.map_apply, Matrix.smul_apply, weighted_ne _ _ _ hij, map_smul, h2, h3]
      rcases Int.units_eq_one_or (s ⟨(i, j), hij⟩) with h4 | h4 <;>
        rcases Int.units_eq_one_or e with rfl | rfl <;> simp [h4]
  have eA : w'.gA.map F = (ε : ℤ) • w.gA := hmat ε _ _ hA
  have eB : w'.gB.map F = (ε : ℤ) • w.gB := hgen ε _ _ _ _ hA
  have hH' : w.mH.map (signTwist R s).φ = ((-ε : ℤˣ) : ℤ) • w'.mH := by
    rw [hH, Units.val_neg, neg_smul]
  have eH : w'.gH.map F = ((-ε : ℤˣ) : ℤ) • w.gH := hmat _ _ _ hH'
  have eBH : w'.gBH.map F = ((-ε : ℤˣ) : ℤ) • w.gBH := hgen _ _ _ _ _ hH'
  have eL : (t'.L.map incl).map F = -t.L.map incl := by
    rw [hFm, ht2, Matrix.map_neg _ (map_neg _), hθ, Matrix.map_neg _ (map_neg _)]
  have eR : (t'.R'.map incl).map F = -t.R'.map incl := by
    rw [hFm, ht3, Matrix.map_neg _ (map_neg _), hθ, Matrix.map_neg _ (map_neg _)]
  have eC : (gC : Matrix ι ι (Alg R ι)).map F = ((-ε : ℤˣ) : ℤ) • gC := by
    ext i j
    exact hF _
  have eD : (gD : Matrix ι ι (Alg R ι)).map F = (ε : ℤ) • gD := by
    ext i j
    exact hF _
  refine ChainEquiv.of_tame (F := F) (mem_tame_of_triangular (fun _ => 0) hFd fun x =>
    ⟨Units.map (Int.castRingHom R).toMonoidHom (Gen.sign s ε x), ?_⟩) (intertwine hFd fun x => ?_)
  · have h : F (FreeAlgebra.ι R x) - ((Units.map (Int.castRingHom R).toMonoidHom
        (Gen.sign s ε x) : Rˣ) : R) • FreeAlgebra.ι R x = 0 := by
      simp [hF, Int.cast_smul_eq_zsmul]
    rw [h]
    exact zero_mem _
  · rw [hF, map_zsmul, signedDer_ι]
    cases x with
    | a p => simp [Twist.dGen]
    | b p =>
      have h : (signTwist R s).φ (FreeAlgebra.ι R p) = (s p : ℤ) • FreeAlgebra.ι R p := by
        simp [signTwist]
      simp only [Twist.dGen, hFi, ht1, signTwist_signTwist, Gen.sign, map_sub, h, map_zsmul,
        smul_sub]
    | c i j =>
      have h : (w'.gH - t'.L.map incl * w'.gA).map F =
          ((-ε : ℤˣ) : ℤ) • (w.gH - t.L.map incl * w.gA) := by
        rw [Matrix.map_sub _ (map_sub F), Matrix.map_mul, eH, eL, eA, Matrix.neg_mul,
          Matrix.mul_smul, smul_sub, Units.val_neg, neg_smul _ (t.L.map incl * _)]
      exact (congrFun (congrFun h i) j).symm
    | d i j =>
      have h : (w'.gA - w'.gH * t'.R'.map incl).map F =
          (ε : ℤ) • (w.gA - w.gH * t.R'.map incl) := by
        rw [Matrix.map_sub _ (map_sub F), Matrix.map_mul, eH, eR, eA, Units.val_neg, neg_smul,
          neg_mul_neg, Matrix.smul_mul, smul_sub]
      exact (congrFun (congrFun h i) j).symm
    | e i j =>
      have h : (w'.gBH - gC - t'.L.map incl * gD).map F =
          ((-ε : ℤˣ) : ℤ) • (w.gBH - gC - t.L.map incl * gD) := by
        rw [Matrix.map_sub _ (map_sub F), Matrix.map_sub _ (map_sub F), Matrix.map_mul, eBH, eL, eC,
          eD, Matrix.neg_mul, Matrix.mul_smul, smul_sub, smul_sub, Units.val_neg,
          neg_smul _ (t.L.map incl * _)]
      exact (congrFun (congrFun h i) j).symm
    | f i j =>
      have h : (w'.gB - gD - gC * t'.R'.map incl).map F =
          (ε : ℤ) • (w.gB - gD - gC * t.R'.map incl) := by
        rw [Matrix.map_sub _ (map_sub F), Matrix.map_sub _ (map_sub F), Matrix.map_mul, eB, eR, eC,
          eD, Units.val_neg, neg_smul, neg_mul_neg, Matrix.smul_mul, smul_sub, smul_sub]
      exact (congrFun (congrFun h i) j).symm

end NgDGA
