/-
Solutions of the gluing equations are limits of solutions with generic triangles.
-/
import Canon.Lemmas.FockGoncharov.Atlas.GluingEquations
import Canon.Lemmas.FockGoncharov.Atlas.TripleNormalForm
import Mathlib.Topology.Instances.Matrix

/-!
# Generic approximation of glued flags

A generic line through given frames at the corners makes the triangles generic for all small
non-zero parameters, and the matrix on an edge follows the frames through the adapted frame of an
opposite pair, whose flag and whose reversed flag are the given ones.  So a solution of the gluing
equations with opposite flags on every side is a limit of solutions with generic triangles.

## Main definitions and statements

* `Matrix.exists_lower_mul_upper`: non-zero leading minors give a lower times an upper triangular
  factor.
* `FockGoncharov.oppositeFrame`: the frame of an opposite pair.
* `FockGoncharov.exists_generic_approximation`: the approximation.
-/

open Filter Matrix Topology
open scoped MatrixGroups

namespace Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-- A matrix with non-zero leading minors is the product of a lower unitriangular and an upper
triangular matrix. -/
theorem exists_lower_mul_upper {Q : Matrix (Fin m) (Fin m) K}
    (hQ : ∀ (n : ℕ) (hn : n ≤ m), leadingMinor Q n hn ≠ 0) :
    ∃ L U : Matrix (Fin m) (Fin m) K, L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧
      U.IsUpperTriangular ∧ U.det ≠ 0 ∧ Q = L * U := by
  set P := Equiv.Perm.permMatrix K (Fin.revPerm : Equiv.Perm (Fin m)) with hP
  have hPapp : ∀ (A : Matrix (Fin m) (Fin m) K) i j, (P * A) i j = A i.rev j := fun A i j => by
    simp [hP, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul]
  have hPP : P * P = 1 := by
    ext i j
    rw [hPapp]
    simp [hP, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, one_apply, Fin.rev_rev]
  have hdet : (P * Q).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero (fun h => ?_) (hQ m le_rfl)
    simpa [h] using congrArg Matrix.det hPP
  obtain ⟨s, x, U, hU, hU₀, hPQ⟩ := exists_bruhat hdet
  set M := Equiv.Perm.permMatrix K s.symm * cellMatrix s x with hM
  have hminor : ∀ (n : ℕ) (hn : n ≤ m),
      ((P * M).submatrix (Fin.castLE hn) (Fin.castLE hn)).det ≠ 0 := fun n hn => by
    have h := hQ n hn
    rw [leadingMinor, show Q = (P * M) * U by rw [Matrix.mul_assoc, ← hPQ, ← Matrix.mul_assoc, hPP,
      Matrix.one_mul], submatrix_castLE_mul_upper _ hU, det_mul] at h
    exact left_ne_zero_of_mul h
  have hs : s = Fin.revPerm := by
    refine Equiv.ext fun j => ?_
    induction j using WellFoundedLT.induction with
    | _ j ih =>
    by_contra hne
    refine hminor (j + 1) j.isLt (det_eq_zero_of_column_eq_zero (Fin.last (j : ℕ)) fun i => ?_)
    obtain ⟨k, hk⟩ := s.surjective (Fin.castLE j.isLt i).rev
    simp only [submatrix_apply, hPapp, hM, ← hk, symm_permMatrix_mul_apply,
      Equiv.symm_apply_apply, cellMatrix_apply]
    have hlast : Fin.castLE j.isLt (Fin.last (j : ℕ)) = j := Fin.ext rfl
    rw [hlast]
    split_ifs with hmem hkj
    · obtain ⟨hjk, hlt⟩ := mem_inversionSet.1 hmem
      rcases (Nat.lt_succ_iff.1 i.isLt).lt_or_eq with hi | hi
      · have hki : k = Fin.castLE j.isLt i :=
          s.injective (hk.trans (ih _ hi).symm)
        exact absurd (hki ▸ hjk : j < Fin.castLE j.isLt i) (Fin.le_def.2 hi.le).not_gt
      · have hij : Fin.castLE j.isLt i = j := Fin.ext hi
        rw [hk, hij] at hlt
        have hl : (s j).rev < j := by rwa [← Fin.rev_lt_rev, Fin.rev_rev]
        exact absurd (s.injective ((ih _ hl).trans (by simp))) hl.ne
    · rw [hkj] at hk
      rcases (Nat.lt_succ_iff.1 i.isLt).lt_or_eq with hi | hi
      · exact absurd (s.injective (hk.trans (ih _ hi).symm)) (Fin.lt_def.2 hi).ne'
      · rw [show Fin.castLE j.isLt i = j from Fin.ext hi] at hk
        exact absurd hk hne
    · rfl
  refine ⟨cellMatrix s x, U, fun i j h => cellMatrix_of_lt s x h, cellMatrix_self s x, hU, hU₀, ?_⟩
  rw [show Q = P * (P * Q) by rw [← Matrix.mul_assoc, hPP, Matrix.one_mul], hPQ,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  subst hs
  simp [← hP, hPP, Fin.revPerm_symm]

end Matrix

namespace FockGoncharov

variable {m : ℕ}

theorem coe_revFrame {K : Type*} [Field K] :
    ((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      Equiv.Perm.permMatrix K (Fin.revPerm : Equiv.Perm (Fin m)) := by
  ext i j
  simp [revFrame, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]

/-- A frame whose flag is that of `X` and whose reversed flag is that of `Y`, for opposite `X` and
`Y`. -/
noncomputable def oppositeFrame (X Y : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  X * (Equiv.Perm.permMatrix ℂ (Fin.revPerm : Equiv.Perm (Fin m)) *
    lowerFactor (Equiv.Perm.permMatrix ℂ (Fin.revPerm : Equiv.Perm (Fin m)) * (X.adjugate * Y)) *
    Equiv.Perm.permMatrix ℂ (Fin.revPerm : Equiv.Perm (Fin m)))

/-- The adapted frame gives both flags back. -/
theorem exists_oppositeFrame (X Y : GL (Fin m) ℂ)
    (h : IsOppositePair (X : Matrix (Fin m) (Fin m) ℂ) Y) :
    ∃ C : GL (Fin m) ℂ, (C : Matrix (Fin m) (Fin m) ℂ) = oppositeFrame X Y ∧
      ((C : Flag ℂ m) = X) ∧ (((C * revFrame : GL (Fin m) ℂ) : Flag ℂ m) = Y) := by
  set R := Equiv.Perm.permMatrix ℂ (Fin.revPerm : Equiv.Perm (Fin m)) with hR
  have hRR : R * R = 1 := by
    rw [hR, ← coe_revFrame]
    exact (revFrame : GL (Fin m) ℂ).val_inv
  obtain ⟨L, U, hL, hL₁, hU, hU₀, hQ⟩ := exists_lower_mul_upper h
  rw [← hR] at hQ
  have hLdet : L.det ≠ 0 := by simp [det_of_isLowerTriangular _ hL, hL₁]
  have hC : oppositeFrame (X : Matrix (Fin m) (Fin m) ℂ) Y = X * (R * L * R) := by
    rw [oppositeFrame, ← hR, hQ, lowerFactor_mul_upper hL hL₁ hU hU₀]
  have hB : (R * L * R).det ≠ 0 := by
    rw [det_mul, det_mul]
    have : R.det ≠ 0 := left_ne_zero_of_mul
      (show R.det * R.det ≠ 0 by rw [← det_mul, hRR, det_one]; exact one_ne_zero)
    positivity
  let B : GL (Fin m) ℂ := GeneralLinearGroup.mkOfDetNeZero _ hB
  have hBb : B ∈ HigherTeichmuller.borelUpper m ℂ := by
    intro i j hij
    show (R * L * R) i j = 0
    rw [hR, show Equiv.Perm.permMatrix ℂ (Fin.revPerm : Equiv.Perm (Fin m)) * L *
        Equiv.Perm.permMatrix ℂ (Fin.revPerm : Equiv.Perm (Fin m)) = L.submatrix Fin.rev Fin.rev by
      ext k l
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
        Fin.revPerm_symm], submatrix_apply]
    exact hL (show i.rev < j.rev from Fin.rev_lt_rev.2 hij)
  refine ⟨X * B, hC.symm, QuotientGroup.mk_mul_of_mem _ hBb, ?_⟩
  have hd : ((X : Matrix (Fin m) (Fin m) ℂ).det)⁻¹ ≠ 0 :=
    inv_ne_zero ((isUnit_iff_isUnit_det _).1 X.isUnit).ne_zero
  have hV : (((X : Matrix (Fin m) (Fin m) ℂ).det)⁻¹ • U).det ≠ 0 := by
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ hd) hU₀
  let V : GL (Fin m) ℂ := GeneralLinearGroup.mkOfDetNeZero _ hV
  have hY : Y = X * B * revFrame * V := by
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, Units.val_mul, coe_revFrame, ← hR]
    show (Y : Matrix (Fin m) (Fin m) ℂ) = X * (R * L * R) * R *
      (((X : Matrix (Fin m) (Fin m) ℂ).det)⁻¹ • U)
    rw [Matrix.mul_smul, Matrix.mul_assoc _ (R * L * R) R, Matrix.mul_assoc (R * L) R R, hRR,
      Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_assoc R L U, ← hQ, ← Matrix.mul_assoc R, hRR,
      Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_adjugate, smul_mul, Matrix.one_mul,
      inv_smul_smul₀ ((isUnit_iff_isUnit_det _).1 X.isUnit).ne_zero]
  have hVb : V ∈ HigherTeichmuller.borelUpper m ℂ := fun i j hij => by
    show (((X : Matrix (Fin m) (Fin m) ℂ).det)⁻¹ • U) i j = 0
    rw [Matrix.smul_apply, hU hij, smul_zero]
  conv_rhs => rw [hY]
  exact (QuotientGroup.mk_mul_of_mem _ hVb).symm

/-- The adapted frame depends continuously on an opposite pair. -/
theorem continuousAt_oppositeFrame {X Y : ℂ → Matrix (Fin m) (Fin m) ℂ} {t : ℂ}
    (hX : ContinuousAt X t) (hY : ContinuousAt Y t) (h : IsOppositePair (X t) (Y t)) :
    ContinuousAt (fun u => oppositeFrame (X u) (Y u)) t := by
  set R := Equiv.Perm.permMatrix ℂ (Fin.revPerm : Equiv.Perm (Fin m)) with hR
  have hQ : ContinuousAt (fun u => R * ((X u).adjugate * Y u)) t :=
    continuousAt_const.mul ((continuous_id.matrix_adjugate.continuousAt.comp hX).mul hY)
  have hsub : ∀ {n : ℕ} (f g : Fin n → Fin m), Continuous fun Q : Matrix (Fin m) (Fin m) ℂ =>
      (Q.submatrix f g).det := fun f g => (continuous_id.matrix_submatrix f g).matrix_det
  refine hX.mul ((continuousAt_const.mul ?_).mul continuousAt_const)
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
  refine ((hsub _ _).continuousAt.comp hQ).div ((hsub _ _).continuousAt.comp hQ) ?_
  exact h _ _

/-- Opposite pairs stay opposite near by. -/
theorem eventually_isOppositePair {X Y : ℂ → Matrix (Fin m) (Fin m) ℂ} {t : ℂ}
    (hX : ContinuousAt X t) (hY : ContinuousAt Y t) (h : IsOppositePair (X t) (Y t)) :
    ∀ᶠ u in 𝓝 t, IsOppositePair (X u) (Y u) := by
  have h1 : ∀ n : Fin (m + 1), ∀ᶠ u in 𝓝 t, leadingMinor
      (Equiv.Perm.permMatrix ℂ (Fin.revPerm : Equiv.Perm (Fin m)) * ((X u).adjugate * Y u)) n
      (Nat.lt_succ_iff.1 n.isLt) ≠ 0 := fun n =>
    ((continuous_id.matrix_submatrix _ _).matrix_det.continuousAt.comp
      (continuousAt_const.mul ((continuous_id.matrix_adjugate.continuousAt.comp hX).mul hY)))
      |>.eventually_ne (h n (Nat.lt_succ_iff.1 n.isLt))
  filter_upwards [eventually_all.2 h1] with u hu n hn
  exact hu ⟨n, Nat.lt_succ_of_le hn⟩

/-- A line of matrices through an invertible one is invertible at all small non-zero parameters. -/
theorem eventually_det_line_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (hB : B.det ≠ 0) : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (A + t • (B - A)).det ≠ 0 := by
  set p : Polynomial ℂ := (A.map ⇑(Polynomial.C : ℂ →+* Polynomial ℂ) +
    (Polynomial.X : Polynomial ℂ) • (B - A).map ⇑(Polynomial.C : ℂ →+* Polynomial ℂ)).det with hp
  have hev : ∀ t, p.eval t = (A + t • (B - A)).det := fun t => by
    rw [hp, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp
  have hp0 : p ≠ 0 := fun h => hB (by simpa [h] using (hev 1).symm)
  refine ((Polynomial.finite_setOfPred_isRoot hp0).eventually_cofinite_notMem.filter_mono
    (nhdsNE_le_cofinite 0)).mono fun t ht h => ht ?_
  rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hev, h]

/-- The line through two frames at the parameter `t`. -/
noncomputable def lineFrame (g G : GL (Fin m) ℂ) (t : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  (g : Matrix (Fin m) (Fin m) ℂ) + t • ((G : Matrix (Fin m) (Fin m) ℂ) - g)

/-- The triangle spanned by lines towards a generic one is generic at all small non-zero
parameters. -/
theorem eventually_isGenericTriple_line (g G : Fin 3 → GL (Fin m) ℂ)
    (hG : IsGenericTriple fun i => (G i : Flag ℂ m)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ h : ∀ i, (lineFrame (g i) (G i) t).det ≠ 0,
      IsGenericTriple fun i => (GeneralLinearGroup.mkOfDetNeZero _ (h i) : Flag ℂ m) := by
  rw [isGenericTriple_mk_iff] at hG
  have h1 : ∀ a ∈ Finset.Nat.antidiagonalTuple 3 m, ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      HigherTeichmuller.wedgeMinor (fun i => (lineFrame (g i) (G i) t)ᵀ) a ≠ 0 := by
    intro a ha
    have ha' : ∑ i, a i = m := Finset.Nat.mem_antidiagonalTuple.1 ha
    have hB := hG a ha'
    simp only [HigherTeichmuller.wedgeMinor, dif_pos ha'] at hB ⊢
    refine (eventually_det_line_ne_zero (Matrix.of fun j : Fin m => fun c =>
      (g (finSigmaFinEquiv.symm (Fin.cast ha'.symm j)).1 : Matrix (Fin m) (Fin m) ℂ)ᵀ
        (Fin.castLE ((Finset.single_le_sum (fun i _ => Nat.zero_le (a i))
          (Finset.mem_univ _)).trans ha'.le) (finSigmaFinEquiv.symm (Fin.cast ha'.symm j)).2) c)
      _ hB).mono fun t ht => ne_of_eq_of_ne (congrArg Matrix.det ?_) ht
    ext j c
    simp [lineFrame, HigherTeichmuller.colFrames]
  filter_upwards [(Filter.eventually_all_finset _).2 h1] with t ht h
  exact (isGenericTriple_mk_iff _).2 fun a ha =>
    ht a (Finset.Nat.mem_antidiagonalTuple.2 ha)

theorem flag_smul_mk {K : Type*} [Field K] (A g : GL (Fin m) K) :
    ProjGenLinGroup.mk A • (g : Flag K m) = ((A * g : GL (Fin m) K) : Flag K m) :=
  rfl

/-- A class that carries a flag to another, moved along two pairs of frames. -/
theorem flag_transfer {K : Type*} [Field K] {A C C' D D' : GL (Fin m) K}
    {x x' y y' : Flag K m} (b : Flag K m) (hC : ProjGenLinGroup.mk C • b = y)
    (hD : ProjGenLinGroup.mk D • b = x) (hA : ProjGenLinGroup.mk A • x = x')
    (hC' : ProjGenLinGroup.mk C' • b = y') (hD' : ProjGenLinGroup.mk D' • b = x') :
    ProjGenLinGroup.mk (C' * D'⁻¹ * A * D * C⁻¹) • y = y' := by
  simp only [map_mul, map_inv, mul_smul, ← hC, inv_smul_smul, hD, hA]
  rw [← hD', inv_smul_smul, hC']

theorem revFrame_mul_self {K : Type*} [Field K] :
    (revFrame : GL (Fin m) K) * revFrame = 1 :=
  Units.ext (revFrame : GL (Fin m) K).val_inv

variable {F E : Type*} [Fintype F] {g₀ : F × Fin 3 → GL (Fin m) ℂ}
  {σ τ : E → F × Fin 3} {z : GluingData F E m}

/-- **Generic approximation.**  A solution of the gluing equations with opposite flags on every
side is a limit of solutions with generic triangles. -/
theorem exists_generic_approximation (hz : z ∈ edgeDomain F E m) (h0 : gluingMap g₀ σ τ z = 0)
    (hopp : ∀ q, IsOppositePair (cornerFrame g₀ z q) (cornerFrame g₀ z (nextCorner q))) :
    ∃ (g : ℕ → F × Fin 3 → GL (Fin m) ℂ) (a : ℕ → E → GL (Fin m) ℂ),
      (∀ n f, IsGenericTriple fun i => (g n (f, i) : Flag ℂ m)) ∧
      (∀ n e, ProjGenLinGroup.mk (a n e) • (g n (σ e) : Flag ℂ m) = g n (nextCorner (τ e)) ∧
        ProjGenLinGroup.mk (a n e) • (g n (nextCorner (σ e)) : Flag ℂ m) = g n (τ e)) ∧
      (∀ q, Tendsto (fun n => (g n q : Matrix (Fin m) (Fin m) ℂ)) atTop
        (𝓝 (cornerFrame g₀ z q))) ∧
      ∀ e, Tendsto (fun n => (a n e : Matrix (Fin m) (Fin m) ℂ)) atTop (𝓝 (edgeValue z e)) := by
  classical
  obtain ⟨G₀, hG₀, -⟩ := exists_vertexCoordinate_eq (K := ℂ) (m := m) (fun _ => 1)
    fun _ => one_ne_zero
  choose G hG using fun i => QuotientGroup.mk_surjective (G₀ i)
  obtain rfl : G₀ = fun i => (G i : Flag ℂ m) := funext fun i => (hG i).symm
  let X : F × Fin 3 → GL (Fin m) ℂ := fun q =>
    GeneralLinearGroup.mkOfDetNeZero _ (det_cornerFrame_ne_zero g₀ z q)
  let A : E → GL (Fin m) ℂ := fun e => GeneralLinearGroup.mkOfDetNeZero _ (hz e)
  let Γ : F × Fin 3 → ℂ → Matrix (Fin m) (Fin m) ℂ := fun q => lineFrame (X q) (G q.2)
  have hΓ : ∀ q, ContinuousAt (Γ q) 0 := fun q => by
    unfold Γ lineFrame
    fun_prop
  have hΓ0 : ∀ q, Γ q 0 = cornerFrame g₀ z q := fun q => by simp [Γ, lineFrame, X]
  have h1 : ∀ q, ∀ᶠ t in 𝓝[≠] (0 : ℂ), (Γ q t).det ≠ 0 := fun q => by
    have h := eventually_det_line_ne_zero (X q : Matrix (Fin m) (Fin m) ℂ)
      (G q.2 : Matrix (Fin m) (Fin m) ℂ) ((isUnit_iff_isUnit_det _).1 (G q.2).isUnit).ne_zero
    exact h
  have h2 : ∀ f, ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ h : ∀ i, (Γ (f, i) t).det ≠ 0,
      IsGenericTriple fun i => (GeneralLinearGroup.mkOfDetNeZero _ (h i) : Flag ℂ m) := fun f =>
    eventually_isGenericTriple_line (fun i => X (f, i)) G hG₀
  have h3 : ∀ q, ∀ᶠ t in 𝓝[≠] (0 : ℂ), IsOppositePair (Γ q t) (Γ (nextCorner q) t) := fun q =>
    nhdsWithin_le_nhds (eventually_isOppositePair (hΓ q) (hΓ (nextCorner q))
      (by rw [hΓ0, hΓ0]; exact hopp q))
  have hgood := (eventually_all.2 h1).and ((eventually_all.2 h2).and (eventually_all.2 h3))
  obtain ⟨t, ht, htg⟩ := exists_seq_forall_of_frequently hgood.frequently
  let g : ℕ → F × Fin 3 → GL (Fin m) ℂ := fun n q =>
    GeneralLinearGroup.mkOfDetNeZero _ ((htg n).1 q)
  choose C hCv hC₁ hC₂ using fun n q =>
    exists_oppositeFrame (g n q) (g n (nextCorner q)) ((htg n).2.2 q)
  choose D hDv hD₁ hD₂ using fun q =>
    exists_oppositeFrame (X q) (X (nextCorner q)) (hopp q)
  have hedge : ∀ e, ProjGenLinGroup.mk (A e) • (X (σ e) : Flag ℂ m) = X (nextCorner (τ e)) ∧
      ProjGenLinGroup.mk (A e) • (X (nextCorner (σ e)) : Flag ℂ m) = X (τ e) := fun e => by
    refine ⟨(smul_flag_eq_iff _ _ _).2 fun i j hij => ?_,
      (smul_flag_eq_iff _ _ _).2 fun i j hij => ?_⟩
    · exact congrFun (congrFun h0 (e, 0)) ⟨(i, j), by simp [mem_inversionSet, hij]⟩
    · exact congrFun (congrFun h0 (e, 1)) ⟨(i, j), by simp [mem_inversionSet, hij]⟩
  let a : ℕ → E → GL (Fin m) ℂ := fun n e =>
    C n (τ e) * revFrame * (D (τ e) * revFrame)⁻¹ * A e * D (σ e) * (C n (σ e))⁻¹
  refine ⟨g, a, fun n f => (htg n).2.1 f fun i => (htg n).1 (f, i), fun n e => ⟨?_, ?_⟩,
    fun q => ?_, fun e => ?_⟩
  · refine flag_transfer ((1 : GL (Fin m) ℂ) : Flag ℂ m) ?_ ?_ (hedge e).1 ?_ ?_
    · rw [flag_smul_mk, mul_one]
      exact hC₁ n (σ e)
    · rw [flag_smul_mk, mul_one]
      exact hD₁ (σ e)
    · rw [flag_smul_mk, mul_one]
      exact hC₂ n (τ e)
    · rw [flag_smul_mk, mul_one]
      exact hD₂ (τ e)
  · refine flag_transfer ((revFrame : GL (Fin m) ℂ) : Flag ℂ m) ?_ ?_ (hedge e).2 ?_ ?_
    · rw [flag_smul_mk]
      exact hC₂ n (σ e)
    · rw [flag_smul_mk]
      exact hD₂ (σ e)
    · rw [flag_smul_mk, mul_assoc, revFrame_mul_self, mul_one]
      exact hC₁ n (τ e)
    · rw [flag_smul_mk, mul_assoc, revFrame_mul_self, mul_one]
      exact hD₁ (τ e)
  · have h1 := (hΓ q).tendsto.comp (tendsto_nhdsWithin_iff.1 ht).1
    rw [hΓ0] at h1
    exact h1
  · let Φ : ℂ → Matrix (Fin m) (Fin m) ℂ := fun u =>
      oppositeFrame (Γ (τ e) u) (Γ (nextCorner (τ e)) u) * (revFrame : GL (Fin m) ℂ) *
        (((D (τ e) * revFrame)⁻¹ * A e * D (σ e) : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) *
        (oppositeFrame (Γ (σ e) u) (Γ (nextCorner (σ e)) u))⁻¹
    have hD0 : ∀ q, oppositeFrame (Γ q 0) (Γ (nextCorner q) 0) =
        (D q : Matrix (Fin m) (Fin m) ℂ) := fun q => by
      rw [hΓ0, hΓ0]
      exact (hDv q).symm
    have hc : ∀ q, ContinuousAt (fun u => oppositeFrame (Γ q u) (Γ (nextCorner q) u)) 0 := fun q =>
      continuousAt_oppositeFrame (hΓ q) (hΓ _) (by rw [hΓ0, hΓ0]; exact hopp q)
    have hΦ : ContinuousAt Φ 0 := by
      refine (((hc _).mul continuousAt_const).mul continuousAt_const).mul
        (ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv _ ?_) (hc _))
      rw [hD0, Ring.inverse_eq_inv']
      exact continuousAt_inv₀ ((isUnit_iff_isUnit_det _).1 (D (σ e)).isUnit).ne_zero
    have hΦ0 : Φ 0 = edgeValue z e := by
      simp only [Φ, hD0]
      rw [← Matrix.coe_units_inv, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
        ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]
      rfl
    have h1 := hΦ.tendsto.comp (tendsto_nhdsWithin_iff.1 ht).1
    rw [hΦ0] at h1
    refine h1.congr fun n => ?_
    simp only [Function.comp, Φ, a, Units.val_mul, Matrix.coe_units_inv, hCv, Matrix.mul_assoc]
    rfl

end FockGoncharov
