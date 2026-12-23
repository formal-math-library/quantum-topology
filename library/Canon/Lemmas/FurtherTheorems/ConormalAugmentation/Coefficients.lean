/-
Augmentations of the algebra of a braid word over rings over the coefficients.
-/
import Canon.Lemmas.NgDGA.KnotDifferential
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.WordTwist
import Canon.Lemmas.FurtherProofs.KnotContact.Windows.UnknotTests

/-!
# The algebra of a braid word over another ring

The algebra of a braid word at four units of a ring `R` gives the algebra at their images in an
`R`-algebra `S`.  So its augmentations to `S` are those of the algebra over `S`.

## Main results

* `FurtherTheorems.ConormalAugmentation.changeCoefficients_differentialGen`: the two algebras.
* `FurtherTheorems.ConormalAugmentation.exists_isAugmentation_iff`: augmentations to `S`.
* `FurtherTheorems.ConormalAugmentation.isSemifree_differentialGen`: the algebra of a word is semifree.
-/

noncomputable section

namespace FurtherTheorems.ConormalAugmentation

open KnotContact NgDGA Braid Windows

section Coefficients

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}

/-- The map of free algebras that changes the coefficients. -/
def changeCoefficients (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (X : Type*) :
    FreeAlgebra R X →ₐ[R] FreeAlgebra S X :=
  FreeAlgebra.lift R (FreeAlgebra.ι S)

/-- Generators go to generators. -/
@[simp]
theorem changeCoefficients_ι {X : Type*} (x : X) :
    changeCoefficients R S X (FreeAlgebra.ι R x) = FreeAlgebra.ι S x :=
  FreeAlgebra.lift_ι_apply _ _

/-- Coefficients go to their images. -/
@[simp]
theorem changeCoefficients_algebraMap {X : Type*} (r : R) :
    changeCoefficients R S X (algebraMap R _ r) = algebraMap S _ (algebraMap R S r) := by
  rw [AlgHom.commutes]
  rfl

/-- Multiples go to multiples. -/
@[simp]
theorem changeCoefficients_smul {X : Type*} (r : R) (x : FreeAlgebra R X) :
    changeCoefficients R S X (r • x) = algebraMap R S r • changeCoefficients R S X x := by
  rw [Algebra.smul_def, map_mul, changeCoefficients_algebraMap, ← Algebra.smul_def]

/-- Words with integer coefficients stay the same. -/
theorem changeCoefficients_lift_int {X : Type*} (x : FreeAlgebra ℤ X) :
    changeCoefficients R S X (FreeAlgebra.lift ℤ (FreeAlgebra.ι R) x) =
      FreeAlgebra.lift ℤ (FreeAlgebra.ι S) x := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 p => simp
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The twist of a word has integer coefficients. -/
theorem twist_eq_baseChange (R : Type*) [CommRing R] (w : List (Fin (n - 1) × Bool)) :
    (⟨braidAction R n w, leftMatrix R n w, rightMatrix R n w⟩ : Twist R (Fin n)) =
      Twist.baseChange R ⟨braidAction ℤ n w, leftMatrix ℤ n w, rightMatrix ℤ n w⟩ := by
  rw [← braidTwist_mk, ← braidTwist_mk, Thin.baseChange_braidTwist]

/-- The action of a word on the cords over both rings. -/
theorem changeCoefficients_braidAction (w : List (Fin (n - 1) × Bool))
    (p : {p : Fin n × Fin n // p.1 ≠ p.2}) :
    changeCoefficients R S _ (braidAction R n w (FreeAlgebra.ι R p)) =
      braidAction S n w (FreeAlgebra.ι S p) := by
  have h1 := congrArg (fun t : Twist R (Fin n) => t.φ (FreeAlgebra.ι R p)) (twist_eq_baseChange R w)
  have h2 := congrArg (fun t : Twist S (Fin n) => t.φ (FreeAlgebra.ι S p)) (twist_eq_baseChange S w)
  simp only [Twist.baseChange, MonoidHom.coe_mk, OneHom.coe_mk, FreeAlgebra.lift_ι_apply] at h1 h2
  rw [h1, h2, changeCoefficients_lift_int]

/-- The left matrix of a word over both rings. -/
theorem map_changeCoefficients_leftMatrix (w : List (Fin (n - 1) × Bool)) :
    (leftMatrix R n w).map (changeCoefficients R S _) = leftMatrix S n w := by
  have h1 := congrArg Twist.L (twist_eq_baseChange R w)
  have h2 := congrArg Twist.L (twist_eq_baseChange S w)
  simp only [Twist.baseChange, MonoidHom.coe_mk, OneHom.coe_mk] at h1 h2
  rw [h1, h2]
  ext i j
  exact changeCoefficients_lift_int _

/-- The right matrix of a word over both rings. -/
theorem map_changeCoefficients_rightMatrix (w : List (Fin (n - 1) × Bool)) :
    (rightMatrix R n w).map (changeCoefficients R S _) = rightMatrix S n w := by
  have h1 := congrArg Twist.R' (twist_eq_baseChange R w)
  have h2 := congrArg Twist.R' (twist_eq_baseChange S w)
  simp only [Twist.baseChange, MonoidHom.coe_mk, OneHom.coe_mk] at h1 h2
  rw [h1, h2]
  ext i j
  exact changeCoefficients_lift_int _

/-- The change of coefficients commutes with the inclusion of the cords. -/
theorem changeCoefficients_ofCord (x : CordAlgebra R (Fin n)) :
    changeCoefficients R S _ (ofCord x) = ofCord (changeCoefficients R S _ x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 p => simp [ofCord]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The matrices of the cords over both rings. -/
theorem map_triangleMatrix (x y z : R) (v : {p : Fin n × Fin n // p.1 ≠ p.2} → Generator (Fin n)) :
    (triangleMatrix x y z fun p => FreeAlgebra.ι R (v p)).map (changeCoefficients R S _) =
      triangleMatrix (algebraMap R S x) (algebraMap R S y) (algebraMap R S z)
        fun p => FreeAlgebra.ι S (v p) := by
  ext i j
  simp only [Matrix.map_apply, triangleMatrix]
  split_ifs
  · exact changeCoefficients_algebraMap z
  all_goals simp

/-- Diagonal matrices of coefficients over both rings. -/
theorem map_diagonal (c : Fin n → R) :
    (Matrix.diagonal fun i => algebraMap R (FreeAlgebra R (Generator (Fin n))) (c i)).map
        (changeCoefficients R S _) =
      Matrix.diagonal fun i => algebraMap S _ (algebraMap R S (c i)) := by
  rw [Matrix.diagonal_map (map_zero _)]
  exact congrArg Matrix.diagonal (funext fun i => changeCoefficients_algebraMap (c i))

/-- Matrices of cords over both rings. -/
theorem map_map_ofCord (M : Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n))) :
    (M.map ofCord).map (changeCoefficients R S _) =
      (M.map (changeCoefficients R S _)).map ofCord := by
  ext i j
  exact changeCoefficients_ofCord _

private theorem differentialGen_e (lam μ U V : Rˣ) (w : List (Fin (n - 1) × Bool)) (i j : Fin n) :
    differentialGen n lam μ U V w (.e i j) =
      (triangleMatrix (U : R) (-(μ : R)) 0 (fun p => FreeAlgebra.ι R (Generator.b p)) -
        Matrix.of (fun i j => FreeAlgebra.ι R (Generator.c i j)) -
        Matrix.diagonal (fun i => algebraMap R _ (longitudeDiagonal n lam μ U V w i : R)) *
          (leftMatrix R n w).map ofCord * Matrix.of fun i j => FreeAlgebra.ι R (Generator.d i j) :
        Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n)))) i j := rfl

private theorem differentialGen_f (lam μ U V : Rˣ) (w : List (Fin (n - 1) × Bool)) (i j : Fin n) :
    differentialGen n lam μ U V w (.f i j) =
      (triangleMatrix (1 : R) (-((V : R) * μ)) 0 (fun p => FreeAlgebra.ι R (Generator.b p)) -
        Matrix.of (fun i j => FreeAlgebra.ι R (Generator.d i j)) -
        Matrix.of (fun i j => FreeAlgebra.ι R (Generator.c i j)) * ((rightMatrix R n w).map ofCord *
          Matrix.diagonal fun i => algebraMap R _ ((longitudeDiagonal n lam μ U V w i)⁻¹ : Rˣ)) :
        Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n)))) i j := rfl

/-- The algebra of a word over one ring gives that over another. -/
theorem changeCoefficients_differentialGen (lam μ U V : Rˣ) (w : List (Fin (n - 1) × Bool))
    (g : Generator (Fin n)) :
    let f := Units.map (algebraMap R S : R →* S)
    changeCoefficients R S _ (differentialGen n lam μ U V w g) =
      differentialGen n (f lam) (f μ) (f U) (f V) w g := by
  intro f
  have hc (i : Fin n) : longitudeDiagonal n (f lam) (f μ) (f U) (f V) w i =
      f (longitudeDiagonal n lam μ U V w i) := by
    simp only [longitudeDiagonal]
    split_ifs <;> simp
  have hf (u : Rˣ) : (f u : S) = algebraMap R S u := rfl
  have hι (x : Fin n → Fin n → Generator (Fin n)) :
      (Matrix.of fun i j => FreeAlgebra.ι R (x i j)).map (changeCoefficients R S _) =
        Matrix.of fun i j => FreeAlgebra.ι S (x i j) := by
    ext i j
    simp
  have hmap (M : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n)))) (i j : Fin n) :
      changeCoefficients R S _ (M i j) = (M.map (changeCoefficients R S _)) i j := rfl
  cases g with
  | a p => simp [differentialGen]
  | b p =>
    simp only [differentialGen, map_sub, changeCoefficients_smul, changeCoefficients_ι,
      changeCoefficients_ofCord, changeCoefficients_braidAction, hc, ← map_inv, ← map_mul, hf]
  | c i j =>
    simp only [differentialGen, hmap, Matrix.map_sub _ (map_sub _), Matrix.map_mul,
      map_triangleMatrix, map_diagonal, map_map_ofCord, map_changeCoefficients_leftMatrix, hc, hf,
      map_neg, map_mul, map_sub, map_one]
  | d i j =>
    simp only [differentialGen, hmap, Matrix.map_sub _ (map_sub _), Matrix.map_mul,
      map_triangleMatrix, map_diagonal, map_map_ofCord, map_changeCoefficients_rightMatrix, hc, hf,
      map_neg, map_mul, map_sub, map_one, ← map_inv]
  | e i j =>
    rw [differentialGen_e, differentialGen_e]
    simp only [hmap, Matrix.map_sub _ (map_sub _), Matrix.map_mul, hι,
      map_triangleMatrix, map_diagonal, map_map_ofCord, map_changeCoefficients_leftMatrix, hc, hf,
      map_neg, map_zero]
  | f i j =>
    rw [differentialGen_f, differentialGen_f]
    simp only [hmap, Matrix.map_sub _ (map_sub _), Matrix.map_mul, hι,
      map_triangleMatrix, map_diagonal, map_map_ofCord, map_changeCoefficients_rightMatrix, hc, hf,
      map_neg, map_mul, map_one, map_zero, ← map_inv]

/-- The augmentations of the algebra of a word to a ring over the coefficients are those of the
algebra over that ring. -/
theorem exists_isAugmentation_iff (lam μ U V : Rˣ) (w : List (Fin (n - 1) × Bool)) :
    let f := Units.map (algebraMap R S : R →* S)
    (∃ g : FreeAlgebra R (Generator (Fin n)) →ₐ[R] S,
        IsAugmentation Generator.degree (differentialGen n lam μ U V w) g) ↔
      ∃ ε : FreeAlgebra S (Generator (Fin n)) →ₐ[S] S,
        (∀ g : Generator (Fin n), g.degree ≠ 0 → ε (FreeAlgebra.ι S g) = 0) ∧
          ∀ x, ε (differential n (f lam) (f μ) (f U) (f V) w x) = 0 := by
  intro f
  constructor
  · rintro ⟨g, hg⟩
    let ε : FreeAlgebra S (Generator (Fin n)) →ₐ[S] S :=
      FreeAlgebra.lift S fun x => g (FreeAlgebra.ι R x)
    have h : (ε.restrictScalars R).comp (changeCoefficients R S _) = g := by
      ext x
      simp [ε]
    have hε : IsAugmentation Generator.degree
        (differentialGen n (f lam) (f μ) (f U) (f V) w) ε := by
      refine ⟨fun x hx => by simpa [ε] using hg.map_ι x hx, fun x => ?_⟩
      rw [← changeCoefficients_differentialGen]
      exact (DFunLike.congr_fun h _).trans (hg.map_d x)
    exact ⟨ε, hε.map_ι, hε.map_signedDer⟩
  · rintro ⟨ε, h, h'⟩
    refine ⟨(ε.restrictScalars R).comp (changeCoefficients R S _), fun x hx => ?_, fun x => ?_⟩
    · simpa using h x hx
    · have h1 := h' (FreeAlgebra.ι S x)
      rw [differential, signedDer_ι, ← changeCoefficients_differentialGen] at h1
      exact h1

end Coefficients

section Semifree

variable {R : Type*} [CommRing R] {X Y : Type*} {deg : X → ℕ} {d : X → FreeAlgebra R X}
  {deg' : Y → ℕ} {d' : Y → FreeAlgebra R Y} {n : ℕ}

/-- An algebra that is chain equivalent to a semifree one is semifree. -/
theorem isSemifree_of_chainEquiv (h : ChainEquiv deg d deg' d') (hd : IsSemifree deg d) :
    IsSemifree deg' d' := by
  obtain ⟨e, he, F, hF, hc⟩ := h
  obtain ⟨G, hG, -, hGF⟩ := exists_tame_inverse hF
  have he' (y : Y) : deg (e.symm y) = deg' y := by rw [← he, e.apply_symm_apply]
  have h1 (p : FreeAlgebra R Y) : rename R e (G (F (rename R e.symm p))) = p := by
    rw [← AlgHom.mul_apply, hGF, AlgHom.one_apply]
    simp [rename_rename]
  have h2 {k : ℕ} {p : FreeAlgebra R Y} (hp : p ∈ homog R deg' k) :
      F (rename R e.symm p) ∈ homog R deg k :=
    map_mem_homog (tame_mem_homog hF) (rename_mem_homog he' hp)
  have h3 {k : ℕ} {p : FreeAlgebra R X} (hp : p ∈ homog R deg k) :
      rename R e (G p) ∈ homog R deg' k :=
    rename_mem_homog he (map_mem_homog (tame_mem_homog hG) hp)
  have h4 (p : FreeAlgebra R Y) : signedDer deg' d' p =
      rename R e (G (signedDer deg d (F (rename R e.symm p)))) := by
    rw [chainEquiv_apply he hF hc, h1]
  refine ⟨fun y => ?_, fun y hy => ?_, fun y => ?_⟩
  · rw [← signedDer_ι deg' d' y, h4]
    exact h3 (signedDer_mem_homog hd.mem_homog hd.eq_zero (h2 (ι_mem_homog deg' y)))
  · rw [← signedDer_ι deg' d' y, h4, signedDer_eq_zero_of_mem_homog_zero hd.eq_zero
      (h2 (hy ▸ ι_mem_homog deg' y)), map_zero, map_zero]
  · rw [h4, ← hc, hd.signedDer_signedDer, map_zero, map_zero]

/-- The algebra of a braid word is semifree. -/
theorem isSemifree_differentialGen (lam μ U V : Rˣ) (w : List (Fin (n - 1) × Bool)) :
    IsSemifree Generator.degree (differentialGen n lam μ U V w) := by
  refine isSemifree_of_chainEquiv (chainEquiv_differentialGen n lam μ U V w)
    ⟨fun x => Twist.dGen_mem_homog x, fun x hx => ?_, fun x => ?_⟩
  · cases x <;> simp_all [Gen.deg, knotGen, braidGen, Twist.dGen]
  · have h := Twist.diff_diff ((braidTwist_isValid ((1 : Rˣ) : R) ((-(V * μ) : Rˣ) : R) (U : R)
      ((-μ : Rˣ) : R) (BraidGroup.mk n (FreeGroup.mk w))).mul (scaleTwist_isValid _ (firstScale
        (longitudeUnit lam μ U V n (Multiplicative.toAdd (BraidGroup.exponentSum n
          (BraidGroup.mk n (FreeGroup.mk w)))))))) (FreeAlgebra.ι R x)
    rwa [Twist.diff, signedDer_ι] at h

end Semifree

end FurtherTheorems.ConormalAugmentation
