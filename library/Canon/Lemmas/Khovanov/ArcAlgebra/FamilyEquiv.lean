/-
Homotopy equivalences of tangle complexes from natural equivalences of the cubes of closures.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.ActionMatrix
import Canon.Lemmas.Khovanov.ArcAlgebra.MatrixComplex

/-!
# Homotopy equivalences from natural equivalences of all closures

Homotopy equivalences between the cubes of all closures of two codes that commute with the
matrices of the actions of the arc algebras assemble to a homotopy equivalence of the complexes
of bimodules.

## Main definitions and results

* `KhovanovArc.IsNaturalFamily`, `KhovanovArc.NaturallyEquivalent`.
* `KhovanovArc.isBimoduleMatrix_blockDiagonal`.
* `KhovanovArc.signTwist`: the sign change of the differential.
* `KhovanovArc.NaturallyEquivalent.nonempty_homotopyEquiv`.
-/

open Matrix TangleB Homology KhovanovB

namespace KhovanovArc

variable {m n : ℕ} {D D' : PD (2 * n) (2 * m)} {e e' : ℤ}

section Blocks

variable {a a' : Matching n} {c c' : Matching m}
  {κ : ∀ (D : PD (2 * n) (2 * m)) (s : D.State),
    (Circle D s a c → Bool) → (Circle D s a' c' → Bool) → ℤ}

/-- An action matrix times a matrix. -/
theorem actionMatrix_mul_apply {H : Type*} (M : Matrix (arcCube D a' c').Gen H ℤ) (s : D.State)
    (ℓ : Circle D s a c → Bool) (z : H) :
    (actionMatrix κ D * M) ⟨s, ℓ⟩ z =
      ∑ L : Circle D s a' c' → Bool, κ D s ℓ L * M ⟨s, L⟩ z := by
  refine (Matrix.mul_apply).trans ((Fintype.sum_sigma _).trans
    ((Fintype.sum_eq_single s fun u hu => ?_).trans (Finset.sum_congr rfl fun L _ => ?_)))
  · exact Finset.sum_eq_zero fun L _ => mul_eq_zero_of_left (dif_neg (Ne.symm hu)) _
  · exact congrArg (· * M ⟨s, L⟩ z) (dif_pos rfl)

/-- A matrix times an action matrix. -/
theorem mul_actionMatrix_apply {H : Type*} (M : Matrix H (arcCube D a c).Gen ℤ) (z : H)
    (t : D.State) (ℓ' : Circle D t a' c' → Bool) :
    (M * actionMatrix κ D) z ⟨t, ℓ'⟩ =
      ∑ L : Circle D t a c → Bool, M z ⟨t, L⟩ * κ D t L ℓ' := by
  refine (Matrix.mul_apply).trans ((Fintype.sum_sigma _).trans
    ((Fintype.sum_eq_single t fun u hu => ?_).trans (Finset.sum_congr rfl fun L _ => ?_)))
  · exact Finset.sum_eq_zero fun L _ => mul_eq_zero_of_right _ (dif_neg hu)
  · exact congrArg (M z ⟨t, L⟩ * ·) (dif_pos rfl)

end Blocks

/-- A family of matrices, one between the cubes of each closure of two codes, that commutes with
every local family of maps natural in saddles. -/
def IsNaturalFamily
    (M : ∀ p : Matching n × Matching m,
      Matrix (arcCube D p.1 p.2).Gen (arcCube D' p.1 p.2).Gen ℤ) : Prop :=
  ∀ (a a' : Matching n) (c c' : Matching m)
    (κ : ∀ (D : PD (2 * n) (2 * m)) (s : D.State),
      (Circle D s a c → Bool) → (Circle D s a' c' → Bool) → ℤ),
    IsLocalMap κ → IsSaddleNatural κ →
      actionMatrix κ D * M (a', c') = M (a, c) * actionMatrix κ D'

/-- An entry of a block diagonal matrix between two resolutions. -/
theorem block_blockDiagonal
    (M : ∀ p : Matching n × Matching m,
      Matrix (arcCube D p.1 p.2).Gen (arcCube D' p.1 p.2).Gen ℤ) (s : D.State) (t : D'.State)
    (p : Matching n × Matching m) (ℓ : Circle D s p.1 p.2 → Bool)
    (ℓ' : Circle D' t p.1 p.2 → Bool) :
    block (Matrix.blockDiagonal' M) s t ⟨p, ℓ⟩ ⟨p, ℓ'⟩ = M p ⟨s, ℓ⟩ ⟨t, ℓ'⟩ :=
  Matrix.blockDiagonal'_apply_eq M p _ _

/-- A block diagonal matrix has no entries between different closures. -/
theorem block_blockDiagonal_ne
    (M : ∀ p : Matching n × Matching m,
      Matrix (arcCube D p.1 p.2).Gen (arcCube D' p.1 p.2).Gen ℤ) (s : D.State) (t : D'.State)
    {v : Generator D s} {w : Generator D' t} (h : v.1 ≠ w.1) :
    block (Matrix.blockDiagonal' M) s t v w = 0 :=
  Matrix.blockDiagonal'_apply_ne M _ _ h

/-- **Natural families give bimodule matrices.** -/
theorem isBimoduleMatrix_blockDiagonal
    {M : ∀ p : Matching n × Matching m,
      Matrix (arcCube D p.1 p.2).Gen (arcCube D' p.1 p.2).Gen ℤ}
    (hM : IsNaturalFamily M)
    (hlab : ∀ p x y, M p x y ≠ 0 → CubeDegree.qDegree x - e = CubeDegree.qDegree y - e') :
    IsBimoduleMatrix e e' (Matrix.blockDiagonal' M) := by
  refine ⟨?_, fun s t x v => ?_, fun s t v y => ?_⟩
  · rintro ⟨p, g⟩ ⟨p', g'⟩ hne
    obtain rfl : p = p' := by_contra fun h => hne (Matrix.blockDiagonal'_apply_ne _ _ _ h)
    rw [Matrix.blockDiagonal'_apply_eq] at hne
    simp only [cubeLabel]
    linarith [hlab p g g' hne]
  · refine vecMul_bilinearOfCoeff (leftCoeff D s) _ (block (Matrix.blockDiagonal' M) s t)
      (leftCoeff D' t) ?_ x v
    rintro ⟨⟨c, d⟩, ℓ₁⟩ ⟨⟨a, c'⟩, ℓ₂⟩ ⟨⟨a', d'⟩, ℓ'⟩
    by_cases hc : c' = c
    · subst hc
      refine (sum_leftCoeff_mul D s a c' d ℓ₁ ℓ₂ _).trans ?_
      refine Eq.trans ?_ ((Fintype.sum_sigma _).trans (Fintype.sum_eq_single (a, c')
        fun q hq => Finset.sum_eq_zero fun L _ =>
          mul_eq_zero_of_left (block_blockDiagonal_ne M s t (Ne.symm hq)) _)).symm
      by_cases hw : a' = a ∧ d' = d
      · obtain ⟨rfl, rfl⟩ := hw
        simp only [block_blockDiagonal, leftCoeff_self, cubeGen, Matrix.blockDiagonal'_apply_eq]
        have h := congrFun (congrFun (hM a' a' c' d' _ (isLocalMap_left a' c' d' ℓ₁)
          (isSaddleNatural_left a' c' d' ℓ₁)) ⟨s, ℓ₂⟩) ⟨t, ℓ'⟩
        rwa [actionMatrix_mul_apply, mul_actionMatrix_apply] at h
      · refine (Finset.sum_eq_zero fun L _ => ?_).trans (Finset.sum_eq_zero fun L _ => ?_).symm
        · exact mul_eq_zero_of_right _ (block_blockDiagonal_ne M s t fun h =>
            hw ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩)
        · exact mul_eq_zero_of_right _ (leftCoeff_of_outer_ne D' t _ _ _ hw)
    · refine (Finset.sum_eq_zero fun u _ => ?_).trans (Finset.sum_eq_zero fun u _ => ?_).symm
      · exact mul_eq_zero_of_left (leftCoeff_of_ne D s _ _ _ hc) _
      · by_cases hu : (a, c') = u.1
        · exact mul_eq_zero_of_right _ (leftCoeff_of_ne D' t _ _ _ (by rw [← hu]; exact hc))
        · exact mul_eq_zero_of_left (block_blockDiagonal_ne M s t hu) _
  · refine vecMul_bilinearOfCoeff' (rightCoeff D s) _ (block (Matrix.blockDiagonal' M) s t)
      (rightCoeff D' t) ?_ v y
    rintro ⟨⟨b', c⟩, ℓ₁⟩ ⟨⟨a, b⟩, ℓ₂⟩ ⟨⟨a'', c''⟩, ℓ'⟩
    by_cases hb : b = b'
    · subst hb
      refine (sum_rightCoeff_mul D s a b c ℓ₁ ℓ₂ _).trans ?_
      refine Eq.trans ?_ ((Fintype.sum_sigma _).trans (Fintype.sum_eq_single (b, c)
        fun q hq => Finset.sum_eq_zero fun L _ =>
          mul_eq_zero_of_left (block_blockDiagonal_ne M s t (Ne.symm hq)) _)).symm
      by_cases hw : a'' = a ∧ c'' = c
      · obtain ⟨rfl, rfl⟩ := hw
        simp only [block_blockDiagonal, rightCoeff_self, cubeGen, Matrix.blockDiagonal'_apply_eq]
        have h := congrFun (congrFun (hM b a'' c'' c'' _ (isLocalMap_right a'' b c'' ℓ₂)
          (isSaddleNatural_right a'' b c'' ℓ₂)) ⟨s, ℓ₁⟩) ⟨t, ℓ'⟩
        rwa [actionMatrix_mul_apply, mul_actionMatrix_apply] at h
      · refine (Finset.sum_eq_zero fun L _ => ?_).trans (Finset.sum_eq_zero fun L _ => ?_).symm
        · exact mul_eq_zero_of_right _ (block_blockDiagonal_ne M s t fun h =>
            hw ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩)
        · exact mul_eq_zero_of_right _ (rightCoeff_of_outer_ne D' t _ _ _ hw)
    · refine (Finset.sum_eq_zero fun u _ => ?_).trans (Finset.sum_eq_zero fun u _ => ?_).symm
      · exact mul_eq_zero_of_left (rightCoeff_of_ne D s _ _ _ hb) _
      · by_cases hu : (b', c) = u.1
        · exact mul_eq_zero_of_right _ (rightCoeff_of_ne D' t _ _ _ (by rw [← hu]; exact hb))
        · exact mul_eq_zero_of_left (block_blockDiagonal_ne M s t hu) _

/-- Rescaling each resolution by an integer that depends on its height gives a bimodule matrix. -/
theorem isBimoduleMatrix_diagonal (u : ℤ → ℤ) :
    IsBimoduleMatrix e e (Matrix.diagonal fun g : CubeGen D => u (CubeDegree.height g.2)) := by
  have hblock : ∀ s t : D.State,
      block (Matrix.diagonal fun g : CubeGen D => u (CubeDegree.height g.2)) s t =
        u (Finset.univ.filter fun c => s c = true).card •
          block (1 : Matrix (CubeGen D) (CubeGen D) ℤ) s t := by
    intro s t
    ext v w
    simp only [block, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rfl
  refine ⟨fun g g' hne => ?_, fun s t x v => ?_, fun s t v y => ?_⟩
  · rw [show g = g' from by_contra fun h => hne (Matrix.diagonal_apply_ne _ h)]
  · rw [hblock, Matrix.vecMul_smul, Matrix.vecMul_smul, isBimoduleMatrix_one.left (e := e)
      (e' := e), map_zsmul]
  · rw [hblock, Matrix.vecMul_smul, Matrix.vecMul_smul, isBimoduleMatrix_one.right (e := e)
      (e' := e)]
    exact (LinearMap.map_smul₂ (rightMul D t) _ _ y).symm

/-- The zero matrix is a bimodule matrix. -/
theorem isBimoduleMatrix_zero : IsBimoduleMatrix e e (0 : Matrix (CubeGen D) (CubeGen D) ℤ) := by
  simpa using (isBimoduleMatrix_one (D := D) (e := e)).smul 0

/-- Multiplying a differential that raises the height by one with a sign gives an equivalent
complex: the generators are rescaled by powers of the sign. -/
noncomputable def signTwist (o : D.Orientation) :
    LabelledHtpyEquiv (complexMatrix o) (cubeDiff D) (cubeLabel (shiftDegree o))
      (cubeLabel (shiftDegree o)) (cubeLevel (D.xCount o)) (cubeLevel (D.xCount o)) :=
  LabelledHtpyEquiv.ofScaleEquiv (Equiv.refl _)
    (fun g => ((D.xCount o : ℤ) * CubeDegree.height g.2).negOnePow)
    (fun g g' => by
      by_cases h : cubeDiff D g g' = 0
      · simp [complexMatrix, h]
      · simp only [complexMatrix, Equiv.refl_apply, Matrix.smul_apply, smul_eq_mul,
          (cubeDiff_supported g g' h).2, mul_add, mul_one, Int.negOnePow_add, Units.val_mul]
        ring)
    (fun _ => rfl) fun _ => rfl

/-- The maps of the sign change are bimodule matrices. -/
theorem isBimoduleMatrix_signTwist (o : D.Orientation) :
    IsBimoduleMatrix (shiftDegree o) (shiftDegree o) (signTwist o).hom ∧
      IsBimoduleMatrix (shiftDegree o) (shiftDegree o) (signTwist o).inv := by
  constructor
  · convert isBimoduleMatrix_diagonal (D := D) (e := shiftDegree o)
      (fun h => ((((D.xCount o : ℤ) * h).negOnePow⁻¹ : ℤˣ) : ℤ)) using 1
    ext g g'
    simp only [signTwist, LabelledHtpyEquiv.ofScaleEquiv, Matrix.of_apply, Equiv.refl_apply,
      Matrix.diagonal_apply, eq_comm (a := g')]
    split_ifs with h
    · rw [h]
    · rfl
  · convert isBimoduleMatrix_diagonal (D := D) (e := shiftDegree o)
      (fun h => ((((D.xCount o : ℤ) * h).negOnePow : ℤˣ) : ℤ)) using 1
    ext g g'
    simp only [signTwist, LabelledHtpyEquiv.ofScaleEquiv, Matrix.of_apply, Equiv.refl_apply,
      Matrix.diagonal_apply]
    rfl

/-- The cubes of all closures of two codes are homotopy equivalent, the degree moving by `dq` and
the height by `dh`, by natural families of maps and homotopies. -/
def NaturallyEquivalent (D D' : PD (2 * n) (2 * m)) (dq dh : ℤ) : Prop :=
  ∃ E : ∀ p : Matching n × Matching m, LabelledHtpyEquiv (arcCube D p.1 p.2).mat
      (arcCube D' p.1 p.2).mat CubeDegree.qDegree (fun x => CubeDegree.qDegree x + dq)
      CubeDegree.height (fun x => CubeDegree.height x + dh),
    IsNaturalFamily (fun p => (E p).hom) ∧ IsNaturalFamily (fun p => (E p).inv) ∧
      IsNaturalFamily (fun p => (E p).htpy) ∧ IsNaturalFamily fun p => (E p).htpy'

/-- Equivalences that commute with every pair of action matrices are natural. -/
theorem NaturallyEquivalent.of_intertwines {dq dh : ℤ}
    (E : ∀ p : Matching n × Matching m, LabelledHtpyEquiv (arcCube D p.1 p.2).mat
      (arcCube D' p.1 p.2).mat CubeDegree.qDegree (fun x => CubeDegree.qDegree x + dq)
      CubeDegree.height (fun x => CubeDegree.height x + dh))
    (h : ∀ (a a' : Matching n) (c c' : Matching m)
      (κ : ∀ (D : PD (2 * n) (2 * m)) (s : D.State),
        (Circle D s a c → Bool) → (Circle D s a' c' → Bool) → ℤ),
      IsLocalMap κ → IsSaddleNatural κ →
        LabelledHtpyEquiv.Intertwines (E (a, c)) (E (a', c')) (actionMatrix κ D)
          (actionMatrix κ D')) :
    NaturallyEquivalent D D' dq dh :=
  ⟨E, fun a a' c c' κ h₁ h₂ => (h a a' c c' κ h₁ h₂).hom,
    fun a a' c c' κ h₁ h₂ => (h a a' c c' κ h₁ h₂).inv,
    fun a a' c c' κ h₁ h₂ => (h a a' c c' κ h₁ h₂).htpy,
    fun a a' c c' κ h₁ h₂ => (h a a' c c' κ h₁ h₂).htpy'⟩

/-- A block diagonal matrix is supported on related generators of one closure. -/
theorem supported_blockDiagonal {P : CubeGen D → CubeGen D' → Prop}
    {M : ∀ p : Matching n × Matching m,
      Matrix (arcCube D p.1 p.2).Gen (arcCube D' p.1 p.2).Gen ℤ}
    (h : ∀ p x y, M p x y ≠ 0 → P ⟨p, x⟩ ⟨p, y⟩) : Supported (Matrix.blockDiagonal' M) P := by
  rintro ⟨p, x⟩ ⟨p', y⟩ hne
  obtain rfl : p = p' := by_contra fun h' => hne (Matrix.blockDiagonal'_apply_ne _ _ _ h')
  rw [Matrix.blockDiagonal'_apply_eq] at hne
  exact h p x y hne

/-- **Natural equivalences of all closures give a homotopy equivalence of the complexes of
bimodules**, if the shifts differ as the degree and the height do. -/
theorem NaturallyEquivalent.nonempty_homotopyEquiv {dq dh : ℤ}
    (h : NaturallyEquivalent D D' dq dh) {o : D.Orientation} {o' : D'.Orientation}
    (hx : (D.xCount o : ℤ) = D'.xCount o' + dh) (he : shiftDegree o' = shiftDegree o - dq) :
    Nonempty (HomotopyEquiv (tangleComplex D o) (tangleComplex D' o')) := by
  obtain ⟨E, h₁, h₂, h₃, h₄⟩ := h
  let F : LabelledHtpyEquiv (cubeDiff D) (cubeDiff D') (cubeLabel (shiftDegree o))
      (cubeLabel (shiftDegree o')) (cubeLevel (D.xCount o)) (cubeLevel (D'.xCount o')) :=
    { hom := Matrix.blockDiagonal' fun p => (E p).hom
      inv := Matrix.blockDiagonal' fun p => (E p).inv
      htpy := Matrix.blockDiagonal' fun p => (E p).htpy
      htpy' := Matrix.blockDiagonal' fun p => (E p).htpy'
      hom_comm := by simp only [cubeDiff, ← Matrix.blockDiagonal'_mul, (E _).hom_comm]
      inv_comm := by simp only [cubeDiff, ← Matrix.blockDiagonal'_mul, (E _).inv_comm]
      hom_inv := by
        simp only [cubeDiff, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_add]
        exact (congrArg Matrix.blockDiagonal' (funext fun p => (E p).hom_inv)).trans
          Matrix.blockDiagonal'_one
      inv_hom := by
        simp only [cubeDiff, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_add]
        exact (congrArg Matrix.blockDiagonal' (funext fun p => (E p).inv_hom)).trans
          Matrix.blockDiagonal'_one
      hom_supp := supported_blockDiagonal fun p x y hne => by
        obtain ⟨hl, ht⟩ := (E p).hom_supp x y hne
        simp only [cubeLabel, cubeLevel] at *
        omega
      inv_supp := supported_blockDiagonal fun p x y hne => by
        obtain ⟨hl, ht⟩ := (E p).inv_supp x y hne
        simp only [cubeLabel, cubeLevel] at *
        omega
      htpy_supp := supported_blockDiagonal fun p x y hne => by
        obtain ⟨hl, ht⟩ := (E p).htpy_supp x y hne
        simp only [cubeLabel, cubeLevel] at *
        omega
      htpy'_supp := supported_blockDiagonal fun p x y hne => by
        obtain ⟨hl, ht⟩ := (E p).htpy'_supp x y hne
        simp only [cubeLabel, cubeLevel] at *
        omega }
  have k₁ : IsBimoduleMatrix (shiftDegree o) (shiftDegree o') F.hom :=
    isBimoduleMatrix_blockDiagonal h₁ fun p x y hne => by
      have := ((E p).hom_supp x y hne).1
      omega
  have k₂ : IsBimoduleMatrix (shiftDegree o') (shiftDegree o) F.inv :=
    isBimoduleMatrix_blockDiagonal h₂ fun p x y hne => by
      have := ((E p).inv_supp x y hne).1
      omega
  have k₃ : IsBimoduleMatrix (shiftDegree o) (shiftDegree o) F.htpy :=
    isBimoduleMatrix_blockDiagonal h₃ fun p x y hne => by
      have := ((E p).htpy_supp x y hne).1
      omega
  have k₄ : IsBimoduleMatrix (shiftDegree o') (shiftDegree o') F.htpy' :=
    isBimoduleMatrix_blockDiagonal h₄ fun p x y hne => by
      have := ((E p).htpy'_supp x y hne).1
      omega
  obtain ⟨l₁, l₂⟩ := isBimoduleMatrix_signTwist o
  obtain ⟨r₁, r₂⟩ := isBimoduleMatrix_signTwist o'
  refine nonempty_homotopyEquiv_of_matrix (((signTwist o).trans F).trans (signTwist o').symm)
    ((l₁.mul k₁).mul r₂) (r₁.mul (k₂.mul l₂)) ?_ ?_
  · exact (isBimoduleMatrix_zero.add ((l₁.mul k₃).mul l₂)).add
      (((l₁.mul k₁).mul isBimoduleMatrix_zero).mul (k₂.mul l₂))
  · exact isBimoduleMatrix_zero.add
      ((r₁.mul (k₄.add ((k₂.mul isBimoduleMatrix_zero).mul k₁))).mul r₂)

end KhovanovArc
