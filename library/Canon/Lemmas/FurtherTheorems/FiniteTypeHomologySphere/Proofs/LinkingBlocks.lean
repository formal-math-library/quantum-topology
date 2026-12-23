/-
A diagonal and a codiagonal for Lagrangian cobordisms out of the disc, by linking matrices.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.LinkingCalculus
import Canon.Lemmas.Checks.Clasper.Proofs.OneNode
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.TensorFunctor
import Canon.Lemmas.FiniteTypeFoundations.Topology.YGraphSurgeries
import Canon.Lemmas.StatementNotions.RelativeCobordism.HalfTurn

/-!
# Diagonals and codiagonals by linking matrices

The linking matrix of a class of Lagrangian cobordisms has a block between the top and the bottom
and a block at the bottom, and the blocks determine the class up to `Y₁`-equivalence.  So there are
cobordisms which double a given class from the disc up to `Y₁`-equivalence, and ones which bring two
classes with the same linking matrix together.

## Main definitions

* `FurtherTheorems.FiniteTypeHomologySphere.HasBlocks c A B`: the class `c` has the blocks `A`, `B`.
* `FurtherTheorems.FiniteTypeHomologySphere.IsDiagonal B Δ`: `Δ` is a diagonal for `B`.

## Main results

* `FurtherTheorems.FiniteTypeHomologySphere.exists_codiagonal`.
* `FurtherTheorems.FiniteTypeHomologySphere.IsDiagonal.comp_ykEquivalent`, `comp_id_tensor`,
  `exists_comp_tensor`.
-/

open FiniteTypeFoundations Matrix

noncomputable section

namespace FurtherTheorems.FiniteTypeHomologySphere

variable {g f h k : ℕ}

/-- The linking matrix of the class `c` has the block `A` between the top and the bottom and the
block `B` at the bottom. -/
def HasBlocks (c : LagrangianClass g f) (A : Matrix (Fin g) (Fin f) ℤ)
    (B : Matrix (Fin f) (Fin f) ℤ) : Prop :=
  c.HasLinking (fromBlocks 0 A Aᵀ B)

/-- Classes with the same blocks are `Y₁`-equivalent. -/
theorem HasBlocks.ykEquivalent {a b : LagrangianClass g f} {A : Matrix (Fin g) (Fin f) ℤ}
    {B : Matrix (Fin f) (Fin f) ℤ} (ha : HasBlocks a A B) (hb : HasBlocks b A B) :
    YkEquivalent 1 a.1 b.1 :=
  (eqvGen_of_reflTransGen (linkingCalculus.reach ha hb)).mono
    fun _ _ ⟨M, N, hM, hN, h⟩ => ⟨M, N, hM, hN, h.isYkSurgery_one⟩

/-- Classes which are `Y₁`-equivalent have the same blocks. -/
theorem HasBlocks.of_ykEquivalent {a b : LagrangianClass g f} {A : Matrix (Fin g) (Fin f) ℤ}
    {B : Matrix (Fin f) (Fin f) ℤ} (ha : HasBlocks a A B) (h : YkEquivalent 1 a.1 b.1) :
    HasBlocks b A B :=
  hasLinking_of_mem_yGraphClass ha (Checks.OneNodeClasper.mem_yGraphClass_iff.2 h)

theorem HasBlocks.comp {a : LagrangianClass g h} {b : LagrangianClass h f}
    {A : Matrix (Fin g) (Fin h) ℤ} {B : Matrix (Fin h) (Fin h) ℤ} {A' : Matrix (Fin h) (Fin f) ℤ}
    {B' : Matrix (Fin f) (Fin f) ℤ} (ha : HasBlocks a A B) (hb : HasBlocks b A' B') :
    HasBlocks (LagrangianClass.comp a b) (A * A') (B' + A'ᵀ * B * A') :=
  linkingCalculus.comp ha hb

theorem hasBlocks_id (g : ℕ) : HasBlocks (idClass g) 1 0 := by
  rw [HasBlocks, transpose_one]
  exact linkingCalculus.identity g

/-- Two square blocks on the diagonal. -/
abbrev diagBlocks {m n m' n' : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (A' : Matrix (Fin m') (Fin n') ℤ) :
    Matrix (Fin (m + m')) (Fin (n + n')) ℤ :=
  (fromBlocks A 0 0 A').submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem HasBlocks.tensor {a : LagrangianClass g f} {b : LagrangianClass h k}
    {A : Matrix (Fin g) (Fin f) ℤ} {B : Matrix (Fin f) (Fin f) ℤ} {A' : Matrix (Fin h) (Fin k) ℤ}
    {B' : Matrix (Fin k) (Fin k) ℤ} (ha : HasBlocks a A B) (hb : HasBlocks b A' B') :
    HasBlocks (LagrangianClass.tensor a b) (diagBlocks A A') (diagBlocks B B') := by
  refine (congrArg (LagrangianClass.HasLinking _) ?_).mp (linkingCalculus.tensor ha hb)
  ext i j
  obtain ⟨i, rfl⟩ := (juxIndex g f h k).surjective i
  obtain ⟨j, rfl⟩ := (juxIndex g f h k).surjective j
  simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;> simp [juxIndex]

/-- Every class has blocks. -/
theorem exists_hasBlocks (a : LagrangianClass g f) :
    ∃ (A : Matrix (Fin g) (Fin f) ℤ) (B : Matrix (Fin f) (Fin f) ℤ), B.IsSymm ∧ HasBlocks a A B :=
  linkingCalculus.shape a

/-- Every symmetric pair of blocks occurs. -/
theorem exists_of_blocks (A : Matrix (Fin g) (Fin f) ℤ) {B : Matrix (Fin f) (Fin f) ℤ}
    (hB : B.IsSymm) : ∃ a : LagrangianClass g f, HasBlocks a A B :=
  linkingCalculus.realise A B hB

/-- Renaming the genus at the bottom renames the indices. -/
theorem HasBlocks.cast_bottom {a : LagrangianClass g f} {A : Matrix (Fin g) (Fin f) ℤ}
    {B : Matrix (Fin f) (Fin f) ℤ} (ha : HasBlocks a A B) (e : f = k) :
    HasBlocks (cast (congrArg (LagrangianClass g) e) a)
      (A.submatrix id (Fin.cast e.symm)) (B.submatrix (Fin.cast e.symm) (Fin.cast e.symm)) := by
  subst e
  exact ha

/-- Renaming the genus at the top renames the indices. -/
theorem HasBlocks.cast_top {a : LagrangianClass g f} {A : Matrix (Fin g) (Fin f) ℤ}
    {B : Matrix (Fin f) (Fin f) ℤ} (ha : HasBlocks a A B) (e : g = k) :
    HasBlocks (cast (congrArg (LagrangianClass · f) e) a) (A.submatrix (Fin.cast e.symm) id) B := by
  subst e
  exact ha

/-- The product over the disc is a unit on the left, the genera renamed. -/
theorem idClass_zero_tensor (X : LagrangianClass g f) :
    cast (congrArg₂ LagrangianClass (Nat.zero_add g) (Nat.zero_add f)) ((idClass 0).tensor X) =
      X := by
  have key : ∀ {p q p' q' : ℕ} (e : p = p') (e' : q = q') (x : LagrangianClass p q),
      (cast (congrArg₂ LagrangianClass e e') x).1 =
        cast (congrArg₂ CobordismClass e e') x.1 := by
    rintro p q p' q' rfl rfl x
    rfl
  exact Subtype.ext ((key (Nat.zero_add g) (Nat.zero_add f) _).trans
    (StatementNotions.RelativeCobordism.identity_zero_tensor X.1))

theorem lagrangian_comp_assoc (a : LagrangianClass g h) (b : LagrangianClass h k)
    (c : LagrangianClass k f) :
    LagrangianClass.comp (LagrangianClass.comp a b) c =
      LagrangianClass.comp a (LagrangianClass.comp b c) :=
  Subtype.ext (CobordismClass.comp_assoc a.1 b.1 c.1)

/-- The unit on the left, above a class. -/
theorem idClass_zero_tensor_comp (X : LagrangianClass 0 g) (b : LagrangianClass (0 + g) f) :
    LagrangianClass.comp ((idClass 0).tensor X) b =
      LagrangianClass.comp X (cast (congrArg (LagrangianClass · f) (Nat.zero_add g)) b) := by
  have key : ∀ {q : ℕ} (e : q = g) (Y : LagrangianClass 0 q) (b : LagrangianClass q f),
      cast (congrArg (LagrangianClass 0) e) Y = X → LagrangianClass.comp Y b =
        LagrangianClass.comp X (cast (congrArg (LagrangianClass · f) e) b) := by
    rintro q rfl Y b rfl
    rfl
  exact key (Nat.zero_add g) _ b (idClass_zero_tensor X)

/-- The unit on the left, below a class. -/
theorem comp_idClass_zero_tensor (b : LagrangianClass f (0 + g)) (X : LagrangianClass g 0) :
    LagrangianClass.comp b ((idClass 0).tensor X) =
      LagrangianClass.comp (cast (congrArg (LagrangianClass f) (Nat.zero_add g)) b) X := by
  have key : ∀ {q : ℕ} (e : q = g) (Y : LagrangianClass q 0) (b : LagrangianClass f q),
      cast (congrArg (LagrangianClass · 0) e) Y = X → LagrangianClass.comp b Y =
        LagrangianClass.comp (cast (congrArg (LagrangianClass f) e) b) X := by
    rintro q rfl Y b rfl
    rfl
  exact key (Nat.zero_add g) _ b (idClass_zero_tensor X)

/-- A sum is its left summand above its right one. -/
theorem tensor_eq_comp (a : LagrangianClass g f) (b : LagrangianClass h k) :
    a.tensor b = LagrangianClass.comp (a.tensor (idClass h)) ((idClass f).tensor b) := by
  rw [LagrangianClass.comp_tensor]
  exact congrArg₂ LagrangianClass.tensor (Subtype.ext (CobordismClass.comp_identity a.1).symm)
    (Subtype.ext (CobordismClass.identity_comp b.1).symm)

/-- A sum is its right summand above its left one. -/
theorem tensor_eq_comp' (a : LagrangianClass g f) (b : LagrangianClass h k) :
    a.tensor b = LagrangianClass.comp ((idClass g).tensor b) (a.tensor (idClass k)) := by
  rw [LagrangianClass.comp_tensor]
  exact congrArg₂ LagrangianClass.tensor (Subtype.ext (CobordismClass.identity_comp a.1).symm)
    (Subtype.ext (CobordismClass.comp_identity b.1).symm)

/-- Renamed indices lie in the right summand. -/
theorem symm_cast_zero_add (i : Fin g) :
    finSumFinEquiv.symm (Fin.cast (Nat.zero_add g).symm i) = Sum.inr i :=
  (Equiv.symm_apply_eq _).2 (Fin.ext (by simp))

variable {B : Matrix (Fin g) (Fin g) ℤ}

/-- **A codiagonal** for the classes from the disc with a given linking matrix. -/
theorem exists_codiagonal (hB : B.IsSymm) : ∃ μ : LagrangianClass (g + g) g,
    ∀ (P : LagrangianClass 0 g) (A₀ : Matrix (Fin 0) (Fin g) ℤ), HasBlocks P A₀ B →
      YkEquivalent 1 (LagrangianClass.comp ((idClass g).tensor P) μ).1 (idClass g).1 ∧
      ∃ α : LagrangianClass g g, YkEquivalent 1 α.1 (idClass g).1 ∧
        ∀ X : LagrangianClass 0 g,
          LagrangianClass.comp (P.tensor X) μ = LagrangianClass.comp X α := by
  obtain ⟨μ, hμ⟩ := exists_of_blocks (g := g + g) (f := g)
    ((fromRows 1 1).submatrix finSumFinEquiv.symm id) hB.neg
  refine ⟨μ, fun P A₀ hP => ⟨?_, _, ?_, fun X => by
    rw [tensor_eq_comp', lagrangian_comp_assoc]
    exact idClass_zero_tensor_comp X _⟩⟩
  · have h := ((hasBlocks_id g).tensor hP).comp hμ
    refine HasBlocks.ykEquivalent (B := 0) (A := 1) ?_ (hasBlocks_id g)
    convert h using 1
    · rw [diagBlocks, submatrix_mul_equiv, fromBlocks_mul_fromRows]
      ext i j
      obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
      · simp
        rfl
      · exact i.elim0
    · rw [diagBlocks, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
        transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
      simp
  · have h := ((hP.tensor (hasBlocks_id g)).comp hμ).cast_top (Nat.zero_add g)
    refine HasBlocks.ykEquivalent (B := 0) (A := 1) ?_ (hasBlocks_id g)
    convert h using 1
    · rw [diagBlocks, submatrix_mul_equiv, fromBlocks_mul_fromRows]
      ext i j
      simp only [submatrix_apply, symm_cast_zero_add]
      simp
    · rw [diagBlocks, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
        transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
      simp

/-- The class `Δ` has the linking matrix of a diagonal for the classes from the disc with the
linking matrix `B`. -/
def IsDiagonal (B : Matrix (Fin g) (Fin g) ℤ) (Δ : LagrangianClass g (g + g)) : Prop :=
  HasBlocks Δ ((fromCols 1 1).submatrix id finSumFinEquiv.symm)
    ((-fromBlocks 0 B B 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)

/-- Diagonals exist. -/
theorem exists_isDiagonal (hB : B.IsSymm) : ∃ Δ, IsDiagonal B Δ :=
  exists_of_blocks _
    ((IsSymm.neg (isSymm_fromBlocks_iff.2 ⟨transpose_zero, hB, hB, transpose_zero⟩)).submatrix _)

namespace IsDiagonal

variable {Δ : LagrangianClass g (g + g)} (hΔ : IsDiagonal B Δ)

include hΔ

/-- A diagonal doubles a class from the disc up to `Y₁`-equivalence. -/
theorem comp_ykEquivalent {P : LagrangianClass 0 g} {A₀ : Matrix (Fin 0) (Fin g) ℤ}
    (hP : HasBlocks P A₀ B) :
    YkEquivalent 1 (LagrangianClass.comp P Δ).1 (P.tensor P).1 := by
  refine (HasBlocks.comp hP hΔ).ykEquivalent ?_
  convert hP.tensor hP using 1
  · ext i
    exact i.elim0
  · ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    simp only [Matrix.add_apply, mul_apply, transpose_apply, submatrix_apply,
      Equiv.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j <;> simp [one_apply]

/-- A class to the disc in the second place of a diagonal leaves the identity. -/
theorem comp_id_tensor (E : LagrangianClass g 0) :
    YkEquivalent 1 (LagrangianClass.comp Δ ((idClass g).tensor E)).1 (idClass g).1 := by
  obtain ⟨AE, BE, -, hE⟩ := exists_hasBlocks E
  have h := HasBlocks.comp hΔ ((hasBlocks_id g).tensor hE)
  refine HasBlocks.ykEquivalent (B := 0) (A := 1) ?_ (hasBlocks_id g)
  convert h using 1
  · rw [diagBlocks, submatrix_mul_equiv, fromCols_mul_fromBlocks]
    ext i j
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
    · simp
      rfl
    · exact j.elim0
  · rw [diagBlocks, diagBlocks, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
      fromBlocks_transpose, fromBlocks_neg, fromBlocks_multiply, fromBlocks_multiply]
    ext i j
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
    · obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
      · simp
      · exact i.elim0
    · exact j.elim0

/-- A class to the disc in the first place of a diagonal leaves a class near the identity. -/
theorem exists_comp_tensor (E : LagrangianClass g 0) : ∃ α : LagrangianClass g g,
    YkEquivalent 1 α.1 (idClass g).1 ∧ ∀ X : LagrangianClass g 0,
      LagrangianClass.comp Δ (E.tensor X) = LagrangianClass.comp α X := by
  obtain ⟨AE, BE, -, hE⟩ := exists_hasBlocks E
  refine ⟨_, ?_, fun X => by
    rw [tensor_eq_comp, ← lagrangian_comp_assoc]
    exact comp_idClass_zero_tensor _ X⟩
  have h := (HasBlocks.comp hΔ (hE.tensor (hasBlocks_id g))).cast_bottom (Nat.zero_add g)
  refine HasBlocks.ykEquivalent (B := 0) (A := 1) ?_ (hasBlocks_id g)
  convert h using 1
  · rw [diagBlocks, submatrix_mul_equiv, fromCols_mul_fromBlocks]
    ext i j
    simp only [submatrix_apply, symm_cast_zero_add]
    simp
  · rw [diagBlocks, diagBlocks, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
      fromBlocks_transpose, fromBlocks_neg, fromBlocks_multiply, fromBlocks_multiply]
    ext i j
    simp only [submatrix_apply, Matrix.add_apply, symm_cast_zero_add]
    simp

end IsDiagonal

end FurtherTheorems.FiniteTypeHomologySphere

end
