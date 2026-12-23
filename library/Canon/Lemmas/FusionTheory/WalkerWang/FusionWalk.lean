/-
Walks of a string end round a fusion vertex as transposed walks of the dual string.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.FusionStep
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingPairing

/-!
# Walks round a fusion vertex

The mirror of a walk at a splitting vertex, run backwards, is a walk at a fusion vertex. On all
pairs of a state and a junction its matrix is, through the bending of the junctions, the transpose
of the matrix of the walk of the dual string, times the twists of the steps.

## Main definitions

* `FusionTheory.FusionVertex.bendMatrix`: the bending on all pairs of a state and a junction.
* `FusionTheory.FusionVertex.walkScalar`: the twist between a walk and its mirror.

## Main results

* `FusionTheory.FusionVertex.exists_place_eq`: the pairs that fit at a position are trees.
* `FusionTheory.FusionVertex.prod_localStep_mul_bendMatrix`: the matrices correspond.
* `FusionTheory.FusionVertex.mul_bendMatrix_conjTranspose`: bending back loses nothing on a
  matrix with columns that fit.
-/

namespace FusionTheory

open CombinatorialMapB Matrix SplittingVertex

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] {T : FusionTheory M}

namespace FusionVertex

variable {s s' : M}

variable (T) in
/-- A state and a junction. -/
abbrev Pairs : Type u :=
  (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)

variable (T s) in
/-- A tree at the mirror of a position, with any labels outside the end. -/
abbrev AllTrees (P : Pos) : Type u :=
  Σ K : M × M × M, Tree T s P K.1 K.2.1 K.2.2

variable (T s) in
/-- A tree at a position of a splitting vertex, with any labels outside the end. -/
abbrev AllSplittingTrees (P : Pos) : Type u :=
  Σ K : M × M × M, SplittingVertex.Tree T s P K.1 K.2.1 K.2.2

variable (T s) in
/-- The state and junction of a tree, with any labels outside the end. -/
def placeAll (P : Pos) (t : AllTrees T s P) : Pairs T :=
  place T s t.2

variable (T s) in
/-- The state and junction of a tree of a splitting vertex. -/
def pairAll (P : Pos) (t : AllSplittingTrees T s P) : Pairs T :=
  (t.2.state, t.2.junction)

/-- A tree with any labels outside is determined by its state and junction. -/
theorem placeAll_injective : ∀ P : Pos, Function.Injective (placeAll T s P)
  | (.root, true), ⟨⟨_, _, _⟩, _, _, _⟩, ⟨⟨_, _, _⟩, _, _, _⟩, h => by
    simp only [placeAll, place, Prod.mk.injEq] at h; cases h.1; cases h.2; rfl
  | (.root, false), ⟨⟨_, _, _⟩, _, _, _⟩, ⟨⟨_, _, _⟩, _, _, _⟩, h => by
    simp only [placeAll, place, Prod.mk.injEq] at h; cases h.1; cases h.2; rfl
  | (.fst, true), ⟨⟨_, _, _⟩, _, _, _⟩, ⟨⟨_, _, _⟩, _, _, _⟩, h => by
    simp only [placeAll, place, Prod.mk.injEq] at h; cases h.1; cases h.2; rfl
  | (.fst, false), ⟨⟨_, _, _⟩, _, _, _⟩, ⟨⟨_, _, _⟩, _, _, _⟩, h => by
    simp only [placeAll, place, Prod.mk.injEq] at h; cases h.1; cases h.2; rfl
  | (.snd, true), ⟨⟨_, _, _⟩, _, _, _⟩, ⟨⟨_, _, _⟩, _, _, _⟩, h => by
    simp only [placeAll, place, Prod.mk.injEq] at h; cases h.1; cases h.2; rfl
  | (.snd, false), ⟨⟨_, _, _⟩, _, _, _⟩, ⟨⟨_, _, _⟩, _, _, _⟩, h => by
    simp only [placeAll, place, Prod.mk.injEq] at h; cases h.1; cases h.2; rfl

/-- A tree of a splitting vertex is determined by its state and junction. -/
theorem pairAll_injective (P : Pos) : Function.Injective (pairAll T s P) := by
  rintro ⟨⟨u, a, c⟩, t⟩ ⟨⟨u', a', c'⟩, t'⟩ h
  have h' := eq_of_state_junction (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2
  cases h'
  rfl

/-- An entry of the inclusion matrix of a family of pairs, with the family in the columns. -/
theorem submatrix_one_right_apply {ι : Type*} (f : ι → Pairs T) (X : Pairs T) (p : ι) :
    (1 : Matrix (Pairs T) (Pairs T) ℂ).submatrix id f X p = if X = f p then 1 else 0 :=
  Matrix.one_apply

/-- An entry of the inclusion matrix of a family of pairs, with the family in the rows. -/
theorem submatrix_one_left_apply {ι : Type*} (f : ι → Pairs T) (p : ι) (X : Pairs T) :
    (1 : Matrix (Pairs T) (Pairs T) ℂ).submatrix f id p X = if f p = X then 1 else 0 :=
  Matrix.one_apply

/-- The bending of the junctions at a position on all pairs of a state and a junction. -/
noncomputable def bendMatrix (q : T.V s' s T.one) (P : Pos) :
    Matrix (Pairs T) (Pairs T) ℂ :=
  (1 : Matrix (Pairs T) (Pairs T) ℂ).submatrix id (placeAll T s P) *
    blockDiagonal' (fun K : M × M × M => bendTree q P K.1 K.2.1 K.2.2) *
      (1 : Matrix (Pairs T) (Pairs T) ℂ).submatrix (pairAll T s' P) id

/-- Including the trees at a position and restricting back is the identity. -/
theorem submatrix_pairAll_mul (P : Pos) :
    (1 : Matrix (Pairs T) (Pairs T) ℂ).submatrix (pairAll T s P) id *
      (1 : Matrix (Pairs T) (Pairs T) ℂ).submatrix id (pairAll T s P) = 1 := by
  rw [← submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.one_mul,
    submatrix_one _ (pairAll_injective P)]

/-- The bending of junctions times its adjoint is the projection to the trees at the position. -/
theorem bendMatrix_mul_conjTranspose (q : T.V s' s T.one) (P : Pos) :
    bendMatrix q P * (bendMatrix q P)ᴴ =
      (1 : Matrix (Pairs T) (Pairs T) ℂ).submatrix id (placeAll T s P) *
        (1 : Matrix (Pairs T) (Pairs T) ℂ).submatrix (placeAll T s P) id := by
  simp only [bendMatrix, conjTranspose_mul, conjTranspose_submatrix, conjTranspose_one,
    blockDiagonal'_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix (Pairs T) (Pairs T) ℂ).submatrix (pairAll T s' P) id),
    submatrix_pairAll_mul, Matrix.one_mul, ← Matrix.mul_assoc (blockDiagonal' _),
    ← blockDiagonal'_mul]
  simp only [bendTree_mul_conjTranspose]
  erw [blockDiagonal'_one, Matrix.one_mul]

variable {Γ : CombinatorialMapB D V E F} {b : {dir : E → D // Γ.IsBranching dir}}
  (hΓ : Γ.IsTrivalent) {r : D} (hr : Γ.IsRoot b.1 r) (ho : b.1 (Γ.edge r) = r)
include hΓ hr ho

/-- A tree fits at the mirror of its position, and shows the labels outside the end. -/
theorem fits_place : ∀ {P : Pos} {u a c : M} (t : Tree T s P u a c),
    T.Fits Γ b s (seenPos Γ r P) (place T s t) ∧
      T.frameLabel Γ b (seenPos Γ r P) (place T s t) r = u ∧
      T.frameLabel Γ b (seenPos Γ r P) (place T s t) (Γ.rot r) = a ∧
      T.frameLabel Γ b (seenPos Γ r P) (place T s t) (Γ.rot (Γ.rot r)) = c := by
  have r1 := (not_isRoot_legs hΓ hr).1
  have r2 := (not_isRoot_legs hΓ hr).2
  have o1 : ¬ b.1 (Γ.edge (Γ.rot r)) = Γ.rot r := hr.1.1 ho
  have o2 : ¬ b.1 (Γ.edge (Γ.rot (Γ.rot r))) = Γ.rot (Γ.rot r) := hr.2.1 ho
  have n1 := hΓ.rot_ne r
  have n2 := hΓ.rot_rot_ne r
  have n3 := hΓ.rot_rot_ne_rot r
  rintro ⟨(_ | _ | _), (_ | _)⟩ u a c t <;>
    simp [seenPos, dart, place, Fits, stringLabel, innerLabel, outerLabel, frameLabel, stateLabel,
      hr, ho, r1, r2, o1, o2, n1, n2, n3, n1.symm, n2.symm, n3.symm, hΓ.rot_rot_rot]

/-- A pair that fits at the mirror of a position is a tree there. -/
theorem exists_place_eq : ∀ {P : Pos} {X : Pairs T},
    T.Fits Γ b s (seenPos Γ r P) X → ∀ K : M × M × M,
      T.frameLabel Γ b (seenPos Γ r P) X r = K.1 →
      T.frameLabel Γ b (seenPos Γ r P) X (Γ.rot r) = K.2.1 →
      T.frameLabel Γ b (seenPos Γ r P) X (Γ.rot (Γ.rot r)) = K.2.2 →
      ∃ t : Tree T s P K.1 K.2.1 K.2.2, place T s t = X := by
  have r1 := (not_isRoot_legs hΓ hr).1
  have r2 := (not_isRoot_legs hΓ hr).2
  have o1 : ¬ b.1 (Γ.edge (Γ.rot r)) = Γ.rot r := hr.1.1 ho
  have o2 : ¬ b.1 (Γ.edge (Γ.rot (Γ.rot r))) = Γ.rot (Γ.rot r) := hr.2.1 ho
  have n1 := hΓ.rot_ne r
  have n2 := hΓ.rot_rot_ne r
  have n3 := hΓ.rot_rot_ne_rot r
  rintro ⟨(_ | _ | _), (_ | _)⟩ ⟨⟨a₀, b₀, c₀, x⟩, ⟨p, p', v, ψ⟩⟩ hfit ⟨u, a, c⟩ e1 e2 e3 <;>
    simp only [seenPos, dart, Fits, stringLabel, innerLabel, outerLabel, frameLabel, stateLabel,
      hr, ho, r1, r2, o1, o2, n1, n2, n3, n1.symm, n2.symm, n3.symm, hΓ.rot_rot_rot, if_true,
      if_false, decide_true, decide_false, Bool.not_true, Bool.not_false, reduceCtorEq]
      at hfit e1 e2 e3 <;>
    obtain ⟨rfl, rfl⟩ := hfit <;> subst e1 <;> subst e2 <;> subst e3 <;>
    exact ⟨⟨_, ψ, x⟩, rfl⟩

variable (B : T.Braiding)

/-- A step from a tree only reaches trees with the same labels outside the end. -/
theorem exists_place_eq_of_localStep_ne_zero (st : Step) {K : M × M × M}
    {X : Pairs T} (t : Tree T s st.tgt K.1 K.2.1 K.2.2)
    (h : T.localStep B Γ b s (mirrorStep Γ r st) X (place T s t) ≠ 0) :
    ∃ t' : Tree T s st.src K.1 K.2.1 K.2.2, place T s t' = X := by
  obtain ⟨f0, e1, e2, e3⟩ := fits_place hΓ hr ho t
  have hv1 : Γ.vert (Γ.rot r) = Γ.vert r := Γ.vert_rot_apply r
  have hv2 : Γ.vert (Γ.rot (Γ.rot r)) = Γ.vert r := (Γ.vert_rot_apply _).trans hv1
  rcases st with ⟨_ | _ | _⟩ | ⟨l, o, back⟩
  · obtain ⟨-, f, g⟩ := fits_of_slideMatrix_ne_zero hΓ h
    have e : Γ.rot (Γ.rot (Γ.rot r)) = r := hΓ.rot_rot_rot r
    simp only [e] at f g
    exact exists_place_eq hΓ hr ho (P := (Step.slide .root).src) f K ((g _ hv2.symm).trans e1)
      ((g _ (hv1.trans hv2.symm)).trans e2) ((g _ rfl).trans e3)
  · obtain ⟨-, f, g⟩ := fits_of_slideMatrix_ne_zero hΓ h
    exact exists_place_eq hΓ hr ho (P := (Step.slide .fst).src) f K ((g _ rfl).trans e1)
      ((g _ hv1).trans e2) ((g _ hv2).trans e3)
  · obtain ⟨-, f, g⟩ := fits_of_slideMatrix_ne_zero hΓ h
    exact exists_place_eq hΓ hr ho (P := (Step.slide .snd).src) f K ((g _ hv1.symm).trans e1)
      ((g _ rfl).trans e2) ((g _ (hv2.trans hv1.symm)).trans e3)
  · obtain ⟨f, g⟩ := fits_iff_of_localStep_inr_ne_zero h
    cases l
    · exact exists_place_eq hΓ hr ho (P := (Step.swing .root o back).src) (f.1 f0) K
        ((g _).trans e1) ((g _).trans e2) ((g _).trans e3)
    · exact exists_place_eq hΓ hr ho (P := (Step.swing .fst o back).src) (f.1 f0) K
        ((g _).trans e1) ((g _).trans e2) ((g _).trans e3)
    · exact exists_place_eq hΓ hr ho (P := (Step.swing .snd o back).src) (f.1 f0) K
        ((g _).trans e1) ((g _).trans e2) ((g _).trans e3)

/-- A step carries the trees at its end to those at its start. -/
theorem localStep_mul_submatrix_placeAll (st : Step) :
    T.localStep B Γ b s (mirrorStep Γ r st) *
        (1 : Matrix (Pairs T) (Pairs T) ℂ).submatrix id (placeAll T s st.tgt) =
      (1 : Matrix (Pairs T) (Pairs T) ℂ).submatrix id (placeAll T s st.src) *
        blockDiagonal' fun _ =>
        (T.localStep B Γ b s (mirrorStep Γ r st)).submatrix (place T s) (place T s) := by
  ext X ⟨K, t⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (placeAll T s st.tgt ⟨K, t⟩)
    (fun Y _ hY => by rw [submatrix_one_right_apply, if_neg hY, mul_zero]) (by simp),
    submatrix_one_right_apply, if_pos rfl, mul_one, Matrix.mul_apply]
  by_cases hX : ∃ t' : Tree T s st.src K.1 K.2.1 K.2.2, place T s t' = X
  · obtain ⟨t', rfl⟩ := hX
    rw [Finset.sum_eq_single ⟨K, t'⟩ (fun p _ hp => ?_) (by simp)]
    · rw [submatrix_one_right_apply]
      erw [if_pos rfl]
      rw [one_mul, blockDiagonal'_apply_eq]
      rfl
    · rw [submatrix_one_right_apply, if_neg fun e => hp ((placeAll_injective _) e.symm), zero_mul]
  · have h0 : T.localStep B Γ b s (mirrorStep Γ r st) X (place T s t) = 0 :=
      not_not.1 fun h => hX (exists_place_eq_of_localStep_ne_zero hΓ hr ho B st t h)
    refine h0.trans (Finset.sum_eq_zero ?_).symm
    rintro ⟨K', t'⟩ -
    by_cases hK : K' = K
    · subst hK
      rw [submatrix_one_right_apply, if_neg fun e => hX ⟨t', e.symm⟩, zero_mul]
    · rw [blockDiagonal'_apply_ne _ _ _ hK, mul_zero]

omit hΓ hr ho in
/-- The matrix of a walk at a splitting vertex on all pairs of a state and a junction. -/
theorem transpose_matrix_eq (s : M) {P Q : Pos} (w : Walk P Q) :
    (w.matrix B s)ᵀ = (1 : Matrix (Pairs T) (Pairs T) ℂ).submatrix id (pairAll T s P) *
      blockDiagonal' (fun K : M × M × M => w.coeff B s K.1 K.2.1 K.2.2) *
        (1 : Matrix (Pairs T) (Pairs T) ℂ).submatrix (pairAll T s Q) id := by
  ext X X'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Walk.matrix, Matrix.of_apply,
    submatrix_one_right_apply, submatrix_one_left_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, pairAll]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => ?_
  refine Eq.trans ?_ (Fintype.sum_eq_single u fun i hi => ?_).symm
  refine Eq.trans ?_ (Fintype.sum_eq_single a fun i hi => ?_).symm
  refine Eq.trans ?_ (Fintype.sum_eq_single c fun i hi => ?_).symm
  · refine Finset.sum_congr rfl fun t' _ => ?_
    rw [blockDiagonal'_apply_eq]
    simp only [ite_mul, one_mul, zero_mul, eq_comm (a := X), ite_and]
    split_ifs <;> simp_all
  all_goals simp [blockDiagonal'_apply_ne, Ne.symm hi]

omit hΓ hr ho in
/-- The twist between a walk and its mirror. -/
noncomputable def walkScalar (s : M) {P Q : Pos} (w : Walk P Q) : ℂ :=
  (w.steps.map (stepScalar B s)).prod

/-- The steps at a fusion vertex that mirror a walk, on the trees at its end. -/
theorem prod_localStep_mul_trees (q : T.V s' s T.one) : ∀ {P Q : Pos} (w : Walk P Q),
    (w.steps.map fun st => T.localStep B Γ b s (mirrorStep Γ r st)).prod *
        ((1 : Matrix (Pairs T) (Pairs T) ℂ).submatrix id (placeAll T s Q) *
          blockDiagonal' fun K : M × M × M => bendTree q Q K.1 K.2.1 K.2.2) =
      walkScalar B s w • ((1 : Matrix (Pairs T) (Pairs T) ℂ).submatrix id (placeAll T s P) *
        blockDiagonal' (fun K : M × M × M => bendTree q P K.1 K.2.1 K.2.2) *
          blockDiagonal' fun K : M × M × M => w.coeff B s' K.1 K.2.1 K.2.2)
  | _, _, .nil P => by
    simp only [Walk.steps, List.map_nil, List.prod_nil, Matrix.one_mul, walkScalar, one_smul,
      Walk.coeff]
    erw [blockDiagonal'_one, Matrix.mul_one]
  | _, _, .cons st w => by
    have hst : (blockDiagonal' fun K : M × M × M =>
          ((T.localStep B Γ b s (mirrorStep Γ r st)).submatrix (place T s) (place T s) :
            Matrix (Tree T s st.src K.1 K.2.1 K.2.2) (Tree T s st.tgt K.1 K.2.1 K.2.2) ℂ)) *
          blockDiagonal' (fun K : M × M × M => bendTree q st.tgt K.1 K.2.1 K.2.2) =
        stepScalar B s st •
          (blockDiagonal' (fun K : M × M × M => bendTree q st.src K.1 K.2.1 K.2.2) *
          blockDiagonal' fun K : M × M × M => st.coeff B s' K.1 K.2.1 K.2.2) := by
      rw [← blockDiagonal'_mul, ← blockDiagonal'_mul]
      refine Eq.trans ?_ (blockDiagonal'_smul (stepScalar B s st) _)
      exact congrArg blockDiagonal' (funext fun K =>
        localStep_mul_bendTree B hΓ hr ho q K.1 K.2.1 K.2.2 st)
    simp only [Walk.steps, List.map_cons, List.prod_cons, walkScalar, Walk.coeff,
      blockDiagonal'_mul, Matrix.mul_assoc]
    rw [prod_localStep_mul_trees q w, Matrix.mul_smul]
    simp only [← Matrix.mul_assoc]
    rw [localStep_mul_submatrix_placeAll hΓ hr ho B st, Matrix.mul_assoc _ (blockDiagonal' _)
      (blockDiagonal' fun K : M × M × M => bendTree q st.tgt K.1 K.2.1 K.2.2), hst]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, walkScalar]
    rw [mul_comm]

/-- **The walks correspond.** The steps at a fusion vertex that mirror a walk are the transposed
matrix of the walk of the dual string, between bent junctions, times its twist. -/
theorem prod_localStep_mul_bendMatrix (q : T.V s' s T.one) {P Q : Pos} (w : Walk P Q) :
    (w.steps.map fun st => T.localStep B Γ b s (mirrorStep Γ r st)).prod * bendMatrix q Q =
      walkScalar B s w • (bendMatrix q P * (w.matrix B s')ᵀ) := by
  rw [transpose_matrix_eq, bendMatrix, bendMatrix, ← Matrix.mul_assoc,
    prod_localStep_mul_trees hΓ hr ho B q w, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix (Pairs T) (Pairs T) ℂ).submatrix (pairAll T s' P) id),
    submatrix_pairAll_mul, Matrix.one_mul]

omit B in
/-- Bending back and forth changes no matrix with columns that fit at the position. -/
theorem mul_bendMatrix_conjTranspose (q : T.V s' s T.one) {P : Pos}
    {N : Matrix (Pairs T) (Pairs T) ℂ}
    (h : ∀ X' X, N X' X ≠ 0 → T.Fits Γ b s (seenPos Γ r P) X) :
    N * (bendMatrix q P * (bendMatrix q P)ᴴ) = N := by
  rw [bendMatrix_mul_conjTranspose]
  ext X' X
  rw [← Matrix.mul_assoc, Matrix.mul_apply]
  by_cases hX : T.Fits Γ b s (seenPos Γ r P) X
  · obtain ⟨t, ht⟩ := exists_place_eq hΓ hr ho hX
      (T.frameLabel Γ b (seenPos Γ r P) X r, T.frameLabel Γ b (seenPos Γ r P) X (Γ.rot r),
        T.frameLabel Γ b (seenPos Γ r P) X (Γ.rot (Γ.rot r))) rfl rfl rfl
    rw [Finset.sum_eq_single ⟨_, t⟩ (fun p _ hp => ?_) (by simp)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single X
        (fun Y _ hY => by
          rw [submatrix_one_right_apply, if_neg fun e => hY (e.trans ht), mul_zero]) (by simp),
        submatrix_one_right_apply, submatrix_one_left_apply]
      erw [if_pos ht.symm, if_pos ht]
      rw [mul_one, mul_one]
    · rw [submatrix_one_left_apply, if_neg fun e => hp ((placeAll_injective _) (e.trans ht.symm)),
        mul_zero]
  · rw [not_not.1 fun h0 => hX (h X' X h0), Finset.sum_eq_zero]
    intro p _
    rw [submatrix_one_left_apply, if_neg, mul_zero]
    rintro e
    exact hX (e ▸ (fits_place hΓ hr ho p.2).1)

end FusionVertex

end FusionTheory
