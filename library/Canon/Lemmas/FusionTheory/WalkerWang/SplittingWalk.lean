/-
Walks of a string end round a splitting vertex.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingSwing

/-!
# Walks round a splitting vertex

An end that slides round the corners and swings over or under the legs makes a walk between
positions. In the category the walk is a composite of moves between gaps, and its matrix of
coefficients on states and junctions is the product of the F-symbols, exchanges and twists of its
steps. These matrices are unitary.

## Main definitions

* `FusionTheory.SplittingVertex.Walk`: walks between positions.
* `FusionTheory.SplittingVertex.Walk.hom`, `FusionTheory.SplittingVertex.Walk.phase`,
  `FusionTheory.SplittingVertex.Walk.coeff`: the moves, the twist and the matrix of a walk.
* `FusionTheory.SplittingVertex.Walk.matrix`: the same matrix on all pairs of a state and a
  junction, the new pair first.

## Main results

* `FusionTheory.SplittingVertex.Walk.phase_smul_vec_comp`: the matrix is the moves, with the twist.
* `FusionTheory.SplittingVertex.Walk.coeff_mul_conjTranspose`,
  `FusionTheory.SplittingVertex.Walk.conjTranspose_mul_coeff`: it is unitary.
-/

open CategoryTheory MonoidalCategory BraidSlide Matrix

universe u

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

namespace SplittingVertex

/-- A step: a slide from the position left of a leg seen from the vertex to the next one
counterclockwise, or a swing across a leg in a sheet, turning back or not. -/
inductive Step : Type
  /-- The slide that leaves a leg. -/
  | slide (l : Leg)
  /-- The swing across a leg, over or under. -/
  | swing (l : Leg) (o back : Bool)

/-- The position at which a step starts. -/
def Step.src : Step → Pos
  | .slide .root => (.root, false)
  | .slide .snd => (.snd, true)
  | .slide .fst => (.fst, true)
  | .swing .root _ _ => (.root, true)
  | .swing .snd _ _ => (.snd, false)
  | .swing .fst _ _ => (.fst, false)

/-- The position at which a step ends. -/
def Step.tgt : Step → Pos
  | .slide .root => (.snd, false)
  | .slide .snd => (.fst, false)
  | .slide .fst => (.root, true)
  | .swing .root _ _ => (.root, false)
  | .swing .snd _ _ => (.snd, true)
  | .swing .fst _ _ => (.fst, true)

/-- The sheet of a step; a slide passes nothing. -/
def Step.sheet : Step → Bool
  | .slide _ => true
  | .swing _ o _ => o

variable (B : T.Braiding)

/-- The twist of the string for a turn round the root in a sheet. -/
noncomputable def turnPhase (o : Bool) (s : M) : ℂ :=
  bif o then T.topologicalSpin B s else star (T.topologicalSpin B s)

/-- The twist of a turn round the root has absolute value one. -/
theorem turnPhase_mul_star (o : Bool) (s : M) : turnPhase B o s * star (turnPhase B o s) = 1 := by
  cases o <;> simp only [turnPhase, cond_true, cond_false, star_star]
  · exact B.star_topologicalSpin_mul s
  · rw [mul_comm]
    exact B.star_topologicalSpin_mul s

/-- The twist of a step: only a swing that turns back round the root has one. -/
noncomputable def Step.phase (s : M) : Step → ℂ
  | .swing .root o true => turnPhase B o s
  | _ => 1

/-- Coefficients carried along a map to the trees at a position. -/
noncomputable def pushCoeff {s u a b : M} {P : Pos} {ι : Type*} [Fintype ι]
    (φ : ι → Tree T s P u a b) (c : ι → ℂ) (t' : Tree T s P u a b) : ℂ :=
  ∑ i, if t' = φ i then c i else 0

/-- The matrix of a step on states and junctions. -/
noncomputable def Step.coeff (s u a b : M) :
    ∀ st : Step, Matrix (Tree T s st.src u a b) (Tree T s st.tgt u a b) ℂ
  | .slide .root => fun t t' => T.F a b s u ⟨t.1, t.2.2, t.2.1⟩ ⟨t'.1, t'.2.2, t'.2.1⟩
  | .slide .snd => fun t t' => star (T.F a s b u t' ⟨t.1, t.2.2, t.2.1⟩)
  | .slide .fst => fun t t' => T.F s a b u t t'
  | .swing .root o back => fun t t' => (Step.swing .root o back).phase B s *
      pushCoeff (P := (.root, false)) (fun j => ⟨t.1, j, t.2.2⟩)
        (fun j => B.exchangeMatrix o s t.1 u t.2.1 j) t'
  | .swing .snd o _ => fun t t' => pushCoeff (P := (.snd, true)) (fun j => ⟨t.1, j, t.2.2⟩)
      (fun j => B.exchangeMatrix (!o) b s t.1 t.2.1 j) t'
  | .swing .fst o _ => fun t t' => pushCoeff (P := (.fst, true)) (fun j => ⟨t.1, j, t.2.2⟩)
      (fun j => B.exchangeMatrix (!o) a s t.1 t.2.1 j) t'

/-- Moving an end from a gap to itself does nothing. -/
theorem move_self (o : Bool) (S : T.Obj) (a b : M) (g : ℕ) :
    move B o S a b g g = Iso.refl (posWord T S a b g) := by
  ext
  simp [move]

/-- Moves of an end compose. -/
theorem move_trans (o : Bool) (S : T.Obj) (a b : M) (g g' g'' : ℕ) :
    move B o S a b g g' ≪≫ move B o S a b g' g'' = move B o S a b g g'' := by
  ext
  simp [move]

/-- The inverse of a move is the move back. -/
theorem move_symm (o : Bool) (S : T.Obj) (a b : M) (g g' : ℕ) :
    (move B o S a b g g').symm = move B o S a b g' g := by
  ext
  simp [move]

/-- The matrix of a step is its move, with the twist. -/
theorem Step.phase_smul_vec_comp (s u a b : M) (st : Step) (t : Tree T s st.src u a b) :
    st.phase B s • (vec t ≫ (move B st.sheet (simpleObj T s) a b (gap st.src) (gap st.tgt)).hom) =
      ∑ t', st.coeff B s u a b t t' • vec t' := by
  have key : ∀ {P : Pos} {ι : Type} [Fintype ι] (φ : ι → Tree T s P u a b) (c : ι → ℂ) (r : ℂ),
      r • ∑ i, c i • vec (φ i) = ∑ t', (r * pushCoeff φ c t') • vec t' := by
    intro P ι _ φ c r
    simp only [pushCoeff, Finset.smul_sum, smul_smul, Finset.mul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_ite]
  cases st with
  | slide l =>
    have h1 : ∀ X : posWord T (simpleObj T s) a b (gap (Step.slide l).src) ⟶
        posWord T (simpleObj T s) a b (gap (Step.slide l).src),
        X = 𝟙 _ → (Step.slide l).phase B s • (vec t ≫ X) = vec t := by
      rintro X rfl
      rw [show (Step.slide l).phase B s = 1 by cases l <;> rfl, one_smul, Category.comp_id]
    cases l
    · refine (h1 _ (congrArg Iso.hom (move_self B _ _ a b _))).trans ((vec_root_right t).trans ?_)
      exact Fintype.sum_equiv (Equiv.sigmaCongrRight fun _ => Equiv.prodComm _ _) _ _ fun _ => rfl
    · exact (h1 _ (congrArg Iso.hom (move_self B _ _ a b _))).trans (vec_fst_left t)
    · exact (h1 _ (congrArg Iso.hom (move_self B _ _ a b _))).trans (vec_snd_left t)
  | swing l o back =>
    cases l
    · exact (congrArg ((Step.swing .root o back).phase B s • ·)
        (vec_root_left_move B o t)).trans (key _ _ _)
    · change (1 : ℂ) • (vec t ≫ _) = _
      refine (congrArg ((1 : ℂ) • ·) (vec_fst_right_move B o t)).trans ((key _ _ _).trans ?_)
      exact Finset.sum_congr rfl fun t' _ => congrArg (· • _) (one_mul _)
    · change (1 : ℂ) • (vec t ≫ _) = _
      refine (congrArg ((1 : ℂ) • ·) (vec_snd_right_move B o t)).trans ((key _ _ _).trans ?_)
      exact Finset.sum_congr rfl fun t' _ => congrArg (· • _) (one_mul _)

/-- A walk from a position to a position. -/
inductive Walk : Pos → Pos → Type
  /-- No step. -/
  | nil (P : Pos) : Walk P P
  /-- A step and a walk from its end. -/
  | cons (st : Step) {Q : Pos} (w : Walk st.tgt Q) : Walk st.src Q

/-- The moves of a walk. -/
noncomputable def Walk.hom (S : T.Obj) (a b : M) :
    ∀ {P Q : Pos}, Walk P Q → (posWord T S a b (gap P) ≅ posWord T S a b (gap Q))
  | _, _, .nil _ => Iso.refl _
  | _, _, .cons st w => move B st.sheet S a b (gap st.src) (gap st.tgt) ≪≫ w.hom S a b

/-- The twist of a walk. -/
noncomputable def Walk.phase (s : M) : ∀ {P Q : Pos}, Walk P Q → ℂ
  | _, _, .nil _ => 1
  | _, _, .cons st w => st.phase B s * w.phase s

/-- The matrix of a walk, the first step on the left. -/
noncomputable def Walk.coeff (s u a b : M) :
    ∀ {P Q : Pos}, Walk P Q → Matrix (Tree T s P u a b) (Tree T s Q u a b) ℂ
  | _, _, .nil _ => 1
  | _, _, .cons st w => st.coeff B s u a b * w.coeff s u a b

/-- The matrix of a walk is its moves, with the twist. -/
theorem Walk.phase_smul_vec_comp {s u a b : M} : ∀ {P Q : Pos} (w : Walk P Q)
    (t : Tree T s P u a b), w.phase B s • (vec t ≫ (w.hom B (simpleObj T s) a b).hom) =
      ∑ t', w.coeff B s u a b t t' • vec t'
  | _, _, .nil P, t => by
    simp [Walk.phase, Walk.hom, Walk.coeff, Matrix.one_apply, ite_smul]
  | _, _, .cons st w, t => by
    have h := congrArg (w.phase B s • ·)
      (congrArg (· ≫ (w.hom B (simpleObj T s) a b).hom)
        (st.phase_smul_vec_comp B s u a b t))
    simp only [Linear.smul_comp, Category.assoc, Preadditive.sum_comp, smul_smul,
      Finset.smul_sum] at h
    simp only [Walk.phase, Walk.hom, Walk.coeff, Iso.trans_hom]
    rw [mul_comm]
    refine h.trans ?_
    simp only [Matrix.mul_apply, Finset.sum_smul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [mul_comm, mul_smul, w.phase_smul_vec_comp t₁, Finset.smul_sum]
    simp only [smul_smul]

/-- A crossing is a unitary isomorphism. -/
theorem isUnitaryIso_crossing (o : Bool) (X Y : T.Obj) :
    letI := B.braidedCategory
    IsUnitaryIso (crossing o X Y) := by
  cases o
  · exact (B.isUnitaryIso_braidIso Y X).symm
  · exact B.isUnitaryIso_braidIso X Y

/-- Placing a string at a gap is a unitary isomorphism. -/
theorem isUnitaryIso_place (o : Bool) (S : T.Obj) : ∀ (l : List T.Obj) (i : ℕ),
    letI := B.braidedCategory
    IsUnitaryIso (place o S l i)
  | [], _ => adjointHom_id _
  | _ :: _, 0 => adjointHom_id _
  | X :: l, i + 1 =>
    let _ := B.braidedCategory
    ((isUnitaryIso_associator S X (word l)).symm.trans
      (((isUnitaryIso_crossing B o S X).whiskerRight _).trans
        (isUnitaryIso_associator X S _))).trans ((isUnitaryIso_place o S l i).whiskerLeft X)

/-- A move is a unitary isomorphism. -/
theorem isUnitaryIso_move (o : Bool) (S : T.Obj) (a b : M) (g g' : ℕ) :
    IsUnitaryIso (move B o S a b g g') :=
  (isUnitaryIso_place B o S _ g).symm.trans (isUnitaryIso_place B o S _ g')

/-- The moves of a walk form a unitary isomorphism. -/
theorem Walk.isUnitaryIso_hom (S : T.Obj) (a b : M) :
    ∀ {P Q : Pos} (w : Walk P Q), IsUnitaryIso (w.hom B S a b)
  | _, _, .nil _ => adjointHom_id _
  | _, _, .cons st w => (isUnitaryIso_move B st.sheet S a b _ _).trans (w.isUnitaryIso_hom S a b)

/-- The adjoint of a sum is the sum of the adjoints. -/
theorem adjointHom_sum {ι : Type*} (r : Finset ι) {X Y : T.Obj} (f : ι → (X ⟶ Y)) :
    adjointHom (∑ i ∈ r, f i) = ∑ i ∈ r, adjointHom (f i) :=
  funext fun a => by simp [adjointHom, Matrix.conjTranspose_sum]

/-- The adjoint of a scalar multiple is the conjugate multiple of the adjoint. -/
theorem adjointHom_smul (r : ℂ) {X Y : T.Obj} (f : X ⟶ Y) :
    adjointHom (r • f) = star r • adjointHom f :=
  funext fun a => by simp [adjointHom, Matrix.conjTranspose_smul]

/-- The twist of a walk has absolute value one. -/
theorem Walk.phase_mul_star (s : M) :
    ∀ {P Q : Pos} (w : Walk P Q), w.phase B s * star (w.phase B s) = 1
  | _, _, .nil _ => by simp [Walk.phase]
  | _, _, .cons st w => by
    have h : st.phase B s * star (st.phase B s) = 1 := by
      rcases st with ⟨l⟩ | ⟨l, o, back⟩ <;> cases l <;> try cases back
      all_goals first
        | exact turnPhase_mul_star B _ s
        | simp [Step.phase]
    simp only [Walk.phase, star_mul']
    rw [mul_mul_mul_comm, h, w.phase_mul_star s, mul_one]

/-- The rows of the matrix of a walk are orthonormal. -/
theorem Walk.coeff_mul_conjTranspose {s u a b : M} {P Q : Pos} (w : Walk P Q) :
    w.coeff B s u a b * (w.coeff B s u a b)ᴴ = 1 := by
  ext t₁ t₂
  have h1 := w.phase_smul_vec_comp B t₁
  have h : (w.phase B s • (vec t₁ ≫ (w.hom B (simpleObj T s) a b).hom)) ≫
      adjointHom (w.phase B s • (vec t₂ ≫ (w.hom B (simpleObj T s) a b).hom)) =
      (∑ t', w.coeff B s u a b t₁ t' • vec t') ≫
        adjointHom (∑ t', w.coeff B s u a b t₂ t' • vec t') := by
    rw [h1, w.phase_smul_vec_comp B t₂]
  simp only [adjointHom_smul, adjointHom_comp, Linear.smul_comp, Linear.comp_smul, smul_smul,
    adjointHom_sum, Preadditive.sum_comp, Preadditive.comp_sum, vec_comp_adjointHom,
    Category.assoc] at h
  rw [← Category.assoc (w.hom B _ a b).hom, (w.isUnitaryIso_hom B _ a b).hom_comp_adjoint,
    Category.id_comp, vec_comp_adjointHom, smul_smul, mul_comm (star _) (w.phase B s),
    w.phase_mul_star, one_mul] at h
  have h' := congrFun (congrFun (congrFun h u) (gen T u)) (gen T u)
  simp [Matrix.one_apply, Matrix.mul_apply, Obj.sum_apply] at h' ⊢
  rw [h', Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

include B in
/-- A walk round all six positions returns. -/
theorem card_tree_eq (s u a b : M) (P : Pos) :
    Fintype.card (Tree T s P u a b) = Fintype.card (Tree T s (.root, true) u a b) := by
  have key : ∀ st : Step, Fintype.card (Tree T s st.src u a b) ≤
      Fintype.card (Tree T s st.tgt u a b) := by
    intro st
    have h := (Walk.cons st (.nil st.tgt)).coeff_mul_conjTranspose B (s := s) (u := u) (a := a) (b := b)
    refine card_le_of_injective ℂ (Matrix.vecMulLinear ((Walk.cons st (.nil st.tgt)).coeff B s u a b))
      (Function.LeftInverse.injective (g := fun v => Matrix.vecMul v
        ((Walk.cons st (.nil st.tgt)).coeff B s u a b)ᴴ) fun v => ?_)
    simp [Matrix.vecMul_vecMul, h]
  have h1 : Fintype.card (Tree T s (.root, true) u a b) ≤
      Fintype.card (Tree T s (.root, false) u a b) := key (.swing .root true false)
  have h2 : Fintype.card (Tree T s (.root, false) u a b) ≤
      Fintype.card (Tree T s (.snd, false) u a b) := key (.slide .root)
  have h3 : Fintype.card (Tree T s (.snd, false) u a b) ≤
      Fintype.card (Tree T s (.snd, true) u a b) := key (.swing .snd true false)
  have h4 : Fintype.card (Tree T s (.snd, true) u a b) ≤
      Fintype.card (Tree T s (.fst, false) u a b) := key (.slide .snd)
  have h5 : Fintype.card (Tree T s (.fst, false) u a b) ≤
      Fintype.card (Tree T s (.fst, true) u a b) := key (.swing .fst true false)
  have h6 : Fintype.card (Tree T s (.fst, true) u a b) ≤
      Fintype.card (Tree T s (.root, true) u a b) := key (.slide .fst)
  rcases P with ⟨(_ | _ | _), (_ | _)⟩ <;> omega

/-- The columns of the matrix of a walk are orthonormal. -/
theorem Walk.conjTranspose_mul_coeff {s u a b : M} {P Q : Pos} (w : Walk P Q) :
    (w.coeff B s u a b)ᴴ * w.coeff B s u a b = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq
    ((card_tree_eq B s u a b P).trans (card_tree_eq B s u a b Q).symm))).1
      (w.coeff_mul_conjTranspose B)

/-- The matrix of a walk on all pairs of a state and a junction, the new pair first. -/
noncomputable def Walk.matrix (s : M) {P Q : Pos} (w : Walk P Q) :
    Matrix ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ :=
  Matrix.of fun X' X => ∑ u, ∑ a, ∑ b, ∑ t : Tree T s P u a b, ∑ t' : Tree T s Q u a b,
    if (t'.state, t'.junction) = X' ∧ (t.state, t.junction) = X then w.coeff B s u a b t t' else 0

end SplittingVertex

end FusionTheory
