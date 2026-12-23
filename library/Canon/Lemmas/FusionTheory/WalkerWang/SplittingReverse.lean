/-
Visits at a splitting vertex read backwards.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingLocal

/-!
# Visits read backwards

The chords of a visit in the reverse order, each reversed, make a visit from its end to its start,
whose moves are inverse to those of the visit. So its matrix is a multiple of the adjoint of the
matrix of the visit, by a scalar that is not zero.

## Main definitions

* `FusionTheory.SplittingVertex.Visit.reverse`: the visit read backwards.

## Main results

* `FusionTheory.SplittingVertex.Visit.exists_matrix_reverse`: its matrix.
-/

open CategoryTheory MonoidalCategory BraidSlide

-- the moves of linear maps need a larger search for instances
set_option synthInstance.maxSize 1024

universe u

namespace FusionTheory

namespace SplittingVertex

/-- A chord read backwards. -/
def Chord.reverse (c : Chord) : Chord where
  over := c.over
  src := c.tgt
  tgt := c.src
  apart h := (Bool.or_comm _ _).trans (c.apart h.symm)

/-- Visits that follow each other. -/
def Visit.append : ∀ {x y z : Stop}, Visit x y → Visit y z → Visit x z
  | _, _, _, .nil _, v' => v'
  | _, _, _, .cons c v, v' => .cons c (v.append v')

/-- A visit read backwards. -/
def Visit.reverse : ∀ {x z : Stop}, Visit x z → Visit z x
  | _, _, .nil x => .nil x
  | _, _, .cons c v => v.reverse.append (.cons c.reverse (.nil _))

/-- The chords of a joined visit are those of the first followed by those of the second. -/
theorem Visit.chords_append : ∀ {x y z : Stop} (v : Visit x y) (v' : Visit y z),
    (v.append v').chords = v.chords ++ v'.chords
  | _, _, _, .nil _, _ => rfl
  | _, _, _, .cons c v, v' => congrArg (c :: ·) (v.chords_append v')

/-- The chords of a reversed visit are the reversed chords in the opposite order. -/
theorem Visit.chords_reverse : ∀ {x z : Stop} (v : Visit x z),
    v.reverse.chords = (v.chords.map Chord.reverse).reverse
  | _, _, .nil _ => rfl
  | _, _, .cons c v => by
    simp only [Visit.reverse, Visit.chords, List.map_cons, List.reverse_cons]
    exact (Visit.chords_append _ _).trans (congrArg (· ++ _) v.chords_reverse)

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

/-- The moves of a joined visit are the composite of the moves of the two visits. -/
theorem Visit.hom_append (S : T.Obj) (a b : M) : ∀ {x y z : Stop} (v : Visit x y) (v' : Visit y z),
    (v.append v').hom B S a b = v.hom B S a b ≪≫ v'.hom B S a b
  | _, _, _, .nil _, _ => (Iso.refl_trans _).symm
  | _, _, _, .cons c v, v' => by
    simp only [Visit.append, Visit.hom, v.hom_append S a b v', Iso.trans_assoc]

/-- The moves of a visit read backwards are inverse to its moves. -/
theorem Visit.hom_reverse (S : T.Obj) (a b : M) : ∀ {x z : Stop} (v : Visit x z),
    v.reverse.hom B S a b = (v.hom B S a b).symm
  | _, _, .nil _ => rfl
  | _, _, .cons c v => by
    refine (Visit.hom_append B S a b _ _).trans ?_
    refine (congrArg (· ≪≫ _) (v.hom_reverse S a b)).trans ?_
    refine Eq.trans ?_ (Iso.trans_symm _ _).symm
    exact congrArg (_ ≪≫ ·) ((Iso.trans_refl _).trans (move_symm B c.over S a b _ _).symm)

/-- The matrix of a walk that undoes another one is the adjoint of its matrix up to the twists. -/
theorem Walk.matrix_of_hom_eq_symm {s : M} {P Q : Pos} (w : Walk P Q) (w' : Walk Q P)
    (h : ∀ S a b, w'.hom B S a b = (w.hom B S a b).symm)
    (X' X : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    w'.matrix B s X' X = w'.phase B s * w.phase B s * star (w.matrix B s X X') := by
  have key : ∀ (u a b : M) (t' : Tree T s Q u a b) (t : Tree T s P u a b),
      w'.coeff B s u a b t' t = w'.phase B s * w.phase B s * star (w.coeff B s u a b t t') := by
    intro u a b t' t
    suffices hh : (fun t => w'.coeff B s u a b t' t) =
        fun t => w'.phase B s * w.phase B s * star (w.coeff B s u a b t t') from congrFun hh t
    refine eq_of_sum_smul_vec ?_
    have h₁ : vec t' = ∑ t₁, (star (w.coeff B s u a b t₁ t') * w.phase B s) •
        (vec t₁ ≫ (w.hom B (simpleObj T s) a b).hom) := by
      rw [Finset.sum_congr rfl fun t₁ _ => ((smul_smul (star (w.coeff B s u a b t₁ t'))
        (w.phase B s) _).symm.trans (congrArg (_ • ·) (w.phase_smul_vec_comp B t₁)))]
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul]
      have hc : ∀ t₂, ∑ t₁, star (w.coeff B s u a b t₁ t') * w.coeff B s u a b t₁ t₂ =
          if t' = t₂ then 1 else 0 := fun t₂ => by
        have := congrFun (congrFun
          (w.conjTranspose_mul_coeff B (s := s) (u := u) (a := a) (b := b)) t') t₂
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      simp only [hc, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h₂ := congrArg (fun f => w'.phase B s • (f ≫ (w.hom B (simpleObj T s) a b).inv)) h₁
    simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Finset.smul_sum, smul_smul] at h₂
    rw [← w'.phase_smul_vec_comp B t', h, Iso.symm_hom, h₂]
    refine Finset.sum_congr rfl fun t₁ _ => congrArg (· • _) ?_
    rw [← mul_assoc, mul_right_comm]
  simp only [Walk.matrix, Matrix.of_apply, key, star_sum, Finset.mul_sum, apply_ite star,
    star_zero, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ =>
    if_congr and_comm rfl rfl

/-- The matrix of a visit read backwards is a multiple of the adjoint of the visit's. -/
theorem Visit.exists_matrix_reverse (s : M) {a z : Leg} {i i' : ℕ}
    (v : Visit ⟨a, false, i⟩ ⟨z, false, i'⟩) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ X' X,
      v.reverse.midWalk.matrix B s X' X = c * star (v.midWalk.matrix B s X X') := by
  refine ⟨v.reverse.walk.phase B s * v.walk.phase B s,
    mul_ne_zero (left_ne_zero_of_mul_eq_one (Walk.phase_mul_star B s _))
      (left_ne_zero_of_mul_eq_one (Walk.phase_mul_star B s _)), fun X' X => ?_⟩
  rw [v.reverse.matrix_midWalk, v.matrix_midWalk]
  exact Walk.matrix_of_hom_eq_symm B v.walk v.reverse.walk
    (fun S p q => by rw [Visit.walk_hom, Visit.walk_hom, Visit.hom_reverse]) X' X

end SplittingVertex

end FusionTheory
