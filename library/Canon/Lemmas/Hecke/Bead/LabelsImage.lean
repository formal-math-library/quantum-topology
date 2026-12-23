import Canon.Lemmas.Algebra.MatrixUnitsRange
import Canon.Lemmas.Hecke.Bead.LabelsDiagram
import Canon.Lemmas.Hecke.Bead.Rep

/-!
# The image of the path representation

The Jucys–Murphy products act on the bead paths diagonally, by the phases of the residues of the
moves, so they separate the paths. Two paths with the same end are joined by exchanges of moves
of beads that are not adjacent, and the off-diagonal coefficients of these exchanges do not
vanish. Hence the image of the representation consists of all the matrices that vanish between
paths with different ends.

## Main results

* `HeckeAlgebraB.Bead.connected`: paths with the same end are joined by exchanges.
* `HeckeAlgebraB.Bead.exists_rep_eq_diagonal`: the residues of the moves are seen by the algebra.
* `HeckeAlgebraB.Bead.mem_range_rep`: the image of the representation.
-/

namespace HeckeAlgebraB

namespace Bead

open TensorRep

variable {l k K n : ℕ}

/-- A path is a neighbour of another when it is obtained by exchanging two consecutive moves of
beads that are not adjacent. -/
def Step (p r : Path l k n) : Prop :=
  ∃ i : Fin (n - 1), r.1 = p.1 ∘ Equiv.swap (posL i) (posR i) ∧
    p.1 (posR i) ≠ p.1 (posL i) + 1 ∧ p.1 (posL i) ≠ p.1 (posR i) + 1

/-- Neighbouring paths have the same end. -/
theorem Step.finish_eq {p r : Path l k n} (h : Step p r) : r.finish = p.finish := by
  obtain ⟨i, e, h₁, h₂⟩ := h
  show beads k r.1 n = beads k p.1 n
  rw [e]
  exact (p.2.swap rfl h₁ h₂).2 n le_rfl (by simp [posR]; omega)

/-- Neighbouring paths remain neighbours after one more move of both. -/
theorem Step.snoc {p r : Path l k n} (h : Step p r) (c : ZMod l) (hp : Movable p.finish c)
    (hr : Movable r.finish c) : Step (p.snoc c hp) (r.snoc c hr) := by
  obtain ⟨i, e, h₁, h₂⟩ := h
  have hi := i.isLt
  have eL : (posL (⟨i.val, by omega⟩ : Fin (n + 1 - 1)) : Fin (n + 1)) = (posL i).castSucc :=
    Fin.ext rfl
  have eR : (posR (⟨i.val, by omega⟩ : Fin (n + 1 - 1)) : Fin (n + 1)) = (posR i).castSucc :=
    Fin.ext rfl
  refine ⟨⟨i.val, by omega⟩, ?_, ?_, ?_⟩
  · rw [eL, eR]
    funext x
    induction x using Fin.lastCases with
    | last =>
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne'
        (Fin.castSucc_lt_last _).ne']
      simp [Path.snoc]
    | cast x =>
      rw [Function.comp_apply, (Fin.castSucc_injective n).swap_apply]
      simp [Path.snoc, e]
  · simpa [eL, eR, Path.snoc] using h₁
  · simpa [eL, eR, Path.snoc] using h₂

/-- Chains of exchanges extend by a common last move. -/
theorem reflTransGen_snoc {p r : Path l k n} (h : Relation.ReflTransGen Step p r) (c : ZMod l)
    (hp : Movable p.finish c) (hr : Movable r.finish c) :
    Relation.ReflTransGen Step (p.snoc c hp) (r.snoc c hr) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact (ih (hbc.finish_eq ▸ hr)).tail (hbc.snoc c _ hr)

/-- The first of two moves of a bead is determined by the configuration it leads to. -/
theorem eq_of_move_eq {B : Finset (ZMod l)} {a b : ZMod l} (ha : Movable B a) (_ : Movable B b)
    (h : move B a = move B b) : a = b := by
  by_contra hne
  have h1 : a ∈ move B b := mem_move.2 (Or.inr ⟨hne, ha.1⟩)
  rw [← h, mem_move] at h1
  rcases h1 with h1 | ⟨h1, -⟩
  · exact ha.2 (h1 ▸ ha.1)
  · exact h1 rfl

/-- A path is the path without its last move, followed by that move. -/
theorem Path.snoc_init (p : Path l k (n + 1)) : p.init.snoc p.last p.movable_last = p :=
  snocEquiv.apply_symm_apply p

/-- If paths of length `n` with one end are connected, so are paths with one move more that
agree in their last two configurations. -/
theorem reflTransGen_of_init
    (ih : ∀ p r : Path l k n, p.finish = r.finish → Relation.ReflTransGen Step p r)
    (p r : Path l k (n + 1)) (h : p.init.finish = r.init.finish) (hf : p.finish = r.finish) :
    Relation.ReflTransGen Step p r := by
  rw [← p.snoc_init, ← r.snoc_init, Path.finish_snoc, Path.finish_snoc, h] at hf
  have hlast := eq_of_move_eq (h ▸ p.movable_last) r.movable_last hf
  have key : ∀ c, c = p.last → ∀ hc : Movable r.init.finish c,
      Relation.ReflTransGen Step p (r.init.snoc c hc) := by
    rintro c rfl hc
    conv_lhs => rw [← p.snoc_init]
    exact reflTransGen_snoc (ih _ _ h) _ _ _
  have := key r.last hlast.symm r.movable_last
  rwa [r.snoc_init] at this

/-- **Connectedness.** Paths with the same end are joined by exchanges of consecutive moves. -/
theorem connected (hk : 2 ≤ k) (hK : 0 < K) :
    ∀ (n : ℕ) (p r : Path (k + K) k n), p.finish = r.finish → Relation.ReflTransGen Step p r
  | 0, p, r, _ => by
    rw [Subtype.ext (Subsingleton.elim p.1 r.1) (a1 := p) (a2 := r)]
  | 1, p, r, hf => reflTransGen_of_init (connected hk hK 0) p r rfl hf
  | m + 2, p, r, hf => by
    obtain ⟨μ₁, h₁⟩ := exists_label_finish hk (m + 1) p.init
    obtain ⟨μ₂, h₂⟩ := exists_label_finish hk (m + 1) r.init
    by_cases hne : μ₁ = μ₂
    · exact reflTransGen_of_init (connected hk hK (m + 1)) p r (h₁.symm.trans (hne ▸ h₂)) hf
    obtain ⟨ν, e₁, f₁⟩ := exists_edge_of_movable hk μ₁ (a := p.last) (h₁ ▸ p.movable_last)
    obtain ⟨ν', e₂, f₂⟩ := exists_edge_of_movable hk μ₂ (a := r.last) (h₂ ▸ r.movable_last)
    rw [h₁, ← Path.finish_snoc _ _ p.movable_last, p.snoc_init] at f₁
    rw [h₂, ← Path.finish_snoc _ _ r.movable_last, r.snoc_init, ← hf, ← f₁] at f₂
    rw [labelBeads_injective f₂] at e₂
    obtain ⟨κ, a, b, hba, hab, ha, g₁, hb, g₂, hb₁, g⟩ := exists_square hk e₁ e₂ hne
    obtain ⟨s, hs⟩ := exists_path_finish hk hK m κ
    have ma : Movable s.finish a := hs ▸ ha
    have mb : Movable s.finish b := hs ▸ hb
    have i₁ : (s.snoc a ma).finish = labelBeads μ₁ := by rw [Path.finish_snoc, hs, g₁]
    have i₂ : (s.snoc b mb).finish = labelBeads μ₂ := by rw [Path.finish_snoc, hs, g₂]
    set r₁ := (s.snoc a ma).snoc b (i₁ ▸ hb₁) with hr₁
    have hf₁ : r₁.finish = p.finish := by rw [hr₁, Path.finish_snoc, i₁, ← g, f₁]
    have eL : (posL (⟨m, by omega⟩ : Fin (m + 2 - 1)) : Fin (m + 2)) = (Fin.last m).castSucc :=
      Fin.ext rfl
    have eR : (posR (⟨m, by omega⟩ : Fin (m + 2 - 1)) : Fin (m + 2)) = Fin.last (m + 1) :=
      Fin.ext rfl
    have hne' : (Fin.last m).castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last _).ne
    have hsw : r₁.1 ∘ Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) =
        Fin.snoc (Fin.snoc s.1 b : Fin (m + 1) → ZMod (k + K)) a := by
      funext x
      induction x using Fin.lastCases with
      | last => simp [r₁, Path.snoc]
      | cast x =>
        induction x using Fin.lastCases with
        | last => simp [r₁, Path.snoc]
        | cast x =>
          rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
            (fun e => (Fin.castSucc_lt_last x).ne (Fin.castSucc_injective _ e))
            (Fin.castSucc_lt_last _).ne]
          simp [r₁, Path.snoc]
    have hL : r₁.1 (Fin.last m).castSucc = a := by simp [r₁, Path.snoc]
    have hR : r₁.1 (Fin.last (m + 1)) = b := by simp [r₁, Path.snoc]
    have ha₂ : Movable (s.snoc b mb).finish a := by
      have hpath := (r₁.2.swap (i := (Fin.last m).castSucc) (j := Fin.last (m + 1)) rfl
        (by rw [hL, hR]; exact hba) (by rw [hL, hR]; exact hab)).1
      rw [hsw] at hpath
      exact ((isPath_snoc _ _).1 hpath).2
    set r₂ := (s.snoc b mb).snoc a ha₂ with hr₂
    have hstep : Step r₁ r₂ := by
      refine ⟨⟨m, by omega⟩, ?_, ?_, ?_⟩ <;> rw [eL, eR]
      · rw [hsw]
        rfl
      · rw [hL, hR]
        exact hba
      · rw [hL, hR]
        exact hab
    have init₁ : r₁.init = s.snoc a ma :=
      Subtype.ext (Fin.init_snoc (α := fun _ => ZMod (k + K)) _ _)
    have init₂ : r₂.init = s.snoc b mb :=
      Subtype.ext (Fin.init_snoc (α := fun _ => ZMod (k + K)) _ _)
    refine (reflTransGen_of_init (connected hk hK (m + 1)) p r₁ ?_ hf₁.symm).trans
      (Relation.ReflTransGen.head hstep ?_)
    · rw [init₁, i₁, h₁]
    refine reflTransGen_of_init (connected hk hK (m + 1)) r₂ r ?_ ?_
    · rw [init₂, i₂, h₂]
    · rw [hstep.finish_eq, hf₁, hf]

/-- The first move of every path is that of the bead at `k - 1`. -/
theorem IsPath.apply_eq_of_val_eq_zero {f : Fin n → ZMod l} (hk : 1 ≤ k)
    (h : IsPath k f) {i : Fin n} (hi : i.val = 0) : f i = ((k - 1 : ℕ) : ZMod l) := by
  have hm := h i
  rw [hi] at hm
  obtain ⟨hm₁, hm₂⟩ := hm
  obtain ⟨j, hj, e⟩ := Finset.mem_image.1 hm₁
  rw [Finset.mem_range] at hj
  rcases Nat.lt_or_ge (j + 1) k with hlt | hge
  · exact absurd (Finset.mem_image.2 ⟨j + 1, Finset.mem_range.2 hlt, by
      rw [← e]; push_cast; rfl⟩) hm₂
  · rw [← e, show j = k - 1 by omega]

variable [NeZero l]

/-- Carrying the phase of a move across a crossing: it becomes the phase of the other move,
and the crossing becomes its inverse, times `q`. -/
theorem genMat_mul_diagonal (i : Fin (n - 1)) :
    (genMat i : Matrix (Path l k n) _ ℂ) *
        Matrix.diagonal (fun f : Path l k n => phase (f.1 (posL i))) =
      Matrix.diagonal (fun f : Path l k n => phase (f.1 (posR i))) *
        (genMat i - (root l - 1) • 1) := by
  ext g f
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply]
  change genMat i g f * phase (f.1 (posL i)) =
    phase (g.1 (posR i)) * (genMat i g f - (root l - 1) • _)
  by_cases hgf : g = f
  · subst hgf
    have hne : ¬g.1 = g.1 ∘ Equiv.swap (posL i) (posR i) := fun e => by
      have := congrFun e (posL i)
      simp only [Function.comp_apply, Equiv.swap_apply_left] at this
      exact ne_posL_posR g i this
    simp only [genMat, if_true, if_neg hne, add_zero, smul_eq_mul, mul_one]
    have hd := phase_sub_ne_zero (ne_posL_posR g i).symm
    rw [diag]
    field_simp
    ring
  · rw [if_neg hgf, smul_zero, sub_zero, genMat, if_neg hgf, zero_add]
    split_ifs with e
    · rw [e, Function.comp_apply, Equiv.swap_apply_right, mul_comm]
    · ring

/-- **The Jucys–Murphy products act diagonally.** For every step some element of the algebra
multiplies every path by the phase of the residue of its move at that step. -/
theorem exists_rep_eq_diagonal (hl : 3 ≤ l) (hk : 1 ≤ k) :
    ∀ (j : ℕ) (hj : j < n), ∃ x, rep hl k n x =
      Matrix.diagonal fun f : Path l k n => phase (f.1 ⟨j, hj⟩)
  | 0, hj => by
    refine ⟨algebraMap ℂ _ (phase (((k - 1 : ℕ) : ZMod l))), ?_⟩
    rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
    exact congrArg Matrix.diagonal (funext fun f => by
      rw [f.2.apply_eq_of_val_eq_zero hk rfl]
      rfl)
  | j + 1, hj => by
    obtain ⟨x, hx⟩ := exists_rep_eq_diagonal hl hk j (by omega)
    set i : Fin (n - 1) := ⟨j, by omega⟩
    have key : (genMat i : Matrix (Path l k n) _ ℂ) *
        Matrix.diagonal (fun f : Path l k n => phase (f.1 ⟨j, by omega⟩)) =
        Matrix.diagonal (fun f : Path l k n => phase (f.1 ⟨j + 1, hj⟩)) *
          (genMat i - (root l - 1) • 1) := genMat_mul_diagonal i
    refine ⟨(root l)⁻¹ • (T _ _ i * x * T _ _ i), ?_⟩
    rw [map_smul, map_mul, map_mul, rep_T, hx, key, mul_assoc, sub_mul, genMat_mul_self hl,
      smul_mul_assoc, one_mul, add_sub_cancel_left, Algebra.algebraMap_eq_smul_one,
      mul_smul_comm, mul_one, smul_smul, inv_mul_cancel₀ root_ne_zero, one_smul]

/-- An exchange of two moves is a link of the representation. -/
theorem link_of_step (hl : 3 ≤ l) {p r : Path l k n} (h : Step p r) :
    MatrixRep.Link (rep hl k n) p r := by
  obtain ⟨i, e, h₁, h₂⟩ := h
  refine ⟨T _ _ i, ?_⟩
  rw [rep_T, genMat, if_pos e, if_neg, zero_add, isUnit_iff_ne_zero]
  · exact off_ne_zero (ne_posL_posR p i) h₁ h₂
  · intro hrp
    subst hrp
    have := congrFun e (posL i)
    simp only [Function.comp_apply, Equiv.swap_apply_left] at this
    exact ne_posL_posR r i this

omit [NeZero l] in
/-- **The image of the path representation** consists of all the matrices that vanish between
paths with different ends. -/
theorem mem_range_rep [NeZero (k + K)] (hl : 3 ≤ k + K) (hk : 2 ≤ k) (hK : 0 < K)
    (M : Matrix (Path (k + K) k n) (Path (k + K) k n) ℂ) :
    M ∈ (rep hl k n).range ↔ ∀ g f, g.finish ≠ f.finish → M g f = 0 := by
  have hblock : ∀ a g f, Path.finish g ≠ Path.finish f → rep hl k n a g f = 0 :=
    fun a _ _ h => rep_apply_eq_zero hl a h
  have hconn : ∀ g f, Path.finish g = Path.finish f →
      Relation.ReflTransGen (MatrixRep.Link (rep hl k n)) g f := fun g f h =>
    Relation.ReflTransGen.mono (fun _ _ h' => link_of_step hl h') _ _ (connected hk hK n g f h)
  refine MatrixRep.mem_range_iff Path.finish (fun p => ?_) hblock hconn M
  choose L hL using fun j : Fin n => exists_rep_eq_diagonal (l := k + K) (k := k) hl
    (by omega) j.val j.isLt
  have hκ : ∀ g f : Path (k + K) k n, g ≠ f →
      ∃ j : Fin n, IsUnit (phase (g.1 j) - phase (f.1 j)) := fun g f hne => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 fun e => hne (Subtype.ext e)
    exact ⟨j, (phase_sub_ne_zero hj).isUnit⟩
  exact MatrixRep.single_self_mem_range (rep hl k n) L
    (fun (j : Fin n) (f : Path (k + K) k n) => phase (f.1 j)) hL hκ p

end Bead

end HeckeAlgebraB
