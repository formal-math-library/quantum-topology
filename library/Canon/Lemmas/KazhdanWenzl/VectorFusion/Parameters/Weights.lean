/-
Weights and eigenvalues of the steps out of a path of labels.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Residues
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.Straight

/-!
# The steps out of a path of labels

Where the Jucys–Murphy element commutes with the idempotent of a path, every step out of the path
has a weight, its conditional expectation, and an eigenvalue. The step back has the inverse weight
and the conjugate eigenvalue, and along a straight path the generating function of weights and
eigenvalues is that of a column.

* `TubaWenzl.Tower.OnGraph.Good`: the commutation.
* `TubaWenzl.Tower.OnGraph.weight`, `TubaWenzl.Tower.OnGraph.val`: weights and eigenvalues.
* `TubaWenzl.Tower.OnGraph.weight_back`, `TubaWenzl.Tower.OnGraph.val_back`: the step back.
* `TubaWenzl.Tower.OnGraph.val_ne_val`: the eigenvalues of two steps in succession.
* `TubaWenzl.Tower.OnGraph.eventually_sum_eq_colGen`: the generating function.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat Filter

universe w v u z

namespace TubaWenzl.Tower.OnGraph

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [BraidedCategory C] {ι : Type z}
  {nb : ι → Finset ι} {L : ι → C} {X : C} {P : Param k} {T : Tower P fun n => End (lpow X n)}
  {p : ExactPairing X X} {γ : k} {o w : ι} (c : T.OnGraph p γ nb L o)

omit [IsAlgClosed k] [IsTensor k C] in
/-- The Jucys–Murphy element commutes with the idempotent of the path. -/
def Good {n : ℕ} {x : ι} (a : GraphPath nb o n x) : Prop :=
  Commute (T.jm n) (T.incl n (c.idem a))

omit [IsAlgClosed k] [IsTensor k C] in
/-- The empty path is good. -/
theorem good_nil : c.Good .nil := by
  rw [Good, c.idem_nil, map_one]
  exact Commute.one_right _

/-- The weight of a step. -/
noncomputable def weight {n : ℕ} {x : ι} (a : GraphPath nb o n x) (y : nb x) : k :=
  ((c.isSplitting a).exists_weight (c.isLine a) y).choose

/-- The conditional expectation of a step. -/
theorem cond_idem {n : ℕ} {x : ι} (a : GraphPath nb o n x) (y : nb x) :
    T.cond n (c.idem (a.cons y)) = c.weight a y • c.idem a :=
  ((c.isSplitting a).exists_weight (c.isLine a) y).choose_spec

omit [IsAlgClosed k] [IsTensor k C] in
/-- The eigenvalue of a step. -/
noncomputable def val {n : ℕ} {x : ι} (a : GraphPath nb o n x) (y : nb x) : k :=
  Classical.epsilon fun v : k => T.jm n * c.idem (a.cons y) = v • c.idem (a.cons y)

variable {c}

/-- At a good path the Jucys–Murphy element acts on a step by its eigenvalue from the left. -/
theorem jm_mul_step {n : ℕ} {x : ι} {a : GraphPath nb o n x} (hg : c.Good a) (y : nb x) :
    T.jm n * c.idem (a.cons y) = c.val a y • c.idem (a.cons y) := by
  obtain ⟨v, hv, -⟩ := (c.isSplitting a).exists_scalar hg y
  exact Classical.epsilon_spec
    (p := fun v : k => T.jm n * c.idem (a.cons y) = v • c.idem (a.cons y)) ⟨v, hv⟩

/-- At a good path the Jucys–Murphy element acts on a step by its eigenvalue from the right. -/
theorem step_mul_jm {n : ℕ} {x : ι} {a : GraphPath nb o n x} (hg : c.Good a) (y : nb x) :
    c.idem (a.cons y) * T.jm n = c.val a y • c.idem (a.cons y) :=
  (c.isSplitting a).mul_eq_of_mul_eq hg (jm_mul_step hg y)

/-- The eigenvalue of a number by which the Jucys–Murphy element acts. -/
theorem val_eq_of_jm_mul {n : ℕ} {x : ι} {a : GraphPath nb o n x} (hg : c.Good a) {y : nb x}
    {v : k} (h : T.jm n * c.idem (a.cons y) = v • c.idem (a.cons y)) : c.val a y = v :=
  (c.isLine (a.cons y)).smul_injective ((jm_mul_step hg y).symm.trans h)

/-- The step back over the last step of a path. -/
abbrev turn (c : T.OnGraph p γ nb L o) {x : ι} (y : nb x) : nb (y : ι) :=
  ⟨x, c.symm y.2⟩

omit [IsAlgClosed k] [IsTensor k C] in
/-- The cup over a cap above a path meets only the step back to it. -/
theorem e_mul_eq_zero_of_ne_turn {n : ℕ} {x : ι} (a : GraphPath nb o n x) (y : nb x)
    (z : nb (y : ι)) (h : z ≠ c.turn y) :
    c.idem ((a.cons y).cons z) * (T.e n * T.incl (n + 1) (T.incl n (c.idem a))) = 0 ∧
      T.e n * T.incl (n + 1) (T.incl n (c.idem a)) * c.idem ((a.cons y).cons z) = 0 := by
  have := c.e_mul_mul_idem_eq_zero a ((a.cons y).cons z) (fun e => h (Subtype.ext e.symm)) 1
  simpa only [mul_one] using this.symm

/-- The weight of the step back is the inverse of that of the step, which does not vanish. -/
theorem weight_back {n : ℕ} {x : ι} {a : GraphPath nb o n x} (hg : c.Good a) (y : nb x) :
    c.weight a y ≠ 0 ∧ c.weight (a.cons y) (c.turn y) = (c.weight a y)⁻¹ := by
  obtain ⟨h₁, h₂, -, -⟩ := (c.isSplitting a).back (c.isSplitting (a.cons y))
    (e_mul_eq_zero_of_ne_turn a y) (c.cond_idem a y) (jm_mul_step hg y) (step_mul_jm hg y)
  exact ⟨h₂, eq_inv_of_mul_eq_one_right (h₁ _ (c.cond_idem (a.cons y) (c.turn y)))⟩

/-- The eigenvalue of the step back. -/
theorem val_back {n : ℕ} {x : ι} {a : GraphPath nb o n x} (hg : c.Good a) (y : nb x)
    (hg' : c.Good (a.cons y)) : c.val (a.cons y) (c.turn y) = P.conj (c.val a y) := by
  obtain ⟨-, -, -, h₄⟩ := (c.isSplitting a).back (c.isSplitting (a.cons y))
    (e_mul_eq_zero_of_ne_turn a y) (c.cond_idem a y) (jm_mul_step hg y) (step_mul_jm hg y)
  exact val_eq_of_jm_mul hg' (h₄ hg')

/-- **Two steps in succession that do not turn back have different eigenvalues.** -/
theorem val_ne_val {n : ℕ} {x : ι} {a : GraphPath nb o n x} (hg : c.Good a) (y : nb x)
    (hg' : c.Good (a.cons y)) (z : nb (y : ι)) (hz : (z : ι) ≠ x) :
    c.val (a.cons y) z ≠ c.val a y := by
  intro hv
  set v := c.val a y
  set t := c.idem ((a.cons y).cons z) with ht
  have hl := (c.isSplitting (a.cons y)).incl_mul z
  have hr := (c.isSplitting (a.cons y)).mul_incl z
  have hyl : T.incl (n + 1) (T.jm n) * t = v • t := by
    conv_lhs => rw [ht, ← hl]
    rw [← mul_assoc, ← map_mul, jm_mul_step hg, map_smul, smul_mul_assoc, hl]
  have hjl : T.jm (n + 1) * t = v • t := (jm_mul_step hg' z).trans (congrArg (· • _) hv)
  have hjr : t * T.jm (n + 1) = v • t := (step_mul_jm hg' z).trans (congrArg (· • _) hv)
  have he : T.e n * t = 0 := c.e_mul_idem a y z hz
  have hmul := congrArg (t * · * t) (T.g_mul_jm n)
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, smul_mul_assoc, mul_smul_comm] at hmul
  rw [mul_assoc t ((T.g n : End (lpow X (n + 2))) * _) t,
    mul_assoc (T.g n : End (lpow X (n + 2))), hyl, mul_smul_comm, mul_smul_comm,
    ← mul_assoc t (T.jm (n + 1)), hjr, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
    mul_assoc t (_ * T.e n) t, mul_assoc _ (T.e n) t, he, mul_zero, mul_zero, add_zero,
    mul_assoc t _ t] at hmul
  have htt : t * t = t := ((c.isSplitting (a.cons y)).line z).idem
  rw [htt, eq_sub_iff_add_eq, add_eq_left] at hmul
  refine ((c.isSplitting (a.cons y)).line z).ne_zero (?_ : t = 0)
  have hne := (c.isSplitting (a.cons y)).one_add_eta_mul_ne_zero hjl
  apply (smul_eq_zero.1 (?_ : (1 + P.eta * v) • t = 0)).resolve_left hne
  rw [add_smul, one_smul, mul_smul]
  exact hmul

section Straight

variable (hw : ∀ a : GraphPath nb o 2 w, (T.g 0 : End (lpow X 2)) * c.idem a =
  (-(P.q : k)⁻¹) • c.idem a)

include hw in
/-- The eigenvalue of a step that goes on straight. -/
theorem val_eq_up {n : ℕ} {x : ι} {a : GraphPath nb o n x} (hg : c.Good a) {y : nb x}
    (h : (a.cons y).IsStraight w) : c.val a y = P.up n :=
  val_eq_of_jm_mul hg (c.jm_mul_idem hw a y h)

/-- All beginnings of the path are good. -/
def AllGood (c : T.OnGraph p γ nb L o) : ∀ {n : ℕ} {x : ι}, GraphPath nb o n x → Prop
  | _, _, .nil => True
  | _, _, .cons a y => AllGood c a ∧ c.Good (a.cons y)

omit [IsAlgClosed k] [IsTensor k C] in
/-- A path all of whose beginnings are good is good. -/
theorem AllGood.good : ∀ {n : ℕ} {x : ι} {a : GraphPath nb o n x}, c.AllGood a → c.Good a
  | _, _, .nil, _ => c.good_nil
  | _, _, .cons _ _, h => h.2

omit [IsAlgClosed k] [IsTensor k C] in
/-- There is one step from the vertex of the unit. -/
theorem eq_of_nil (c : T.OnGraph p γ nb L o) (y y' : nb o) : y' = y :=
  Subtype.ext (Finset.card_le_one.1 c.card_nb.le _ y'.2 _ y.2)

/-- The idempotent of a path of one step is one. -/
theorem idem_one (c : T.OnGraph p γ nb L o) (y : nb o) : c.idem (.cons .nil y) = 1 := by
  have hs := (c.isSplitting (.nil : GraphPath nb o 0 o)).sum
  have : Subsingleton (nb o) := ⟨fun y y' => c.eq_of_nil y' y⟩
  rwa [Fintype.sum_subsingleton _ y, c.idem_nil, map_one] at hs

/-- A path of one step is good. -/
theorem good_one (y : nb o) : c.Good (.cons .nil y) := by
  rw [Good, c.idem_one, map_one]
  exact Commute.one_right _

/-- The weight of the step from the vertex of the unit is the loop value. -/
theorem weight_nil (y : nb o) : c.weight .nil y = P.d := by
  refine (c.isLine .nil).smul_injective ?_
  change c.weight .nil y • c.idem .nil = P.d • c.idem .nil
  rw [← c.cond_idem, c.idem_one, ← map_one (T.incl 0), T.cond_incl, c.idem_nil]

include hw in
/-- **The generating function of the steps out of a straight path** is that of a column. -/
theorem eventually_sum_eq_colGen [CharZero k] : ∀ {n : ℕ} {x : ι} (a : GraphPath nb o n x),
    a.IsStraight w → c.AllGood a → ∀ᶠ u in cofinite,
      ∑ y : nb x, c.weight a y / (u - c.val a y) = P.colGen n u
  | _, _, .nil, _, _ => by
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (c.card_nb.symm ▸ one_pos)
    have hd := weight_nil (c := c) ⟨y, hy⟩
    have : Subsingleton (nb o) := ⟨fun y y' => c.eq_of_nil y' y⟩
    filter_upwards [Param.eventually_ne_cofinite (P.q : k),
      Param.eventually_ne_cofinite (P.down 0)] with u hu hd'
    rw [Fintype.sum_subsingleton _ ⟨y, hy⟩, hd,
      val_eq_up hw c.good_nil (GraphPath.isStraight_one w _), P.colGen_zero hu hd',
      show P.up 0 = 0 from rfl, sub_zero]
  | _, _, .cons (n := n) a x, h, hg => by
    have : ∀ m, Module.Finite k (End (lpow X m)) :=
      fun m => IsLocallyFinite.finite_hom (k := k) _ _
    filter_upwards [(c.isSplitting a).eventually_recursion (c.isSplitting (a.cons x))
        (c.cond_idem a) (jm_mul_step hg.1.good) (c.cond_idem (a.cons x)) (jm_mul_step hg.2),
      eventually_sum_eq_colGen a h.init hg.1, P.colGen_recursion n] with u hu hu' hrec
    rw [hu, hu', val_eq_up hw hg.1.good h]
    linear_combination -hrec

end Straight

end TubaWenzl.Tower.OnGraph
