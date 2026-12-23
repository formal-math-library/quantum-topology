/-
The idempotents of the first column of labels in the tower of a labelled category.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Labelled
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Shapes

/-!
# The idempotents along the first column

In a labelled category the columns `[1 ^ n]` have exactly one path of diagrams, whose idempotent
`colIdem n` lies in the level `n` of the tower; the diagrams one box away give the idempotents
`colEdge n ν` one level up. Along the column the crossing acts by `-q⁻¹` and the Jucys–Murphy
element by the contents, and, where `jm n` commutes with `colIdem n` (`GoodAt n`), the weights
and eigenvalues of the steps are defined.

* `TubaWenzl.Tower.IsLabelled`: the setting.
* `TubaWenzl.Tower.IsLabelled.g_mul_colIdem`, `TubaWenzl.Tower.IsLabelled.jm_mul_colIdem`: the
  crossing and the Jucys–Murphy element along the column.
* `TubaWenzl.Tower.IsLabelled.colWeight`, `TubaWenzl.Tower.IsLabelled.colVal`: weights and
  eigenvalues of the steps.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat

universe w v u

namespace TubaWenzl

namespace Tower

section General

variable {k : Type w} [Field k] {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)]
  [∀ n, Algebra k (A n)] (T : Tower P A)

/-- What commutes with a Jucys–Murphy element does so one strand higher. -/
theorem commute_jm_incl_incl {n : ℕ} {a : A n} (h : Commute (T.jm n) (T.incl n a)) :
    Commute (T.jm (n + 1)) (T.incl (n + 1) (T.incl n a)) := by
  rw [jm]
  exact (((T.commute_g n a).mul_left (h.map (T.incl (n + 1)))).mul_left
    (T.commute_g n a)).add_left
    ((T.commute_g n a).mul_left ((Commute.one_left _).sub_left (T.commute_e n a)))

/-- The Jucys–Murphy element one strand higher, on an element fixed by the crossing. -/
theorem jm_succ_mul_of_g_mul {n : ℕ} {x : A (n + 2)} {s a : k}
    (hg : (T.g n : A (n + 2)) * x = s • x) (he : T.e n * x = 0)
    (hy : T.incl (n + 1) (T.jm n) * x = a • x) :
    T.jm (n + 1) * x = (s * a * s + s) • x := by
  rw [jm, add_mul, mul_assoc, mul_assoc, hg, sub_eq_add_neg, mul_assoc, add_mul, one_mul,
    neg_mul, he, neg_zero, add_zero, mul_smul_comm, hy, smul_smul, mul_smul_comm, hg, smul_smul,
    ← add_smul]

/-- A crossing on an element that it fixes and the cup over a cap kills has one of the two
eigenvalues. -/
theorem g_scalar_relation {n : ℕ} {x : A (n + 2)} {s : k} (hx : x ≠ 0)
    (hg : (T.g n : A (n + 2)) * x = s • x) (he : T.e n * x = 0) :
    s ≠ 0 ∧ s - s⁻¹ = P.eta := by
  have hs : s ≠ 0 := fun h0 => hx (by
    have h := congrArg ((((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) * ·) hg
    rwa [h0, zero_smul, mul_zero, Units.inv_mul_cancel_left] at h)
  have hi : (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) * x = s⁻¹ • x := by
    rw [eq_inv_smul_iff₀ hs, ← mul_smul_comm, ← hg, Units.inv_mul_cancel_left]
  refine ⟨hs, smul_left_injective k hx ?_⟩
  have h := congrArg (· * x) (T.skein n)
  simp only [sub_mul, hg, hi, smul_mul_assoc, one_mul, he, sub_zero] at h
  simpa [sub_smul] using h

/-- Two neighbouring crossings that act on one element by numbers act by the same number. -/
theorem scalar_eq_of_braid {n : ℕ} {x : A (n + 3)} {s t : k} (hx : x ≠ 0) (hs : s ≠ 0)
    (ht : t ≠ 0) (h₁ : T.incl (n + 2) (T.g n : A (n + 2)) * x = s • x)
    (h₂ : (T.g (n + 1) : A (n + 3)) * x = t • x) : s = t := by
  have e := congrArg (· * x) (T.braid n)
  simp only [mul_assoc, h₁, h₂, mul_smul_comm, smul_smul] at e
  exact mul_left_cancel₀ (mul_ne_zero hs ht)
    (by linear_combination smul_left_injective k hx e)

end General

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] {S : Set YoungDiagram} {Y : YoungDiagram → C} {P : Param k}

omit [IsTensor k C] [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The crossing on a summand of the square. -/
theorem IsPowerTower.g_mul_idem {X : C} {T : Tower P fun n => End (lpow X n)}
    {p : ExactPairing X X} {γ : k} (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) {W : C}
    (t : Retract W (lpow X 2)) {x : k} (hx : rSymbol k X X W = (γ * x) • LinearMap.id) :
    (T.g 0 : End (lpow X 2)) * t.idem = x • t.idem := by
  set i' := t.i ≫ (λ_ X).hom ▷ X with hi
  have e : i' ≫ (β_ X X).hom = (γ * x) • i' := LinearMap.congr_fun hx i'
  have et : t.i = i' ≫ (λ_ X).inv ▷ X := by simp [hi]
  have hl : t.i ≫ lastTwo (β_ X X).hom (𝟙_ C) = (γ * x) • t.i := by
    rw [et, ← Linear.smul_comp, ← e, lastTwo_tensorUnit]
    simp
  rw [hT.g_eq]
  change (t.r ≫ t.i) ≫ (γ⁻¹ • lastTwo (β_ _ _).hom (lpow X 0)) = _
  refine (Linear.comp_smul ..).trans ?_
  change γ⁻¹ • ((t.r ≫ t.i) ≫ lastTwo (β_ X X).hom (𝟙_ C)) = _
  rw [Category.assoc, hl, Linear.comp_smul, smul_smul, inv_mul_cancel_left₀ hγ]
  rfl

/-- A power tower of the object of one box of a category labelled by a set connected below,
with the eigenvalues of the braiding. -/
structure IsLabelled (T : Tower P fun n => End (lpow (Y oneBox) n))
    (p : ExactPairing (Y oneBox) (Y oneBox)) (γ : k) (S : Set YoungDiagram) : Prop where
  labelling : IsBoxRuleLabelling S Y
  lower : IsConnectedBelow S
  power : T.IsPowerTower p γ
  scale_ne : γ ≠ 0
  q_sq_ne : (P.q : k) ^ 2 ≠ -1
  eigenvalues : HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol) (γ * P.q) (-γ * (P.q : k)⁻¹)
    (γ * (P.r : k)⁻¹)

variable {T : Tower P fun n => End (lpow (Y oneBox) n)}
  {p : ExactPairing (Y oneBox) (Y oneBox)} {γ : k}

namespace IsLabelled

variable (c : T.IsLabelled p γ S)

omit [IsAlgClosed k] [IsTensor k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
include c in
/-- The columns shorter than a column of the set lie in it. -/
theorem colDiagram_mem_of_le {m n : ℕ} (hn : colDiagram n ∈ S) (h : m ≤ n) :
    colDiagram m ∈ S := by
  induction h with
  | refl => exact hn
  | @step j _ ih =>
    obtain ⟨ν, hν, hle, hc⟩ := c.lower _ hn (by rw [card_colDiagram]; omega)
    rw [card_colDiagram] at hc
    exact ih (eq_colDiagram_of_le hle (by omega) ▸ hν)

/-- The step down the column as a neighbour. -/
abbrev colNext {n : ℕ} (hn : colDiagram (n + 1) ∈ S) : BoxNbr S (colDiagram n) :=
  ⟨colDiagram (n + 1), hn, adjacent_colDiagram_succ n⟩

/-- The column as a summand of the tensor power. -/
noncomputable def colRetract (c : T.IsLabelled p γ S) :
    ∀ n, colDiagram n ∈ S → Retract (Y (colDiagram n)) (lpow (Y oneBox) n)
  | 0, _ => Retract.ofIso (eqToIso (congrArg Y colDiagram_zero) ≪≫ c.labelling.2.2.1.some.symm)
  | n + 1, hn => pushRetract (c.colRetract n (c.colDiagram_mem_of_le hn (Nat.le_succ n)))
      (c.labelling.boxRetract (c.colDiagram_mem_of_le hn (Nat.le_succ n)) (colNext hn))

/-- The idempotent of the column. -/
noncomputable def colIdem (n : ℕ) (hn : colDiagram n ∈ S) : End (lpow (Y oneBox) n) :=
  (c.colRetract n hn).idem

/-- The idempotent of a step out of the column. -/
noncomputable def colEdge (n : ℕ) (hn : colDiagram n ∈ S) (ν : BoxNbr S (colDiagram n)) :
    End (lpow (Y oneBox) (n + 1)) :=
  (pushRetract (c.colRetract n hn) (c.labelling.boxRetract hn ν)).idem

omit [IsAlgClosed k] [IsTensor k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The edge to the next column is the idempotent of that column. -/
theorem colEdge_next {n : ℕ} (hn : colDiagram n ∈ S) (hn1 : colDiagram (n + 1) ∈ S) :
    c.colEdge n hn (colNext hn1) = c.colIdem (n + 1) hn1 := rfl

omit [IsAlgClosed k] [IsTensor k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The idempotent of the empty column is one. -/
theorem colIdem_zero (hn : colDiagram 0 ∈ S) : c.colIdem 0 hn = 1 := by
  simp only [colIdem, colRetract, Retract.idem, End.one_def]
  exact Iso.inv_hom_id _

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The idempotent of a column is a line idempotent. -/
theorem isLine (n : ℕ) (hn : colDiagram n ∈ S) : IsLineIdempotent k (c.colIdem n hn) :=
  isLineIdempotent_idem c.labelling hn _

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The edges out of a column split its idempotent. -/
theorem isSplitting (n : ℕ) (hn : colDiagram n ∈ S) :
    T.IsSplitting (c.colIdem n hn) (c.colEdge n hn) :=
  isSplitting_boxRetract c.labelling c.power hn _

/-- `jm n` commutes with the idempotent of the column. -/
def GoodAt (n : ℕ) (hn : colDiagram n ∈ S) : Prop :=
  Commute (T.jm n) (T.incl n (c.colIdem n hn))

omit [IsAlgClosed k] [IsTensor k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The empty column is good. -/
theorem goodAt_zero (hn : colDiagram 0 ∈ S) : c.GoodAt 0 hn := by
  rw [GoodAt, c.colIdem_zero, map_one]
  exact Commute.one_right _

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The idempotent of the column of one box is one. -/
theorem colIdem_one (hn : colDiagram 1 ∈ S) : c.colIdem 1 hn = 1 := by
  have h0 := c.colDiagram_mem_of_le hn zero_le_one
  have : Subsingleton (BoxNbr S (colDiagram 0)) :=
    ⟨fun x y => Subtype.ext (((adjacent_colDiagram_zero_iff _).1 x.2.2).trans
      ((adjacent_colDiagram_zero_iff _).1 y.2.2).symm)⟩
  have h := (c.isSplitting 0 h0).sum
  rw [Fintype.sum_subsingleton _ (colNext hn), c.colEdge_next, c.colIdem_zero, map_one] at h
  exact h

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The column of one box is good. -/
theorem goodAt_one (hn : colDiagram 1 ∈ S) : c.GoodAt 1 hn := by
  rw [GoodAt, c.colIdem_one, map_one]
  exact Commute.one_right _

/-- A column two boxes longer is reached by one path. -/
theorem not_adjacent_colDiagram_add_two {n : ℕ} {σ : BoxNbr S (colDiagram n)}
    (hσ : σ.1 ≠ colDiagram (n + 1)) : ¬ Adjacent σ.1 (colDiagram (n + 2)) := by
  rcases n with _ | m
  · exact absurd ((adjacent_colDiagram_zero_iff _).1 σ.2.2) hσ
  · rcases (adjacent_colDiagram_iff m _).1 σ.2.2 with h | h | h
    · refine h ▸ not_adjacent_of_card ?_
      rw [card_colDiagram, card_colDiagram]
      omega
    · exact absurd h hσ
    · exact h ▸ not_adjacent_colHook_colDiagram m

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- What commutes with the idempotent two steps back acts by a scalar on the idempotent of a
column. -/
theorem mul_colIdem_add_two {n : ℕ} (hn : colDiagram (n + 2) ∈ S)
    {a : End (lpow (Y oneBox) (n + 2))}
    (ha : Commute a (T.incl (n + 1) (T.incl n
      (c.colIdem n (c.colDiagram_mem_of_le hn (by omega)))))) :
    ∃ l : k, a * c.colIdem (n + 2) hn = l • c.colIdem (n + 2) hn := by
  have h0 := c.colDiagram_mem_of_le hn (show n ≤ n + 2 by omega)
  have h1 := c.colDiagram_mem_of_le hn (show n + 1 ≤ n + 2 by omega)
  have hu := incl_incl_idem_mul c.labelling c.power h0 hn (c.colRetract n h0) (colNext h1)
    (fun σ hσ => not_adjacent_colDiagram_add_two fun h => hσ (Subtype.ext h))
    (c.colRetract (n + 2) hn)
  obtain ⟨l, hl⟩ := (c.isLine (n + 2) hn).corner a
  have key : ∀ b, T.incl (n + 1) (c.colIdem (n + 1) h1) * b * c.colIdem (n + 2) hn =
      c.colIdem (n + 2) hn * b * c.colIdem (n + 2) hn := fun b => by
    rw [← (c.isSplitting (n + 1) h1).sum, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_eq_single (colNext hn)]
    · rfl
    · exact fun σ _ hσ => (c.isSplitting (n + 1) h1).ortho σ (colNext hn) hσ b
    · exact fun h => absurd (Finset.mem_univ _) h
  have hE : T.incl (n + 1) (T.incl n (c.colIdem n h0)) * c.colIdem (n + 2) hn =
      c.colIdem (n + 2) hn := by
    have e1 := hu 1
    have e2 := key 1
    simp only [mul_one] at e1 e2
    exact e1.trans (e2.trans (c.isLine (n + 2) hn).idem)
  refine ⟨l, ?_⟩
  calc a * c.colIdem (n + 2) hn
      = T.incl (n + 1) (T.incl n (c.colIdem n h0)) * a * c.colIdem (n + 2) hn := by
        rw [← ha.eq, mul_assoc, hE]
    _ = l • c.colIdem (n + 2) hn := by
        rw [← hl, ← key a]
        exact hu a

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The cup-cap of the last two strands kills the idempotent of a column. -/
theorem e_mul_colIdem {n : ℕ} (hn : colDiagram (n + 2) ∈ S) :
    T.e n * c.colIdem (n + 2) hn = 0 := by
  have h0 := c.colDiagram_mem_of_le hn (show n ≤ n + 2 by omega)
  have h1 := c.colDiagram_mem_of_le hn (show n + 1 ≤ n + 2 by omega)
  have e : T.incl (n + 1) (T.incl n (c.colIdem n h0)) * c.colIdem (n + 2) hn =
      c.colIdem (n + 2) hn := by
    conv_lhs => rw [← c.colEdge_next h1 hn, ← (c.isSplitting (n + 1) h1).incl_mul (colNext hn)]
    rw [← mul_assoc, ← map_mul, ← c.colEdge_next h0 h1, (c.isSplitting n h0).incl_mul,
      c.colEdge_next h0 h1, (c.isSplitting (n + 1) h1).incl_mul]
    rfl
  rw [← e, ← mul_assoc]
  exact (e_mul_idem_eq_zero c.labelling c.power h0 hn
    (fun h => by have := colDiagram_injective h; omega) _ _).2

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The crossing along the column. -/
theorem g_mul_colIdem : ∀ (n : ℕ) (hn : colDiagram (n + 2) ∈ S),
    (T.g n : End (lpow (Y oneBox) (n + 2))) * c.colIdem (n + 2) hn =
      (-(P.q : k)⁻¹) • c.colIdem (n + 2) hn
  | 0, hn => by
    refine c.power.g_mul_idem c.scale_ne (c.colRetract 2 hn) ?_
    rw [colDiagram_two, mul_neg, ← neg_mul]
    exact c.eigenvalues.2.1.2
  | n + 1, hn => by
    have h2 := c.colDiagram_mem_of_le hn (show n + 2 ≤ n + 3 by omega)
    have hne := (c.isLine (n + 3) hn).ne_zero
    obtain ⟨s, hs⟩ := c.mul_colIdem_add_two (n := n + 1) hn (T.commute_g (n + 1) _)
    have hs0 := (T.g_scalar_relation hne hs (c.e_mul_colIdem hn)).1
    have h₁ : T.incl (n + 2) (T.g n : End (lpow (Y oneBox) (n + 2))) * c.colIdem (n + 3) hn =
        (-(P.q : k)⁻¹) • c.colIdem (n + 3) hn := by
      conv_lhs => rw [← c.colEdge_next h2 hn, ← (c.isSplitting (n + 2) h2).incl_mul (colNext hn)]
      rw [← mul_assoc, ← map_mul, g_mul_colIdem n h2, map_smul, smul_mul_assoc,
        (c.isSplitting (n + 2) h2).incl_mul]
      rfl
    rw [hs, T.scalar_eq_of_braid hne (neg_ne_zero.2 (inv_ne_zero P.q.ne_zero)) hs0 h₁ hs]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The Jucys–Murphy element along the column. -/
theorem jm_mul_colIdem : ∀ (n : ℕ) (hn : colDiagram (n + 1) ∈ S),
    T.jm n * c.colIdem (n + 1) hn = P.up n • c.colIdem (n + 1) hn
  | 0, hn => by simp [jm, Param.up, Param.content]
  | n + 1, hn => by
    have h1 := c.colDiagram_mem_of_le hn (show n + 1 ≤ n + 2 by omega)
    have hy : T.incl (n + 1) (T.jm n) * c.colIdem (n + 2) hn = P.up n • c.colIdem (n + 2) hn := by
      conv_lhs => rw [← c.colEdge_next h1 hn, ← (c.isSplitting (n + 1) h1).incl_mul (colNext hn)]
      rw [← mul_assoc, ← map_mul, jm_mul_colIdem n h1, map_smul, smul_mul_assoc,
        (c.isSplitting (n + 1) h1).incl_mul]
      rfl
    rw [T.jm_succ_mul_of_g_mul (c.g_mul_colIdem n hn) (c.e_mul_colIdem hn) hy, P.up_succ,
      Param.below]
    congr 1
    field_simp
    ring

open Classical in
/-- The weight of a step out of the column, `0` for a diagram that is no such step. -/
noncomputable def colWeight (n : ℕ) (hn : colDiagram n ∈ S) (μ : YoungDiagram) : k :=
  if hμ : μ ∈ S ∧ Adjacent (colDiagram n) μ then
    Classical.epsilon fun x : k => T.cond n (c.colEdge n hn ⟨μ, hμ⟩) = x • c.colIdem n hn
  else 0

open Classical in
/-- The eigenvalue of a step out of the column, `q` for a diagram that is no such step. -/
noncomputable def colVal (n : ℕ) (hn : colDiagram n ∈ S) (μ : YoungDiagram) : k :=
  if hμ : μ ∈ S ∧ Adjacent (colDiagram n) μ then
    Classical.epsilon fun x : k => T.jm n * c.colEdge n hn ⟨μ, hμ⟩ = x • c.colEdge n hn ⟨μ, hμ⟩
  else P.q

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The conditional expectation of an edge is its weight times the idempotent of the column. -/
theorem cond_colEdge (n : ℕ) (hn : colDiagram n ∈ S) (ν : BoxNbr S (colDiagram n)) :
    T.cond n (c.colEdge n hn ν) = c.colWeight n hn ν.1 • c.colIdem n hn := by
  rw [colWeight, dif_pos ν.2]
  exact Classical.epsilon_spec
    (p := fun x : k => T.cond n (c.colEdge n hn ν) = x • c.colIdem n hn)
    ((c.isSplitting n hn).exists_weight (c.isLine n hn) ν)

variable {c}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- At a good column the Jucys–Murphy element acts on an edge by its eigenvalue from the left. -/
theorem jm_mul_colEdge {n : ℕ} {hn : colDiagram n ∈ S} (hg : c.GoodAt n hn)
    (ν : BoxNbr S (colDiagram n)) :
    T.jm n * c.colEdge n hn ν = c.colVal n hn ν.1 • c.colEdge n hn ν := by
  rw [colVal, dif_pos ν.2]
  obtain ⟨x, hx, -⟩ := (c.isSplitting n hn).exists_scalar hg ν
  exact Classical.epsilon_spec
    (p := fun x : k => T.jm n * c.colEdge n hn ν = x • c.colEdge n hn ν) ⟨x, hx⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- At a good column the Jucys–Murphy element acts on an edge by its eigenvalue from the right. -/
theorem colEdge_mul_jm {n : ℕ} {hn : colDiagram n ∈ S} (hg : c.GoodAt n hn)
    (ν : BoxNbr S (colDiagram n)) :
    c.colEdge n hn ν * T.jm n = c.colVal n hn ν.1 • c.colEdge n hn ν :=
  (c.isSplitting n hn).mul_eq_of_mul_eq hg (jm_mul_colEdge hg ν)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The eigenvalue towards the next column is the content of the box below. -/
theorem colVal_next {n : ℕ} {hn : colDiagram n ∈ S} (hg : c.GoodAt n hn)
    (hn1 : colDiagram (n + 1) ∈ S) : c.colVal n hn (colDiagram (n + 1)) = P.up n := by
  have h := jm_mul_colEdge hg (colNext hn1)
  rw [c.colEdge_next, c.jm_mul_colIdem] at h
  exact ((c.isLine (n + 1) hn1).smul_injective h).symm

end IsLabelled

end Tower

end TubaWenzl
