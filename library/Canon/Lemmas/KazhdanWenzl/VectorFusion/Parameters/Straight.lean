/-
The crossings and the Jucys–Murphy elements along a straight path of labels.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.Graph

/-!
# Straight paths of labels

A path in the graph of labels is straight if it never turns back and is the only path between any
two of its vertices two steps apart. On the idempotent of a straight path all crossings act by one
number. If it is `-q⁻¹`, the Jucys–Murphy elements act by the contents of the boxes of a column.

* `TubaWenzl.GraphPath.IsStraight`: the condition, for the paths that begin with two given steps.
* `TubaWenzl.Tower.OnGraph.g_mul_idem`, `TubaWenzl.Tower.OnGraph.jm_mul_idem`: the crossings and
  the Jucys–Murphy elements.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat

universe w v u z

namespace TubaWenzl

/-- The path is at `w` after two steps, never turns back, and is the only path between vertices two
steps apart. -/
def GraphPath.IsStraight {ι : Type z} {nb : ι → Finset ι} {o : ι} (w : ι) :
    ∀ {n : ℕ} {x : ι}, GraphPath nb o n x → Prop
  | _, _, .nil => True
  | _, _, .cons .nil _ => True
  | _, _, .cons (.cons (n := n) (x := x) a y) z => GraphPath.IsStraight w (.cons a y) ∧
      (n = 0 → (z : ι) = w) ∧ (z : ι) ≠ x ∧ ∀ y' : nb x, (z : ι) ∈ nb y' → y' = y

/-- A path of one step is straight. -/
theorem GraphPath.isStraight_one {ι : Type z} {nb : ι → Finset ι} {o : ι} (w : ι) (y : nb o) :
    (GraphPath.nil.cons y).IsStraight w := trivial

/-- The beginning of a straight path is straight. -/
theorem GraphPath.IsStraight.init {ι : Type z} {nb : ι → Finset ι} {o w : ι} {n : ℕ} {x : ι} :
    ∀ {a : GraphPath nb o n x} {y : nb x}, (a.cons y).IsStraight w → a.IsStraight w
  | .nil, _, _ => trivial
  | .cons _ _, _, h => h.1

namespace Tower.OnGraph

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [BraidedCategory C] {ι : Type z}
  {nb : ι → Finset ι} {L : ι → C} {X : C} {P : Param k} {T : Tower P fun n => End (lpow X n)}
  {p : ExactPairing X X} {γ : k} {o w : ι} (c : T.OnGraph p γ nb L o)

/-- The idempotent of a path is below those two steps back. -/
theorem incl_incl_idem_mul {n : ℕ} {x : ι} (a : GraphPath nb o n x) (y : nb x) (z : nb (y : ι)) :
    T.incl (n + 1) (T.incl n (c.idem a)) * c.idem ((a.cons y).cons z) =
      c.idem ((a.cons y).cons z) := by
  have h := (c.isSplitting (a.cons y)).incl_mul z
  conv_lhs => rw [← h]
  rw [← mul_assoc, ← map_mul, (c.isSplitting a).incl_mul y, h]

/-- The same from the right. -/
theorem idem_mul_incl_incl {n : ℕ} {x : ι} (a : GraphPath nb o n x) (y : nb x) (z : nb (y : ι)) :
    c.idem ((a.cons y).cons z) * T.incl (n + 1) (T.incl n (c.idem a)) =
      c.idem ((a.cons y).cons z) := by
  have h := (c.isSplitting (a.cons y)).mul_incl z
  conv_lhs => rw [← h]
  rw [mul_assoc, ← map_mul, (c.isSplitting a).mul_incl y, h]

/-- What commutes with the idempotent two steps back acts by a scalar on the idempotent of a path
that is the only one over these two steps. -/
theorem exists_mul_idem_eq {n : ℕ} {x : ι} (a : GraphPath nb o n x) (y : nb x) (z : nb (y : ι))
    (hu : ∀ y' : nb x, (z : ι) ∈ nb (y' : ι) → y' = y) {t : End (lpow X (n + 2))}
    (ht : Commute t (T.incl (n + 1) (T.incl n (c.idem a)))) :
    ∃ l : k, t * c.idem ((a.cons y).cons z) = l • c.idem ((a.cons y).cons z) := by
  obtain ⟨l, hl⟩ := (c.isLine ((a.cons y).cons z)).corner t
  refine ⟨l, ?_⟩
  calc t * c.idem ((a.cons y).cons z)
      = T.incl (n + 1) (T.incl n (c.idem a)) * t * c.idem ((a.cons y).cons z) := by
        rw [← ht.eq, mul_assoc, c.incl_incl_idem_mul]
    _ = T.incl (n + 1) (c.idem (a.cons y)) * t * c.idem ((a.cons y).cons z) := by
        rw [← (c.isSplitting a).sum, map_sum, Finset.sum_mul, Finset.sum_mul,
          Finset.sum_eq_single y]
        · exact fun y' _ hy' => (c.incl_idem_mul_eq_zero _ _ (fun h => hy' (hu y' h)) t).1
        · exact fun h => absurd (Finset.mem_univ _) h
    _ = c.idem ((a.cons y).cons z) * t * c.idem ((a.cons y).cons z) := by
        rw [← (c.isSplitting (a.cons y)).sum, Finset.sum_mul, Finset.sum_mul,
          Finset.sum_eq_single z]
        · exact fun z' _ hz' => (c.isSplitting (a.cons y)).ortho z' z hz' t
        · exact fun h => absurd (Finset.mem_univ _) h
    _ = l • c.idem ((a.cons y).cons z) := hl

/-- The cup over a cap kills a path that does not turn back. -/
theorem e_mul_idem {n : ℕ} {x : ι} (a : GraphPath nb o n x) (y : nb x) (z : nb (y : ι))
    (h : (z : ι) ≠ x) : T.e n * c.idem ((a.cons y).cons z) = 0 := by
  have e := (c.e_mul_mul_idem_eq_zero a ((a.cons y).cons z) h.symm 1).1
  rwa [mul_one, mul_assoc, c.incl_incl_idem_mul] at e

/-- The same from the right. -/
theorem idem_mul_e {n : ℕ} {x : ι} (a : GraphPath nb o n x) (y : nb x) (z : nb (y : ι))
    (h : (z : ι) ≠ x) : c.idem ((a.cons y).cons z) * T.e n = 0 := by
  have e := (c.e_mul_mul_idem_eq_zero a ((a.cons y).cons z) h.symm 1).2
  rwa [mul_one, (T.commute_e n _).eq, ← mul_assoc, c.idem_mul_incl_incl] at e

variable (hw : ∀ a : GraphPath nb o 2 w, (T.g 0 : End (lpow X 2)) * c.idem a =
  (-(P.q : k)⁻¹) • c.idem a)

include hw in
/-- **The crossing along a straight path.** -/
theorem g_mul_idem : ∀ {n : ℕ} {x : ι} (a : GraphPath nb o n x) (y : nb x) (z : nb (y : ι)),
    ((a.cons y).cons z).IsStraight w →
      (T.g n : End (lpow X (n + 2))) * c.idem ((a.cons y).cons z) =
        (-(P.q : k)⁻¹) • c.idem ((a.cons y).cons z)
  | _, _, .nil, y, ⟨z, hz⟩, h => by
    obtain ⟨-, hz', -, -⟩ := h
    obtain rfl : z = w := hz' rfl
    exact hw _
  | _, _, .cons (n := n) a x, y, z, h => by
    obtain ⟨h1, -, hne, hu⟩ := h
    have hl := c.isLine (((a.cons x).cons y).cons z)
    obtain ⟨s, hs⟩ := c.exists_mul_idem_eq (a.cons x) y z hu (T.commute_g (n + 1) _)
    have hs0 := (T.g_scalar_relation hl.ne_zero hs (c.e_mul_idem (a.cons x) y z hne)).1
    have h₁ : T.incl (n + 2) (T.g n : End (lpow X (n + 2))) *
        c.idem (((a.cons x).cons y).cons z) =
          (-(P.q : k)⁻¹) • c.idem (((a.cons x).cons y).cons z) := by
      have hm := (c.isSplitting ((a.cons x).cons y)).incl_mul z
      conv_lhs => rw [← hm]
      rw [← mul_assoc, ← map_mul, g_mul_idem a x y h1, map_smul, smul_mul_assoc, hm]
    rw [hs, T.scalar_eq_of_braid hl.ne_zero (neg_ne_zero.2 (inv_ne_zero P.q.ne_zero)) hs0 h₁ hs]

include hw in
/-- **The Jucys–Murphy element along a straight path.** -/
theorem jm_mul_idem : ∀ {n : ℕ} {x : ι} (a : GraphPath nb o n x) (y : nb x),
    (a.cons y).IsStraight w → T.jm n * c.idem (a.cons y) = P.up n • c.idem (a.cons y)
  | _, _, .nil, y, _ => by simp [jm, Param.up, Param.content]
  | _, _, .cons (n := n) a x, y, h => by
    have hy : T.incl (n + 1) (T.jm n) * c.idem ((a.cons x).cons y) =
        P.up n • c.idem ((a.cons x).cons y) := by
      have hm := (c.isSplitting (a.cons x)).incl_mul y
      conv_lhs => rw [← hm]
      rw [← mul_assoc, ← map_mul, jm_mul_idem a x h.1, map_smul, smul_mul_assoc, hm]
    rw [T.jm_succ_mul_of_g_mul (c.g_mul_idem hw a x y h) (c.e_mul_idem a x y h.2.2.1) hy,
      P.up_succ, Param.below]
    congr 1
    field_simp
    ring

end Tower.OnGraph

end TubaWenzl
