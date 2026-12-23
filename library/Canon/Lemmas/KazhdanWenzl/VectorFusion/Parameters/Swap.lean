/-
The eigenvalues of two steps in succession between two labels.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.Weights

/-!
# Two steps in succession

Two steps from one vertex to another have the eigenvalues of two adjacent boxes, unless the second
eigenvalue is that of the first step of another way between the two vertices.

* `TubaWenzl.Tower.OnGraph.adjacent_val`: the alternative.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat

universe w v u z

namespace TubaWenzl.Tower.OnGraph

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [BraidedCategory C] {ι : Type z}
  {nb : ι → Finset ι} {L : ι → C} {X : C} {P : Param k} {T : Tower P fun n => End (lpow X n)}
  {p : ExactPairing X X} {γ : k} {o : ι} {c : T.OnGraph p γ nb L o}

/-- The crossing does not link two ways between vertices if the second eigenvalue of the one is not
the first of the other. -/
theorem idem_mul_g_mul_idem_eq_zero {n : ℕ} {x : ι} {a : GraphPath nb o n x} (hg : c.Good a)
    {y y' : nb x} (hg' : c.Good (a.cons y)) {z : nb (y : ι)} {z' : nb (y' : ι)} (hy : y' ≠ y)
    (hz : (z' : ι) ≠ x) (hv : c.val (a.cons y) z ≠ c.val a y') :
    c.idem ((a.cons y').cons z') * (T.g n : End (lpow X (n + 2))) *
      c.idem ((a.cons y).cons z) = 0 := by
  set t := c.idem ((a.cons y).cons z) with ht
  set t' := c.idem ((a.cons y').cons z') with ht'
  have hJ : T.jm (n + 1) * t = c.val (a.cons y) z • t := jm_mul_step hg' z
  have hr : t' * T.incl (n + 1) (c.idem (a.cons y')) = t' := (c.isSplitting (a.cons y')).mul_incl z'
  have hl : T.incl (n + 1) (c.idem (a.cons y)) * t = t := (c.isSplitting (a.cons y)).incl_mul z
  have hK : t' * T.incl (n + 1) (T.jm n) = c.val a y' • t' := by
    conv_lhs => rw [← hr]
    rw [mul_assoc, ← map_mul, step_mul_jm hg, map_smul, mul_smul_comm, hr]
  have h0 : t' * t = 0 := by
    have h := (c.isSplitting a).ortho y' y hy 1
    rw [mul_one] at h
    rw [← hr, ← hl, mul_assoc, ← mul_assoc (T.incl _ _), ← map_mul, h, map_zero, zero_mul,
      mul_zero]
  have h := congrArg (t' * · * t) (T.jm_mul_g n)
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, smul_mul_assoc, mul_smul_comm] at h
  rw [← mul_assoc, hK, ← mul_assoc t' (T.e n), c.idem_mul_e a y' z' hz, zero_mul, zero_mul,
    add_zero, h0, zero_add, mul_assoc t' (T.jm (n + 1)) t, hJ, mul_smul_comm, h0, smul_zero,
    smul_zero, sub_zero, mul_assoc t' (_ * _) t, mul_assoc _ (T.jm (n + 1)) t, hJ, mul_smul_comm,
    mul_smul_comm, ← mul_assoc, smul_mul_assoc] at h
  rw [← sub_eq_zero, smul_mul_assoc, ← sub_smul] at h
  exact (smul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hv.symm)

/-- **Two steps in succession** that do not turn back have the eigenvalues of two adjacent boxes,
unless the second eigenvalue is that of the first step of another way between the two vertices. -/
theorem adjacent_val {n : ℕ} {x : ι} {a : GraphPath nb o n x} (hg : c.Good a) {y : nb x}
    (hg' : c.Good (a.cons y)) {z : nb (y : ι)} (hz : (z : ι) ≠ x)
    (hv : ∀ y' : nb x, y' ≠ y → (z : ι) ∈ nb (y' : ι) → c.val (a.cons y) z ≠ c.val a y') :
    P.Adjacent (c.val a y) (c.val (a.cons y) z) := by
  classical
  set t := c.idem ((a.cons y).cons z) with ht
  obtain ⟨s, hs⟩ := (c.isLine ((a.cons y).cons z)).corner (T.g n : End (lpow X (n + 2)))
  have hgt : (T.g n : End (lpow X (n + 2))) * t = s • t := by
    have key (y' : nb x) : T.incl (n + 1) (c.idem (a.cons y')) * (T.g n : End (lpow X (n + 2))) *
        t = if y' = y then s • t else 0 := by
      by_cases hy : (z : ι) ∈ nb (y' : ι)
      · rw [← (c.isSplitting (a.cons y')).sum, Finset.sum_mul, Finset.sum_mul,
          Finset.sum_eq_single ⟨z, hy⟩]
        · split_ifs with h
          · subst h
            exact hs
          · exact idem_mul_g_mul_idem_eq_zero hg hg' h hz (hv y' h hy)
        · exact fun z' _ hz' => c.idem_mul_mul_idem _ _ (fun h => hz' (Subtype.ext h)) _
        · exact fun h => absurd (Finset.mem_univ _) h
      · rw [if_neg (show ¬y' = y from fun h => hy (h ▸ z.2))]
        exact (c.incl_idem_mul_eq_zero _ _ hy _).1
    calc (T.g n : End (lpow X (n + 2))) * t
        = T.incl (n + 1) (T.incl n (c.idem a)) * (T.g n : End (lpow X (n + 2))) * t := by
          rw [← (T.commute_g n _).eq, mul_assoc, c.incl_incl_idem_mul]
      _ = s • t := by
          rw [← (c.isSplitting a).sum, map_sum, Finset.sum_mul, Finset.sum_mul,
            Finset.sum_congr rfl fun y' _ => key y', Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  have he := c.e_mul_idem a y z hz
  obtain ⟨hs0, hs1⟩ := T.g_scalar_relation (c.isLine _).ne_zero hgt he
  have hK : T.incl (n + 1) (T.jm n) * t = c.val a y • t := by
    have h := (c.isSplitting (a.cons y)).incl_mul z
    conv_lhs => rw [ht, ← h]
    rw [← mul_assoc, ← map_mul, jm_mul_step hg, map_smul, smul_mul_assoc, h]
  rw [val_eq_of_jm_mul hg' (T.jm_succ_mul_of_g_mul hgt he hK)]
  have : s = P.q ∨ s = -(P.q : k)⁻¹ := by
    have hq := P.q.ne_zero
    have : (s - P.q) * (s + (P.q : k)⁻¹) = 0 := by
      rw [Param.eta] at hs1
      field_simp at hs1 ⊢
      linear_combination hs1
    exact (mul_eq_zero.1 this).imp sub_eq_zero.1 eq_neg_of_add_eq_zero_left
  rcases this with rfl | rfl
  · exact Or.inl (by rw [Param.right]; ring)
  · exact Or.inr (by rw [Param.below]; ring)

end TubaWenzl.Tower.OnGraph
