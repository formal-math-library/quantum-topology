/-
Two ways between vertices two steps apart, for crossings that are their own inverses.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Degenerate
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.Weights

/-!
# Two ways between vertices for `q = ±1`

Let two ways lead from the end of a good path to a vertex two steps away, and let the eigenvalues of
their first steps be different. Then the Jucys–Murphy element acts on each way by a number. For
`q = ±1` this number is the eigenvalue of the first step of the other way, unless the crossing does
not link the two ways.

* `TubaWenzl.Tower.OnGraph.exists_jm_mul_way`: the number.
* `TubaWenzl.Tower.OnGraph.exists_g_way`: the alternative.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat

universe w v u z

namespace TubaWenzl.Tower.OnGraph

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [BraidedCategory C] {ι : Type z}
  {nb : ι → Finset ι} {L : ι → C} {X : C} {P : Param k} {T : Tower P fun n => End (lpow X n)}
  {p : ExactPairing X X} {γ : k} {o : ι} {c : T.OnGraph p γ nb L o}

/-- The Jucys–Murphy element before the last acts on a path by the eigenvalue of the step before the
last, on both sides. -/
theorem incl_jm_mul_way {n : ℕ} {x : ι} {a : GraphPath nb o n x} (hg : c.Good a) (y : nb x)
    (z : nb (y : ι)) :
    T.incl (n + 1) (T.jm n) * c.idem ((a.cons y).cons z) =
        c.val a y • c.idem ((a.cons y).cons z) ∧
      c.idem ((a.cons y).cons z) * T.incl (n + 1) (T.jm n) =
        c.val a y • c.idem ((a.cons y).cons z) := by
  have hl := (c.isSplitting (a.cons y)).incl_mul z
  have hr := (c.isSplitting (a.cons y)).mul_incl z
  constructor
  · conv_lhs => rw [← hl]
    rw [← mul_assoc, ← map_mul, jm_mul_step hg, map_smul, smul_mul_assoc, hl]
  · conv_lhs => rw [← hr]
    rw [mul_assoc, ← map_mul, step_mul_jm hg, map_smul, mul_smul_comm, hr]

/-- The idempotents of two ways with different first steps are orthogonal. -/
theorem way_mul_way {n : ℕ} {x : ι} (a : GraphPath nb o n x) {y y' : nb x} (z : nb (y : ι))
    (z' : nb (y' : ι)) (h : y ≠ y') :
    c.idem ((a.cons y).cons z) * c.idem ((a.cons y').cons z') = 0 := by
  have h0 := (c.isSplitting a).ortho y y' h 1
  rw [mul_one] at h0
  rw [← (c.isSplitting (a.cons y)).mul_incl z, ← (c.isSplitting (a.cons y')).incl_mul z', mul_assoc,
    ← mul_assoc (T.incl _ _), ← map_mul, h0, map_zero, zero_mul, mul_zero]

/-- An element that does not link a way with the other ones acts on it by a number, if it commutes
with the idempotent two steps back. -/
theorem exists_mul_way {n : ℕ} {x : ι} (a : GraphPath nb o n x) (y : nb x) (z : nb (y : ι))
    {t : End (lpow X (n + 2))} (ht : Commute t (T.incl (n + 1) (T.incl n (c.idem a))))
    (h : ∀ (y' : nb x) (hz : (z : ι) ∈ nb (y' : ι)), y' ≠ y →
      c.idem ((a.cons y').cons ⟨z, hz⟩) * t * c.idem ((a.cons y).cons z) = 0 ∧
        c.idem ((a.cons y).cons z) * t * c.idem ((a.cons y').cons ⟨z, hz⟩) = 0) :
    ∃ l : k, t * c.idem ((a.cons y).cons z) = l • c.idem ((a.cons y).cons z) ∧
      c.idem ((a.cons y).cons z) * t = l • c.idem ((a.cons y).cons z) := by
  obtain ⟨l, hl⟩ := (c.isLine ((a.cons y).cons z)).corner t
  have key (y' : nb x) (z' : nb (y' : ι)) (hne : (⟨y', z'⟩ : Σ y : nb x, nb (y : ι)) ≠ ⟨y, z⟩) :
      c.idem ((a.cons y').cons z') * t * c.idem ((a.cons y).cons z) = 0 ∧
        c.idem ((a.cons y).cons z) * t * c.idem ((a.cons y').cons z') = 0 := by
    obtain ⟨z', hz'⟩ := z'
    by_cases hz : z' = z
    · subst hz
      exact h y' hz' fun hy => hne (by subst hy; rfl)
    · exact ⟨c.idem_mul_mul_idem _ _ hz _, c.idem_mul_mul_idem _ _ (Ne.symm hz) _⟩
  have hsum : ∑ σ : Σ y : nb x, nb (y : ι), c.idem ((a.cons σ.1).cons σ.2) =
      T.incl (n + 1) (T.incl n (c.idem a)) := by
    rw [Fintype.sum_sigma, ← (c.isSplitting a).sum, map_sum]
    exact Finset.sum_congr rfl fun y' _ => (c.isSplitting (a.cons y')).sum
  refine ⟨l, ?_, ?_⟩
  · calc t * c.idem ((a.cons y).cons z)
        = T.incl (n + 1) (T.incl n (c.idem a)) * t * c.idem ((a.cons y).cons z) := by
          rw [← ht.eq, mul_assoc, c.incl_incl_idem_mul]
      _ = l • c.idem ((a.cons y).cons z) := by
          rw [← hsum, Finset.sum_mul, Finset.sum_mul, Finset.sum_eq_single ⟨y, z⟩, hl]
          · exact fun σ _ hσ => (key σ.1 σ.2 hσ).1
          · exact fun h => absurd (Finset.mem_univ _) h
  · calc c.idem ((a.cons y).cons z) * t
        = c.idem ((a.cons y).cons z) * t * T.incl (n + 1) (T.incl n (c.idem a)) := by
          rw [mul_assoc, ht.eq, ← mul_assoc, c.idem_mul_incl_incl]
      _ = l • c.idem ((a.cons y).cons z) := by
          rw [← hsum, Finset.mul_sum, Finset.sum_eq_single ⟨y, z⟩, hl]
          · exact fun σ _ hσ => (key σ.1 σ.2 hσ).2
          · exact fun h => absurd (Finset.mem_univ _) h

/-- **The Jucys–Murphy element on a way**, if the first steps of the other ways to its end have
other eigenvalues. -/
theorem exists_jm_mul_way {n : ℕ} {x : ι} {a : GraphPath nb o n x} (hg : c.Good a) (y : nb x)
    (z : nb (y : ι))
    (hv : ∀ y' : nb x, y' ≠ y → (z : ι) ∈ nb (y' : ι) → c.val a y' ≠ c.val a y) :
    ∃ l : k, T.jm (n + 1) * c.idem ((a.cons y).cons z) = l • c.idem ((a.cons y).cons z) ∧
      c.idem ((a.cons y).cons z) * T.jm (n + 1) = l • c.idem ((a.cons y).cons z) := by
  refine exists_mul_way a y z (T.commute_jm_incl_incl hg) fun y' hz hy => ?_
  have hJ : T.incl (n + 1) (T.jm n) * T.jm (n + 1) = T.jm (n + 1) * T.incl (n + 1) (T.jm n) :=
    (T.commute_jm_succ n).eq.symm
  obtain ⟨h1, h2⟩ := incl_jm_mul_way hg y z
  obtain ⟨h3, h4⟩ := incl_jm_mul_way hg y' ⟨z, hz⟩
  have hne := sub_ne_zero.2 (hv y' hy hz)
  constructor
  · have e := congrArg (c.idem ((a.cons y').cons ⟨z, hz⟩) * · * c.idem ((a.cons y).cons z)) hJ
    simp only [← mul_assoc] at e
    rw [h4, mul_assoc _ (T.incl (n + 1) (T.jm n)), h1, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, ← sub_eq_zero, ← sub_smul] at e
    exact (smul_eq_zero.1 e).resolve_left hne
  · have e := congrArg (c.idem ((a.cons y).cons z) * · * c.idem ((a.cons y').cons ⟨z, hz⟩)) hJ
    simp only [← mul_assoc] at e
    rw [h2, mul_assoc _ (T.incl (n + 1) (T.jm n)), h3, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, eq_comm, ← sub_eq_zero, ← sub_smul] at e
    exact (smul_eq_zero.1 e).resolve_left hne

/-- **The crossing on one of two ways for `q = ±1`**: either the Jucys–Murphy element has the
eigenvalue of the first step of the other way, or the crossing acts by a number. -/
theorem exists_g_way (hη : P.eta = 0) {n : ℕ} {x : ι} {a : GraphPath nb o n x} (hg : c.Good a)
    {y y' : nb x} (z : nb (y : ι)) (hz : (z : ι) ≠ x)
    (hu : ∀ y'' : nb x, (z : ι) ∈ nb (y'' : ι) → y'' = y ∨ y'' = y')
    (hv : c.val a y' ≠ c.val a y) :
    ∃ l s : k, T.jm (n + 1) * c.idem ((a.cons y).cons z) = l • c.idem ((a.cons y).cons z) ∧
      c.idem ((a.cons y).cons z) * T.jm (n + 1) = l • c.idem ((a.cons y).cons z) ∧
      c.idem ((a.cons y).cons z) * (T.g n : End (lpow X (n + 2))) * c.idem ((a.cons y).cons z) =
        s • c.idem ((a.cons y).cons z) ∧
      (l - c.val a y) * s = 1 ∧
      (l = c.val a y' ∨
        (T.g n : End (lpow X (n + 2))) * c.idem ((a.cons y).cons z) =
          s • c.idem ((a.cons y).cons z) ∧
        c.idem ((a.cons y).cons z) * (T.g n : End (lpow X (n + 2))) =
          s • c.idem ((a.cons y).cons z)) := by
  obtain ⟨l, hl, hl'⟩ := exists_jm_mul_way hg y z fun y'' hy hy' => by
    rcases hu y'' hy' with rfl | rfl
    · exact absurd rfl hy
    · exact hv
  have htt := (c.isLine ((a.cons y).cons z)).idem
  obtain ⟨s, hs⟩ := (c.isLine ((a.cons y).cons z)).corner (T.g n : End (lpow X (n + 2)))
  obtain ⟨hK, hK'⟩ := incl_jm_mul_way hg y z
  have he := c.e_mul_idem a y z hz
  have he' := c.idem_mul_e a y z hz
  refine ⟨l, s, hl, hl', hs, ?_, ?_⟩
  · have e := congrArg (c.idem ((a.cons y).cons z) * · * c.idem ((a.cons y).cons z))
      (T.g_mul_jm_of_eta hη n)
    simp only [mul_sub, mul_add, sub_mul, add_mul, mul_one, ← mul_assoc] at e
    rw [mul_assoc _ (T.incl (n + 1) (T.jm n)), hK, mul_smul_comm, hl', smul_mul_assoc,
      smul_mul_assoc, he', zero_mul, add_zero, hs, htt, smul_smul, smul_smul, eq_sub_iff_add_eq,
      ← eq_sub_iff_add_eq', ← sub_smul] at e
    refine (c.isLine ((a.cons y).cons z)).smul_injective ?_
    change ((l - c.val a y) * s) • _ = (1 : k) • _
    rw [one_smul, sub_mul]
    exact e.symm
  · rw [or_iff_not_imp_left]
    intro hne
    have h0 : ∀ (y'' : nb x) (hz'' : (z : ι) ∈ nb (y'' : ι)), y'' ≠ y →
        c.idem ((a.cons y'').cons ⟨z, hz''⟩) * (T.g n : End (lpow X (n + 2))) *
            c.idem ((a.cons y).cons z) = 0 ∧
          c.idem ((a.cons y).cons z) * (T.g n : End (lpow X (n + 2))) *
            c.idem ((a.cons y'').cons ⟨z, hz''⟩) = 0 := by
      intro y'' hz'' hy
      obtain rfl := (hu y'' hz'').resolve_left hy
      obtain ⟨h3, h4⟩ := incl_jm_mul_way hg y'' ⟨z, hz''⟩
      have h5 := way_mul_way (c := c) a ⟨z, hz''⟩ z hy
      have h6 := way_mul_way (c := c) a z ⟨z, hz''⟩ (Ne.symm hy)
      have e1 := congrArg (c.idem ((a.cons y'').cons ⟨z, hz''⟩) * · * c.idem ((a.cons y).cons z))
        (T.jm_succ_mul_g_inv n).2
      have e2 := congrArg (c.idem ((a.cons y).cons z) * · * c.idem ((a.cons y'').cons ⟨z, hz''⟩))
        (T.jm_succ_mul_g_inv n).1
      simp only [T.g_inv_of_eta hη, mul_sub, mul_add, sub_mul, add_mul, mul_one, ← mul_assoc]
        at e1 e2
      rw [mul_assoc _ (T.jm (n + 1)), hl, mul_smul_comm, h4, smul_mul_assoc, smul_mul_assoc, h5,
        mul_assoc _ (T.e n), he, mul_zero, sub_zero, add_zero, ← sub_eq_zero, ← sub_smul] at e1
      rw [hl', mul_assoc _ (T.incl (n + 1) (T.jm n)), h3, smul_mul_assoc, smul_mul_assoc,
        mul_smul_comm, h6, he', zero_mul, sub_zero, add_zero, ← sub_eq_zero, ← sub_smul] at e2
      exact ⟨(smul_eq_zero.1 e1).resolve_left (sub_ne_zero.2 hne),
        (smul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 hne)⟩
    obtain ⟨s', h1, h2⟩ := exists_mul_way a y z (T.commute_g n _) h0
    obtain rfl : s' = s := (c.isLine ((a.cons y).cons z)).smul_injective (by
      change s' • _ = s • _
      rw [← hs, h2, smul_mul_assoc, htt])
    exact ⟨h1, h2⟩

end TubaWenzl.Tower.OnGraph
