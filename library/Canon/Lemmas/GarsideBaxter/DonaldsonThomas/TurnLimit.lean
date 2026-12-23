import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.Turn
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TriangularLimit

/-!
# The limit of a step round a corner

A crossing followed by a turn is upper triangular; the rows of its table divided by their last
entries are polynomials in the vertex functions, and so are the quotients of neighbouring diagonal
entries.  So its inverse has triangular limits wherever the coordinates have limits, also zero
ones, and both limits vanish when the functions of the crossed edge tend to zero.

## Main statements

* `GarsideBaxter.DonaldsonThomas.exists_tendsto_tableRow`: the normalised forms have limits.
* `GarsideBaxter.DonaldsonThomas.exists_hasTriangularLimit_step`: the limits of a step.
-/

open Filter Topology Matrix FockGoncharov

namespace GarsideBaxter.DonaldsonThomas

/-- The last entry of a form of a table comes from the neighbour on its right. -/
theorem tableRow_succ_last {K : Type*} [Field K] {m : ℕ} (ρ : ℕ → ℕ → K) {c a : ℕ}
    (h : a + (c + 1) < m) :
    tableRow ρ (c + 1) a (⟨a + (c + 1), h⟩ : Fin m) =
      ρ a c * tableRow ρ c (a + 1) (⟨a + 1 + c, by omega⟩ : Fin m) := by
  simp only [tableRow, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [tableRow_eq_zero (a := a) (c := c) (by right; simp only; omega), zero_add]
  congr 2
  exact Fin.ext (by simp only; omega)

variable {α : Type*} {l : Filter α} {m : ℕ}

/-- The extension of values outside the triples is continuous. -/
theorem tendsto_extendTriples {r : α → TripleIndex m → ℝ} {r₀ : TripleIndex m → ℝ}
    (h : ∀ w, Tendsto (fun t => r t w) l (𝓝 (r₀ w))) (a b c : ℕ) :
    Tendsto (fun t => extendTriples (r t) a b c) l (𝓝 (extendTriples r₀ a b c)) := by
  unfold extendTriples
  split_ifs with hw
  exacts [h _, tendsto_const_nhds]

/-- Normalised forms and ratios of neighbouring last entries have limits. -/
theorem exists_tendsto_tableRow {r : α → ℕ → ℕ → ℕ → ℝ} {r₀ : ℕ → ℕ → ℕ → ℝ}
    (hr : ∀ a b c, Tendsto (fun t => r t a b c) l (𝓝 (r₀ a b c)))
    (hfull : ∀ᶠ t in l, IsFullTable m (tableFactor m (r t))) (c : ℕ) :
    ∀ a (h : a + c < m),
      (∀ j : Fin m, ∃ b, Tendsto (fun t => tableRow (tableFactor m (r t)) c a j /
        tableRow (tableFactor m (r t)) c a (⟨a + c, h⟩ : Fin m)) l (𝓝 b)) ∧
      ∀ h' : a + 1 + c < m, ∃ b, Tendsto (fun t =>
        tableRow (tableFactor m (r t)) c a (⟨a + c, h⟩ : Fin m) /
          tableRow (tableFactor m (r t)) c (a + 1) (⟨a + 1 + c, h'⟩ : Fin m)) l (𝓝 b) := by
  induction c with
  | zero =>
    intro a h
    exact ⟨fun j => ⟨if (j : ℕ) = a then 1 else 0, by simp [tableRow, tendsto_const_nhds]⟩,
      fun h' => ⟨1, by simp [tableRow, tendsto_const_nhds]⟩⟩
  | succ c ih =>
    intro a h
    refine ⟨fun j => ?_, fun h' => ?_⟩
    · obtain ⟨hj, hq⟩ := ih a (by omega)
      obtain ⟨b, hb⟩ := hj j
      obtain ⟨q, hq⟩ := hq (by omega)
      obtain ⟨b', hb'⟩ := (ih (a + 1) (by omega)).1 j
      refine ⟨q * b + b', ((hq.mul hb).add hb').congr' ?_⟩
      filter_upwards [hfull] with t ht
      rw [tableRow_succ_last]
      simp only [tableRow, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have := tableRow_last_ne_zero ht (show a + c < m by omega)
      have := tableRow_last_ne_zero ht (show a + 1 + c < m by omega)
      have := ht a c (by omega)
      field_simp
    · obtain ⟨q, hq⟩ := (ih (a + 1) (by omega)).2 (by omega)
      refine ⟨r₀ (a + 1) (m - 2 - c - a) (c + 1) * q, ((hr _ _ _).mul hq).congr' ?_⟩
      filter_upwards [hfull] with t ht
      rw [tableRow_succ_last, tableRow_succ_last]
      have h1 := ht (a + 1) c (by omega)
      have h2 := tableRow_last_ne_zero ht (show a + 1 + 1 + c < m by omega)
      have e : tableFactor m (r t) (a + 1) c =
          tableFactor m (r t) a c * (r t (a + 1) (m - 2 - c - a) (c + 1))⁻¹ := by
        rw [tableFactor, Finset.prod_range_succ, mul_inv, ← tableFactor]
      rw [e] at h1 ⊢
      obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 h1
      rw [ne_eq, inv_eq_zero] at h4
      field_simp

/-- The entries of a crossing followed by a turn: signed forms times products of the crossed
functions. -/
theorem turn_mul_crossMatrix_apply (ρ : ℕ → ℕ → ℝ) (ξ : ℕ → ℝ) (i j : Fin m) :
    ((turnMatrix ρ : Matrix (Fin m) (Fin m) ℝ) * (crossMatrix ξ : Matrix (Fin m) (Fin m) ℝ)) i j =
      (-1) ^ (i : ℕ) * tableRow ρ (i.rev : ℕ) 0 j.rev *
        ((-1) ^ (j.rev : ℕ) * ∏ k ∈ Finset.range (j : ℕ), ξ (k + 1)) := by
  rw [crossMatrix_eq, ← Matrix.mul_assoc, Matrix.mul_diagonal, Matrix.mul_apply,
    Finset.sum_eq_single j.rev]
  · simp [turnMatrix, edgeMatrix, revFrame]
  · intro k _ hk
    simp [revFrame, show j ≠ k.rev from fun h => hk (by rw [h, Fin.rev_rev])]
  · simp

variable {r : α → TripleIndex m → ℝ} {r₀ : TripleIndex m → ℝ} {ξ : α → ℕ → ℝ} {ξ₀ : ℕ → ℝ}

/-- **The limits of a step**: the inverse of a crossing followed by a turn; they vanish when the
functions of the crossed edge tend to zero. -/
theorem exists_hasTriangularLimit_step (hr : ∀ a, Tendsto (fun t => r t a) l (𝓝 (r₀ a)))
    (hr0 : ∀ᶠ t in l, ∀ a, r t a ≠ 0)
    (hξ : ∀ a, 0 < a → a < m → Tendsto (fun t => ξ t a) l (𝓝 (ξ₀ a)))
    (hξ0 : ∀ᶠ t in l, ∀ a, 0 < a → a < m → ξ t a ≠ 0) :
    ∃ R U, HasTriangularLimit l (fun t =>
        ((turnMatrix (tableFactor m (extendTriples (r t))) : Matrix (Fin m) (Fin m) ℝ) *
          crossMatrix (ξ t))⁻¹) R U ∧
      ((∀ a, 0 < a → a < m → ξ₀ a = 0) → R = 0 ∧ U = 0) := by
  by_cases hm : m = 0
  · subst hm
    exact ⟨0, 0, ⟨Eventually.of_forall fun _ i => i.elim0,
      Eventually.of_forall fun _ i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      fun _ => ⟨rfl, rfl⟩⟩
  set A := fun t => (turnMatrix (tableFactor m (extendTriples (r t))) :
    Matrix (Fin m) (Fin m) ℝ) * (crossMatrix (ξ t) : Matrix (Fin m) (Fin m) ℝ)
  -- triangular, with the diagonal of the levels
  have hA : ∀ᶠ t in l, (A t).BlockTriangular id ∧ ∃ c : ℝ, c ≠ 0 ∧
      ∀ i, A t i i = c * stepDiagonal (r t) (ξ t) 1 i := by
    filter_upwards [hr0] with t ht
    obtain ⟨c, hc, htri, hdiag⟩ := exists_turn_mul_crossMatrix
      (r := extendTriples (r t)) (m := m)
      (fun a b e _ => extendTriples_ne_zero ht _ _ _) (ξ t) (Nat.pos_of_ne_zero hm)
    have e : (fun a : TripleIndex m => extendTriples (r t) (a.1 0) (a.1 1) (a.1 2)) = r t :=
      funext fun a => by
        have e : ![a.1 0, a.1 1, a.1 2] = a.1 := funext fun i => by fin_cases i <;> rfl
        simp only [extendTriples, e, dif_pos a.2]
    rw [e] at hdiag
    exact ⟨htri, c, hc, hdiag⟩
  have hstep : ∀ᶠ t in l, ∀ i : Fin m, ∀ n ∈ Finset.range (i : ℕ),
      ξ t (n + 1) * levelProduct (r t) 1 (n + 1) ≠ 0 := by
    filter_upwards [hr0, hξ0] with t ht hx i n hn
    exact mul_ne_zero (hx _ n.succ_pos (by have := Finset.mem_range.1 hn; omega))
      (levelProduct_ne_zero ht _ _)
  have hne : ∀ᶠ t in l, ∀ i, A t i i ≠ 0 := by
    filter_upwards [hA, hstep] with t ⟨_, c, hc, hd⟩ hs i
    rw [hd]
    exact mul_ne_zero hc (Finset.prod_ne_zero_iff.2 (hs i))
  -- the ratios of the diagonal
  have hratio : ∀ i j : Fin m, i < j → Tendsto (fun t => A t j j / A t i i) l
      (𝓝 (∏ n ∈ Finset.Ico (i : ℕ) j, ξ₀ (n + 1) * levelProduct r₀ 1 (n + 1))) := by
    intro i j hij
    refine (tendsto_finsetProd _ fun n hn => (hξ (n + 1) n.succ_pos (by
      have := (Finset.mem_Ico.1 hn).2; omega)).mul
        (tendsto_finsetProd _ fun a _ => hr a)).congr' ?_
    filter_upwards [hA, hstep] with t ⟨_, c, hc, hd⟩ hs
    rw [hd, hd, stepDiagonal, stepDiagonal, ← Finset.prod_range_mul_prod_Ico
      (fun n => ξ t (n + 1) * levelProduct (r t) 1 (n + 1)) (Fin.le_def.1 hij.le)]
    have := Finset.prod_ne_zero_iff.2 (hs i)
    field_simp
    rfl
  -- the normalised rows
  have hrow : ∀ i j : Fin m, ∃ b, Tendsto (fun t =>
      tableRow (tableFactor m (extendTriples (r t))) (i.rev : ℕ) 0 j.rev /
        tableRow (tableFactor m (extendTriples (r t))) (i.rev : ℕ) 0 i.rev) l (𝓝 b) := by
    intro i j
    obtain ⟨b, hb⟩ := (exists_tendsto_tableRow (tendsto_extendTriples hr)
      (hr0.mono fun t ht => isFullTable_extendTriples ht) (i.rev : ℕ) 0 (by omega)).1 j.rev
    refine ⟨b, hb.congr fun t => ?_⟩
    rw [show (⟨0 + (i.rev : ℕ), _⟩ : Fin m) = i.rev from Fin.ext (Nat.zero_add _)]
  choose B hB using hrow
  let N : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
    (-1) ^ (j.rev : ℕ) / (-1) ^ (i.rev : ℕ) * B i j * ∏ n ∈ Finset.Ico (i : ℕ) j, ξ₀ (n + 1)
  have hN : ∀ i j : Fin m, i < j → Tendsto (fun t => A t i j / A t i i) l (𝓝 (N i j)) := by
    intro i j hij
    refine (((hB i j).const_mul _).mul (tendsto_finsetProd _ fun n hn => hξ (n + 1) n.succ_pos
      (by have := (Finset.mem_Ico.1 hn).2; omega))).congr' ?_
    filter_upwards [hr0, hξ0] with t ht hx
    simp only [A]
    rw [turn_mul_crossMatrix_apply, turn_mul_crossMatrix_apply,
      ← Finset.prod_range_mul_prod_Ico (fun n => ξ t (n + 1)) (Fin.le_def.1 hij.le)]
    have := tableRow_last_ne_zero (isFullTable_extendTriples ht) (a := 0) (c := (i.rev : ℕ))
      (m := m) (by omega)
    rw [show (⟨0 + (i.rev : ℕ), _⟩ : Fin m) = i.rev from Fin.ext (Nat.zero_add _)] at this
    have : ∏ k ∈ Finset.range (i : ℕ), ξ t (k + 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k hk =>
        hx _ k.succ_pos (by have := Finset.mem_range.1 hk; omega)
    field_simp
  have h := hasTriangularLimit_inv (hA.mono fun t h => h.1) hne
    (r := Matrix.of fun i j : Fin m =>
      ∏ n ∈ Finset.Ico (i : ℕ) j, ξ₀ (n + 1) * levelProduct r₀ 1 (n + 1)) hratio hN
  by_cases h0 : ∀ a, 0 < a → a < m → ξ₀ a = 0
  · refine ⟨0, 0, h.congr (fun i j hij => ?_) fun i j hij => ?_, fun _ => ⟨rfl, rfl⟩⟩
    · exact Finset.prod_eq_zero (i := (i : ℕ))
        (Finset.mem_Ico.2 ⟨le_rfl, Fin.lt_def.1 hij⟩)
        (by rw [h0 _ (Nat.succ_pos _) (by omega), zero_mul])
    · have e : unitUpper N = unitUpper 0 := by
        ext a b
        by_cases hab : a < b
        · simp only [unitUpper, N, Matrix.of_apply, if_pos hab, if_neg hab.ne]
          rw [Finset.prod_eq_zero (i := (a : ℕ)) (Finset.mem_Ico.2 ⟨le_rfl, Fin.lt_def.1 hab⟩)
            (h0 ((a : ℕ) + 1) (Nat.succ_pos _) (by omega)), mul_zero, Matrix.zero_apply]
        · simp [unitUpper, hab]
      rw [e, unitUpper_zero, inv_one, Matrix.one_apply_ne hij.ne, Matrix.zero_apply]
  · exact ⟨_, _, h, fun h' => absurd h' h0⟩

end GarsideBaxter.DonaldsonThomas
