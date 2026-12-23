/-
Lemmas only: a curve subdivided in the refined lattice keeps its class.
-/
import Canon.Lemmas.FloerLinks.Detection.Tongue.CurveClass
import Canon.Lemmas.FloerLinks.Detection.LatticeLink.Drawing
import Canon.Lemmas.FloerLinks.Detection.NearClass.Lattice
import Canon.Lemmas.FloerLinks.Detection.Refinement.Squares

/-!
# Refining keeps the class of the curve

When the lattice is refined `M` times an edge becomes `M` edges.  The drawing of the refined curve
is that of the curve stretched `M` times, with the same path, so it has the same class
(`FloerLinks.Detection.HasCurveClass.refine`).
-/

open scoped Manifold
open Set Grid.Cubical PolyLink

namespace FloerLinks.Detection

/-- The drawing of a point of a divided edge. -/
theorem latticePoint_edgePoint (M : ℕ) (a b : Vertex) (j : ℕ) :
    latticePoint (edgePoint M a b j) =
      (M : ℝ) • latticePoint a + (j : ℝ) • (latticePoint b - latticePoint a) := by
  ext k
  fin_cases k <;> simp [edgePoint, latticePoint]

/-- Successive points of a divided edge are neighbours. -/
theorem adjacent_edgePoint (M : ℕ) {a b : Vertex} (h : Adjacent a b) (j : ℕ) :
    Adjacent (edgePoint M a b j) (edgePoint M a b (j + 1)) := by
  simp only [Adjacent, edgePoint, Nat.cast_succ, add_one_mul] at h ⊢
  omega

/-- The last point of an edge is the first one of the next. -/
theorem edgePoint_last (M : ℕ) (a b c : Vertex) : edgePoint M a b M = edgePoint M b c 0 := by
  rw [edgePoint_self, edgePoint_zero]

/-- A polygon with every edge divided into equal parts has the same path. -/
theorem polyPath_refine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N M : ℕ}
    (hM : 0 < M) (v v' : ℤ → E)
    (h : ∀ (i : ℤ) (j : ℕ), j < M → v' (M * i + j) = v i + ((j : ℝ) / M) • (v (i + 1) - v i)) :
    Knot.polyPath (M * N) v' = Knot.polyPath N v := by
  funext t
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set x : ℝ := N * t / (2 * Real.pi) with hx
  have e : ((M * N : ℕ) : ℝ) * t / (2 * Real.pi) = M * x := by
    rw [hx]
    push_cast
    ring
  set j : ℕ := ⌊(M : ℝ) * Int.fract x⌋₊
  have h0 : (0 : ℝ) ≤ M * Int.fract x := mul_nonneg hM'.le (Int.fract_nonneg _)
  have hj₀ : (j : ℝ) ≤ M * Int.fract x := Nat.floor_le h0
  have hj₁ : (M : ℝ) * Int.fract x < j + 1 := Nat.lt_floor_add_one _
  have hjM : j < M := by
    have : (M : ℝ) * Int.fract x < M * 1 := mul_lt_mul_of_pos_left (Int.fract_lt_one x) hM'
    exact_mod_cast (show (j : ℝ) < M by linarith)
  have hfl : ⌊(M : ℝ) * x⌋ = (M : ℤ) * ⌊x⌋ + j := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> nlinarith [Int.floor_add_fract x]
  have hfr : Int.fract ((M : ℝ) * x) = M * Int.fract x - j := by
    rw [Int.fract, hfl]
    push_cast
    rw [← Int.self_sub_floor x]
    ring
  have hnext : v' ((M : ℤ) * ⌊x⌋ + j + 1) =
      v ⌊x⌋ + (((j : ℝ) + 1) / M) • (v (⌊x⌋ + 1) - v ⌊x⌋) := by
    rcases (show j + 1 < M ∨ j + 1 = M by omega) with hlt | heq
    · have := h ⌊x⌋ (j + 1) hlt
      push_cast at this
      rw [← this, add_assoc]
    · have := h (⌊x⌋ + 1) 0 hM
      rw [show (M : ℤ) * ⌊x⌋ + j + 1 = M * (⌊x⌋ + 1) + (0 : ℕ) by
        push_cast [← heq]; ring, this, show ((j : ℝ) + 1) = M by exact_mod_cast heq,
        div_self hM'.ne']
      simp
  rw [Knot.polyPath, Knot.polyPath, e, hfl, hfr, h _ j hjM, hnext, ← hx]
  match_scalars <;> field_simp <;> ring

variable {l M : ℕ} {S S' : Finset Vertex} {next next' : Equiv.Perm Vertex}
  {L : Knot.Link 𝓘(ℝ, R3) R3 l}

/-- **Refining keeps the class.**  A curve whose vertices are those dividing the edges of a curve
in a lattice refined `M` times, in the same order, is in the class of the curve. -/
theorem HasCurveClass.refine (hc : HasCurveClass S next L) (hM : 0 < M)
    (hS' : ∀ v, v ∈ S' ↔ ∃ a ∈ S, ∃ j < M, v = edgePoint M a (next a) j)
    (hnext' : ∀ a ∈ S, ∀ j < M,
      next' (edgePoint M a (next a) j) = edgePoint M a (next a) (j + 1)) :
    HasCurveClass S' next' L := by
  classical
  obtain ⟨m, u, hu, hinj, hadj, hm, hS, hnext, hL⟩ := hc.exists_nearIso
  have hmem : ∀ k r, u k r ∈ S := fun k r => (hS _).2 ⟨k, r, rfl⟩
  obtain ⟨ε, hε⟩ := exists_isSmallFor S
  have hpts := LatticeLink.injOn_polygonPoint_of_isEdgeEmbedding (u := u)
    (isEdgeEmbedding_latticePoint hε) hu hinj hmem hadj hm
  -- the stretched curve
  have hscale : Knot.NearIso
      (fun k => Diagram.polygonLoop fun r => (M : ℝ) • latticePoint (u k r)) L := by
    have hc₀ : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 - s + s * M := fun s hs => by
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM
      nlinarith [hs.1, hs.2]
    have hiff := LatticeLink.nearIso_iff_of_continuousOn
      (v := fun s k r => (1 - s + s * M) • latticePoint (u k r)) (L := L)
      (fun k => continuousOn_pi.2 fun r => (by fun_prop)) (fun s hs x hx y hy e => hpts hx hy (by
        have hl : ∀ (A B : R3) (t : ℝ), AffineMap.lineMap ((1 - s + s * M) • A)
            ((1 - s + s * M) • B) t = (1 - s + s * M) • AffineMap.lineMap A B t := fun A B t => by
          simp only [AffineMap.lineMap_apply_module]
          module
        simp only [Diagram.polygonPoint, Knot.polygonPath, hl] at e ⊢
        exact smul_right_injective R3 (hc₀ s hs).ne' e))
    simp only [sub_self, zero_add, one_mul, sub_zero, zero_mul, add_zero, one_smul] at hiff
    exact hiff.1 hL
  -- the divided loops
  choose m' hm' using fun k => Nat.exists_eq_add_of_le'
    (show 1 ≤ M * (m k + 1) from Nat.mul_pos hM (Nat.succ_pos _))
  have hdiv : ∀ k (r : Fin (m' k + 1)), (r : ℕ) / M < m k + 1 := fun k r =>
    Nat.div_lt_of_lt_mul (by rw [hm' k]; exact r.2)
  let w : (k : Fin l) → Fin (m' k + 1) → Vertex := fun k r =>
    edgePoint M (u k ⟨r / M, hdiv k r⟩) (u k (⟨r / M, hdiv k r⟩ + 1)) (r % M)
  have hstep : ∀ k (r : Fin (m' k + 1)), w k (r + 1) =
      edgePoint M (u k ⟨r / M, hdiv k r⟩) (u k (⟨r / M, hdiv k r⟩ + 1)) (r % M + 1) := by
    intro k r
    have hr := r.2
    have hdm := Nat.div_add_mod (r : ℕ) M
    have hj := Nat.mod_lt (r : ℕ) hM
    have hval : ((r + 1 : Fin (m' k + 1)) : ℕ) = ((r : ℕ) + 1) % (M * (m k + 1)) := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, hm' k]
    rcases (show (r : ℕ) % M + 1 < M ∨ (r : ℕ) % M + 1 = M by omega) with hlt | heq
    · have hq := hdiv k r
      have hrv : ((r + 1 : Fin (m' k + 1)) : ℕ) = M * ((r : ℕ) / M) + ((r : ℕ) % M + 1) := by
        rw [hval, Nat.mod_eq_of_lt (by nlinarith)]
        omega
      have e₁ : ((r + 1 : Fin (m' k + 1)) : ℕ) / M = (r : ℕ) / M := by
        rw [hrv, Nat.mul_add_div hM, Nat.div_eq_of_lt hlt, add_zero]
      have e₂ : ((r + 1 : Fin (m' k + 1)) : ℕ) % M = (r : ℕ) % M + 1 := by
        rw [hrv, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      simp only [w, e₁, e₂]
    · have hrv : ((r + 1 : Fin (m' k + 1)) : ℕ) = M * (((r : ℕ) / M + 1) % (m k + 1)) := by
        rw [hval, show (r : ℕ) + 1 = M * ((r : ℕ) / M + 1) by rw [mul_add]; omega,
          Nat.mul_mod_mul_left]
      have e₂ : ((r + 1 : Fin (m' k + 1)) : ℕ) % M = 0 := by rw [hrv, Nat.mul_mod_right]
      have e₁ : (⟨((r + 1 : Fin (m' k + 1)) : ℕ) / M, hdiv k _⟩ : Fin (m k + 1)) =
          ⟨(r : ℕ) / M, hdiv k r⟩ + 1 := Fin.ext (by
        simp only [Fin.val_add, Fin.val_one', Nat.add_mod_mod, hrv, Nat.mul_div_cancel_left _ hM])
      simp only [w, e₁, e₂, heq]
      exact (edgePoint_last M _ _ _).symm
  -- a point of a divided edge determines it
  have hfine : ∀ k k' q q' j j', j < M → j' < M →
      edgePoint M (u k q) (u k (q + 1)) j = edgePoint M (u k' q') (u k' (q' + 1)) j' →
      (⟨k, q⟩ : Σ k, Fin (m k + 1)) = ⟨k', q'⟩ ∧ j = j' := by
    intro k k' q q' j j' hj hj' e
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have key : ∀ k q (j : ℕ), latticePoint (edgePoint M (u k q) (u k (q + 1)) j) =
        (M : ℝ) • Diagram.polygonPoint (fun k r => latticePoint (u k r))
          ((⟨k, q⟩ : Σ k, Fin (m k + 1)), (j : ℝ) / M) := fun k q j => by
      simp only [latticePoint_edgePoint, Diagram.polygonPoint, Knot.polygonPath,
        AffineMap.lineMap_apply_module]
      match_scalars <;> field_simp
      ring
    have e' := smul_right_injective R3 hM'.ne'
      ((key k q j).symm.trans ((congrArg latticePoint e).trans (key k' q' j')))
    have := hpts (mk_mem_prod (mem_univ _)
        ⟨by positivity, (div_lt_one hM').2 (by exact_mod_cast hj)⟩)
      (mk_mem_prod (mem_univ _) ⟨by positivity, (div_lt_one hM').2 (by exact_mod_cast hj')⟩) e'
    simp only [Prod.mk.injEq] at this
    exact ⟨this.1, by exact_mod_cast (div_left_inj' hM'.ne').1 this.2⟩
  have hwu : ∀ k (q : Fin (m k + 1)) (j : ℕ), j < M →
      ∃ r : Fin (m' k + 1), w k r = edgePoint M (u k q) (u k (q + 1)) j := fun k q j hj => by
    have hlt : M * (q : ℕ) + j < m' k + 1 := by
      rw [← hm' k]
      nlinarith [q.2, Nat.mul_le_mul_left M q.2]
    refine ⟨⟨M * q + j, hlt⟩, ?_⟩
    simp only [w, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mul_add_div hM, Nat.div_eq_of_lt hj,
      add_zero, Fin.eta]
  refine hasCurveClass_of_nearIso (m := m') (u := w) (fun k k' r r' e => ?_) (fun k r r' e => ?_)
    (fun k r => ?_) (fun k => ?_) (fun v => ?_) (fun k r => ?_) ?_
  · exact congrArg Sigma.fst (hfine k k' _ _ _ _ (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) e).1
  · obtain ⟨hq, hj⟩ := hfine k k _ _ _ _ (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) e
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Fin.mk.injEq] at hq
    exact Fin.ext (by rw [← Nat.div_add_mod (r : ℕ) M, ← Nat.div_add_mod (r' : ℕ) M, hq, hj])
  · rw [hstep]
    exact adjacent_edgePoint M (hadj k _) _
  · have h1 := hm k
    have h2 := hm' k
    have : m k + 1 ≤ M * (m k + 1) := Nat.le_mul_of_pos_left _ hM
    omega
  · rw [hS']
    constructor
    · rintro ⟨a, ha, j, hj, rfl⟩
      obtain ⟨k, q, rfl⟩ := (hS a).1 ha
      obtain ⟨r, hr⟩ := hwu k q j hj
      exact ⟨k, r, by rw [hr, hnext]⟩
    · rintro ⟨k, r, rfl⟩
      exact ⟨_, hmem k _, _, Nat.mod_lt _ hM, by rw [hnext]⟩
  · have := hnext' _ (hmem k ⟨r / M, hdiv k r⟩) _ (Nat.mod_lt (r : ℕ) hM)
    rw [hnext] at this
    rw [hstep]
    exact this
  · refine (congrArg (fun p => Knot.NearIso p L) (funext fun k => ?_)).mp hscale
    rw [Knot.polygonLoop_eq_polyPath, Knot.polygonLoop_eq_polyPath, ← hm' k]
    refine (polyPath_refine hM _ _ fun i j hj => ?_).symm
    have hi : ((i : ℝ) + 1) = ((i + 1 : ℤ) : ℝ) := by push_cast; rfl
    have e₁ := Diagram.polygonEdgeAt_coe (m k) (i : ℝ)
    have e₂ := Diagram.polygonEdgeAt_coe (m' k) (((M : ℤ) * i + j : ℤ) : ℝ)
    rw [Int.floor_intCast] at e₁ e₂
    have e₃ : ((m' k : ℤ) + 1) = M * ((m k : ℤ) + 1) := by exact_mod_cast (hm' k).symm
    have e₄ : ((M : ℤ) * i + j) % ((m' k : ℤ) + 1) = M * (i % ((m k : ℤ) + 1)) + j := by
      have h₀ := Int.emod_nonneg i (show (m k : ℤ) + 1 ≠ 0 by omega)
      have h₁ := Int.emod_lt_of_pos i (show (0 : ℤ) < (m k : ℤ) + 1 by omega)
      have h₂ := Int.emod_add_mul_ediv i ((m k : ℤ) + 1)
      have hj' : (j : ℤ) < M := by exact_mod_cast hj
      refine ((Int.ediv_emod_unique (a := (M : ℤ) * i + j) (q := i / ((m k : ℤ) + 1))
        (show 0 < (m' k : ℤ) + 1 by omega)).2 ⟨?_, by positivity, ?_⟩).2
      · rw [e₃]
        linear_combination (M : ℤ) * h₂
      · rw [e₃]
        nlinarith
    rw [e₄, ← e₁] at e₂
    have e₅ : (Diagram.polygonEdgeAt (m' k) (((M : ℤ) * i + j : ℤ) : ℝ) : ℕ) =
        M * (Diagram.polygonEdgeAt (m k) (i : ℝ) : ℕ) + j := by exact_mod_cast e₂
    have e₆ : Diagram.polygonEdgeAt (m k) (((i + 1 : ℤ) : ℝ)) =
        Diagram.polygonEdgeAt (m k) (i : ℝ) + 1 := by
      rw [← hi, Diagram.polygonEdgeAt_add_one]
    simp only [w, e₅, e₆, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mul_add_div hM,
      Nat.div_eq_of_lt hj, add_zero, Fin.eta, latticePoint_edgePoint]
    match_scalars <;> field_simp

end FloerLinks.Detection
