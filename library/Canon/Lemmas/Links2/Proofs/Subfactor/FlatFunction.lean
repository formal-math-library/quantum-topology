import Canon.Lemmas.Links2.Proofs.Subfactor.FlatField
import Canon.Lemmas.Subfactor.ADE.FlatCount

/-!
# Flat functions on closed walks

The proofs call a function on the walks of a graph flat if the cells of the graph carry it from the
lower to the upper walks. For the functions on closed walks these are the official flat fields, from
the identity connection to a power of the product of the connection of the graph and its conjugate,
whose vertical edges are walks.

## Main result

* `Published2.Links.FlatFunction.isFlatFun_iff`
-/

open Published2.Paragroup Subfactor Subfactor.StringGraph Published2.Links.SubfactorConnection

namespace Published2.Links.FlatFunction

variable {K : StringGraph} (d : EpsilonData K) {k : ℕ} {F : List K.V → ℂ}

/-- The value of a function on closed walks at a tuple that is not closed. -/
theorem apply_ofFn (hF : IsClosedFun F) {n : ℕ} {P : Fin (n + 1) → K.V}
    (hP : P (Fin.last n) ≠ P 0) : F (List.ofFn P) = 0 := by
  rw [List.ofFn_succ]
  refine hF _ _ fun h => hP (Eq.trans ?_ h)
  have := List.getLast_ofFn (f := P) (by simp)
  simp only [List.ofFn_succ] at this
  exact this.symm

/-- The cells of the power carry the field of a function on closed walks as they carry the
function. -/
theorem sum_power_mul (hF : IsClosedFun F) (p : (d.power k).E) {v : K.V}
    (h : K.adj (d.vertices k p 0) v) :
    ∑ q, (d.power k).W p q * d.funField k F q v =
      K.transfer d.ε (d.vertices k p 0) (List.ofFn fun i : Fin (2 * k) => d.vertices k p i.succ) v
        F := by
  simp only [EpsilonData.funField, Matrix.of_apply, EpsilonData.power_W]
  rw [← d.sum_eq_transfer]
  refine (d.sum_vertices k fun Q => (if K.adj (d.vertices k p 0) (Q 0) then (1 : ℂ) else 0) *
    (∏ i : Fin (2 * k), K.cell d.ε (d.vertices k p i.castSucc) (d.vertices k p i.succ)
      (Q i.castSucc) (Q i.succ)) *
    (if Q 0 = v ∧ Q (Fin.last (2 * k)) = v then F (List.ofFn Q) else 0)).trans
    (Finset.sum_congr rfl fun q _ => ?_)
  by_cases hv : q 0 = v
  · subst hv
    by_cases hl : q (Fin.last (2 * k)) = q 0
    · simp [h, hl]
    · simp [hl, apply_ofFn hF hl, -List.ofFn_succ]
  · simp [hv]

/-- The cells of the identity connection do not change the field of a function on closed walks. -/
theorem sum_mul_one_W (hF : IsClosedFun F) (p : (d.power k).E) {v : K.V}
    (h : K.adj (d.vertices k p 0) v) :
    ∑ e, d.funField k F p e * (Connection.one K).W e v = F (List.ofFn (d.vertices k p)) := by
  have hW (e : K.V) : (Connection.one K).W e v = if K.adj e v then 1 else 0 := rfl
  refine (Finset.sum_eq_single (d.vertices k p 0) (fun e _ he => ?_) (by simp)).trans ?_
  · rw [EpsilonData.funField, Matrix.of_apply, if_neg fun h => he h.1.symm, zero_mul]
  · rw [hW, if_pos h, mul_one, EpsilonData.funField, Matrix.of_apply]
    by_cases hl : d.vertices k p (Fin.last (2 * k)) = d.vertices k p 0
    · rw [if_pos ⟨rfl, hl⟩]
    · rw [if_neg fun h => hl h.2, apply_ofFn hF hl]

/-- The field of a function on closed walks is flat exactly if the function is. -/
theorem funField_mem_flat_iff (hF : IsClosedFun F) :
    d.funField k F ∈ Connection.Flat (Connection.one K) (d.power k) ↔
      K.IsFlatFun d.ε (2 * k) F := by
  refine ⟨fun h a c p hp hc hac => ?_, fun h => d.funField_mem_flat h hF⟩
  obtain ⟨P, hP⟩ : ∃ P : Fin (2 * k + 1) → K.V, List.ofFn P = a :: p := by
    rw [← hp]
    exact ⟨(a :: p).get, List.ofFn_get _⟩
  rw [← hP, isChain_ofFn] at hc
  obtain ⟨e, rfl⟩ := d.exists_vertices_eq k P hc
  obtain ⟨rfl, rfl⟩ := List.cons.injEq _ _ _ _ ▸ (List.ofFn_succ.symm.trans hP)
  rw [← hP, ← sum_mul_one_W d hF e hac, Connection.Flat.sum_mul_W h, sum_power_mul d hF e hac]

/-- **Flat functions.** A function on the closed walks of length `2 * k` of a graph is flat in the
proofs exactly if its values are the entries of an official flat field from the identity connection
to the product of `k` copies of `α` and its conjugate in turn, where `α` is the connection of the
graph. -/
theorem isFlatFun_iff (hF : IsClosedFun F) :
    K.IsFlatFun d.ε (2 * k) F ↔
      (fun _ _ => Matrix.of fun p _ => F (List.ofFn (d.vertices k p.1))) ∈
        (official (Connection.one K)).flatFields (official (d.power k)) := by
  rw [← funField_mem_flat_iff d hF, ← blocks_mem_iff]
  · refine Eq.to_iff (congrArg (· ∈ _) (funext₂ fun v w => Matrix.ext fun p e => ?_))
    refine if_pos ⟨?_, ?_⟩
    · exact (d.vertices_zero k p.1).trans (p.2.1.trans e.2.1.symm)
    · exact (d.vertices_last k p.1).trans (p.2.2.trans e.2.2.symm)
  · intro p v h
    refine if_neg fun h' => h ⟨?_, ?_⟩
    · exact (d.vertices_zero k p).symm.trans h'.1
    · exact (d.vertices_last k p).symm.trans h'.2

end Published2.Links.FlatFunction
