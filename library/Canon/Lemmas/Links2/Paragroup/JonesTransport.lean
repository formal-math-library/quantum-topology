import Canon.Lemmas.Links2.Paragroup.ConnectionWeights
import Canon.Lemmas.Links2.Paragroup.StringTrace
import Canon.Published2.Paragroup.ConnectionEmbedding

/-!
# The embedding given by a connection and the Jones projections

By the two conditions of Ocneanu the embedding of string algebras given by a biunitary connection
sends the Jones projections to the Jones projections.

## Main result

* `Published2.Paragroup.BiunitaryConnection.transport_jonesProj`
-/

open Matrix BipartiteMultigraph
open scoped ComplexConjugate Kronecker

namespace Published2.Paragroup.BiunitaryConnection

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {K : StringGraph V} {L : WeightedGraph W} (α : BiunitaryConnection K.toWeightedGraph L)

/-- Two cells in a row, over an edge of the upper graph and the same edge backwards. -/
theorem sum_value_mul_value {b : V} {c c' d : W} (m : α.Edge b c) (k : Fin (L.graph.adj c c'))
    (j : α.Edge b d) (l : Fin (L.graph.adj c' d)) :
    ∑ e : EdgeTo K.graph b, (√(K.weight e.source) : ℂ) *
        ∑ n : α.Edge e.source c', α.value e.rev.index m n k * α.value e.index n j l =
      if (⟨c, m, k⟩ : Σ c, α.Edge b c × Fin (L.graph.adj c c')) =
          ⟨d, j, l.cast (L.graph.adj_comm _ _)⟩ then
        ((√(K.weight b) * √(L.weight c') / √(L.weight d) : ℝ) : ℂ) else 0 := by
  have h := congrFun₂ (α.isBiunitary.block_mul_conjTranspose b c') ⟨c, m, k⟩
    ⟨d, j, l.cast (L.graph.adj_comm _ _)⟩
  let f : EdgeTo K.graph b ≃ Σ a, Fin (K.graph.adj b a) :=
    { toFun e := ⟨e.source, e.rev.index⟩
      invFun e := ⟨e.1, e.2.cast (K.graph.adj_comm _ _)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have h1 (e : EdgeTo K.graph b) (n : α.Edge e.source c') : α.value e.index n j l =
      (√(K.weight b * L.weight c' / (K.weight e.source * L.weight d)) : ℝ) *
        conj (α.value e.rev.index j n (l.cast (L.graph.adj_comm _ _))) :=
    α.isBiunitary.renormalization e.rev.index j n (l.cast (L.graph.adj_comm _ _))
  have h2 : ∑ e : EdgeTo K.graph b, ∑ n : α.Edge e.source c',
      α.value e.rev.index m n k * conj (α.value e.rev.index j n (l.cast (L.graph.adj_comm _ _))) =
        if (⟨c, m, k⟩ : Σ c, α.Edge b c × Fin (L.graph.adj c c')) =
          ⟨d, j, l.cast (L.graph.adj_comm _ _)⟩ then 1 else 0 := by
    refine (f.sum_comp fun e => ∑ n : α.Edge e.1 c',
      α.value e.2 m n k * conj (α.value e.2 j n (l.cast (L.graph.adj_comm _ _)))).trans ?_
    refine Eq.trans ?_ (h.trans (one_apply ..))
    rw [mul_apply, Fintype.sum_sigma, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun a _ => (Fintype.sum_prod_type' fun k' (n : α.Edge a c') =>
      α.value k' m n k * conj (α.value k' j n (l.cast (L.graph.adj_comm _ _)))).symm
  have h3 (e : EdgeTo K.graph b) : √(K.weight e.source) *
      √(K.weight b * L.weight c' / (K.weight e.source * L.weight d)) =
        √(K.weight b) * √(L.weight c') / √(L.weight d) := by
    have h0 := (Real.sqrt_pos.2 (K.weight_pos e.source)).ne'
    rw [Real.sqrt_div (mul_pos (K.weight_pos _) (L.weight_pos _)).le,
      Real.sqrt_mul (K.weight_pos _).le, Real.sqrt_mul (K.weight_pos _).le, mul_div_assoc',
      mul_div_mul_left _ _ h0]
  have h4 (e : EdgeTo K.graph b) : (√(K.weight e.source) : ℂ) *
      ∑ n : α.Edge e.source c', α.value e.rev.index m n k * α.value e.index n j l =
        (√(K.weight b) * √(L.weight c') / √(L.weight d) : ℝ) * ∑ n : α.Edge e.source c',
          α.value e.rev.index m n k *
            conj (α.value e.rev.index j n (l.cast (L.graph.adj_comm _ _))) := by
    rw [← h3 e, Complex.ofReal_mul, mul_assoc]
    refine congrArg _ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [h1, mul_left_comm]
  simp only [h4]
  rw [← Finset.mul_sum, h2, mul_ite, mul_one, mul_zero]

omit [Fintype V] [DecidableEq V] in
/-- The coefficient of a detour. -/
theorem cup_detour {n : ℕ} {v : V} (p q : K.Path n v) (e : EdgeTo K.graph v) :
    K.cup n v (p.detour e) q =
      if p = q then ((√(K.weight e.source) / √(K.eigenvalue * K.weight v) : ℝ) : ℂ) else 0 := by
  simp only [StringGraph.cup, of_apply, StringGraph.Path.detour_inj]
  split_ifs with h <;> simp [h]

/-- The amplitudes carry the combinations of detours in the upper graph to those in the lower
graph. -/
theorem amp_mul_cup (n : ℕ) (d : W) :
    α.amp (n + 2) d * (blockDiagonal' fun b => K.cup n b ⊗ₖ
      (1 : Matrix (α.Edge b d) (α.Edge b d) ℂ)) = α.large.cup n d * α.amp n d := by
  have : Nonempty V := K.nonempty_start.map Sigma.fst
  ext x ⟨b, p, j⟩
  cases x with | snoc l x
  cases x with | snoc k q
  have h1 : (α.amp (n + 2) d * blockDiagonal' fun b => K.cup n b ⊗ₖ
      (1 : Matrix (α.Edge b d) (α.Edge b d) ℂ)) (.snoc l (.snoc k q)) ⟨b, p, j⟩ =
        ∑ x, K.cup n b x p * α.amp (n + 2) d (.snoc l (.snoc k q)) ⟨b, x, j⟩ := by
    rw [mul_apply, Fintype.sum_sigma, Finset.sum_eq_single b, Fintype.sum_prod_type]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single j]
      · rw [blockDiagonal'_apply_eq, kroneckerMap_apply, one_apply_eq, mul_one, mul_comm]
      · intro j' _ hj
        rw [blockDiagonal'_apply_eq, kroneckerMap_apply, one_apply_ne hj, mul_zero, mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun b' _ hb => Finset.sum_eq_zero fun y _ => by
        rw [blockDiagonal'_apply_ne _ _ _ hb, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h2 (e : EdgeTo K.graph b) : α.amp (n + 2) d (.snoc l (.snoc k q)) ⟨b, p.detour e, j⟩ =
      ∑ m : α.Edge e.source l.source, (∑ m' : α.Edge b k.source, α.amp n k.source q ⟨b, p, m'⟩ *
        α.value e.rev.index m' m k.index) * α.value e.index m j l.index :=
    rfl
  have h3 : ∑ x, K.cup n b x p * α.amp (n + 2) d (.snoc l (.snoc k q)) ⟨b, x, j⟩ =
      ∑ m' : α.Edge b k.source, α.amp n k.source q ⟨b, p, m'⟩ *
        if (⟨k.source, m', k.index⟩ : Σ c, α.Edge b c × Fin (L.graph.adj c l.source)) =
          ⟨d, j, l.index.cast (L.graph.adj_comm _ _)⟩ then
            ((√(L.weight l.source) / √(L.eigenvalue * L.weight d) : ℝ) : ℂ) else 0 := by
    have h4 (m' : α.Edge b k.source) :
        (if (⟨k.source, m', k.index⟩ : Σ c, α.Edge b c × Fin (L.graph.adj c l.source)) =
          ⟨d, j, l.index.cast (L.graph.adj_comm _ _)⟩ then
            ((√(L.weight l.source) / √(L.eigenvalue * L.weight d) : ℝ) : ℂ) else 0) =
          ((√(K.eigenvalue * K.weight b))⁻¹ : ℝ) * ∑ e : EdgeTo K.graph b,
            (√(K.weight e.source) : ℂ) * ∑ m : α.Edge e.source l.source,
              α.value e.rev.index m' m k.index * α.value e.index m j l.index := by
      refine Eq.trans ?_ (congrArg (_ * ·) (α.sum_value_mul_value m' k.index j l.index).symm)
      rw [mul_ite, mul_zero, ← Complex.ofReal_mul]
      refine if_congr Iff.rfl (congrArg _ ?_) rfl
      have hb := (Real.sqrt_pos.2 (K.weight_pos b)).ne'
      rw [α.eigenvalue_eq, Real.sqrt_mul K.eigenvalue_pos.le, Real.sqrt_mul K.eigenvalue_pos.le]
      field_simp
    simp only [h4]
    rw [K.sum_cup_mul]
    simp only [h2, Finset.mul_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun e _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
    refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun m _ => ?_
    rw [div_eq_mul_inv, Complex.ofReal_mul]
    ring
  rw [h1, h3, mul_apply]
  obtain rfl | hk := eq_or_ne k l.rev
  · have h4 (q' : α.large.Path n d) : α.large.cup n d (.snoc l (.snoc l.rev q)) q' =
        if q = q' then ((√(L.weight l.source) / √(L.eigenvalue * L.weight d) : ℝ) : ℂ) else 0 :=
      cup_detour q q' l
    rw [Finset.sum_eq_single j, Finset.sum_eq_single q, h4, if_pos rfl]
    · exact (congrArg (_ * ·) (if_pos rfl)).trans (mul_comm _ _)
    · exact fun q' _ h => by rw [h4, if_neg h.symm, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
    · intro m' _ h
      refine mul_eq_zero_of_right _ (if_neg fun h' => h ?_)
      exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h').2)).1
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro q' _
      refine mul_eq_zero_of_left (Finset.sum_eq_zero fun f _ => if_neg fun h => hk ?_) _
      obtain ⟨rfl, h⟩ := StringGraph.Path.snoc.inj h
      exact (StringGraph.Path.snoc.inj (eq_of_heq h)).1
    · intro m' _
      refine mul_eq_zero_of_right _ (if_neg fun h => hk ?_)
      exact congrArg (fun x : Σ c, α.Edge b c × Fin (L.graph.adj c l.source) =>
        (⟨x.1, x.2.2⟩ : EdgeTo α.large.graph l.source)) h

/-- **Jones projections.** The embedding given by a connection sends the Jones projections of the
upper graph to those of the lower graph. -/
theorem transport_jonesProj (n : ℕ) :
    α.transport (n + 2) (K.jonesProj n) = α.large.jonesProj n := by
  ext d : 1
  have h1 : α.extend (K.jonesProj n) d =
      (blockDiagonal' fun b => K.cup n b ⊗ₖ (1 : Matrix (α.Edge b d) (α.Edge b d) ℂ)) *
        (blockDiagonal' fun b => K.cup n b ⊗ₖ (1 : Matrix (α.Edge b d) (α.Edge b d) ℂ))ᴴ := by
    rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
    refine congrArg _ (funext fun b => ?_)
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      K.jonesProj_eq]
  change α.amp (n + 2) d * α.extend (K.jonesProj n) d * (α.amp (n + 2) d)ᴴ = _
  rw [h1, ← Matrix.mul_assoc, amp_mul_cup, Matrix.mul_assoc, ← conjTranspose_mul, amp_mul_cup,
    conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (α.amp n d),
    (α.isRectUnitary_amp n d).mul_conjTranspose, Matrix.one_mul, α.large.jonesProj_eq]

end Published2.Paragroup.BiunitaryConnection
