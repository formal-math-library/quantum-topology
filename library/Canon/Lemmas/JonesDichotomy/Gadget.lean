import Canon.Lemmas.JonesDichotomy.CodeBlock
import Canon.Lemmas.JonesDichotomy.CodeOps
import Canon.Lemmas.JonesDichotomy.Proj

/-!
# The gadget of two blocks in the generic path model

Two blocks of the qubit code are eight strands. With the idempotents `p_i = e_i / δ` of the
generic path model, their complements `q_i = 1 - p_i` and the projection `P₀` to the walks that
visit the vertex `1` at the place `4`, the products

* `P₀ p₃ p₂ p₄ p₃` (the equality gadget) and
* `P₀ p₃ p₂ q₄ p₃` (the disjunction gadget)

are diagonal on the code walks of two blocks and send no code walk outside the code: a code walk
of the bits `a`, `b` is multiplied by `JonesDichotomy.gE δ a b`, respectively
`JonesDichotomy.gO δ a b`.

The reason is that the nested product `e_{k+3} e_{k+2} e_{k+4} e_{k+3}` of four generators is the
diagram with two nested caps over two nested cups: between two walks that visit the vertex `1` at
the place `k + 4` its entry vanishes unless the walks are equal and visit the same vertex `a` at
the places `k + 2` and `k + 6`, and then it is `1 / λ_a`. As for the Temperley–Lieb relations,
the computation is done for matrices on all sequences of vertices, where a generator changes a
single site, and then restricted to walks.

* `JonesRep.Generic.bigTL_nested_apply`, `JonesRep.Generic.tl_nested_apply`: the entries of the
  nested product, on all sequences and on walks.
* `JonesRep.Generic.bench`, `JonesRep.Generic.gadget`: the projection `P₀` and the two gadgets.
* `JonesRep.Generic.gadget_false_apply`, `JonesRep.Generic.gadget_true_apply`: the columns of the
  gadgets at a walk that visits the vertex `1` at the place `4`.
* `JonesRep.Generic.gadget_apply_codeWalk`: the columns of the gadgets at the code walks of two
  blocks.
-/

namespace JonesRep.Generic

open Matrix JonesApproximation JonesDichotomy

variable {K : Type*} [Field K] {r n ℓ : ℕ} {δ : K}

/-! ### The nested product of four generators -/

/-- The entry of `bigTL` at `k + 3` into a sequence updated at the sites `k + 4`, `k + 5` and
`k + 3`. -/
theorem bigTL_apply_update₃ (k : ℕ) (hk : k + 6 ≤ n) (p c : Fin (n + 1) → Fin r)
    (v₁ v₂ v₃ : Fin r) :
    bigTL δ r n (k + 3) (by omega) p
        (Function.update (Function.update (Function.update c ⟨k + 4, by omega⟩ v₁)
          ⟨k + 5, by omega⟩ v₂) ⟨k + 3, by omega⟩ v₃) =
      if p ⟨k + 3, by omega⟩ = v₃ ∧ p ⟨k + 5, by omega⟩ = v₂ ∧
          ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 3 → (j : ℕ) ≠ k + 4 → (j : ℕ) ≠ k + 5 → p j = c j then
        kern δ v₃ (p ⟨k + 4, by omega⟩) v₁ v₂
      else 0 := by
  rw [bigTL_apply_update]
  simp only [update_apply_val, show ¬ k + 3 = k + 5 by omega, show ¬ k + 3 = k + 4 by omega,
    show ¬ k + 3 + 1 = k + 3 by omega, show ¬ k + 3 + 1 = k + 5 by omega,
    show ¬ k + 3 + 2 = k + 3 by omega, show k + 3 + 1 = k + 4 from rfl,
    show k + 3 + 2 = k + 5 from rfl, if_true, if_false]
  congr 1
  apply propext
  constructor
  · intro hh
    refine ⟨?_, ?_, fun j h3 h4 h5 => ?_⟩
    · have := hh ⟨k + 3, by omega⟩ (by simp)
      simpa using this
    · have := hh ⟨k + 5, by omega⟩ (by simp)
      simpa using this
    · rw [hh j h4, if_neg h3, if_neg h5, if_neg h4]
  · rintro ⟨h1, h2, h3⟩ j hj
    by_cases hj3 : (j : ℕ) = k + 3
    · rw [if_pos hj3, ← h1]
      congr 1
      exact Fin.ext hj3
    · rw [if_neg hj3]
      by_cases hj5 : (j : ℕ) = k + 5
      · rw [if_pos hj5, ← h2]
        congr 1
        exact Fin.ext hj5
      · rw [if_neg hj5, if_neg hj]
        exact h3 j hj3 hj hj5

/-- The nested product `E_{k+3} E_{k+2} E_{k+4} E_{k+3}` of four generators on all sequences:
its entry at two sequences that agree away from the sites `k + 3`, `k + 4`, `k + 5` is a product
of four local amplitudes, and the other entries vanish. -/
theorem bigTL_nested_apply (k : ℕ) (hk : k + 6 ≤ n) (p c : Fin (n + 1) → Fin r) :
    (bigTL δ r n (k + 3) (by omega) * bigTL δ r n (k + 2) (by omega) *
        bigTL δ r n (k + 4) (by omega) * bigTL δ r n (k + 3) (by omega)) p c =
      if ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 3 → (j : ℕ) ≠ k + 4 → (j : ℕ) ≠ k + 5 → p j = c j then
        kern δ (p ⟨k + 3, by omega⟩) (p ⟨k + 4, by omega⟩) (c ⟨k + 2, by omega⟩)
            (p ⟨k + 5, by omega⟩) *
          kern δ (c ⟨k + 2, by omega⟩) (p ⟨k + 3, by omega⟩) (c ⟨k + 3, by omega⟩)
            (c ⟨k + 2, by omega⟩) *
          kern δ (c ⟨k + 2, by omega⟩) (p ⟨k + 5, by omega⟩) (c ⟨k + 5, by omega⟩)
            (c ⟨k + 6, by omega⟩) *
          kern δ (c ⟨k + 3, by omega⟩) (c ⟨k + 2, by omega⟩) (c ⟨k + 4, by omega⟩)
            (c ⟨k + 5, by omega⟩)
      else 0 := by
  have e1 : (bigTL δ r n (k + 3) (by omega) * bigTL δ r n (k + 2) (by omega) *
        bigTL δ r n (k + 4) (by omega) * bigTL δ r n (k + 3) (by omega)) p c =
      ∑ v₁, (bigTL δ r n (k + 3) (by omega) * bigTL δ r n (k + 2) (by omega) *
        bigTL δ r n (k + 4) (by omega)) p (Function.update c ⟨k + 4, by omega⟩ v₁) *
          amp δ r n (k + 3) (by omega) c v₁ :=
    mul_siteOp_apply _ _ _ _ _
  have e2 : ∀ x, (bigTL δ r n (k + 3) (by omega) * bigTL δ r n (k + 2) (by omega) *
        bigTL δ r n (k + 4) (by omega)) p x =
      ∑ v₂, (bigTL δ r n (k + 3) (by omega) * bigTL δ r n (k + 2) (by omega)) p
        (Function.update x ⟨k + 5, by omega⟩ v₂) * amp δ r n (k + 4) (by omega) x v₂ :=
    fun x => mul_siteOp_apply _ _ _ _ _
  have e3 : ∀ x, (bigTL δ r n (k + 3) (by omega) * bigTL δ r n (k + 2) (by omega)) p x =
      ∑ v₃, bigTL δ r n (k + 3) (by omega) p (Function.update x ⟨k + 3, by omega⟩ v₃) *
        amp δ r n (k + 2) (by omega) x v₃ :=
    fun x => mul_siteOp_apply _ _ _ _ _
  have a2 : ∀ v₁ v₂ : Fin r, amp δ r n (k + 4) (by omega)
      (Function.update c ⟨k + 4, by omega⟩ v₁) v₂ =
        kern δ v₁ v₂ (c ⟨k + 5, by omega⟩) (c ⟨k + 6, by omega⟩) := by
    intro v₁ v₂
    unfold amp
    rw [update_mk_apply, update_mk_apply, update_mk_apply]
    rw [if_pos rfl, if_neg (by omega), if_neg (by omega)]
  have a3 : ∀ v₁ v₂ v₃ : Fin r, amp δ r n (k + 2) (by omega)
      (Function.update (Function.update c ⟨k + 4, by omega⟩ v₁) ⟨k + 5, by omega⟩ v₂) v₃ =
        kern δ (c ⟨k + 2, by omega⟩) v₃ (c ⟨k + 3, by omega⟩) v₁ := by
    intro v₁ v₂ v₃
    unfold amp
    rw [update_mk_apply, update_mk_apply, update_mk_apply, update_mk_apply, update_mk_apply,
      update_mk_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos rfl]
  rw [e1]
  simp only [e2, e3, bigTL_apply_update₃ k hk, a2, a3]
  simp only [sum_ite_and_mul (p ⟨k + 3, by omega⟩) _ (fun w : Fin r => kern δ w _ _ _)
    (fun w : Fin r => kern δ _ w _ _)]
  simp only [sum_ite_and_mul (p ⟨k + 5, by omega⟩) _
    (fun w : Fin r => kern δ _ _ _ w * kern δ _ _ _ _) (fun w : Fin r => kern δ _ w _ _)]
  -- the sum over `v₁` has one term, at `v₁ = c (k + 2)`
  rw [Finset.sum_eq_single (c ⟨k + 2, by omega⟩)]
  · unfold amp
    by_cases hP : ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 3 → (j : ℕ) ≠ k + 4 → (j : ℕ) ≠ k + 5 →
        p j = c j
    · rw [if_pos hP, if_pos hP]
    · rw [if_neg hP, if_neg hP, zero_mul]
  · intro v _ hv
    have : kern δ (c ⟨k + 2, by omega⟩) (p ⟨k + 3, by omega⟩) (c ⟨k + 3, by omega⟩) v = 0 :=
      kern_eq_zero_of_ne fun h => hv (Fin.ext h.symm)
    rw [this]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A walk that visits the vertex `1` visits the vertex `2` one step earlier. -/
theorem _root_.JonesRep.Path.vertex_pred_of_vertex_eq_one (p : Path r n ℓ) {j : ℕ}
    (hj : j + 1 ≤ n) (h : p.vertex (j + 1) = 1) : p.vertex j = 2 := by
  rw [p.vertex_eq (by omega : j + 1 < n + 1)] at h
  rw [p.vertex_eq (by omega : j < n + 1)]
  have h1 := p.step (k := j) (by omega)
  have h2 := p.val_ne_zero ⟨j, by omega⟩
  omega

/-- A walk that visits the vertex `1` visits the vertex `2` one step later. -/
theorem _root_.JonesRep.Path.vertex_succ_of_vertex_eq_one (p : Path r n ℓ) {j : ℕ}
    (hj : j + 1 ≤ n) (h : p.vertex j = 1) : p.vertex (j + 1) = 2 := by
  rw [p.vertex_eq (by omega : j < n + 1)] at h
  rw [p.vertex_eq (by omega : j + 1 < n + 1)]
  have h1 := p.step (k := j) (by omega)
  have h2 := p.val_ne_zero ⟨j + 1, by omega⟩
  omega

/-- The nested product `e_{k+3} e_{k+2} e_{k+4} e_{k+3}` of four generators of the generic path
model, at two walks that visit the vertex `1` at the place `k + 4`: the entry vanishes unless
the walks are equal and visit the same vertex `a` at the places `k + 2` and `k + 6`, and then
it is `1 / λ_a`. -/
theorem tl_nested_apply (hδ : δ ≠ 0) (k : ℕ) (hk : k + 6 ≤ n) (p c : Path r n ℓ)
    (hp : p.vertex (k + 4) = 1) (hc : c.vertex (k + 4) = 1)
    (hw : weight δ (c.vertex (k + 2)) ≠ 0) :
    (tl δ r n ℓ ⟨k + 3, by omega⟩ * tl δ r n ℓ ⟨k + 2, by omega⟩ * tl δ r n ℓ ⟨k + 4, by omega⟩ *
        tl δ r n ℓ ⟨k + 3, by omega⟩) p c =
      if p = c ∧ c.vertex (k + 2) = c.vertex (k + 6) then (weight δ (c.vertex (k + 2)))⁻¹
      else 0 := by
  have hb3 := bigTL_isBlock (δ := δ) (r := r) (n := n) (k + 3) (by omega) ℓ
  have hb2 := bigTL_isBlock (δ := δ) (r := r) (n := n) (k + 2) (by omega) ℓ
  have hb4 := bigTL_isBlock (δ := δ) (r := r) (n := n) (k + 4) (by omega) ℓ
  have e : tl δ r n ℓ ⟨k + 3, by omega⟩ * tl δ r n ℓ ⟨k + 2, by omega⟩ *
      tl δ r n ℓ ⟨k + 4, by omega⟩ * tl δ r n ℓ ⟨k + 3, by omega⟩ =
      restr ℓ (bigTL δ r n (k + 3) (by omega) * bigTL δ r n (k + 2) (by omega) *
        bigTL δ r n (k + 4) (by omega) * bigTL δ r n (k + 3) (by omega)) := by
    rw [tl_eq_restr, tl_eq_restr, tl_eq_restr, restr_mul hb3, restr_mul (hb3.mul hb2),
      restr_mul ((hb3.mul hb2).mul hb4)]
  rw [e]
  change (bigTL δ r n (k + 3) (by omega) * bigTL δ r n (k + 2) (by omega) *
        bigTL δ r n (k + 4) (by omega) * bigTL δ r n (k + 3) (by omega)) p.1 c.1 = _
  rw [bigTL_nested_apply k hk]
  have hp3 := p.vertex_pred_of_vertex_eq_one (j := k + 3) (by omega) hp
  have hp5 := p.vertex_succ_of_vertex_eq_one (j := k + 4) (by omega) hp
  have hc3 := c.vertex_pred_of_vertex_eq_one (j := k + 3) (by omega) hc
  have hc5 := c.vertex_succ_of_vertex_eq_one (j := k + 4) (by omega) hc
  rw [p.vertex_eq (by omega : k + 4 < n + 1)] at hp
  rw [p.vertex_eq (by omega : k + 3 < n + 1)] at hp3
  rw [p.vertex_eq (by omega : k + 4 + 1 < n + 1)] at hp5
  rw [c.vertex_eq (by omega : k + 4 < n + 1)] at hc
  rw [c.vertex_eq (by omega : k + 3 < n + 1)] at hc3
  rw [c.vertex_eq (by omega : k + 4 + 1 < n + 1)] at hc5
  rw [c.vertex_eq (by omega : k + 2 < n + 1)] at hw ⊢
  rw [c.vertex_eq (by omega : k + 6 < n + 1)]
  have hδ2 : weight δ 2 ≠ 0 := by rw [weight_two]; exact hδ
  have ha1 : Adj (c.1 ⟨k + 2, by omega⟩) 2 := by
    have := c.adj_pred (k := k + 2) (by omega)
    rwa [hc3] at this
  have ha2 : Adj 2 (c.1 ⟨k + 2, by omega⟩) := by
    have := c.adj_succ (k := k + 2) (by omega)
    rwa [hc3] at this
  have h12 : Adj 1 2 := ⟨by omega, by omega⟩
  by_cases hP : ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 3 → (j : ℕ) ≠ k + 4 → (j : ℕ) ≠ k + 5 →
      p.1 j = c.1 j
  · have hpc : p = c := by
      refine Subtype.ext (funext fun j => ?_)
      by_cases h3 : (j : ℕ) = k + 3
      · have : j = ⟨k + 3, by omega⟩ := Fin.ext h3
        rw [this]
        exact Fin.ext (hp3.trans hc3.symm)
      · by_cases h4 : (j : ℕ) = k + 4
        · have : j = ⟨k + 4, by omega⟩ := Fin.ext h4
          rw [this]
          exact Fin.ext (hp.trans hc.symm)
        · by_cases h5 : (j : ℕ) = k + 5
          · have : j = ⟨k + 5, by omega⟩ := Fin.ext h5
            rw [this]
            exact Fin.ext (hp5.trans hc5.symm)
          · exact hP j h3 h4 h5
    rw [if_pos hP, hp3, hp, hp5, hc3, hc, hc5]
    unfold kern
    by_cases h6 : (c.1 ⟨k + 2, by omega⟩ : ℕ) = c.1 ⟨k + 6, by omega⟩
    · rw [if_pos ⟨rfl, h12, ha1⟩, if_pos ⟨rfl, ha2, ha2⟩, if_pos ⟨h6, ha2, ha2⟩,
        if_pos ⟨rfl, ha1, h12⟩, if_pos ⟨hpc, h6⟩, weight_one]
      field_simp
    · rw [if_pos ⟨rfl, h12, ha1⟩, if_pos ⟨rfl, ha2, ha2⟩, if_neg (fun hh => h6 hh.1),
        mul_zero, zero_mul, if_neg (fun hh => h6 hh.2)]
  · rw [if_neg hP, if_neg]
    rintro ⟨hpc, -⟩
    exact hP fun j _ _ _ => by rw [hpc]

/-- `e_{k+1} e_k e_{k+1} = e_{k+1}` in the generic path model, at a column whose vertices have
weights that do not vanish. -/
theorem tl_triple_apply' (k : ℕ) (hk : k + 3 ≤ n) (p c : Path r n ℓ)
    (hw : ∀ j, weight δ (c.1 j : ℕ) ≠ 0) :
    (tl δ r n ℓ ⟨k + 1, by omega⟩ * tl δ r n ℓ ⟨k, by omega⟩ * tl δ r n ℓ ⟨k + 1, by omega⟩) p c =
      tl δ r n ℓ ⟨k + 1, by omega⟩ p c := by
  have hb1 := bigTL_isBlock (δ := δ) (r := r) (n := n) (k + 1) (by omega) ℓ
  have hb0 := bigTL_isBlock (δ := δ) (r := r) (n := n) k (by omega) ℓ
  have e : tl δ r n ℓ ⟨k + 1, by omega⟩ * tl δ r n ℓ ⟨k, by omega⟩ *
      tl δ r n ℓ ⟨k + 1, by omega⟩ =
      restr ℓ (bigTL δ r n (k + 1) (by omega) * bigTL δ r n k (by omega) *
        bigTL δ r n (k + 1) (by omega)) := by
    rw [tl_eq_restr, tl_eq_restr, restr_mul hb1, restr_mul (hb1.mul hb0)]
  rw [e, tl_eq_restr]
  exact bigTL_triple_apply' k hk p.1 c.1 c.2 hw

/-- The entries of a generator of the generic path model at two walks that visit the vertex `1`
at the place that the generator changes: `1 / δ` on the diagonal. -/
theorem tl_apply_of_vertex_eq_one (k : ℕ) (hk : k + 2 ≤ n) (p c : Path r n ℓ)
    (hp : p.vertex (k + 1) = 1) (hc : c.vertex (k + 1) = 1) :
    tl δ r n ℓ ⟨k, by omega⟩ p c = if p = c then δ⁻¹ else 0 := by
  have hc0 := c.vertex_pred_of_vertex_eq_one (j := k) (by omega) hc
  have hc2 := c.vertex_succ_of_vertex_eq_one (j := k + 1) (by omega) hc
  unfold tl
  by_cases h : p = c
  · subst h
    rw [if_pos ⟨fun _ _ => rfl, by rw [hc0, hc2]⟩, if_pos rfl, hp, hc0, weight_one, weight_two,
      one_div]
  · rw [if_neg h, if_neg]
    rintro ⟨h1, -⟩
    apply h
    refine Subtype.ext (funext fun j => ?_)
    by_cases hj : (j : ℕ) = k + 1
    · have e : j = ⟨k + 1, by omega⟩ := Fin.ext hj
      rw [p.vertex_eq (by omega : k + 1 < n + 1)] at hp
      rw [c.vertex_eq (by omega : k + 1 < n + 1)] at hc
      rw [e]
      exact Fin.ext (hp.trans hc.symm)
    · exact h1 j hj

/-! ### The gadget of two blocks -/

/-- The projection `P₀` to the walks that visit the vertex `1` at the place `4`, the end of the
first block. -/
noncomputable def bench (r n ℓ : ℕ) : Matrix (Path r n ℓ) (Path r n ℓ) ℂ :=
  Matrix.diagonal fun P => if P.vertex 4 = 1 then 1 else 0

/-- The gadget of two blocks on `n` strands: `P₀ p₃ p₂ p₄ p₃` for the equality (`o = false`) and
`P₀ p₃ p₂ q₄ p₃` for the disjunction (`o = true`), where `p_i = e_i / δ`, `q_i = 1 - p_i` and
`P₀` is the projection to the walks with the vertex `1` at the place `4`. -/
noncomputable def gadget (δ : ℂ) (r n ℓ : ℕ) (o : Bool) : Matrix (Path r n ℓ) (Path r n ℓ) ℂ :=
  bench r n ℓ * proj δ r n ℓ 3 * proj δ r n ℓ 2 *
    (if o then 1 - proj δ r n ℓ 4 else proj δ r n ℓ 4) * proj δ r n ℓ 3

/-- The column of the equality gadget at a walk that visits the vertex `1` at the place `4`: the
gadget multiplies the walk by `1 / (δ⁴ λ_a)` if it visits the same vertex `a` at the places `2`
and `6`, and kills it otherwise. -/
theorem gadget_false_apply {δ : ℂ} (hδ : δ ≠ 0) (hn : 6 ≤ n) (q c : Path r n ℓ)
    (hc : c.vertex 4 = 1) (hw : weight δ (c.vertex 2) ≠ 0) :
    gadget δ r n ℓ false q c =
      if q = c ∧ c.vertex 2 = c.vertex 6 then (δ ^ 4)⁻¹ * (weight δ (c.vertex 2))⁻¹ else 0 := by
  have e : gadget δ r n ℓ false =
      (δ ^ 4)⁻¹ • (bench r n ℓ * (tl δ r n ℓ ⟨0 + 3, by omega⟩ * tl δ r n ℓ ⟨0 + 2, by omega⟩ *
        tl δ r n ℓ ⟨0 + 4, by omega⟩ * tl δ r n ℓ ⟨0 + 3, by omega⟩)) := by
    unfold gadget
    rw [if_neg Bool.false_ne_true, proj_of_lt δ r n ℓ (by omega : 3 < n - 1),
      proj_of_lt δ r n ℓ (by omega : 2 < n - 1), proj_of_lt δ r n ℓ (by omega : 4 < n - 1)]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1
    field_simp
  rw [e, Matrix.smul_apply, bench, Matrix.diagonal_mul, smul_eq_mul]
  by_cases hq : q.vertex 4 = 1
  · rw [if_pos hq, one_mul, tl_nested_apply hδ 0 (by omega) q c hq hc hw]
    by_cases h : q = c ∧ c.vertex 2 = c.vertex 6
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, mul_zero]
  · rw [if_neg hq, zero_mul, mul_zero, if_neg]
    rintro ⟨rfl, -⟩
    exact hq hc

/-- The column of the disjunction gadget at a walk that visits the vertex `1` at the place `4`
and whose vertices have weights that do not vanish: the gadget multiplies the walk by
`(1 - 1 / λ_a) / δ⁴` if it visits the same vertex `a` at the places `2` and `6`, and by `1 / δ⁴`
otherwise. -/
theorem gadget_true_apply {δ : ℂ} (hδ : δ ≠ 0) (hn : 6 ≤ n) (q c : Path r n ℓ)
    (hc : c.vertex 4 = 1) (hw : ∀ j, weight δ (c.1 j : ℕ) ≠ 0) :
    gadget δ r n ℓ true q c =
      if q = c then
        (δ ^ 4)⁻¹ * (1 - if c.vertex 2 = c.vertex 6 then (weight δ (c.vertex 2))⁻¹ else 0)
      else 0 := by
  have e1 : gadget δ r n ℓ true =
      bench r n ℓ * proj δ r n ℓ 3 * proj δ r n ℓ 2 * proj δ r n ℓ 3 - gadget δ r n ℓ false := by
    unfold gadget
    rw [if_pos rfl, if_neg Bool.false_ne_true, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  have e2 : bench r n ℓ * proj δ r n ℓ 3 * proj δ r n ℓ 2 * proj δ r n ℓ 3 =
      (δ ^ 3)⁻¹ • (bench r n ℓ * (tl δ r n ℓ ⟨2 + 1, by omega⟩ * tl δ r n ℓ ⟨2, by omega⟩ *
        tl δ r n ℓ ⟨2 + 1, by omega⟩)) := by
    rw [proj_of_lt δ r n ℓ (by omega : 3 < n - 1), proj_of_lt δ r n ℓ (by omega : 2 < n - 1)]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1
    field_simp
  have hwc : weight δ (c.vertex 2) ≠ 0 := by
    rw [c.vertex_eq (by omega : 2 < n + 1)]
    exact hw _
  rw [e1, e2, Matrix.sub_apply, gadget_false_apply hδ hn q c hc hwc, Matrix.smul_apply, bench,
    Matrix.diagonal_mul, smul_eq_mul, tl_triple_apply' 2 (by omega) q c hw]
  by_cases hq : q.vertex 4 = 1
  · rw [if_pos hq, one_mul, tl_apply_of_vertex_eq_one 3 (by omega) q c hq hc]
    by_cases hqc : q = c
    · rw [if_pos hqc, if_pos hqc]
      by_cases h6 : c.vertex 2 = c.vertex 6
      · rw [if_pos ⟨hqc, h6⟩, if_pos h6]
        field_simp
      · rw [if_neg (fun h => h6 h.2), if_neg h6, sub_zero, sub_zero, mul_one, ← mul_inv,
          ← pow_succ]
    · rw [if_neg hqc, if_neg hqc, if_neg (fun h => hqc h.1), mul_zero, sub_zero]
  · have hqc : q ≠ c := by
      rintro rfl
      exact hq hc
    rw [if_neg hq, zero_mul, mul_zero, if_neg (fun h => hqc h.1), if_neg hqc, sub_zero]

/-- The vertices of the code walk of two blocks at the places `2`, `4` and `6`. -/
theorem vertex_codeWalk_two_blocks (hr : 4 ≤ r) (β : Fin 2 → Bool) :
    (codeWalk hr β).vertex 2 = (if β 0 then 3 else 1) ∧ (codeWalk hr β).vertex 4 = 1 ∧
      (codeWalk hr β).vertex 6 = (if β 1 then 3 else 1) := by
  refine ⟨?_, vertex_codeWalk_four_mul hr β (i := 1) (by omega), ?_⟩
  · rw [vertex_codeWalk hr β (by omega)]
    exact codeVertex_four_mul_add_two β 0
  · rw [vertex_codeWalk hr β (by omega)]
    exact codeVertex_four_mul_add_two β 1

/-- **The gadget of two blocks on the code.** The column of the gadget at the code walk of two
bits `a`, `b` is that walk times the weight of the two bits: `JonesDichotomy.gE δ a b` for the
equality, that is `1 / δ⁴`, `0`, `0`, `1 / (δ⁴ (δ² - 1))` at the pairs `00`, `01`, `10`, `11`,
and `JonesDichotomy.gO δ a b` for the disjunction, that is `0`, `1 / δ⁴`, `1 / δ⁴`,
`(1 - 1 / (δ² - 1)) / δ⁴`. In particular the gadget sends no code walk outside the code. -/
theorem gadget_apply_codeWalk (δ : ℂ) {r : ℕ} (hr : 8 < r)
    (hw : ∀ j, 0 < j → j < r → weight δ j ≠ 0) (o : Bool) (q : Path r (4 * 2) 1)
    (β : Fin 2 → Bool) :
    gadget δ r (4 * 2) 1 o q (codeWalk (by omega) β) =
      if q = codeWalk (by omega) β then (if o then gO δ (β 0) (β 1) else gE δ (β 0) (β 1))
      else 0 := by
  have hδ : δ ≠ 0 := by
    have h := hw 2 (by omega) (by omega)
    rwa [weight_two] at h
  have hΔ : δ ^ 2 - 1 ≠ 0 := by
    have h := hw 3 (by omega) (by omega)
    rwa [weight_three] at h
  obtain ⟨v2, v4, v6⟩ := vertex_codeWalk_two_blocks (by omega : 4 ≤ r) β
  have hwc := weight_isPath_ne_zero hw (codeWalk (by omega : 4 ≤ r) β).2
  cases o
  · have hw2 : weight δ ((codeWalk (by omega : 4 ≤ r) β).vertex 2) ≠ 0 := by
      rw [(codeWalk (by omega : 4 ≤ r) β).vertex_eq (by omega : 2 < 4 * 2 + 1)]
      exact hwc _
    rw [gadget_false_apply hδ (by omega) q _ v4 hw2, v2, v6, if_neg Bool.false_ne_true]
    unfold gE
    by_cases hq : q = codeWalk (by omega : 4 ≤ r) β
    · rw [if_pos hq]
      cases β 0 <;> cases β 1 <;> simp [hq, weight_one, weight_three, div_eq_mul_inv, mul_comm]
    · rw [if_neg hq, if_neg (fun h => hq h.1)]
  · rw [gadget_true_apply hδ (by omega) q _ v4 hwc, v2, v6, if_pos rfl]
    unfold gO
    by_cases hq : q = codeWalk (by omega : 4 ≤ r) β
    · rw [if_pos hq, if_pos hq]
      cases β 0 <;> cases β 1 <;> simp [weight_one, weight_three, div_eq_mul_inv, mul_comm]
    · rw [if_neg hq, if_neg hq]

end JonesRep.Generic
