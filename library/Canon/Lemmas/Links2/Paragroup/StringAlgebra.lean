import Canon.Published2.Paragroup.StringTrace

/-!
# Computing in string algebras

The strings multiply as matrix units, the inclusions of the levels are injective, and every vertex
of a finite graph with a Perron–Frobenius pair is the start of a string algebra.

## Main results

* `Published2.Paragroup.StringGraph.ofPerronFrobenius`: the strings from a vertex of a finite graph.
* `Published2.Paragroup.StringGraph.string_mul_string`, `star_string`, `incl_string`.
* `Published2.Paragroup.StringGraph.injective_incl`, `injective_ofLevel`.
-/

open Matrix

namespace Published2.Paragroup

/-- The edges at a vertex, when all its neighbours lie in a finite set. -/
def edgeToEquiv {V : Type} (G : BipartiteMultigraph V) (w : V) (s : Finset V)
    (h : ∀ v, G.adj v w ≠ 0 → v ∈ s) : EdgeTo G w ≃ Σ v : s, Fin (G.adj v w) where
  toFun e := ⟨⟨e.source, h _ e.index.pos.ne'⟩, e.index⟩
  invFun e := ⟨e.1, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- There are finitely many edges at a vertex whose neighbours lie in a finite set. -/
theorem finite_edgeTo {V : Type} (G : BipartiteMultigraph V) (w : V) (s : Finset V)
    (h : ∀ v, G.adj v w ≠ 0 → v ∈ s) : Finite (EdgeTo G w) :=
  .of_equiv _ (edgeToEquiv G w s h).symm

/-- The sum over the edges at a vertex is the sum over its neighbours, with multiplicity. -/
theorem finsum_edgeTo {V : Type} (G : BipartiteMultigraph V) (lam : V → ℝ) (w : V) (s : Finset V)
    (h : ∀ v, G.adj v w ≠ 0 → v ∈ s) :
    ∑ᶠ e : EdgeTo G w, lam e.source = ∑ v ∈ s, (G.adj w v : ℝ) * lam v := by
  rw [← finsum_comp_equiv (edgeToEquiv G w s h).symm, finsum_eq_sum_of_fintype, Fintype.sum_sigma,
    ← Finset.sum_coe_sort s]
  simp [edgeToEquiv, G.adj_comm w]

namespace StringGraph

/-- The graph whose strings start at the vertex `s` of a finite graph with a Perron–Frobenius
pair. -/
def ofPerronFrobenius {V : Type} [Fintype V] (G : BipartiteMultigraph V) {δ : ℝ} {lam : V → ℝ}
    (h : G.IsPerronFrobenius δ lam) (s : V) : StringGraph V where
  graph := G
  Start v := PLift (v = s)
  finite_start := inferInstance
  nonempty_start := ⟨s, ⟨rfl⟩⟩
  finite_edge w := finite_edgeTo G w Finset.univ fun v _ => Finset.mem_univ v
  weight := lam
  weight_pos := h.2.1
  eigenvalue := δ
  eigenvalue_pos := h.1
  sum_weight w := (finsum_edgeTo G lam w Finset.univ fun v _ => Finset.mem_univ v).trans (h.2.2 w)

variable {V : Type} {Γ : StringGraph V}

theorem string_apply_self {n : ℕ} {v : V} (p q : Γ.Path n v) :
    string p q v = Matrix.single p q 1 := by
  classical
  exact Pi.single_eq_same _ _

theorem string_apply_ne {n : ℕ} {v w : V} (h : w ≠ v) (p q : Γ.Path n v) : string p q w = 0 := by
  classical
  exact Pi.single_eq_of_ne h _

/-- The product of two strings with the same end. -/
theorem string_mul_string {n : ℕ} {v : V} (p q p' q' : Γ.Path n v) :
    string p q * string p' q' = if q = p' then string p q' else 0 := by
  ext w : 1
  obtain rfl | h := eq_or_ne w v
  · rw [Pi.mul_apply, string_apply_self, string_apply_self]
    split_ifs with hq
    · rw [hq, Matrix.single_mul_single_same, mul_one, string_apply_self]
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ hq, Pi.zero_apply]
  · rw [Pi.mul_apply, string_apply_ne h, zero_mul]
    split_ifs
    · rw [string_apply_ne h]
    · rfl

/-- The product of two strings with different ends. -/
theorem string_mul_string_of_ne {n : ℕ} {v w : V} (h : v ≠ w) (p q : Γ.Path n v)
    (p' q' : Γ.Path n w) : string p q * string p' q' = 0 := by
  ext u : 1
  obtain rfl | hu := eq_or_ne u v
  · rw [Pi.mul_apply, string_apply_ne h, mul_zero, Pi.zero_apply]
  · rw [Pi.mul_apply, string_apply_ne hu, zero_mul, Pi.zero_apply]

theorem star_string {n : ℕ} {v : V} (p q : Γ.Path n v) : star (string p q) = string q p := by
  ext w : 1
  obtain rfl | h := eq_or_ne w v
  · rw [Pi.star_apply, string_apply_self, string_apply_self, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_single, star_one]
  · rw [Pi.star_apply, string_apply_ne h, string_apply_ne h, star_zero]

open Classical in
/-- The entries of a string. -/
theorem string_apply {n : ℕ} {v w : V} (p q : Γ.Path n v) (x y : Γ.Path n w) :
    string p q w x y = if (⟨v, p⟩ : Σ v, Γ.Path n v) = ⟨w, x⟩ ∧ (⟨v, q⟩ : Σ v, Γ.Path n v) = ⟨w, y⟩
      then 1 else 0 := by
  obtain rfl | h := eq_or_ne w v
  · rw [string_apply_self, Matrix.single_apply]
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
  · rw [string_apply_ne h, if_neg fun e => h (congrArg Sigma.fst e.1).symm, Matrix.zero_apply]

theorem incl_apply_of_ne {n : ℕ} (x : Γ.Level n) {w : V} {e f : EdgeTo Γ.graph w} (h : e ≠ f)
    (p : Γ.Path n e.source) (q : Γ.Path n f.source) : Γ.incl n x w (.snoc e p) (.snoc f q) = 0 :=
  blockDiagonal'_apply_ne (fun e : EdgeTo Γ.graph w => x e.source) p q h

/-- A string is the sum of its prolongations by one edge. -/
theorem incl_string {n : ℕ} {v : V} (p q : Γ.Path n v) :
    Γ.incl n (string p q) =
      ∑ e : EdgeTo Γ.graph v, string (.snoc e.rev p : Γ.Path (n + 1) _) (.snoc e.rev q) := by
  classical
  ext w x y
  rw [Finset.sum_apply, Matrix.sum_apply]
  by_cases h : ∃ e : EdgeTo Γ.graph v,
      (⟨e.source, .snoc e.rev p⟩ : Σ w, Γ.Path (n + 1) w) = ⟨w, x⟩ ∧
        (⟨e.source, .snoc e.rev q⟩ : Σ w, Γ.Path (n + 1) w) = ⟨w, y⟩
  · obtain ⟨e, h1, h2⟩ := h
    cases h1
    cases h2
    rw [Finset.sum_eq_single e, string_apply_self, Matrix.single_apply_same]
    · exact (Γ.incl_apply n _ e.rev p q).trans
        ((congrFun₂ (string_apply_self p q) p q).trans (Matrix.single_apply_same _ _ _))
    · intro f _ hf
      rw [string_apply, if_neg fun h => hf ?_]
      have := (Γ.pathEdgeEquiv n).injective.eq_iff.2 h.1
      exact eq_of_heq (Sigma.mk.inj this).2
    · exact fun h => absurd (Finset.mem_univ e) h
  · rw [Finset.sum_eq_zero fun e _ => by rw [string_apply, if_neg fun h' => h ⟨e, h'⟩]]
    cases x with | snoc f x
    cases y with | snoc g y
    obtain rfl | hfg := eq_or_ne f g
    · rw [Γ.incl_apply, string_apply, if_neg]
      rintro ⟨h1, h2⟩
      obtain ⟨u, i⟩ := f
      cases h1
      cases h2
      exact h ⟨⟨w, i.cast (Γ.graph.adj_comm _ _)⟩, rfl, rfl⟩
    · exact incl_apply_of_ne _ hfg _ _

/-- Every vertex has an edge. -/
theorem nonempty_edgeTo (Γ : StringGraph V) (v : V) : Nonempty (EdgeTo Γ.graph v) := by
  by_contra h
  have := not_nonempty_iff.1 h
  have h0 := Γ.sum_weight v
  rw [finsum_of_isEmpty] at h0
  exact (mul_pos Γ.eigenvalue_pos (Γ.weight_pos v)).ne h0

/-- The inclusion of a level in the next one is injective. -/
theorem injective_incl (Γ : StringGraph V) (n : ℕ) : Function.Injective (Γ.incl n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  ext v p q
  obtain ⟨e⟩ := Γ.nonempty_edgeTo v
  exact (Γ.incl_apply n x e.rev p q).symm.trans (congrFun₂ (congrFun hx e.source) _ _)

theorem injective_inclOfLE (Γ : StringGraph V) {m n : ℕ} (h : m ≤ n) :
    Function.Injective (Γ.inclOfLE h) := by
  induction h with
  | refl => rw [Γ.inclOfLE_self]; exact Function.injective_id
  | step h ih =>
    rw [Γ.inclOfLE_succ h]
    exact (Γ.injective_incl _).comp ih

/-- Every level is a subalgebra of the string algebra. -/
theorem injective_ofLevel (Γ : StringGraph V) (n : ℕ) : Function.Injective (Γ.ofLevel n) :=
  DirectLimit.mk_injective _ (fun _ _ h => Γ.injective_inclOfLE h) n

theorem ofLevel_incl (Γ : StringGraph V) (n : ℕ) (x : Γ.Level n) :
    Γ.ofLevel (n + 1) (Γ.incl n x) = Γ.ofLevel n x := by
  have h : Γ.incl n x = Γ.inclOfLE n.le_succ x := by
    rw [Γ.inclOfLE_succ le_rfl, Γ.inclOfLE_self]; rfl
  rw [h]
  exact DirectLimit.Algebra.of_f ..

/-- Every element of the string algebra lies in a level. -/
theorem exists_ofLevel (Γ : StringGraph V) (x : Γ.Alg) : ∃ n y, Γ.ofLevel n y = x := by
  induction x using DirectLimit.induction with | _ n y
  exact ⟨n, y, rfl⟩

/-- The number of paths to a vertex of a finite graph. -/
theorem card_path_succ (Γ : StringGraph V) [Fintype V] (n : ℕ) (w : V) :
    Fintype.card (Γ.Path (n + 1) w) = ∑ v, Γ.graph.adj w v * Fintype.card (Γ.Path n v) := by
  let f : Γ.Path (n + 1) w ≃ Σ v, Fin (Γ.graph.adj v w) × Γ.Path n v :=
    { toFun := fun | .snoc e p => ⟨e.source, e.index, p⟩
      invFun := fun q => .snoc ⟨q.1, q.2.1⟩ q.2.2
      left_inv := fun | .snoc _ _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr f, Fintype.card_sigma]
  simp [Γ.graph.adj_comm w]

theorem card_path_zero (Γ : StringGraph V) (v : V) :
    Fintype.card (Γ.Path 0 v) = Nat.card (Γ.Start v) := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr ⟨fun | .start s => s, .start, fun | .start _ => rfl, fun _ => rfl⟩

/-- The strings of length `n` span their level. -/
theorem sum_smul_string [Fintype V] {n : ℕ} (x : Γ.Level n) :
    ∑ v, ∑ p : Γ.Path n v, ∑ q : Γ.Path n v, x v p q • string p q = x := by
  ext w : 1
  rw [Finset.sum_apply, Finset.sum_eq_single w]
  · simp only [Finset.sum_apply, Pi.smul_apply, string_apply_self, Matrix.smul_single, smul_eq_mul,
      mul_one]
    exact (Matrix.matrix_eq_sum_single (x w)).symm
  · intro v _ hv
    simp [string_apply_ne hv.symm]
  · exact fun h => absurd (Finset.mem_univ w) h

theorem string_self_ne_zero {n : ℕ} {v : V} (p : Γ.Path n v) : string p p ≠ 0 := fun h => by
  have := congrFun₂ (congrFun h v) p p
  rw [string_apply_self, Matrix.single_apply_same] at this
  exact one_ne_zero this

instance (Γ : StringGraph V) : Nontrivial Γ.Alg := by
  obtain ⟨v, s⟩ := Γ.nonempty_start
  exact ⟨Γ.ofLevel 0 (string (.start s) (.start s)), 0, fun h => string_self_ne_zero (.start s)
    (Γ.injective_ofLevel 0 (h.trans (map_zero _).symm))⟩

theorem star_startProj (Γ : StringGraph V) (n : ℕ) (v : V) :
    star (Γ.startProj n v) = Γ.startProj n v := by
  classical
  ext w : 1
  rw [Pi.star_apply, startProj, star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1
  ext p
  simp [apply_ite]

open Classical in
theorem startProj_mul_string {n : ℕ} (u : V) {v : V} (p q : Γ.Path n v) :
    Γ.startProj n u * string p q = if p.entry = u then string p q else 0 := by
  ext w : 1
  obtain rfl | h := eq_or_ne w v
  · rw [Pi.mul_apply, string_apply_self, startProj]
    ext a b
    rw [diagonal_mul]
    split_ifs with hp <;> by_cases ha : p = a <;> simp_all [string_apply_self, Matrix.single_apply]
  · rw [Pi.mul_apply, string_apply_ne h, mul_zero]
    split_ifs
    · rw [string_apply_ne h]
    · rfl

theorem incl_startProj (Γ : StringGraph V) (n : ℕ) (v : V) :
    Γ.incl n (Γ.startProj n v) = Γ.startProj (n + 1) v := by
  classical
  ext w x y
  cases x with | snoc e p
  cases y with | snoc f q
  obtain rfl | h := eq_or_ne e f
  · rw [Γ.incl_apply, startProj, startProj, diagonal_apply, diagonal_apply]
    simp only [Path.entry, Path.snoc.injEq, heq_eq_eq, true_and]
    congr
  · rw [incl_apply_of_ne _ h, startProj, diagonal_apply_ne]
    exact fun h' => h (Path.snoc.inj h').1

end StringGraph

end Published2.Paragroup
