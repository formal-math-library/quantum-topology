import Canon.Lemmas.JacobiDiagram.SoThree

/-!
# Markings of the components of a Jacobi diagram

A marking of a Jacobi diagram is a choice of a union of components of its dashed graph, given
as a function on the half-edges that is `false` outside the diagram and takes the same value on
the two halves of an edge and on the three half-edges of a trivalent vertex. A diagram with `c`
components has `2 ^ c` markings: the empty diagram has one, a connected diagram has two.

The number of markings is the same for isomorphic diagrams, for the two diagrams of an
antisymmetry relation and for the three diagrams of an IHX relation, and it is multiplicative
for disjoint unions. Hence the `so(3)` weight times the number of markings times the power of
a variable given by the degree is an algebra map from `JacobiAlgebra R L` to the polynomials
(the weight system of `so(3) ⊕ so(3)`, each component being coloured in one summand). Together
with the graded `so(3)` weight system it tells the connected diagrams from the products: on a
connected diagram it is twice the `so(3)` weight system.
-/

noncomputable section

open JacobiDiagram (HalfEdge)

namespace JacobiDiagram

variable {X : TangleSkeleton} {Y : Type*}

/-- The function `f` marks a union of components of the dashed graph of `D`: it is `false`
outside the diagram and takes the same value on the two halves of an edge and on the three
half-edges of a trivalent vertex. -/
def IsMarking (D : JacobiDiagram X Y) (f : HalfEdge X Y → Bool) : Prop :=
  (∀ e, e ∉ D.ends → f e = false) ∧ (∀ e, f (D.pair e) = f e) ∧
    ∀ v k k', f (.inner v k) = f (.inner v k')

/-- A diagram has finitely many markings: a marking is given by its values on the half-edges
in use. -/
instance finite_isMarking (D : JacobiDiagram X Y) : Finite {f // D.IsMarking f} := by
  classical
  refine Finite.of_injective (fun f (e : D.ends) => f.1 e.1) fun f g h =>
    Subtype.ext (funext fun e => ?_)
  by_cases he : e ∈ D.ends
  · exact congrFun h ⟨e, he⟩
  · rw [f.2.1 e he, g.2.1 e he]

/-- The number of markings of a diagram: the number of unions of components of its dashed
graph. -/
def markingCount (D : JacobiDiagram X Y) : ℕ :=
  Nat.card {f // D.IsMarking f}

/-- A renaming of the half-edges that keeps the half-edges of each vertex in one component
carries the markings of the renamed diagram to markings of the diagram, injectively. -/
theorem IsRelabel.markingCount_le {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D')
    (hσ : ∀ f, D'.IsMarking f → ∀ v k k', f (σ (.inner v k)) = f (σ (.inner v k'))) :
    D'.markingCount ≤ D.markingCount := by
  refine Nat.card_le_card_of_injective
    (fun f : {f // D'.IsMarking f} => (⟨fun e => f.1 (σ e),
      fun e he => f.2.1 _ fun h' => he ((h.mem_ends_iff e).1 h'),
      fun e => by
        change f.1 (σ (D.pair e)) = f.1 (σ e)
        rw [← h e]
        exact f.2.2.1 _, hσ f.1 f.2⟩ : {f // D.IsMarking f}))
    fun f g hfg => Subtype.ext (funext fun e => ?_)
  have h1 := congrFun (congrArg Subtype.val hfg) (σ.symm e)
  simpa using h1

/-- Isomorphic diagrams have the same number of markings. -/
theorem IsIso.markingCount_eq {D D' : JacobiDiagram X Y} (h : IsIso D D') :
    D'.markingCount = D.markingCount := by
  have key : ∀ {D D' : JacobiDiagram X Y}, IsIso D D' → D'.markingCount ≤ D.markingCount := by
    rintro D D' ⟨σ, hσ, hv, -⟩
    refine hσ.markingCount_le fun f hf v k k' => ?_
    obtain ⟨w, r, hw⟩ := hv v
    rw [hw, hw]
    exact hf.2.2 w _ _
  exact le_antisymm (key h) (key (isIso_equivalence.symm h))

/-- A relabelling by the transposition of two half-edges of a vertex keeps the number of
markings. -/
theorem markingCount_eq_of_isRelabel_swap {D D' : JacobiDiagram X Y}
    {σ : Equiv.Perm (HalfEdge X Y)} {v : ℕ} (hσ : IsRelabel σ D D')
    (σ1 : σ (.inner v 1) = .inner v 2) (σ2 : σ (.inner v 2) = .inner v 1)
    (σfix : ∀ e, e ≠ .inner v 1 → e ≠ .inner v 2 → σ e = e) :
    D'.markingCount = D.markingCount := by
  have hvert : ∀ w k, ∃ k', σ (.inner w k) = .inner w k' := by
    intro w k
    by_cases e1 : (HalfEdge.inner w k : HalfEdge X Y) = .inner v 1
    · exact ⟨2, by rw [e1, σ1, (HalfEdge.inner.inj e1).1]⟩
    by_cases e2 : (HalfEdge.inner w k : HalfEdge X Y) = .inner v 2
    · exact ⟨1, by rw [e2, σ2, (HalfEdge.inner.inj e2).1]⟩
    exact ⟨k, σfix _ e1 e2⟩
  have hσσ : ∀ e, σ (σ e) = e := by
    intro e
    by_cases e1 : e = .inner v 1
    · rw [e1, σ1, σ2]
    by_cases e2 : e = .inner v 2
    · rw [e2, σ2, σ1]
    rw [σfix e e1 e2, σfix e e1 e2]
  have hσ' : IsRelabel σ D' D := fun e => by
    have h1 := hσ (σ e)
    rw [hσσ] at h1
    rw [h1, hσσ]
  have hconst : ∀ f : HalfEdge X Y → Bool, (∀ w k k', f (.inner w k) = f (.inner w k')) →
      ∀ w k k', f (σ (.inner w k)) = f (σ (.inner w k')) := by
    intro f hf w k k'
    obtain ⟨a, ha⟩ := hvert w k
    obtain ⟨b, hb⟩ := hvert w k'
    rw [ha, hb]
    exact hf w a b
  exact le_antisymm (hσ.markingCount_le fun f hf => hconst f hf.2.2)
    (hσ'.markingCount_le fun f hf => hconst f hf.2.2)

/-- The two diagrams of the antisymmetry relation have the same number of markings. -/
theorem IsAS.markingCount_eq {D D' : JacobiDiagram X Y} (h : IsAS D D') :
    D'.markingCount = D.markingCount := by
  obtain ⟨v, -, hσ⟩ := h
  exact markingCount_eq_of_isRelabel_swap hσ (swap_spec _ _ _).1 (swap_spec _ _ _).2.1
    (swap_spec _ _ _).2.2

/-- A relabelling by the cyclic permutation of three half-edges at the two ends of an edge
carries markings to markings: the two ends of the edge lie in one component. -/
theorem markingCount_le_of_isRelabel_cycle {D D' : JacobiDiagram X Y}
    {τ : Equiv.Perm (HalfEdge X Y)} {u w : ℕ}
    (h' : D'.pair (.inner u 0) = .inner w 0) (τ1 : τ (.inner u 1) = .inner u 2)
    (τ2 : τ (.inner u 2) = .inner w 1) (τ3 : τ (.inner w 1) = .inner u 1)
    (τfix : ∀ e, e ≠ .inner u 1 → e ≠ .inner u 2 → e ≠ .inner w 1 → τ e = e)
    (hτ : IsRelabel τ D D') : D'.markingCount ≤ D.markingCount := by
  refine hτ.markingCount_le fun f hf => ?_
  have huw' : f (.inner u 0) = f (.inner w 0) := by rw [← h', hf.2.1]
  have hval : ∀ v k, f (τ (.inner v k)) = f (.inner v 0) := by
    intro v k
    by_cases e1 : (HalfEdge.inner v k : HalfEdge X Y) = .inner u 1
    · rw [e1, τ1, (HalfEdge.inner.inj e1).1]
      exact hf.2.2 u 2 0
    by_cases e2 : (HalfEdge.inner v k : HalfEdge X Y) = .inner u 2
    · rw [e2, τ2, (HalfEdge.inner.inj e2).1, huw']
      exact hf.2.2 w 1 0
    by_cases e3 : (HalfEdge.inner v k : HalfEdge X Y) = .inner w 1
    · rw [e3, τ3, (HalfEdge.inner.inj e3).1, ← huw']
      exact hf.2.2 u 1 0
    rw [τfix _ e1 e2 e3]
    exact hf.2.2 v k 0
  intro v k k'
  rw [hval v k, hval v k']

/-- A relabelling, twice, by the cyclic permutation of three half-edges at the two ends of an
edge: the three diagrams have the same number of markings. -/
theorem markingCount_eq_of_isRelabel_cycle {D₁ D₂ D₃ : JacobiDiagram X Y}
    {τ : Equiv.Perm (HalfEdge X Y)} {u w : ℕ}
    (h₁ : D₁.pair (.inner u 0) = .inner w 0) (τ1 : τ (.inner u 1) = .inner u 2)
    (τ2 : τ (.inner u 2) = .inner w 1) (τ3 : τ (.inner w 1) = .inner u 1)
    (τfix : ∀ e, e ≠ .inner u 1 → e ≠ .inner u 2 → e ≠ .inner w 1 → τ e = e)
    (h₁₂ : IsRelabel τ D₁ D₂) (h₂₃ : IsRelabel τ D₂ D₃) :
    D₂.markingCount = D₁.markingCount ∧ D₃.markingCount = D₁.markingCount := by
  have τ0 : ∀ v, τ (.inner v 0) = .inner v 0 := fun v =>
    τfix _ (by simp) (by simp) (by simp)
  have τττ : ∀ e, τ (τ (τ e)) = e := by
    intro e
    by_cases e1 : e = .inner u 1
    · rw [e1, τ1, τ2, τ3]
    by_cases e2 : e = .inner u 2
    · rw [e2, τ2, τ3, τ1]
    by_cases e3 : e = .inner w 1
    · rw [e3, τ3, τ1, τ2]
    rw [τfix e e1 e2 e3, τfix e e1 e2 e3, τfix e e1 e2 e3]
  have h₂ : D₂.pair (.inner u 0) = .inner w 0 := by
    have := h₁₂ (.inner u 0)
    rw [τ0, h₁, τ0] at this
    exact this
  have h₃ : D₃.pair (.inner u 0) = .inner w 0 := by
    have := h₂₃ (.inner u 0)
    rw [τ0, h₂, τ0] at this
    exact this
  have h₃₁ : IsRelabel τ D₃ D₁ := fun e => by
    have a := h₁₂ (τ e)
    have b := h₂₃ (τ (τ e))
    rw [τττ] at b
    rw [b, a, τττ]
  have le₂ := markingCount_le_of_isRelabel_cycle h₂ τ1 τ2 τ3 τfix h₁₂
  have le₃ := markingCount_le_of_isRelabel_cycle h₃ τ1 τ2 τ3 τfix h₂₃
  have le₁ := markingCount_le_of_isRelabel_cycle h₁ τ1 τ2 τ3 τfix h₃₁
  omega

/-- The three diagrams of the IHX relation have the same number of markings. -/
theorem IsIHX.markingCount_eq {D₁ D₂ D₃ : JacobiDiagram X Y} (h : IsIHX D₁ D₂ D₃) :
    D₂.markingCount = D₁.markingCount ∧ D₃.markingCount = D₁.markingCount := by
  obtain ⟨u, w, huw, h₁, h₁₂, h₂₃⟩ := h
  have hwu : w ≠ u := huw.symm
  refine markingCount_eq_of_isRelabel_cycle h₁ ?_ ?_ ?_ ?_ h₁₂ h₂₃
  · rw [Equiv.Perm.mul_apply,
      (swap_spec _ (HalfEdge.inner u 2) (.inner w 1)).2.2 (.inner u 1) (by simp) (by simp [huw]),
      (swap_spec _ (HalfEdge.inner u 1) (.inner u 2)).1]
  · rw [Equiv.Perm.mul_apply, (swap_spec _ (HalfEdge.inner u 2) (.inner w 1)).1,
      (swap_spec _ (HalfEdge.inner u 1) (.inner u 2)).2.2 (.inner w 1) (by simp [hwu])
        (by simp [hwu])]
  · rw [Equiv.Perm.mul_apply, (swap_spec _ (HalfEdge.inner u 2) (.inner w 1)).2.1,
      (swap_spec _ (HalfEdge.inner u 1) (.inner u 2)).2.1]
  · intro e e1 e2 e3
    rw [Equiv.Perm.mul_apply, (swap_spec _ (HalfEdge.inner u 2) (.inner w 1)).2.2 e e2 e3,
      (swap_spec _ (HalfEdge.inner u 1) (.inner u 2)).2.2 e e1 e2]

/-- The number of markings is multiplicative for disjoint unions of diagrams: a union of
components of the union is a union of components of each of the two diagrams. -/
theorem IsDisjUnion.markingCount_eq {D E F : JacobiDiagram X Y} (h : IsDisjUnion D E F) :
    F.markingCount = D.markingCount * E.markingCount := by
  classical
  obtain ⟨hdisj, hF, hFD, hFE⟩ := h
  have hDE : ∀ e, e ∈ E.ends → e ∉ D.ends := fun e he hd =>
    Finset.disjoint_left.1 hdisj hd he
  have hinner : ∀ (G : JacobiDiagram X Y) v k k',
      (HalfEdge.inner v k ∈ G.ends ↔ HalfEdge.inner v k' ∈ G.ends) := fun G v k k' =>
    ⟨G.inner_mem v k k', G.inner_mem v k' k⟩
  rw [markingCount, markingCount, markingCount, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun f => (⟨fun e => if e ∈ D.ends then f.1 e else false, fun e he => if_neg he,
          fun e => ?_, fun v k k' => ?_⟩,
        ⟨fun e => if e ∈ E.ends then f.1 e else false, fun e he => if_neg he,
          fun e => ?_, fun v k k' => ?_⟩)
      invFun := fun gh => ⟨fun e => if e ∈ D.ends then gh.1.1 e else gh.2.1 e,
        fun e he => ?_, fun e => ?_, fun v k k' => ?_⟩
      left_inv := fun f => Subtype.ext (funext fun e => ?_)
      right_inv := fun gh => Prod.ext (Subtype.ext (funext fun e => ?_))
        (Subtype.ext (funext fun e => ?_)) }
  all_goals beta_reduce
  · by_cases hd : e ∈ D.ends
    · rw [if_pos hd, if_pos (D.pair_mem_ends_of_mem hd), ← hFD e hd]
      exact f.2.2.1 e
    · rw [(D.pair_eq_self e).2 hd]
  · by_cases hk : HalfEdge.inner v k ∈ D.ends
    · rw [if_pos hk, if_pos ((hinner D v k k').1 hk)]
      exact f.2.2.2 v k k'
    · rw [if_neg hk, if_neg fun hk' => hk ((hinner D v k k').2 hk')]
  · by_cases he : e ∈ E.ends
    · rw [if_pos he, if_pos (E.pair_mem_ends_of_mem he), ← hFE e he]
      exact f.2.2.1 e
    · rw [(E.pair_eq_self e).2 he]
  · by_cases hk : HalfEdge.inner v k ∈ E.ends
    · rw [if_pos hk, if_pos ((hinner E v k k').1 hk)]
      exact f.2.2.2 v k k'
    · rw [if_neg hk, if_neg fun hk' => hk ((hinner E v k k').2 hk')]
  · have hd : e ∉ D.ends := fun hd => he ((hF e).2 (Or.inl hd))
    rw [if_neg hd]
    exact gh.2.2.1 e fun he' => he ((hF e).2 (Or.inr he'))
  · by_cases hd : e ∈ D.ends
    · rw [hFD e hd, if_pos hd, if_pos (D.pair_mem_ends_of_mem hd)]
      exact gh.1.2.2.1 e
    · by_cases he : e ∈ E.ends
      · rw [hFE e he, if_neg hd, if_neg (hDE _ (E.pair_mem_ends_of_mem he))]
        exact gh.2.2.2.1 e
      · rw [(F.pair_eq_self e).2 fun hf => ((hF e).1 hf).elim hd he]
  · by_cases hk : HalfEdge.inner v k ∈ D.ends
    · rw [if_pos hk, if_pos ((hinner D v k k').1 hk)]
      exact gh.1.2.2.2 v k k'
    · rw [if_neg hk, if_neg fun hk' => hk ((hinner D v k k').2 hk')]
      exact gh.2.2.2.2 v k k'
  · by_cases hd : e ∈ D.ends
    · simp only [if_pos hd]
    · by_cases he : e ∈ E.ends
      · simp only [if_neg hd, if_pos he]
      · simp only [if_neg hd, if_neg he]
        exact (f.2.1 e fun hf => ((hF e).1 hf).elim hd he).symm
  · by_cases hd : e ∈ D.ends
    · simp only [if_pos hd]
    · simp only [if_neg hd]
      exact (gh.1.2.1 e hd).symm
  · by_cases he : e ∈ E.ends
    · simp only [if_pos he, if_neg (hDE e he)]
    · simp only [if_neg he]
      exact (gh.2.2.1 e he).symm

/-- A diagram without half-edges has one marking. -/
theorem markingCount_of_ends_eq_empty {D : JacobiDiagram X Y} (h : D.ends = ∅) :
    D.markingCount = 1 := by
  have hfalse : ∀ f : {f // D.IsMarking f}, f.1 = fun _ => false := fun f =>
    funext fun e => f.2.1 e (by rw [h]; exact Finset.notMem_empty e)
  rw [markingCount, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun f g => Subtype.ext ((hfalse f).trans (hfalse g).symm)⟩,
    ⟨⟨fun _ => false, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩⟩⟩

/-- A marking is constant along the edges and through the vertices. -/
theorem IsMarking.eq_of_reflTransGen {D : JacobiDiagram X Y} {f : HalfEdge X Y → Bool}
    (hf : D.IsMarking f) {e e' : HalfEdge X Y}
    (h : Relation.ReflTransGen
      (fun a b => b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k') e e') :
    f e' = f e := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    rcases hbc with rfl | ⟨v, k, k', rfl, rfl⟩
    · rw [hf.2.1, ih]
    · rw [hf.2.2 v k' k, ih]

/-- A connected diagram has two markings: nothing and everything. -/
theorem markingCount_of_connected {D : JacobiDiagram X Y}
    (hD : D.ends.Nonempty ∧ ∀ e ∈ D.ends, ∀ e' ∈ D.ends, Relation.ReflTransGen
      (fun a b => b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k') e e') :
    D.markingCount = 2 := by
  classical
  obtain ⟨⟨e₀, he₀⟩, hconn⟩ := hD
  have hpair : ∀ e, D.pair e ∈ D.ends ↔ e ∈ D.ends := fun e =>
    ⟨fun h => by simpa [D.pair_pair] using D.pair_mem_ends_of_mem h, D.pair_mem_ends_of_mem⟩
  rw [markingCount, ← Fintype.card_bool, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun f => f.1 e₀
      invFun := fun b => ⟨fun e => if e ∈ D.ends then b else false, fun e he => if_neg he,
        fun e => by simp only [hpair], fun v k k' => by
          beta_reduce
          by_cases hk : HalfEdge.inner v k ∈ D.ends
          · rw [if_pos hk, if_pos (D.inner_mem v k k' hk)]
          · rw [if_neg hk, if_neg fun hk' => hk (D.inner_mem v k' k hk')]⟩
      left_inv := fun f => Subtype.ext (funext fun e => ?_)
      right_inv := fun b => if_pos he₀ }
  by_cases he : e ∈ D.ends
  · simp only [if_pos he]
    exact (f.2.eq_of_reflTransGen (hconn e₀ he₀ e he)).symm
  · simp only [if_neg he]
    exact (f.2.1 e he).symm

/-- A diagram with a half-edge has at least two markings: nothing and everything. -/
theorem two_le_markingCount {D : JacobiDiagram X Y} (h : D.ends.Nonempty) :
    2 ≤ D.markingCount := by
  classical
  obtain ⟨e₀, he₀⟩ := h
  have hpair : ∀ e, D.pair e ∈ D.ends ↔ e ∈ D.ends := fun e =>
    ⟨fun h => by simpa [D.pair_pair] using D.pair_mem_ends_of_mem h, D.pair_mem_ends_of_mem⟩
  have hne : (⟨fun _ => false, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩ :
      {f // D.IsMarking f}) ≠ ⟨fun e => decide (e ∈ D.ends), fun e he => decide_eq_false he,
        fun e => decide_eq_decide.2 (hpair e), fun v k k' =>
          decide_eq_decide.2 ⟨D.inner_mem v k k', D.inner_mem v k' k⟩⟩ := fun h => by
    have h1 : false = decide (e₀ ∈ D.ends) := congrFun (congrArg Subtype.val h) e₀
    rw [decide_eq_true he₀] at h1
    exact Bool.false_ne_true h1
  exact Finite.one_lt_card_iff_nontrivial.2 ⟨⟨_, _, hne⟩⟩

/-- The disjoint union of two diagrams with a half-edge has at least four markings. -/
theorem IsDisjUnion.four_le_markingCount {D E F : JacobiDiagram X Y} (h : IsDisjUnion D E F)
    (hD : D.ends.Nonempty) (hE : E.ends.Nonempty) : 4 ≤ F.markingCount := by
  rw [h.markingCount_eq]
  exact Nat.mul_le_mul (two_le_markingCount hD) (two_le_markingCount hE)

end JacobiDiagram

namespace JacobiAlgebra

open JacobiDiagram Polynomial

variable (R : Type*) [CommRing R] (L : Type*)

/-- The graded marked `so(3)` weight of a diagram without skeleton: its `so(3)` weight times
its number of markings times the power of the variable given by its degree. -/
def markedSoThreePolynomial (D : JacobiDiagram (.twist 0) L) : R[X] :=
  C ((D.soThreeWeight : R) * (D.markingCount : R)) * X ^ D.degree

variable {R L} in
/-- The graded marked `so(3)` weight kills the relators of the space of Jacobi diagrams. -/
theorem linearCombination_markedSoThreePolynomial {r : JacobiDiagram (.twist 0) L →₀ R}
    (hr : Relator R true r) :
    Finsupp.linearCombination R (markedSoThreePolynomial R L) r = 0 := by
  cases hr with
  | iso h =>
    rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      markedSoThreePolynomial, markedSoThreePolynomial, h.soThreeWeight_eq, h.degree_eq,
      h.markingCount_eq, sub_self]
  | as _ h =>
    rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
      one_smul, markedSoThreePolynomial, markedSoThreePolynomial, h.degree_eq,
      h.markingCount_eq, ← add_mul, ← C_add, ← add_mul, ← Int.cast_add, h.soThreeWeight_add,
      Int.cast_zero, zero_mul, C_0, zero_mul]
  | ihx _ h =>
    rw [map_add, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul, one_smul, markedSoThreePolynomial,
      markedSoThreePolynomial, markedSoThreePolynomial, h.degree_eq.1, h.degree_eq.2,
      h.markingCount_eq.1, h.markingCount_eq.2, ← add_mul, ← add_mul, ← C_add, ← C_add,
      ← add_mul, ← add_mul, ← Int.cast_add, ← Int.cast_add, h.soThreeWeight_add_add,
      Int.cast_zero, zero_mul, C_0, zero_mul]
  | stu h =>
    obtain ⟨h₁, h₂, h₃⟩ := h.soThreeWeight_eq_zero
    simp only [map_add, map_sub, Finsupp.linearCombination_single, markedSoThreePolynomial, h₁,
      h₂, h₃, Int.cast_zero, zero_mul, C_0, smul_zero, sub_zero, add_zero]

/-- The graded marked `so(3)` weight respects the relations of the algebra of Jacobi diagrams:
it is multiplicative for disjoint unions, `1` on the empty diagram, and kills the relators. -/
theorem lift_markedSoThreePolynomial_rel {x y : FreeAlgebra R (JacobiDiagram (.twist 0) L)}
    (h : AlgRel R L x y) :
    FreeAlgebra.lift R (markedSoThreePolynomial R L) x =
      FreeAlgebra.lift R (markedSoThreePolynomial R L) y := by
  cases h with
  | @union D E F hu =>
    rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
      markedSoThreePolynomial, markedSoThreePolynomial, markedSoThreePolynomial,
      hu.soThreeWeight_eq, hu.degree_eq, hu.markingCount_eq, Int.cast_mul, Nat.cast_mul,
      pow_add]
    simp only [C_mul]
    ring
  | @empty D hD =>
    have hdeg : D.degree = 0 := by
      rw [JacobiDiagram.degree, hD, Finset.filter_empty, Finset.filter_empty, Finset.card_empty]
    rw [FreeAlgebra.lift_ι_apply, map_one, markedSoThreePolynomial,
      soThreeWeight_of_ends_eq_empty hD, markingCount_of_ends_eq_empty hD, hdeg, Int.cast_one,
      Nat.cast_one, mul_one, C_1, pow_zero, mul_one]
  | @relator r hr =>
    rw [map_zero, ← AlgHom.toLinearMap_apply, Finsupp.apply_linearCombination]
    refine Eq.trans (congrArg (fun f => Finsupp.linearCombination R f r) (funext fun D => ?_))
      (linearCombination_markedSoThreePolynomial hr)
    simp only [Function.comp_apply, AlgHom.toLinearMap_apply, FreeAlgebra.lift_ι_apply]

/-- The graded marked `so(3)` weight system: the algebra map from the algebra of Jacobi
diagrams to the polynomials sending a diagram to its `so(3)` weight times its number of
markings times the power of the variable given by its degree. -/
def markedSoThreeCharacter : JacobiAlgebra R L →ₐ[R] R[X] :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (markedSoThreePolynomial R L), fun _ _ h =>
      lift_markedSoThreePolynomial_rel R L h⟩

theorem markedSoThreeCharacter_diagram (D : JacobiDiagram (.twist 0) L) :
    markedSoThreeCharacter R L (RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D)) =
      C ((D.soThreeWeight : R) * (D.markingCount : R)) * X ^ D.degree := by
  rw [markedSoThreeCharacter, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
    markedSoThreePolynomial]

/-- The graded marked `so(3)` weight system takes the ideal spanned by the diagrams of degree
at least `n` into the multiples of the `n`-th power of the variable. -/
theorem degreeIdeal_le_comap_markedSoThreeCharacter (n : ℕ) :
    degreeIdeal R L n ≤ (Ideal.span {(X : R[X]) ^ n}).comap (markedSoThreeCharacter R L) := by
  rw [degreeIdeal, Ideal.span_le]
  rintro _ ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, markedSoThreeCharacter_diagram,
    Ideal.mem_span_singleton]
  exact Dvd.dvd.mul_left (pow_dvd_pow X hD) _

variable {R L}

/-- On the span of the classes of the connected diagrams, the diagrams with a half-edge in
which any two half-edges are joined by a path along edges and through vertices, the graded
marked `so(3)` weight system is twice the graded `so(3)` weight system: a connected diagram
has two markings. -/
theorem markedSoThreeCharacter_eq_two_mul {y : JacobiAlgebra R L}
    (hy : y ∈ Submodule.span R
      ((fun D => RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D)) ''
        {D : JacobiDiagram (.twist 0) L | D.ends.Nonempty ∧ ∀ e ∈ D.ends, ∀ e' ∈ D.ends,
          Relation.ReflTransGen
            (fun a b => b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k') e e'})) :
    markedSoThreeCharacter R L y = 2 * soThreeCharacter R L y := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [markedSoThreeCharacter_diagram, soThreeCharacter_diagram, markingCount_of_connected hD,
      Nat.cast_ofNat, C_mul, mul_comm (C _) (C 2), mul_assoc]
    rfl
  | zero => rw [map_zero, map_zero, mul_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, mul_add]
  | smul a x _ hx => rw [map_smul, map_smul, hx, mul_smul_comm]

/-- A diagram whose `so(3)` weight is not zero and whose number of markings is not two, such
as a disjoint union of two diagrams with half-edges, is not, modulo the diagrams of higher
degree, a combination of connected diagrams, over a ring of characteristic zero: on the
connected diagrams the graded marked `so(3)` weight system is twice the graded `so(3)` weight
system. -/
theorem sub_diagram_notMem_degreeIdeal [CharZero R] {F : JacobiDiagram (.twist 0) L}
    (hw : F.soThreeWeight ≠ 0) (hm : F.markingCount ≠ 2) {y : JacobiAlgebra R L}
    (hy : y ∈ Submodule.span R
      ((fun D => RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D)) ''
        {D : JacobiDiagram (.twist 0) L | D.ends.Nonempty ∧ ∀ e ∈ D.ends, ∀ e' ∈ D.ends,
          Relation.ReflTransGen
            (fun a b => b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k') e e'})) :
    y - RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R F) ∉
      degreeIdeal R L (F.degree + 1) := by
  intro hmem
  have h1 := degreeIdeal_le_comap_soThreeCharacter R L _ hmem
  have h2 := degreeIdeal_le_comap_markedSoThreeCharacter R L _ hmem
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, X_pow_dvd_iff] at h1 h2
  have h3 := h1 F.degree (Nat.lt_succ_self _)
  have h4 := h2 F.degree (Nat.lt_succ_self _)
  rw [map_sub, soThreeCharacter_diagram, coeff_sub, coeff_C_mul_X_pow, if_pos rfl,
    sub_eq_zero] at h3
  rw [map_sub, markedSoThreeCharacter_diagram, coeff_sub, coeff_C_mul_X_pow, if_pos rfl,
    sub_eq_zero, markedSoThreeCharacter_eq_two_mul hy, show (2 : R[X]) = C 2 from rfl,
    coeff_C_mul, h3] at h4
  have h5 : ((F.soThreeWeight * ((F.markingCount : ℤ) - 2) : ℤ) : R) = 0 := by
    push_cast
    linear_combination -h4
  rcases mul_eq_zero.1 (Int.cast_eq_zero.1 h5) with h | h
  · exact hw h
  · exact hm (by omega)

/-- The square of a connected diagram whose `so(3)` weight is not zero is not, modulo the
diagrams of degree above its own, a combination of connected diagrams, over a ring of
characteristic zero: on the square the graded marked `so(3)` weight system is four times the
graded `so(3)` weight system, on the connected diagrams twice. -/
theorem sub_mul_self_notMem_degreeIdeal [CharZero R] {D : JacobiDiagram (.twist 0) L}
    (hD : D.ends.Nonempty ∧ ∀ e ∈ D.ends, ∀ e' ∈ D.ends, Relation.ReflTransGen
      (fun a b => b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k') e e')
    (hw : D.soThreeWeight ≠ 0) {y : JacobiAlgebra R L}
    (hy : y ∈ Submodule.span R
      ((fun D => RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D)) ''
        {D : JacobiDiagram (.twist 0) L | D.ends.Nonempty ∧ ∀ e ∈ D.ends, ∀ e' ∈ D.ends,
          Relation.ReflTransGen
            (fun a b => b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k') e e'})) :
    y - RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D) *
      RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D) ∉
        degreeIdeal R L (2 * D.degree + 1) := by
  intro hmem
  have h1 := degreeIdeal_le_comap_soThreeCharacter R L _ hmem
  have h2 := degreeIdeal_le_comap_markedSoThreeCharacter R L _ hmem
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, X_pow_dvd_iff] at h1 h2
  have h3 := h1 (2 * D.degree) (Nat.lt_succ_self _)
  have h4 := h2 (2 * D.degree) (Nat.lt_succ_self _)
  have e1 : C (D.soThreeWeight : R) * X ^ D.degree * (C (D.soThreeWeight : R) * X ^ D.degree) =
      C ((D.soThreeWeight : R) * (D.soThreeWeight : R)) * X ^ (2 * D.degree) := by
    rw [C_mul, two_mul, pow_add]
    ring
  have e2 : C ((D.soThreeWeight : R) * ((2 : ℕ) : R)) * X ^ D.degree *
      (C ((D.soThreeWeight : R) * ((2 : ℕ) : R)) * X ^ D.degree) =
      C (4 * ((D.soThreeWeight : R) * (D.soThreeWeight : R))) * X ^ (2 * D.degree) := by
    rw [two_mul, pow_add, Nat.cast_ofNat, show (4 : R) = 2 * 2 by norm_num]
    simp only [C_mul]
    ring
  rw [map_sub, map_mul, soThreeCharacter_diagram, e1, coeff_sub, coeff_C_mul_X_pow,
    if_pos rfl, sub_eq_zero] at h3
  rw [map_sub, map_mul, markedSoThreeCharacter_diagram, markingCount_of_connected hD, e2,
    coeff_sub, coeff_C_mul_X_pow, if_pos rfl, sub_eq_zero,
    markedSoThreeCharacter_eq_two_mul hy, show (2 : R[X]) = C 2 from rfl, coeff_C_mul, h3] at h4
  have h5 : ((2 * (D.soThreeWeight * D.soThreeWeight) : ℤ) : R) = 0 := by
    push_cast
    linear_combination -h4
  have h6 := Int.cast_eq_zero.1 h5
  exact hw (by simpa using h6)

end JacobiAlgebra
