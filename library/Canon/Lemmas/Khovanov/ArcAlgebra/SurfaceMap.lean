import Canon.Lemmas.Khovanov.ArcAlgebra.EdgeProduct
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The map of a surface between collections of circles

A surface from the circles `A` to the circles `B` whose components all reach `B` is given by the
component of every circle and by the negated Euler characteristic of every component, that is, the
number of its saddles.  A presentation of it is a merge map together with a graph on `B` whose
components are those of the surface, with the number of edges that the Euler characteristic asks.
All presentations give one linear map, presentations compose, and so the maps of saddles compose
to a map that depends only on the components and on the numbers of saddles.
-/

noncomputable section

open scoped TensorProduct

namespace EdgeProduct

variable {R α : Type*} [CommRing R] [CommRing α] [Algebra R α] {d : α ⊗[R] α}
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
variable {Γ Γ' : Type*}

/-- A presentation of the surface with component maps `a` on the incoming and `b` on the outgoing
circles and with `s γ` saddles on the component `γ`. -/
structure Presentation [Fintype Γ] (a : A → Γ) (b : B → Γ) (s : Γ → ℕ) where
  /-- The circle into which an incoming circle is merged. -/
  mergeMap : A → B
  /-- The edges along which the comultiplication is applied. -/
  graph : Multiset (B × B)
  /-- An incoming circle is merged into its own component. -/
  component_mergeMap : ∀ i, b (mergeMap i) = a i
  /-- The components of the graph are those of the surface. -/
  joined_iff : ∀ o o', Joined graph o o' ↔ b o = b o'
  /-- Every component has an outgoing circle. -/
  surjective : Function.Surjective b
  /-- The Euler characteristic of each component, tested against every weight. -/
  euler : ∀ w : Γ → ℤ, 2 * (graph.map fun e => w (b e.1)).sum + ∑ i, w (a i) =
    ∑ o, w (b o) + ∑ γ, (s γ : ℤ) * w γ

variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype Γ] [Fintype Γ']
variable {a : A → Γ} {b : B → Γ} {s : Γ → ℕ}

variable (d) in
/-- The linear map of a presentation: merge, then multiply along the graph. -/
def Presentation.map (S : Presentation a b s) :
    (⨂[R] _ : A, α) →ₗ[R] ⨂[R] _ : B, α :=
  (LinearMap.mulRight R (prod d S.graph)).comp (push R α S.mergeMap).toLinearMap

omit [DecidableEq A] in
/-- The value of the map of a presentation. -/
theorem Presentation.map_apply (S : Presentation a b s) (x : ⨂[R] _ : A, α) :
    S.map d x = push R α S.mergeMap x * prod d S.graph := rfl

omit [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B] [Fintype Γ] in
/-- The weight of a graph by the component of the edges counts the edges of a component. -/
theorem componentEdges_eq_sum {b : B → Γ} [DecidableEq Γ] {G : Multiset (B × B)}
    (hG : ∀ o o', Joined G o o' ↔ b o = b o') (o : B) :
    (componentEdges G o : ℤ) =
      (G.map fun e => if b e.1 = b o then (1 : ℤ) else 0).sum := by
  classical
  rw [componentEdges]
  have h : ∀ H : Multiset (B × B), ((H.countP fun e => Joined G e.1 o) : ℤ) =
      (H.map fun e => if b e.1 = b o then (1 : ℤ) else 0).sum := fun H => by
    induction H using Multiset.induction with
    | empty => simp
    | cons e H ih =>
      rw [Multiset.countP_cons, Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, ih, add_comm]
      congr 1
      by_cases he : b e.1 = b o
      · simp [he, (hG e.1 o).2 he]
      · rw [if_neg he, if_neg fun hj => he ((hG e.1 o).1 hj)]
        rfl
  exact h G

omit [DecidableEq A] in
/-- All presentations of one surface give one map. -/
theorem Presentation.map_eq (hd : IsBalanced d) (S S' : Presentation a b s) :
    S.map d = S'.map d := by
  classical
  refine LinearMap.ext fun x => ?_
  rw [map_apply, map_apply]
  refine push_mul_prod_eq hd (fun u v => (S.joined_iff u v).trans (S'.joined_iff u v).symm)
    (fun u => ?_) (fun i => (S.joined_iff _ _).2 ?_) x
  · have h₁ := componentEdges_eq_sum S.joined_iff u
    have h₂ := componentEdges_eq_sum S'.joined_iff u
    have e₁ := S.euler fun γ => if γ = b u then 1 else 0
    have e₂ := S'.euler fun γ => if γ = b u then 1 else 0
    rw [← h₁] at e₁
    rw [← h₂] at e₂
    omega
  · rw [S.component_mergeMap, S'.component_mergeMap]

/-- Renaming the components of a presentation by a bijection. -/
def Presentation.reindex (S : Presentation a b s) (e : Γ ≃ Γ') :
    Presentation (e ∘ a) (e ∘ b) (s ∘ e.symm) where
  mergeMap := S.mergeMap
  graph := S.graph
  component_mergeMap i := congrArg e (S.component_mergeMap i)
  joined_iff o o' := (S.joined_iff o o').trans e.injective.eq_iff.symm
  surjective := e.surjective.comp S.surjective
  euler w := by
    have := S.euler (w ∘ e)
    simp only [Function.comp_apply] at this ⊢
    rw [this, ← e.sum_comp fun γ => (s (e.symm γ) : ℤ) * w γ]
    simp

omit [DecidableEq A] in
/-- Renaming the components does not change the map. -/
@[simp]
theorem Presentation.map_reindex (S : Presentation a b s) (e : Γ ≃ Γ') :
    (S.reindex e).map d = S.map d := rfl

/-- The cylinder over a bijection of circles. -/
def Presentation.cylinder (e : A ≃ B) :
    Presentation (e : A → B) (id : B → B) 0 where
  mergeMap := e
  graph := 0
  component_mergeMap _ := rfl
  joined_iff o o' := ⟨fun h => (h.eq_of_loops (by simp)).symm,
    fun h => by rw [show o = o' from h]; exact .refl _⟩
  surjective := Function.surjective_id
  euler w := by simpa using e.sum_comp w

omit [DecidableEq A] in
/-- A cylinder moves the factors along the bijection. -/
@[simp]
theorem Presentation.map_cylinder (e : A ≃ B) (x : ⨂[R] _ : A, α) :
    (Presentation.cylinder e).map d x = push R α e x := by
  simp [Presentation.map_apply, Presentation.cylinder]

section Comp

variable {Γ₁ Γ₂ : Type*} [Fintype Γ₁] [Fintype Γ₂] [DecidableEq Γ] {a₁ : A → Γ₁} {b₁ : B → Γ₁}
  {s₁ : Γ₁ → ℕ} {a₂ : B → Γ₂} {b₂ : C → Γ₂} {s₂ : Γ₂ → ℕ}

/-- The saddles on the components of a glued surface. -/
def gluedSaddles (φ₁ : Γ₁ → Γ) (φ₂ : Γ₂ → Γ) (s₁ : Γ₁ → ℕ) (s₂ : Γ₂ → ℕ) (γ : Γ) : ℕ :=
  (∑ x with φ₁ x = γ, s₁ x) + ∑ x with φ₂ x = γ, s₂ x

/-- Composite of two presentations, for components `Γ` of the glued surface. -/
def Presentation.comp (S₁ : Presentation a₁ b₁ s₁) (S₂ : Presentation a₂ b₂ s₂) (φ₁ : Γ₁ → Γ)
    (φ₂ : Γ₂ → Γ) (hφ : ∀ m, φ₁ (b₁ m) = φ₂ (a₂ m)) (hsurj : Function.Surjective φ₂)
    (hgen : ∀ γ γ', φ₂ γ = φ₂ γ' →
      Relation.EqvGen (fun p q => ∃ m m', b₁ m = b₁ m' ∧ a₂ m = p ∧ a₂ m' = q) γ γ') :
    Presentation (φ₁ ∘ a₁) (φ₂ ∘ b₂) (gluedSaddles φ₁ φ₂ s₁ s₂) where
  mergeMap := S₂.mergeMap ∘ S₁.mergeMap
  graph := S₁.graph.map (Prod.map S₂.mergeMap S₂.mergeMap) + S₂.graph
  component_mergeMap i := by
    simp only [Function.comp_apply, S₂.component_mergeMap, ← hφ, S₁.component_mergeMap]
  surjective := hsurj.comp S₂.surjective
  joined_iff o o' := by
    constructor
    · intro h
      induction h with
      | rel u v hm =>
        rcases Multiset.mem_add.1 hm with hm | hm
        · obtain ⟨⟨m, m'⟩, hmm, he⟩ := Multiset.mem_map.1 hm
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
          simp only [Prod.map_apply, Function.comp_apply, S₂.component_mergeMap, ← hφ,
            (S₁.joined_iff m m').1 (.rel _ _ hmm)]
        · exact congrArg φ₂ ((S₂.joined_iff u v).1 (.rel _ _ hm))
      | refl u => rfl
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    · intro h
      have hsub : S₂.graph ⊆ S₁.graph.map (Prod.map S₂.mergeMap S₂.mergeMap) + S₂.graph :=
        fun e he => Multiset.mem_add.2 (.inr he)
      have key : ∀ γ γ', Relation.EqvGen
          (fun p q => ∃ m m', b₁ m = b₁ m' ∧ a₂ m = p ∧ a₂ m' = q) γ γ' →
            ∀ o o', b₂ o = γ → b₂ o' = γ' →
              Joined (S₁.graph.map (Prod.map S₂.mergeMap S₂.mergeMap) + S₂.graph) o o' := by
        intro γ γ' hγ
        induction hγ with
        | rel p q hpq =>
          obtain ⟨m, m', hm, rfl, rfl⟩ := hpq
          intro o o' ho ho'
          refine (((S₂.joined_iff o _).2 (ho.trans (S₂.component_mergeMap m).symm)).mono
            hsub).trans _ _ _ ((?_ : Joined _ _ _).trans _ _ _
              (((S₂.joined_iff (S₂.mergeMap m') o').2
                ((S₂.component_mergeMap m').trans ho'.symm)).mono hsub))
          exact (((S₁.joined_iff m m').2 hm).map S₂.mergeMap).mono
            fun e he => Multiset.mem_add.2 (.inl he)
        | refl p => exact fun o o' ho ho' => ((S₂.joined_iff o o').2 (ho.trans ho'.symm)).mono hsub
        | symm p q _ ih => exact fun o o' ho ho' => (ih o' o ho' ho).symm
        | trans p q r _ _ ih₁ ih₂ =>
          intro o o' ho ho'
          obtain ⟨o₁, ho₁⟩ := S₂.surjective q
          exact (ih₁ o o₁ ho ho₁).trans _ _ _ (ih₂ o₁ o' ho₁ ho')
      exact key _ _ (hgen _ _ h) o o' rfl rfl
  euler w := by
    have e₁ := S₁.euler (w ∘ φ₁)
    have e₂ := S₂.euler (w ∘ φ₂)
    have hs : ∑ γ, (gluedSaddles φ₁ φ₂ s₁ s₂ γ : ℤ) * w γ =
        ∑ x, (s₁ x : ℤ) * w (φ₁ x) + ∑ x, (s₂ x : ℤ) * w (φ₂ x) := by
      simp only [gluedSaddles, Nat.cast_add, Nat.cast_sum, add_mul, Finset.sum_add_distrib,
        Finset.sum_mul]
      congr 1
      · rw [← Finset.sum_fiberwise _ φ₁]
        exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun x hx => by
          rw [(Finset.mem_filter.1 hx).2]
      · rw [← Finset.sum_fiberwise _ φ₂]
        exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun x hx => by
          rw [(Finset.mem_filter.1 hx).2]
    simp only [Function.comp_apply] at e₁ e₂ ⊢
    simp only [hs, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def,
      Prod.map_fst, S₂.component_mergeMap, ← hφ] at e₁ e₂ ⊢
    linarith

/-- The map of a composite is the composite of the maps. -/
theorem Presentation.map_comp (S₁ : Presentation a₁ b₁ s₁) (S₂ : Presentation a₂ b₂ s₂)
    (φ₁ : Γ₁ → Γ) (φ₂ : Γ₂ → Γ) (hφ : ∀ m, φ₁ (b₁ m) = φ₂ (a₂ m))
    (hsurj : Function.Surjective φ₂)
    (hgen : ∀ γ γ', φ₂ γ = φ₂ γ' →
      Relation.EqvGen (fun p q => ∃ m m', b₁ m = b₁ m' ∧ a₂ m = p ∧ a₂ m' = q) γ γ') :
    (S₁.comp S₂ φ₁ φ₂ hφ hsurj hgen).map d = (S₂.map d).comp (S₁.map d) :=
  LinearMap.ext fun x =>
    (push_mul_prod_comp (d := d) S₁.mergeMap S₂.mergeMap S₁.graph S₂.graph x).symm

end Comp

section Sum

variable {A' B' : Type*} [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B']
  {a' : A' → Γ'} {b' : B' → Γ'} {s' : Γ' → ℕ}

/-- The disjoint union of two presentations. -/
def Presentation.sum (S : Presentation a b s) (S' : Presentation a' b' s') :
    Presentation (Sum.map a a') (Sum.map b b') (Sum.elim s s') where
  mergeMap := Sum.map S.mergeMap S'.mergeMap
  graph := S.graph.map (Prod.map .inl .inl) + S'.graph.map (Prod.map .inr .inr)
  component_mergeMap := by rintro (i | i) <;> simp [S.component_mergeMap, S'.component_mergeMap]
  surjective := S.surjective.sumMap S'.surjective
  euler w := by
    have e₁ := S.euler (w ∘ .inl)
    have e₂ := S'.euler (w ∘ .inr)
    simp only [Fintype.sum_sum_type, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
      Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def, Prod.map_fst]
      at e₁ e₂ ⊢
    linarith
  joined_iff o o' := by
    constructor
    · intro h
      induction h with
      | rel u v hm =>
        rcases Multiset.mem_add.1 hm with hm | hm <;>
          obtain ⟨⟨m, m'⟩, hmm, he⟩ := Multiset.mem_map.1 hm <;>
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
        · exact congrArg Sum.inl ((S.joined_iff m m').1 (.rel _ _ hmm))
        · exact congrArg Sum.inr ((S'.joined_iff m m').1 (.rel _ _ hmm))
      | refl u => rfl
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    · intro h
      rcases o with o | o <;> rcases o' with o' | o' <;>
        simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
      · exact (((S.joined_iff o o').2 h).map Sum.inl).mono
          fun e he => Multiset.mem_add.2 (.inl he)
      · exact (((S'.joined_iff o o').2 h).map Sum.inr).mono
          fun e he => Multiset.mem_add.2 (.inr he)

/-- The map of a disjoint union is the tensor product of the maps. -/
theorem Presentation.map_sum (S : Presentation a b s) (S' : Presentation a' b' s')
    (x : ⨂[R] _ : A, α) (y : ⨂[R] _ : A', α) :
    (S.sum S').map d (push R α Sum.inl x * push R α Sum.inr y) =
      push R α Sum.inl (S.map d x) * push R α Sum.inr (S'.map d y) := by
  simp only [map_apply, Presentation.sum, map_mul, prod_add, push_push, push_prod,
    show Sum.map S.mergeMap S'.mergeMap ∘ Sum.inl = Sum.inl ∘ S.mergeMap from rfl,
    show Sum.map S.mergeMap S'.mergeMap ∘ Sum.inr = Sum.inr ∘ S'.mergeMap from rfl]
  ring

end Sum

section Saddle

variable [DecidableEq Γ]

/-- The presentation of a merge of two circles: the components are the new circles. -/
def Presentation.merge (h : A → B) (c : B)
    (hcard : ∀ o, (Finset.univ.filter fun i => h i = o).card = if o = c then 2 else 1) :
    Presentation h (id : B → B) (fun o => if o = c then 1 else 0) where
  mergeMap := h
  graph := 0
  component_mergeMap _ := rfl
  joined_iff o o' := ⟨fun e => (e.eq_of_loops (by simp)).symm,
    fun e => by rw [show o = o' from e]; exact .refl _⟩
  surjective := Function.surjective_id
  euler w := by
    rw [← Finset.sum_fiberwise _ h (fun i => w (h i))]
    have h' : ∀ o, (∑ i with h i = o, w (h i)) = (if o = c then 2 else 1) * w o := fun o => by
      rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2]),
        Finset.sum_const, hcard, nsmul_eq_mul]
      split_ifs <;> simp
    simp only [h', id_eq, Multiset.map_zero, Multiset.sum_zero, mul_zero, zero_add,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun o _ => by split_ifs <;> simp <;> ring

/-- The presentation of a split of one circle: the components are the old circles. -/
def Presentation.split (r : B → A) (sec : A → B) (hsec : ∀ i, r (sec i) = i)
    (p q : B) (hne : p ≠ q) (hpq : r q = r p)
    (hfib : ∀ o, o = q ∨ sec (r o) = o) (hp : sec (r p) = p) :
    Presentation (id : A → A) r (fun i => if i = r p then 1 else 0) where
  mergeMap := sec
  graph := {(p, q)}
  component_mergeMap := hsec
  surjective i := ⟨sec i, hsec i⟩
  joined_iff o o' := by
    constructor
    · intro h
      induction h with
      | rel u v hm =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ Multiset.mem_singleton.1 hm
        exact hpq.symm
      | refl u => rfl
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    · intro h
      have hjq : Joined ({(p, q)} : Multiset (B × B)) q p :=
        (Relation.EqvGen.rel _ _ (Multiset.mem_singleton_self _)).symm _ _
      rcases hfib o with ho | ho <;> rcases hfib o' with ho' | ho'
      · subst ho ho'; exact .refl _
      · subst ho
        rw [hpq] at h
        rw [← ho', ← h, hp]
        exact hjq
      · subst ho'
        rw [hpq] at h
        rw [← ho, h, hp]
        exact hjq.symm
      · rw [← ho, ← ho', h]
        exact .refl _
  euler w := by
    have hsum : ∑ o, w (r o) = ∑ i, w i + w (r p) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ q), hpq]
      congr 1
      refine Finset.sum_nbij' r sec (fun o _ => Finset.mem_univ _) (fun i _ => ?_)
        (fun o ho => (hfib o).resolve_left (Finset.ne_of_mem_erase ho)) (fun i _ => hsec i)
        (fun o _ => rfl)
      refine Finset.mem_erase.2 ⟨fun e => hne ?_, Finset.mem_univ _⟩
      rw [← hp, ← hpq, ← e, hsec]
    simp only [id_eq, Multiset.map_singleton, Multiset.sum_singleton, hsum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring

omit [DecidableEq A] [Fintype Γ] [DecidableEq Γ] in
/-- A merge acts by the merge map. -/
@[simp]
theorem Presentation.map_merge (h : A → B) (c : B)
    (hcard : ∀ o, (Finset.univ.filter fun i => h i = o).card = if o = c then 2 else 1)
    (x : ⨂[R] _ : A, α) : (Presentation.merge h c hcard).map d x = push R α h x := by
  simp [Presentation.map_apply, Presentation.merge]

omit [Fintype Γ] [DecidableEq Γ] in
/-- A split acts by the merge map and the comultiplication of the unit. -/
@[simp]
theorem Presentation.map_split (r : B → A) (sec : A → B) (hsec : ∀ i, r (sec i) = i) (p q : B)
    (hne : p ≠ q) (hpq : r q = r p) (hfib : ∀ o, o = q ∨ sec (r o) = o) (hp : sec (r p) = p)
    (x : ⨂[R] _ : A, α) :
    (Presentation.split r sec hsec p q hne hpq hfib hp).map d x =
      push R α sec x * edge d (p, q) := by
  simp [Presentation.map_apply, Presentation.split, EdgeProduct.prod]

end Saddle

end EdgeProduct
