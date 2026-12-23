/-
The Bass–Serre tree is a tree.
-/
import Canon.Lemmas.Links3.BassSerre.Potential
import Canon.Published3.BassSerre.Tree
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The Bass–Serre tree is a tree

Let `T` be a maximal tree of the graph of a graph of groups.

* `Published3.BassSerre.tree_isTree`: the Bass–Serre tree is a tree.
* `Published3.BassSerre.edge_eq`: two edges `g G_e` and `g' G_e'` with the same ends are equal.
* `Published3.BassSerre.smul_adj_iff`: the fundamental group acts on the tree.
-/

universe u

namespace Published3.BassSerre

variable {Γ : BassSerre.GraphOfGroups.{u}} (T : Set Γ.E)

/-- The vertex where the edge `g G_e` of the Bass–Serre tree begins. -/
def edgeTail (e : Γ.E) (g : FundamentalGroup Γ T) : TreeVertex T :=
  ⟨Γ.tail e, g⟩

/-- The vertex where the edge `g G_e` of the Bass–Serre tree ends. -/
def edgeHead (e : Γ.E) (g : FundamentalGroup Γ T) : TreeVertex T :=
  ⟨Γ.head e, (g * stableLetter T (e, true) : FundamentalGroup Γ T)⟩

/-- The image of the group of an edge in the fundamental group. -/
def edgeSubgroup (e : Γ.E) : Subgroup (FundamentalGroup Γ T) :=
  ((ofVertex T (Γ.tail e)).comp (Γ.α e)).range

theorem smul_edgeTail (h : FundamentalGroup Γ T) (e : Γ.E) (g : FundamentalGroup Γ T) :
    h • edgeTail T e g = edgeTail T e (h * g) :=
  rfl

theorem smul_edgeHead (h : FundamentalGroup Γ T) (e : Γ.E) (g : FundamentalGroup Γ T) :
    h • edgeHead T e g = edgeHead T e (h * g) := by
  rw [edgeHead, edgeHead, mul_assoc]
  rfl

variable {T}

/-- For every edge `g₀ G_e₀` there is a function on the vertices that grows by one along this edge
and is constant along the other ones. -/
theorem exists_treePotential (hT : IsMaximalTree Γ.tail Γ.head T) (e₀ : Γ.E)
    (g₀ : FundamentalGroup Γ T) :
    ∃ P : TreeVertex T → ℤ, P (edgeHead T e₀ g₀) = P (edgeTail T e₀ g₀) + 1 ∧
      ∀ e g, P (edgeHead T e g) = P (edgeTail T e g) ∨
        (e = e₀ ∧ g₀⁻¹ * g ∈ edgeSubgroup T e₀ ∧ P (edgeHead T e g) = P (edgeTail T e g) + 1) := by
  classical
  obtain ⟨p, hp, hp'⟩ := exists_cosetPotential (A := Multiplicative ℤ) hT
    (fun e g => if e = e₀ ∧ g₀⁻¹ * g ∈ edgeSubgroup T e₀ then .ofAdd 1 else 1) (fun e g c => by
      refine if_congr (and_congr_right ?_) rfl rfl
      rintro rfl
      rw [← mul_assoc]
      exact Subgroup.mul_mem_cancel_right _ ⟨c, rfl⟩)
  have hw : ∀ v g g', (QuotientGroup.leftRel (ofVertex T v).range) g g' →
      (p v g).toAdd = (p v g').toAdd := fun v g g' h => by
    obtain ⟨x, hx⟩ := QuotientGroup.leftRel_apply.1 h
    rw [← hp v g x, hx, mul_inv_cancel_left]
  let P : TreeVertex T → ℤ := fun x => Quotient.liftOn' x.2 (fun g => (p x.1 g).toAdd) (hw x.1)
  have hP : ∀ e g, P (edgeHead T e g) = P (edgeTail T e g) +
      if e = e₀ ∧ g₀⁻¹ * g ∈ edgeSubgroup T e₀ then 1 else 0 := fun e g => by
    have h := congrArg Multiplicative.toAdd (hp' e g)
    rw [toAdd_mul, apply_ite Multiplicative.toAdd] at h
    exact h
  refine ⟨P, ?_, fun e g => ?_⟩
  · rw [hP, if_pos ⟨rfl, by rw [inv_mul_cancel]; exact one_mem _⟩]
  · rw [hP]
    split_ifs with h
    · exact .inr ⟨h.1, h.2, rfl⟩
    · exact .inl (add_zero _)

/-- Two edges `g G_e` and `g' G_e'` of the Bass–Serre tree with the same ends are equal. -/
theorem edge_eq (hT : IsMaximalTree Γ.tail Γ.head T) {e e' : Γ.E} {g g' : FundamentalGroup Γ T}
    (h : s(edgeTail T e g, edgeHead T e g) = s(edgeTail T e' g', edgeHead T e' g')) :
    e' = e ∧ g⁻¹ * g' ∈ edgeSubgroup T e := by
  obtain ⟨P, h1, h2⟩ := exists_treePotential hT e g
  rcases Sym2.eq_iff.1 h with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4] at h1 <;>
    rcases h2 e' g' with h5 | ⟨h5, h6, h7⟩ <;> first | exact ⟨h5, h6⟩ | omega

/-- The edge `g G_e` does not depend on the element `g` of the coset. -/
theorem edge_congr {e : Γ.E} {g g' : FundamentalGroup Γ T} (h : g⁻¹ * g' ∈ edgeSubgroup T e) :
    edgeTail T e g = edgeTail T e g' ∧ edgeHead T e g = edgeHead T e g' := by
  obtain ⟨c, hc⟩ := h
  refine ⟨Sigma.ext rfl (heq_of_eq (QuotientGroup.eq.2 ⟨_, hc⟩)),
    Sigma.ext rfl (heq_of_eq (QuotientGroup.eq.2 ⟨Γ.ω e c, ?_⟩))⟩
  rw [mul_inv_rev, mul_assoc, ← mul_assoc g⁻¹, ← hc, MonoidHom.comp_apply, ← stableLetter_mul]
  simp [mul_assoc]

/-- The two ends of an edge of the Bass–Serre tree are different. -/
theorem edgeTail_ne_edgeHead (hT : IsMaximalTree Γ.tail Γ.head T) (e : Γ.E)
    (g : FundamentalGroup Γ T) : edgeTail T e g ≠ edgeHead T e g := fun h => by
  obtain ⟨P, h1, -⟩ := exists_treePotential hT e g
  rw [h] at h1
  omega

/-- The edges of the Bass–Serre tree. -/
theorem tree_adj_iff (hT : IsMaximalTree Γ.tail Γ.head T) (x y : TreeVertex T) :
    (tree T).Adj x y ↔ ∃ e g, s(x, y) = s(edgeTail T e g, edgeHead T e g) := by
  rw [tree, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨e, g, rfl, rfl⟩ | ⟨e, g, rfl, rfl⟩⟩
    · exact ⟨e, g, rfl⟩
    · exact ⟨e, g, Sym2.eq_swap⟩
  · rintro ⟨e, g, h⟩
    have hne := edgeTail_ne_edgeHead hT e g
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hne, .inl ⟨e, g, rfl, rfl⟩⟩
    · exact ⟨hne.symm, .inr ⟨e, g, rfl, rfl⟩⟩

/-- The edge `g G_e` of the Bass–Serre tree. -/
theorem adj_edge (hT : IsMaximalTree Γ.tail Γ.head T) (e : Γ.E) (g : FundamentalGroup Γ T) :
    (tree T).Adj (edgeTail T e g) (edgeHead T e g) :=
  (tree_adj_iff hT _ _).2 ⟨e, g, rfl⟩

/-- The fundamental group acts on the Bass–Serre graph. -/
theorem smul_adj_iff (g : FundamentalGroup Γ T) (x y : TreeVertex T) :
    (tree T).Adj (g • x) (g • y) ↔ (tree T).Adj x y := by
  suffices ∀ (g : FundamentalGroup Γ T) x y, (tree T).Adj x y → (tree T).Adj (g • x) (g • y) from
    ⟨fun h => by simpa using this g⁻¹ _ _ h, this g x y⟩
  intro g x y
  rw [tree, SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj]
  have h : ∀ x y : TreeVertex T, (∃ (e : Γ.E) (h : FundamentalGroup Γ T),
      x = edgeTail T e h ∧ y = edgeHead T e h) → ∃ (e : Γ.E) (h : FundamentalGroup Γ T),
        g • x = edgeTail T e h ∧ g • y = edgeHead T e h := by
    rintro _ _ ⟨e, h, rfl, rfl⟩
    exact ⟨e, g * h, smul_edgeTail .., smul_edgeHead ..⟩
  exact fun ⟨hne, h'⟩ => ⟨fun h => hne (smul_left_cancel g h), h'.imp (h x y) (h y x)⟩

theorem reachable_smul (g : FundamentalGroup Γ T) {x y : TreeVertex T}
    (h : (tree T).Reachable x y) : (tree T).Reachable (g • x) (g • y) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h ⊢
  exact h.lift _ fun x y => (smul_adj_iff g x y).2

theorem mk_eq_smul (v : Γ.V) (g : FundamentalGroup Γ T) :
    (⟨v, g⟩ : TreeVertex T) = g • ⟨v, (1 : FundamentalGroup Γ T)⟩ := by
  nth_rewrite 1 [← mul_one g]
  rfl

/-- The group of a vertex fixes its coset. -/
theorem ofVertex_smul (v : Γ.V) (g : Γ.vertexGroup v) :
    ofVertex T v g • (⟨v, (1 : FundamentalGroup Γ T)⟩ : TreeVertex T) =
      ⟨v, (1 : FundamentalGroup Γ T)⟩ := by
  rw [← mk_eq_smul]
  exact Sigma.ext rfl (heq_of_eq (QuotientGroup.eq.2 ⟨g⁻¹, by simp⟩))

/-- The fundamental group is generated by the groups of the vertices and the letters. -/
theorem closure_eq_top (K : Subgroup (FundamentalGroup Γ T)) (hv : ∀ v g, ofVertex T v g ∈ K)
    (he : ∀ e, stableLetter T (e, true) ∈ K) (g : FundamentalGroup Γ T) : g ∈ K := by
  have h : ∀ x : PresentedGroup (relations Γ T), x ∈ K :=
    PresentedGroup.generated_by (relations Γ T) K fun
      | .inl ⟨v, g⟩ => hv v g
      | .inr e => he e
  exact h g

/-- The Bass–Serre tree is connected. -/
theorem tree_connected (hT : IsMaximalTree Γ.tail Γ.head T) : (tree T).Connected := by
  obtain ⟨⟨v₀⟩, hjoin, -⟩ := isMaximalTree_iff.1 hT
  have h1 : ∀ v, (tree T).Reachable (⟨v₀, (1 : FundamentalGroup Γ T)⟩ : TreeVertex T)
      ⟨v, (1 : FundamentalGroup Γ T)⟩ := fun v => by
    induction hjoin v₀ v with
    | refl => exact .rfl
    | tail _ h ih =>
      refine ih.trans ?_
      obtain ⟨e, he, h⟩ := h
      have := (adj_edge hT e 1).reachable
      rw [edgeTail, edgeHead, stableLetter_of_mem T he, one_mul] at this
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [this, this.symm]
  let b : TreeVertex T := ⟨v₀, (1 : FundamentalGroup Γ T)⟩
  let K : Subgroup (FundamentalGroup Γ T) :=
    { carrier := {g | (tree T).Reachable b (g • b)}
      one_mem' := by
        rw [Set.mem_ofPred_eq, one_smul]
      mul_mem' := fun {g h} hg hh => by
        rw [Set.mem_ofPred_eq, mul_smul]
        exact hg.trans (reachable_smul g hh)
      inv_mem' := fun {g} hg => by
        have := reachable_smul g⁻¹ hg
        rw [inv_smul_smul] at this
        exact this.symm }
  have hK : ∀ g, g ∈ K := closure_eq_top K
    (fun v g => by
      refine (h1 v).trans ?_
      rw [← ofVertex_smul v g]
      exact reachable_smul _ (h1 v).symm)
    (fun e => by
      have h2 := (adj_edge hT e 1).reachable
      rw [edgeHead, one_mul, mk_eq_smul] at h2
      exact ((h1 _).trans h2).trans (reachable_smul _ (h1 _).symm))
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨b, ?_⟩
  rintro ⟨v, x⟩
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [mk_eq_smul]
    exact (show (tree T).Reachable b (g • b) from hK g).trans (reachable_smul g (h1 v))

/-- The Bass–Serre tree is a tree. -/
theorem tree_isTree (hT : IsMaximalTree Γ.tail Γ.head T) : (tree T).IsTree := by
  refine ⟨tree_connected hT, SimpleGraph.isAcyclic_iff_forall_adj_isBridge.2 fun x y hxy => ?_⟩
  rw [tree_adj_iff hT] at hxy
  obtain ⟨e, g, h⟩ := hxy
  rw [h, SimpleGraph.isBridge_iff, SimpleGraph.reachable_iff_reflTransGen]
  obtain ⟨P, h1, h2⟩ := exists_treePotential hT e g
  intro h3
  have h4 : P (edgeTail T e g) = P (edgeHead T e g) := by
    have := h3.lift P (p := Eq) fun x y hxy => by
      rw [SimpleGraph.deleteEdges_adj, tree_adj_iff hT] at hxy
      obtain ⟨⟨e', g', hxy⟩, hne⟩ := hxy
      have h4 : P (edgeHead T e' g') = P (edgeTail T e' g') := by
        rcases h2 e' g' with h4 | ⟨rfl, h4, -⟩
        · exact h4
        · refine absurd ?_ hne
          rw [hxy, (edge_congr h4).1, (edge_congr h4).2]
          exact Set.mem_singleton _
      rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h4.symm, h4]
    rwa [Relation.reflTransGen_eq_self] at this
  omega

end Published3.BassSerre
