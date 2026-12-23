/-
Numbers of paths round the square of a matching and the official associativity constraint.
-/
import Canon.Lemmas.Links2.PrincipalGraphPair.Basic
import Canon.Lemmas.Links2.Proofs.SmallIndexSubfactors.DepthMatching
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.AssociativityTest

/-!
# Twisted edges and the associativity constraint

The enumeration of graphs describes the vertical edges of the 4-partite graph of a matching by a
table of their numbers.  Such a table exists exactly when the pair of principal graphs of the
matching satisfies the associativity constraint, and it then gives the numbers of vertical edges.

## Main definition

* `Published2.Links.SmallIndexSubfactors.IsBalanced`: the constraint for two vertices.

## Main result

* `Published2.Links.SmallIndexSubfactors.isTwist_iff`: tables of twisted edges.
-/

namespace Published2.Links.SmallIndexSubfactors

open Published2.PointedGraph _root_.Subfactor.Gap _root_.SmallIndexSubfactors.Enumeration
open Published2.Links.Subfactor (toPointedGraph depth_eq_of_adj_ne_zero)

/-- Pairs of numbered edges at a vertex `z`, over all `z`, when there are none outside a list. -/
theorem card_sigma_fin {Z : Type} (a b : Z → ℕ) {l : List Z} (hl : l.Nodup)
    (h : ∀ z, a z ≠ 0 → b z ≠ 0 → z ∈ l) :
    Finite (Σ z, Fin (a z) × Fin (b z)) ∧
      Nat.card (Σ z, Fin (a z) × Fin (b z)) = (l.map fun z => a z * b z).sum := by
  classical
  have e : (Σ z, Fin (a z) × Fin (b z)) ≃ Σ z : {z // z ∈ l.toFinset}, Fin (a z) × Fin (b z) :=
    { toFun p := ⟨⟨p.1, List.mem_toFinset.2 (h _ p.2.1.pos.ne' p.2.2.pos.ne')⟩, p.2⟩
      invFun p := ⟨p.1, p.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, ← List.sum_toFinset _ hl]
  simp only [Fintype.card_prod, Fintype.card_fin]
  exact Finset.sum_coe_sort l.toFinset fun z => a z * b z

variable {V V' : Type} {G : WGraph V} {G' : WGraph V'} {d d' : ℝ}

/-- The associativity constraint for two vertices: there are equally many paths either way around
the 4-partite graph. -/
def IsBalanced (P : PrincipalGraphPair V V') (x y : V ⊕ V') : Prop :=
  Nonempty ((Σ z, Fin (P.adj x z) × Fin (P.adj (P.dual z) (P.dual y))) ≃
    Σ z, Fin (P.adj (P.dual x) (P.dual z)) × Fin (P.adj z y))

section Balanced

variable (P : PrincipalGraphPair V V')

theorem isBalanced_comm (x y : V ⊕ V') : IsBalanced P x y ↔ IsBalanced P y x := by
  have key : ∀ x y, IsBalanced P x y → IsBalanced P y x := fun x y ⟨e⟩ => by
    have h₁ : (Σ z, Fin (P.adj y z) × Fin (P.adj (P.dual z) (P.dual x))) ≃
        Σ z, Fin (P.adj (P.dual x) (P.dual z)) × Fin (P.adj z y) :=
      Equiv.sigmaCongrRight fun z => (Equiv.prodComm _ _).trans
        (Equiv.prodCongr (finCongr (P.adj_comm _ _)) (finCongr (P.adj_comm _ _)))
    have h₂ : (Σ z, Fin (P.adj x z) × Fin (P.adj (P.dual z) (P.dual y))) ≃
        Σ z, Fin (P.adj (P.dual y) (P.dual z)) × Fin (P.adj z x) :=
      Equiv.sigmaCongrRight fun z => (Equiv.prodComm _ _).trans
        (Equiv.prodCongr (finCongr (P.adj_comm _ _)) (finCongr (P.adj_comm _ _)))
    exact ⟨h₁.trans (e.symm.trans h₂)⟩
  exact ⟨key x y, key y x⟩

/-- The constraint is void for two vertices of the first graph. -/
theorem isBalanced_inl_inl (v w : V) : IsBalanced P (.inl v) (.inl w) := by
  have h₁ : IsEmpty (Σ z, Fin (P.adj (.inl v) z) × Fin (P.adj (P.dual z) (P.dual (.inl w)))) := by
    refine ⟨?_⟩
    rintro ⟨z | z, i, j⟩
    · rw [P.adj_dual_inl_inl] at j
      exact j.elim0
    · exact i.elim0
  have h₂ : IsEmpty (Σ z, Fin (P.adj (P.dual (.inl v)) (P.dual z)) × Fin (P.adj z (.inl w))) := by
    refine ⟨?_⟩
    rintro ⟨z | z, i, j⟩
    · rw [P.adj_dual_inl_inl] at i
      exact i.elim0
    · exact j.elim0
  exact ⟨Equiv.equivOfIsEmpty _ _⟩

/-- The constraint is void for two vertices of the second graph. -/
theorem isBalanced_inr_inr (v w : V') : IsBalanced P (.inr v) (.inr w) := by
  have h₁ : IsEmpty (Σ z, Fin (P.adj (.inr v) z) × Fin (P.adj (P.dual z) (P.dual (.inr w)))) := by
    refine ⟨?_⟩
    rintro ⟨z | z, i, j⟩
    · exact i.elim0
    · rw [P.adj_dual_inr_inr] at j
      exact j.elim0
  have h₂ : IsEmpty (Σ z, Fin (P.adj (P.dual (.inr v)) (P.dual z)) × Fin (P.adj z (.inr w))) := by
    refine ⟨?_⟩
    rintro ⟨z | z, i, j⟩
    · exact j.elim0
    · rw [P.adj_dual_inr_inr] at i
      exact i.elim0
  exact ⟨Equiv.equivOfIsEmpty _ _⟩

/-- The associativity constraint concerns one vertex of either graph. -/
theorem isAssociative_iff_isBalanced :
    P.IsAssociative ↔ ∀ w v, IsBalanced P (.inl w) (.inr v) := by
  refine ⟨fun h w v => h _ _, fun h => ?_⟩
  rintro (x | x) (y | y)
  exacts [isBalanced_inl_inl P x y, h x y, (isBalanced_comm P _ _).1 (h y x),
    isBalanced_inr_inr P x y]

end Balanced

/-- The number of vertical edges of the 4-partite graph between two vertices. -/
def verticalEdges (P : PrincipalGraphPair V V') (v : V') (w : V) : ℕ :=
  P.adj (P.dual (.inl w)) (P.dual (.inr v))

/-- The pair of principal graphs of a matching. -/
noncomputable def matchingPair (hG : G.IsGraded d) (hG' : G'.IsGraded d')
    (D : DepthMatching G G') : PrincipalGraphPair V V' where
  principal := toPointedGraph hG
  dualPrincipal := toPointedGraph hG'
  isConnected_principal := (isLevel_toPointedGraph hG).isConnected
  isConnected_dualPrincipal := (isLevel_toPointedGraph hG').isConnected
  depth_ne_principal _ _ := (isLevel_toPointedGraph hG).depth_ne
  depth_ne_dualPrincipal _ _ := (isLevel_toPointedGraph hG').depth_ne
  dual := (existsUnique_pair hG hG' D).choose.dual
  dual_dual := (existsUnique_pair hG hG' D).choose.dual_dual
  depth_dual x := by
    have h := (existsUnique_pair hG hG' D).choose.depth_dual x
    rwa [(existsUnique_pair hG hG' D).choose_spec.1.1,
      (existsUnique_pair hG hG' D).choose_spec.1.2.1] at h
  isLeft_dual_inl v := by
    have h := (existsUnique_pair hG hG' D).choose.isLeft_dual_inl v
    rwa [(existsUnique_pair hG hG' D).choose_spec.1.1] at h
  isRight_dual_inr v := by
    have h := (existsUnique_pair hG hG' D).choose.isRight_dual_inr v
    rwa [(existsUnique_pair hG hG' D).choose_spec.1.2.1] at h

section Pair

variable (hG : G.IsGraded d) (hG' : G'.IsGraded d') (D : DepthMatching G G')

theorem isDualityOf_matchingPair : IsDualityOf D (matchingPair hG hG' D).dual :=
  (existsUnique_pair hG hG' D).choose_spec.1.2.2

variable {D} in
theorem eq_matchingPair {P : PrincipalGraphPair V V'} (h : P.principal = toPointedGraph hG)
    (h' : P.dualPrincipal = toPointedGraph hG') (hP : IsDualityOf D P.dual) :
    P = matchingPair hG hG' D :=
  (existsUnique_pair hG hG' D).unique ⟨h, h', hP⟩ ⟨rfl, rfl, isDualityOf_matchingPair hG hG' D⟩

/-- The depths of the vertices of the pair of a matching. -/
theorem depth_matchingPair (x : V ⊕ V') : Sum.elim (depth (matchingPair hG hG' D).principal)
    (depth (matchingPair hG hG' D).dualPrincipal) x = (Sum.elim G.depth G'.depth x : ℕ) := by
  rcases x with v | v
  exacts [(isLevel_toPointedGraph hG).depth_eq v, (isLevel_toPointedGraph hG').depth_eq v]

/-- Dual vertices have the same depth. -/
theorem depth_dual_matchingPair (x : V ⊕ V') :
    Sum.elim G.depth G'.depth ((matchingPair hG hG' D).dual x) = Sum.elim G.depth G'.depth x := by
  have h := (matchingPair hG hG' D).depth_dual x
  rwa [depth_matchingPair, depth_matchingPair, Nat.cast_inj] at h

end Pair

/-- The edges of the pair of a matching join vertices whose depths differ by one. -/
theorem depth_of_adj_ne_zero (hG : G.IsGraded d) (hG' : G'.IsGraded d') (D : DepthMatching G G')
    {x y : V ⊕ V'} (h : (matchingPair hG hG' D).adj x y ≠ 0) :
    Sum.elim G.depth G'.depth x = Sum.elim G.depth G'.depth y + 1 ∨
      Sum.elim G.depth G'.depth y = Sum.elim G.depth G'.depth x + 1 := by
  rcases x with x | x <;> rcases y with y | y
  · exact (depth_eq_of_adj_ne_zero hG h).symm
  · exact absurd rfl h
  · exact absurd rfl h
  · exact (depth_eq_of_adj_ne_zero hG' h).symm

/-- **The constraint for two vertices**, as an equation of sums over the vertices whose depths
differ by one from those of both. -/
theorem isBalanced_iff (hG : G.IsGraded d) (hG' : G'.IsGraded d') (D : DepthMatching G G') {w : V}
    {v : V'} {l : List V} {l' : List V'} (hl : l.Nodup) (hl' : l'.Nodup)
    (h : ∀ x, (G.depth x = G'.depth v + 1 ∨ G'.depth v = G.depth x + 1) →
      (G.depth x = G.depth w + 1 ∨ G.depth w = G.depth x + 1) → x ∈ l)
    (h' : ∀ x, (G'.depth x = G'.depth v + 1 ∨ G'.depth v = G'.depth x + 1) →
      (G'.depth x = G.depth w + 1 ∨ G.depth w = G'.depth x + 1) → x ∈ l') :
    IsBalanced (matchingPair hG hG' D) (.inl w) (.inr v) ↔
      (l.map fun x => verticalEdges (matchingPair hG hG' D) v x * G.adj x w).sum =
        (l'.map fun x => G'.adj v x * verticalEdges (matchingPair hG hG' D) x w).sum := by
  have hd : ∀ {x y}, (matchingPair hG hG' D).adj ((matchingPair hG hG' D).dual x)
      ((matchingPair hG hG' D).dual y) ≠ 0 →
      Sum.elim G.depth G'.depth x = Sum.elim G.depth G'.depth y + 1 ∨
        Sum.elim G.depth G'.depth y = Sum.elim G.depth G'.depth x + 1 := fun {x y} hxy => by
    have := depth_of_adj_ne_zero hG hG' D hxy
    rwa [depth_dual_matchingPair, depth_dual_matchingPair] at this
  obtain ⟨f₁, c₁⟩ := card_sigma_fin (fun z => (matchingPair hG hG' D).adj (.inl w) z)
    (fun z => (matchingPair hG hG' D).adj ((matchingPair hG hG' D).dual z)
      ((matchingPair hG hG' D).dual (.inr v))) (hl.map Sum.inl_injective) fun z h₁ h₂ => by
    rcases z with z | z
    · exact List.mem_map.2 ⟨z, h z (hd h₂) (depth_of_adj_ne_zero hG hG' D h₁).symm, rfl⟩
    · exact absurd rfl h₁
  obtain ⟨f₂, c₂⟩ := card_sigma_fin (fun z => (matchingPair hG hG' D).adj
      ((matchingPair hG hG' D).dual (.inl w)) ((matchingPair hG hG' D).dual z))
    (fun z => (matchingPair hG hG' D).adj z (.inr v)) (hl'.map Sum.inr_injective) fun z h₁ h₂ => by
    rcases z with z | z
    · exact absurd rfl h₂
    · exact List.mem_map.2 ⟨z, h' z (depth_of_adj_ne_zero hG hG' D h₂) (hd h₁).symm, rfl⟩
  rw [IsBalanced, ← Finite.card_eq, c₁, c₂, List.map_map, List.map_map]
  refine iff_of_eq (congrArg₂ (fun a b : List ℕ => a.sum = b.sum)
    (List.map_congr_left fun x _ => ?_) (List.map_congr_left fun x _ => ?_))
  · rw [mul_comm]
    exact congrArg (· * verticalEdges _ v x) (hG.adj_comm w x)
  · rw [mul_comm]
    exact congrArg (verticalEdges _ x w * ·) (hG'.adj_comm x v)

/-- The vertical edges at a vertex of odd depth of the second graph are edges of the first one. -/
theorem verticalEdges_of_matched (hG : G.IsGraded d) (hG' : G'.IsGraded d')
    (D : DepthMatching G G') {z : V} {z' : V'} (hz : D.Matched z z') {w : V}
    (hw : Even (G.depth w)) :
    verticalEdges (matchingPair hG hG' D) z' w = G.adj (D.leftMap w) z := by
  obtain ⟨n, hn, x, rfl, rfl⟩ := hz
  have h₁ : (matchingPair hG hG' D).dual (.inl w) = .inl (D.leftMap w) :=
    (isDualityOf_matchingPair hG hG' D).left _ hw ⟨w, rfl⟩
  have h₂ : (matchingPair hG hG' D).dual (.inr (D.across n hn x).1) = .inl x.1 := by
    refine ((isDualityOf_matchingPair hG hG' D).right_odd _ hn _).trans ?_
    rw [Equiv.symm_apply_apply]
  rw [verticalEdges, h₁, h₂]
  rfl

/-- The vertical edges at a vertex of odd depth of the first graph are edges of the second one. -/
theorem verticalEdges_of_matched' (hG : G.IsGraded d) (hG' : G'.IsGraded d')
    (D : DepthMatching G G') {z : V} {z' : V'} (hz : D.Matched z z') {v : V'}
    (hv : Even (G'.depth v)) :
    verticalEdges (matchingPair hG hG' D) v z = G'.adj z' (D.rightMap v) := by
  obtain ⟨n, hn, x, rfl, rfl⟩ := hz
  have h₁ : (matchingPair hG hG' D).dual (.inr v) = .inr (D.rightMap v) :=
    (isDualityOf_matchingPair hG hG' D).right _ hv ⟨v, rfl⟩
  have h₂ : (matchingPair hG hG' D).dual (.inl x.1) = .inr (D.across n hn x).1 :=
    (isDualityOf_matchingPair hG hG' D).left_odd _ hn x
  rw [verticalEdges, h₁, h₂]
  rfl

/-- The vertices whose depths differ by one from two given numbers form a finite list. -/
theorem exists_neighbourList (hG : G.IsGraded d) (p q : ℕ) : ∃ l : List V, l.Nodup ∧ ∀ x, x ∈ l ↔
    (G.depth x = p + 1 ∨ p = G.depth x + 1) ∧ (G.depth x = q + 1 ∨ q = G.depth x + 1) := by
  have h : {x | (G.depth x = p + 1 ∨ p = G.depth x + 1) ∧
      (G.depth x = q + 1 ∨ q = G.depth x + 1)}.Finite :=
    ((hG.finite_depth (p + 1)).union (hG.finite_depth (p - 1))).subset fun x hx => by
      have := hx.1
      change G.depth x = p + 1 ∨ G.depth x = p - 1
      omega
  exact ⟨h.toFinset.toList, Finset.nodup_toList _, fun x => by simp⟩

/-- **Tables of twisted edges.**  A table describes the twisted edges of a matching exactly when it
gives the numbers of vertical edges of the 4-partite graph of the pair of the matching, between
vertices whose depths differ by one, and this pair satisfies the associativity constraint. -/
theorem isTwist_iff (hG : G.IsGraded d) (hG' : G'.IsGraded d') {P : PrincipalGraphPair V V'}
    (h : P.principal = toPointedGraph hG) (h' : P.dualPrincipal = toPointedGraph hG')
    {D : DepthMatching G G'} (hP : IsDualityOf D P.dual) {T : V' → V → ℕ} :
    IsTwist D T ↔ (∀ v w, (G.depth w = G'.depth v + 1 ∨ G'.depth v = G.depth w + 1) →
      T v w = verticalEdges P v w) ∧ P.IsAssociative := by
  obtain rfl := eq_matchingPair hG hG' h h' hP
  -- for a table of the numbers of vertical edges the equation of sums is the constraint
  have key : (∀ v w, (G.depth w = G'.depth v + 1 ∨ G'.depth v = G.depth w + 1) →
      T v w = verticalEdges (matchingPair hG hG' D) v w) → ∀ v w {l : List V} {l' : List V'},
      l.Nodup → l'.Nodup →
      (∀ x, x ∈ l ↔ (G.depth x = G'.depth v + 1 ∨ G'.depth v = G.depth x + 1) ∧
        (G.depth x = G.depth w + 1 ∨ G.depth w = G.depth x + 1)) →
      (∀ x, x ∈ l' ↔ (G'.depth x = G'.depth v + 1 ∨ G'.depth v = G'.depth x + 1) ∧
        (G'.depth x = G.depth w + 1 ∨ G.depth w = G'.depth x + 1)) →
      (IsBalanced (matchingPair hG hG' D) (.inl w) (.inr v) ↔
        (l.map fun x => T v x * G.adj x w).sum = (l'.map fun x => G'.adj v x * T x w).sum) :=
    fun hE v w l l' hl hl' hm hm' => by
      rw [isBalanced_iff hG hG' D hl hl' (fun x h₁ h₂ => (hm x).2 ⟨h₁, h₂⟩)
        fun x h₁ h₂ => (hm' x).2 ⟨h₁, h₂⟩]
      refine iff_of_eq (congrArg₂ (fun a b : List ℕ => a.sum = b.sum)
        (List.map_congr_left fun x hx => ?_) (List.map_congr_left fun x hx => ?_))
      · rw [hE v x ((hm x).1 hx).1]
      · rw [hE x w ((hm' x).1 hx).2.symm]
  rw [isAssociative_iff_isBalanced]
  constructor
  · intro hT
    have hE : ∀ v w, (G.depth w = G'.depth v + 1 ∨ G'.depth v = G.depth w + 1) →
        T v w = verticalEdges (matchingPair hG hG' D) v w := fun v w hvw => by
      rcases Nat.even_or_odd (G.depth w) with hw | hw
      · have hv : Odd (G'.depth v) := by
          have := Nat.even_iff.1 hw
          exact Nat.odd_iff.2 (by omega)
        have hm : D.Matched ((D.across _ hv).symm ⟨v, rfl⟩).1 v := ⟨_, hv, _, rfl, by simp⟩
        have hd := hm.depth.1
        rw [hT.twist_left _ v w hm hw (by omega), verticalEdges_of_matched hG hG' D hm hw]
      · have hv : Even (G'.depth v) := by
          have := Nat.odd_iff.1 hw
          exact Nat.even_iff.2 (by omega)
        have hm : D.Matched w (D.across _ hw ⟨w, rfl⟩).1 := ⟨_, hw, _, rfl, rfl⟩
        have hd := hm.depth.1
        rw [hT.twist_right w _ v hm hv (by omega), verticalEdges_of_matched' hG hG' D hm hv]
    refine ⟨hE, fun w v => ?_⟩
    obtain ⟨l, hl, hm⟩ := exists_neighbourList hG (G'.depth v) (G.depth w)
    obtain ⟨l', hl', hm'⟩ := exists_neighbourList hG' (G'.depth v) (G.depth w)
    exact (key hE v w hl hl' hm hm').2 (hT.assoc v w l l' hl hl' hm hm')
  · rintro ⟨hE, h⟩
    refine ⟨fun z z' w hm hw hd => ?_, fun z z' v hm hv hd => ?_, fun v w l l' hl hl' hm hm' =>
      (key hE v w hl hl' hm hm').1 (h w v)⟩
    · have := hm.depth.1
      rw [hE z' w (by omega), verticalEdges_of_matched hG hG' D hm hw]
    · have := hm.depth.1
      rw [hE v z (by omega), verticalEdges_of_matched' hG hG' D hm hv]

end Published2.Links.SmallIndexSubfactors
