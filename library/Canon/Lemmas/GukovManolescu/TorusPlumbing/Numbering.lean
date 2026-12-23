import Canon.Lemmas.GukovManolescu.TorusPlumbing.Legs
import Canon.Lemmas.GukovManolescu.PushedKnot
import Canon.Lemmas.GukovManolescu.TorusPlumbing.Stage
import Canon.Lemmas.Knot.SphereCable

/-!
# From a tree of meridians to a plumbed knot

The unrolled stage of a torus knot numbers the circles by the time they appear, the plumbing graph
numbers them leg by leg.  This file changes one numbering into the other.

## Main results

* `Plumbing.IsMeridianTree.isChainedLink`: a tree of meridians is a chained link of unknots.
* `Plumbing.IsStage.isPlumbedKnot`: a stage shaped as a star with two legs gives a plumbed knot.

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff
open Metric Knot

noncomputable section

namespace Plumbing

/-- A graph in which every vertex but `0` is joined to one smaller vertex, and which has no other
edge, is a tree. -/
theorem isTree_of_parent {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (par : ℕ → ℕ)
    (hlt : ∀ x : Fin (n + 1), x.val ≠ 0 → par x < x.val)
    (hadj : ∀ x y : Fin (n + 1), G.Adj x y ↔
      (y.val ≠ 0 ∧ par y = x.val) ∨ (x.val ≠ 0 ∧ par x = y.val)) : G.IsTree := by
  classical
  set p : Fin n → Fin (n + 1) := fun i => ⟨par i.succ, (hlt i.succ (by simp)).trans i.succ.isLt⟩
  have hp : ∀ i, G.Adj (p i) i.succ := fun i => (hadj _ _).2 (Or.inl ⟨by simp, rfl⟩)
  refine SimpleGraph.isTree_iff_connected_and_card.2 ⟨⟨fun x y => ?_⟩, ?_⟩
  · have h : ∀ (k : ℕ) (x : Fin (n + 1)), x.val = k → G.Reachable x 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro x hx
        rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
        · exact .refl _
        · exact (hp i).symm.reachable.trans (ih _ (hx ▸ hlt _ (by simp)) (p i) rfl)
    exact (h _ x rfl).trans (h _ y rfl).symm
  · have h : G.edgeSet = Set.range fun i => s(p i, i.succ) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        constructor
        · intro he
          rcases (hadj x y).1 he with ⟨hy, hpy⟩ | ⟨hx, hpx⟩
          · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (fun e => hy (congrArg Fin.val e))
            exact ⟨i, congrArg (fun z => s(z, i.succ)) (Fin.ext hpy)⟩
          · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (fun e => hx (congrArg Fin.val e))
            exact ⟨i, (congrArg (fun z => s(z, i.succ)) (Fin.ext hpx)).trans Sym2.eq_swap⟩
        · rintro ⟨i, hi⟩
          rw [← hi]
          exact hp i
    have hinj : Function.Injective fun i => s(p i, i.succ) := by
      intro i j hij
      rcases Sym2.eq_iff.1 hij with ⟨-, e⟩ | ⟨e1, e2⟩
      · exact Fin.succ_injective _ e
      · have hi := hlt i.succ (by simp)
        have hj := hlt j.succ (by simp)
        have v1 := congrArg Fin.val e1
        have v2 := congrArg Fin.val e2
        simp only [p] at v1 v2
        omega
    rw [h, Nat.card_range_of_injective hinj, Nat.card_fin, Nat.card_fin]

/-- A tree of meridians, with components renumbered or left out, is a chained link of unknots. -/
theorem IsMeridianTree.isChainedLink {M k : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) M} {par : ℕ → ℕ}
    (h : IsMeridianTree L par) (f : Fin k ↪ Fin M) (hf : StrictMono f)
    (hpar : ∀ i : Fin k, i.val ≠ 0 → ∃ j, (f j).val = par (f i))
    (hroot : ∀ i : Fin k, i.val = 0 → ∀ t, L (f i) t = SphereTube.greatCircle 0 t)
    {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} (σ : Equiv.Perm (Fin k))
    (hσ : ∀ i t, L' (σ i) t = L (f i) t) {G : SimpleGraph (Fin k)} (hG : G.IsTree)
    (hadj : ∀ i j : Fin k, i.val ≠ 0 → (f j).val = par (f i) → G.Adj (σ j) (σ i)) :
    IsChainedLink G L' := by
  refine ⟨hG, L', σ, Link.IsotopicB.refl L', fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · refine Link.IsotopicB.of_eq ?_
    rw [← SphereTube.greatCircle_eq_unknot_toSphere]
    refine Link.ext fun a t => ?_
    rw [Fin.fin_one_eq_zero a]
    exact (hσ i t).trans (hroot i hi t)
  · have hfi : (f i).val ≠ 0 := by
      have : f ⟨0, by omega⟩ < f i := hf (show (⟨0, by omega⟩ : Fin k) < i from Nat.pos_of_ne_zero hi)
      rw [Fin.lt_def] at this
      omega
    obtain ⟨hp, U, -, hL⟩ := h (f i) hfi
    obtain ⟨j, hj⟩ := hpar i hi
    have hji : j.val < i.val := by
      by_contra hn
      have := Fin.le_def.1 (hf.monotone (Fin.le_def.2 (not_lt.1 hn)))
      omega
    let g : Fin i.val ↪ Fin (f i).val :=
      ⟨fun a => ⟨f (Fin.castLE i.isLt.le a), hf (show Fin.castLE i.isLt.le a < i from a.isLt)⟩,
        fun a c e => Fin.castLE_injective i.isLt.le (f.injective (Fin.ext (congrArg Fin.val e :)))⟩
    refine ⟨(U.sublink g).copy _ fun a t => ?_, ⟨j, hji⟩, hadj i j hi hj, ?_⟩
    · exact hσ (Fin.castLE i.isLt.le a) t
    · refine Set.iUnion_congr fun a => congrArg Set.range (funext fun t => ?_)
      refine (hσ i t).trans ((hL t).trans ?_)
      exact congrArg (fun c => U c (0, Complex.exp (t * Complex.I))) (Fin.ext hj.symm)

/-- The index in the unrolled stage of the vertex `x` of the star. -/
def stageIndex (l₁ x : ℕ) : ℕ :=
  if x = 0 then 0 else if x = 2 + l₁ then 3
  else if 2 ≤ x ∧ x ≤ 1 + l₁ then x + 2 else x + 1

/-- The vertex of the star with a given index in the unrolled stage. -/
def stageVertex (l₁ y : ℕ) : ℕ :=
  if y = 0 then 0 else if y = 3 then 2 + l₁
  else if 4 ≤ y ∧ y ≤ 3 + l₁ then y - 2 else y - 1

/-- The vertex of the index of a vertex is that vertex. -/
theorem stageVertex_stageIndex (l₁ x : ℕ) : stageVertex l₁ (stageIndex l₁ x) = x := by
  unfold stageIndex
  repeat' split
  all_goals unfold stageVertex
  all_goals (repeat' split) <;> omega

/-- The index of the vertex of an index other than one is that index. -/
theorem stageIndex_stageVertex {l₁ y : ℕ} (hy : y ≠ 1) :
    stageIndex l₁ (stageVertex l₁ y) = y := by
  unfold stageVertex
  repeat' split
  all_goals unfold stageIndex
  all_goals (repeat' split) <;> omega

/-- No vertex has the index one, which is that of the knot. -/
theorem stageIndex_ne_one (l₁ x : ℕ) : stageIndex l₁ x ≠ 1 := by
  unfold stageIndex
  (repeat' split) <;> omega

/-- The index of a vertex is below the number of components of the stage. -/
theorem stageIndex_lt {l₁ l₂ x : ℕ} (hx : x < 1 + (l₁ + 1) + (l₂ + 1)) :
    stageIndex l₁ x < 2 + l₁ + l₂ + 2 := by
  unfold stageIndex
  (repeat' split) <;> omega

/-- The vertex of an index is below the number of vertices of the star. -/
theorem stageVertex_lt {l₁ l₂ y : ℕ} (hy : y < 2 + l₁ + l₂ + 2) :
    stageVertex l₁ y < 1 + (l₁ + 1) + (l₂ + 1) := by
  unfold stageVertex
  (repeat' split) <;> omega

/-- The neighbour nearer to the centre, the leaf numbered `s` hanging on the centre. -/
def leafParent (l₁ s x : ℕ) : ℕ :=
  if x = s then 0 else starParent l₁ x

variable {l₁ l₂ : ℕ} (k₁ : Fin (l₁ + 1) → ℤ) (k₂ : Fin (l₂ + 1) → ℤ)

/-- The star with a leaf at the centre. -/
abbrev starWithLeaf : Graph (1 + (l₁ + 1) + (l₂ + 1) + 1) :=
  (twoLegStar k₁ k₂).attachChain (starCentre l₁ l₂) ![0]

/-- The edges of the star with a leaf at the centre. -/
theorem adj_starWithLeaf (x y : Fin (1 + (l₁ + 1) + (l₂ + 1) + 1)) :
    (starWithLeaf k₁ k₂).graph.Adj x y ↔
      (y.val ≠ 0 ∧ leafParent l₁ (1 + (l₁ + 1) + (l₂ + 1)) y = x.val) ∨
        (x.val ≠ 0 ∧ leafParent l₁ (1 + (l₁ + 1) + (l₂ + 1)) x = y.val) := by
  unfold leafParent
  induction x using Fin.addCases with
  | left x =>
    induction y using Fin.addCases with
    | left y =>
      rw [Graph.adj_attachChain_castAdd_castAdd, adj_twoLegStar]
      simp only [Fin.val_castAdd, if_neg x.isLt.ne, if_neg y.isLt.ne]
    | right y =>
      rw [Graph.adj_attachChain_castAdd_natAdd]
      have := x.isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.ext_iff, Fin.val_zero,
        Fin.fin_one_eq_zero y, and_true]
      unfold starParent
      (repeat' split) <;> omega
  | right x =>
    induction y using Fin.addCases with
    | left y =>
      rw [SimpleGraph.adj_comm, Graph.adj_attachChain_castAdd_natAdd]
      have := y.isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.ext_iff, Fin.val_zero,
        Fin.fin_one_eq_zero x, and_true]
      unfold starParent
      (repeat' split) <;> omega
    | right y =>
      rw [Graph.adj_attachChain_natAdd_natAdd]
      simp only [Fin.val_natAdd, Fin.fin_one_eq_zero x, Fin.fin_one_eq_zero y, Fin.val_zero]
      unfold starParent
      (repeat' split) <;> omega

/-- The star with a leaf at the centre is a tree. -/
theorem isTree_starWithLeaf : (starWithLeaf k₁ k₂).graph.IsTree :=
  isTree_of_parent _ (leafParent l₁ (1 + (l₁ + 1) + (l₂ + 1))) (fun x hx => by
    unfold leafParent starParent
    split_ifs <;> omega) (adj_starWithLeaf k₁ k₂)

/-- **A stage shaped as a star gives a plumbed knot.** -/
theorem IsStage.isPlumbedKnot {m : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 2)} {T : Tube L}
    {par : ℕ → ℕ} {w p q : ℕ → ℤ}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsStage T par w p q g) (hm : m = 2 + l₁ + l₂)
    (hroot : ∀ t, L 0 t = SphereTube.greatCircle 0 t)
    (hpar : ∀ i : Fin (1 + (l₁ + 1) + (l₂ + 1)), i.val ≠ 0 →
      par (stageIndex l₁ i) = stageIndex l₁ (starParent l₁ i))
    (hleaf : par 1 = 0)
    (hval : ∀ i : Fin (1 + (l₁ + 1) + (l₂ + 1)),
      w (stageIndex l₁ i) = (twoLegStar k₁ k₂).weight i ∧
        p (stageIndex l₁ i) = 0 ∧ q (stageIndex l₁ i) = 1)
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Set.range (K 0) = g '' Set.range (L 1)) :
    IsPlumbedKnot (starWithLeaf k₁ k₂) (Fin.last (1 + (l₁ + 1) + (l₂ + 1))) K := by
  subst hm
  -- the numberings
  let e : Fin (1 + (l₁ + 1) + (l₂ + 1) + 1) ≃ Fin (2 + l₁ + l₂ + 2) :=
    { toFun := fun x => ⟨if x.val = 1 + (l₁ + 1) + (l₂ + 1) then 1 else stageIndex l₁ x, by
        split_ifs
        · omega
        · exact stageIndex_lt (by omega)⟩
      invFun := fun y => ⟨if y.val = 1 then 1 + (l₁ + 1) + (l₂ + 1) else stageVertex l₁ y, by
        split_ifs
        · omega
        · exact Nat.lt_succ_of_lt (stageVertex_lt y.isLt)⟩
      left_inv := fun x => Fin.ext (by
        by_cases hx : x.val = 1 + (l₁ + 1) + (l₂ + 1)
        · simp [hx]
        · simp [hx, stageIndex_ne_one, stageVertex_stageIndex])
      right_inv := fun y => Fin.ext (by
        by_cases hy : y.val = 1
        · simp [hy]
        · simp [hy, (stageVertex_lt y.isLt).ne, stageIndex_stageVertex hy]) }
  let π : Fin (1 + (l₁ + 1) + (l₂ + 1)) ≃ Fin (2 + l₁ + l₂ + 1) :=
    { toFun := fun i => ⟨stageIndex l₁ i - 1, by
        have := stageIndex_lt (l₂ := l₂) i.isLt
        omega⟩
      invFun := fun j => ⟨stageVertex l₁ (skipOne _ j).val, stageVertex_lt (skipOne _ j).isLt⟩
      left_inv := fun i => Fin.ext (by
        have h2 := stageIndex_ne_one l₁ i
        dsimp only
        rw [skipOne_val]
        conv_rhs => rw [← stageVertex_stageIndex l₁ i.val]
        congr 1
        split_ifs with h0 <;> simp only at h0 ⊢ <;> omega)
      right_inv := fun j => Fin.ext (by
        dsimp only
        rw [stageIndex_stageVertex (skipOne_ne_one _ j), skipOne_val]
        split_ifs <;> omega) }
  have hlast : e (Fin.last _) = 1 := Fin.ext (by simp [e])
  have hidx : ∀ i : Fin (1 + (l₁ + 1) + (l₂ + 1)), (e i.castSucc).val = stageIndex l₁ i :=
    fun i => by simp [e, i.isLt.ne]
  have hπ : ∀ i, skipOne _ (π i) = e i.castSucc := fun i => Fin.ext (by
    have := stageIndex_ne_one l₁ i.val
    rw [skipOne_val, hidx]
    simp only [π, Equiv.coe_fn_mk]
    split_ifs <;> omega)
  have hidx0 : ∀ i : Fin (1 + (l₁ + 1) + (l₂ + 1)), stageIndex l₁ i = 0 → i.val = 0 := fun i h0 => by
    have := stageVertex_stageIndex l₁ i
    rwa [h0, show stageVertex l₁ 0 = 0 from rfl, eq_comm] at this
  -- the parents in the stage numbering
  have hkey : ∀ x y : Fin (1 + (l₁ + 1) + (l₂ + 1) + 1), (e x).val ≠ 0 →
      (e y).val = par (e x) → (starWithLeaf k₁ k₂).graph.Adj y x := by
    intro x y hx hy
    refine (adj_starWithLeaf k₁ k₂ y x).2 (Or.inl ?_)
    induction x using Fin.lastCases with
    | last =>
      rw [hlast, Fin.val_one, hleaf] at hy
      have hy0 : e y = e (Fin.castSucc ⟨0, by omega⟩) := Fin.ext (by rw [hy, hidx]; rfl)
      rw [e.injective hy0]
      simp [leafParent]
    | cast i =>
      rw [hidx] at hx
      have hi : i.val ≠ 0 := fun h0 => hx (by rw [h0]; rfl)
      rw [hidx, hpar i hi] at hy
      have hlt := starParent_lt (l₁ := l₁) hi
      have hy0 : e y = e (Fin.castSucc ⟨starParent l₁ i, by omega⟩) :=
        Fin.ext (by rw [hy, hidx])
      rw [e.injective hy0]
      simp [leafParent, i.isLt.ne, hi]
  obtain ⟨T', hT', hleaf0, hsame⟩ := (T.sublink e.toEmbedding).exists_reframe
    (fun i => h.orient (e i)) (Fin.last _) 0
  refine ⟨L.sublink e.toEmbedding, T', g, ⟨⟨?_, ?_⟩, hT', ?_, ?_⟩, ?_⟩
  · let c : Fin (1 + (l₁ + 1) + (l₂ + 1) + 1) ≃ Fin (2 + l₁ + l₂ + 2) := finCongr (by omega)
    refine h.tree.isChainedLink c.toEmbedding (fun a b hab => hab) (fun i hi => ?_)
      (fun i hi t => ?_) (c.trans e.symm) (fun i t => ?_) (isTree_starWithLeaf k₁ k₂)
      (fun i j hi hj => hkey _ _ ?_ ?_)
    · obtain ⟨hlt, -⟩ := h.tree (c i) hi
      exact ⟨⟨par (c i), lt_trans hlt i.isLt⟩, rfl⟩
    · rw [← hroot t]
      exact congrArg (fun a => L a t) (Fin.ext hi)
    · exact congrArg (fun a => L a t) (e.apply_symm_apply (c i))
    · exact fun e0 => hi (by simpa [c] using e0)
    · simpa using hj
  · refine Fin.lastCases ?_ fun i => ?_
    · rw [hleaf0]
      exact (Fin.append_right (fun a => (twoLegStar k₁ k₂).weight a) ![(0 : ℤ)] 0).symm
    · have hi : (e i.castSucc).val ≠ 1 := by rw [hidx]; exact stageIndex_ne_one _ _
      rw [Knot.Tube.corePair_congr (T := T) (T' := T') (i := e i.castSucc) (i' := i.castSucc)
        (hsame _ (Fin.castSucc_lt_last i).ne), h.framing _ hi, hidx, (hval i).1]
      exact (Fin.append_left (v := ![(0 : ℤ)]) _ i).symm
  · ext i j
    simp only [Link.linkingMatrix, Matrix.of_apply, Graph.linkingMatrix, Graph.deleteVertex,
      SimpleGraph.comap_adj,
      Fin.succAbove_last, Function.comp_apply, Link.sphereLinkingNumber_sublink]
    split_ifs with hij hadj
    · rfl
    · refine Eq.trans ?_ (if_pos hadj).symm
      simp only [Equiv.coe_toEmbedding, Fin.succAboveEmb_apply, Fin.succAbove_last]
      simp only [SimpleGraph.comap_adj, Fin.succAbove_last] at hadj
      rw [show i.castSucc = Fin.castAdd 1 i from rfl, show j.castSucc = Fin.castAdd 1 j from rfl,
        Graph.adj_attachChain_castAdd_castAdd, adj_twoLegStar] at hadj
      rcases hadj with ⟨hj, hji⟩ | ⟨hi, hij'⟩
      · have he : par (e j.castSucc) = (e i.castSucc).val := by rw [hidx, hidx, hpar j hj, hji]
        obtain ⟨hlt, -⟩ := h.tree (e j.castSucc) (by rw [hidx]; exact fun h0 => hj (hidx0 j h0))
        rw [h.tree.sphereLinkingNumber_eq (he ▸ hlt), if_pos he]
      · have he : par (e i.castSucc) = (e j.castSucc).val := by rw [hidx, hidx, hpar i hi, hij']
        obtain ⟨hlt, -⟩ := h.tree (e i.castSucc) (by rw [hidx]; exact fun h0 => hi (hidx0 i h0))
        rw [Link.sphereLinkingNumber_symm, h.tree.sphereLinkingNumber_eq (he ▸ hlt), if_pos he]
    · refine Eq.trans ?_ (if_neg hadj).symm
      simp only [Equiv.coe_toEmbedding, Fin.succAboveEmb_apply, Fin.succAbove_last]
      simp only [SimpleGraph.comap_adj, Fin.succAbove_last] at hadj
      rw [show i.castSucc = Fin.castAdd 1 i from rfl, show j.castSucc = Fin.castAdd 1 j from rfl,
        Graph.adj_attachChain_castAdd_castAdd, adj_twoLegStar, not_or] at hadj
      have hno : ∀ x y : Fin (1 + (l₁ + 1) + (l₂ + 1)),
          (e y.castSucc).val < (e x.castSucc).val →
          ¬(x.val ≠ 0 ∧ starParent l₁ x = y.val) → par (e x.castSucc) ≠ (e y.castSucc).val := by
        intro x y hlt hn hpe
        rw [hidx, hidx] at hlt hpe
        have hx : x.val ≠ 0 := by
          intro hx
          rw [hx] at hlt
          exact Nat.not_lt_zero _ hlt
        rw [hpar x hx] at hpe
        have := congrArg (stageVertex l₁) hpe
        rw [stageVertex_stageIndex, stageVertex_stageIndex] at this
        exact hn ⟨hx, this⟩
      rcases lt_trichotomy (e i.castSucc).val (e j.castSucc).val with hlt | heq | hgt
      · rw [h.tree.sphereLinkingNumber_eq hlt, if_neg (hno j i hlt hadj.1)]
      · exact absurd (Fin.castSucc_injective _ (e.injective (Fin.ext heq))) hij
      · rw [Link.sphereLinkingNumber_symm, h.tree.sphereLinkingNumber_eq hgt,
          if_neg (hno i j hgt hadj.2)]
  · have e0 : (fun i => p (skipOne _ i).val) ∘ π = 0 := funext fun i => by
      simp only [Function.comp_apply, hπ, hidx, (hval i).2.1, Pi.zero_apply]
    have e1 : (fun i => q (skipOne _ i).val) ∘ π = 1 := funext fun i => by
      simp only [Function.comp_apply, hπ, hidx, (hval i).2.2, Pi.one_apply]
    have := h.surgery.of_equiv
      (T'.sublink (Fin.succAboveEmb (Fin.last _))) π fun i x => by
      change T' ((Fin.last _).succAbove i) x = T (skipOne _ (π i)) x
      rw [hsame _ (Fin.succAbove_ne _ i), hπ, Fin.succAbove_last]
      rfl
    rwa [e0, e1] at this
  · have hc : ∀ J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        J.carrier = Set.range (J 0) := fun J => iSup_unique (fun a => Set.range (J a))
    rw [hc, hc, hK]
    change _ = g '' Set.range (L (e (Fin.last _)))
    rw [hlast]

end Plumbing

end
