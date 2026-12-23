/-
Abelian subgroups that do not embed in the integers and the planes that they translate.
-/
import Canon.Lemmas.Knot.Menasco.CoverTree
import Canon.Lemmas.Knot.Menasco.GridFacial
import Canon.Lemmas.Knot.Menasco.TreePair

/-!
# Abelian subgroups commute with a diagonal

The cover of a square complex lies in the product of its two trees.  So an abelian group without
involutions that acts freely on it and does not embed in the integers translates a plane of
squares.  Over a prime alternating diagram that is no necklace of bigons all vertices of the
plane are facial in one way, hence the plane is invariant under one diagonal step, and the group
commutes with a conjugate of the loop round an arc.

## Main results

* `Knot.Menasco.ArcData.exists_commute_diagonal`: an abelian subgroup commutes with a conjugate
  of a diagonal.
-/

namespace Knot.Menasco

open SimpleGraph

namespace DepthTree

variable {T : Type*} (D : DepthTree T)

/-- The graph of a tree with a root. -/
def graph : SimpleGraph T where
  Adj := D.Adj
  symm := ⟨fun _ _ h => D.symm h⟩
  loopless := ⟨fun x h => by rcases D.step h with e | e <;> omega⟩

/-- A tree with a root is a tree. -/
theorem isTree_graph : D.graph.IsTree := by
  classical
  have hreach : ∀ x, D.graph.Reachable x D.root := fun x => by
    induction h : D.depth x generalizing x with
    | zero => rw [D.eq_root h]
    | succ n ih =>
      obtain ⟨y, hxy, hy⟩ := D.exists_lower (x := x) (by omega)
      exact (Adj.reachable (G := D.graph) hxy).trans (ih y (by omega))
  have : Nonempty T := ⟨D.root⟩
  refine ⟨⟨fun x y => (hreach x).trans (hreach y).symm⟩, fun v c hc => ?_⟩
  obtain ⟨u, hu, hmax⟩ := c.support.toFinset.exists_max_image D.depth ⟨v, by simp⟩
  rw [List.mem_toFinset] at hu
  have hc' := hc.rotate hu
  have hd : ∀ z ∈ (c.rotate u hu).support, D.depth z ≤ D.depth u := fun z hz =>
    hmax z (by rw [List.mem_toFinset]; exact (Walk.mem_support_rotate_iff c u hu).1 hz)
  have h1 : D.Adj u (c.rotate u hu).snd := Walk.adj_snd hc'.not_nil
  have h2 : D.Adj u (c.rotate u hu).penultimate := D.symm (Walk.adj_penultimate hc'.not_nil)
  refine hc'.snd_ne_penultimate (D.lower_unique h1 h2 ?_ ?_)
  · rcases D.step h1 with e | e
    · have := hd (c.rotate u hu).snd (Walk.getVert_mem_support _ 1)
      omega
    · omega
  · rcases D.step h2 with e | e
    · have := hd (c.rotate u hu).penultimate (Walk.getVert_mem_support _ _)
      omega
    · omega

end DepthTree

namespace SquareData

variable {H V K : Type*} (S : SquareData H V K)

/-- A word without its leading white letters. -/
def dropWhite {H V : Type*} : List (H ⊕ V) → List (H ⊕ V)
  | .inl _ :: w => dropWhite w
  | w => w

/-- A white move keeps the word without its leading white letters. -/
theorem dropWhite_stepH (a : H) (w : List (H ⊕ V)) : dropWhite (stepH a w) = dropWhite w := by
  rcases w with _ | ⟨a' | b', v⟩ <;> simp only [stepH]
  · rfl
  · split <;> rfl
  · rfl

/-- A path followed twice, back and forth. -/
theorem walkTo_reverse (l : List (H ⊕ V)) (w : S.Vertex) :
    S.walkTo l.reverse (S.walkTo l w) = w := by
  have happ : ∀ (l l' : List (H ⊕ V)) (w : S.Vertex),
      S.walkTo (l ++ l') w = S.walkTo l (S.walkTo l' w) := by
    intro l l' w
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.cons_append, walkTo, ih]; rfl
  induction l generalizing w with
  | nil => rfl
  | cons x l ih =>
    rw [List.reverse_cons, happ]
    simp only [walkTo, S.step_step, ih]

/-- A symmetry of the cover commuting with the edges takes a vertex over the base to the base. -/
theorem exists_symmetry {w : S.Vertex} (hw : S.vside w = false) :
    ∃ f : S.Vertex → S.Vertex, (∀ x u, f (S.step x u) = S.step x (f u)) ∧ f w = S.base ∧
      Function.Injective f := by
  set t := S.walkTo w.1.reverse S.base
  have ht : S.vside t = false := by
    rw [S.vside_walkTo _ rfl, ← hw]
    show wordSide w.1.reverse = wordSide w.1
    have key : ∀ l : List (H ⊕ V), wordSide l = decide (l.length % 2 = 1) := by
      intro l
      induction l with
      | nil => rfl
      | cons x l ih =>
        simp only [wordSide, ih, List.length_cons]
        rcases Nat.mod_two_eq_zero_or_one l.length with h | h <;>
          simp [Nat.add_mod, h]
    rw [key, key, List.length_reverse]
  have hf : ∀ x u, S.translate t (S.step x u) = S.step x (S.translate t u) :=
    S.translate_step ht
  have hwalk : ∀ (l : List (H ⊕ V)) u, S.translate t (S.walkTo l u) =
      S.walkTo l (S.translate t u) := by
    intro l u
    induction l with
    | nil => rfl
    | cons x l ih => rw [walkTo, hf, ih]; rfl
  have hfw : S.translate t w = S.base := by
    have : S.walkTo w.1 t = S.base := by
      have := S.walkTo_reverse w.1.reverse S.base
      rwa [List.reverse_reverse] at this
    exact this
  refine ⟨S.translate t, hf, hfw, ?_⟩
  have hinv : ∀ u, S.translate w (S.translate t u) = u := by
    intro u
    rw [S.eq_walkTo_of_commute (f := fun u => S.translate w (S.translate t u))
      (fun x u => by simp only [hf, S.translate_step hw]) u]
    have : S.translate w (S.translate t S.base) = S.base := by
      show S.walkTo t.1 w = S.base
      have h1 : S.translate w (S.walkTo w.1.reverse S.base) = S.walkTo w.1.reverse w := by
        generalize w.1.reverse = l
        induction l with
        | nil => rfl
        | cons x l ih => rw [walkTo, S.translate_step hw, ih]; rfl
      refine h1.trans ?_
      conv_lhs => arg 3; rw [← show S.walkTo w.1 S.base = w from Subtype.ext (S.walkTo_base w.2)]
      exact S.walkTo_reverse _ _
    rw [this]
    exact Subtype.ext (S.walkTo_base u.2)
  exact Function.LeftInverse.injective hinv

/-- A vertex is determined by its images in the two trees. -/
theorem eq_of_mk_eq [Nonempty V] {w w' : S.Vertex}
    (hW : (Quot.mk _ w : S.WhiteTree) = Quot.mk _ w')
    (hB : (Quot.mk _ w : S.BlackTree) = Quot.mk _ w') : w = w' := by
  have hmapW : ∀ f : S.Vertex → S.Vertex, (∀ x u, f (S.step x u) = S.step x (f u)) →
      (Quot.mk _ (f w) : S.WhiteTree) = Quot.mk _ (f w') := fun f hf =>
    congrArg (Quot.map f fun u u' ⟨b, e⟩ => ⟨b, by rw [← e, hf]⟩) hW
  have hmapB : ∀ f : S.Vertex → S.Vertex, (∀ x u, f (S.step x u) = S.step x (f u)) →
      (Quot.mk _ (f w) : S.BlackTree) = Quot.mk _ (f w') := fun f hf =>
    congrArg (Quot.map f fun u u' ⟨a, e⟩ => ⟨a, by rw [← e, hf]⟩) hB
  cases hv : S.vside w with
  | false =>
    obtain ⟨f, hf, hfw, hinj⟩ := S.exists_symmetry hv
    refine hinj (hfw.trans (S.eq_base_of_mk_eq ?_ ?_).symm)
    · rw [← hmapW f hf, hfw]
    · rw [← hmapB f hf, hfw]
  | true =>
    obtain ⟨b⟩ := ‹Nonempty V›
    obtain ⟨f, hf, hfw, hinj⟩ := S.exists_symmetry (w := S.step (.inr b) w)
      (by rw [vside_step, hv]; rfl)
    have e : f w = S.step (.inr b) S.base := by
      rw [← hfw, hf, S.step_step]
    refine hinj ?_
    have h1 : numWhite (f w').1 = numWhite (f w).1 :=
      (congrArg S.whiteTree.depth (hmapW f hf)).symm
    have h2 : dropWhite (f w').1 = dropWhite (f w).1 := (congrArg
      (Quot.lift (fun u : S.Vertex => dropWhite u.1) fun u u' ⟨a, h⟩ => by
        rw [← h]
        exact (dropWhite_stepH a u.1).symm) (hmapB f hf)).symm
    rw [e] at h1 h2 ⊢
    refine Subtype.ext (Eq.symm ?_)
    change numWhite _ = 0 at h1
    change dropWhite _ = [Sum.inr b] at h2
    show (f w').1 = [Sum.inr b]
    revert h1 h2
    generalize (f w').1 = u
    rcases u with _ | ⟨a | b', v⟩ <;> simp [numWhite, dropWhite]

/-- The cover in the product of its two trees. -/
noncomputable def treePair [Nonempty V] : TreePair S.Vertex S.WhiteTree S.BlackTree where
  Γ₁ := S.whiteTree.graph
  Γ₂ := S.blackTree.graph
  isTree₁ := S.whiteTree.isTree_graph
  isTree₂ := S.blackTree.isTree_graph
  p₁ := Quot.mk _
  p₂ := Quot.mk _
  surjective₁ := Quot.exists_rep
  surjective₂ := Quot.exists_rep
  eq_of_eq := S.eq_of_mk_eq
  E₁ w w' := ∃ a, S.step (.inl a) w = w'
  E₂ w w' := ∃ b, S.step (.inr b) w = w'
  symm₁ := fun ⟨a, h⟩ => ⟨a, by rw [← h, S.step_step]⟩
  symm₂ := fun ⟨b, h⟩ => ⟨b, by rw [← h, S.step_step]⟩
  adj₁ {x y} := fun ⟨a, h⟩ => ⟨⟨x, a, rfl, congrArg _ h⟩, Quot.sound ⟨a, h⟩⟩
  adj₂ {x y} := fun ⟨b, h⟩ => ⟨⟨x, b, rfl, congrArg _ h⟩, Quot.sound ⟨b, h⟩⟩
  exists₁ := fun ⟨w, a, h, h'⟩ => ⟨w, _, ⟨a, rfl⟩, h, h'⟩
  exists₂ := fun ⟨w, b, h, h'⟩ => ⟨w, _, ⟨b, rfl⟩, h, h'⟩
  connected₁ {x y} h := by
    induction Quot.eqvGen_exact h with
    | rel u v e => exact .single e
    | refl u => exact .refl
    | symm u v _ ih =>
      have : Std.Symm fun w w' : S.Vertex => ∃ a, S.step (.inl a) w = w' :=
        ⟨fun _ _ ⟨a, e⟩ => ⟨a, by rw [← e, S.step_step]⟩⟩
      exact Relation.ReflTransGen.stdSymm.symm _ _ (ih (Quot.eqvGen_sound ‹_›))
    | trans u v z h1 h2 ih1 ih2 =>
      exact (ih1 (Quot.eqvGen_sound h1)).trans (ih2 (Quot.eqvGen_sound h2))
  connected₂ {x y} h := by
    induction Quot.eqvGen_exact h with
    | rel u v e => exact .single e
    | refl u => exact .refl
    | symm u v _ ih =>
      have : Std.Symm fun w w' : S.Vertex => ∃ b, S.step (.inr b) w = w' :=
        ⟨fun _ _ ⟨b, e⟩ => ⟨b, by rw [← e, S.step_step]⟩⟩
      exact Relation.ReflTransGen.stdSymm.symm _ _ (ih (Quot.eqvGen_sound ‹_›))
    | trans u v z h1 h2 ih1 ih2 =>
      exact (ih1 (Quot.eqvGen_sound h1)).trans (ih2 (Quot.eqvGen_sound h2))

/-- Four edges that close up bound a square. -/
theorem exists_corner {w : S.Vertex} {a a' : H} {b b' : V}
    (h : S.step (.inr b') (S.step (.inl a) w) = S.step (.inl a') (S.step (.inr b) w)) :
    ∃ k, S.side k = S.vside w ∧ S.wh k = a ∧ S.bl k = b ∧ S.wh (S.nb k) = a' ∧
      S.bl (S.nw k) = b' := by
  -- the same at the base
  have atBase : ∀ a a' b b', S.step (.inr b') (S.step (.inl a) S.base) =
      S.step (.inl a') (S.step (.inr b) S.base) → ∃ k, S.side k = true ∧ S.wh k = a ∧
        S.bl k = b' ∧ S.wh (S.nb k) = a' ∧ S.bl (S.nw k) = b := by
    intro a a' b b' h
    have h' : S.stepV b' [Sum.inl a] = [Sum.inl a', Sum.inr b] := congrArg Subtype.val h
    cases hc : S.corner (wordSide ([Sum.inl a] : List (H ⊕ V))) a b' with
    | none => simp [stepV, hc] at h'
    | some k =>
      obtain ⟨hs, ha, hb⟩ := S.of_corner_eq_some hc
      simp only [stepV, hc, List.cons.injEq, Sum.inl.injEq, Sum.inr.injEq, and_true] at h'
      exact ⟨k, hs, ha, hb, h'.1, h'.2⟩
  cases hv : S.vside w with
  | false =>
    obtain ⟨f, hf, hfw, -⟩ := S.exists_symmetry hv
    have h' := congrArg f h
    simp only [hf, hfw] at h'
    obtain ⟨k, hs, ha, hb, ha', hb'⟩ := atBase _ _ _ _ h'
    refine ⟨S.nw k, by rw [S.side_nw, hs]; rfl, by rw [S.wh_nw, ha], hb', ?_,
      by rw [S.nw_nw, hb]⟩
    rw [S.nb_nw, S.wh_nw, ha']
  | true =>
    obtain ⟨f, hf, hfw, -⟩ := S.exists_symmetry (w := S.step (.inl a) w)
      (by rw [vside_step, hv]; rfl)
    have hw : f w = S.step (.inl a) S.base := by rw [← hfw, hf, S.step_step]
    have h' := congrArg f h
    simp only [hf, hw, S.step_step] at h'
    obtain ⟨k, hs, ha, hb, ha', hb'⟩ := atBase a a' b' b (by rw [h', S.step_step])
    exact ⟨k, hs, ha, hb, ha', hb'⟩

end SquareData

namespace ArcData

variable {H V K : Type*} (S : ArcData H V K) [Finite K]

omit [Finite K] in
/-- Where all vertices of a plane are facial alike, a group translating the plane commutes with a
diagonal. -/
theorem commute_of_isNE {A : Type*} [Group A] {q : H ⊕ V → A}
    (hq : S.toSquareData.IsSquareRelation q) {w : ℤ → ℤ → S.Vertex} {G : Grid S}
    (hside : ∀ i j, S.side (G.sq i j) = S.vside (w i j))
    (hH : ∀ i j, S.step (.inl (S.wh (G.sq i j))) (w i j) = w (i + 1) j)
    (hV : ∀ i j, S.step (.inr (S.bl (G.sq i j))) (w i j) = w i (j + 1))
    (hNE : ∀ i j, G.IsNE i j) {a : A} {x y : ℤ}
    (ha : ∀ i j, SquareData.value q (w (i + x) (j + y)).1 = a * SquareData.value q (w i j).1)
    (h0 : S.vside (w 0 0) = false) :
    Commute a (SquareData.value q (w 0 0).1 * (q (.inl (S.wh (S.nw (G.sq 0 0)))) *
      (q (.inr (S.bl (S.nw (G.sq 0 0)))))⁻¹) * (SquareData.value q (w 0 0).1)⁻¹) := by
  set val : ℤ → ℤ → A := fun i j => SquareData.value q (w i j).1
  have hper : ∀ i j, G.sq (i + 1) (j + 1) = G.sq i j := fun i j => by
    have := hNE (i + 1) (j + 1)
    simpa [Grid.IsNE] using this.symm
  -- the letters of a row and of a column
  let cH : ℤ → ℤ → A := fun i j =>
    if S.side (G.sq i j) then (q (.inl (S.wh (G.sq i j))))⁻¹ else q (.inl (S.wh (G.sq i j)))
  let cV : ℤ → ℤ → A := fun i j =>
    if S.side (G.sq i j) then (q (.inr (S.bl (G.sq i j))))⁻¹ else q (.inr (S.bl (G.sq i j)))
  have hvH : ∀ i j, val (i + 1) j = val i j * cH i j := fun i j => by
    simp only [val, ← hH i j, S.value_step hq, cH, hside]
  have hvV : ∀ i j, val i (j + 1) = val i j * cV i j := fun i j => by
    simp only [val, ← hV i j, S.value_step hq, cV, hside]
  set g := val 1 1 * (val 0 0)⁻¹ with hg
  have key : ∀ i j, val (i + 1) (j + 1) = g * val i j := by
    have hcH : ∀ i j, cH (i + 1) (j + 1) = cH i j := fun i j => by simp only [cH, hper]
    have hcV : ∀ i j, cV (i + 1) (j + 1) = cV i j := fun i j => by simp only [cV, hper]
    have hrow : ∀ i, val (i + 1) (0 + 1) = g * val i 0 := fun i => by
      induction i with
      | zero => simp [hg]
      | succ n ih => rw [hvH ((n : ℤ) + 1) (0 + 1), hvH (n : ℤ) 0, hcH, ih, mul_assoc]
      | pred n ih =>
        have e1 := hvH (-n - 1 + 1) (0 + 1)
        have e2 := hvH (-n - 1) 0
        rw [hcH] at e1
        simp only [sub_add_cancel] at e1 e2 ih ⊢
        rw [e1, e2, ← mul_assoc] at ih
        exact mul_right_cancel ih
    intro i j
    induction j with
    | zero => exact hrow i
    | succ n ih => rw [hvV (i + 1) ((n : ℤ) + 1), hvV i (n : ℤ), hcV, ih, mul_assoc]
    | pred n ih =>
      have e1 := hvV (i + 1) (-n - 1 + 1)
      have e2 := hvV i (-n - 1)
      rw [hcV] at e1
      simp only [sub_add_cancel] at e1 e2 ih ⊢
      rw [e1, e2, ← mul_assoc] at ih
      exact mul_right_cancel ih
  have hs0 : S.side (G.sq 0 0) = false := by rw [hside, h0]
  have h11 : val 1 1 = val 0 0 *
      (q (.inl (S.wh (G.sq 0 0))) * (q (.inr (S.bl (S.nw (G.sq 0 0)))))⁻¹) := by
    have e1 := hvH 0 0
    have e2 := hvV 1 0
    have hs1 := G.side_right 0 0
    have hb1 := G.bl_right 0 0
    simp only [zero_add, hs0, Bool.not_false] at e1 e2 hs1 hb1
    rw [e2, e1]
    simp only [cH, cV, hs0, hs1, Bool.false_eq_true, if_false, if_true, hb1]
    group
  rw [S.wh_nw, show SquareData.value q (w 0 0).1 = val 0 0 from rfl, ← h11, ← hg]
  show a * g = g * a
  have e2 := key x y
  have e1 : val (x + 1) (y + 1) = a * val 1 1 := by
    rw [add_comm x, add_comm y]
    exact ha 1 1
  have e3 : val x y = a * val 0 0 := by
    have := ha 0 0
    rwa [zero_add, zero_add] at this
  rw [e1, e3] at e2
  rw [hg, ← mul_assoc, e2, hg]
  group

variable [Nonempty V]

/-- **Abelian subgroups commute with a diagonal.**  Let a group act on the cover, commuting with
the edges, freely, and multiplying values on the left, over a diagram that is no necklace of
bigons.  A commutative subgroup without involutions that does not embed in the integers commutes
with a conjugate of the value of two edges at a corner. -/
theorem exists_commute_diagonal (hN : ¬S.IsNecklace) {G : Type*} [Group G]
    [MulAction G S.Vertex] (hG : ∀ (g : G) x (w : S.Vertex), g • S.step x w = S.step x (g • w))
    (hfree : ∀ g : G, g • S.base = S.base → g = 1) {q : H ⊕ V → G}
    (hq : S.toSquareData.IsSquareRelation q)
    (hval : ∀ (g : G) (w : S.Vertex),
      SquareData.value q (g • w).1 = g * SquareData.value q w.1)
    (A : Subgroup G) [IsMulCommutative A] (hsq : ∀ a ∈ A, a * a = 1 → a = 1)
    (hrank : ∀ τ : A →* Multiplicative ℤ, ¬Function.Injective τ) :
    ∃ (g : G) (k : K),
      ∀ a ∈ A, Commute a (g * (q (.inl (S.wh k)) * (q (.inr (S.bl k)))⁻¹) * g⁻¹) := by
  let : CommGroup A := { (inferInstance : Group A) with mul_comm := mul_comm' }
  have hfree' : ∀ (a : A) (u : S.Vertex), a • u = u → a = 1 := by
    intro a u h
    change (a : G) • u = u at h
    refine Subtype.ext (hfree a ?_)
    have hwalk : ∀ l (t : S.Vertex), (a : G) • S.walkTo l t = S.walkTo l ((a : G) • t) := by
      intro l t
      induction l with
      | nil => rfl
      | cons x l ih => rw [SquareData.walkTo, hG, ih]; rfl
    have e := hwalk u.1.reverse u
    rw [h] at e
    have hu : S.walkTo u.1.reverse u = S.base := by
      conv_lhs => arg 3; rw [← show S.walkTo u.1 S.base = u from
        Subtype.ext (S.walkTo_base u.2)]
      exact S.toSquareData.walkTo_reverse _ _
    rwa [hu] at e
  obtain ⟨w, τ₁, τ₂, hE₁, hE₂, hne₁, hne₂, heq⟩ := S.toSquareData.treePair.exists_plane
    (A := A) ⟨fun a x y ⟨c, e⟩ => ⟨c, by rw [← e]; exact (hG _ _ _).symm⟩,
      fun a x y ⟨c, e⟩ => ⟨c, by rw [← e]; exact (hG _ _ _).symm⟩⟩ hfree'
    (fun a ha => Subtype.ext (hsq a a.2 (congrArg Subtype.val ha))) hrank
  -- start over the base vertex
  obtain ⟨d, hd⟩ : ∃ d : ℤ, S.vside (w d 0) = false := by
    obtain ⟨c, e⟩ := hE₁ 0 0
    cases h : S.vside (w 0 0)
    · exact ⟨0, h⟩
    · exact ⟨0 + 1, by rw [← e, S.vside_step, h]; rfl⟩
  choose h hh using fun i j : ℤ => hE₁ (i + d) j
  choose v hv using fun i j : ℤ => hE₂ (i + d) j
  have hcorner : ∀ i j, ∃ k, S.side k = S.vside (w (i + d) j) ∧ S.wh k = h i j ∧ S.bl k = v i j ∧
      S.wh (S.nb k) = h i (j + 1) ∧ S.bl (S.nw k) = v (i + 1) j := fun i j =>
    S.toSquareData.exists_corner (by
      rw [hh, hv, show i + d + 1 = i + 1 + d by ring, hv, ← add_right_comm i d 1, hh])
  choose sq hside hwh hbl hwh' hbl' using hcorner
  let P : Grid S :=
    { sq := sq
      side_right := fun i j => by
        rw [hside, hside, show i + 1 + d = i + d + 1 by ring, ← hh, S.vside_step]
      side_up := fun i j => by rw [hside, hside, ← hv, S.vside_step]
      bl_right := fun i j => by rw [hbl, hbl']
      wh_up := fun i j => by rw [hwh, hwh']
      wh_ne := fun i j e => by
        rw [hwh, hwh] at e
        refine hne₁ (i + d + 1) j ?_
        rw [add_sub_cancel_right, show i + d + 1 + 1 = i + 1 + d + 1 by ring, ← hh, e,
          show i + 1 + d = i + d + 1 by ring, ← hh, S.step_step]
      bl_ne := fun i j e => by
        rw [hbl, hbl] at e
        refine hne₂ (i + d) (j + 1) ?_
        rw [add_sub_cancel_right, ← hv, e, ← hv, S.step_step] }
  have hH : ∀ i j, S.step (.inl (S.wh (P.sq i j))) (w (i + d) j) = w (i + 1 + d) j := fun i j => by
    rw [show i + 1 + d = i + d + 1 by ring, ← hh, ← hwh]
  have hV : ∀ i j, S.step (.inr (S.bl (P.sq i j))) (w (i + d) j) = w (i + d) (j + 1) :=
    fun i j => by rw [← hv, ← hbl]
  have hval' : ∀ (a : A) i j,
      SquareData.value q (w (i + (τ₁ a).toAdd) (j + (τ₂ a).toAdd)).1 =
        a * SquareData.value q (w i j).1 := fun a i j => by
    rw [← heq]
    exact hval a _
  have h0 : S.vside (w (0 + d) 0) = false := by rwa [zero_add]
  rcases P.forall_isNE_or_forall_isNW hN with hNE | hNW
  · exact ⟨SquareData.value q (w (0 + d) 0).1, S.nw (P.sq 0 0), fun a ha =>
      S.commute_of_isNE hq (w := fun i j => w (i + d) j) (G := P) hside hH hV hNE
        (x := (τ₁ ⟨a, ha⟩).toAdd) (y := (τ₂ ⟨a, ha⟩).toAdd)
        (fun i j => by rw [add_right_comm]; exact hval' ⟨a, ha⟩ _ _) h0⟩
  · -- reflect the plane
    refine ⟨SquareData.value q (w (0 + d) 0).1, S.nw (P.mirror.sq 0 0), fun a ha => ?_⟩
    have := S.commute_of_isNE hq (w := fun i j => w (-i + d) j) (G := P.mirror) (a := a)
      (x := -(τ₁ ⟨a, ha⟩).toAdd) (y := (τ₂ ⟨a, ha⟩).toAdd) ?_ ?_ ?_ ?_ ?_ (by simpa using h0)
    · simpa using this
    · intro i j
      rw [Grid.mirror_sq, S.side_nw, hside, ← S.vside_step (.inl (S.wh (P.sq (-i - 1) j))), hH]
      congr 2
      ring
    · intro i j
      have := congrArg (S.step (.inl (S.wh (P.sq (-i - 1) j)))) (hH (-i - 1) j)
      rw [S.step_step] at this
      rw [Grid.mirror_sq, S.wh_nw, show -(i + 1) + d = -i - 1 + d by ring, this]
      congr 2
      ring
    · intro i j
      rw [Grid.mirror_sq, ← P.bl_right, show -i - 1 + 1 = -i by ring]
      exact hV (-i) j
    · intro i j
      rw [Grid.isNE_mirror]
      exact hNW _ _
    · intro i j
      refine (congrArg (fun u : S.Vertex => SquareData.value q u.1) ?_).trans (hval' ⟨a, ha⟩ (-i + d) j)
      congr 1
      ring

end ArcData

end Knot.Menasco
