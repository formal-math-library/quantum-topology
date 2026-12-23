import Canon.Lemmas.GroupTheory.CoxeterExtension.Edgeless
import Canon.Lemmas.GroupTheory.RightAngledCoxeter.FreeInvolutions
import Canon.Lemmas.Knot.Menasco.TreePair

/-!
# The tree of a free product of groups of order two

The Cayley graph of a free product of groups of order two is a tree, on which the extension by a
group permuting the factors acts, preserving or exchanging the two parities. A free abelian
group of rank two of elements preserving parity either fixes a vertex, or one of its nontrivial
elements fixes a vertex together with two of its neighbours.

## Main definitions

* `SimpleGraph.involutionTree`: the Cayley graph.

## Main results

* `SimpleGraph.exists_fixed_vertex_or_fixed_pair`: the alternative for `ℤ²`.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open SemidirectProduct

namespace SimpleGraph

variable (I : Type*)

/-- The parity of a generator is `-1`. -/
theorem parity_simple_bot (i : I) : (⊥ : SimpleGraph I).parity ((⊥ : SimpleGraph
    I).coxeterMatrix.toCoxeterSystem.simple i) = -1 := by
  simp [parity, colourSign]

/-- The Cayley graph of a free product of groups of order two. -/
def involutionTree : SimpleGraph (⊥ : SimpleGraph I).coxeterMatrix.Group where
  Adj g h := ∃ i, h = g * (⊥ : SimpleGraph I).coxeterMatrix.toCoxeterSystem.simple i
  symm := ⟨fun g h ⟨i, hi⟩ => ⟨i, by
    rw [hi, mul_assoc, CoxeterSystem.simple_mul_simple_self, mul_one]⟩⟩
  loopless := ⟨fun g ⟨i, hi⟩ => by
    have := congrArg (⊥ : SimpleGraph I).parity hi
    rw [map_mul, parity_simple_bot, left_eq_mul] at this
    exact absurd this (by decide)⟩

variable {I}

/-- The product of a list without two equal neighbours determines its first generator and is not
trivial. -/
theorem wordProd_bot_ne_one {l : List I} (h : l.IsChain (· ≠ ·)) (hne : l ≠ []) :
    (⊥ : SimpleGraph I).coxeterMatrix.toCoxeterSystem.wordProd l ≠ 1 :=
  CoxeterExtension.word_ne_one h hne

/-- The generators are pairwise different. -/
theorem simple_injective_bot : Function.Injective ((⊥ : SimpleGraph
    I).coxeterMatrix.toCoxeterSystem.simple) := by
  intro i j hij
  by_contra hne
  refine wordProd_bot_ne_one (l := [i, j]) (by simp [hne]) (by simp) ?_
  rw [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil,
    mul_one, hij, CoxeterSystem.simple_mul_simple_self]

/-- A walk multiplies its first vertex by the product of a list of the same length, which starts
with the label of the first step and has no two equal neighbours if no edge is repeated. -/
theorem exists_list_of_walk {g h : (⊥ : SimpleGraph I).coxeterMatrix.Group}
    (p : (involutionTree I).Walk g h) :
    ∃ l : List I, l.length = p.length ∧
      h = g * (⊥ : SimpleGraph I).coxeterMatrix.toCoxeterSystem.wordProd l ∧
      (∀ i ∈ l.head?, p.snd = g * (⊥ : SimpleGraph I).coxeterMatrix.toCoxeterSystem.simple i) ∧
          (p.IsTrail → l.IsChain (· ≠ ·)) := by
  induction p with
  | nil => exact ⟨[], rfl, by simp, by simp, fun _ => List.isChain_nil⟩
  | @cons u v w hadj p ih =>
    obtain ⟨i, hi⟩ := id hadj
    subst hi
    obtain ⟨l, hl, hw, hs, hc⟩ := ih
    refine ⟨i :: l, by simp [hl], by rw [hw, CoxeterSystem.wordProd_cons, mul_assoc],
      by simp, fun ht => ?_⟩
    rw [Walk.isTrail_cons] at ht
    refine List.isChain_cons.2 ⟨fun j hj hij => ht.2 ?_, hc ht.1⟩
    have hn : ¬p.Nil := fun hn => by
      rw [← Walk.length_eq_zero_iff] at hn
      simp [List.eq_nil_of_length_eq_zero (hl.trans hn)] at hj
    have := p.mk_start_snd_mem_edges hn
    rw [hs j hj, ← hij, mul_assoc, CoxeterSystem.simple_mul_simple_self, mul_one] at this
    rwa [Sym2.eq_swap]

/-- The Cayley graph of a free product of groups of order two is a tree. -/
theorem isTree_involutionTree : (involutionTree I).IsTree := by
  refine ⟨⟨fun g h => ?_⟩, ?_⟩
  · suffices ∀ w, (involutionTree I).Reachable g (g * w) by simpa using this (g⁻¹ * h)
    intro w
    induction w using
        (⊥ : SimpleGraph I).coxeterMatrix.toCoxeterSystem.simple_induction_left generalizing g with
    | one => rw [mul_one]
    | mul_simple_left w i ih =>
      rw [← mul_assoc]
      have hadj : (involutionTree I).Adj g (g * (⊥ : SimpleGraph
          I).coxeterMatrix.toCoxeterSystem.simple i) := ⟨i, rfl⟩
      exact hadj.reachable.trans (ih _)
  · intro v p hp
    obtain ⟨l, hl, hw, -, hc⟩ := exists_list_of_walk p
    refine wordProd_bot_ne_one (hc hp.isCircuit.isTrail) (fun e => ?_) ?_
    · have := hp.three_le_length
      rw [e, List.length_nil] at hl
      omega
    · simpa using hw

/-- If an automorphism of a tree fixes two vertices at distance at least two, it fixes a vertex
and two of its neighbours. -/
theorem IsTree.exists_fixed_neighbours {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {f : T →g T} (hf : Function.Injective f) {x y : V} (hx : f x = x) (hy : f y = y)
    (hne : x ≠ y) (hadj : ¬T.Adj x y) :
    ∃ a b c, T.Adj b a ∧ T.Adj b c ∧ a ≠ c ∧ f a = a ∧ f b = b ∧ f c = c := by
  classical
  obtain ⟨p, hp, -⟩ := hT.existsUnique_path x y
  have hlen : 2 ≤ p.length := by
    by_contra hcon
    rcases (show p.length = 0 ∨ p.length = 1 by omega) with h | h
    · exact hne (Walk.eq_of_length_eq_zero h)
    · exact hadj (Walk.adj_of_length_eq_one h)
  have he : (p.map f).copy hx hy = p :=
    (hT.existsUnique_path x y).unique (by simpa using hp.map hf) hp
  have hfix : ∀ k, f (p.getVert k) = p.getVert k := fun k => by
    conv_rhs => rw [← he, Walk.getVert_copy, Walk.getVert_map]
  refine ⟨p.getVert 0, p.getVert 1, p.getVert 2, (p.adj_getVert_succ (by omega)).symm,
    p.adj_getVert_succ (by omega), fun e => ?_, hfix 0, hfix 1, hfix 2⟩
  have := hp.getVert_injOn (show 0 ≤ p.length by omega) (show 2 ≤ p.length from hlen) e
  omega

variable {Q : Type*} [Group Q] [MulAction Q I]
  (hI : CoxeterExtension.IsInvariant Q (⊥ : SimpleGraph I))

/-- **The alternative for `ℤ²`.** Let a free abelian group of rank two act through elements
preserving parity on the tree of a free product of groups of order two. It is conjugate to its
image among the permutations of the factors, or a nontrivial element of it is conjugate to a
permutation fixing two factors. -/
theorem exists_fixed_vertex_or_fixed_pair
    (f : Multiplicative (ℤ × ℤ) →* CoxeterExtension.Ext hI)
    (hpar : ∀ q, (⊥ : SimpleGraph I).parity (f q).left = 1) :
    (∃ g, ∀ q, (inl g)⁻¹ * f q * inl g = inr (f q).right) ∨
      ∃ q g, q ≠ 1 ∧ (inl g)⁻¹ * f q * inl g = inr (f q).right ∧
        ∃ i j : I, i ≠ j ∧ (f q).right • i = i ∧ (f q).right • j = j := by
  set φ := CoxeterExtension.autHom hI
  let act : Multiplicative (ℤ × ℤ) → (⊥ : SimpleGraph I).coxeterMatrix.Group →
      (⊥ : SimpleGraph I).coxeterMatrix.Group := fun q g => (f q * inl g).left
  let _ : MulAction (Multiplicative (ℤ × ℤ)) (⊥ : SimpleGraph I).coxeterMatrix.Group :=
    { smul := act
      one_smul := fun g => by simp [act, HSMul.hSMul]
      mul_smul := fun q q' g => by simp [act, HSMul.hSMul, mul_assoc] }
  have hsmul : ∀ (q : Multiplicative (ℤ × ℤ)) (g : (⊥ : SimpleGraph I).coxeterMatrix.Group), q • g
      = (f q).left * φ (f q).right g := fun q g => by
    change (f q * inl g).left = _
    simp [φ]
  have hfix : ∀ (q : Multiplicative (ℤ × ℤ)) (g : (⊥ : SimpleGraph I).coxeterMatrix.Group), q • g =
      g → (inl g)⁻¹ * f q * inl g = inr (f q).right := fun q g hg => by
    rw [hsmul] at hg
    refine SemidirectProduct.ext ?_ (by simp)
    simp [mul_assoc, φ] at hg ⊢
    simp [hg]
  have hadj : ∀ (q : Multiplicative (ℤ × ℤ)) {x y : (⊥ : SimpleGraph I).coxeterMatrix.Group},
      (involutionTree I).Adj x y → (involutionTree I).Adj (q • x) (q • y) := by
    rintro q x y ⟨i, rfl⟩
    exact ⟨(f q).right • i, by simp [hsmul, φ, mul_assoc]⟩
  have hparity : ∀ (q : Multiplicative (ℤ × ℤ)) (g : (⊥ : SimpleGraph I).coxeterMatrix.Group), (⊥ :
      SimpleGraph I).parity (q • g) = (⊥ : SimpleGraph I).parity g :=
    fun q g => by rw [hsmul, map_mul, hpar, one_mul, parity_autHom]
  have hnotadj : ∀ (q : Multiplicative (ℤ × ℤ)) (g : (⊥ : SimpleGraph I).coxeterMatrix.Group),
      ¬(involutionTree I).Adj g (q • g) := by
    rintro q g ⟨i, hi⟩
    have := congrArg (⊥ : SimpleGraph I).parity hi
    rw [hparity, map_mul, parity_simple_bot, left_eq_mul] at this
    exact absurd this (by decide)
  have hpair : ∀ q : Multiplicative (ℤ × ℤ), q ≠ 1 → ∀ x y : (⊥ : SimpleGraph
      I).coxeterMatrix.Group, q • x = x →
      q • y = y → x ≠ y → ¬(involutionTree I).Adj x y →
      ∃ g, (inl g)⁻¹ * f q * inl g = inr (f q).right ∧
        ∃ i j : I, i ≠ j ∧ (f q).right • i = i ∧ (f q).right • j = j := by
    intro q _ x y hx hy hne hn
    obtain ⟨a, b, c, ⟨i, rfl⟩, ⟨j, rfl⟩, hac, ha, hb, hc⟩ :=
      isTree_involutionTree.exists_fixed_neighbours
        (f := ⟨(q • ·), fun {_ _} h => hadj q h⟩) (MulAction.injective q) hx hy hne hn
    have hsucc : ∀ k, q • (b * (⊥ : SimpleGraph I).coxeterMatrix.toCoxeterSystem.simple k) = b * (⊥
        : SimpleGraph I).coxeterMatrix.toCoxeterSystem.simple k → (f q).right • k = k := fun k hk
        => by
      apply simple_injective_bot
      rw [hsmul, map_mul, ← mul_assoc, ← hsmul, show q • b = b from hb, mul_right_inj] at hk
      simpa [φ] using hk
    exact ⟨b, hfix q b hb, i, j, fun e => hac (by rw [e]), hsucc i ha, hsucc j hc⟩
  by_cases hex : ∃ q : Multiplicative (ℤ × ℤ), q ≠ 1 ∧ ∃ g : (⊥ : SimpleGraph
      I).coxeterMatrix.Group, q • g = g
  · obtain ⟨q, hq, g, hg⟩ := hex
    by_cases hall : ∀ q' : Multiplicative (ℤ × ℤ), q' • g = g
    · exact Or.inl ⟨g, fun q' => hfix q' g (hall q')⟩
    obtain ⟨q', hq'⟩ := not_forall.1 hall
    have hg' : q • (q' • g) = q' • g := by rw [← mul_smul, mul_comm, mul_smul, hg]
    obtain ⟨g₀, h₀⟩ := hpair q hq g (q' • g) hg hg' (Ne.symm hq') (hnotadj q' g)
    exact Or.inr ⟨q, g₀, hq, h₀⟩
  exfalso
  let aut : Multiplicative (ℤ × ℤ) → (involutionTree I ≃g involutionTree I) := fun q =>
    { toEquiv := MulAction.toPerm q
      map_rel_iff' := fun {x y} => ⟨fun h => by
        simpa using hadj q⁻¹ (x := q • x) (y := q • y) h, fun h => hadj q h⟩ }
  let a : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (1, 0)
  let b : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (0, 1)
  rcases Knot.Menasco.exists_axis_or_fixed_sq isTree_involutionTree (aut a) with
    ⟨x, hx⟩ | ⟨l, n, hl, hn, ha⟩
  · exact hex ⟨a * a, by decide, x, by rw [mul_smul]; exact hx⟩
  obtain ⟨c, hb⟩ := hl.exists_shift isTree_involutionTree hn ha (aut b) fun x => by
    change a • b • x = b • a • x
    rw [smul_smul, smul_smul, mul_comm]
  have hpow : ∀ (q : Multiplicative (ℤ × ℤ)) (d : ℤ), (∀ i, q • l i = l (i + d)) →
      ∀ m i : ℤ, q ^ m • l i = l (i + m * d) := by
    intro q d hq m
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih =>
      intro i
      rw [zpow_add_one, mul_smul, hq, ih]
      exact congrArg l (by ring)
    | pred m ih =>
      intro i
      rw [zpow_sub_one, mul_smul, show q⁻¹ • l i = l (i - d) by
        rw [inv_smul_eq_iff, hq, sub_add_cancel], ih]
      exact congrArg l (by ring)
  refine hex ⟨a ^ c * b ^ (-(n : ℤ)), fun e => ?_, l 0, ?_⟩
  · have := congrArg (fun z => (Multiplicative.toAdd z).2) e
    simp [a, b] at this
    omega
  · rw [mul_smul, hpow b c hb, hpow a n ha]
    exact congrArg l (by ring)

end SimpleGraph
