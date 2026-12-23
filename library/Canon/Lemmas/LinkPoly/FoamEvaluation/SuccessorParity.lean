import Canon.Lemmas.Perm.CycleCount
import Canon.Lemmas.Perm.CycleImage
import Canon.Lemmas.Perm.SwapCycles
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Nat.Even

/-!
# Successor permutations of arcs and the parity of their number of cycles

A family of oriented edges in which every end point is the start of exactly one edge and the end
of exactly one edge has a successor permutation, whose cycles are the connected components of the
family.  The circles of a coloured foam along which three pigment classes meet are of this form.

* `GlFoam.exists_successor_perm`: the successor permutation exists.
* `GlFoam.sameCycle_iff_eqvGen_meet`: its cycles are the classes of edges with a common end point.
* `GlFoam.card_quot_meet_eq_card_cycles`: so the components are as many as the cycles.
* `Equiv.Perm.even_card_cycles_mul_involution`: composing with an involution that moves `2 * k`
  points changes the number of cycles by `k` modulo `2`.
* `GlFoam.even_card_cycles_of_sum_equiv`: if two pairs of families of directed circles over one
  set of vertices have the same edges, the four families have an even number of circles;
  this is the form used for the effect of a Kempe move on positive circles.
-/

namespace Equiv.Perm

variable {α β : Type*}

/-- For an involution `τ` moving `2 * k` points, the cycle numbers of `f * τ` and of `f` differ
by `k` modulo two. -/
theorem even_card_cycles_mul_involution [Finite α] (f τ : Perm α) (hτ : Function.Involutive τ)
    {k : ℕ} (hk : Nat.card {x // τ x ≠ x} = 2 * k) :
    Even (Nat.card (Quotient (SameCycle.setoid (f * τ))) +
      Nat.card (Quotient (SameCycle.setoid f)) + k) := by
  classical
  cases nonempty_fintype α
  induction k generalizing τ with
  | zero =>
    have h1 : τ = 1 := by
      ext x
      by_contra hx
      have : IsEmpty {x // τ x ≠ x} := Finite.card_eq_zero_iff.1 (by simpa using hk)
      exact this.false ⟨x, hx⟩
    subst h1
    simp only [mul_one, add_zero]
    exact Even.add_self _
  | succ k ih =>
    obtain ⟨⟨x, hx⟩⟩ : Nonempty {x // τ x ≠ x} := (Nat.card_pos_iff.1 (by omega)).1
    have hxy : x ≠ τ x := Ne.symm hx
    let τ' : Perm α := τ * swap x (τ x)
    have hl : τ' x = x := by simp [τ', hτ x]
    have hr : τ' (τ x) = τ x := by simp [τ']
    have ho : ∀ z, z ≠ x → z ≠ τ x → τ' z = τ z := fun z h1 h2 => by
      simp [τ', swap_apply_of_ne_of_ne h1 h2]
    have hτ' : Function.Involutive τ' := by
      intro z
      by_cases h1 : z = x
      · rw [h1, hl, hl]
      by_cases h2 : z = τ x
      · rw [h2, hr, hr]
      rw [ho z h1 h2, ho _ (fun h => h2 (by rw [← h, hτ z])) (fun h => h1 (τ.injective h)),
        hτ z]
    have hmoved : (Finset.univ.filter fun z => τ' z ≠ z) =
        (Finset.univ.filter fun z => τ z ≠ z) \ {x, τ x} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      by_cases h1 : z = x
      · simp [h1, hl]
      by_cases h2 : z = τ x
      · simp [h2, hr]
      simp [ho z h1 h2, h1, h2]
    have hsub : ({x, τ x} : Finset α) ⊆ Finset.univ.filter fun z => τ z ≠ z := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · simp [hx]
      · simp [hτ x, hxy]
    have hk' : Nat.card {z // τ' z ≠ z} = 2 * k := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hk ⊢
      rw [hmoved, Finset.card_sdiff_of_subset hsub, hk, Finset.card_pair hxy]
      omega
    have hmul : f * τ = (f * τ') * swap x (τ x) := by simp [τ', mul_assoc]
    obtain ⟨r, hr'⟩ := ih τ' hτ' hk'
    rw [hmul]
    by_cases hs : (f * τ').SameCycle x (τ x)
    · exact ⟨r + 1, by rw [card_cycles_mul_swap_of_sameCycle _ hs hxy]; omega⟩
    · have := card_cycles_mul_swap_of_not_sameCycle _ hs
      exact ⟨r, by omega⟩

/-- The cycles of `f ⊕ g` are those of `f` and those of `g`. -/
theorem card_cycles_sumCongr [Finite α] [Finite β] (f : Perm α) (g : Perm β) :
    Nat.card (Quotient (SameCycle.setoid (sumCongr f g))) =
      Nat.card (Quotient (SameCycle.setoid f)) + Nat.card (Quotient (SameCycle.setoid g)) := by
  rw [← Nat.card_sum]
  let R : α ⊕ β → α ⊕ β → Prop := Sum.LiftRel f.SameCycle g.SameCycle
  have hR : Equivalence R := by
    refine ⟨fun x => ?_, fun h => ?_, fun h h' => ?_⟩
    · cases x <;> constructor <;> exact .refl _ _
    · cases h <;> constructor <;> exact SameCycle.symm (by assumption)
    · cases h <;> cases h' <;> constructor <;> exact SameCycle.trans (by assumption) (by assumption)
  have key : ∀ x y, (sumCongr f g).SameCycle x y ↔ R x y := by
    intro x y
    constructor
    · refine SameCycle.rel_of_forall_rel_apply hR fun a => ?_
      cases a <;> constructor <;> exact sameCycle_apply_right.2 (.refl _ _)
    · rintro (h | h)
      · exact SameCycle.rel_of_forall_rel_apply
          (r := fun u v => (sumCongr f g).SameCycle (Sum.inl u) (Sum.inl v))
          ⟨fun _ => .refl _ _, fun h => h.symm, fun h h' => h.trans h'⟩
          (fun a => sameCycle_apply_right.2 (.refl (sumCongr f g) (Sum.inl a))) h
      · exact SameCycle.rel_of_forall_rel_apply
          (r := fun u v => (sumCongr f g).SameCycle (Sum.inr u) (Sum.inr v))
          ⟨fun _ => .refl _ _, fun h => h.symm, fun h h' => h.trans h'⟩
          (fun a => sameCycle_apply_right.2 (.refl (sumCongr f g) (Sum.inr a))) h
  exact Nat.card_congr
    { toFun := Quotient.lift (Sum.elim (fun a => Sum.inl (Quotient.mk _ a))
        fun b => Sum.inr (Quotient.mk _ b)) fun x y h => by
          cases (key x y).1 h with
          | inl h' => exact congrArg Sum.inl (Quotient.sound h')
          | inr h' => exact congrArg Sum.inr (Quotient.sound h')
      invFun := Sum.elim
        (Quotient.map Sum.inl fun a b h => (key _ _).2 (.inl h))
        (Quotient.map Sum.inr fun a b h => (key _ _).2 (.inr h))
      left_inv := fun q => Quotient.inductionOn q fun x => by cases x <;> rfl
      right_inv := by rintro (q | q) <;> exact Quotient.inductionOn q fun x => rfl }

/-- A two-valued function changes an even number of times along the cycles of a permutation. -/
theorem even_card_apply_ne [Fintype α] (f : Perm α) (σ : α → Bool) :
    Even (Nat.card {a // σ a ≠ σ (f a)}) := by
  classical
  let χ : Bool → ℕ := fun b => if b then 1 else 0
  have h1 : ∑ a, χ (σ (f a)) = ∑ a, χ (σ a) := Equiv.sum_comp f fun a => χ (σ a)
  have h2 : ∀ a, χ (σ a) + χ (σ (f a)) =
      (if σ a ≠ σ (f a) then 1 else 0) + 2 * (χ (σ a) * χ (σ (f a))) := by
    intro a
    cases σ a <;> cases σ (f a) <;> rfl
  have h3 := Finset.sum_congr rfl fun a (_ : a ∈ (Finset.univ : Finset α)) => h2 a
  rw [Finset.sum_add_distrib, h1, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.card_filter (fun a => σ a ≠ σ (f a))] at h3
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Nat.even_iff]
  omega

end Equiv.Perm

namespace GlFoam

variable {E V : Type*} {s t : E → V}

/-- If the start map and the end map of a finite family of oriented edges are injective and
every end is a start, there is a permutation sending each edge to the one that starts where it
ends. -/
theorem exists_successor_perm [Finite E] (ht : Function.Injective t)
    (h : ∀ e, ∃ e', s e' = t e) : ∃ σ : Equiv.Perm E, ∀ e, s (σ e) = t e := by
  choose next hnext using h
  have hinj : Function.Injective next := fun a b hab => ht (by rw [← hnext a, ← hnext b, hab])
  exact ⟨Equiv.ofBijective next (Finite.injective_iff_bijective.1 hinj), hnext⟩

/-- If `σ` is the successor permutation of a family of oriented edges with injective start and
end maps, two edges lie on one cycle of `σ` exactly when a chain of edges joins them, successive
ones having a common end point. -/
theorem sameCycle_iff_eqvGen_meet (hs : Function.Injective s) (ht : Function.Injective t)
    (σ : Equiv.Perm E) (hσ : ∀ e, s (σ e) = t e) (a b : E) :
    σ.SameCycle a b ↔ Relation.EqvGen
      (fun e e' => ∃ v, (s e = v ∨ t e = v) ∧ (s e' = v ∨ t e' = v)) a b := by
  constructor
  · intro h
    exact Equiv.Perm.SameCycle.rel_of_forall_rel_apply (Relation.EqvGen.is_equivalence _)
      (fun e => .rel _ _ ⟨t e, Or.inr rfl, Or.inl (hσ e)⟩) h
  · intro h
    induction h with
    | rel e e' h =>
      obtain ⟨v, h1 | h1, h2 | h2⟩ := h
      · exact (hs (h1.trans h2.symm)) ▸ .refl _ _
      · have : σ e' = e := hs (by rw [hσ, h2, h1])
        exact this ▸ Equiv.Perm.sameCycle_apply_left.2 (.refl _ _)
      · have : σ e = e' := hs (by rw [hσ, h1, h2])
        exact this ▸ Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
      · exact (ht (h1.trans h2.symm)) ▸ .refl _ _
    | refl e => exact .refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The connected components of a family of oriented edges with injective start and end maps
are as many as the cycles of its successor permutation.  Here `R` is any relation that implies
having a common end point and holds between an edge and its successor. -/
theorem card_quot_meet_eq_card_cycles (hs : Function.Injective s) (ht : Function.Injective t)
    (σ : Equiv.Perm E) (hσ : ∀ e, s (σ e) = t e) (R : E → E → Prop)
    (hR : ∀ e e', R e e' → ∃ v, (s e = v ∨ t e = v) ∧ (s e' = v ∨ t e' = v))
    (hstep : ∀ e, R e (σ e)) :
    Nat.card (Quot R) = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := by
  refine Nat.card_congr
    { toFun := Quot.lift (Quotient.mk _) fun e e' h => Quotient.sound
        ((sameCycle_iff_eqvGen_meet hs ht σ hσ e e').2 (.rel _ _ (hR e e' h)))
      invFun := Quotient.lift (Quot.mk R) fun e e' h =>
        Equiv.Perm.SameCycle.rel_of_forall_rel_apply
          (r := fun u v => Quot.mk R u = Quot.mk R v)
          ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩
          (fun u => Quot.sound (hstep u)) h
      left_inv := fun q => Quot.inductionOn q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }

/-- Let `A`, `B`, `A'`, `B'` be four families of directed circles over one set of vertices, each
given by its edges, its successor permutation and the head and tail of each edge, at most one
edge of a family having a given head.  If the disjoint unions `A ⊕ B` and `A' ⊕ B'` have the same
edges, then the four families have together an even number of circles. -/
theorem even_card_cycles_of_sum_equiv {V A B A' B' : Type*} [Finite A] [Finite B] [Finite A']
    [Finite B'] (sA : Equiv.Perm A) (sB : Equiv.Perm B) (sA' : Equiv.Perm A')
    (sB' : Equiv.Perm B') (hA tA : A → V) (hB tB : B → V) (hA' tA' : A' → V) (hB' tB' : B' → V)
    (iA : Function.Injective hA) (iB : Function.Injective hB) (iA' : Function.Injective hA')
    (iB' : Function.Injective hB') (eA : ∀ x, tA (sA x) = hA x) (eB : ∀ x, tB (sB x) = hB x)
    (eA' : ∀ x, tA' (sA' x) = hA' x) (eB' : ∀ x, tB' (sB' x) = hB' x)
    (ψ : A ⊕ B ≃ A' ⊕ B') (ψh : ∀ x, Sum.elim hA' hB' (ψ x) = Sum.elim hA hB x)
    (ψt : ∀ x, Sum.elim tA' tB' (ψ x) = Sum.elim tA tB x) :
    Even (Nat.card (Quotient (Equiv.Perm.SameCycle.setoid sA)) +
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid sB)) +
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid sA')) +
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid sB'))) := by
  classical
  cases nonempty_fintype A
  cases nonempty_fintype B
  let h : A ⊕ B → V := Sum.elim hA hB
  let t : A ⊕ B → V := Sum.elim tA tB
  let s : Equiv.Perm (A ⊕ B) := Equiv.Perm.sumCongr sA sB
  let s' : Equiv.Perm (A' ⊕ B') := Equiv.Perm.sumCongr sA' sB'
  let g : Equiv.Perm (A ⊕ B) := ψ.trans (s'.trans ψ.symm)
  let δ : Equiv.Perm (A ⊕ B) := s⁻¹ * g
  have hs : ∀ x, t (s x) = h x := by
    rintro (a | b)
    exacts [eA a, eB b]
  have hs' : ∀ y, Sum.elim tA' tB' (s' y) = Sum.elim hA' hB' y := by
    rintro (a | b)
    exacts [eA' a, eB' b]
  have itA' : ∀ u v, tA' u = tA' v → u = v := fun u v huv => by
    obtain ⟨u, rfl⟩ := sA'.surjective u
    obtain ⟨v, rfl⟩ := sA'.surjective v
    rw [eA', eA'] at huv
    rw [iA' huv]
  have itB' : ∀ u v, tB' u = tB' v → u = v := fun u v huv => by
    obtain ⟨u, rfl⟩ := sB'.surjective u
    obtain ⟨v, rfl⟩ := sB'.surjective v
    rw [eB', eB'] at huv
    rw [iB' huv]
  have hside : ∀ x y, h x = h y → x.isLeft = y.isLeft → x = y := by
    rintro (a | b) (a' | b') he hl <;> simp at hl
    · exact congrArg Sum.inl (iA he)
    · exact congrArg Sum.inr (iB he)
  have hhead : ∀ x, h (δ x) = h x := by
    intro x
    have h1 : t (g x) = h x := by
      show Sum.elim tA tB (ψ.symm (s' (ψ x))) = _
      rw [← ψt, Equiv.apply_symm_apply, hs', ψh]
    have h2 : t (s (δ x)) = h (δ x) := hs _
    rw [show s (δ x) = g x by simp [δ]] at h2
    rw [← h2, h1]
  have hinv : Function.Involutive δ := by
    intro x
    by_contra hxx
    have h1 : δ x ≠ x := fun e => hxx (by rw [e, e])
    have h2 : δ (δ x) ≠ δ x := fun e => h1 (δ.injective e)
    have h3 : h (δ (δ x)) = h (δ x) := hhead _
    rcases Bool.eq_false_or_eq_true x.isLeft with hx | hx <;>
      rcases Bool.eq_false_or_eq_true (δ x).isLeft with hy | hy <;>
      rcases Bool.eq_false_or_eq_true (δ (δ x)).isLeft with hz | hz
    all_goals first
      | exact h1 (hside _ _ (hhead x) (hy.trans hx.symm))
      | exact h2 (hside _ _ h3 (hz.trans hy.symm))
      | exact hxx (hside _ _ (h3.trans (hhead x)) (hz.trans hx.symm))
  let σ : A → Bool := fun a => (ψ (Sum.inl a)).isLeft
  have hmoved : ∀ a, δ (Sum.inl a) ≠ Sum.inl a ↔ σ a ≠ σ (sA a) := by
    intro a
    have hsa : s (Sum.inl a) = Sum.inl (sA a) := rfl
    have h1 : δ (Sum.inl a) = Sum.inl a ↔ s' (ψ (Sum.inl a)) = ψ (Sum.inl (sA a)) := by
      rw [← hsa, ← ψ.symm_apply_eq]
      constructor
      · intro e
        conv_rhs => rw [← e]
        simp [δ, g]
      · intro e
        show s⁻¹ (ψ.symm (s' (ψ (Sum.inl a)))) = _
        rw [e]
        simp
    refine (not_congr h1).trans ?_
    have htail : Sum.elim tA' tB' (s' (ψ (Sum.inl a))) =
        Sum.elim tA' tB' (ψ (Sum.inl (sA a))) := by
      rw [hs', ψh, ψt]
      exact (eA a).symm
    have hl : (s' (ψ (Sum.inl a))).isLeft = (ψ (Sum.inl a)).isLeft := by
      rcases ψ (Sum.inl a) with u | u <;> rfl
    refine not_congr ⟨fun e => ?_, fun e => ?_⟩
    · show (ψ (Sum.inl a)).isLeft = (ψ (Sum.inl (sA a))).isLeft
      rw [← e, hl]
    · replace e : (s' (ψ (Sum.inl a))).isLeft = (ψ (Sum.inl (sA a))).isLeft := hl.trans e
      generalize s' (ψ (Sum.inl a)) = u at htail e
      generalize ψ (Sum.inl (sA a)) = v at htail e
      rcases u with u | u <;> rcases v with v | v <;> simp at e
      · exact congrArg Sum.inl (itA' _ _ htail)
      · exact congrArg Sum.inr (itB' _ _ htail)
  have hcount : Nat.card {x // δ x ≠ x} = 2 * Nat.card {a // σ a ≠ σ (sA a)} := by
    have hcross : ∀ x, δ x ≠ x → (δ x).isLeft ≠ x.isLeft := fun x hx e =>
      hx (hside _ _ (hhead x) e)
    let el : {a // σ a ≠ σ (sA a)} → {x // δ x ≠ x} := fun a => ⟨Sum.inl a.1, (hmoved a.1).2 a.2⟩
    let er : {a // σ a ≠ σ (sA a)} → {x // δ x ≠ x} := fun a =>
      ⟨δ (Sum.inl a.1), fun e => (hmoved a.1).2 a.2 (δ.injective e)⟩
    rw [two_mul, ← Nat.card_sum]
    refine (Nat.card_eq_of_bijective (Sum.elim el er) ⟨?_, ?_⟩).symm
    · rintro (a | a) (b | b) e <;>
        simp only [Sum.elim_inl, Sum.elim_inr, el, er, Subtype.mk.injEq] at e
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective e))
      · exact absurd (by rw [← e]; rfl) (hcross _ ((hmoved b.1).2 b.2))
      · exact absurd (by rw [e]; rfl) (hcross _ ((hmoved a.1).2 a.2))
      · exact congrArg Sum.inr (Subtype.ext (Sum.inl_injective (δ.injective e)))
    · rintro ⟨a | b, hx⟩
      · exact ⟨Sum.inl ⟨a, (hmoved a).1 hx⟩, rfl⟩
      · rcases hc : δ (Sum.inr b) with a | b'
        · refine ⟨Sum.inr ⟨a, (hmoved a).1 ?_⟩, Subtype.ext ?_⟩
          · rw [← hc, hinv, hc]
            simp
          · show δ (Sum.inl a) = Sum.inr b
            rw [← hc, hinv]
        · exact absurd (by rw [hc]; rfl) (hcross _ hx)
  have hk := Equiv.Perm.even_card_cycles_mul_involution s δ hinv hcount
  have hg : s * δ = g := mul_inv_cancel_left s g
  have hgs : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid g)) =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid s')) :=
    Equiv.Perm.card_cycles_eq_of_equiv ψ fun x => ψ.apply_symm_apply (s' (ψ x))
  rw [hg, hgs, Equiv.Perm.card_cycles_sumCongr, Equiv.Perm.card_cycles_sumCongr] at hk
  obtain ⟨r, hr⟩ := hk
  obtain ⟨m, hm⟩ := Equiv.Perm.even_card_apply_ne sA σ
  exact ⟨r - m, by omega⟩

end GlFoam
