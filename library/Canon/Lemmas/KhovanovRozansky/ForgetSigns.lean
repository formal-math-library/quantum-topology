/-
The Koszul signs before and after the marks of a link diagram are erased.
-/
import Canon.Lemmas.KhovanovRozansky.CrossinglessMarking
import Canon.Lemmas.KhovanovRozansky.ForgetBijective

/-!
# Erasing marks keeps the signs of the tensor product

When every component without crossings is marked, the arcs that close these components come in the
order of the components.  So erasing the marks changes the order of no odd factors, and a map of one
factor passes the factors before it with the same sign in both tensor products.

## Main results

* `KhovanovRozansky.LinkMarking.lt_of_markImage_lt`: the arcs come in the order of the components.
* `KhovanovRozansky.LinkMarking.passSign_eq_of_forget_ne_zero`: the signs agree.
-/

noncomputable section

namespace KhovanovRozansky.LinkMarking

variable {X : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X} {n : ℕ}

/-- The first mark of an arc on a segment lies on no component without crossings. -/
theorem markImage_of_mem_arcsAt {d : (TangleB.PD.ofLinkCode X.1).Dart} {p : m.MarkVar × m.MarkVar}
    (hp : p ∈ m.arcsAt (linkOrientation X.1 X.2) d) (l : Fin X.1.loops) :
    markImage p.1 ≠ .inl l := by
  unfold Marking.arcsAt at hp
  split at hp
  · obtain ⟨r, hr⟩ := exists_eq_arcMark m (List.of_mem_zip hp).1
    rw [hr]
    exact Sum.inr_ne_inl
  · simp at hp

/-- The arcs on components without crossings come in the order of the components. -/
theorem lt_of_markImage_lt {a b : Fin m.linkArcs.length} {l l' : Fin X.1.loops}
    (ha : markImage (m.linkArcs.get a).1 = .inl l) (hb : markImage (m.linkArcs.get b).1 = .inl l')
    (h : l < l') : a < b := by
  have key : m.linkArcs.Pairwise fun p q => ∀ l l' : Fin X.1.loops,
      markImage p.1 = .inl l → markImage q.1 = .inl l' → l ≤ l' := by
    refine List.pairwise_append.2 ⟨List.pairwise_of_forall_mem_list ?_, ?_, ?_⟩
    · intro p hp q _ l l' hl
      obtain ⟨d, -, hd⟩ := List.mem_flatMap.1 hp
      exact absurd hl (markImage_of_mem_arcsAt hd l)
    · rw [List.pairwise_flatten, List.pairwise_ofFn]
      refine ⟨?_, fun k k' hk p hp q hq l l' hl hl' => ?_⟩
      · simp only [List.mem_ofFn]
        rintro _ ⟨k, rfl⟩
        refine List.pairwise_of_forall_mem_list fun p hp q hq l l' hl hl' => ?_
        obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hp
        obtain ⟨r', rfl⟩ := List.mem_ofFn.1 hq
        exact (Sum.inl.inj hl).symm.trans (Sum.inl.inj hl') |>.le
      · obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hp
        obtain ⟨r', rfl⟩ := List.mem_ofFn.1 hq
        exact ((Sum.inl.inj hl).symm.trans_lt (hk.trans_eq (Sum.inl.inj hl'))).le
    · intro p hp q _ l l' hl
      obtain ⟨d, -, hd⟩ := List.mem_flatMap.1 hp
      exact absurd hl (markImage_of_mem_arcsAt hd l)
  by_contra hab
  rcases (not_lt.1 hab).eq_or_lt with e | e
  · subst e
    exact h.ne (Sum.inl.inj (ha.symm.trans hb))
  · exact h.not_ge (List.pairwise_iff_get.1 key b a e l' l hb ha)

/-- The factors before the arc that closes a component, and those before its circle, have the same
total degree in a surviving basis element. -/
theorem sum_before_closingArc (hm : ∀ l, 0 < m.loopMarks l) {A : Type*} [AddCommMonoid A]
    (F : ∀ k : Bool ⊕ (Unit ⊕ Unit), FactorGen n k → A)
    (h0 : F (.inr (.inl ())) (0 : Fin 2) = 0)
    (h1 : ∀ g : Fin n, F (.inr (.inr ())) g = F (.inr (.inl ())) (1 : Fin 2))
    (μ : (minimalMarking X).Index n) {a : Fin m.linkArcs.length}
    {q : Fin (minimalMarking X).marklessLoops.length} (ha : m.IsClosingArc a)
    (hq : markImage (m.linkArcs.get a).1 = .inl ((minimalMarking X).marklessLoops.get q)) :
    (∑ s, if m.positionEquiv s < m.positionEquiv (.inr (.inl a)) then
        F (m.kind s) (m.survivor n hm μ s) else 0) =
      ∑ s, if (minimalMarking X).positionEquiv s < (minimalMarking X).positionEquiv (.inr (.inr q))
        then F ((minimalMarking X).kind s) (μ s) else 0 := by
  classical
  have := isEmpty_marklessLoops hm
  have key : (∑ b : Fin m.linkArcs.length, if b < a then
        F (m.kind (.inr (.inl b))) (m.survivor n hm μ (.inr (.inl b))) else 0) =
      ∑ b : Fin (minimalMarking X).marklessLoops.length, if b < q then
        F ((minimalMarking X).kind (.inr (.inr b))) (μ (.inr (.inr b))) else 0 := by
    choose k hk hk' using fun b => exists_closingArc hm ((minimalMarking X).marklessLoops.get b)
    have hget : StrictMono (minimalMarking X).marklessLoops.get := fun b b' hb =>
      List.pairwise_iff_get.1 (marklessLoops_minimalMarking (X := X) ▸
        List.pairwise_lt_finRange X.1.loops) b b' hb
    have hkmono : StrictMono k := fun b b' hb => lt_of_markImage_lt (hk' b) (hk' b') (hget hb)
    have hkq : k q = a := by
      obtain ⟨l, hl, -, hu⟩ := closing_source ha
      exact hu _ (hk q) ((hk' q).trans (hq.symm.trans hl))
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    symm
    refine Finset.sum_of_injOn k hkmono.injective.injOn (fun b hb => ?_) (fun b hb hb' => ?_)
      fun b _ => ?_
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb ⊢
      exact (hkmono hb).trans_eq hkq
    · have hbc : ¬m.IsClosingArc b := by
        intro hc
        obtain ⟨l, hl, -, hu⟩ := closing_source hc
        obtain ⟨b', rfl⟩ := get_marklessLoops_bijective.2 l
        obtain rfl := hu _ (hk b') (hk' b')
        exact hb' ⟨b', by simpa [← hkq, hkmono.lt_iff_lt] using hb, rfl⟩
      show F (.inr (.inl ())) ((if m.IsClosingArc b then 1 else 0 : Fin 2)) = 0
      rw [if_neg hbc, h0]
    · show _ = F (.inr (.inl ())) ((if m.IsClosingArc (k b) then 1 else 0 : Fin 2))
      rw [if_pos (hk b)]
      exact h1 _
  have hcross : ∀ (m' : LinkMarking X) (c : X.1.Crossing) (s : _ ⊕ _),
      m'.positionEquiv (.inl c) < m'.positionEquiv (.inr s) := by
    intro m' c s
    rcases s with s | s <;> rw [Fin.lt_def] <;> simp [positionEquiv] <;> omega
  simp only [Fintype.sum_sum_type, hcross, if_true, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, zero_add]
  refine congrArg₂ (· + ·) rfl ((Finset.sum_congr rfl fun b _ =>
    if_congr (positionEquiv_arc_lt_iff m) rfl rfl).trans (key.trans (Finset.sum_congr rfl fun b _ =>
      if_congr ?_ rfl rfl)))
  rw [Fin.lt_def, Fin.lt_def]
  simp [positionEquiv]

/-- **Erasing marks keeps the signs of the tensor product.**  If the basis element `γ` of a diagram
with a mark on every component without crossings survives over the basis element `μ`, then a map of
parity `ε` and cohomological degree `i` of one factor, a crossing or a component without crossings,
passes the factors before it with the same sign in `γ` and in `μ`. -/
theorem passSign_eq_of_forget_ne_zero (hm : ∀ l, 0 < m.loopMarks l) {γ : m.Index n}
    {p : MvPolynomial m.MarkVar ℚ} {μ : (minimalMarking X).Index n}
    (h : m.forget n (Finsupp.single γ p) μ ≠ 0) (ε : ZMod 2) (i : ℤ) :
    (∀ c, m.passSign n (.inl c) γ ε i = (minimalMarking X).passSign n (.inl c) μ ε i) ∧
      ∀ a q, m.IsClosingArc a →
        markImage (m.linkArcs.get a).1 = .inl ((minimalMarking X).marklessLoops.get q) →
          m.passSign n (.inr (.inl a)) γ ε i =
            (minimalMarking X).passSign n (.inr (.inr q)) μ ε i := by
  classical
  obtain rfl : γ = m.survivor n hm μ := by
    by_contra hγ
    refine h ?_
    rw [forget_apply hm, Finsupp.single_eq_of_ne' hγ]
    simp
  refine ⟨fun c => ?_, fun a q ha hq => ?_⟩
  · unfold passSign
    rw [sum_before_crossing, sum_before_crossing, sum_before_crossing, sum_before_crossing]
    rfl
  · unfold passSign
    rw [sum_before_closingArc hm (genParity n) rfl (fun _ => rfl) μ ha hq,
      sum_before_closingArc hm (genHeight n) rfl (fun _ => rfl) μ ha hq]

end KhovanovRozansky.LinkMarking

end
