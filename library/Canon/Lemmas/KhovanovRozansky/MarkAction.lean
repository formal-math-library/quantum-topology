import Canon.Lemmas.KhovanovRozansky.HomotopyInverse
import Canon.Lemmas.KhovanovRozansky.MarkSlide

/-!
# The components of a link act on its homology

Multiplication by the variable of a mark is a morphism of the complex of a marked link diagram.  On
link homology it depends only on the component of the link on which the mark lies, not on the mark
nor on the marking.

## Main definitions

* `KhovanovRozansky.markAction`: the action of a component of a link on its homology.

## Main results

* `KhovanovRozansky.induces_markAction`: every mark on the component induces it.
* `KhovanovRozansky.DiscMatching.Induces.comp_markAction`: a map that takes a mark to a mark
  commutes with the actions of their components.
-/

noncomputable section

open MatrixFactorization
open scoped DirectSum

namespace KhovanovRozansky

variable {X Y : Σ P : Diagram.PD, P.Orientation} {n : ℕ}

namespace LinkMarking

variable {m : LinkMarking X}

/-- The component of the link on which a mark lies. -/
def markComponent (m : LinkMarking X) (x : m.MarkVar) : X.1.Component :=
  Sum.elim X.1.componentOf X.1.loopComponent (m.markLocation x)

/-- The multiplication of chains by the variable of a mark. -/
def mulMark (m : LinkMarking X) (n : ℕ) (x : m.MarkVar) : m.Chain n →ₗ[ℚ] m.Chain n :=
  Algebra.lsmul ℚ ℚ (m.Chain n) (MvPolynomial.X x : MvPolynomial m.MarkVar ℚ)

/-- It is the multiplication. -/
theorem mulMark_apply (x : m.MarkVar) (v : m.Chain n) :
    m.mulMark n x v = (MvPolynomial.X x : MvPolynomial m.MarkVar ℚ) • v :=
  rfl

/-- It is a morphism of the complex of the marked diagram, of internal degree `2`. -/
theorem isChainMap_mulMark (x : m.MarkVar) : m.IsChainMap n m 0 0 2 (m.mulMark n x) := by
  refine ⟨0, fun ε i j v hv => ?_, fun ε i j v _ γ a ha => ?_, fun v => ?_, fun v => ?_⟩
  · have := HasTridegree.pow_smul _ hv x 1
    simpa [mulMark_apply] using this
  · simp at ha
  · simp [mulMark_apply, paritySign]
  · simp [mulMark_apply]

/-- Erasing marks makes the variable of a mark on a segment that of the minimal marking there. -/
theorem collapse_X_of_markLocation {x : m.MarkVar} {d : X.1.Dart} (h : m.markLocation x = .inl d) :
    m.collapse (MvPolynomial.X x) =
      MvPolynomial.C (MvPolynomial.X ((minimalMarking X).markAt d)) := by
  rcases x with p | ⟨⟨d' | p, hd⟩, k⟩ | x
  · exact (IsEmpty.false p).elim
  · obtain rfl : d' = d := Sum.inl_injective h
    simp only [collapse, MvPolynomial.aeval_X, Sum.elim_inr, Sum.elim_inl]
    congr 2
    unfold markAt Marking.nearMark
    rw [dif_pos hd]
    rfl
  · exact (IsEmpty.false p).elim
  · cases h

/-- Erasing marks makes the variable of a mark on a component without crossings that of the
component. -/
theorem collapse_X_of_markLocation_loop {x : m.MarkVar} {l : Fin X.1.loops}
    (h : m.markLocation x = .inr l) : m.collapse (MvPolynomial.X x) = MvPolynomial.X l := by
  rcases x with p | ⟨⟨d' | p, hd⟩, k⟩ | x
  · exact (IsEmpty.false p).elim
  · cases h
  · exact (IsEmpty.false p).elim
  · obtain rfl : x.1 = l := Sum.inr_injective h
    simp only [collapse, MvPolynomial.aeval_X, Sum.elim_inr]

/-- Erasing marks takes the variable of a mark on a segment to that of the minimal marking. -/
theorem forget_mulMark_of_markLocation (hm : ∀ l, 0 < m.loopMarks l) {x : m.MarkVar}
    {d : X.1.Dart} (h : m.markLocation x = .inl d) (v : m.Chain n) :
    m.forget n (m.mulMark n x v) =
      (minimalMarking X).mulMark n ((minimalMarking X).markAt d) (m.forget n v) := by
  refine Finsupp.ext fun μ => ?_
  rw [mulMark_apply, mulMark_apply, forget_apply hm, Finsupp.smul_apply, Finsupp.smul_apply,
    forget_apply hm, smul_eq_mul, smul_eq_mul, map_mul, collapse_X_of_markLocation h,
    MvPolynomial.coeff_C_mul]

open Classical in
/-- Erasing marks takes a power of a mark on a component without crossings to the powers of `X`
on that component. -/
theorem forget_pow_smul_of_loop (hm : ∀ l, 0 < m.loopMarks l) {x : m.MarkVar}
    {q : Fin (minimalMarking X).marklessLoops.length}
    (h : m.markLocation x = .inr ((minimalMarking X).marklessLoops.get q)) (i : ℕ) (v : m.Chain n)
    (μ : (minimalMarking X).Index n) :
    m.forget n ((MvPolynomial.X x ^ i : MvPolynomial m.MarkVar ℚ) • v) μ =
      if i ≤ ((show Fin n from μ (.inr (.inr q))) : ℕ) then
        m.forget n v (Function.update μ (.inr (.inr q))
          (⟨(show Fin n from μ (.inr (.inr q))) - i, by omega⟩ : Fin n))
      else 0 := by
  rw [forget_apply hm, Finsupp.smul_apply, smul_eq_mul, map_mul, map_pow,
    collapse_X_of_markLocation_loop h, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.coeff_monomial_mul', one_mul]
  refine if_congr ((Finsupp.single_le_iff).trans (by rw [loopExponent_get])) ?_ rfl
  rw [forget_apply hm]
  have hs : m.survivor n hm (Function.update μ (.inr (.inr q))
      (⟨(show Fin n from μ (.inr (.inr q))) - i, by omega⟩ : Fin n)) = m.survivor n hm μ :=
    funext fun r => by
      rcases r with c | a | r
      · exact Function.update_of_ne (f := μ) (a := .inl c) (a' := .inr (.inr q)) (by simp) _
      · rfl
      · exact (isEmpty_marklessLoops hm).elim r
  rw [hs]
  refine congrArg (fun e => MvPolynomial.coeff e _) (Finsupp.ext fun l => ?_)
  obtain ⟨q', rfl⟩ := get_marklessLoops_bijective.2 l
  rw [Finsupp.tsub_apply, loopExponent_get, loopExponent_get]
  by_cases hq : q' = q
  · subst hq
    rw [Finsupp.single_eq_same, Function.update_self]
  · rw [Finsupp.single_eq_of_ne fun e => hq (get_marklessLoops_bijective.1 e), tsub_zero,
      Function.update_of_ne (by simpa using hq)]

/-- Marks on one component, of two markings, take cycles over one chain of the minimal marking to
cycles over one class. -/
theorem represents_mulMark {m₂ : LinkMarking X} (hm : ∀ l, 0 < m.loopMarks l)
    (hm₂ : ∀ l, 0 < m₂.loopMarks l) {x : m.MarkVar} {x₂ : m₂.MarkVar}
    (hx : m.markComponent x = m₂.markComponent x₂) {ε : ZMod 2} {i j : ℤ} {v : m.Chain n}
    {v₂ : m₂.Chain n} (hv : m.IsCycle n ε i j v) (h : m.forget n v = m₂.forget n v₂)
    {z : linkHomology n X.1 X.2 i (j + 2)}
    (hz : Represents n X ε i (j + 2) (m.forget n (m.mulMark n x v)) z) :
    Represents n X ε i (j + 2) (m₂.forget n (m₂.mulMark n x₂ v₂)) z := by
  unfold markComponent at hx
  rcases hl : m.markLocation x with d | l <;> rcases hl₂ : m₂.markLocation x₂ with d₂ | l₂ <;>
    rw [hl, hl₂] at hx
  · rw [forget_mulMark_of_markLocation hm hl] at hz
    rw [forget_mulMark_of_markLocation hm₂ hl₂, ← h]
    have hw := hv.forget hm
    have ht (d : X.1.Dart) : (minimalMarking X).HasTridegree n ε i (j + 2)
        ((minimalMarking X).mulMark n ((minimalMarking X).markAt d) (m.forget n v)) := by
      simpa [mulMark_apply] using HasTridegree.pow_smul _ hw.1 ((minimalMarking X).markAt d) 1
    have h0 := represents_zero_of_mem_nullIdeal (k := j + 2)
      (X_markAt_sub_mem_nullIdeal_of_componentOf_eq (n := n) (Eq.symm hx)) hw (by
        rw [sub_smul]
        simpa [mulMark_apply] using DiscMatching.hasTridegree_sub_smul (ht d₂) (ht d) 1)
    simpa [mulMark_apply, sub_smul] using hz.add h0
  · exact absurd hx Sum.inl_ne_inr
  · exact absurd hx Sum.inr_ne_inl
  · obtain rfl : l = l₂ := Sum.inr_injective hx
    obtain ⟨q, rfl⟩ := get_marklessLoops_bijective.2 l
    convert hz using 1
    refine Finsupp.ext fun μ => ?_
    have e := forget_pow_smul_of_loop hm hl 1 v μ
    have e₂ := forget_pow_smul_of_loop hm₂ hl₂ 1 v₂ μ
    rw [pow_one] at e e₂
    rw [mulMark_apply, mulMark_apply, e, e₂, h]

end LinkMarking

/-- The total link homology, the sum of the spaces `Hₙ^{i,j}(D)`. -/
abbrev TotalHomology (n : ℕ) (X : Σ P : Diagram.PD, P.Orientation) : Type :=
  ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)

namespace LinkMarking

variable {m : LinkMarking X}

/-- The mark next to a dart lies on the component through the dart. -/
theorem markComponent_markAt (d : X.1.Dart) :
    m.markComponent (m.markAt d) = X.1.componentOf d := by
  have key : ∀ e x, x ∈ m.arcMarks (linkOrientation X.1 X.2) e → ∀ d, e.1 = Sum.inl d →
      m.markComponent x = X.1.componentOf d := by
    rintro ⟨_, he⟩ x hx d rfl
    obtain ⟨r, rfl⟩ := exists_eq_arcMark m hx
    rfl
  unfold markAt Marking.nearMark
  split
  · exact key _ _ (List.head_mem _) d rfl
  · exact (key _ _ (List.getLast_mem _) (X.1.edge d) rfl).trans
      (congrArg Sum.inl (Quotient.sound (.symm _ _ (.rel _ _ (.inl rfl)))))

/-- Every component has a mark. -/
theorem exists_markComponent_eq (hm : ∀ l, 0 < m.loopMarks l) (κ : X.1.Component) :
    ∃ x, m.markComponent x = κ := by
  rcases κ with ⟨⟨d⟩⟩ | l
  · exact ⟨m.markAt d, markComponent_markAt d⟩
  · exact ⟨.inr (.inr ⟨l, ⟨0, hm l⟩⟩), rfl⟩

end LinkMarking

/-- The marks on one component of a link act on link homology by one map, in all markings. -/
theorem exists_markAction (n : ℕ) (κ : X.1.Component) :
    ∃ U : TotalHomology n X →ₗ[ℚ] TotalHomology n X, ∀ m : LinkMarking X,
      (∀ l, 0 < m.loopMarks l) → ∀ x, m.markComponent x = κ →
        DiscMatching.Induces (X := X) (Y := X) ⟨m, m, ⊥, ⊥⟩ n 0 0 2 (m.mulMark n x) U := by
  let m₀ : LinkMarking X := { minimalMarking X with loopMarks := fun _ => 1 }
  have hm₀ : ∀ l, 0 < m₀.loopMarks l := fun _ => one_pos
  obtain ⟨x₀, hx₀⟩ := LinkMarking.exists_markComponent_eq hm₀ κ
  obtain ⟨U, hU, -⟩ := DiscMatching.existsUnique_induces
    (L := (⟨m₀, m₀, ⊥, ⊥⟩ : DiscMatching X X)) (n := n) hm₀ hm₀ (LinkMarking.isChainMap_mulMark x₀)
  refine ⟨U, fun m hm x hx => ⟨LinkMarking.isChainMap_mulMark x, fun ε i j v z hv => ?_⟩⟩
  obtain ⟨v₀, hv₀, e⟩ := LinkMarking.exists_isCycle_forget_eq hm₀
    (LinkMarking.IsCycle.forget hm ⟨hv.1, hv.2.1, hv.2.2.1⟩)
  obtain ⟨z', hz', h⟩ := hU.2 ε i j v₀ z ⟨hv₀.1, hv₀.2.1, hv₀.2.2, e ▸ hv.2.2.2⟩
  have key : ∀ {ε' : ZMod 2} {i' : ℤ}, ε' = ε → i' = i → ∀ {z'},
      Represents n X ε' i' (j + 2) (m₀.forget n (m₀.mulMark n x₀ v₀)) z' →
        Represents n X ε' i' (j + 2) (m.forget n (m.mulMark n x v)) z' := by
    rintro _ _ rfl rfl z' h
    exact LinkMarking.represents_mulMark hm₀ hm (hx₀.trans hx.symm) hv₀ e h
  exact ⟨z', hz', key (add_zero _) (add_zero _) h⟩

/-- **The action of a component of a link on its homology**: the map that the multiplication by
a mark on the component induces, whatever the mark and the marking. -/
def markAction (n : ℕ) (κ : X.1.Component) : TotalHomology n X →ₗ[ℚ] TotalHomology n X :=
  (exists_markAction n κ).choose

/-- Every mark on a component induces its action. -/
theorem induces_markAction {m : LinkMarking X} (hm : ∀ l, 0 < m.loopMarks l) (x : m.MarkVar) :
    DiscMatching.Induces (X := X) (Y := X) ⟨m, m, ⊥, ⊥⟩ n 0 0 2 (m.mulMark n x)
      (markAction n (m.markComponent x)) :=
  (exists_markAction n _).choose_spec m hm x rfl

/-- A morphism that takes a mark on one component to a mark on another induces a map of homology
that takes the action of the one component to that of the other. -/
theorem DiscMatching.Induces.comp_markAction {L : DiscMatching X Y} {p : ZMod 2} {q : ℤ}
    (hm : ∀ l, 0 < L.marking.loopMarks l) (hm' : ∀ l, 0 < L.marking'.loopMarks l)
    {g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} {f : TotalHomology n X →ₗ[ℚ] TotalHomology n Y}
    (hf : L.Induces n p 0 q g f) {x : L.marking.MarkVar} {x' : L.marking'.MarkVar}
    (hx : ∀ v, g ((MvPolynomial.X x : MvPolynomial L.marking.MarkVar ℚ) • v) =
      (MvPolynomial.X x' : MvPolynomial L.marking'.MarkVar ℚ) • g v) :
    f ∘ₗ markAction n (L.marking.markComponent x) =
      markAction n (L.marking'.markComponent x') ∘ₗ f := by
  obtain ⟨m, m', P, M⟩ := L
  have h₁ := Checks.KhovanovRozansky.induces_comp (P'' := ⊥) (M'' := ⊥)
    (induces_markAction (n := n) hm x) hf
  have h₂ := Checks.KhovanovRozansky.induces_comp (P'' := ⊥) (M'' := ⊥) hf
    (induces_markAction (n := n) hm' x')
  rw [zero_add, add_comm 2 q] at h₁
  rw [add_zero p, show m'.mulMark n x' ∘ₗ g = g ∘ₗ m.mulMark n x from
    LinearMap.ext fun v => (hx v).symm] at h₂
  exact Induces.eq (L := (⟨m, m', ⊥, ⊥⟩ : DiscMatching X Y)) hm h₁ h₂

end KhovanovRozansky
