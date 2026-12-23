/-
Witnesses for two systems of cuts one of which is made of a fixed and a moving part.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Witness

/-!
# Witnesses with a fixed part

Let one family of cuts consist of a fixed part and a moving part.  If the moving cuts are crossed
with either sign on the way to points of a set `Q'`, a periodic lift that is non-negative on `Q'`
has coefficient zero on them, so it is a periodic lift for any other moving part, with the same
values.  So `Q'` and the points of a witness of that other family that a connected set off the
rest does not reach form a witness.

## Main definitions

* `FloerTheory.BorderedUniqueness.Glue.pairCuts`: the family of the two parts.

## Main results

* `FloerTheory.BorderedUniqueness.Glue.isWitness_pairCuts`: the witness.
* `FloerTheory.BorderedUniqueness.Glue.exists_isWitness`: admissible diagrams have witnesses that
  serve any cut functions.
-/

open Set Function FloerAnalysis FloerAnalysis.Isotopy HeegaardFloer Manifold3
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness.Glue

variable {X : Type*} [TopologicalSpace X] {ι κ ν μ : Type*}

/-- Two disjoint families of cuts as one family, numbered by `e`. -/
def pairCuts (A : CutFamily X ι) (B : CutFamily X κ)
    (h : ∀ i j, Disjoint (A.curve i) (B.curve j)) (e : ν ≃ ι ⊕ κ) : CutFamily X ν where
  curve k := Sum.elim A.curve B.curve (e k)
  cut k := Sum.elim A.cut B.cut (e k)
  isCut k := by
    generalize e k = x
    rcases x with i | j
    exacts [A.isCut i, B.isCut j]
  disjoint k l hkl := by
    show Disjoint (Sum.elim A.curve B.curve (e k)) (Sum.elim A.curve B.curve (e l))
    have hne := e.injective.ne hkl
    revert hne
    generalize e k = x
    generalize e l = y
    rcases x with i | i <;> rcases y with j | j <;> intro hne
    exacts [A.disjoint fun h' => hne (congrArg _ h'), h i j, (h j i).symm,
      B.disjoint fun h' => hne (congrArg _ h')]
  isConnected k := by
    generalize e k = x
    rcases x with i | j
    exacts [A.isConnected i, B.isConnected j]

variable {A : CutFamily X ι} {B B' : CutFamily X κ} {e : ν ≃ ι ⊕ κ}
  {h : ∀ i j, Disjoint (A.curve i) (B.curve j)} {h' : ∀ i j, Disjoint (A.curve i) (B'.curve j)}

/-- The union of the family of the two parts. -/
theorem union_pairCuts : (pairCuts A B h e).union = A.union ∪ B.union := by
  simp only [CutFamily.union, pairCuts]
  rw [e.surjective.iUnion_comp fun x => Sum.elim A.curve B.curve x, iUnion_sum]
  simp only [Sum.elim_inl, Sum.elim_inr]

variable [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ] {F : CutFamily X μ} {b Q Q' : Set X}

/-- A combination of the family is that of the two parts. -/
theorem combo_pairCuts (m : ν → ℤ) (x : X) :
    (pairCuts A B h e).combo m x = A.combo (m ∘ e.symm ∘ Sum.inl) x +
      B.combo (m ∘ e.symm ∘ Sum.inr) x := by
  simp only [CutFamily.combo, pairCuts, comp_apply]
  rw [← e.symm.sum_comp fun k => (m k : ℝ) * Sum.elim A.cut B.cut (e k) x, Fintype.sum_sum_type]
  simp

/-- **A witness with a fixed part.**  The moving cuts are crossed with either sign by paths off
the other family and the fixed part that start in a set joined to the base points off all three
and end in `Q'`, and the other points of a witness of the second moving part are joined to the base
points off the other family and the fixed part. -/
theorem isWitness_pairCuts (hw : IsWitness F (pairCuts A B' h' e) b Q) {S₀ : Set X}
    (hS₀ : IsPreconnected S₀) (hS₀b : (S₀ ∩ b).Nonempty)
    (hS₀d : Disjoint S₀ (F.union ∪ A.union ∪ B.union))
    (hcross : ∀ j, ∀ s : ℝ, s = 1 ∨ s = -1 → ∃ x ∈ S₀, ∃ y ∈ Q', ∃ γ : Path x y,
      (∀ t, γ t ∉ F.union ∪ A.union) ∧ crossing (B.isCut j) γ = s ∧
        ∀ j', j' ≠ j → crossing (B.isCut j') γ = 0)
    {S : Set X} (hS : IsPreconnected S) (hSb : (S ∩ b).Nonempty)
    (hSd : Disjoint S (F.union ∪ A.union)) (hQ : Q ⊆ Q' ∪ S) :
    IsWitness F (pairCuts A B h e) b Q' := by
  intro n m L hL hpos
  set G := pairCuts A B h e
  have hv : ∀ {T : Set X}, IsPreconnected T → (T ∩ b).Nonempty →
      (∀ x ∈ T, ContinuousAt (fun z => F.combo n z + G.combo m z) x) →
      ∀ x ∈ T, liftValue F G n m L x = 0 := fun {T} hT hTb hc x hx => by
    obtain ⟨y, hyT, hyb⟩ := hTb
    have : PreconnectedSpace T := Subtype.preconnectedSpace hT
    have hcont : Continuous fun z : T => liftValue F G n m L z :=
      continuous_iff_continuousAt.2 fun z => (L.continuous.continuousAt.sub (hc z z.2)).comp
        continuous_subtype_val.continuousAt
    exact (eq_of_forall_exists_int hcont (fun z => hL.exists_int z) ⟨x, hx⟩ ⟨y, hyT⟩).trans
      (hL.2 y hyb)
  -- the starts of the paths have value zero
  have h₀ : ∀ x ∈ S₀, liftValue F G n m L x = 0 := hv hS₀ hS₀b fun x hx => by
    have hd := disjoint_left.1 hS₀d hx
    refine (F.continuousAt_combo_of_notMem n fun h1 => hd (Or.inl (Or.inl h1))).add
      (G.continuousAt_combo_of_notMem m ?_)
    rw [union_pairCuts]
    exact fun h1 => hd (h1.elim (fun h1 => Or.inl (Or.inr h1)) Or.inr)
  -- so the moving cuts have coefficient zero
  set a := m ∘ e.symm ∘ Sum.inl
  set c := m ∘ e.symm ∘ Sum.inr
  have hcomb : ∀ x, G.combo m x = A.combo a x + B.combo c x := combo_pairCuts m
  have hc0 : c = 0 := by
    funext j
    have key : ∀ s : ℝ, s = 1 ∨ s = -1 → 0 ≤ (c j : ℝ) * s := fun s hs => by
      classical
      obtain ⟨x, hx, y, hy, γ, hγ, h1, h2⟩ := hcross j s hs
      have hFA : Continuous fun t => F.combo n (γ t) + A.combo a (γ t) :=
        continuous_iff_continuousAt.2 fun t => ((F.continuousAt_combo_of_notMem n
          fun h' => hγ t (Or.inl h')).add (A.continuousAt_combo_of_notMem a
            fun h' => hγ t (Or.inr h'))).comp γ.continuous.continuousAt
      have hl : ∀ z, ((L z - (F.combo n z + A.combo a z) : ℝ) : AddCircle (1 : ℝ)) =
          (B.combo c z : AddCircle (1 : ℝ)) := fun z => by
        rw [AddCircle.coe_sub, ← hL.1 z, hcomb]
        simp only [AddCircle.coe_add]
        abel
      have := sum_mul_crossing B c γ ⟨fun t => L (γ t) - (F.combo n (γ t) + A.combo a (γ t)),
        (L.continuous.comp γ.continuous).sub hFA⟩ fun t => hl (γ t)
      rw [Finset.sum_eq_single j (fun j' _ hj => by rw [h2 j' hj, mul_zero])
        (fun h' => absurd (Finset.mem_univ j) h'), h1] at this
      have hval := hpos y hy
      have h0 := h₀ x hx
      simp only [liftValue, hcomb, ContinuousMap.coe_mk, Path.target, Path.source] at hval h0 this
      linarith
    have h1 := key 1 (Or.inl rfl)
    have h2 := key (-1) (Or.inr rfl)
    have : (c j : ℝ) = 0 := by linarith
    exact_mod_cast this
  -- and the lift is one for the other moving part
  have hsame : ∀ x, (pairCuts A B' h' e).combo m x = G.combo m x := fun x => by
    rw [combo_pairCuts, hcomb]
    show A.combo a x + B'.combo c x = _
    rw [hc0, CutFamily.combo_zero, CutFamily.combo_zero]
  have hval : ∀ x, liftValue F (pairCuts A B' h' e) n m L x = liftValue F G n m L x := fun x => by
    simp only [liftValue, hsame]
  refine hw n m L ⟨fun x => by rw [hsame]; exact hL.1 x, fun y hy => by rw [hval]; exact hL.2 y hy⟩
    fun q hq => ?_
  rw [hval]
  rcases hQ hq with hq' | hq'
  · exact hpos q hq'
  refine (hv hS hSb (fun x hx => ?_) q hq').ge
  have hd := disjoint_left.1 hSd hx
  have hG : G.combo m = A.combo a := funext fun z => by rw [hcomb, hc0]; simp
  rw [hG]
  exact (F.continuousAt_combo_of_notMem n fun h1 => hd (Or.inl h1)).add
    (A.continuousAt_combo_of_notMem a fun h1 => hd (Or.inr h1))

open FarFloer.Based in
/-- **An admissible diagram has a finite witness for any cut functions** of its circles. -/
theorem exists_isWitness {D : FarFloer.Based.BasedDiagram} (hD : D.IsAdmissible) :
    ∃ Q : Set D.Surface, Q.Finite ∧ Disjoint Q (circleSet D.lower ∪ circleSet D.upper) ∧
      ∀ F G : CutFamily D.Surface (Fin D.d), range F.curve = range (range ∘ D.lower) →
        range G.curve = range (range ∘ D.upper) → IsWitness F G (range D.w) Q := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hoff : Disjoint (range D.w) (⋃ i, range (D.lower i) ∪ range (D.upper i)) := by
    rw [iUnion_union_distrib, disjoint_left]
    rintro _ ⟨k, rfl⟩
    exact D.w_notMem k
  obtain ⟨Q, hQ, -, hQd, hmeet⟩ := Diag.exists_finite_meetsEveryRegion D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses (finite_range D.w) hoff
  rw [iUnion_union_distrib] at hQd
  refine ⟨Q, hQ, hQd, fun F G hF hG => ?_⟩
  refine isWitness_of_periodicDomain_eq_zero (fun p hp => ?_) (fun x hx => ?_)
    fun φ hφ h0 x hx => ?_
  · rw [union_eq_circleSet hF, union_eq_circleSet hG] at hp ⊢
    exact exists_crossingChart D hp
  · rw [union_eq_circleSet hF, union_eq_circleSet hG] at hx ⊢
    obtain ⟨q, hq, hq'⟩ := hmeet x (by rw [iUnion_union_distrib]; exact hx)
    refine ⟨q, hq, ?_⟩
    rw [← compl_eq_univ_sdiff]
    simpa only [iUnion_union_distrib, circleSet, Function.comp_apply] using hq'
  · rw [union_eq_circleSet hF, union_eq_circleSet hG] at hφ h0 hx
    exact hD φ hφ (fun y hy => h0 y hy.2) x ⟨mem_univ x, hx⟩

end FloerTheory.BorderedUniqueness.Glue

end
