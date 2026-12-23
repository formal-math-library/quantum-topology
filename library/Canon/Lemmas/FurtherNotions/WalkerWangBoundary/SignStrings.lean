/-
Evaluation of open strings in the theories of the group of order two.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.VisitMatrix
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.CurveSteps

/-!
# Evaluating open strings in a theory of `ℤˣ`

The steps of an open string act on the states of some vertices and on the junction at its moving
end. In the toric code and the semion theory every step has at most one outcome, so the sum over
all junctions at the two ends can be evaluated.

## Main results

* `FurtherNotions.WalkerWang.stateSum_eq`: the sum over the states and junctions of a string.
-/

set_option synthInstance.maxSize 2000

namespace FurtherNotions.WalkerWang

open CombinatorialMapB FusionTheory FusionTheory.WalkerWangTest LatticeConjectures
  LatticeConjectures.SignModel

variable {D V : Type} {E F : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  (b : {dir : E → D // Γ.IsBranching dir}) (w : Bool) (s : ℤˣ)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A junction that does not fit cannot slide. -/
theorem slideMatrix_eq_zero (hΓ : Γ.IsTrivalent) {d : D} {g j : ℤˣ × ℤˣ}
    (h : slideFun b w s d g j = none) (Z) :
    (signTheory w).slideMatrix Γ b s d Z (sst w g.1 g.2, sst w j.1 j.2) = 0 := by
  by_contra hne
  obtain ⟨⟨h1, h2⟩, -⟩ := fits_of_slideMatrix_ne_zero hΓ hne
  obtain ⟨x, y⟩ := g
  obtain ⟨j1, j2⟩ := j
  have hss : ∀ u v : ℤˣ, u * (u * v) = v := fun u v => by
    rw [← mul_assoc, ← sq, Int.units_sq, one_mul]
  simp only [stringLabel, innerLabel, stateLabel, sst] at h1 h2
  unfold slideFun at h
  split_ifs at h h1 h2 <;> simp_all <;> exact h (by rw [← h2, hss])

/-- The labels of the vertex states and of the moving junction. -/
abbrev Tip (V : Type) : Type := (V → ℤˣ × ℤˣ) × (ℤˣ × ℤˣ)

/-- The outcome of a step of an open string. -/
def tipFun : D ⊕ (D × Bool × Bool) → Tip V → Option (Tip V × ZMod 4)
  | Sum.inl d, X =>
    (slideFun b w s d (X.1 (Γ.vert d)) X.2).map fun r =>
      ((Function.update X.1 (Γ.vert d) r.1.1, r.1.2), r.2)
  | Sum.inr (d, top, back), X =>
    if b.1 (Γ.edge d) = d then
      if X.2.2 = s then
        some ((X.1, (s, X.2.1)), bif top then -phaseExp w s X.2.1 else phaseExp w X.2.1 s)
      else none
    else if X.2.1 = s then
      some ((X.1, (X.2.2, s)), (bif top then phaseExp w s X.2.2 else -phaseExp w X.2.2 s) +
        bif back then bif top then phaseExp w s s else -phaseExp w s s else 0)
    else none

/-- The outcome of a list of steps, the first one first. -/
def tipWalk : List (D ⊕ (D × Bool × Bool)) → Tip V → Option (Tip V × ZMod 4)
  | [], X => some (X, 0)
  | a :: l, X => (tipFun b w s a X).bind fun r => (tipWalk l r.1).map fun r' => (r'.1, r'.2 + r.2)

/-- A step of an open string on the states of the vertices in `W` and the moving junction. -/
noncomputable def stringStep (W : Finset V) : D ⊕ (D × Bool × Bool) →
    Matrix ((W → Σ a b c, (signTheory w).V a b c) × (Σ a b c, (signTheory w).V a b c))
      ((W → Σ a b c, (signTheory w).V a b c) × (Σ a b c, (signTheory w).V a b c)) ℂ
  | Sum.inl d => Matrix.of fun X' X =>
      if h : Γ.vert d ∈ W then
        if ∀ v, v ≠ ⟨Γ.vert d, h⟩ → X'.1 v = X.1 v then
          (signTheory w).slideMatrix Γ b s d (X'.1 ⟨Γ.vert d, h⟩, X'.2) (X.1 ⟨Γ.vert d, h⟩, X.2)
        else 0
      else 0
  | Sum.inr (d, top, back) => Matrix.of fun X' X =>
      if X'.1 = X.1 then
        (signTheory w).crossMatrix (signBraiding w) Γ b s d top back X'.2 X.2
      else 0

/-- The states that the labels of a tip stand for. -/
def placeTip (W : Finset V) (X : Tip V) :
    (W → Σ a b c, (signTheory w).V a b c) × (Σ a b c, (signTheory w).V a b c) :=
  (fun v => sst w (X.1 v.1).1 (X.1 v.1).2, sst w X.2.1 X.2.2)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The column of a step is its outcome. -/
theorem stringStep_apply (hΓ : Γ.IsTrivalent) (W : Finset V) (a : D ⊕ (D × Bool × Bool))
    (hv : ∀ d, a = Sum.inl d → Γ.vert d ∈ W) (X : Tip V) (Z) :
    stringStep b w s W a Z (placeTip w W X) =
      match tipFun b w s a X with
      | some r => if Z = placeTip w W r.1 then iPow r.2 else 0
      | none => 0 := by
  obtain ⟨G, j⟩ := X
  obtain d | ⟨d, top, back⟩ := a
  · have hd := hv d rfl
    simp only [stringStep, Matrix.of_apply, dif_pos hd, placeTip, tipFun]
    rcases h : slideFun b w s d (G (Γ.vert d)) j with _ | ⟨⟨g', j'⟩, n⟩
    · simp only [Option.map_none]
      split_ifs
      · exact slideMatrix_eq_zero b w s hΓ h _
      · rfl
    · simp only [Option.map_some]
      rw [isCol_slideFun b w s h]
      by_cases hZ : Z = (fun v => sst w (Function.update G (Γ.vert d) g' v.1).1
          (Function.update G (Γ.vert d) g' v.1).2, sst w j'.1 j'.2)
      · subst hZ
        refine ((if_pos fun v hv' => ?_).trans (if_pos ?_)).trans (if_pos rfl).symm
        · have hne : v.1 ≠ Γ.vert d := fun e => hv' (Subtype.ext e)
          simp [Function.update_of_ne hne]
        · simp
      · refine Eq.trans ?_ (if_neg hZ).symm
        split_ifs with h1 h2
        · refine absurd (Prod.ext (funext fun v => ?_) (Prod.mk.inj h2).2) hZ
          by_cases hv' : v = ⟨Γ.vert d, hd⟩
          · subst hv'
            simp only [Function.update_self]
            exact (Prod.mk.inj h2).1
          · have hne : v.1 ≠ Γ.vert d := fun e => hv' (Subtype.ext e)
            simp only [Function.update_of_ne hne]
            exact h1 v hv'
        · rfl
        · rfl
  · have hc : ∀ j', (signTheory w).crossMatrix (signBraiding w) Γ b s d top back j'
        (sst w j.1 j.2) = match tipFun b w s (Sum.inr (d, top, back)) (G, j) with
          | some r => if j' = sst w r.1.2.1 r.1.2.2 then iPow r.2 else 0
          | none => 0 := by
      intro j'
      simp only [tipFun]
      split_ifs with h₁ h₂ h₂
      · rw [h₂, cross_out b w s j.1 h₁ top back j']
        cases top <;> simp [signPhase_eq, star_iPow]
      · simp only [crossMatrix, if_pos h₁, Matrix.sum_apply]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun u _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Matrix.single_apply_of_ne _ _ _ _ _ fun h => h₂ ?_
        exact (congrArg (fun z => z.2.1) h.2).symm
      · rw [h₂, cross_in b w s j.2 h₁ top back j']
        cases top <;> cases back <;> simp [signPhase_eq, star_iPow, iPow_add]
      · simp only [crossMatrix, if_neg h₁, Matrix.sum_apply]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun u _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Matrix.single_apply_of_ne _ _ _ _ _ fun h => h₂ ?_
        exact (congrArg (fun z => z.1) h.2).symm
    have hG : ∀ r, tipFun b w s (Sum.inr (d, top, back)) (G, j) = some r → r.1.1 = G := by
      intro r hr
      simp only [tipFun] at hr
      split_ifs at hr <;> · obtain rfl := Option.some.inj hr; rfl
    simp only [stringStep, Matrix.of_apply, placeTip, hc]
    rcases h : tipFun b w s (Sum.inr (d, top, back)) (G, j) with _ | r
    · simp
    · simp only [hG r h, Prod.ext_iff (x := Z), ite_and]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The column of a list of steps is the outcome of the walk. -/
theorem prod_stringStep_apply (hΓ : Γ.IsTrivalent) (W : Finset V)
    (l : List (D ⊕ (D × Bool × Bool))) (hv : ∀ d, Sum.inl d ∈ l → Γ.vert d ∈ W) (X : Tip V) (Z) :
    (l.map (stringStep b w s W)).reverse.prod Z (placeTip w W X) =
      match tipWalk b w s l X with
      | some r => if Z = placeTip w W r.1 then iPow r.2 else 0
      | none => 0 := by
  induction l generalizing X with
  | nil => simp [tipWalk, Matrix.one_apply, iPow_values.1]
  | cons a l ih =>
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, Matrix.mul_apply]
    simp only [stringStep_apply b w s hΓ W a (fun d h => hv d (h ▸ List.mem_cons_self)) X, tipWalk]
    rcases h : tipFun b w s a X with _ | r
    · simp
    · simp only [Option.bind_some, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        ih (fun d h => hv d (List.mem_cons_of_mem _ h))]
      rcases h' : tipWalk b w s l r.1 with _ | r'
      · simp
      · simp only [Option.map_some, iPow_add, ite_mul, zero_mul]

/-- The sum over the states of two configurations at the vertices in `W` and over the junctions at
the two ends of a string, which are joined if `Q`. -/
noncomputable def stateSum (W : Finset V) (k k' : E → ℤˣ) (Q : Prop) [Decidable Q]
    (K : Matrix ((W → Σ a b c, (signTheory w).V a b c) × (Σ a b c, (signTheory w).V a b c))
      ((W → Σ a b c, (signTheory w).V a b c) × (Σ a b c, (signTheory w).V a b c)) ℂ) : ℂ :=
  ∑ X' : W → Σ a b c, (signTheory w).V a b c, ∑ X : W → Σ a b c, (signTheory w).V a b c,
    if ∀ (v : W) (r : D), Γ.vert r = v → Γ.IsRoot b.1 r →
        (signTheory w).IsStateAt Γ b.1 (signConfig w k') r (X' v) ∧
          (signTheory w).IsStateAt Γ b.1 (signConfig w k) r (X v) then
      ∑ ψ' : Σ a b c, (signTheory w).V a b c, ∑ ψ : Σ a b c, (signTheory w).V a b c,
        if Q → ψ' = ψ then K (X', ψ') (X, ψ) else 0
    else 0

omit [Fintype V] [Fintype E] in
/-- **The sum over the states and junctions of an open string**, if only one junction at its start
fits. -/
theorem stateSum_eq (hΓ : Γ.IsTrivalent) {W : Finset V} {l : List (D ⊕ (D × Bool × Bool))}
    (hv : ∀ d, Sum.inl d ∈ l → Γ.vert d ∈ W) {Q : Prop} [Decidable Q] (hQ : ¬ Q) {rt : V → D}
    (hrt : ∀ v, Γ.vert (rt v) = v ∧ Γ.IsRoot b.1 (rt v) ∧
      ∀ r, Γ.vert r = v → Γ.IsRoot b.1 r → r = rt v)
    {k k' : E → ℤˣ} (hk : ∀ v ∈ W, Balanced b k (rt v)) (hk' : ∀ v ∈ W, Balanced b k' (rt v))
    (j : ℤˣ × ℤˣ) {n : ZMod 4}
    (hn : (tipWalk b w s l (stateAt b rt k, j)).map Prod.snd = some n)
    (hG : ∀ r ∈ tipWalk b w s l (stateAt b rt k, j), ∀ v ∈ W, r.1.1 v = stateAt b rt k' v)
    (hj : ∀ i, i ≠ j → tipWalk b w s l (stateAt b rt k, i) = none) :
    stateSum b w W k k' Q ((l.map (stringStep b w s W)).reverse.prod) = iPow n := by
  unfold stateSum
  simp only [hQ, false_imp_iff, if_true]
  obtain ⟨⟨X, n⟩, h, rfl⟩ := Option.map_eq_some_iff.1 hn
  replace hG := hG _ h
  have hstate : ∀ X' X : W → Σ a b c, (signTheory w).V a b c,
      (∀ (v : W) (r : D), Γ.vert r = v → Γ.IsRoot b.1 r →
          (signTheory w).IsStateAt Γ b.1 (signConfig w k') r (X' v) ∧
            (signTheory w).IsStateAt Γ b.1 (signConfig w k) r (X v)) ↔
        X' = (fun v => sst w (stateAt b rt k' v.1).1 (stateAt b rt k' v.1).2) ∧
          X = fun v => sst w (stateAt b rt k v.1).1 (stateAt b rt k v.1).2 := by
    intro X' X
    constructor
    · intro h
      have h' := fun v : W => h v _ (hrt v).1 (hrt v).2.1
      simp only [isStateAt_signConfig b w _ (hrt _).2.1] at h'
      exact ⟨funext fun v => (h' v).1.1, funext fun v => (h' v).2.1⟩
    · rintro ⟨rfl, rfl⟩ v r hr hr'
      obtain rfl := (hrt v).2.2 r hr hr'
      simp only [isStateAt_signConfig b w _ (hrt _).2.1]
      exact ⟨⟨rfl, hk' v v.2⟩, rfl, hk v v.2⟩
  rw [Fintype.sum_eq_single (fun v : W => sst w (stateAt b rt k' v.1).1 (stateAt b rt k' v.1).2)
      fun X' hX => Finset.sum_eq_zero fun X _ => if_neg fun h => hX ((hstate X' X).1 h).1,
    Fintype.sum_eq_single (fun v : W => sst w (stateAt b rt k v.1).1 (stateAt b rt k v.1).2)
      fun X hX => if_neg fun h => hX ((hstate _ X).1 h).2, if_pos ((hstate _ _).2 ⟨rfl, rfl⟩)]
  have hcol : ∀ i ψ', (l.map (stringStep b w s W)).reverse.prod
      (fun v : W => sst w (stateAt b rt k' v.1).1 (stateAt b rt k' v.1).2, ψ')
      (fun v : W => sst w (stateAt b rt k v.1).1 (stateAt b rt k v.1).2, sst w i.1 i.2) =
      if i = j ∧ ψ' = sst w X.2.1 X.2.2 then iPow n else 0 := by
    intro i ψ'
    refine (prod_stringStep_apply b w s hΓ W l hv (stateAt b rt k, i) _).trans ?_
    by_cases hi : i = j
    · subst hi
      rw [h]
      refine if_congr ?_ rfl rfl
      simp only [placeTip, Prod.mk.injEq, true_and, and_iff_right_iff_imp]
      exact fun _ => funext fun v => by rw [hG v v.2]
    · rw [hj i hi, if_neg fun h => hi h.1]
  have hψ : ∀ ψ : Σ a b c, (signTheory w).V a b c, ψ = sst w ψ.1 ψ.2.1 := fun ψ =>
    sign_state_ext w rfl rfl
  rw [Fintype.sum_eq_single (sst w X.2.1 X.2.2) fun ψ' hψ' => Finset.sum_eq_zero fun ψ _ => ?_,
    Fintype.sum_eq_single (sst w j.1 j.2) fun ψ hψ' => ?_, hcol j, if_pos ⟨rfl, rfl⟩]
  · rw [hψ ψ, hcol (ψ.1, ψ.2.1), if_neg fun h => hψ' ?_]
    exact (hψ ψ).trans (by rw [← h.1])
  · rw [hψ ψ, hcol (ψ.1, ψ.2.1), if_neg fun h => hψ' h.2]

end FurtherNotions.WalkerWang
