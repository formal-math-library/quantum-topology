/-
Evaluation of plaquette operators in the theories of the group of order two.
-/
import Canon.LatticeConjectures.WalkerWang
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.SignSteps

/-!
# Evaluating a loop operator in a theory of `ℤˣ`

Every step of a string has one outcome, whose phase is a power of `i`. `walkFun` computes the
outcome of a list of steps, so that entries of plaquette operators can be checked by evaluation.

* `LatticeConjectures.SignModel.walkFun`: the outcome of a list of steps.
* `LatticeConjectures.SignModel.loopOp_single_of_mem`, `LatticeConjectures.SignModel.loopOp_single`:
  the image of a configuration under a loop operator from the outcome of its steps.
-/

set_option synthInstance.maxSize 2000

namespace LatticeConjectures.SignModel

open FusionTheory CombinatorialMapB Matrix FusionTheory.WalkerWangTest

/-- The power of `i` with a given exponent. -/
noncomputable def iPow (n : ZMod 4) : ℂ := Complex.I ^ n.val

/-- Powers of `i` multiply. -/
theorem iPow_add (m n : ZMod 4) : iPow (m + n) = iPow m * iPow n := by
  rw [iPow, iPow, iPow, ZMod.val_add, ← pow_add,
    ← Nat.mod_add_div (m.val + n.val) 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one,
    Nat.mod_add_div]

/-- Powers of `i` are conjugated by negating the exponent. -/
theorem star_iPow (n : ZMod 4) : star (iPow n) = iPow (-n) := by
  have h : (-n).val = (4 - n.val) % 4 := by revert n; decide
  rw [iPow, iPow, h]
  fin_cases n <;> norm_num [ZMod.val, pow_succ]

/-- The exponent of the cocycle. -/
def cocycleExp (w : Bool) (a b c : ℤˣ) : ZMod 4 :=
  if w = true ∧ a = -1 ∧ b = -1 ∧ c = -1 then 2 else 0

/-- The exponent of the exchange phase. -/
def phaseExp (w : Bool) (a b : ℤˣ) : ZMod 4 :=
  if w = true ∧ a = -1 ∧ b = -1 then 1 else 0

/-- The values of `iPow` at `0`, `1` and `2`. -/
theorem iPow_values : iPow 0 = 1 ∧ iPow 1 = Complex.I ∧ iPow 2 = -1 := by
  refine ⟨pow_zero _, pow_one _, ?_⟩
  rw [iPow, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]

/-- The cocycle is a power of `i`. -/
theorem signCocycle_eq (w : Bool) (a b c : ℤˣ) :
    signCocycle w a b c = iPow (cocycleExp w a b c) := by
  cases w <;> simp [signCocycle, semionCocycle, cocycleExp, iPow_values]
  split_ifs <;> simp [iPow_values]

/-- The exchange phase is a power of `i`. -/
theorem signPhase_eq (w : Bool) (a b : ℤˣ) : signPhase w a b = iPow (phaseExp w a b) := by
  cases w <;> simp [signPhase, semionPhase, phaseExp, iPow_values]
  split_ifs <;> simp [iPow_values]

variable {D V : Type} {E F : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F} {P : Type}
  (L : PlaquetteCurves Γ P) (b : {dir : E → D // Γ.IsBranching dir}) (w : Bool) (s : ℤˣ)

/-- The labels of the vertex states, of the moving junction and of the waiting one. -/
abbrev Walker (V : Type) : Type := (V → ℤˣ × ℤˣ) × (ℤˣ × ℤˣ) × (ℤˣ × ℤˣ)

/-- The outcome of a slide from the state `g` of a vertex and the moving junction `j`. -/
def slideFun (d : D) (g j : ℤˣ × ℤˣ) : Option (((ℤˣ × ℤˣ) × (ℤˣ × ℤˣ)) × ZMod 4) :=
  let x := g.1
  let y := g.2
  if Γ.IsRoot b.1 d then
    if b.1 (Γ.edge d) = d then
      if j = (s, s * (x * y)) then
        some (((s * x, y), (s, s * x)), -cocycleExp w s (s * x) y)
      else none
    else if j = (x * y, s) then some (((x, y * s), (y, s)), cocycleExp w x y s) else none
  else if Γ.IsRoot b.1 (Γ.rot d) then
    if b.1 (Γ.edge d) = d then
      if j = (s, s * x) then some (((s * x, y), (s, s * (x * y))), cocycleExp w s (s * x) y)
      else none
    else if j = (y, s) then some (((x, y * s), (x * y, s)), -cocycleExp w x y s) else none
  else if b.1 (Γ.edge d) = d then
    if j = (s, s * y) then some (((x * s, s * y), (x, s)), -cocycleExp w x s (s * y)) else none
  else if j = (x, s) then some (((x * s, s * y), (s, s * y)), cocycleExp w x s (s * y)) else none

/-- The outcome of a step. -/
def stepFun : LoopStep D → Walker V → Option (Walker V × ZMod 4)
  | Sum.inl (Sum.inl d), X =>
    (slideFun b w s d (X.1 (Γ.vert d)) X.2.1).map fun r =>
      ((Function.update X.1 (Γ.vert d) r.1.1, r.1.2, X.2.2), r.2)
  | Sum.inl (Sum.inr (d, top, back)), X =>
    if b.1 (Γ.edge d) = d then
      if X.2.1.2 = s then
        some ((X.1, (s, X.2.1.1), X.2.2),
          bif top then -phaseExp w s X.2.1.1 else phaseExp w X.2.1.1 s)
      else none
    else if X.2.1.1 = s then
      some ((X.1, (X.2.1.2, s), X.2.2),
        (bif top then phaseExp w s X.2.1.2 else -phaseExp w X.2.1.2 s) +
          bif back then bif top then phaseExp w s s else -phaseExp w s s else 0)
    else none
  | Sum.inr (Sum.inl top), X => some (X, bif top then -phaseExp w s s else phaseExp w s s)
  | Sum.inr (Sum.inr (down, above)), X =>
    if X.2.1.1 = s ∧ X.2.2 = X.2.1 then
      some ((X.1, (s, s * X.2.1.2), (s, s * X.2.1.2)),
        bif xor down above then phaseExp w s s else -phaseExp w s s)
    else none

/-- The outcome of a list of steps, the first one first. -/
def walkFun : List (LoopStep D) → Walker V → Option (Walker V × ZMod 4)
  | [], X => some (X, 0)
  | a :: l, X => (stepFun b w s a X).bind fun r => (walkFun l r.1).map fun r' => (r'.1, r'.2 + r.2)

variable (p : P)

/-- The states that the labels of a walker stand for. -/
def place (X : Walker V) :
    (L.plaquetteVertices p → Σ a b c, (signTheory w).V a b c) ×
      ((Σ a b c, (signTheory w).V a b c) × (Σ a b c, (signTheory w).V a b c)) :=
  (fun v => sst w (X.1 v.1).1 (X.1 v.1).2, sst w X.2.1.1 X.2.1.2, sst w X.2.2.1 X.2.2.2)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The slide has the outcome that `slideFun` computes. -/
theorem isCol_slideFun {d : D} {g j g' j' : ℤˣ × ℤˣ} {n : ZMod 4}
    (h : slideFun b w s d g j = some ((g', j'), n)) :
    IsCol ((signTheory w).slideMatrix Γ b s d) (sst w g.1 g.2, sst w j.1 j.2)
      (sst w g'.1 g'.2, sst w j'.1 j'.2) (iPow n) := by
  obtain ⟨x, y⟩ := g
  simp only [slideFun] at h
  split_ifs at h with h₁ h₂ h₃ h₃ h₂ h₃ h₃ h₄ h₅ h₅
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    subst j
  all_goals simp only [← star_iPow, ← signCocycle_eq]
  · exact slide_root_out b w s x y h₁ h₂
  · exact slide_root_in b w s x y h₁ h₂
  · exact slide_before_out b w s x y h₁ ‹_› ‹_›
  · exact slide_before_in b w s x y h₁ ‹_› ‹_›
  · exact slide_legs_out b w s x y h₁ ‹_› ‹_›
  · exact slide_legs_in b w s x y h₁ ‹_› ‹_›

/-- A splitting space of a theory of `ℤˣ` has one basis vector or none. -/
theorem card_V_sign (a b c : ℤˣ) :
    Fintype.card ((signTheory w).V a b c) = if a * b = c then 1 else 0 := by
  rw [← Finset.card_univ, Finset.card_eq_sum_ones, sum_V_sign]
  rfl

/-- The passage of the waiting junction has one outcome. -/
theorem isCol_passMatrix (y : ℤˣ) (down above : Bool) :
    IsCol (passMatrix (signTheory w) (signBraiding w) s down above)
      (sst w s y, sst w s y) (sst w s (s * y), sst w s (s * y))
      (bif xor down above then signPhase w s s else star (signPhase w s s)) := by
  intro Z
  have hss : ∀ u : ℤˣ, s * (s * u) = u := fun u => by
    rw [← mul_assoc, ← sq, Int.units_sq, one_mul]
  have h0 : ∀ (P' Q' : (Σ a b c, (signTheory w).V a b c) × (Σ a b c, (signTheory w).V a b c))
      (k : ℂ), Q' ≠ (sst w s y, sst w s y) → Matrix.single P' Q' k Z (sst w s y, sst w s y) = 0 :=
    fun P' Q' k h => Matrix.single_apply_of_ne _ _ _ _ _ (fun e => h e.2)
  unfold passMatrix
  dsimp only
  cases down
  · rw [Matrix.sum_apply, Fintype.sum_eq_single (s * y), Matrix.sum_apply,
      Fintype.sum_eq_single y, Matrix.sum_apply, Fintype.sum_eq_single (s * y), Matrix.sum_apply,
      Fintype.sum_eq_single y]
    · rw [Matrix.sum_apply, sum_V_sign, dif_pos rfl]
      rw [Matrix.sum_apply, sum_V_sign, dif_pos rfl]
      rw [Matrix.sum_apply, sum_V_sign, dif_pos (hss y)]
      rw [Matrix.sum_apply, sum_V_sign, dif_pos (hss y)]
      rcases Int.units_eq_one_or s with rfl | rfl <;>
        rcases Int.units_eq_one_or y with rfl | rfl <;>
        cases above <;> cases w <;>
        simp +decide [sst, card_V_sign, UnitsInt.univ, signTheory_F, signCocycle,
          semionCocycle, signBraiding_R, signPhase, semionPhase, Matrix.single_apply,
          eq_comm (a := Z)] <;> rfl
    all_goals
      intro u hu
      repeat
        rw [Matrix.sum_apply]
        refine Finset.sum_eq_zero fun _ _ => ?_
      rw [if_neg Bool.false_ne_true]
      apply h0
      intro h
      have h₁ := congrArg (fun z => (z.1.2.1, z.1.2.2.1, z.2.2.2.1)) h
      simp only [sst, Prod.mk.injEq] at h₁
      first
        | exact hu h₁.2.1
        | exact hu h₁.1
        | exact hu h₁.2.2
        | exact hu (((‹(signTheory w).V s (s * y) u›).down).symm.trans (hss y))
  · rw [Matrix.sum_apply, Fintype.sum_eq_single y, Matrix.sum_apply,
      Fintype.sum_eq_single (s * y), Matrix.sum_apply, Fintype.sum_eq_single y, Matrix.sum_apply,
      Fintype.sum_eq_single (s * y)]
    · rw [Matrix.sum_apply, sum_V_sign, dif_pos (hss y)]
      rw [Matrix.sum_apply, sum_V_sign, dif_pos (hss y)]
      rw [Matrix.sum_apply, sum_V_sign, dif_pos rfl]
      rw [Matrix.sum_apply, sum_V_sign, dif_pos rfl]
      rcases Int.units_eq_one_or s with rfl | rfl <;>
        rcases Int.units_eq_one_or y with rfl | rfl <;>
        cases above <;> cases w <;>
        simp +decide [sst, card_V_sign, UnitsInt.univ, signTheory_F, signCocycle,
          semionCocycle, qdim_signTheory, signBraiding_R, signPhase, semionPhase,
          Matrix.single_apply, eq_comm (a := Z)] <;> rfl
    all_goals
      intro u hu
      repeat
        rw [Matrix.sum_apply]
        refine Finset.sum_eq_zero fun _ _ => ?_
      rw [if_pos rfl]
      apply h0
      intro h
      have h₁ := congrArg (fun z => (z.1.2.1, z.1.2.2.1, z.2.2.1)) h
      simp only [sst, Prod.mk.injEq] at h₁
      first
        | exact hu h₁.2.1
        | exact hu h₁.1
        | exact hu h₁.2.2
        | exact hu ((hss u).symm.trans (congrArg (s * ·) (‹(signTheory w).V s u y›).down))

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A step has the outcome that `stepFun` computes. -/
theorem isCol_stepFun {a : LoopStep D} {X X' : Walker V} {n : ZMod 4}
    (hv : ∀ d, a = Sum.inl (Sum.inl d) → Γ.vert d ∈ L.plaquetteVertices p)
    (h : stepFun b w s a X = some (X', n)) :
    IsCol (L.stepMatrix (signTheory w) (signBraiding w) b p s a) (place L w p X) (place L w p X')
      (iPow n) := by
  obtain ⟨G, j, j₀⟩ := X
  intro Z
  obtain ((d | ⟨d, top, back⟩) | (top | ⟨down, above⟩)) := a
  · simp only [stepFun, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨⟨g', j'⟩, m⟩, hs, rfl, rfl⟩ := h
    have hd := hv d rfl
    simp only [PlaquetteCurves.stepMatrix, Matrix.of_apply, dif_pos hd, place]
    rw [isCol_slideFun b w s hs]
    by_cases hZ : Z = (fun v => sst w (Function.update G (Γ.vert d) g' v.1).1
        (Function.update G (Γ.vert d) g' v.1).2, sst w j'.1 j'.2, sst w j₀.1 j₀.2)
    · subst hZ
      refine ((if_pos ⟨fun v hv' => ?_, rfl⟩).trans (if_pos ?_)).trans (if_pos rfl).symm
      · simp
      · have hne : v.1 ≠ Γ.vert d := fun e => hv' (Subtype.ext e)
        simp [Function.update_of_ne hne]
    · refine Eq.trans ?_ (if_neg hZ).symm
      split_ifs with h1 h2
      · refine absurd (Prod.ext (funext fun v => ?_) (Prod.ext (Prod.mk.inj h2).2 h1.2)) hZ
        by_cases hv' : v = ⟨Γ.vert d, hd⟩
        · subst hv'
          simp only [Function.update_self]
          exact (Prod.mk.inj h2).1
        · have hne : v.1 ≠ Γ.vert d := fun e => hv' (Subtype.ext e)
          simp only [Function.update_of_ne hne]
          exact h1.1 v hv'
      · rfl
      · rfl
  · have hc : ∃ j', X' = (G, j', j₀) ∧
        IsCol ((signTheory w).crossMatrix (signBraiding w) Γ b s d top back) (sst w j.1 j.2)
          (sst w j'.1 j'.2) (iPow n) := by
      simp only [stepFun] at h
      split_ifs at h with h₁ h₂ h₂
      all_goals
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨_, rfl, ?_⟩
      · rw [h₂]
        convert cross_out b w s j.1 h₁ top back using 1
        cases top <;> simp [signPhase_eq, star_iPow]
      · rw [h₂]
        convert cross_in b w s j.2 h₁ top back using 1
        cases top <;> cases back <;> simp [signPhase_eq, star_iPow, iPow_add]
    obtain ⟨j', rfl, hc⟩ := hc
    simp only [PlaquetteCurves.stepMatrix, Matrix.of_apply, place]
    rw [hc]
    by_cases hZ : Z = ((fun v => sst w (G v.1).1 (G v.1).2), sst w j'.1 j'.2, sst w j₀.1 j₀.2)
    · subst hZ
      exact ((if_pos ⟨rfl, rfl⟩).trans (if_pos rfl)).trans (if_pos rfl).symm
    · refine Eq.trans ?_ (if_neg hZ).symm
      split_ifs with h1 h2
      · exact absurd (Prod.ext h1.1 (Prod.ext h2 h1.2)) hZ
      · rfl
      · rfl
  · simp only [stepFun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [PlaquetteCurves.stepMatrix, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      topologicalSpin_signBraiding, mul_ite, mul_one, mul_zero]
    cases top <;> simp [signPhase_eq, star_iPow]
  · simp only [stepFun] at h
    split_ifs at h with h₁
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hj, hj₀⟩ := h₁
    subst hj₀
    obtain ⟨j₁, j₂⟩ := j₀
    subst hj
    simp only [PlaquetteCurves.stepMatrix, Matrix.of_apply, place]
    rw [isCol_passMatrix]
    have hn : (bif xor down above then signPhase w j₁ j₁ else star (signPhase w j₁ j₁)) =
        iPow (bif xor down above then phaseExp w j₁ j₁ else -phaseExp w j₁ j₁) := by
      cases down <;> cases above <;> simp [signPhase_eq, star_iPow]
    rw [hn]
    by_cases hZ : Z = ((fun v => sst w (G v.1).1 (G v.1).2), sst w j₁ (j₁ * j₂),
        sst w j₁ (j₁ * j₂))
    · subst hZ
      exact ((if_pos rfl).trans (if_pos rfl)).trans (if_pos rfl).symm
    · refine Eq.trans ?_ (if_neg hZ).symm
      split_ifs with h1 h2
      · exact absurd (Prod.ext h1 h2) hZ
      · rfl
      · rfl

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A list of steps has the outcome that `walkFun` computes. -/
theorem isCol_walkFun : ∀ (l : List (LoopStep D)) (X X' : Walker V) (n : ZMod 4),
    (∀ d, Sum.inl (Sum.inl d) ∈ l → Γ.vert d ∈ L.plaquetteVertices p) →
    walkFun b w s l X = some (X', n) →
    IsCol ((l.map (L.stepMatrix (signTheory w) (signBraiding w) b p s)).reverse.prod)
      (place L w p X) (place L w p X') (iPow n)
  | [], X, X', n, _, h => by
    simp only [walkFun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa [iPow] using isCol_nil (L.stepMatrix (signTheory w) (signBraiding w) b p s)
      (place L w p X)
  | a :: l, X, X', n, hv, h => by
    simp only [walkFun, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨X₁, n₁⟩, h₁, ⟨X₂, n₂⟩, h₂, rfl, rfl⟩ := h
    rw [iPow_add]
    exact isCol_steps _
      (isCol_stepFun L b w s p (fun d e => hv d (e ▸ List.mem_cons_self)) h₁)
      (isCol_walkFun l X₁ X₂ n₂ (fun d e => hv d (List.mem_cons_of_mem _ e)) h₂)

/-- The root of each vertex gives the state of a configuration with the labels `l` there. -/
def stateAt (rt : V → D) (l : E → ℤˣ) (v : V) : ℤˣ × ℤˣ :=
  (l (Γ.edge (Γ.firstLeg b.1 (rt v))), l (Γ.edge (Γ.secondLeg b.1 (rt v))))

/-- The labels fuse at the root. -/
def Balanced (l : E → ℤˣ) (r : D) : Prop :=
  l (Γ.edge (Γ.firstLeg b.1 r)) * l (Γ.edge (Γ.secondLeg b.1 r)) = l (Γ.edge r)

instance instDecidableBalanced (l : E → ℤˣ) (r : D) : Decidable (Balanced b l r) := by
  unfold Balanced
  infer_instance

/-- The first junction of a curve on an edge with the label `old`. -/
def firstJunction (old : ℤˣ) (out : Bool) : ℤˣ × ℤˣ :=
  bif out then (s, s * old) else (s, old)

/-- The weight of the two ends: one pair of junctions has weight one, all others none. -/
theorem endWeight_signTheory (old new : ℤˣ) (out : Bool) (ψ ψ' : Σ a b c, (signTheory w).V a b c) :
    PlaquetteCurves.endWeight (signTheory w) s old new out ψ ψ' =
      if ψ = sst w (firstJunction s old out).1 (firstJunction s old out).2 ∧
          ψ' = sst w s (bif out then new else s * new) then 1 else 0 := by
  obtain ⟨a, a', c, ⟨ha⟩⟩ := ψ
  obtain ⟨a₁, a₁', c₁, ⟨ha₁⟩⟩ := ψ'
  subst ha ha₁
  have hss : ∀ u : ℤˣ, s * (s * u) = u := fun u => by
    rw [← mul_assoc, ← sq, Int.units_sq, one_mul]
  cases out
  · simp only [PlaquetteCurves.endWeight, Bool.false_eq_true, if_false, firstJunction,
      cond_false]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨e₁, e₂, e₃, e₄⟩
      exact ⟨sign_state_ext w e₁ e₃,
        sign_state_ext w e₂ (show a₁' = s * new by rw [← e₄, e₂, hss])⟩
    · rintro ⟨h₁, h₂⟩
      obtain ⟨e₁, e₃⟩ := Prod.mk.inj (congrArg (fun z => (z.1, z.2.1)) h₁)
      obtain ⟨e₂, e₄⟩ := Prod.mk.inj (congrArg (fun z => (z.1, z.2.1)) h₂)
      exact ⟨e₁, e₂, e₃, by simp only [sst] at e₂ e₄ ⊢; rw [e₂, e₄, hss]⟩
  · simp only [PlaquetteCurves.endWeight, if_true, qdim_signTheory, mul_one, div_one,
      Complex.ofReal_one, firstJunction, cond_true]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨e₁, e₂, e₃, e₄⟩
      exact ⟨sign_state_ext w e₁ (show a' = s * old by rw [← e₃, e₁, hss]),
        sign_state_ext w e₂ e₄⟩
    · rintro ⟨h₁, h₂⟩
      obtain ⟨e₁, e₃⟩ := Prod.mk.inj (congrArg (fun z => (z.1, z.2.1)) h₁)
      obtain ⟨e₂, e₄⟩ := Prod.mk.inj (congrArg (fun z => (z.1, z.2.1)) h₂)
      exact ⟨e₁, e₂, by simp only [sst] at e₁ e₃ ⊢; rw [e₁, e₃, hss], e₄⟩

/-- The image of a configuration under a loop operator, from the outcome of the steps; the labels
only need to fuse at the vertices of the curve. -/
theorem loopOp_single_of_mem (steps : List (LoopStep D)) (hsteps : L.loopSteps b p = steps)
    (rt : V → D) (hrt : ∀ v, Γ.vert (rt v) = v ∧ Γ.IsRoot b.1 (rt v) ∧
      ∀ r, Γ.vert r = v → Γ.IsRoot b.1 r → r = rt v)
    (hv : ∀ d, Sum.inl (Sum.inl d) ∈ steps → Γ.vert d ∈ L.plaquetteVertices p)
    (hE : ∀ e, (∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e) ∨
      ∃ v ∈ L.plaquetteVertices p, e = Γ.edge (Γ.firstLeg b.1 (rt v)) ∨
        e = Γ.edge (Γ.secondLeg b.1 (rt v)) ∨ e = Γ.edge (rt v))
    (l l' : E → ℤˣ) (hl : ∀ v ∈ L.plaquetteVertices p, Balanced b l (rt v))
    (hl' : ∀ v ∈ L.plaquetteVertices p, Balanced b l' (rt v))
    (hout : ∀ e, (∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e) → l' e = l e)
    {G' : V → ℤˣ × ℤˣ} {j : ℤˣ × ℤˣ} {n : ZMod 4}
    (hwalk : let out := decide (b.1 (Γ.edge (L.start p).1) = (L.start p).1)
      let j₀ := firstJunction s (l (Γ.edge (b.1 (Γ.edge (L.start p).1)))) out
      walkFun b w s steps (stateAt b rt l, j₀, j₀) = some ((G', j, j), n) ∧
        j = firstJunction s (l' (Γ.edge (b.1 (Γ.edge (L.start p).1)))) (!out) ∧
        ∀ v ∈ L.plaquetteVertices p, G' v = stateAt b rt l' v) :
    L.loopOp (signTheory w) (signBraiding w) b p s (EuclideanSpace.single (signConfig w l) 1) =
      iPow n • EuclideanSpace.single (signConfig w l') 1 := by
  obtain ⟨hwalk, hj, hG⟩ := hwalk
  refine PiLp.ext fun c' => ?_
  obtain ⟨m, rfl⟩ := exists_eq_signConfig w c'
  rw [PlaquetteCurves.loopOp, toEuclideanCLM_single]
  simp only [Matrix.of_apply, WithLp.ofLp_smul, Pi.smul_apply, EuclideanSpace.single,
    smul_eq_mul]
  have hlab : ∀ (k : E → ℤˣ) e,
      (signTheory w).dartLabel Γ (signConfig w k) (b.1 e) = k e := fun k e =>
    congrArg k (b.2.1 e)
  simp only [hlab]
  set e₀ := Γ.edge (L.start p).1 with he₀
  set out := decide (b.1 e₀ = (L.start p).1) with hout'
  set j₀ := firstJunction s (l (Γ.edge (b.1 e₀))) out with hj₀
  have he : Γ.edge (b.1 e₀) = e₀ := b.2.1 e₀
  rw [he] at hj₀ hj
  have hcol := isCol_walkFun L b w s p steps (stateAt b rt l, j₀, j₀) (G', j, j) n hv hwalk
  rw [← hsteps] at hcol
  have hst : ∀ (k : E → ℤˣ) (X : L.plaquetteVertices p → Σ a b c, (signTheory w).V a b c),
      (∀ v : L.plaquetteVertices p, (signTheory w).IsStateAt Γ b.1 (signConfig w k) (rt v) (X v))
        ↔ X = (fun v : L.plaquetteVertices p =>
            sst w (stateAt b rt k v.1).1 (stateAt b rt k v.1).2) ∧
          ∀ v ∈ L.plaquetteVertices p, Balanced b k (rt v) := by
    intro k X
    simp only [isStateAt_signConfig b w k (hrt _).2.1]
    exact ⟨fun h => ⟨funext fun v => (h v).1, fun v hv => (h ⟨v, hv⟩).2⟩,
      fun h v => ⟨congrFun h.1 v, h.2 v.1 v.2⟩⟩
  have hstate : ∀ (X' X : L.plaquetteVertices p → Σ a b c, (signTheory w).V a b c),
      (∀ (v : L.plaquetteVertices p) (r : D), Γ.vert r = v → Γ.IsRoot b.1 r →
          (signTheory w).IsStateAt Γ b.1 (signConfig w m) r (X' v) ∧
            (signTheory w).IsStateAt Γ b.1 (signConfig w l) r (X v)) ↔
        (X' = fun v : L.plaquetteVertices p =>
            sst w (stateAt b rt m v.1).1 (stateAt b rt m v.1).2) ∧
          (∀ v ∈ L.plaquetteVertices p, Balanced b m (rt v)) ∧
          X = (fun v : L.plaquetteVertices p =>
              sst w (stateAt b rt l v.1).1 (stateAt b rt l v.1).2) := by
    intro X' X
    constructor
    · intro h
      have h' := fun v : L.plaquetteVertices p => h v _ (hrt v).1 (hrt v).2.1
      exact ⟨((hst m X').1 fun v => (h' v).1).1, ((hst m X').1 fun v => (h' v).1).2,
        ((hst l X).1 fun v => (h' v).2).1⟩
    · rintro ⟨h₁, h₂, h₃⟩ v r hr hr'
      obtain rfl := (hrt v).2.2 r hr hr'
      exact ⟨(hst m X').2 ⟨h₁, h₂⟩ v, (hst l X).2 ⟨h₃, hl⟩ v⟩
  have hw := endWeight_signTheory w s (l e₀) (m e₀) out
  rw [← hj₀] at hw
  by_cases hm : m = l'
  · subst hm
    rw [PiLp.single_apply, if_pos rfl, mul_one]
    refine (if_pos ⟨fun e h => hout e h, fun _ _ => rfl⟩).trans ?_
    rw [Fintype.sum_eq_single (fun v : L.plaquetteVertices p =>
        sst w (stateAt b rt m v.1).1 (stateAt b rt m v.1).2)
        fun X' hX => Finset.sum_eq_zero fun X _ => if_neg fun h => hX ((hstate X' X).1 h).1,
      Fintype.sum_eq_single (fun v : L.plaquetteVertices p =>
          sst w (stateAt b rt l v.1).1 (stateAt b rt l v.1).2)
        fun X hX => if_neg fun h => hX ((hstate _ X).1 h).2.2,
      if_pos ((hstate _ _).2 ⟨rfl, hl', rfl⟩)]
    have hj' : sst w s (bif out then m e₀ else s * m e₀) = sst w j.1 j.2 := by
      rw [hj]
      cases out <;> rfl
    simp only [hw, hj', ite_mul, one_mul, zero_mul, ite_and, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine (hcol _).trans (if_pos ?_)
    exact Prod.ext (funext fun v => by simp only [place, hG v.1 v.2]) rfl
  · have hne : signConfig (Γ := Γ) w m ≠ signConfig w l' := fun h => hm (funext fun e => by
      simpa only [hlab] using congrArg (fun c => (signTheory w).dartLabel Γ c (b.1 e)) h)
    rw [PiLp.single_apply, if_neg hne, mul_zero]
    split_ifs with hc
    swap; · rfl
    refine Finset.sum_eq_zero fun X' _ => Finset.sum_eq_zero fun X _ => ?_
    split_ifs with h
    swap; · rfl
    obtain ⟨rfl, hbal, rfl⟩ := (hstate X' X).1 h
    refine Finset.sum_eq_zero fun ψ _ => Finset.sum_eq_zero fun ψ' _ => ?_
    rw [hw]
    split_ifs with hψ
    swap; · rw [zero_mul]
    obtain ⟨rfl, rfl⟩ := hψ
    rw [one_mul]
    refine (hcol _).trans (if_neg fun hZ => hm (funext fun e => ?_))
    rcases hE e with he' | ⟨v, hv', he'⟩
    · exact (hc.1 e he').trans (hout e he').symm
    · have hs := congrFun (congrArg Prod.fst hZ) ⟨v, hv'⟩
      simp only [place, hG v hv'] at hs
      have hs₁ : (stateAt b rt m v).1 = (stateAt b rt l' v).1 := congrArg (fun z => z.1) hs
      have hs₂ : (stateAt b rt m v).2 = (stateAt b rt l' v).2 := congrArg (fun z => z.2.1) hs
      rcases he' with rfl | rfl | rfl
      · exact hs₁
      · exact hs₂
      · exact (hbal v hv').symm.trans ((congrArg₂ (· * ·) hs₁ hs₂).trans (hl' v hv'))

/-- The image of a configuration under a loop operator, from the outcome of the steps. -/
theorem loopOp_single (steps : List (LoopStep D)) (hsteps : L.loopSteps b p = steps)
    (rt : V → D) (hrt : ∀ v, Γ.vert (rt v) = v ∧ Γ.IsRoot b.1 (rt v) ∧
      ∀ r, Γ.vert r = v → Γ.IsRoot b.1 r → r = rt v)
    (hv : ∀ d, Sum.inl (Sum.inl d) ∈ steps → Γ.vert d ∈ L.plaquetteVertices p)
    (hE : ∀ e, (∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e) ∨
      ∃ v ∈ L.plaquetteVertices p, e = Γ.edge (Γ.firstLeg b.1 (rt v)) ∨
        e = Γ.edge (Γ.secondLeg b.1 (rt v)) ∨ e = Γ.edge (rt v))
    (l l' : E → ℤˣ) (hl : ∀ v, Balanced b l (rt v)) (hl' : ∀ v, Balanced b l' (rt v))
    (hout : ∀ e, (∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e) → l' e = l e)
    {G' : V → ℤˣ × ℤˣ} {j : ℤˣ × ℤˣ} {n : ZMod 4}
    (hwalk : let out := decide (b.1 (Γ.edge (L.start p).1) = (L.start p).1)
      let j₀ := firstJunction s (l (Γ.edge (b.1 (Γ.edge (L.start p).1)))) out
      walkFun b w s steps (stateAt b rt l, j₀, j₀) = some ((G', j, j), n) ∧
        j = firstJunction s (l' (Γ.edge (b.1 (Γ.edge (L.start p).1)))) (!out) ∧
        ∀ v ∈ L.plaquetteVertices p, G' v = stateAt b rt l' v) :
    L.loopOp (signTheory w) (signBraiding w) b p s (EuclideanSpace.single (signConfig w l) 1) =
      iPow n • EuclideanSpace.single (signConfig w l') 1 :=
  loopOp_single_of_mem L b w s p steps hsteps rt hrt hv hE l l' (fun v _ => hl v)
    (fun v _ => hl' v) hout hwalk

end LatticeConjectures.SignModel
