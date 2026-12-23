/-
Two parallel curves over two edges of the theta graph.
-/
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.ThetaStrings

/-!
# Two parallel curves on the theta graph

Two parallel closed curves on the surface of the thickened theta graph, over the edges `0` and `1`,
on which paths with steps sideways can be drawn, and the evaluation of strings with prescribed
junctions in the theories of the group of order two.

## Main definitions

* `FurtherNotions.BoundaryStrings.twinCurves`: the two curves.
* `FurtherNotions.BoundaryStrings.junctionSum`: an entry of a string operator with prescribed junctions.
* `FurtherNotions.BoundaryStrings.stepsPhase`: the phase of the steps of a string.

## Main results

* `FurtherNotions.BoundaryStrings.junctionSum_eq`: the entry is the phase of the steps.
* `FurtherNotions.BoundaryStrings.junctionSum_theta`: the phases of the semions at a vertex of the theta
  graph.
-/

open CombinatorialMapB CombinatorialMapB.ThetaSphere FusionTheory LatticeConjectures
  LatticeConjectures.SignModel FurtherNotions.WalkerWang

set_option synthInstance.maxSize 2000

namespace FurtherNotions.BoundaryStrings

/-- Two points on the middle of each of the edges `0` and `1` in the sheet `top`. -/
abbrev twinMid (top : Bool) (e : Fin 3) (t : Bool) : ℕ := if e ≠ 2 ∧ t = top then 2 else 0

/-- One of the two points on the middle of the edge of a dart. -/
abbrev twinPoint (top : Bool) (d : Fin 6) (i : ℕ)
    (h : i < thetaSphere.sidePoints (twinMid top) (fun _ => 0) d false top) :
    thetaSphere.SidePoint (twinMid top) (fun _ => 0) :=
  ⟨d, false, top, ⟨i, h⟩⟩

/-- Two parallel closed curves over the edges `0` and `1`. -/
def twinCurves (top : Bool) : PlaquetteCurves thetaSphere (Fin 2) where
  trivalent := by decide
  mid := twinMid top
  corner := fun _ => 0
  chord := (((Equiv.swap (twinPoint top 0 0 (by revert top; decide))
      (twinPoint top 1 1 (by revert top; decide))).trans
    (Equiv.swap (twinPoint top 0 1 (by revert top; decide))
      (twinPoint top 1 0 (by revert top; decide)))).trans
    (Equiv.swap (twinPoint top 4 0 (by revert top; decide))
      (twinPoint top 3 1 (by revert top; decide)))).trans
    (Equiv.swap (twinPoint top 4 1 (by revert top; decide))
      (twinPoint top 3 0 (by revert top; decide)))
  start i := twinPoint top 1 i (by revert top i; decide)
  chord_chord := by revert top; decide +kernel
  chord_ne := by revert top; decide +kernel
  chord_vert := by revert top; decide +kernel
  chord_sheet := by revert top; decide +kernel
  noncrossing := by revert top; decide +kernel
  start_mid := by revert top; decide
  cover := cover_of_periodic _ _ 2 (by decide) (by revert top; decide +kernel)
    (by revert top; decide +kernel)

/-- The point at which a path over the edges `1` and `0` enters the vertex `1`: on the curve on
which it started or, one step `aside`, on the other one. -/
def twinPass (top aside : Bool) :
    thetaSphere.SidePoint (twinCurves top).mid (twinCurves top).corner :=
  twinPoint top 3 aside.toNat (by revert top aside; decide)

variable {D V : Type} {E F : Type} [Fintype D] [DecidableEq D] [DecidableEq V]
  [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  (b : {dir : E → D // Γ.IsBranching dir}) (w : Bool) (s : ℤˣ)

omit [DecidableEq D] [DecidableEq V] [DecidableEq E] in
/-- Configurations with different labels differ. -/
theorem signConfig_inj {l l' : E → ℤˣ} :
    (signConfig w l : (z : E ⊕ V) → (signTheory w).SiteBasis Γ z) = signConfig w l' ↔ l = l' := by
  refine ⟨fun h => funext fun e => ?_, fun h => h ▸ rfl⟩
  obtain ⟨d, rfl⟩ := Γ.edge_surjective e
  exact congrArg (fun c => (signTheory w).dartLabel Γ c d) h

/-- The sum, over the states of the configurations `k` and `k'` at the vertices in `W`, of the
entries of `K` with the junction `ψ` at the start of a string and `ψ'` at its end. -/
noncomputable def junctionSum (W : Finset V) (k k' : E → ℤˣ)
    (K : Matrix ((W → Σ a b c, (signTheory w).V a b c) × (Σ a b c, (signTheory w).V a b c))
      ((W → Σ a b c, (signTheory w).V a b c) × (Σ a b c, (signTheory w).V a b c)) ℂ)
    (ψ' ψ : Σ a b c, (signTheory w).V a b c) : ℂ :=
  ∑ X' : W → Σ a b c, (signTheory w).V a b c, ∑ X : W → Σ a b c, (signTheory w).V a b c,
    if ∀ (v : W) (r : D), Γ.vert r = v → Γ.IsRoot b.1 r →
        (signTheory w).IsStateAt Γ b.1 (signConfig w k') r (X' v) ∧
          (signTheory w).IsStateAt Γ b.1 (signConfig w k) r (X v) then K (X', ψ') (X, ψ)
    else 0

/-- The phase of the steps `l` from the configuration `k` and the junction `j` at the start of a
string to `k'` and `j'` at its end, as a power of `i`, if they lead there. -/
def stepsPhase (W : Finset V) (l : List (D ⊕ (D × Bool × Bool))) (rt : V → D) (k k' : E → ℤˣ)
    (j' j : ℤˣ × ℤˣ) : Option (ZMod 4) :=
  (tipWalk b w s l (stateAt b rt k, j)).bind fun r =>
    if (∀ v ∈ W, Balanced b k' (rt v) ∧ stateAt b rt k' v = r.1.1 v) ∧ j' = r.1.2 then some r.2
    else none

/-- **The entries of a string operator with prescribed junctions.** The sum has at most one term,
the phase of the steps. -/
theorem junctionSum_eq (hΓ : Γ.IsTrivalent) {W : Finset V} {l : List (D ⊕ (D × Bool × Bool))}
    (hv : ∀ d, Sum.inl d ∈ l → Γ.vert d ∈ W) {rt : V → D}
    (hrt : ∀ v, Γ.vert (rt v) = v ∧ Γ.IsRoot b.1 (rt v) ∧
      ∀ r, Γ.vert r = v → Γ.IsRoot b.1 r → r = rt v)
    {k k' : E → ℤˣ} (hk : ∀ v ∈ W, Balanced b k (rt v)) (j' j : ℤˣ × ℤˣ) :
    junctionSum b w W k k' (l.map (stringStep b w s W)).reverse.prod (sst w j'.1 j'.2)
      (sst w j.1 j.2) = (stepsPhase b w s W l rt k k' j' j).elim 0 iPow := by
  rw [stepsPhase, junctionSum]
  by_cases hk' : ∀ v ∈ W, Balanced b k' (rt v)
  swap
  · refine (Finset.sum_eq_zero fun X' _ => Finset.sum_eq_zero fun X _ => if_neg fun h => hk'
      fun v hv => ?_).trans ?_
    · exact (((isStateAt_signConfig b w _ (hrt v).2.1 _).1 (h ⟨v, hv⟩ _ (hrt v).1 (hrt v).2.1).1)).2
    · rcases tipWalk b w s l (stateAt b rt k, j) with _ | r
      · rfl
      · rw [Option.bind_some, if_neg fun h => hk' fun v hv => (h.1 v hv).1, Option.elim_none]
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
  refine (prod_stringStep_apply b w s hΓ W l hv (stateAt b rt k, j) _).trans ?_
  rcases tipWalk b w s l (stateAt b rt k, j) with _ | r
  · rfl
  · rw [Option.bind_some, apply_ite fun o : Option (ZMod 4) => o.elim 0 iPow]
    refine if_congr ?_ rfl rfl
    have hinj : ∀ x y : ℤˣ × ℤˣ, sst w x.1 x.2 = sst w y.1 y.2 ↔ x = y := fun x y =>
      ⟨fun h => Prod.ext (congrArg (fun z => z.1) h) (congrArg (fun z => z.2.1) h),
        fun h => by rw [h]⟩
    simp only [placeTip, Prod.mk.injEq, funext_iff, Subtype.forall, hinj]
    exact and_congr_left fun _ => forall₂_congr fun v hv => (and_iff_right (hk' v hv)).symm

/-- The steps of a string at the vertex `0` of the theta graph, from the edge `1` to the edge `0`,
over the edge `2` (`top`) or under it. -/
abbrev thetaSteps (top : Bool) : List (Fin 6 ⊕ (Fin 6 × Bool × Bool)) :=
  [Sum.inl 1, Sum.inr (2, top, true), Sum.inl 2]

/-- A string along one of the two curves makes these steps. -/
theorem chordSteps_twinCurves (top : Bool) :
    ([(twinCurves top).start 0].flatMap fun x =>
      (twinCurves top).chordSteps thetaAlong x ((twinCurves top).chord x)) =
        (thetaSteps top).map Sum.inl := by
  revert top
  decide

/-- The junction of a semion string on an edge, where the leg before it has the label `x`. -/
def semionEnd (x : ℤˣ) : Σ d u, (signTheory true).V (-1) d u := ⟨x, -1 * x, ⟨rfl⟩⟩

/-- Only one pair of junctions fits. -/
theorem stepsPhase_theta : ∀ (top : Bool) (k₀ k₁ : ℤˣ) (k' : Fin 3 → ℤˣ) (x' x : ℤˣ),
    k' 2 = k₀ * k₁ → stepsPhase thetaAlong true (-1) {0} (thetaSteps top) ![1, 4]
        ![k₀, k₁, k₀ * k₁] k' (-1, x') (-1, x) =
      if (x' = -k₀ ∧ x = -k₁) ∧ k' = ![-k₀, -k₁, k₀ * k₁] then
        some (if k₀ * k₁ = 1 then 0 else bif top then 1 else 3) else none := by
  decide +kernel

/-- **The phases of the semions** at the vertex `0` of the theta graph. Only one pair of junctions
fits. If the edge `2` has the label `-1`, then a string over it has the phase `i` and one under it
the phase `-i`. -/
theorem junctionSum_theta (top : Bool) (k₀ k₁ : ℤˣ) {k' : Fin 3 → ℤˣ} (hk' : k' 2 = k₀ * k₁)
    (x' x : ℤˣ) {W : Finset (Fin 2)} (hW : W = {0}) :
    junctionSum thetaAlong true W ![k₀, k₁, k₀ * k₁] k'
        ((thetaSteps top).map (stringStep thetaAlong true (-1) W)).reverse.prod
        ⟨-1, semionEnd x'⟩ ⟨-1, semionEnd x⟩ =
      if (x' = -k₀ ∧ x = -k₁) ∧ k' = ![-k₀, -k₁, k₀ * k₁] then
        if k₀ * k₁ = 1 then 1 else bif top then Complex.I else -Complex.I else 0 := by
  have hv : ∀ d, Sum.inl d ∈ thetaSteps top → thetaSphere.vert d ∈ W := by
    intro d hd
    simp only [thetaSteps, List.mem_cons, Sum.inl.injEq, reduceCtorEq, List.not_mem_nil, false_or,
      or_false] at hd
    rcases hd with rfl | rfl <;> exact hW ▸ by decide
  have hk : ∀ k₀ k₁ : ℤˣ, ∀ v ∈ ({0} : Finset (Fin 2)), Balanced thetaAlong ![k₀, k₁, k₀ * k₁]
      ((![1, 4] : Fin 2 → Fin 6) v) := by
    decide
  refine (junctionSum_eq thetaAlong true (-1) (by decide) hv (rt := ![1, 4]) (by decide)
    (hW ▸ hk k₀ k₁) (-1, x') (-1, x)).trans ?_
  rw [hW, stepsPhase_theta top k₀ k₁ k' x' x hk',
    apply_ite fun o : Option (ZMod 4) => o.elim 0 iPow]
  refine if_congr Iff.rfl ?_ rfl
  rw [Option.elim_some]
  split_ifs
  · exact iPow_values.1
  · cases top
    · rw [cond_false, cond_false, show (3 : ZMod 4) = 1 + 2 from rfl, iPow_add, iPow_values.2.1,
        iPow_values.2.2, mul_neg_one]
    · exact iPow_values.2.1

end FurtherNotions.BoundaryStrings
