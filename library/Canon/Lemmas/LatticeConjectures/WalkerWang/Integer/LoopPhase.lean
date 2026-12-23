import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.SelfCrossing
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.ChordPhase
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.EdgeChains
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.Outflow
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.PlaquetteFlux
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Walk

/-!
# The phase of the steps along a whole curve

Before its chord number `k` the moving end of a string with label `s` has changed the flows by `s`
times an integer function on the darts: the middles where the chords laid before end, less those
where they start, less the middle at which the chord `k` starts. The potentials of this function
turn the phase of each chord into the pairing with the flows before the string was laid and a
multiple of the pairing of `s` with itself.

## Main definitions

* `LatticeConjectures.midIndicator`: the dart of a point on the middle of an edge.
* `LatticeConjectures.PlaquetteCurves.behindFlow`: the integer change of the flows.

## Main results

* `LatticeConjectures.PointedLift.ofMul_walkPhase_loopSteps`: the phase of the steps of a curve.
* `LatticeConjectures.PointedLift.flow_labelsAfter_loopSteps`: the flows after a curve.
-/

namespace LatticeConjectures

open CombinatorialMapB Function

universe u

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*}
  (Γ : CombinatorialMapB D V E F) {mid : E → Bool → ℕ} {corner : D → ℕ}

/-- One at the dart of a point on the middle of an edge, zero elsewhere and for corners. -/
def midIndicator (a : Γ.SidePoint mid corner) (d : D) : ℤ :=
  if a.2.1 = false ∧ a.1 = d then 1 else 0

/-- The potential of the indicator of a point on the middle of an edge. -/
theorem pointPotential_midIndicator [DecidableEq V] (r : V → D) (dir : E → D)
    (hΓ : Γ.IsTrivalent) (hr : ∀ v, Γ.vert (r v) = v) (a x : Γ.SidePoint mid corner) :
    pointPotential Γ r dir (midIndicator Γ a) x =
      if a.2.1 = false then passedKernel Γ r dir a x else 0 := by
  rw [pointPotential_eq_sum Γ r dir hΓ hr, Fintype.sum_eq_single a.1 fun d hd => by
    simp [midIndicator, hd.symm]]
  cases hc : a.2.1 <;> simp [midIndicator, passedKernel, hc]

/-- The total at a vertex of the indicator of a point on the middle of an edge. -/
theorem midIndicator_total [DecidableEq V] (hΓ : Γ.IsTrivalent) (a : Γ.SidePoint mid corner)
    (d : D) :
    midIndicator Γ a d + midIndicator Γ a (Γ.rot d) + midIndicator Γ a (Γ.rot (Γ.rot d)) =
      if a.2.1 = false ∧ Γ.vert a.1 = Γ.vert d then 1 else 0 := by
  cases hc : a.2.1
  · by_cases hv : Γ.vert a.1 = Γ.vert d
    · rcases hΓ.eq_or_eq_or_eq_of_vert_eq hv with e | e | e <;>
        simp [midIndicator, hc, e, Γ.vert_rot_apply, hΓ.rot_ne, hΓ.rot_rot_ne,
          (hΓ.rot_ne _).symm, (hΓ.rot_rot_ne _).symm]
    · have h1 : a.1 ≠ d := fun e => hv (e ▸ rfl)
      have h2 : a.1 ≠ Γ.rot d := fun e => hv (by rw [e, Γ.vert_rot_apply])
      have h3 : a.1 ≠ Γ.rot (Γ.rot d) :=
        fun e => hv (by rw [e, Γ.vert_rot_apply, Γ.vert_rot_apply])
      simp [midIndicator, hv, h1, h2, h3]
  · simp [midIndicator, hc]

namespace PlaquetteCurves

variable {Γ} {P : Type*} (L : PlaquetteCurves Γ P)

/-- The integer change of the flows before the chord number `k` of the curve of `p`, apart from
the moving end: the middles at which chords before it end, less those at which chords up to it
start. -/
def behindFlow (p : P) (k : ℕ) : D → ℤ :=
  (∑ i ∈ Finset.range k, (midIndicator Γ (L.chord (L.next^[i] (L.start p))) -
      midIndicator Γ (L.next^[i] (L.start p)))) -
    midIndicator Γ (L.next^[k] (L.start p))

/-- The change grows by the exit of a chord and the next entry. -/
theorem behindFlow_succ (p : P) (k : ℕ) :
    L.behindFlow p (k + 1) = L.behindFlow p k + (midIndicator Γ (L.chord (L.next^[k] (L.start p))) -
      midIndicator Γ (L.next^[k + 1] (L.start p))) := by
  simp only [behindFlow, Finset.sum_range_succ]
  abel

/-- The total of the change at a vertex: only the start of the chord remains. -/
theorem behindFlow_total [DecidableEq V] (p : P) (k : ℕ) (d : D) :
    L.behindFlow p k d + L.behindFlow p k (Γ.rot d) + L.behindFlow p k (Γ.rot (Γ.rot d)) =
      -if Γ.vert (L.next^[k] (L.start p)).1 = Γ.vert d then 1 else 0 := by
  induction k with
  | zero =>
    have h := midIndicator_total Γ L.trivalent (L.start p) d
    simp only [L.start_mid p, true_and] at h
    simp only [behindFlow, Finset.range_zero, Finset.sum_empty, zero_sub, iterate_zero_apply,
      Pi.neg_apply]
    by_cases hv : Γ.vert (L.start p).1 = Γ.vert d <;> simp [hv] at h ⊢ <;> linarith
  | succ k ih =>
    have e₁ := midIndicator_total Γ L.trivalent (L.chord (L.next^[k] (L.start p))) d
    have e₂ := midIndicator_total Γ L.trivalent (L.next^[k + 1] (L.start p)) d
    rw [L.chord_vert] at e₁
    have e₃ : L.next^[k + 1] (L.start p) = joinPoint (L.chord (L.next^[k] (L.start p))) :=
      iterate_succ_apply' _ _ _
    simp only [behindFlow_succ, Pi.add_apply, Pi.sub_apply]
    rw [e₃, joinPoint_side] at e₂
    rw [e₃]
    cases hc : (L.chord (L.next^[k] (L.start p))).2.1
    · simp only [hc, true_and] at e₁ e₂
      linear_combination ih + e₁ - e₂
    · have hd := congrArg Γ.vert (joinPoint_dart_of_corner hc)
      rw [L.chord_vert] at hd
      simp only [hc, Bool.true_eq_false, false_and, ↓reduceIte] at e₁ e₂
      rw [if_congr (by rw [hd]) rfl rfl]
      linear_combination ih + e₁ - e₂

/-- The potential of the change at a point: the passed points of the chords before, less those
of the starting one. -/
theorem pointPotential_behindFlow [DecidableEq V] (r : V → D) (dir : E → D)
    (hr : ∀ v, Γ.vert (r v) = v) (p : P) (k : ℕ) (q : Γ.SidePoint L.mid L.corner) :
    pointPotential Γ r dir (L.behindFlow p k) q =
      (∑ i ∈ Finset.range k, (passedKernel Γ r dir (L.chord (L.next^[i] (L.start p))) q -
          passedKernel Γ r dir (L.next^[i] (L.start p)) q)) -
        passedKernel Γ r dir (L.next^[k] (L.start p)) q := by
  let φ : (D → ℤ) →+ ℤ := AddMonoidHom.mk' (fun w => pointPotential Γ r dir w q)
    fun w w' => pointPotential_add Γ r dir w w' q
  have hφ : ∀ a, φ (midIndicator Γ a) = if a.2.1 = false then passedKernel Γ r dir a q else 0 :=
    fun a => pointPotential_midIndicator Γ r dir L.trivalent hr a q
  change φ (L.behindFlow p k) = _
  induction k with
  | zero => simp [behindFlow, hφ, L.start_mid p]
  | succ k ih =>
    have e₃ : L.next^[k + 1] (L.start p) = joinPoint (L.chord (L.next^[k] (L.start p))) :=
      iterate_succ_apply' _ _ _
    rw [behindFlow_succ, map_add, map_sub, ih, hφ, hφ, Finset.sum_range_succ, e₃, joinPoint_side]
    cases hc : (L.chord (L.next^[k] (L.start p))).2.1
    · simp only [↓reduceIte]
      ring
    · have h : passedKernel Γ r dir (joinPoint (L.chord (L.next^[k] (L.start p)))) q =
          passedKernel Γ r dir (L.chord (L.next^[k] (L.start p))) q := by
        simp [passedKernel, joinPoint_dart_of_corner hc]
      simp only [h, Bool.true_eq_false, ↓reduceIte]
      ring

end PlaquetteCurves

namespace PointedLift

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {A : Type*} [AddCommGroup A] (K : PointedLift B A) [DecidableEq V] [DecidableEq E]
  {Γ} {P : Type*} (L : PlaquetteCurves Γ P) (b : {dir : E → D // Γ.IsBranching dir})
  (r : V → D) (s : A)

omit [DecidableEq V] [DecidableEq E] in
/-- The moving end passes from the exit of a chord to the next entry without a change of the
labels. -/
theorem behind_end_succ (p : P) (k : ℕ) (z : D → A) (d : D) :
    z d + L.behindFlow p k d • s +
        (if d = (L.chord (L.next^[k] (L.start p))).1 then s else 0) =
      z d + L.behindFlow p (k + 1) d • s +
        (if d = (L.next^[k + 1] (L.start p)).1 then s else 0) := by
  simp only [L.behindFlow_succ, Pi.add_apply, Pi.sub_apply, add_smul, sub_smul, midIndicator,
    ite_smul, one_smul, zero_smul, Function.iterate_succ_apply', PlaquetteCurves.next,
    joinPoint_side]
  cases hc : (L.chord (L.next^[k] (L.start p))).2.1
  · rw [joinPoint_dart_of_mid hc]
    simp only [true_and, eq_comm (a := d)]
    abel
  · rw [joinPoint_dart_of_corner hc]
    simp

omit [DecidableEq V] in
/-- A passage changes no label. -/
theorem labelsAfter_passSteps (p : P) (x : Γ.SidePoint L.mid L.corner) (ℓ : D → A) :
    labelsAfter Γ b.1 s (L.passSteps b p x) ℓ = ℓ := by
  rw [PlaquetteCurves.passSteps]
  split_ifs <;> rfl

omit [DecidableEq V] in
/-- The phase of a passage: the pairing of the string with itself, by the side passed. -/
theorem walkPhase_passSteps (p : P) (x : Γ.SidePoint L.mid L.corner) (ℓ : D → A) :
    Additive.ofMul (K.walkPhase Γ b.1 s (L.passSteps b p x) ℓ) =
      if x ≠ L.start p ∧ x.2.1 = false ∧ Γ.edge x.1 = Γ.edge (L.start p).1 then
        (if decide (b.1 (Γ.edge x.1) = x.1) = L.isHigher b (L.start p) x then
          -K.bichar s s else K.bichar s s)
      else 0 := by
  by_cases h : x ≠ L.start p ∧ x.2.1 = false ∧ Γ.edge x.1 = Γ.edge (L.start p).1
  · rw [PlaquetteCurves.passSteps, if_pos h, if_pos h]
    simp only [walkPhase, stepPhase, passPhase, mul_one, bichar_apply]
    split_ifs <;> simp
  · rw [PlaquetteCurves.passSteps, if_neg h, if_neg h, walkPhase, ofMul_one]

/-- The phases and the flows along the first `n` chords of a curve. -/
theorem walkPhase_loopSteps_range (hr : ∀ v, Γ.vert (r v) = v) (p : P) {z ℓ : D → A}
    (hz : ∀ d, z d + z (Γ.rot d) + z (Γ.rot (Γ.rot d)) = 0)
    (hℓ : ∀ d, flow Γ b.1 d (ℓ d) = z d) :
    ∀ n : ℕ,
    (∀ d, flow Γ b.1 d (labelsAfter Γ b.1 s (((List.range n).map fun k => L.next^[k] (L.start p))
        |>.flatMap fun x => L.passSteps b p x ++ L.chordSteps b x (L.chord x)) ℓ d) =
        z d + L.behindFlow p n d • s + (if d = (L.next^[n] (L.start p)).1 then s else 0)) ∧
    Additive.ofMul (K.walkPhase Γ b.1 s (((List.range n).map fun k => L.next^[k] (L.start p))
        |>.flatMap fun x => L.passSteps b p x ++ L.chordSteps b x (L.chord x)) ℓ) =
      ∑ k ∈ Finset.range n,
        let x := L.next^[k] (L.start p)
        K.sheetPairing s x.2.2.1 (pointPotential Γ r b.1 z (L.chord x) -
            pointPotential Γ r b.1 z x + L.selfCrossing r b.1 p k • s) +
          if x ≠ L.start p ∧ x.2.1 = false ∧ Γ.edge x.1 = Γ.edge (L.start p).1 then
            (if decide (b.1 (Γ.edge x.1) = x.1) = L.isHigher b (L.start p) x then
              -K.bichar s s else K.bichar s s)
          else 0
  | 0 => by
    refine ⟨fun d => ?_, by simp [walkPhase]⟩
    simp only [List.range_zero, List.map_nil, List.flatMap_nil, labelsAfter, hℓ,
      PlaquetteCurves.behindFlow, Finset.range_zero, Finset.sum_empty, zero_sub, Pi.neg_apply,
      Function.iterate_zero_apply, midIndicator, L.start_mid p, true_and, neg_smul, ite_smul,
      one_smul, zero_smul, eq_comm (a := d)]
    abel
  | n + 1 => by
    obtain ⟨hflow, hphase⟩ := walkPhase_loopSteps_range hr p hz hℓ n
    rw [List.range_succ, List.map_append, List.flatMap_append, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    generalize hx : L.next^[n] (L.start p) = x at hflow ⊢
    generalize hl : labelsAfter Γ b.1 s (((List.range n).map fun k => L.next^[k] (L.start p))
        |>.flatMap fun x => L.passSteps b p x ++ L.chordSteps b x (L.chord x)) ℓ = ℓ' at hflow
    have hc : ∀ d, flow Γ b.1 d (ℓ' d) =
        (z + fun d => L.behindFlow p n d • s) d + if d = x.1 then s else 0 := fun d => hflow d
    have hv : Γ.vert (L.chord x).1 = Γ.vert x.1 := L.chord_vert x
    have hchord := K.ofMul_walkPhase_chordSteps L hr hv hc
    have hafter := K.flow_labelsAfter_chordSteps L hv hc
    refine ⟨fun d => ?_, ?_⟩
    · rw [labelsAfter_append, hl, labelsAfter_append, labelsAfter_passSteps, hafter, ← hx,
        ← behind_end_succ L s p n z d]
      rfl
    · rw [walkPhase_append, ofMul_mul, hphase, hl, walkPhase_append, ofMul_mul,
        walkPhase_passSteps, labelsAfter_passSteps, hchord, Finset.sum_range_succ, hx, add_comm
        (if x ≠ L.start p ∧ x.2.1 = false ∧ Γ.edge x.1 = Γ.edge (L.start p).1 then _ else 0)]
      congr 2
      have hpot : ∀ q : Γ.SidePoint L.mid L.corner,
          pointPotential Γ r b.1 (z + fun d => L.behindFlow p n d • s) q =
          pointPotential Γ r b.1 z q +
              pointPotential Γ r b.1 (L.behindFlow p n) q • s := fun q => by
        rw [pointPotential_add]
        exact congrArg _ (map_pointPotential Γ r b.1 (zmultiplesHom A s) _ q).symm
      have htot : (z + fun d => L.behindFlow p n d • s) x.1 +
          (z + fun d => L.behindFlow p n d • s) (Γ.rot x.1) +
          (z + fun d => L.behindFlow p n d • s) (Γ.rot (Γ.rot x.1)) = -s := by
        have h := L.behindFlow_total p n x.1
        rw [hx, if_pos rfl] at h
        simp only [Pi.add_apply]
        calc _ = (z x.1 + z (Γ.rot x.1) + z (Γ.rot (Γ.rot x.1))) + (L.behindFlow p n x.1 +
              L.behindFlow p n (Γ.rot x.1) + L.behindFlow p n (Γ.rot (Γ.rot x.1))) • s := by
              simp only [add_smul]
              abel
          _ = -s := by rw [hz, h, zero_add, neg_one_smul]
      have hself : passedKernel Γ r b.1 x x = pointShift Γ b.1 x := by
        simp only [passedKernel, ↓reduceIte, pointShift]
        split_ifs <;> simp_all
      rw [htot, hpot, hpot, L.pointPotential_behindFlow r b.1 hr,
        L.pointPotential_behindFlow r b.1 hr, hx]
      simp only [PlaquetteCurves.selfCrossing, hx, hself, sub_smul, add_smul, Finset.sum_smul,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, one_smul, before, ite_smul, zero_smul]
      split_ifs <;> abel_nf

/-- The phase of the steps along the whole curve of a plaquette, chord by chord: the pairing with
the flows before the string was laid, the crossings with its own string, and the passages of the
waiting junction. -/
theorem ofMul_walkPhase_loopSteps (hr : ∀ v, Γ.vert (r v) = v) (p : P) {z ℓ : D → A}
    (hz : ∀ d, z d + z (Γ.rot d) + z (Γ.rot (Γ.rot d)) = 0)
    (hℓ : ∀ d, flow Γ b.1 d (ℓ d) = z d) :
    Additive.ofMul (K.walkPhase Γ b.1 s (L.loopSteps b p) ℓ) =
      ∑ k ∈ Finset.range (minimalPeriod L.next (L.start p)),
        let x := L.next^[k] (L.start p)
        K.sheetPairing s x.2.2.1 (pointPotential Γ r b.1 z (L.chord x) -
            pointPotential Γ r b.1 z x + L.selfCrossing r b.1 p k • s) +
          if x ≠ L.start p ∧ x.2.1 = false ∧ Γ.edge x.1 = Γ.edge (L.start p).1 then
            (if decide (b.1 (Γ.edge x.1) = x.1) = L.isHigher b (L.start p) x then
              -K.bichar s s else K.bichar s s)
          else 0 := by
  rw [L.loopSteps_eq_flatMap_passSteps, PlaquetteCurves.loop, ← List.range_map_iterate]
  exact (K.walkPhase_loopSteps_range L b r s hr p hz hℓ _).2

include K in
/-- After the whole curve the flows have changed by `s` times the chain of the flux. -/
theorem flow_labelsAfter_loopSteps (hr : ∀ v, Γ.vert (r v) = v) (p : P) {z ℓ : D → A}
    (hz : ∀ d, z d + z (Γ.rot d) + z (Γ.rot (Γ.rot d)) = 0)
    (hℓ : ∀ d, flow Γ b.1 d (ℓ d) = z d) (d : D) :
    flow Γ b.1 d (labelsAfter Γ b.1 s (L.loopSteps b p) ℓ d) =
      z d + chainOf Γ (L.flux p) d • s := by
  have h := (K.walkPhase_loopSteps_range L b r s hr p hz hℓ
    (minimalPeriod L.next (L.start p))).1 d
  rw [L.loopSteps_eq_flatMap_passSteps, PlaquetteCurves.loop, ← List.range_map_iterate, h,
    Function.iterate_minimalPeriod, add_assoc]
  congr 1
  have hsum : chainOf Γ (L.flux p) d = ∑ i ∈ Finset.range (minimalPeriod L.next (L.start p)),
      (midIndicator Γ (L.chord (L.next^[i] (L.start p))) d -
        midIndicator Γ (L.next^[i] (L.start p)) d) := by
    have e := L.sum_flux_smul p fun x => midIndicator Γ x d
    rw [PlaquetteCurves.loop, ← List.range_map_iterate, List.map_map] at e
    refine (Finset.sum_congr rfl fun x _ => ?_).trans (e.trans ?_)
    · simp [midIndicator]
    · rw [Finset.sum_eq_multiset_sum]
      rfl
  simp only [hsum, PlaquetteCurves.behindFlow, Pi.sub_apply, Finset.sum_apply, sub_smul,
    Function.iterate_minimalPeriod, midIndicator, L.start_mid p, true_and, ite_smul, one_smul,
    zero_smul, eq_comm (a := d)]
  abel

end PointedLift

end LatticeConjectures
