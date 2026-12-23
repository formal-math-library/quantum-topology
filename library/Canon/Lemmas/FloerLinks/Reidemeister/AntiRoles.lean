/-
The roles of the pigments at a standard antiparallel bigon.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.AntiReading
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepSides
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepTurns

/-!
# The roles at a standard antiparallel bigon

On the straight strands each strand carries one pigment along the frame.  That one pigment flows
at most once, and only the way of the web, leaves three roles for it in either chain: that of both
strands, that of the circle, or none.  From a colouring of the straight strands with given roles
the steps up to the circle and to both crossings thick are filled in one way.

* `FloerLinks.StandardAntiBigon.roleOf`: the roles.
* `FloerLinks.StandardAntiBigon.exists_stripReading`: the straight strands.
* `FloerLinks.StandardAntiBigon.admissible_thick`,
  `FloerLinks.StandardAntiBigon.admissible_circle`: only three roles are admissible.
* `FloerLinks.StandardAntiBigon.exists_fill`: filling a step.
-/

open GlFoam GlFoam.Witness

namespace FloerLinks.StandardAntiBigon

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin

/-- The roles given the pigment `a` of the strands and that `e` of the circle. -/
def roleOf {N : ℕ} (a e : Fin N) (i : Fin N) : Fin 3 :=
  if i = a then 0 else if i = e then 1 else 2

/-- The weights of a pigment that is or is not on either strand. -/
def stripWeight (l : Bool) (onLeft onRight : Bool) : Fin 18 → ℤ :=
  fun e => if (bif decide ((e : ℕ) < 7) then onLeft else onRight) then strandWeight l e else 0

/-- Round a cycle, or not. -/
def turnIf (up l : Bool) (s : Fin 5) (b : Bool) : Fin 18 → ℤ :=
  if b then turnWeight up l s else 0

/-- The flow of the web after some steps. -/
def netAfter (up l : Bool) (P : List (Fin 5)) : Fin 18 → ℤ :=
  P.foldl (fun w s => w + ((member l s).card : ℤ) • turnWeight up l s) (strandWeight l)

/-- A pigment flows once at most, the way of the web. -/
def Admissible (w net : Fin 18 → ℤ) : Prop :=
  ∀ e, w e = 0 ∨ w e = (net e).sign

instance (w net : Fin 18 → ℤ) : Decidable (Admissible w net) := by
  unfold Admissible
  infer_instance

/-- **Through both crossings thick** only three roles are admissible. -/
theorem admissible_thick : ∀ up l a b s t : Bool,
    Admissible (stripWeight l a b + turnIf up l 0 s) (netAfter up l [0]) →
    Admissible (stripWeight l a b + turnIf up l 0 s + turnIf up l 1 t) (netAfter up l [0, 1]) →
      a = b ∧ (a → s) ∧ t = (if a then l else s && !l) := by
  decide +kernel

/-- **Through the circle** only three roles are admissible. -/
theorem admissible_circle : ∀ up l a b u e t : Bool,
    Admissible (stripWeight l a b + turnIf up l 2 u) (netAfter up l [2]) →
    Admissible (stripWeight l a b + turnIf up l 2 u + turnIf up l 3 e) (netAfter up l [2, 3]) →
    Admissible (stripWeight l a b + turnIf up l 2 u + turnIf up l 3 e + turnIf up l 4 t)
        (netAfter up l [2, 3, 4]) →
      a = b ∧ u = a ∧ (e → !a) ∧ t = (if a then l else e && !l) := by
  decide +kernel

/-- The first steps fill up their sides with pigments of the membrane. -/
theorem fill_table : ∀ (up l : Bool) (P : List (Fin 5)) (s : Fin 5),
    (P, s) ∈ [([], 0), ([], 2), ([2], 3)] → ∀ k,
      valueAt (netAfter up l P) ((chainCycle up l s).get k) ((chainCycle up l s).get (k + 1)) ≤ 0 ∧
      ∀ c, valueAt (weightAfter up l P (baseWeight l) c) ((chainCycle up l s).get k)
        ((chainCycle up l s).get (k + 1)) ≠ 0 → c ∈ member l s := by
  intro up l P s h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, valueAt_side] at h ⊢
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert up l <;> decide +kernel

/-- The ends of the frame and the corners of the saddle. -/
theorem end_table : ∀ e : Fin 18,
    ((frameEdge e).1 ∈ saddlePoints true ∨ (frameEdge e).2 ∈ saddlePoints true) ∧
      ∀ l, strandWeight l e ≠ 0 → (e : ℕ) < 14 := by
  decide +kernel

/-- Two segments of one strand meet at a corner, and no other segment of a strand is there. -/
theorem meet_table : ∀ e f : Fin 18, (e : ℕ) + 1 = f → (f : ℕ) < 14 → (e : ℕ) ≠ 6 →
    (frameEdge e).2 = (frameEdge f).1 ∧ (frameEdge e).2 ∈ saddlePoints true ∧
      (frameEdge e).1 ≠ (frameEdge f).2 ∧ ∀ g : Fin 18, (g : ℕ) < 14 →
        ((frameEdge g).1 = (frameEdge e).2 → g = f) ∧
          ((frameEdge g).2 = (frameEdge e).2 → g = e) := by
  decide +kernel

/-- The flow along the frame backwards. -/
theorem frameFlow_swap (w : Fin 18 → ℤ) (p q : ℝ × ℝ) : frameFlow w q p = -frameFlow w p q := by
  simp only [frameFlow, intFlow, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The flow along a segment of the frame. -/
theorem frameFlow_edge (w : Fin 18 → ℤ) (e : Fin 18) :
    frameFlow w (intPoint (frameEdge e).1) (intPoint (frameEdge e).2) = w e :=
  (intFlow_intPoint _ _ _ _ _).trans (intFlowAt_frame w e)

variable {N : ℕ} {up l : Bool} {Γ Γ' : PlaneWeb} {γ : Fin Γ.numEdges → Finset (Fin N)}

/-- At the corners the web flows along the frame with weights `w`. -/
def IsNetReading (Γ : PlaneWeb) (w : Fin 18 → ℤ) : Prop :=
  ∀ x ∈ saddlePoints true, ∀ q, Γ.netFlow (intPoint x) q = frameFlow w (intPoint x) q

/-- A step moves the flow of the web. -/
theorem IsNetReading.step {P : List (Fin 5)} {s : Fin 5} {left : Bool} {m : ℕ}
    (hw : IsNetReading Γ (netAfter up l P)) (hm : (member l s).card = m)
    (h : IsCycleStep Γ Γ' m (fun k => intPoint ((chainCycle up l s).get k)) left) :
    IsNetReading Γ' (netAfter up l (P ++ [s])) := fun x hx q => by
  rw [h.netFlow_eq, hw x hx, polygonTurns_chainCycle, netAfter, netAfter, List.foldl_append,
    List.foldl_cons, List.foldl_nil, frameFlow_add, frameFlow_smul, hm]

/-- The flow of the web along a segment of the frame. -/
theorem IsNetReading.netFlow_edge {w : Fin 18 → ℤ} (hw : IsNetReading Γ w) (e : Fin 18) :
    Γ.netFlow (intPoint (frameEdge e).1) (intPoint (frameEdge e).2) = w e := by
  rcases (end_table e).1 with hx | hx
  · rw [hw _ hx, frameFlow_edge]
  · have h := hw _ hx (intPoint (frameEdge e).1)
    rw [frameFlow_swap, frameFlow_edge] at h
    simp only [PlaneWeb.netFlow] at h ⊢
    omega

/-- The flow of a pigment along a segment of the frame. -/
theorem IsReading.pigmentFlow_edge {W : Fin N → Fin 18 → ℤ} (h : IsReading Γ γ W) (i : Fin N)
    (e : Fin 18) :
    Γ.pigmentFlow γ i (intPoint (frameEdge e).1) (intPoint (frameEdge e).2) = W i e := by
  rcases (end_table e).1 with hx | hx
  · rw [h i _ hx, frameFlow_edge]
  · rw [Γ.pigmentFlow_swap, h i _ hx, frameFlow_swap, neg_neg, frameFlow_edge]

/-- **A pigment of a colouring is admissible.** -/
theorem IsReading.admissible {W : Fin N → Fin 18 → ℤ} {w : Fin 18 → ℤ}
    (h : IsReading Γ γ W) (hγ : Γ.IsColouring γ) (hw : IsNetReading Γ w) (i : Fin N) :
    Admissible (W i) w := fun e => by
  rw [← h.pigmentFlow_edge i e, ← hw.netFlow_edge e]
  rcases lt_trichotomy (Γ.netFlow (intPoint (frameEdge e).1) (intPoint (frameEdge e).2)) 0 with
    hn | hn | hn
  · rw [Int.sign_eq_neg_one_of_neg hn, Γ.pigmentFlow_swap, neg_eq_zero, neg_inj]
    exact pigmentFlow_nonneg hγ (by simp only [PlaneWeb.netFlow] at hn ⊢; omega) i
  · exact .inl (pigmentFlow_eq_zero_of_netFlow hγ hn i)
  · rw [Int.sign_eq_one_of_pos hn]
    exact pigmentFlow_nonneg hγ hn.le i

/-- **The straight strands.**  Each carries one pigment. -/
theorem exists_stripReading (hγ : Γ.IsColouring γ) (hw : IsNetReading Γ (netAfter up l [])) :
    ∃ a b : Fin N, IsReading Γ γ fun i => stripWeight l (i = a) (i = b) := by
  classical
  have hw' : IsNetReading Γ (strandWeight l) := hw
  let f := fun (i : Fin N) (e : Fin 18) =>
    Γ.pigmentFlow γ i (intPoint (frameEdge e).1) (intPoint (frameEdge e).2)
  have hone : ∀ e : Fin 18, (e : ℕ) < 14 →
      ∃ a : Fin N, ∀ i, f i e = if i = a then strandWeight l e else 0 := by
    intro e he
    have hn := hw'.netFlow_edge e
    rcases Bool.eq_false_or_eq_true l with rfl | rfl
    · have hback : Γ.netFlow (intPoint (frameEdge e).2) (intPoint (frameEdge e).1) = -1 := by
        simp only [PlaneWeb.netFlow, strandWeight, he, if_true] at hn ⊢
        omega
      obtain ⟨a, ha⟩ := exists_pigment_back hγ hback
      refine ⟨a, fun i => ?_⟩
      show Γ.pigmentFlow _ _ _ _ = _
      rw [Γ.pigmentFlow_swap, ha i]
      simp [strandWeight, he]
    · obtain ⟨a, ha⟩ := exists_pigment_back hγ (p := intPoint (frameEdge e).1)
        (q := intPoint (frameEdge e).2) (by simpa [strandWeight, he] using hn)
      refine ⟨a, fun i => (ha i).trans ?_⟩
      simp only [strandWeight, he]
      split_ifs <;> simp_all
  choose a ha using hone
  have hsame : ∀ (e g : Fin 18) (he : (e : ℕ) + 1 = g) (hg : (g : ℕ) < 14) (h6 : (e : ℕ) ≠ 6),
      a e (by omega) = a g hg := by
    intro e g he hg h6
    obtain ⟨hmid, hmem, hne, honly⟩ := meet_table e g he hg h6
    set x := intPoint (frameEdge e).2 with hx
    set y := intPoint (frameEdge e).1
    set z := intPoint (frameEdge g).2
    let X := Γ.points ∪ {y, z}
    have hX : ∀ d, Γ.tail d ∈ X ∧ Γ.head d ∈ X := fun d => by simp [X, PlaneWeb.points]
    have hsum := hγ.sum_pigmentFlow_out x X (fun d => ⟨fun _ => (hX d).2, fun _ => (hX d).1⟩)
      (a e (by omega))
    rw [Finset.sum_eq_add (a := y) (b := z) (fun k => hne (intPoint_injective k))
      (fun q _ hq => ?_) (fun k => absurd (by simp [X]) k) (fun k => absurd (by simp [X]) k)]
      at hsum
    · have e₁ : Γ.pigmentFlow γ (a e (by omega)) x y = -strandWeight l e := by
        rw [Γ.pigmentFlow_swap]
        exact congrArg Neg.neg ((ha e _ _).trans (if_pos rfl))
      have e₂ : Γ.pigmentFlow γ (a e (by omega)) x z =
          if a e (by omega) = a g hg then strandWeight l g else 0 := by
        rw [hx, hmid]
        exact ha g hg _
      rw [e₁, e₂] at hsum
      by_contra hno
      rw [if_neg hno] at hsum
      cases l <;> simp [strandWeight, show (e : ℕ) < 14 by omega] at hsum
    · refine pigmentFlow_eq_zero_of_netFlow hγ ?_ _
      rw [hw' _ hmem]
      by_contra hflow
      obtain ⟨d, hd, hcase⟩ := exists_edge_of_frameFlow hflow
      rcases hcase with ⟨hd', rfl⟩ | ⟨hd', rfl⟩
      · exact hq.2 (by rw [(honly d ((end_table d).2 l hd)).1 hd'])
      · exact hq.1 (by rw [(honly d ((end_table d).2 l hd)).2 hd'])
  refine ⟨a 0 (by decide), a 7 (by decide), fun i x hx q => ?_⟩
  have hedge : ∀ e : Fin 18, f i e = stripWeight l (i = a 0 (by decide)) (i = a 7 (by decide)) e
      := by
    intro e
    by_cases he : (e : ℕ) < 14
    · have hroot : a e he = if (e : ℕ) < 7 then a 0 (by decide) else a 7 (by decide) := by
        obtain ⟨n, hn⟩ := e
        induction n with
        | zero => rfl
        | succ n ih =>
          by_cases h6 : n = 6
          · subst h6
            rfl
          · rw [← hsame ⟨n, by omega⟩ ⟨n + 1, hn⟩ rfl he h6, ih (by omega) (show n < 14 by
              simp only at he; omega)]
            exact if_congr (by simp only; omega) rfl rfl
      rw [ha e he i, hroot, stripWeight]
      by_cases h7 : (e : ℕ) < 7 <;> simp [h7]
    · have h0 : strandWeight l e = 0 := if_neg he
      show Γ.pigmentFlow _ _ _ _ = _
      rw [pigmentFlow_eq_zero_of_netFlow hγ ((hw'.netFlow_edge e).trans h0) i, stripWeight, h0,
        ite_self]
  by_cases hq : ∃ e : Fin 18, (frameEdge e).1 = x ∧ q = intPoint (frameEdge e).2 ∨
      (frameEdge e).2 = x ∧ q = intPoint (frameEdge e).1
  · obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hq
    · exact (hedge e).trans (frameFlow_edge _ e).symm
    · rw [Γ.pigmentFlow_swap, frameFlow_swap, frameFlow_edge]
      exact congrArg Neg.neg (hedge e)
  · have h0 : ∀ w, frameFlow w (intPoint x) q = 0 := fun w => by
      by_contra hne
      obtain ⟨e, -, he⟩ := exists_edge_of_frameFlow hne
      exact hq ⟨e, he⟩
    rw [h0, pigmentFlow_eq_zero_of_netFlow hγ ((hw' x hx q).trans (h0 _)) i]

/-- The roles count the pigments of a membrane. -/
theorem card_filter_roleOf {a e : Fin N} (he : e ≠ a) {M : Finset (Fin 3)} (hM : (2 : Fin 3) ∉ M) :
    (Finset.univ.filter fun i => roleOf a e i ∈ M).card = M.card := by
  refine Finset.card_bij (fun i _ => roleOf a e i) (fun i hi => (Finset.mem_filter.1 hi).2)
    (fun i hi j hj h => ?_) fun c hc => ?_
  · have hi' := (Finset.mem_filter.1 hi).2
    have hj' := (Finset.mem_filter.1 hj).2
    simp only [roleOf] at h hi' hj'
    split_ifs at h hi' hj' <;> simp_all
  · fin_cases c
    exacts [⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, by simpa [roleOf] using hc⟩,
        by simp [roleOf]⟩,
      ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ e, by simpa [roleOf, he] using hc⟩,
        by simp [roleOf, he]⟩, absurd hc hM]

/-- No membrane has a pigment of the third role. -/
theorem two_notMem_member : ∀ (l : Bool) (s : Fin 5), (2 : Fin 3) ∉ member l s := by
  decide

/-- **Filling a step.** -/
theorem exists_fill {P : List (Fin 5)} {s : Fin 5} {m : ℕ} {left : Bool} {a e : Fin N}
    (h : IsCycleStep Γ Γ' m (fun k => intPoint ((chainCycle up l s).get k)) left)
    (hP : (P, s) ∈ [([], 0), ([], 2), ([2], 3)]) (hm : (member l s).card = m) (he : e ≠ a)
    (hγ : Γ.IsColouring γ) (hw : IsNetReading Γ (netAfter up l P))
    (hr : IsReading Γ γ fun i => weightAfter up l P (baseWeight l) (roleOf a e i)) :
    ∃ y : Colouring N h.foam, (h.slab 1).bottomPigments y = γ ∧
      ∀ i, i ∈ y.1 h.membraneFacet ↔ roleOf a e i ∈ member l s := by
  have hS := (card_filter_roleOf he (two_notMem_member l s)).trans hm
  obtain ⟨γ', hγ', hstep⟩ := exists_pigmentStep h.injective h.three_le h.netFlow_eq hγ hS
    (fun k => by
      rw [hw _ ((chainCycle_table up l s).2 k), frameFlow, intFlow_intPoint]
      exact (fill_table up l P s hP k).1)
    fun k i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, (fill_table up l P s hP k).2 _ (by
      rwa [hr.pigmentFlow_eq i ((chainCycle_table up l s).2 k)] at hi)⟩
  obtain ⟨y, hb, -, hy⟩ := h.exists_colouring 1 hγ hγ' hS hstep
  exact ⟨y, hb, fun i => by rw [hy, Finset.mem_filter, and_iff_right (Finset.mem_univ i)]⟩

end FloerLinks.StandardAntiBigon
