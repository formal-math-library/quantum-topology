/-
Weights of arcs read from weighted Gauss codes, and their circles when crossings are removed.
-/
import Canon.Lemmas.Khovanov.WeightedCodeCube
import Canon.Lemmas.Reidemeister.GaussPD
import Canon.Lemmas.Reidemeister.Weighted.Moves
import Mathlib.Logic.Equiv.Fintype

/-!
# Circle weights of weighted Gauss codes with crossings removed

The arcs of the diagram of a planar signed Gauss code are the arcs out of its passages and the
components without crossings (`Reidemeister.GaussCode.passageEdge_bijective`), so the weights
of a weighted code give weights to all arcs.  When crossings are removed, the weights of the joined arcs
are added.  If the removed crossings can be smoothed so that every strand stays on its circle,
the smaller code gives its circles the weights that they have in the larger code, up to a
permutation of the components without crossings (`Reidemeister.GaussCode.exists_perm_circleWeight`).
-/

namespace Reidemeister

open KhovanovB KhovanovB.CircleWeight Diagram Function Finset

namespace GaussCode

variable {n n₀ : ℕ}

/-- The arc out of a passage, or a component without crossings. -/
def passageEdge (G : GaussCode (Fin n)) [G.Planar] :
    (Fin n × Bool) ⊕ Fin G.loops → G.toPD.Edge :=
  Sum.elim (fun q => G.toPD.edgeOf (G.outDart q)) Sum.inr

/-- Every arc is the arc out of exactly one passage or is one component without crossings. -/
theorem passageEdge_bijective (G : GaussCode (Fin n)) [G.Planar] : Bijective G.passageEdge := by
  constructor
  · rintro (q | l) (q' | l') h
    · have h1 : G.outDart q' = G.outDart q ∨ G.outDart q' = G.edge (G.outDart q) :=
        (G.toPD.edgeSetoid_iff _ _).1 (Quotient.exact (Sum.inl_injective h))
      rcases h1 with h1 | h1
      · rw [← G.dartPassage_outDart q, ← h1, dartPassage_outDart]
      · rw [G.edge_outDart] at h1
        exact absurd h1.symm (G.inDart_ne_outDart _ _)
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact congrArg Sum.inr (Sum.inr_injective h)
  · intro e
    induction e using G.toPD.edge_cases with
    | dart d =>
      cases hd : G.dartOut d
      · refine ⟨Sum.inl (G.nxt.symm (dartPassage d)), ?_⟩
        rw [← G.inDart_dartPassage d hd]
        show G.toPD.edgeOf _ = _
        rw [dartPassage_inDart]
        exact congrArg Sum.inl (Quotient.sound
          ((G.toPD.edgeSetoid_iff _ _).2 (Or.inr (by
            show _ = G.edge _
            rw [G.edge_outDart, Equiv.apply_symm_apply]))))
      · exact ⟨Sum.inl (dartPassage d), congrArg G.toPD.edgeOf (G.outDart_dartPassage d hd)⟩
    | loop l => exact ⟨Sum.inr l, rfl⟩

/-- A sum over the arcs is a sum over the passages and the components without crossings. -/
theorem sum_edge (G : GaussCode (Fin n)) [G.Planar] (g : G.toPD.Edge → ℤ) :
    ∑ x, g x = (∑ q, g (G.toPD.edgeOf (G.outDart q))) + ∑ l, g (Sum.inr l) := by
  rw [← Fintype.sum_bijective _ G.passageEdge_bijective (fun i => g (G.passageEdge i)) g
    fun _ => rfl, Fintype.sum_sum_type]
  rfl

/-- The weight of a circle through a dart, by passages. -/
theorem circleWeight_dartCircle {G : GaussCode (Fin n)} [G.Planar]
    {ω : Fin n × Bool → ℤ} {w : G.toPD.Edge → ℤ}
    (h : ∀ q, w (G.toPD.edgeOf (G.outDart q)) = ω q)
    (t : G.toPD.State) (d : G.toPD.Dart) :
    circleWeight (G.toPD.circleOf t) w (G.toPD.dartCircle t d) =
      ∑ q, if G.toPD.dartCircle t (G.outDart q) = G.toPD.dartCircle t d then ω q else 0 := by
  refine (sum_edge G _).trans ?_
  have h0 : ∀ l : Fin G.loops, (if G.toPD.circleOf t (Sum.inr l) = G.toPD.dartCircle t d then
      w (Sum.inr l) else 0) = 0 := fun l =>
    if_neg (G.toPD.dartCircle_ne_loopCircle t d l).symm
  rw [Fintype.sum_congr _ _ h0, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [h]
  rfl

/-- The weight of a component without crossings. -/
theorem circleWeight_loop {G : GaussCode (Fin n)} [G.Planar] (w : G.toPD.Edge → ℤ)
    (t : G.toPD.State) (l : Fin G.loops) :
    circleWeight (G.toPD.circleOf t) w (G.toPD.circleOf t (Sum.inr l)) = w (Sum.inr l) := by
  refine (sum_edge G _).trans ?_
  have h0 : ∀ q, (if G.toPD.circleOf t (G.toPD.edgeOf (G.outDart q)) =
      G.toPD.circleOf t (Sum.inr l) then w (G.toPD.edgeOf (G.outDart q)) else 0) = 0 := fun q =>
    if_neg (G.toPD.dartCircle_ne_loopCircle t _ l)
  rw [Fintype.sum_congr _ _ h0, Finset.sum_const_zero, zero_add]
  refine (Fintype.sum_eq_single l fun l' hl => ?_).trans (if_pos rfl)
  exact if_neg fun h' => hl (G.toPD.loopCircle_injective t h')

end GaussCode

section Skip

variable {α γ : Type*} [Fintype α] [DecidableEq α] [DecidableEq γ]

/-- Taking out a point keeps the sums over classes in which a point and its successor lie
together, up to the weight of a point that was fixed. -/
theorem sum_skipWeight (σ : Equiv.Perm α) (q : α) (ω : α → ℤ) (κ : α → γ)
    (hκ : κ (σ.symm q) = κ q) (C : γ) :
    (∑ r, if κ r = C then ω r else 0) =
      (∑ r, if κ r = C then skipWeight σ ω q r else 0) +
        if σ q = q then (if κ q = C then ω q else 0) else 0 := by
  have hp : σ (σ.symm q) = q := σ.apply_symm_apply q
  by_cases hq : σ q = q
  · rw [if_pos hq, ← Finset.add_sum_erase _ _ (Finset.mem_univ q),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
    have h0 : ∀ r ∈ (Finset.univ : Finset α).erase q, skipWeight σ ω q r = ω r := fun r hr => by
      have hr' := Finset.ne_of_mem_erase hr
      rw [skipWeight, if_neg hr', if_neg fun h => hr' (σ.injective (h.trans hq.symm))]
    rw [Finset.sum_congr (g := fun r => if κ r = C then ω r else 0) rfl fun r hr => congrArg
        (fun v => if κ r = C then v else 0) (h0 r hr),
      show skipWeight σ ω q q = 0 from if_pos rfl, ite_self, zero_add, add_comm]
  · have hne : σ.symm q ≠ q := fun h => hq (by rw [h] at hp; exact hp)
    rw [if_neg hq, add_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ q),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩),
      ← Finset.add_sum_erase (Finset.univ : Finset α) (fun r =>
        if κ r = C then skipWeight σ ω q r else 0) (Finset.mem_univ q),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)]
    have h0 : ∀ r ∈ ((Finset.univ : Finset α).erase q).erase (σ.symm q),
        skipWeight σ ω q r = ω r := fun r hr => by
      rw [Finset.mem_erase, Finset.mem_erase] at hr
      rw [skipWeight, if_neg hr.2.1, if_neg fun h => hr.1 (by rw [← h, σ.symm_apply_apply])]
    rw [Finset.sum_congr (g := fun r => if κ r = C then ω r else 0) rfl fun r hr => congrArg
        (fun v => if κ r = C then v else 0) (h0 r hr),
      show skipWeight σ ω q q = 0 from if_pos rfl, ite_self, zero_add,
      show skipWeight σ ω q (σ.symm q) = ω (σ.symm q) + ω q from
        (if_neg hne).trans (if_pos hp), hκ]
    split_ifs <;> ring

omit [Fintype α] [DecidableEq γ] in
/-- Skipping a point keeps successors of a set of points on the classes of their predecessors. -/
theorem skipPoint_inv {σ : Equiv.Perm α} {P : α → Prop} {q : α} (hq : P q) {κ : α → γ}
    (h : ∀ r, P (σ r) → κ (σ r) = κ r) (r : α) (hr : P (skipPoint σ q r)) :
    κ (skipPoint σ q r) = κ r := by
  by_cases h1 : r = q
  · rw [h1, skipPoint_self]
  · by_cases h2 : σ r = q
    · rw [skipPoint_apply_of_eq _ h2] at hr ⊢
      rw [h q hr, ← h2]
      exact h r (h2 ▸ hq)
    · rw [skipPoint_apply_of_ne _ h2 h1] at hr ⊢
      exact h r hr

end Skip

namespace GaussCode

section Kill

variable {C : Type*} [DecidableEq C]

/-- The passages at a crossing from which components close up when it is removed. -/
def closedPassages (G : GaussCode C) (x : C) : Finset (C × Bool) :=
  (if G.nxt (x, false) = (x, false) then {(x, false)} else ∅) ∪
    (if skipPoint G.nxt (x, false) (x, true) = (x, true) then {(x, true)} else ∅)

/-- The weight of the component that closes up from a passage. -/
def closedWeight (G : GaussCode C) (ω : C × Bool → ℤ) (x : C) (j : C × Bool) : ℤ :=
  if j.2 then skipWeight G.nxt ω (x, false) (x, true) else ω (x, false)

/-- The weights of the components that close up, by passages. -/
theorem killLoopWeight_eq (G : GaussCode C) (ω : C × Bool → ℤ) (x : C) :
    G.killLoopWeight ω x = (G.closedPassages x).val.map (G.closedWeight ω x) := by
  unfold killLoopWeight closedPassages
  split_ifs <;> simp [closedWeight]

/-- The removed passages lie at the removed crossing. -/
theorem fst_of_mem_closedPassages {G : GaussCode C} {x : C} {j : C × Bool}
    (hj : j ∈ G.closedPassages x) : j.1 = x := by
  unfold closedPassages at hj
  split_ifs at hj <;> simp only [Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
    or_false, false_or] at hj
  · rcases hj with rfl | rfl <;> rfl
  · rw [hj]
  · rw [hj]

/-- The components that close up are counted by the closed passages. -/
theorem loops_kill (G : GaussCode C) (x : C) :
    (G.kill x).loops = G.loops + (G.closedPassages x).card := by
  rw [← card_killLoopWeight G (fun _ => (0 : ℤ)), killLoopWeight_eq, Multiset.card_map]
  rfl

/-- The joined weights vanish at the removed crossing. -/
theorem killWeight_self (G : GaussCode C) (ω : C × Bool → ℤ) (x : C) (b : Bool) :
    G.killWeight ω x (x, b) = 0 := by
  have hne : ((x, true) : C × Bool) ≠ (x, false) := by simp
  cases b
  · unfold killWeight
    rw [skipWeight, if_neg hne.symm]
    split_ifs with h
    · have hs := skipPoint_self G.nxt (x, false)
      rw [hs] at h
      exact absurd h.symm hne
    · exact if_pos rfl
  · exact if_pos rfl

variable [Fintype C] {γ : Type*} [DecidableEq γ]

/-- Removing a crossing keeps the sums over classes in which every passage at it lies with its
predecessor. -/
theorem sum_killWeight (G : GaussCode C) (x : C) (ω : C × Bool → ℤ) (κ : C × Bool → γ)
    (hκ : ∀ r, (G.nxt r).1 = x → κ (G.nxt r) = κ r) (c : γ) :
    (∑ r, if κ r = c then ω r else 0) =
      (∑ r, if κ r = c then G.killWeight ω x r else 0) +
        ∑ j ∈ G.closedPassages x, if κ j = c then G.closedWeight ω x j else 0 := by
  have h1 : κ (G.nxt.symm (x, false)) = κ (x, false) := by
    have := hκ (G.nxt.symm (x, false)) (by rw [Equiv.apply_symm_apply])
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  have h2 : κ ((skipPoint G.nxt (x, false)).symm (x, true)) = κ (x, true) := by
    have := skipPoint_inv (P := fun r : C × Bool => r.1 = x) (q := (x, false)) rfl hκ
      ((skipPoint G.nxt (x, false)).symm (x, true)) (by rw [Equiv.apply_symm_apply])
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  rw [sum_skipWeight G.nxt (x, false) ω κ h1 c,
    sum_skipWeight (skipPoint G.nxt (x, false)) (x, true) (skipWeight G.nxt ω (x, false)) κ h2 c,
    add_assoc]
  refine congrArg₂ (· + ·) rfl ?_
  have hne : ((x, false) : C × Bool) ≠ (x, true) := by simp
  unfold closedPassages
  split_ifs <;> simp [closedWeight, hne, add_comm] <;> simp_all

end Kill

variable {n n₀ : ℕ} {G : GaussCode (Fin n)} [G.Planar] {G₀ : GaussCode (Fin n₀)} [G₀.Planar]

variable {f : Fin n₀ → Fin n} {ext : G₀.toPD.State → G.toPD.State}
  {φ : G₀.toPD.Edge → G.toPD.Edge} {ψ : G.toPD.Edge → G₀.toPD.Edge}
  {π : G.toPD.Dart → G.toPD.Dart} {kw : (Fin n × Bool → ℤ) → Fin n × Bool → ℤ}
  {J : Finset (Fin n × Bool)} {v : (Fin n × Bool → ℤ) → Fin n × Bool → ℤ}

/-- **The circles of a code with crossings removed.**  In the states of a face that come from
the smaller code, let the map `π` fix the departures at kept crossings and of weighted arcs and
put the arc out of a passage at a removed crossing on the circle of the arc into it; let the
weights be joined by `kw` with closed components `J` weighted by `v`, keeping all sums over
classes.  Then the weights pushed forward along `ψ` and the weights read from the smaller code
give the same circle weights, up to a permutation of the components without crossings. -/
theorem exists_perm_circleWeight
    (hF : CubeFace.IsFace G₀.toPD.circleOf (fun c => G₀.toPD.edgeOf (c, 0))
      (fun c => G₀.toPD.edgeOf (c, 2)) G.toPD.circleOf (fun c => G.toPD.edgeOf (c, 0))
      (fun c => G.toPD.edgeOf (c, 2)) f ext φ ∅)
    (hφd : ∀ (t : G₀.toPD.State) (c : Fin n₀) (i : ZMod 4),
      G.toPD.circleOf (ext t) (φ (G₀.toPD.edgeOf (c, i))) = G.toPD.dartCircle (ext t) (f c, i))
    (hφl : ∀ (l : Fin G₀.loops) (hl : l.val < G.loops), φ (Sum.inr l) = Sum.inr ⟨l.val, hl⟩)
    (hsgn : ∀ c, G.sgn (f c) = G₀.sgn c)
    {ω : Fin n × Bool → ℤ} {L : Multiset ℤ} {w' : G.toPD.Edge → ℤ}
    (hw' : ∀ q, w' (G.toPD.edgeOf (G.outDart q)) = ω q)
    (hw'L : (Finset.univ.val.map fun l : Fin G.loops => w' (Sum.inr l)) = L)
    {w : G₀.toPD.Edge → ℤ}
    (hw : ∀ p, w (G₀.toPD.edgeOf (G₀.outDart p)) = kw ω (f p.1, p.2))
    (hwL : (Finset.univ.val.map fun l : Fin G₀.loops => w (Sum.inr l)) = L + J.val.map (v ω))
    (hψ : ∀ t z, w' z ≠ 0 → G.toPD.circleOf (ext t) z = G.toPD.circleOf (ext t) (φ (ψ z)))
    (hπkept : ∀ r : Fin n × Bool, (∃ c, f c = r.1) → π (G.outDart r) = G.outDart r)
    (hπω : ∀ r, ω r ≠ 0 → π (G.outDart r) = G.outDart r)
    (hπcover : ∀ t d, ∃ r, G.toPD.dartCircle (ext t) (π (G.outDart r)) =
      G.toPD.dartCircle (ext t) d)
    (hkw : ∀ ω' r, (∀ c, f c ≠ r.1) → kw ω' r = 0)
    (hsum : ∀ ω' t C, (∑ r, if G.toPD.dartCircle (ext t) (π (G.outDart r)) = C then ω' r else 0) =
      (∑ r, if G.toPD.dartCircle (ext t) (π (G.outDart r)) = C then kw ω' r else 0) +
        ∑ j ∈ J, if G.toPD.dartCircle (ext t) (π (G.outDart j)) = C then v ω' j else 0)
    (hcard : G₀.loops = G.loops + J.card) :
    ∃ σ : Equiv.Perm (Fin G₀.loops), ∀ t z,
      circleWeight (G₀.toPD.circleOf t) (circleWeight ψ w') (G₀.toPD.circleOf t z) =
        circleWeight (G₀.toPD.circleOf t) w (G₀.toPD.circleOf t (Sum.map id σ z)) := by
  classical
  set u := circleWeight ψ w' with hu
  let κ := fun t r => G.toPD.dartCircle (ext t) (π (G.outDart r))
  have hface : ∀ t x, circleWeight (G₀.toPD.circleOf t) u (G₀.toPD.circleOf t x) =
      circleWeight (G.toPD.circleOf (ext t)) w' (G.toPD.circleOf (ext t) (φ x)) := fun t x =>
    (WeightedCube.circleWeight_face φ ψ (hF.iff t) (hψ t) x).symm
  have hκω : ∀ t r, ω r ≠ 0 → κ t r = G.toPD.dartCircle (ext t) (G.outDart r) := fun t r h =>
    congrArg (G.toPD.dartCircle (ext t)) (hπω r h)
  have hout : ∀ p : Fin n₀ × Bool, G.outDart (f p.1, p.2) =
      (f (G₀.outDart p).1, (G₀.outDart p).2) := fun p => by
    show ((f p.1, outSlot (G.sgn (f p.1)) p.2) : Fin n × ZMod 4) = _
    rw [hsgn]
    rfl
  have hκf : ∀ t (p : Fin n₀ × Bool), κ t (f p.1, p.2) =
      G.toPD.circleOf (ext t) (φ (G₀.toPD.edgeOf (G₀.outDart p))) := fun t p => by
    show G.toPD.dartCircle (ext t) (π (G.outDart (f p.1, p.2))) = _
    rw [hπkept _ ⟨p.1, rfl⟩, hout]
    exact (hφd t _ _).symm
  -- the new components are the images of the closed passages
  have hnew : ∀ (l : Fin G₀.loops), ¬ l.val < G.loops → ∀ t,
      ∃ d, G.toPD.circleOf (ext t) (φ (Sum.inr l)) = G.toPD.dartCircle (ext t) d := by
    intro l hl t
    generalize hz : φ (Sum.inr l) = z
    induction z using G.toPD.edge_cases with
    | dart d => exact ⟨d, PD.circleOf_edgeOf _ _ _⟩
    | loop l' =>
      have hl' : l'.val < G₀.loops := by have := l'.2; have := hcard; simp only [toPD_loops] at *; omega
      have h1 := (hF.iff t (Sum.inr l) (Sum.inr ⟨l'.val, hl'⟩)).1 (by
        rw [hz, hφl ⟨l'.val, hl'⟩ l'.2])
      exact absurd (Sum.inr_injective h1 ▸ l'.2 : l.val < G.loops) hl
  have hkw' : ∀ t ω' (C : G.toPD.Circle (ext t)),
      (∀ p : Fin n₀ × Bool, κ t (f p.1, p.2) ≠ C) →
      (∑ r, if κ t r = C then kw ω' r else 0) = 0 := by
    intro t ω' C hC
    refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs with h
    · refine hkw ω' r fun c hc => hC (c, r.2) ?_
      rw [hc]
      exact h
    · rfl
  have hdartloop : ∀ t (l : Fin G₀.loops) (p : Fin n₀ × Bool),
      κ t (f p.1, p.2) ≠ G.toPD.circleOf (ext t) (φ (Sum.inr l)) := fun t l p h => by
    rw [hκf] at h
    exact Sum.inl_ne_inr ((hF.iff t _ _).1 h)
  have hg : ∀ t (l : {l : Fin G₀.loops // ¬ l.val < G.loops}),
      ∃ j : {j // j ∈ J}, κ t j = G.toPD.circleOf (ext t) (φ (Sum.inr l.1)) := by
    intro t l
    obtain ⟨d, hd⟩ := hnew l.1 l.2 t
    obtain ⟨r, hr⟩ := hπcover t d
    have h1 := hsum (fun _ => 1) t (G.toPD.circleOf (ext t) (φ (Sum.inr l.1)))
    rw [hkw' t _ _ (hdartloop t l.1), zero_add] at h1
    by_contra hj
    push Not at hj
    rw [Finset.sum_eq_zero (s := J) fun j hjJ => if_neg (hj ⟨j, hjJ⟩)] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => by split_ifs <;> norm_num).1 h1 r
      (Finset.mem_univ r)
    rw [if_pos (hr.trans hd.symm)] at h2
    exact one_ne_zero h2
  choose g hg using hg
  have hgi : ∀ t, Injective (g t) := fun t l l' h => by
    have h1 := (hg t l).symm.trans (h ▸ hg t l')
    exact Subtype.ext (Sum.inr_injective ((hF.iff t _ _).1 h1))
  have hgb : ∀ t, Bijective (g t) := fun t => by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hgi t, ?_⟩
    rw [Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {l : Fin G₀.loops // l.val < G.loops} = G.loops :=
      Fintype.card_fin_lt_of_le (by omega)
    omega
  -- circles through darts
  have hdart : ∀ t (d : G₀.toPD.Dart),
      circleWeight (G₀.toPD.circleOf t) u (G₀.toPD.dartCircle t d) =
        circleWeight (G₀.toPD.circleOf t) w (G₀.toPD.dartCircle t d) := by
    intro t d
    have e1 := hface t (G₀.toPD.edgeOf d)
    rw [PD.circleOf_edgeOf] at e1
    rw [e1, circleWeight_dartCircle hw, hφd, circleWeight_dartCircle hw']
    have e2 : ∀ r, (if G.toPD.dartCircle (ext t) (G.outDart r) =
        G.toPD.dartCircle (ext t) (f d.1, d.2) then ω r else 0) =
        if κ t r = G.toPD.dartCircle (ext t) (f d.1, d.2) then ω r else 0 := fun r => by
      by_cases h0 : ω r = 0
      · simp [h0]
      · rw [hκω t r h0]
    rw [Finset.sum_congr rfl fun r _ => e2 r, hsum ω t,
      Finset.sum_eq_zero (s := J) fun j hj => ?_, add_zero]
    · refine (Finset.sum_of_injOn (fun p => (f p.1, p.2)) (fun p _ p' _ h => ?_)
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun r _ hr => ?_) fun p _ => ?_).symm
      · exact Prod.ext (hF.inj (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
      · rw [hkw ω r fun c hc => hr ⟨(c, r.2), Finset.mem_coe.2 (Finset.mem_univ _),
          Prod.ext hc rfl⟩, ite_self]
      · refine if_congr ?_ rfl rfl
        rw [← PD.circleOf_edgeOf G₀.toPD t (G₀.outDart p), ← PD.circleOf_edgeOf G₀.toPD t d,
          ← hφd t d.1 d.2, ← hF.iff t]
        show _ ↔ κ t (f p.1, p.2) = _
        rw [hκf]
    · obtain ⟨l, hl⟩ := (hgb t).2 ⟨j, hj⟩
      refine if_neg fun h => ?_
      have h1 := hg t l
      rw [hl] at h1
      have h2 : G.toPD.circleOf (ext t) (φ (G₀.toPD.edgeOf d)) =
          G.toPD.circleOf (ext t) (φ (Sum.inr l.1)) := by
        rw [hφd]
        exact h.symm.trans h1
      exact Sum.inl_ne_inr ((hF.iff t _ _).1 h2)
  -- components without crossings
  let t₀ : G₀.toPD.State := fun _ => false
  have hold : ∀ (l : Fin G₀.loops) (hl : l.val < G.loops),
      u (Sum.inr l) = w' (Sum.inr ⟨l.val, hl⟩) := fun l hl => by
    refine (circleWeight_loop u t₀ l).symm.trans ((hface t₀ _).trans ?_)
    rw [hφl l hl]
    exact circleWeight_loop w' _ _
  have hnewval : ∀ l : {l : Fin G₀.loops // ¬ l.val < G.loops},
      u (Sum.inr l.1) = v ω (g t₀ l) := fun l => by
    obtain ⟨d, hd⟩ := hnew l.1 l.2 t₀
    refine (circleWeight_loop u t₀ l.1).symm.trans ((hface t₀ _).trans ?_)
    rw [hd, circleWeight_dartCircle hw', ← hd]
    have e2 : ∀ r, (if G.toPD.dartCircle (ext t₀) (G.outDart r) =
        G.toPD.circleOf (ext t₀) (φ (Sum.inr l.1)) then ω r else 0) =
        if κ t₀ r = G.toPD.circleOf (ext t₀) (φ (Sum.inr l.1)) then ω r else 0 := fun r => by
      by_cases h0 : ω r = 0
      · simp [h0]
      · rw [hκω t₀ r h0]
    rw [Finset.sum_congr rfl fun r _ => e2 r, hsum ω t₀, hkw' t₀ ω _ (hdartloop t₀ l.1),
      zero_add, Finset.sum_eq_single_of_mem ((g t₀ l) : Fin n × Bool) (g t₀ l).2
        fun j hj hne => if_neg fun h => hne ?_, if_pos (hg t₀ l)]
    obtain ⟨l', hl'⟩ := (hgb t₀).2 ⟨j, hj⟩
    have h1 := hg t₀ l'
    rw [hl'] at h1
    have : l' = l := Subtype.ext (Sum.inr_injective ((hF.iff t₀ _ _).1 (h1.symm.trans h)))
    rw [this] at hl'
    exact congrArg Subtype.val hl'.symm
  have hmulti : (Finset.univ.val.map fun l : Fin G₀.loops => u (Sum.inr l)) =
      Finset.univ.val.map fun l : Fin G₀.loops => w (Sum.inr l) := by
    rw [hwL, ← hw'L]
    let e : Fin G.loops ⊕ {j // j ∈ J} ≃ Fin G₀.loops :=
      (Equiv.sumCongr (Fin.castLEquiv (by omega : G.loops ≤ G₀.loops))
        (Equiv.ofBijective _ (hgb t₀)).symm).trans (Equiv.sumCompl _)
    rw [← Multiset.map_univ_val_equiv e, Multiset.map_map]
    show (Multiset.map _ (Finset.univ : Finset (Fin G.loops ⊕ {j // j ∈ J})).val) = _
    rw [← Finset.univ_disjSum_univ]
    show Multiset.map _ (Multiset.disjSum _ _) = _
    rw [Multiset.disjSum, Multiset.map_add, Multiset.map_map, Multiset.map_map]
    refine congrArg₂ (· + ·) (Multiset.map_congr rfl fun l _ => ?_) ?_
    · exact hold _ l.2
    · rw [← Multiset.attach_map_val J.val, Multiset.map_map]
      refine Multiset.map_congr rfl fun j _ => ?_
      show u (Sum.inr ((Equiv.ofBijective _ (hgb t₀)).symm j).1) = v ω j
      rw [hnewval, Equiv.ofBijective_apply_symm_apply (g t₀) (hgb t₀) j]
  obtain ⟨σ, hσ⟩ := WeightedCode.exists_perm_of_map_eq hmulti
  refine ⟨σ, fun t z => ?_⟩
  induction z using G₀.toPD.edge_cases with
  | dart d => exact hdart t d
  | loop l =>
    show _ = circleWeight _ w (G₀.toPD.circleOf t (Sum.inr (σ l)))
    rw [circleWeight_loop, circleWeight_loop, hσ]

end GaussCode

end Reidemeister
