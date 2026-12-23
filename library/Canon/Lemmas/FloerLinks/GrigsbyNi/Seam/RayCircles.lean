/-
The circles of the code of a plane diagram with a ray from those of its strand code.
-/
import Canon.Lemmas.Diagram.MergeSplit
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.RayPassages
import Canon.Lemmas.Khovanov.CubeRelabel

/-!
# The circles of a strand code of a plane diagram

A strand code of numbered meetings and crossings of a plane diagram maps onto the arcs of every
marked code, and two segments lie on one circle exactly when their arcs do.

## Main results

* `FloerLinks.GrigsbyNi.Seam.IsCode.exists_arcMap`: the map onto the arcs.
-/

open Diagram Reidemeister KhovanovB Function

namespace FloerLinks.GrigsbyNi.Seam

open StrandCode

variable {k n m : ℕ}

/-- The strand code of numbered meetings and crossings of a plane diagram. -/
structure IsCode (P : PlaneDiagram k) (x : Fin n → Fin k × ℝ) (pt : Fin m → Bool → Fin k × ℝ)
    (S : StrandCode n m) : Prop where
  next : ∀ q, IsNextPassage (period k) (pos x pt) q (S.succ q)
  oriented : ∀ c, S.oriented c = decide (0 <
    planeDet (deriv (P (pt c false).1) (pt c false).2) (deriv (P (pt c true).1) (pt c true).2))

variable {D : PD} {o : D.Orientation} {P : PlaneDiagram k} {comp : D.Dart → Fin k}
  {par : D.Dart → ℝ} {loop : Fin D.loops → Fin k} {α : ℝ} {x : Fin n → Fin k × ℝ}
  {pt : Fin m → Bool → Fin k × ℝ}

/-- The smoothing commutes with passing straight on. -/
theorem smooth_opp (D : PD) (s : D.State) (d : D.Dart) :
    D.smooth s (D.opp d) = D.opp (D.smooth s d) := by
  obtain ⟨c, i⟩ := d
  have key : ∀ (v sc : Bool) (i : ZMod 4),
      (if (decide (i + 2 = 1 ∨ i + 2 = 3) == v) = sc then i + 2 + 1 else i + 2 - 1) =
        (if (decide (i = 1 ∨ i = 3) == v) = sc then i + 1 else i - 1) + 2 := by decide
  simp only [PD.smooth, PD.opp, D.isOver_eq]
  rw [← apply_ite (fun a : ZMod 4 => (c, a)), ← apply_ite (fun a : ZMod 4 => (c, a)),
    key (D.oddOver c) (s c) i]

/-- **The segments map onto the arcs, and their circles correspond.** -/
theorem IsCode.exists_arcMap {S : StrandCode n m} (h : IsRayData P α x pt) (hS : IsCode P x pt S)
    (hm : D.IsMarking o P comp par) (hl : Injective loop)
    (hfree : ∀ l t, P (loop l) t ∉ P.crossings)
    (hloop : ∀ i, (∀ t, P i t ∉ P.crossings) → ∃ l, loop l = i) :
    ∃ (π : Fin m ≃ D.Crossing) (φ : Node n m → D.Edge), Surjective φ ∧
      (∀ q, IsArcAt D o P comp par loop (pos x pt q) (φ q)) ∧
      (∀ s z z', S.circ s z = S.circ s z' ↔
        D.circleOf (CubeRelabel.relabelState π s) (φ z) =
          D.circleOf (CubeRelabel.relabelState π s) (φ z')) ∧
      ∀ c, ∃ d, d.1 = π c ∧ φ (Sum.inr (c, false)) = D.edgeOf d ∧
        φ (S.inSeg (Sum.inr (c, false))) = D.edgeOf (D.opp d) := by
  classical
  obtain ⟨π, out, hout, hne, hall, hor⟩ := h.exists_passages hm hloop hfree
  choose φ hφ using fun q : Node n m =>
    exists_isArcAt hm hloop (pos x pt q).1 (pos x pt q).2
  have hcrit : ∀ q w, S.succ q = w → ∃ t t', SamePoint (period k) (pos x pt q) ((pos x pt q).1, t) ∧
      SamePoint (period k) (pos x pt w) ((pos x pt q).1, t') ∧ t = (pos x pt q).2 ∧ t < t' ∧
        ∀ u ∈ Set.Ioo t t', P (pos x pt q).1 u ∉ P.crossings := by
    rintro q _ rfl
    obtain ⟨h1, l, h2, h3, h4⟩ := hS.next q
    refine ⟨_, (pos x pt (S.succ q)).2 + l * period k (pos x pt q).1, SamePoint.refl _ _,
      ⟨h1, l, by rw [h1]⟩, rfl, h2, fun u hu hc => ?_⟩
    obtain ⟨c, b, hcb, l', hl'⟩ := h.exists_node hc
    dsimp only at hcb hl'
    refine h4 (Sum.inr (c, b)) l' hcb ?_
    show (pos x pt q).2 < (pt c b).2 + _ ∧ (pt c b).2 + _ < _
    rw [← hcb, ← hl']
    exact hu
  -- the arc after a passage starts at its outgoing dart, the arc before ends opposite to it
  have hpass : ∀ c b, φ (Sum.inr (c, b)) = D.edgeOf (out c b) := fun c b => by
    refine (hφ _).unique hm hl hfree (Or.inl ⟨out c b, (hout c b).1, rfl, 0, le_rfl,
      by simpa [pos] using (hout c b).2.2, fun τ hτ => absurd hτ (by simp)⟩)
  have hin : ∀ c b, φ (S.inSeg (Sum.inr (c, b))) = D.edgeOf (D.opp (out c b)) := fun c b => by
    obtain ⟨t, t', -, hw, ht0, ht, hno⟩ := hcrit _ _ (S.succ_inSeg (Sum.inr (c, b)))
    have hw' := samePoint_iff.1 hw
    have hc : P (pos x pt (S.inSeg (Sum.inr (c, b)))).1 t' ∈ P.crossings :=
      (P.apply_eq_of_sameParam hw').symm ▸ h.mem_crossings c b
    have hq := hφ (S.inSeg (Sum.inr (c, b)))
    obtain ⟨d, hd, he, hs⟩ := IsArcAt.exists_dart hm hfree
      (t := t) (ht0 ▸ hq) ht hno hc
    rw [he]
    rcases hm.eq_or_eq_opp (d := out c b) (d' := d) (((hout c b).2.2.trans hw'.symm).trans hs.symm)
      with h1 | h1
    · rw [h1, (hout c b).1] at hd
      exact absurd hd (by simp)
    · rw [h1]
  have hhit : ∀ y j, S.succ y = Sum.inl j → φ y = φ (Sum.inl j) := fun y j hy => by
    obtain ⟨t, t', -, hw, ht0, ht, hno⟩ := hcrit y _ hy
    have hw' := samePoint_iff.1 hw
    have h' := IsArcAt.mono (t := t) (ht0 ▸ hφ y) ht.le fun u hu => by
      rcases hu.2.lt_or_eq with hlt | rfl
      · exact hno u ⟨hu.1, hlt⟩
      · exact P.apply_eq_of_sameParam hw' ▸ h.off j
    refine (IsArcAt.unique hm hl hfree ?_ (hφ _))
    rcases h' with ⟨d, hd, he, θ, hθ, hs, hf⟩ | ⟨l, hll, he⟩
    · exact Or.inl ⟨d, hd, he, θ, hθ, hs.trans hw', hf⟩
    · exact Or.inr ⟨l, hll.trans hw'.1, he⟩
  -- arcs that are equal carry segments of one circle
  have hcomp : ∀ y y', φ y = φ y' → (pos x pt y').1 = (pos x pt y).1 := fun y y' he => by
    rcases hφ y with ⟨d, -, e, _, _, hs, _⟩ | ⟨l, hll, e⟩ <;>
      rcases hφ y' with ⟨d', -, e', _, _, hs', _⟩ | ⟨l', hll', e'⟩
    · rw [e, e'] at he
      rw [← hs.1, ← hs'.1]
      rcases (D.edgeSetoid_iff d d').1 (Quotient.exact (Sum.inl_injective he)) with rfl | rfl
      · rfl
      · exact hm.comp_edge d
    · rw [e, e'] at he
      exact absurd he Sum.inl_ne_inr
    · rw [e, e'] at he
      exact absurd he Sum.inr_ne_inl
    · rw [e, e'] at he
      rw [← hll, ← hll', Sum.inr_injective he]
  have hpow : ∀ y y', φ y = φ y' → ∃ N : ℕ, (S.succ ^ N) y = y' := fun y y' he =>
    (sameCycle_of_fst_eq (fun _ => Real.two_pi_pos) h.pos_inj hS.next
      (hcomp y y' he)).exists_nat_pow_eq
  have hzero : ∀ (s : Fin m → Bool) (z : Node n m) (N : ℕ),
      (∀ c b, φ (Sum.inr (c, b)) = φ z → Sum.inr (c, b) = z) →
      φ ((S.succ ^ N) z) = φ z → S.circ s ((S.succ ^ N) z) = S.circ s z := by
    intro s z N hz
    induction N with
    | zero => exact fun _ => rfl
    | succ N ih =>
      intro he
      rw [pow_succ', Equiv.Perm.mul_apply] at he ⊢
      generalize hw : (S.succ ^ N) z = w at ih he ⊢
      rcases hu : S.succ w with j | ⟨c, b⟩
      · rw [hu] at he
        have hlink := Link.hit (S := S) (s := s) j
        rw [show S.inSeg (Sum.inl j) = w from (Equiv.symm_apply_eq _).2 hu.symm] at hlink
        rw [← ih ((hhit w j hu).trans he)]
        exact ((S.circ_eq_iff).2 (Relation.EqvGen.rel _ _ hlink)).symm
      · rw [hu] at he
        rw [hz c b he]
  have hwell : ∀ (s : Fin m → Bool) y y', φ y = φ y' → S.circ s y = S.circ s y' := by
    intro s y y' he
    by_cases hp : ∃ c b, φ (Sum.inr (c, b)) = φ y
    · obtain ⟨c, b, hcb⟩ := hp
      have hz : ∀ c' b', φ (Sum.inr (c', b')) = φ (Sum.inr (c, b)) →
          (Sum.inr (c', b') : Node n m) = Sum.inr (c, b) := fun c' b' e => by
        rw [hpass, hpass] at e
        rcases (D.edgeSetoid_iff _ _).1 (Quotient.exact (Sum.inl_injective e)) with h1 | h1
        · have h2 : (π c' : D.Crossing) = π c := by
            rw [← (hout c' b').2.1, ← (hout c b).2.1, h1]
          obtain rfl := π.injective h2
          cases b <;> cases b' <;> first
            | rfl
            | exact absurd h1 (hne c' false)
            | exact absurd h1 (hne c' true)
        · have := congrArg o.out h1
          rw [o.out_edge, (hout c b).1, (hout c' b').1] at this
          exact absurd this (by simp)
      obtain ⟨N, hN⟩ := hpow _ y hcb
      obtain ⟨N', hN'⟩ := hpow _ y' (hcb.trans he)
      rw [← hN, ← hN', hzero s _ N hz (hN.symm ▸ hcb.symm),
        hzero s _ N' hz (hN'.symm ▸ (hcb.trans he).symm)]
    · push Not at hp
      obtain ⟨N, hN⟩ := hpow y y' he
      rw [← hN, hzero s y N (fun c b e => absurd e (hp c b)) (hN.symm ▸ he.symm)]
  have hsurj : Surjective φ := fun a => by
    induction a using D.edge_cases with
    | dart d =>
      cases hd : o.out d
      · obtain ⟨c, b, hcb⟩ := hall (D.edge d) (by rw [o.out_edge, hd]; rfl)
        exact ⟨_, (hpass c b).trans (hcb ▸ edgeOf_edge_eq D d)⟩
      · obtain ⟨c, b, hcb⟩ := hall d hd
        exact ⟨_, (hpass c b).trans (hcb ▸ rfl)⟩
    | loop l =>
      obtain ⟨j, hj⟩ := h.meets (loop l)
      exact ⟨Sum.inl j, (hφ _).unique hm hl hfree (Or.inr ⟨l, hj.symm, rfl⟩)⟩
  refine ⟨π, φ, hsurj, hφ, fun s z z' => ?_, fun c =>
    ⟨out c false, (hout c false).2.1, hpass c false, hin c false⟩⟩
  set s' := CubeRelabel.relabelState π s with hs'
  have hstate : ∀ c, s' (π c) = s c := fun c => by simp [hs']
  have hsm : ∀ c b, D.smooth s' (out c b) =
      if s c = S.oriented c then D.opp (out c (!b)) else out c (!b) := fun c b => by
    rw [smooth_eq_or (hout c b).1 (hout c (!b)).1
      ((hout c (!b)).2.1.trans (hout c b).2.1.symm) (hne c b), (hout c b).2.1, hstate, hor,
      ← hS.oriented]
  constructor
  · intro hc
    induction (S.circ_eq_iff).1 hc with
    | rel u v huv =>
      cases huv with
      | hit j => rw [hhit _ j (S.succ_inSeg _)]
      | straight c b hsc =>
        rw [hin, hpass, D.circleOf_edgeOf, D.circleOf_edgeOf,
          ← D.dartCircle_smooth s' (out c (!b)), hsm, if_pos hsc, Bool.not_not]
      | turnedIn c hsc =>
        rw [hin, hin, D.circleOf_edgeOf, D.circleOf_edgeOf,
          ← D.dartCircle_smooth s' (D.opp (out c true)), smooth_opp, hsm, if_neg hsc]
        rfl
      | turnedOut c hsc =>
        rw [hpass, hpass, D.circleOf_edgeOf, D.circleOf_edgeOf,
          ← D.dartCircle_smooth s' (out c true), hsm, if_neg hsc]
        rfl
    | refl => rfl
    | symm u v huv ih => exact (ih ((S.circ_eq_iff).2 huv)).symm
    | trans u v w huv hvw ih ih' =>
      exact (ih ((S.circ_eq_iff).2 huv)).trans (ih' ((S.circ_eq_iff).2 hvw))
  · -- back from the circles of the code
    let Ψ : D.Edge → S.Circle s := fun a => S.circ s (surjInv hsurj a)
    have hΨ : ∀ y, Ψ (φ y) = S.circ s y := fun y => hwell s _ _ (surjInv_eq hsurj _)
    have hlink : ∀ u v, S.Link s u v → Ψ (φ u) = Ψ (φ v) := fun u v huv => by
      rw [hΨ, hΨ]
      exact (S.circ_eq_iff).2 (Relation.EqvGen.rel _ _ huv)
    have hout_smooth : ∀ c b, Ψ (D.edgeOf (out c b)) = Ψ (D.edgeOf (D.smooth s' (out c b))) ∧
        Ψ (D.edgeOf (D.opp (out c b))) = Ψ (D.edgeOf (D.opp (D.smooth s' (out c b)))) := by
      intro c b
      rw [hsm]
      split_ifs with hsc
      · rw [D.opp_opp, ← hin, ← hin, ← hpass, ← hpass]
        have hb := Link.straight (S := S) (s := s) c (!b) hsc
        rw [Bool.not_not] at hb
        exact ⟨(hlink _ _ hb).symm, hlink _ _ (Link.straight c b hsc)⟩
      · rw [← hin, ← hin, ← hpass, ← hpass]
        cases b
        · exact ⟨(hlink _ _ (Link.turnedOut c hsc)).symm, (hlink _ _ (Link.turnedIn c hsc)).symm⟩
        · exact ⟨hlink _ _ (Link.turnedOut c hsc), hlink _ _ (Link.turnedIn c hsc)⟩
    have hle : StateCircles.circleSetoid D.edge (D.smooth s') ≤
        Setoid.ker (fun d => Ψ (D.edgeOf d)) :=
      StateCircles.circleSetoid_le (fun d => congrArg Ψ (edgeOf_edge_eq D d).symm) fun d => by
        show Ψ (D.edgeOf d) = Ψ (D.edgeOf (D.smooth s' d))
        cases hd : o.out d
        · obtain ⟨c, b, hcb⟩ := hall (D.opp d) (by rw [o.out_opp, hd]; rfl)
          rw [show d = D.opp (out c b) by rw [← hcb, D.opp_opp], smooth_opp]
          exact (hout_smooth c b).2
        · obtain ⟨c, b, rfl⟩ := hall d hd
          exact (hout_smooth c b).1
    have hback : ∀ a a', D.circleOf s' a = D.circleOf s' a' → Ψ a = Ψ a' := fun a a' he => by
      induction a using D.edge_cases with
      | dart d =>
        induction a' using D.edge_cases with
        | dart d' => exact hle ((D.dartCircle_eq_iff_circleSetoid s' d d').1 he)
        | loop l' => exact absurd he (D.dartCircle_ne_loopCircle s' d l')
      | loop l =>
        induction a' using D.edge_cases with
        | dart d' => exact absurd he.symm (D.dartCircle_ne_loopCircle s' d' l)
        | loop l' =>
          rw [show l = l' from Sum.inr_injective he]
    exact fun he => (hΨ z).symm.trans ((hback _ _ he).trans (hΨ z'))

end FloerLinks.GrigsbyNi.Seam
