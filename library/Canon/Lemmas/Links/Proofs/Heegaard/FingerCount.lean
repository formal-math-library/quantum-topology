import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.StepOne.Descent

/-!
# The boundary cycles of the regions under a finger

Each region of a system of curves has boundary cycles: the classes of quadrants joined along arcs,
and the sides of circles without a crossing. A finger of a beta circle across a region to an alpha
circle, between two boundary cycles of the region, joins these two, and its tip is a new one. So
the number of boundary cycles stays the same.

## Main definitions

* `Published.Links.Heegaard.Cycle`: the boundary cycles of all regions.

## Main results

* `Published.Links.Heegaard.card_cycle_finger`: a finger between two boundary cycles keeps their
  number.
-/

noncomputable section

open Set Filter Function
open Canon Canon.Floer.Heegaard CurveSystem CurveFrame FingerChart Nice
open scoped Manifold ContDiff Topology

namespace Published.Links.Heegaard

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H H' : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} {c : H.FingerChart o} {F : H.CurveFrame o} {i j : Fin m}
  {u₁ u₂ : ℝ} {v v' : Bool} (FF : c.FingerFrame F H' i j u₁ u₂ v v')

omit [T2Space S] in
theorem new_injective : Injective FF.new := FF.bijective.1.comp Sum.inr_injective

/-- The beta edge of a new quadrant that is not the tip of the finger leads to an old quadrant or
round the circle to the other new one. -/
theorem edgeStep_false_new_eq (r l : Bool) :
    (∃ d, FF.old d = FF.frame.edgeStep false (FF.new (r, false, l))) ∨
      FF.frame.edgeStep false (FF.new (r, false, l)) = FF.new (!r, false, l) := by
  obtain ⟨i₀, t, t', σ, w, -, -, hd, hd'⟩ := joined_edgeStep (F := FF.frame) false
    (FF.new (r, false, l))
  obtain ⟨rfl, rfl, rfl, n, rfl⟩ := (FF.dartAt_beta r false l).rep_eq hd
  obtain ⟨x | ⟨r', f', l'⟩, hx⟩ := FF.bijective.2 (FF.frame.edgeStep false (FF.new (r, false, l)))
  · exact Or.inl ⟨x, hx⟩
  · change FF.new (r', f', l') = _ at hx
    rw [← hx] at hd' ⊢
    obtain ⟨-, h1, h2, -⟩ := (FF.dartAt_beta r' f' l').rep_eq hd'
    obtain rfl : l' = l := by cases l <;> cases l' <;> cases v <;> simp at h2 ⊢
    refine Or.inr ?_
    cases f'
    · congr 1
      cases r <;> cases r' <;> cases v <;> simp at h1 ⊢
    · have h3 := FF.edgeStep_false_new r' l'
      rw [hx, FF.frame.involutive_edgeStep false] at h3
      simpa using congrArg (fun p => p.2.1) (new_injective FF h3)

/-- The alpha edge of a new quadrant outside the finger leads to an old quadrant or round the
circle to the other new one. -/
theorem edgeStep_true_new_eq (r f : Bool) :
    (∃ d, FF.old d = FF.frame.edgeStep true (FF.new (r, f, false))) ∨
      FF.frame.edgeStep true (FF.new (r, f, false)) = FF.new (!r, f, false) := by
  obtain ⟨i₀, t, t', σ, w, -, -, hd, hd'⟩ := joined_edgeStep (F := FF.frame) true
    (FF.new (r, f, false))
  obtain ⟨rfl, rfl, rfl, n, rfl⟩ := (FF.dartAt_alpha r f false).rep_eq hd
  obtain ⟨x | ⟨r', f', l'⟩, hx⟩ := FF.bijective.2 (FF.frame.edgeStep true (FF.new (r, f, false)))
  · exact Or.inl ⟨x, hx⟩
  · change FF.new (r', f', l') = _ at hx
    rw [← hx] at hd' ⊢
    obtain ⟨-, h1, h2, -⟩ := (FF.dartAt_alpha r' f' l').rep_eq hd'
    obtain rfl : f' = f := by cases f <;> cases f' <;> cases v' <;> simp at h2 ⊢
    refine Or.inr ?_
    cases l'
    · congr 1
      cases r <;> cases r' <;> cases v' <;> simp at h1 ⊢
    · have h3 := FF.edgeStep_true_new r' f'
      rw [hx, FF.frame.involutive_edgeStep true] at h3
      simpa using congrArg (fun p => p.2.2) (new_injective FF h3)

/-- On a circle without other crossings the new crossings are joined also the long way round. -/
theorem edgeStep_false_new_of_uncrossed (hi : ¬(F.times false i).Nonempty) (r l : Bool) :
    FF.frame.edgeStep false (FF.new (r, false, l)) = FF.new (!r, false, l) := by
  refine (edgeStep_false_new_eq FF r l).resolve_left ?_
  rintro ⟨x, hx⟩
  obtain ⟨i₀, t, t', σ, w, -, -, hd, hd'⟩ := joined_edgeStep (F := FF.frame) false
    (FF.new (r, false, l))
  obtain ⟨rfl, -⟩ := (FF.dartAt_beta r false l).rep_eq hd
  obtain ⟨i₁, t₁, σ₁, v₁, h₁⟩ := F.exists_dartAt false x
  obtain ⟨rfl, -⟩ := (FF.insertion_beta.dartAt h₁).rep_eq (hx ▸ hd')
  exact hi ⟨_, h₁.mem_times⟩

/-- On a circle without other crossings the new crossings are joined also the long way round. -/
theorem edgeStep_true_new_of_uncrossed (hj : ¬(F.times true j).Nonempty) (r f : Bool) :
    FF.frame.edgeStep true (FF.new (r, f, false)) = FF.new (!r, f, false) := by
  refine (edgeStep_true_new_eq FF r f).resolve_left ?_
  rintro ⟨x, hx⟩
  obtain ⟨i₀, t, t', σ, w, -, -, hd, hd'⟩ := joined_edgeStep (F := FF.frame) true
    (FF.new (r, f, false))
  obtain ⟨rfl, -⟩ := (FF.dartAt_alpha r f false).rep_eq hd
  obtain ⟨i₁, t₁, σ₁, v₁, h₁⟩ := F.exists_dartAt true x
  obtain ⟨rfl, -⟩ := (FF.insertion_alpha.dartAt h₁).rep_eq (hx ▸ hd')
  exact hj ⟨_, h₁.mem_times⟩

/-- The finger joins two boundary cycles: if the two cut edges are not on one cycle, the quadrants
on either side of the finger are on one. -/
theorem sameFace_new (hdis : ∀ t a, F.OnEdge false i u₁ v t → F.OnEdge true j u₂ v' a →
    ¬F.SameFace t a) (hi : u₁ ∉ F.times false i) (hj : u₂ ∉ F.times true j) :
    FF.frame.SameFace (FF.new (true, false, false)) (FF.new (false, false, false)) := by
  by_cases hi' : (F.times false i).Nonempty
  swap
  · exact edgeStep_false_new_of_uncrossed FF hi' true false ▸ sameFace_edgeStep false _
  by_cases hj' : (F.times true j).Nonempty
  swap
  · exact edgeStep_true_new_of_uncrossed FF hj' true false ▸ sameFace_edgeStep true _
  obtain ⟨t, ht⟩ := F.exists_onEdge hi hi' v
  obtain ⟨a, ha⟩ := F.exists_onEdge hj hj' v'
  have h := FF.sameFace_old ht ha (hdis t a ht ha) (sameFace_edgeStep false t)
  have hv : (false == !v) = v := by cases v <;> rfl
  have h1 := FF.edgeStep_false_old (l := false) (hv.symm ▸ ht)
  have h2 := FF.edgeStep_false_old (l := false) (hv.symm ▸ ht.edgeStep)
  have hpar := F.edgeStep_mod_two false t
  rw [show decide ((F.edgeStep false t).2.val % 2 = 0) = !decide (t.2.val % 2 = 0) by
    rw [← decide_not, decide_eq_decide]; omega] at h2
  have h3 := ((sameFace_edgeStep (F := FF.frame) false (FF.old t)).symm.trans h).trans
    (sameFace_edgeStep false _)
  rw [h1, h2] at h3
  cases hp : decide (t.2.val % 2 = 0) <;> rw [hp] at h3
  exacts [h3.symm, h3]

/-- Old quadrants on one boundary cycle stay on one. -/
theorem sameFace_old (hdis : ∀ t a, F.OnEdge false i u₁ v t → F.OnEdge true j u₂ v' a →
    ¬F.SameFace t a) (hi : u₁ ∉ F.times false i) (hj : u₂ ∉ F.times true j) {x y : H.Dart}
    (h : F.SameFace x y) : FF.frame.SameFace (FF.old x) (FF.old y) := by
  have hnew := sameFace_new FF hdis hi hj
  have hnew' : ∀ r r',
      FF.frame.SameFace (FF.new (r, false, false)) (FF.new (r', false, false)) := by
    intro r r'
    cases r <;> cases r'
    exacts [.refl _, hnew.symm, hnew, .refl _]
  induction h with
  | refl x => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel x y hxy =>
    obtain ⟨b, rfl⟩ := hxy
    by_cases h : if b then F.OnEdge true j u₂ v' x else F.OnEdge false i u₁ v x
    swap
    · exact FF.sameFace_old_edgeStep b x h
    refine ((sameFace_edgeStep b _).trans ?_).trans
      (sameFace_edgeStep b (FF.old (F.edgeStep b x))).symm
    cases b
    · have hv : (false == !v) = v := by cases v <;> rfl
      rw [FF.edgeStep_false_old (l := false) (hv.symm ▸ h),
        FF.edgeStep_false_old (l := false) (hv.symm ▸ OnEdge.edgeStep h)]
      exact hnew' _ _
    · have hv : (false == !v') = v' := by cases v' <;> rfl
      rw [FF.edgeStep_true_old (f := false) (hv.symm ▸ h),
        FF.edgeStep_true_old (f := false) (hv.symm ▸ OnEdge.edgeStep h)]
      exact hnew' _ _

variable (F) in
/-- The boundary cycles of the regions: the classes of quadrants joined along arcs, and the two
sides of each circle without a crossing. -/
abbrev Cycle : Type := (Quot fun x y : H.Dart => ∃ a, F.edgeStep a x = y) ⊕ (H.uncrossed × Bool)

variable (F) in
/-- The boundary cycle on the side `w` of a circle at a time off the crossings. -/
def sideCycle (a : Bool) (l : Fin m) (u : ℝ) (hu : u ∉ F.times a l) (w : Bool) : Cycle F :=
  open scoped Classical in
  if h : (F.times a l).Nonempty then .inl (Quot.mk _ (F.exists_onEdge hu h w).choose)
  else .inr (⟨(a, l), F.mem_uncrossed_iff.2 h⟩, w)

theorem sideCycle_eq_of_onEdge {a : Bool} {l : Fin m} {u : ℝ} (hu : u ∉ F.times a l) {w : Bool}
    {d : H.Dart} (hd : F.OnEdge a l u w d) : sideCycle F a l u hu w = .inl (Quot.mk _ d) := by
  have hne : (F.times a l).Nonempty := by
    obtain ⟨-, t, σ, -, -, ht⟩ := hd
    exact ⟨t, ht.mem_times⟩
  rw [sideCycle, dif_pos hne]
  rcases hd.eq_or_eq_edgeStep (F.exists_onEdge hu hne w).choose_spec with h | h
  · rw [h]
  · rw [h]
    exact congrArg Sum.inl (Quot.sound ⟨a, rfl⟩).symm

theorem sideCycle_of_uncrossed {a : Bool} {l : Fin m} {u : ℝ} (hu : u ∉ F.times a l) {w : Bool}
    (h : ¬(F.times a l).Nonempty) :
    sideCycle F a l u hu w = .inr (⟨(a, l), F.mem_uncrossed_iff.2 h⟩, w) := by
  rw [sideCycle, dif_neg h]

/-- A finger between two boundary cycles keeps the number of boundary cycles. -/
theorem card_cycle_finger (hi : u₁ ∉ F.times false i) (hj : u₂ ∉ F.times true j)
    (hdis : sideCycle F false i u₁ hi v ≠ sideCycle F true j u₂ hj v') :
    Nat.card (Cycle FF.frame) = Nat.card (Cycle F) := by
  classical
  have hdis' : ∀ t a, F.OnEdge false i u₁ v t → F.OnEdge true j u₂ v' a → ¬F.SameFace t a :=
    fun t a ht ha h => hdis (by
      rw [sideCycle_eq_of_onEdge hi ht, sideCycle_eq_of_onEdge hj ha]
      exact congrArg Sum.inl (Quot.eqvGen_sound h))
  set x₀ := sideCycle F false i u₁ hi v
  set y₀ := sideCycle F true j u₂ hj v'
  have := F.finite_faces
  have := FF.frame.finite_faces
  have hunc : ∀ p : Bool × Fin m, p ∈ H'.uncrossed ↔
      p ∈ H.uncrossed ∧ p ≠ (false, i) ∧ p ≠ (true, j) := by
    rintro ⟨b, l⟩
    rw [F.mem_uncrossed_iff, FF.frame.mem_uncrossed_iff]
    cases b
    · have h := FF.insertion_beta.mem_times_iff l
      simp only [Set.Nonempty, h, not_exists, not_or, ne_eq, Prod.mk.injEq, true_and,
        Bool.false_eq_true, false_and, not_false_eq_true, and_true]
      refine ⟨fun h' => ⟨fun t => (h' t).1, fun e => (h' (FF.timeB true)).2 ⟨e, true, 0, by simp⟩⟩,
        fun h' t => ⟨h'.1 t, fun e => absurd e.1 h'.2⟩⟩
    · have h := FF.insertion_alpha.mem_times_iff l
      simp only [Set.Nonempty, h, not_exists, not_or, ne_eq, Prod.mk.injEq, true_and,
        reduceCtorEq, false_and, not_false_eq_true]
      refine ⟨fun h' => ⟨fun t => (h' t).1, fun e => (h' (FF.timeA true)).2 ⟨e, true, 0, by simp⟩⟩,
        fun h' t => ⟨h'.1 t, fun e => absurd e.1 h'.2⟩⟩
  have hbeq : ∀ a b : Bool, ((a == b) == b) = a := by decide
  have hself : ∀ b : Bool, (b == !b) = false := by decide
  have hstep : ∀ b z, (Quot.mk (fun x y : H'.Dart => ∃ b, FF.frame.edgeStep b x = y)
      (FF.frame.edgeStep b z)) = Quot.mk _ z := fun b z => (Quot.sound ⟨b, rfl⟩).symm
  -- from the new cycles to the old ones, of which two are joined
  let μ : Cycle F → Cycle F := fun x => if x = y₀ then x₀ else x
  have hμ₀ : μ x₀ = x₀ := by simp [μ]
  have hμ₁ : μ y₀ = x₀ := by simp [μ]
  obtain ⟨new', hnewA, hnewB, hnewT⟩ : ∃ new' : Bool → Bool → Cycle F ⊕ Unit,
      (∀ f, new' f false = .inl (μ (sideCycle F true j u₂ hj (f == !v')))) ∧
      (∀ l, new' false l = .inl (μ (sideCycle F false i u₁ hi (l == !v)))) ∧
      new' true true = .inr () := by
    refine ⟨fun f l => if l then if f then .inr () else
        .inl (μ (sideCycle F false i u₁ hi (true == !v)))
      else .inl (μ (sideCycle F true j u₂ hj (f == !v'))), fun f => rfl, fun l => ?_, rfl⟩
    cases l
    · simp only [Bool.false_eq_true, if_false]
      rw [show (false == !v') = v' by cases v' <;> rfl, show (false == !v) = v by
        cases v <;> rfl]
      exact congrArg Sum.inl (hμ₁.trans hμ₀.symm)
    · rfl
  let e := Equiv.ofBijective _ FF.bijective
  let θ₀ : H'.Dart → Cycle F ⊕ Unit := fun z =>
    Sum.elim (fun d => .inl (μ (.inl (Quot.mk _ d)))) (fun p => new' p.2.1 p.2.2) (e.symm z)
  have hold : ∀ d, θ₀ (FF.old d) = .inl (μ (.inl (Quot.mk _ d))) := fun d => by
    show Sum.elim _ _ (e.symm (e (.inl d))) = _
    rw [e.symm_apply_apply]
    rfl
  have hnew : ∀ r f l, θ₀ (FF.new (r, f, l)) = new' f l := fun r f l => by
    show Sum.elim _ _ (e.symm (e (.inr (r, f, l)))) = _
    rw [e.symm_apply_apply]
    rfl
  have hθold : ∀ b d, θ₀ (FF.frame.edgeStep b (FF.old d)) = θ₀ (FF.old d) := by
    intro b d
    cases b
    · by_cases h : ∃ w, F.OnEdge false i u₁ w d
      · obtain ⟨w, hw⟩ := h
        rw [FF.edgeStep_false_old (l := w == !v) (by rwa [hbeq]), hnew, hnewB, hold, hbeq,
          sideCycle_eq_of_onEdge hi hw]
      · rw [FF.insertion_beta.edgeStep_of_not_onEdge (not_exists.1 h), hold, hold]
        exact congrArg (fun x => Sum.inl (μ (Sum.inl x))) (Quot.sound ⟨false, rfl⟩).symm
    · by_cases h : ∃ w, F.OnEdge true j u₂ w d
      · obtain ⟨w, hw⟩ := h
        rw [FF.edgeStep_true_old (f := w == !v') (by rwa [hbeq]), hnew, hnewA, hold, hbeq,
          sideCycle_eq_of_onEdge hj hw]
      · rw [FF.insertion_alpha.edgeStep_of_not_onEdge (not_exists.1 h), hold, hold]
        exact congrArg (fun x => Sum.inl (μ (Sum.inl x))) (Quot.sound ⟨true, rfl⟩).symm
  have hθ₀ : ∀ b z, θ₀ (FF.frame.edgeStep b z) = θ₀ z := by
    intro b z
    obtain ⟨d | ⟨r, f, l⟩, rfl⟩ := FF.bijective.2 z
    · exact hθold b d
    show θ₀ (FF.frame.edgeStep b (FF.new (r, f, l))) = θ₀ (FF.new (r, f, l))
    cases b
    · cases f
      · rcases edgeStep_false_new_eq FF r l with ⟨d, hd⟩ | h
        · rw [← hd, ← hθold false d, hd, FF.frame.involutive_edgeStep false]
        · rw [h, hnew, hnew]
      · rw [FF.edgeStep_false_new, hnew, hnew]
    · cases l
      · rcases edgeStep_true_new_eq FF r f with ⟨d, hd⟩ | h
        · rw [← hd, ← hθold true d, hd, FF.frame.involutive_edgeStep true]
        · rw [h, hnew, hnew]
      · rw [FF.edgeStep_true_new, hnew, hnew]
  let θ : Cycle FF.frame → Cycle F ⊕ Unit := Sum.elim
    (Quot.lift θ₀ fun x y ⟨b, h⟩ => h ▸ (hθ₀ b x).symm)
    fun q => .inl (μ (.inr (⟨q.1.1, ((hunc _).1 q.1.2).1⟩, q.2)))
  -- and back
  let ψ : Cycle F ⊕ Unit → Cycle FF.frame := Sum.elim (Sum.elim
    (Quot.lift (fun d => .inl (Quot.mk _ (FF.old d))) fun x y h =>
      congrArg Sum.inl (Quot.eqvGen_sound (sameFace_old FF hdis' hi hj (.rel _ _ h))))
    fun q => if h : q.1.1 ∈ H'.uncrossed then .inr (⟨q.1.1, h⟩, q.2) else
      .inl (Quot.mk _ (if q.1.1 = (true, j) then FF.new (true, q.2 == !v', false) else
        FF.new (true, false, q.2 == !v))))
    fun _ => .inl (Quot.mk _ (FF.new (true, true, true)))
  have hψA : ∀ r w, ψ (.inl (sideCycle F true j u₂ hj w)) =
      .inl (Quot.mk _ (FF.new (r, w == !v', false))) := by
    intro r w
    by_cases hj' : (F.times true j).Nonempty
    · obtain ⟨d, hd, hr⟩ : ∃ d, F.OnEdge true j u₂ w d ∧
          xor (w == !v') (decide (d.2.val % 2 = 0)) = r := by
        obtain ⟨d, hd⟩ := F.exists_onEdge hj hj' w
        by_cases hr : xor (w == !v') (decide (d.2.val % 2 = 0)) = r
        · exact ⟨d, hd, hr⟩
        · refine ⟨_, hd.edgeStep, ?_⟩
          have hpar := F.edgeStep_mod_two true d
          rw [show decide ((F.edgeStep true d).2.val % 2 = 0) = !decide (d.2.val % 2 = 0) by
            rw [← decide_not, decide_eq_decide]; omega]
          revert hr; cases r <;> cases (w == !v') <;> cases decide (d.2.val % 2 = 0) <;> simp
      rw [sideCycle_eq_of_onEdge hj hd]
      refine congrArg Sum.inl ((hstep true _).symm.trans ?_)
      rw [FF.edgeStep_true_old (f := w == !v') (by rwa [hbeq]), hr]
    · rw [sideCycle_of_uncrossed hj hj']
      have h : (true, j) ∉ H'.uncrossed := fun h => ((hunc _).1 h).2.2 rfl
      show (if h : (true, j) ∈ H'.uncrossed then _ else _) = _
      rw [dif_neg h, if_pos rfl]
      cases r
      · exact congrArg Sum.inl ((hstep true _).symm.trans
          (by rw [edgeStep_true_new_of_uncrossed FF hj']; rfl))
      · rfl
  have hψB : ∀ r w, ψ (.inl (sideCycle F false i u₁ hi w)) =
      .inl (Quot.mk _ (FF.new (r, false, w == !v))) := by
    intro r w
    by_cases hi' : (F.times false i).Nonempty
    · obtain ⟨d, hd, hr⟩ : ∃ d, F.OnEdge false i u₁ w d ∧
          xor (w == !v) (decide (d.2.val % 2 = 0)) = r := by
        obtain ⟨d, hd⟩ := F.exists_onEdge hi hi' w
        by_cases hr : xor (w == !v) (decide (d.2.val % 2 = 0)) = r
        · exact ⟨d, hd, hr⟩
        · refine ⟨_, hd.edgeStep, ?_⟩
          have hpar := F.edgeStep_mod_two false d
          rw [show decide ((F.edgeStep false d).2.val % 2 = 0) = !decide (d.2.val % 2 = 0) by
            rw [← decide_not, decide_eq_decide]; omega]
          revert hr; cases r <;> cases (w == !v) <;> cases decide (d.2.val % 2 = 0) <;> simp
      rw [sideCycle_eq_of_onEdge hi hd]
      refine congrArg Sum.inl ((hstep false _).symm.trans ?_)
      rw [FF.edgeStep_false_old (l := w == !v) (by rwa [hbeq]), hr]
    · rw [sideCycle_of_uncrossed hi hi']
      have h : (false, i) ∉ H'.uncrossed := fun h => ((hunc _).1 h).2.1 rfl
      show (if h : (false, i) ∈ H'.uncrossed then _ else _) = _
      rw [dif_neg h, if_neg (by simp)]
      cases r
      · exact congrArg Sum.inl ((hstep false _).symm.trans
          (by rw [edgeStep_false_new_of_uncrossed FF hi']; rfl))
      · rfl
  have hψμ : ∀ x, ψ (.inl (μ x)) = ψ (.inl x) := by
    intro x
    by_cases hx : x = y₀
    · rw [hx, hμ₁, hψA true, hψB true, hself, hself]
    · simp [μ, hx]
  have hψθ : LeftInverse ψ θ := by
    rintro (z | q)
    · obtain ⟨z, rfl⟩ := Quot.exists_rep z
      show ψ (θ₀ z) = _
      obtain ⟨d | ⟨r, f, l⟩, rfl⟩ := FF.bijective.2 z
      · exact (congrArg ψ (hold d)).trans (hψμ _)
      refine (congrArg ψ (hnew r f l)).trans ?_
      cases l
      · rw [hnewA, hψμ, hψA r, hbeq]
        rfl
      cases f
      · rw [hnewB, hψμ, hψB r, hbeq]
        rfl
      · rw [hnewT]
        cases r
        · exact congrArg Sum.inl ((hstep true _).symm.trans (by rw [FF.edgeStep_true_new]; rfl))
        · rfl
    · refine (hψμ _).trans ?_
      show (if h : q.1.1 ∈ H'.uncrossed then _ else _) = _
      rw [dif_pos q.1.2]
  have hrange : range θ = {Sum.inl y₀}ᶜ := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩ hz
      have hμy : ∀ x, μ x ≠ y₀ := fun x => by
        by_cases hx : x = y₀
        · rw [hx, hμ₁]
          exact hdis
        · simp [μ, hx]
      have hz' : θ z = Sum.inl y₀ := hz
      rcases z with z | q
      · obtain ⟨z, rfl⟩ := Quot.exists_rep z
        change θ₀ z = _ at hz'
        obtain ⟨d | ⟨r, f, l⟩, rfl⟩ := FF.bijective.2 z
        · exact hμy _ (Sum.inl_injective ((hold d).symm.trans hz'))
        · have h := (hnew r f l).symm.trans hz'
          cases l
          · exact hμy _ (Sum.inl_injective ((hnewA f).symm.trans h))
          cases f
          · exact hμy _ (Sum.inl_injective ((hnewB true).symm.trans h))
          · exact absurd (hnewT.symm.trans h) (by simp)
      · exact hμy _ (Sum.inl_injective hz')
    · intro hx
      rcases x with x | ⟨⟩
      swap
      · exact ⟨.inl (Quot.mk _ (FF.new (true, true, true))), (hnew _ _ _).trans hnewT⟩
      have hx' : x ≠ y₀ := fun h => hx (congrArg Sum.inl h)
      have hμx : μ x = x := by simp [μ, hx']
      rcases x with d | ⟨⟨p, hp⟩, w⟩
      · obtain ⟨d, rfl⟩ := Quot.exists_rep d
        exact ⟨.inl (Quot.mk _ (FF.old d)), (hold d).trans (congrArg Sum.inl hμx)⟩
      by_cases hp' : p ∈ H'.uncrossed
      · exact ⟨.inr (⟨p, hp'⟩, w), congrArg Sum.inl hμx⟩
      by_cases h1 : p = (false, i)
      · subst h1
        refine ⟨.inl (Quot.mk _ (FF.new (true, false, w == !v))), (hnew _ _ _).trans ?_⟩
        rw [hnewB, hbeq, sideCycle_of_uncrossed hi (F.mem_uncrossed_iff.1 hp), hμx]
      · have h2 : p = (true, j) := by
          by_contra h2
          exact hp' ((hunc p).2 ⟨hp, h1, h2⟩)
        subst h2
        refine ⟨.inl (Quot.mk _ (FF.new (true, w == !v', false))), (hnew _ _ _).trans ?_⟩
        rw [hnewA, hbeq, sideCycle_of_uncrossed hj (F.mem_uncrossed_iff.1 hp), hμx]
  have h1 := Set.ncard_range_of_injective hψθ.injective
  rw [hrange] at h1
  have h2 := Set.ncard_add_ncard_compl {(Sum.inl y₀ : Cycle F ⊕ Unit)}
  have h3 : Nat.card (Cycle F ⊕ Unit) = Nat.card (Cycle F) + 1 := by
    rw [Nat.card_sum, Nat.card_unique (α := Unit)]
  rw [Set.ncard_singleton] at h2
  omega

end Published.Links.Heegaard

end
