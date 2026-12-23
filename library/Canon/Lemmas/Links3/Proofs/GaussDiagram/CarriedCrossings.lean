import Canon.Lemmas.Links3.Proofs.GaussDiagram.CrossingLists
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Steps

/-!
# Crossings of a moving link that are carried from one time to another

The proof of Reidemeister's theorem compares the crossings of a moving link at two times by lists of
crossings (`Canon.CurveFamily.Carries`): some crossings of the first time correspond to crossings of
the second, with the same signs, and the whole parts of the differences of their parameters agree.
In terms of Gauss diagrams this says that the cyclic words of the first diagram are parts of the
words of the second one.

## Main results

* `Published3.Links.MovingLinkSteps.map_circle_of_carries`: carried crossings give parts of words.
* `Published3.Links.MovingLinkSteps.exists_carries`: parts of words give carried crossings.
* `Published3.Links.MovingLinkSteps.next_eq_iff`: neighbouring ends and next visits.
-/

noncomputable section

open Set GaussDiagramB

namespace Published3.Links.MovingLinkSteps

/-! ### Maps between the ends of two Gauss diagrams -/

section Ends

variable {n : ℕ} {A B : GaussDiagramB n} {v : Fin A.arrows × Bool → Fin n × ℝ}
  {w : Fin B.arrows × Bool → Fin n × ℝ} {f : Fin A.arrows × Bool → Fin B.arrows × Bool}
  {p : Fin B.arrows × Bool → Bool}

/-- The members of a filtered cyclic word. -/
theorem mem_filterCycle {α : Type*} {p : α → Bool} {c : Cycle α} {x : α} :
    x ∈ filterCycle p c ↔ x ∈ c ∧ p x = true := by
  obtain ⟨l, rfl⟩ := exists_list_eq_cycle c
  exact List.mem_filter

/-- Nothing is left out of a cyclic word when all members are kept. -/
theorem filterCycle_true {α : Type*} (c : Cycle α) : filterCycle (fun _ => true) c = c := by
  obtain ⟨l, rfl⟩ := exists_list_eq_cycle c
  exact congrArg _ (List.filter_true l)

/-- If the ends of the arrows of two Gauss diagrams lie at points of the circles whose parameters
have the same differences up to fractions, the words of the first diagram are parts of those of the
second. -/
theorem map_circle_eq_filterCycle (hv : ∀ x i, x ∈ A.circle i ↔ (v x).1 = i)
    (hv' : ∀ i, IsRound (fun x => (v x).2) (A.circle i))
    (hw : ∀ x i, x ∈ B.circle i ↔ (w x).1 = i)
    (hw' : ∀ i, IsRound (fun x => (w x).2) (B.circle i)) (hf : Function.Injective f)
    (hp : ∀ y, p y = true ↔ ∃ x, f x = y) (hcomp : ∀ x, (w (f x)).1 = (v x).1)
    (hfloor : ∀ x y, (v x).1 = (v y).1 → x ≠ y →
      ⌊(v y).2 - (v x).2⌋ = ⌊(w (f y)).2 - (w (f x)).2⌋) (i : Fin n) :
    (A.circle i).map f = filterCycle p (B.circle i) := by
  have hm (x : Fin A.arrows × Bool) : f x ∈ B.circle i ↔ x ∈ A.circle i := by
    rw [hw, hcomp, hv]
  refine IsRound.eq (θ := fun y => (w y).2) ((isRound_map_iff hf).2 ((hv' i).congr_floor ?_ ?_))
    ((hw' i).filter p) fun y => ?_
  · exact fun x hx y hy hne => hfloor x y (((hv x i).1 hx).trans ((hv y i).1 hy).symm) hne
  · exact fun x hx y hy hne => (hw' i).ne_add_int ((hm x).2 hx) ((hm y).2 hy) (hf.ne hne)
  · rw [Cycle.mem_map, mem_filterCycle, hp]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hm x).2 hx, x, rfl⟩
    · rintro ⟨hy, x, rfl⟩
      exact ⟨x, (hm x).1 hy, rfl⟩

/-- If the words of one Gauss diagram are parts of those of another, the parameters of the points at
which the ends lie can be chosen with the same differences up to fractions. -/
theorem exists_floor_eq (hv : ∀ x i, x ∈ A.circle i ↔ (v x).1 = i)
    (hv' : ∀ i, IsRound (fun x => (v x).2) (A.circle i))
    (hw' : ∀ i, IsRound (fun x => (w x).2) (B.circle i)) (hf : Function.Injective f)
    (h : ∀ i, (A.circle i).map f = filterCycle p (B.circle i)) :
    ∃ k : Fin A.arrows × Bool → ℤ, ∀ x y, (v x).1 = (v y).1 → x ≠ y →
      ⌊((v y).2 + k y) - ((v x).2 + k x)⌋ = ⌊(w (f y)).2 - (w (f x)).2⌋ := by
  choose k hk using fun i =>
    (hv' i).exists_floor_eq ((isRound_map_iff hf).1 ((h i).symm ▸ (hw' i).filter p))
  refine ⟨fun x => k (v x).1 x, fun x y hxy hne => ?_⟩
  have := hk (v x).1 x ((hv x _).2 rfl) y ((hv y _).2 hxy.symm) hne
  simpa only [← hxy] using this

end Ends

/-! ### Crossings carried from one time to another -/

section Carries

variable {F : Canon.CurveFamily} {α β : ℝ} {hα : α ∈ Icc (0 : ℝ) 1} {hβ : β ∈ Icc (0 : ℝ) 1}
  {A B : GaussDiagramB F.numComponents} {C C' : Type} {K : Type*}
  {μ : Fin F.numComponents × ℝ → K} {P : C × Bool → Fin F.numComponents × ℝ}
  {Q : C' × Bool → Fin F.numComponents × ℝ} {e : Fin A.arrows ≃ C} {e' : Fin B.arrows ≃ C'}
  {j : C → C'} {φ : C × Bool → C' × Bool}

/-- The sign of an arrow is that of the velocities at its crossing. -/
theorem sign_eq_one_iff (h : IsReading (F.link hα) A P e) (a : Fin A.arrows) :
    A.sign a = 1 ↔ 0 < F.cross α (P (e a, true)) (P (e a, false)) := by
  have := h.sign a
  rw [Canon.CurveFamily.deriv_link_shadow, Canon.CurveFamily.deriv_link_shadow] at this
  exact this

/-- The crossings of a list with the same signs give arrows with the same signs. -/
theorem sign_eq_of_carries (h : IsReading (F.link hα) A P e) (h' : IsReading (F.link hβ) B Q e')
    (hc : F.Carries μ α β P Q j φ) {a : Fin A.arrows} {b : Fin B.arrows} (hab : e' b = j (e a)) :
    A.sign a = B.sign b := by
  have : A.sign a = 1 ↔ B.sign b = 1 := by
    rw [sign_eq_one_iff h, sign_eq_one_iff h', hab]
    exact hc.sign (e a)
  rcases Int.units_eq_one_or (A.sign a) with h1 | h1 <;>
    rcases Int.units_eq_one_or (B.sign b) with h2 | h2 <;> simp_all

/-- If the crossings of a time are carried to crossings of another time, the words of the Gauss
diagram of the first time are parts of those of the second. -/
theorem map_circle_of_carries (h : IsReading (F.link hα) A P e)
    (h' : IsReading (F.link hβ) B Q e') (hc : F.Carries μ α β P Q j φ)
    {f : Fin A.arrows × Bool → Fin B.arrows × Bool} (hf : Function.Injective f)
    (hφ : ∀ x, (e' (f x).1, !(f x).2) = φ (e x.1, !x.2)) {p : Fin B.arrows × Bool → Bool}
    (hp : ∀ y, p y = true ↔ ∃ x, f x = y) (i : Fin F.numComponents) :
    (A.circle i).map f = filterCycle p (B.circle i) := by
  refine map_circle_eq_filterCycle (v := fun x => P (e x.1, !x.2)) (w := fun y => Q (e' y.1, !y.2))
    h.mem_circle h.isRound h'.mem_circle h'.isRound hf hp (fun x => ?_) (fun x y hxy hne => ?_) i
  · exact (congrArg (fun z => (Q z).1) (hφ x)).trans (hc.comp _)
  · have hne' : (e x.1, !x.2) ≠ (e y.1, !y.2) := fun hxy => hne
      (Prod.ext (e.injective (Prod.mk.inj hxy).1) (Bool.not_inj (Prod.mk.inj hxy).2))
    rw [hφ, hφ]
    exact hc.floor _ _ hxy hne'

/-- If the words of the Gauss diagram of a time are parts of those of another time, the crossings
are carried from the first time to the second. -/
theorem exists_carries (hA : IsGaussDiagramOf (F.link hα) A) (hB : IsGaussDiagramOf (F.link hβ) B)
    {f : Fin A.arrows × Bool → Fin B.arrows × Bool} (hf : Function.Injective f)
    {p : Fin B.arrows × Bool → Bool} (h : ∀ i, (A.circle i).map f = filterCycle p (B.circle i))
    {j : Fin A.arrows → Fin B.arrows} (hs : ∀ a, A.sign a = B.sign (j a)) (free : K) :
    ∃ (P : Fin A.arrows × Bool → Fin F.numComponents × ℝ)
      (Q : Fin B.arrows × Bool → Fin F.numComponents × ℝ),
      (F.link hα).IsCrossingList P ∧ (F.link hβ).IsCrossingList Q ∧
      IsReading (F.link hα) A P (Equiv.refl _) ∧ IsReading (F.link hβ) B Q (Equiv.refl _) ∧
      F.Carries (fun _ => free) α β P Q j
        fun x => ((f (x.1, !x.2)).1, !(f (x.1, !x.2)).2) := by
  obtain ⟨P, hP, rP⟩ := exists_isReading_refl hA
  obtain ⟨Q, hQ, rQ⟩ := exists_isReading_refl hB
  obtain ⟨k, hk⟩ := exists_floor_eq (v := fun x => P (x.1, !x.2)) (w := fun y => Q (y.1, !y.2))
    rP.mem_circle rP.isRound rQ.isRound hf h
  let P' (x : Fin A.arrows × Bool) : Fin F.numComponents × ℝ :=
    ((P x).1, (P x).2 + k (x.1, !x.2))
  have hPP' (x : Fin A.arrows × Bool) : Canon.SameParam (P x) (P' x) := ⟨rfl, _, rfl⟩
  have rP' : IsReading (F.link hα) A P' (Equiv.refl _) := rP.of_sameParam (e' := Equiv.refl _) hPP'
  refine ⟨P', Q, isCrossingList_of_sameParam hP hPP', hQ, rP', rQ, fun x => ?_, fun a => ?_,
    fun a => rfl, fun x y hxy hne => ?_⟩
  · have hx : (x.1, !x.2) ∈ A.circle (P x).1 := (rP.mem_circle _ _).2 (by simp)
    have hfx : f (x.1, !x.2) ∈ B.circle (P x).1 :=
      (mem_filterCycle.1 (h _ ▸ Cycle.mem_map.2 ⟨_, hx, rfl⟩)).1
    exact (rQ.mem_circle _ _).1 hfx
  · exact (sign_eq_one_iff rP' a).symm.trans ((hs a) ▸ sign_eq_one_iff rQ (j a))
  · have := hk (x.1, !x.2) (y.1, !y.2) (by simp only [Bool.not_not]; exact hxy) fun hxy => hne
      (Prod.ext (Prod.mk.inj hxy).1 (Bool.not_inj (Prod.mk.inj hxy).2))
    simp only [Bool.not_not] at this
    exact this

/-- The crossings of the second time may be renamed. -/
theorem carries_comp (hc : F.Carries μ α β P Q j φ) {D : Type} {g : D → C'} {j' : C → D}
    {φ' : C × Bool → D × Bool} (hj : ∀ c, g (j' c) = j c) (hφ : ∀ x, Prod.map g id (φ' x) = φ x) :
    F.Carries μ α β P (Q ∘ Prod.map g id) j' φ' where
  comp x := by
    rw [Function.comp_apply, hφ]
    exact hc.comp x
  sign c := by
    refine (hc.sign c).trans ?_
    rw [← hj]
    rfl
  mark c := by
    refine Eq.trans ?_ (hc.mark c)
    rw [← hj]
    rfl
  floor x y h hne := by
    rw [Function.comp_apply, Function.comp_apply, hφ, hφ]
    exact hc.floor x y h hne

/-- The end of an arrow that follows another one is the next visit of a crossing. -/
theorem next_eq_iff (h : IsReading (F.link hα) A P e) {x y : Fin A.arrows × Bool} :
    A.next x = y ↔ Canon.CurveFamily.IsNextVisit P (e x.1, !x.2) (e y.1, !y.2) := by
  have hx : x ∈ A.circle (P (e x.1, !x.2)).1 := (h.mem_circle x _).2 rfl
  have hsurj (z : C × Bool) : ∃ w : Fin A.arrows × Bool, (e w.1, !w.2) = z :=
    ⟨(e.symm z.1, !z.2), by simp⟩
  by_cases hy : y ∈ A.circle (P (e x.1, !x.2)).1
  · refine (next_eq_iff_circleGap_lt (h.isRound _) hx hy).trans ?_
    refine ⟨fun hmin => ⟨(h.mem_circle y _).1 hy, fun z hz hne => ?_⟩, fun hmin z hz hne => ?_⟩
    · obtain ⟨w, rfl⟩ := hsurj z
      exact hmin w ((h.mem_circle w _).2 hz) fun hw => hne (hw ▸ rfl)
    · exact hmin.2 _ ((h.mem_circle z _).1 hz) fun hw => hne
        (Prod.ext (e.injective (Prod.mk.inj hw).1) (Bool.not_inj (Prod.mk.inj hw).2))
  · exact ⟨fun hxy => absurd (hxy ▸ A.next_mem_circle hx) hy,
      fun hmin => absurd ((h.mem_circle y _).2 hmin.1) hy⟩

/-- The next visit does not depend on the names of the crossings. -/
theorem isNextVisit_comp {D : Type} {g : D → C'} (hg : Function.Injective g) {x y : D × Bool}
    (h : Canon.CurveFamily.IsNextVisit Q (Prod.map g id x) (Prod.map g id y)) :
    Canon.CurveFamily.IsNextVisit (Q ∘ Prod.map g id) x y :=
  ⟨h.1, fun _ hz hne => h.2 _ hz ((hg.prodMap Function.injective_id).ne hne)⟩

/-- The next visit does not depend on the choice of the parameters. -/
theorem isNextVisit_of_sameParam {n : ℕ} {P P' : C → Fin n × ℝ}
    (hP : ∀ x, Canon.SameParam (P x) (P' x)) {x y : C} (h : Canon.CurveFamily.IsNextVisit P x y) :
    Canon.CurveFamily.IsNextVisit P' x y := by
  choose h1 k hk using hP
  refine ⟨(h1 y).symm.trans (h.1.trans (h1 x)), fun z hz hne => ?_⟩
  rw [hk x, hk y, hk z, Canon.circleGap_add_int_left, Canon.circleGap_add_int_left,
    Canon.circleGap_add_int_right, Canon.circleGap_add_int_right]
  exact h.2 z ((h1 z).trans (hz.trans (h1 x).symm)) hne

/-- If neighbouring visits change places in pairs, the parameters can be chosen so that in each pair
a given one of the two visits has the smaller parameter. -/
theorem exists_ordered {P Q : C × Bool → Fin F.numComponents × ℝ} {free : K}
    (hP : (F.link hα).IsCrossingList P) (hQ : (F.link hβ).IsCrossingList Q)
    {φ : Equiv.Perm (C × Bool)} (hφ : ∀ x, φ (φ x) = x)
    (hc : F.Carries (fun _ => free) α β P Q id φ) (first : C × Bool → Prop)
    (h1 : ∀ x, first x → φ x ≠ x ∧ ¬ first (φ x) ∧ Canon.CurveFamily.IsNextVisit P x (φ x))
    (h2 : ∀ x, φ x ≠ x → first x ∨ first (φ x)) :
    ∃ P' Q' : C × Bool → Fin F.numComponents × ℝ, (F.link hα).IsCrossingList P' ∧
      (F.link hβ).IsCrossingList Q' ∧ F.Carries (fun _ => free) α β P' Q' id φ ∧
      (∀ x, Canon.SameParam (P x) (P' x)) ∧ (∀ x, (Q' x).1 = (P' x).1) ∧
      ∀ x, φ x ≠ x → ((P' x).2 < (P' (φ x)).2 ↔ first x) := by
  classical
  choose k hk using fun x => Canon.exists_add_circleGap (P (φ x)).2 (P x).2
  let m (x : C × Bool) : ℤ := if first (φ x) then k x else 0
  let P' (x : C × Bool) : Fin F.numComponents × ℝ := ((P x).1, (P x).2 + m x)
  let Q' (x : C × Bool) : Fin F.numComponents × ℝ := ((Q x).1, (Q x).2 + m (φ x))
  have hPP' (x : C × Bool) : Canon.SameParam (P x) (P' x) := ⟨rfl, _, rfl⟩
  have hQQ' (x : C × Bool) : Canon.SameParam (Q x) (Q' x) := ⟨rfl, _, rfl⟩
  have hlt (x : C × Bool) (hx : first x) : (P' x).2 < (P' (φ x)).2 := by
    have := hk (φ x)
    rw [hφ] at this
    simp only [P', m, hφ, if_neg (h1 x hx).2.1, if_pos hx, ← this]
    simpa using Canon.circleGap_pos _ _
  refine ⟨P', Q', isCrossingList_of_sameParam hP hPP', isCrossingList_of_sameParam hQ hQQ',
    ⟨fun x => hc.comp x, fun c => ?_, fun _ => rfl, fun x y hxy hne => ?_⟩, hPP', fun x => ?_,
    fun x hx => ⟨fun h => ?_, hlt x⟩⟩
  · have hcross (τ : ℝ) {p p' q q' : Fin F.numComponents × ℝ} (hp : Canon.SameParam p p')
        (hq : Canon.SameParam q q') : F.cross τ p' q' = F.cross τ p q :=
      congrArg₂ Canon.Link.planeCross (Canon.CurveFamily.partialParam_eq_of_sameParam hp τ)
        (Canon.CurveFamily.partialParam_eq_of_sameParam hq τ)
    rw [hcross α (hPP' _) (hPP' _), hcross β (hQQ' _) (hQQ' _)]
    exact hc.sign c
  · have hsub (a b : ℝ) (k l : ℤ) : ⌊a + k - (b + l)⌋ = ⌊a - b⌋ + (k - l) := by
      rw [← Int.floor_add_intCast]
      congr 1
      push_cast
      ring
    simp only [P', Q', hφ, hsub, hc.floor x y hxy hne]
  · change (Q x).1 = (P x).1
    by_cases hx : φ x = x
    · have := hc.comp x
      rwa [hx] at this
    · have := hc.comp (φ x)
      rw [hφ] at this
      refine this.trans ?_
      rcases h2 x hx with h | h
      · exact (h1 x h).2.2.1
      · exact (hφ x ▸ (h1 _ h).2.2.1).symm
  · refine (h2 x hx).resolve_right fun h' => ?_
    have := hlt _ h'
    rw [hφ] at this
    exact lt_asymm h this

end Carries

end Published3.Links.MovingLinkSteps

end
