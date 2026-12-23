/-
Stacked codes are codes of products of tangles.
-/
import Canon.Khovanov.ArcAlgebra.Stack
import Canon.Lemmas.Tangle.ClosureCodeCups
import Canon.Lemmas.Tangle.ProductRuns

/-!
# Stacked codes of products

If two codes are read off the plane diagrams of the factors of a product of tangles, their
directions agree on the middle line and the stacked code is read off the plane diagram of the
product.  The joins of middle end points are followed one by one: the arcs of the partly joined
code are the runs of the product that avoid the crossings and the points not yet joined, and the
loops count the closed components that avoid them.

## Main statements

* `TangleB.runs_foldl_joinStep`: the arcs and loops after joining.
* `TangleB.PD.presents_stack`: the stacked code presents the product.
-/

open Set TemperleyLiebB

namespace TangleB

variable {k l : ℕ}

section Joins

variable {W : Type*} [DecidableEq W]

/-- Joining pairs of darts that sit at common points outside the crossings: if before the joins
the arcs are runs of the tangle avoiding the crossings and the common points, and the loops count
the closed components avoiding these, then after the joins the arcs are runs avoiding the
crossings, and the loops count the closed components without crossings. -/
theorem runs_foldl_joinStep (T : TangleB k l) (pt : W → ℝ × ℝ × ℝ) (out : W → Bool)
    (L : List (W × W)) : ∀ (σ : W → W) (n : ℕ) (D : Set W),
    IsPairing σ D → Joinable D L →
    (∀ y ∈ L, pt y.1 = pt y.2 ∧ out y.2 = !out y.1) →
    (∀ y ∈ L, proj (pt y.1) ∉ T.crossings) →
    (L.Pairwise fun y y' => proj (pt y.1) ≠ proj (pt y'.1)) →
    (∀ w, σ w ≠ w → out (σ w) = !out w) →
    (∀ w, σ w ≠ w → proj (pt w) ∈ T.crossings ∨ w ∈ pairPoints L ∨ ∃ e, pt w = T.endPoint e) →
    (∀ w, σ w ≠ w → out w = true →
      T.Runs (T.crossings ∪ (fun w => proj (pt w)) '' pairPoints L) (pt w) (pt (σ w))) →
    n = Nat.card {j : Fin l //
      ∀ t, proj (T.circle j t) ∉ T.crossings ∪ (fun w => proj (pt w)) '' pairPoints L} →
    (∀ w, (L.foldl joinStep (σ, n)).1 w ≠ w → out w = true →
      T.Runs T.crossings (pt w) (pt ((L.foldl joinStep (σ, n)).1 w))) ∧
    (L.foldl joinStep (σ, n)).2 =
      Nat.card {j : Fin l // ∀ t, proj (T.circle j t) ∉ T.crossings} := by
  induction L with
  | nil =>
    intro σ n D _ _ _ _ _ _ _ hrun hn
    have e : T.crossings ∪ (fun w => proj (pt w)) '' pairPoints ([] : List (W × W)) =
        T.crossings := by
      simp [pairPoints]
    simp only [e] at hrun hn
    exact ⟨hrun, hn⟩
  | cons y L ih =>
    intro σ n D hσ hjoin hy hcr hsep hanti hkind hrun hn
    obtain ⟨hinv, hfix⟩ := hσ
    obtain ⟨hyD, hyD', hne, hjoin'⟩ := hjoin
    rw [List.pairwise_cons] at hsep
    obtain ⟨hpt, hout⟩ := hy y List.mem_cons_self
    have hy₁ : σ y.1 ≠ y.1 := fun e => hyD ((hfix _).1 e)
    have hy₂ : σ y.2 ≠ y.2 := fun e => hyD' ((hfix _).1 e)
    set Mid : List (W × W) → Set (ℝ × ℝ) := fun L => (fun w => proj (pt w)) '' pairPoints L
      with hMid
    have hMidcons : Mid (y :: L) = insert (proj (pt y.1)) (Mid L) := by
      ext c
      constructor
      · rintro ⟨w, ⟨z, hz, hwz⟩, rfl⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · rcases hwz with rfl | rfl
          · exact mem_insert _ _
          · exact Or.inl (congrArg proj hpt.symm)
        · exact Or.inr ⟨w, ⟨z, hz, hwz⟩, rfl⟩
      · rintro (rfl | ⟨w, ⟨z, hz, hwz⟩, rfl⟩)
        · exact ⟨y.1, ⟨y, List.mem_cons_self, Or.inl rfl⟩, rfl⟩
        · exact ⟨w, ⟨z, List.mem_cons_of_mem _ hz, hwz⟩, rfl⟩
    have hsub : T.crossings ∪ Mid L ⊆ T.crossings ∪ Mid (y :: L) := by
      rw [hMidcons]
      exact union_subset_union_right _ (subset_insert _ _)
    have hq : proj (pt y.1) ∉ T.crossings ∪ Mid L := by
      rintro (h | ⟨w, ⟨z, hz, hwz⟩, hw⟩)
      · exact hcr y List.mem_cons_self h
      · refine hsep.1 z hz (Eq.trans hw.symm ?_)
        rcases hwz with rfl | rfl
        · rfl
        · exact congrArg proj (hy z (List.mem_cons_of_mem _ hz)).1.symm
    -- the dart that leaves the common point and the one that arrives there
    obtain ⟨yi, yo, hoi, hoo, hpi, hpo, hyy⟩ : ∃ yi yo, out yi = false ∧ out yo = true ∧
        pt yi = pt y.1 ∧ pt yo = pt y.1 ∧ (yi = y.1 ∧ yo = y.2 ∨ yi = y.2 ∧ yo = y.1) := by
      cases h : out y.1
      · exact ⟨y.1, y.2, h, by rw [hout, h]; rfl, rfl, hpt.symm, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨y.2, y.1, by rw [hout, h]; rfl, h, hpt.symm, rfl, Or.inr ⟨rfl, rfl⟩⟩
    have hyi : σ yi ≠ yi := by rcases hyy with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
    have hyo : σ yo ≠ yo := by rcases hyy with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
    have hstart : σ (σ yi) ≠ σ yi := by rw [hinv]; exact fun e => hyi e.symm
    have hstartout : out (σ yi) = true := by rw [hanti _ hyi, hoi]; rfl
    have hin : T.Runs (T.crossings ∪ Mid (y :: L)) (pt (σ yi)) (pt y.1) := by
      have h := hrun _ hstart hstartout
      rwa [hinv, hpi] at h
    have hout' : T.Runs (T.crossings ∪ Mid (y :: L)) (pt y.1) (pt (σ yo)) :=
      hpo ▸ hrun _ hyo hoo
    have hpair' : IsPairing (splice σ y.1 y.2) (insert y.1 (insert y.2 D)) :=
      isPairing_splice ⟨hinv, hfix⟩ hyD hyD' hne
    have hold : ∀ {w}, splice σ y.1 y.2 w ≠ w → σ w ≠ w ∧ w ≠ y.1 ∧ w ≠ y.2 := by
      intro w hw
      have h := mt (hpair'.2 w).2 hw
      simp only [mem_insert_iff, not_or] at h
      exact ⟨fun e => h.2.2 ((hfix w).1 e), h.1, h.2.1⟩
    rw [List.foldl_cons]
    refine ih _ _ _ hpair' hjoin' (fun z hz => hy z (List.mem_cons_of_mem _ hz))
      (fun z hz => hcr z (List.mem_cons_of_mem _ hz)) hsep.2
      (fun w hw => splice_anti hanti hy₁ hy₂ hout w hw) ?_ ?_ ?_
    · intro w hw
      obtain ⟨h, h1, h2⟩ := hold hw
      rcases hkind w h with hk | hk | hk
      · exact Or.inl hk
      · rw [mem_pairPoints_cons] at hk
        exact Or.inr (Or.inl ((hk.resolve_left h1).resolve_left h2))
      · exact Or.inr (Or.inr hk)
    · intro w hw how
      obtain ⟨h, h1, h2⟩ := hold hw
      have hσo : σ w ≠ yo := fun e => by
        have := hanti w h
        rw [e, hoo, how] at this
        exact Bool.noConfusion this
      show T.Runs (T.crossings ∪ Mid L) (pt w) (pt (splice σ y.1 y.2 w))
      by_cases hwi : σ w = yi
      · have hs : splice σ y.1 y.2 w = σ yo := by
          rcases hyy with ⟨e, e'⟩ | ⟨e, e'⟩ <;> subst e e' <;> simp [splice, h1, h2, hwi, hne.symm]
        rw [hs]
        have hw' : T.Runs (T.crossings ∪ Mid (y :: L)) (pt w) (pt y.1) := by
          have hr := hrun w h how
          rwa [hwi, hpi] at hr
        exact hw'.trans hout' hsub hq
      · have hs : splice σ y.1 y.2 w = σ w := by
          rcases hyy with ⟨e, e'⟩ | ⟨e, e'⟩ <;> subst e e'
          · exact splice_of_ne h1 h2 hwi hσo
          · exact splice_of_ne h1 h2 hσo hwi
        rw [hs]
        exact (hrun w h how).mono hsub
    · -- the loops
      show (if σ y.1 = y.2 then n + 1 else n) =
        Nat.card {j : Fin l | ∀ t, proj (T.circle j t) ∉ T.crossings ∪ Mid L}
      have hback : ∀ j t, proj (T.circle j t) = proj (pt y.1) → T.circle j t = pt y.1 := by
        intro j t h
        by_contra hne'
        exact hcr y List.mem_cons_self ⟨_, hin.right_mem_carrier, _,
          Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩), fun e => hne' e.symm, rfl, h⟩
      have hfree : ∀ j, (∀ t, proj (T.circle j t) ∉ T.crossings ∪ Mid L) →
          ¬(∀ t, proj (T.circle j t) ∉ T.crossings ∪ Mid (y :: L)) →
            ∃ t, T.circle j t = pt y.1 := by
        intro j hj hj'
        push Not at hj'
        obtain ⟨t, ht⟩ := hj'
        rw [hMidcons] at ht
        rcases ht with ht | ht | ht
        · exact absurd (Or.inl ht) (hj t)
        · exact ⟨t, hback j t ht⟩
        · exact absurd (Or.inr ht) (hj t)
      rw [Nat.card_coe_set_eq]
      have hn' : n = {j : Fin l | ∀ t, proj (T.circle j t) ∉ T.crossings ∪ Mid (y :: L)}.ncard :=
        hn.trans (Nat.card_coe_set_eq _)
      by_cases hclose : σ y.1 = y.2
      · rw [if_pos hclose]
        have hσyi : σ yi = yo := by
          rcases hyy with ⟨e, e'⟩ | ⟨e, e'⟩ <;> subst e e'
          · exact hclose
          · rw [← hclose, hinv]
        rw [hσyi, hpo] at hin
        obtain ⟨j, ⟨t₀, ht₀⟩, hj⟩ := hin.exists_circle
        have hjnew : ∀ t, proj (T.circle j t) ∉ T.crossings ∪ Mid L := fun t ht => by
          have e := hj t (hsub ht)
          rw [e] at ht
          exact hq ht
        have hjold : j ∉ {j : Fin l | ∀ t, proj (T.circle j t) ∉ T.crossings ∪ Mid (y :: L)} :=
          fun h => h t₀ (by rw [ht₀, hMidcons]; exact Or.inr (mem_insert _ _))
        rw [hn', ← ncard_insert_of_notMem hjold]
        congr 1
        ext j'
        refine ⟨?_, fun h => or_iff_not_imp_right.2 fun h' => ?_⟩
        · rintro (rfl | h)
          · exact hjnew
          · exact fun t ht => h t (hsub ht)
        · obtain ⟨t, ht⟩ := hfree j' h h'
          exact (T.circle_eq_imp (ht.trans ht₀.symm)).1
      · rw [if_neg hclose, hn']
        congr 1
        ext j
        refine ⟨fun h t ht => h t (hsub ht), fun h => ?_⟩
        by_contra h'
        obtain ⟨t, ht⟩ := hfree j h h'
        obtain ⟨t', ht'⟩ := hin.exists_circle_eq_left ht
        have hne' : σ yi ≠ y.1 ∧ σ yi ≠ y.2 := by
          rcases hyy with ⟨e, -⟩ | ⟨e, -⟩ <;> subst e
          · exact ⟨hy₁, hclose⟩
          · exact ⟨fun e => hclose (by rw [← e, hinv]), hy₂⟩
        rcases hkind _ hstart with hk | hk | ⟨e, hk⟩
        · exact h t' (Or.inl (ht' ▸ hk))
        · rw [mem_pairPoints_cons] at hk
          exact h t' (Or.inr ⟨σ yi, (hk.resolve_left hne'.1).resolve_left hne'.2, by rw [ht']⟩)
        · exact T.arc_ne_circle e.1 j (if e.2 then 1 else 0) (by cases e.2 <;> simp) t'
            (hk ▸ ht').symm

end Joins

namespace PD

variable {a b c k₁ l₁ k₂ l₂ : ℕ} {T : TangleB k l} {T₁ : TangleB k₁ l₁} {T₂ : TangleB k₂ l₂}

/-- A dart along which the tangle runs out starts a run to the dart at the other end of its arc. -/
theorem IsMarking.runs {P : PD a b} {o : P.Orientation} {comp : P.Dart → Fin k ⊕ Fin l}
    {par : P.Dart → ℝ} (hm : P.IsMarking o T comp par) {d : P.Dart} (hd : o.out d = true) :
    T.Runs T.crossings (T.curve (comp d) (par d)) (T.curve (comp (P.edge d)) (par (P.edge d))) := by
  obtain ⟨-, hpar, -, -, -, -, -, -, -, -, -, -, hnext, -⟩ := hm
  obtain ⟨δ, hδ, hc, hsame, hno⟩ := hnext d hd
  have hd' := hpar d
  have he' := hpar (P.edge d)
  refine ⟨comp d, par d, ?_, δ, hδ, ?_, rfl, ?_, hno⟩
  · rcases comp d with i | j
    · exact hd'
    · exact mem_univ _
  · rcases hx : comp d with i | j
    · rw [hx] at hsame
      have e : par (P.edge d) = par d + δ := hsame
      exact e ▸ he'
    · exact mem_univ _
  · rw [hc, T.curve_eq_of_sameParam hsame]

/-- Codes read off the factors of a product have opposite directions at the middle end points,
and these sit at common points. -/
theorem middle_eq_of_isProduct (h : IsProduct T₂ T₁ T) {D₂ : PD b c} {D₁ : PD a b}
    {o₂ : D₂.Orientation} {o₁ : D₁.Orientation} {comp₂ : D₂.Dart → Fin k₂ ⊕ Fin l₂}
    {par₂ : D₂.Dart → ℝ} {comp₁ : D₁.Dart → Fin k₁ ⊕ Fin l₁} {par₁ : D₁.Dart → ℝ}
    (hm₂ : D₂.IsMarking o₂ T₂ comp₂ par₂) (hm₁ : D₁.IsMarking o₁ T₁ comp₁ par₁) (j : Fin b) :
    T₁.curve (comp₁ (Sum.inr (Sum.inr j))) (par₁ (Sum.inr (Sum.inr j))) =
      T₂.curve (comp₂ (Sum.inr (Sum.inl j))) (par₂ (Sum.inr (Sum.inl j))) + (0, 0, T₁.height) ∧
    o₂.out (Sum.inr (Sum.inl j)) = !o₁.out (Sum.inr (Sum.inr j)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, htop, hmono₁, hsur₁, -, -⟩ := hm₁
  obtain ⟨-, -, -, -, -, -, hbot, hmono₂, hsur₂, -, -, -, -, -⟩ := hm₂
  set p₁ := fun j : Fin b => T₁.curve (comp₁ (Sum.inr (Sum.inr j))) (par₁ (Sum.inr (Sum.inr j)))
  set p₂ := fun j : Fin b => T₂.curve (comp₂ (Sum.inr (Sum.inl j))) (par₂ (Sum.inr (Sum.inl j)))
  have hpe₁ : ∀ j, ∃ e, T₁.endPoint e = p₁ j ∧ p₁ j = ((p₁ j).1, 0, T₁.height) ∧
      o₁.out (Sum.inr (Sum.inr j)) = !e.2 := by
    intro j
    obtain ⟨e, hc, hp, ho, hz⟩ := htop j
    have he : p₁ j = T₁.endPoint e := by
      show T₁.curve _ _ = _
      rw [hc, hp]
      rfl
    refine ⟨e, he.symm, Prod.ext rfl (Prod.ext ?_ (he ▸ hz)), ho⟩
    rw [he]
    exact (T₁.endPoint_mem_endLines e).2.2.1
  have hpe₂ : ∀ j, ∃ e, T₂.endPoint e = p₂ j ∧ p₂ j = ((p₂ j).1, 0, 0) ∧
      o₂.out (Sum.inr (Sum.inl j)) = !e.2 := by
    intro j
    obtain ⟨e, hc, hp, ho, hz⟩ := hbot j
    have he : p₂ j = T₂.endPoint e := by
      show T₂.curve _ _ = _
      rw [hc, hp]
      rfl
    refine ⟨e, he.symm, Prod.ext rfl (Prod.ext ?_ (he ▸ hz)), ho⟩
    rw [he]
    exact (T₂.endPoint_mem_endLines e).2.2.1
  have hflip : ∀ (x : ℝ) (s : Bool), (∃ i, T₁.endPoint (i, s) = (x, 0, T₁.height)) ↔
      ∃ i, T₂.endPoint (i, !s) = (x, 0, 0) := by
    intro x s
    cases s
    · exact h.exists_arc_zero_iff x
    · exact h.exists_arc_one_iff x
  have hrange : range (fun j => (p₁ j).1) = range (fun j => (p₂ j).1) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨e, he, hp, -⟩ := hpe₁ j
      obtain ⟨i, hi⟩ := (hflip (p₁ j).1 e.2).1 ⟨e.1, he.trans hp⟩
      obtain ⟨j', hj'⟩ := hsur₂ (i, !e.2) (by rw [hi])
      exact ⟨j', by show (p₂ j').1 = _; rw [show p₂ j' = _ from hj', hi]⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨e, he, hp, -⟩ := hpe₂ j
      obtain ⟨i, hi⟩ := (hflip (p₂ j).1 (!e.2)).2 ⟨e.1, by rw [Bool.not_not]; exact he.trans hp⟩
      obtain ⟨j', hj'⟩ := hsur₁ (i, !e.2) (by rw [hi])
      exact ⟨j', by show (p₁ j').1 = _; rw [show p₁ j' = _ from hj', hi]⟩
  have hx : (p₁ j).1 = (p₂ j).1 := congrFun ((StrictMono.range_inj hmono₁ hmono₂).1 hrange) j
  obtain ⟨e₁, he₁, hp₁, ho₁⟩ := hpe₁ j
  obtain ⟨e₂, he₂, hp₂, ho₂⟩ := hpe₂ j
  refine ⟨?_, ?_⟩
  · show p₁ j = p₂ j + _
    rw [hp₁, hp₂, hx]
    simp
  · obtain ⟨i, hi⟩ := (hflip (p₁ j).1 e₁.2).1 ⟨e₁.1, he₁.trans hp₁⟩
    have e : T₂.endPoint (i, !e₁.2) = T₂.endPoint e₂ := by rw [hi, hx, ← hp₂, he₂]
    have hb : e₂.2 = !e₁.2 := (congrArg Prod.snd (T₂.endPoint_injective e)).symm
    rw [ho₁, ho₂, hb]

/-- The projections of the four darts at a crossing of a code are one point, a crossing. -/
theorem IsMarking.proj_mem_crossings {P : PD a b} {o : P.Orientation}
    {comp : P.Dart → Fin k ⊕ Fin l} {par : P.Dart → ℝ} (hm : P.IsMarking o T comp par)
    (x : P.Crossing × ZMod 4) :
    proj (T.curve (comp (Sum.inl x)) (par (Sum.inl x))) ∈ T.crossings := by
  obtain ⟨hopp, -, hpair, -, -, hbij, -, -, -, -, -, -, -, -⟩ := hm
  have h₀ : proj (T.curve (comp (Sum.inl (x.1, 0))) (par (Sum.inl (x.1, 0)))) ∈ T.crossings :=
    hbij.mapsTo (mem_univ x.1)
  have hstep : ∀ i : ZMod 4, T.curve (comp (Sum.inl (x.1, i + 2))) (par (Sum.inl (x.1, i + 2))) =
      T.curve (comp (Sum.inl (x.1, i))) (par (Sum.inl (x.1, i))) := fun i => by
    rw [show ((x.1, i + 2) : P.Crossing × ZMod 4) = P.opp (x.1, i) from rfl, (hopp (x.1, i)).1,
      (hopp (x.1, i)).2]
  obtain ⟨c, i⟩ := x
  rcases RawPD.zmod_four_cases i with rfl | rfl | rfl | rfl
  · exact h₀
  · rw [← (hpair c).2]
    exact h₀
  · rw [show ((c, 2) : P.Crossing × ZMod 4) = (c, 0 + 2) from rfl, hstep 0]
    exact h₀
  · rw [show ((c, 3) : P.Crossing × ZMod 4) = (c, 1 + 2) from rfl, hstep 1, ← (hpair c).2]
    exact h₀

/-- **Stacked codes present products.**  If `D₂` and `D₁` are the codes of the plane diagrams of
the upper and of the lower factor of a product, their orientations agree in the middle and the
stacked code is the code of the plane diagram of the product. -/
theorem presents_stack (h : IsProduct T₂ T₁ T) {D₂ : PD b c} {D₁ : PD a b}
    {o₂ : D₂.Orientation} {o₁ : D₁.Orientation} (h₂ : D₂.Presents o₂ T₂)
    (h₁ : D₁.Presents o₁ T₁) :
    ∃ hmid : ∀ j, o₂.out (Sum.inr (Sum.inl j)) = !o₁.out (Sum.inr (Sum.inr j)),
      (D₂.stack D₁).Presents (o₂.stack o₁ hmid) T := by
  obtain ⟨hg₂, comp₂, par₂, hm₂⟩ := h₂
  obtain ⟨hg₁, comp₁, par₁, hm₁⟩ := h₁
  have hmid := fun j => (middle_eq_of_isProduct h hm₂ hm₁ j).2
  refine ⟨hmid, h.hasGenericProjection hg₂ hg₁, ?_⟩
  have hrun₁ := fun d (hd : o₁.out d = true) => h.runs_lower (hm₁.runs hd)
  have hrun₂ := fun d (hd : o₂.out d = true) => h.runs_upper (hm₂.runs hd)
  have hcross₁ := hm₁.proj_mem_crossings
  have hcross₂ := hm₂.proj_mem_crossings
  have hmidpt := fun j => (middle_eq_of_isProduct h hm₂ hm₁ j).1
  obtain ⟨hopp₁, hpar₁, hpair₁, hover₁, hdet₁, hbij₁, hbot₁, hbotm₁, hbots₁, htop₁, htopm₁,
    htops₁, -, hloops₁⟩ := hm₁
  obtain ⟨hopp₂, hpar₂, hpair₂, hover₂, hdet₂, hbij₂, hbot₂, hbotm₂, hbots₂, htop₂, htopm₂,
    htops₂, -, hloops₂⟩ := hm₂
  set v : ℝ × ℝ × ℝ := (0, 0, T₁.height) with hv
  set pt₁ := fun d : D₁.Dart => T₁.curve (comp₁ d) (par₁ d) with hpt₁
  set pt₂ := fun d : D₂.Dart => T₂.curve (comp₂ d) (par₂ d) with hpt₂
  set pt : D₁.Dart ⊕ D₂.Dart → ℝ × ℝ × ℝ := Sum.elim pt₁ fun d => pt₂ d + v with hpt
  set out := Sum.elim o₁.out o₂.out with hout
  have hdom₁ : ∀ d, par₁ d ∈ familyDomain (comp₁ d) := fun d => by
    rcases comp₁ d with i | j
    · exact hpar₁ d
    · exact mem_univ _
  have hdom₂ : ∀ d, par₂ d ∈ familyDomain (comp₂ d) := fun d => by
    rcases comp₂ d with i | j
    · exact hpar₂ d
    · exact mem_univ _
  set dir : D₁.Dart ⊕ D₂.Dart → ℝ × ℝ × ℝ := Sum.elim
    (fun d => deriv (T₁.curve (comp₁ d)) (par₁ d))
    fun d => deriv (T₂.curve (comp₂ d)) (par₂ d) with hdir
  have hmem : ∀ w, (pt w, dir w) ∈ T.orientedCarrier := by
    rintro (d | d)
    · have := h.orientedCarrier_lower _ (T₁.curve_mem_orientedCarrier (hdom₁ d))
      rwa [add_zero] at this
    · exact h.orientedCarrier_upper _ (T₂.curve_mem_orientedCarrier (hdom₂ d))
  have hcar : ∀ w, pt w ∈ T.carrier := fun w => T.mem_carrier_iff_exists.2 ⟨_, hmem w⟩
  -- the places of the darts in the product
  have hloc : ∀ p : T.carrier, ∃ (x : Fin k ⊕ Fin l) (t : ℝ),
      t ∈ Icc (0 : ℝ) 1 ∧ T.curve x t = p := by
    rintro ⟨p, hp | hp⟩
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact ⟨Sum.inl i, t, ht, rfl⟩
    · obtain ⟨j, hp⟩ := mem_iUnion.1 hp
      obtain ⟨t, ht, rfl⟩ : p ∈ T.circle j '' Icc 0 1 := T.range_circle_eq_image j ▸ hp
      exact ⟨Sum.inr j, t, ht, rfl⟩
  choose X P hP hXP using hloc
  let comp : (D₂.stack D₁).Dart → Fin k ⊕ Fin l := fun d =>
    X ⟨pt (stackIncl D₂ D₁ d), hcar _⟩
  let par : (D₂.stack D₁).Dart → ℝ := fun d => P ⟨pt (stackIncl D₂ D₁ d), hcar _⟩
  have hcurve : ∀ d, T.curve (comp d) (par d) = pt (stackIncl D₂ D₁ d) := fun d => hXP _
  have hdom : ∀ d, par d ∈ familyDomain (comp d) := fun d => by
    rcases comp d with i | j
    · exact hP _
    · exact mem_univ _
  have hsame : ∀ d d', pt (stackIncl D₂ D₁ d) = pt (stackIncl D₂ D₁ d') →
      comp d = comp d' ∧ par d = par d' := fun d d' e =>
    ⟨congrArg X (Subtype.ext e), congrArg P (Subtype.ext e)⟩
  have hderiv : ∀ d, ∃ r : ℝ, 0 < r ∧
      deriv (T.curve (comp d)) (par d) = r • dir (stackIncl D₂ D₁ d) := fun d => by
    have h1 := T.curve_mem_orientedCarrier (hdom d)
    rw [hcurve] at h1
    exact T.exists_pos_smul_eq_of_mem_orientedCarrier (hmem _) h1
  -- the end points
  have hend : ∀ d (i : Fin k) (s : Bool), T.endPoint (i, s) = pt (stackIncl D₂ D₁ d) →
      comp d = Sum.inl i ∧ par d = if s then 1 else 0 := by
    intro d i s e
    have hs : (if s then (1 : ℝ) else 0) ∈ familyDomain (Sum.inl i : Fin k ⊕ Fin l) := by
      cases s <;> simp [familyDomain]
    obtain ⟨hx, hp⟩ := T.curve_eq_imp (hdom d) hs ((hcurve d).trans e.symm)
    refine ⟨hx, ?_⟩
    rw [hx] at hp
    exact hp
  have hbotpt : ∀ i : Fin a, ∃ e : Fin k × Bool,
      T.endPoint e = pt₁ (Sum.inr (Sum.inl i)) ∧ (T.endPoint e).2.2 = 0 ∧
        o₁.out (Sum.inr (Sum.inl i)) = !e.2 := by
    intro i
    obtain ⟨e, hc, hp, ho, hz⟩ := hbot₁ i
    have he : pt₁ (Sum.inr (Sum.inl i)) = T₁.endPoint e := by
      show T₁.curve _ _ = _
      rw [hc, hp]
      rfl
    have heq : T₁.endPoint e = ((T₁.endPoint e).1, 0, 0) :=
      Prod.ext rfl (Prod.ext (T₁.endPoint_mem_endLines e).2.2.1 hz)
    obtain ⟨i', hi'⟩ := (h.exists_arc_bot_iff (T₁.endPoint e).1 (t₀ := if e.2 then 1 else 0)
      (by cases e.2 <;> simp)).2 ⟨e.1, heq⟩
    have hi'' : T.endPoint (i', e.2) = T₁.endPoint e := hi'.trans heq.symm
    exact ⟨(i', e.2), hi''.trans he.symm, by rw [hi'']; exact hz, ho⟩
  have htoppt : ∀ i : Fin c, ∃ e : Fin k × Bool,
      T.endPoint e = pt₂ (Sum.inr (Sum.inr i)) + v ∧ (T.endPoint e).2.2 = T.height ∧
        o₂.out (Sum.inr (Sum.inr i)) = !e.2 := by
    intro i
    obtain ⟨e, hc, hp, ho, hz⟩ := htop₂ i
    have he : pt₂ (Sum.inr (Sum.inr i)) = T₂.endPoint e := by
      show T₂.curve _ _ = _
      rw [hc, hp]
      rfl
    have heq : T₂.endPoint e = ((T₂.endPoint e).1, 0, T₂.height) :=
      Prod.ext rfl (Prod.ext (T₂.endPoint_mem_endLines e).2.2.1 hz)
    obtain ⟨i', hi'⟩ := (h.exists_arc_top_iff (T₂.endPoint e).1 (t₀ := if e.2 then 1 else 0)
      (by cases e.2 <;> simp)).2 ⟨e.1, heq⟩
    refine ⟨(i', e.2), ?_, by rw [show T.endPoint (i', e.2) = _ from hi'], ho⟩
    rw [show T.endPoint (i', e.2) = _ from hi', he, heq, h.height_eq]
    simp [hv]
  -- the joins
  set L := (List.finRange b).map fun j =>
    ((Sum.inl (Sum.inr (Sum.inr j)), Sum.inr (Sum.inr (Sum.inl j))) :
      (D₁.Dart ⊕ D₂.Dart) × (D₁.Dart ⊕ D₂.Dart)) with hL
  have hL' : pairPoints L = middlePoints D₂ D₁ := pairPoints_middle D₂ D₁
  have hline : ∀ j, (pt₁ (Sum.inr (Sum.inr j))).2.2 = T₁.height := fun j => by
    obtain ⟨e, hc, hp, -, hz⟩ := htop₁ j
    show (T₁.curve _ _).2.2 = _
    rw [hc, hp]
    exact hz
  have hMid : (fun w => proj (pt w)) '' pairPoints L =
      range fun j => proj (pt₁ (Sum.inr (Sum.inr j))) := by
    rw [hL']
    ext x
    constructor
    · rintro ⟨w, ⟨j, rfl | rfl⟩, rfl⟩
      · exact ⟨j, rfl⟩
      · exact ⟨j, congrArg proj (hmidpt j)⟩
    · rintro ⟨j, rfl⟩
      exact ⟨Sum.inl (Sum.inr (Sum.inr j)), ⟨j, Or.inl rfl⟩, rfl⟩
  have hMidsub : T.crossings ∪ (fun w => proj (pt w)) '' pairPoints L ⊆
      T.crossings ∪ {x | x.2 = T₁.height} := by
    rw [hMid]
    exact union_subset_union_right _ (range_subset_iff.2 hline)
  have hy : ∀ y ∈ L, pt y.1 = pt y.2 ∧ out y.2 = !out y.1 := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    exact ⟨hmidpt j, hmid j⟩
  have hcr : ∀ y ∈ L, proj (pt y.1) ∉ T.crossings := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    show proj (pt₁ (Sum.inr (Sum.inr j))) ∉ T.crossings
    rw [h.crossings_eq]
    rintro (hc | ⟨z, hz, hze⟩)
    · obtain ⟨e, hce, hpe, -, -⟩ := htop₁ j
      refine T₁.proj_endPoint_notMem_crossings e ?_
      rwa [show T₁.endPoint e = pt₁ (Sum.inr (Sum.inr j)) by
        show _ = T₁.curve _ _
        rw [hce, hpe]
        rfl]
    · obtain ⟨e, hce, hpe, -, -⟩ := hbot₂ j
      refine T₂.proj_endPoint_notMem_crossings e ?_
      rw [show pt₁ (Sum.inr (Sum.inr j)) = _ from hmidpt j, proj_add_height] at hze
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hze
      have e' : z = proj (T₂.curve (comp₂ (Sum.inr (Sum.inl j))) (par₂ (Sum.inr (Sum.inl j)))) :=
        Prod.ext e1 (add_right_cancel (b := T₁.height) e2)
      rw [hce, hpe] at e'
      rwa [e'] at hz
  have hsep : L.Pairwise fun y y' => proj (pt y.1) ≠ proj (pt y'.1) :=
    List.pairwise_map.2 ((List.nodup_finRange b).imp fun {i j} hne (e : proj
      (pt₁ (Sum.inr (Sum.inr i))) = proj (pt₁ (Sum.inr (Sum.inr j)))) =>
      hne (htopm₁.injective (show (pt₁ _).1 = (pt₁ _).1 from
        congrArg (fun q : ℝ × ℝ => q.1) e)))
  have hanti : ∀ w, Sum.map D₁.edge D₂.edge w ≠ w →
      out (Sum.map D₁.edge D₂.edge w) = !out w := by
    rintro (d | d) -
    · exact o₁.out_edge d
    · exact o₂.out_edge d
  have hkind : ∀ w, Sum.map D₁.edge D₂.edge w ≠ w →
      proj (pt w) ∈ T.crossings ∨ w ∈ pairPoints L ∨ ∃ e, pt w = T.endPoint e := by
    rintro ((x | i | j) | (x | i | j)) -
    · exact Or.inl (h.crossings_eq ▸ Or.inl (hcross₁ x))
    · obtain ⟨e, he, -⟩ := hbotpt i
      exact Or.inr (Or.inr ⟨e, he.symm⟩)
    · exact Or.inr (Or.inl (hL' ▸ ⟨j, Or.inl rfl⟩))
    · exact Or.inl (h.crossings_eq ▸ Or.inr ⟨_, hcross₂ x, (proj_add_height _ _).symm⟩)
    · exact Or.inr (Or.inl (hL' ▸ ⟨i, Or.inr rfl⟩))
    · obtain ⟨e, he, -⟩ := htoppt j
      exact Or.inr (Or.inr ⟨e, he.symm⟩)
  have hfirst : ∀ w, Sum.map D₁.edge D₂.edge w ≠ w → out w = true →
      T.Runs (T.crossings ∪ (fun w => proj (pt w)) '' pairPoints L) (pt w)
        (pt (Sum.map D₁.edge D₂.edge w)) := by
    rintro (d | d) - hd
    · exact (hrun₁ d hd).mono hMidsub
    · exact (hrun₂ d hd).mono hMidsub
  have hn : D₂.loops + D₁.loops = Nat.card {j : Fin l //
      ∀ t, proj (T.circle j t) ∉ T.crossings ∪ (fun w => proj (pt w)) '' pairPoints L} := by
    rw [hloops₂, hloops₁, ← h.natCard_free_circles]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun j =>
      ⟨fun hj t ht => hj t (hMidsub ht), fun hj t ht => ?_⟩)
    rcases ht with ht | ht
    · exact hj t (Or.inl ht)
    refine hj t (Or.inr ?_)
    have hz : (T.circle j t).2.2 = T₁.height := ht
    have hcT : T.circle j t ∈ T.carrier := Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)
    obtain ⟨u, hu⟩ : ∃ u, (T.circle j t, u) ∈ T₁.orientedCarrier := by
      rw [h.carrier_eq] at hcT
      rcases hcT with hp | ⟨p, hp, hpe⟩
      · exact T₁.mem_carrier_iff_exists.1 hp
      · obtain ⟨u, hu⟩ := T₂.mem_carrier_iff_exists.1 hp
        rw [← hpe] at hz
        have hz0 : p.2.2 = 0 := by simpa using hz
        have hy0 := T₂.snd_fst_eq_zero_of_mem_orientedCarrier hu (Or.inl hz0)
        refine ⟨u, ?_⟩
        rw [← hpe]
        show (p + (0, 0, T₁.height), u) ∈ T₁.orientedCarrier
        rw [show p + (0, 0, T₁.height) = (p.1, 0, T₁.height) by
          refine Prod.ext (by simp) (Prod.ext ?_ ?_) <;> simp [hy0, hz0]]
        exact (h.ends_iff p.1 u).1 (by rwa [show p = (p.1, 0, 0) from
          Prod.ext rfl (Prod.ext hy0 hz0)] at hu)
    obtain ⟨i, s, hs, hi, -⟩ := (T₁.mem_orientedCarrier_face_iff (Or.inr hz)).1 hu
    obtain ⟨s', hs'⟩ : ∃ s' : Bool, s = if s' then 1 else 0 := by
      rcases hs with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    have he : T₁.endPoint (i, s') = T.circle j t := by
      show T₁.arc i (if s' then 1 else 0) = _
      rw [← hs']
      exact hi
    obtain ⟨m, hm⟩ := htops₁ (i, s') (by rw [he]; exact hz)
    rw [hMid]
    exact ⟨m, congrArg proj (hm.trans he)⟩
  obtain ⟨hruns, hloops⟩ := runs_foldl_joinStep T pt out L (Sum.map D₁.edge D₂.edge)
    (D₂.loops + D₁.loops) ∅ (isPairing_map_edge D₂ D₁)
    (joinable_middle D₂ D₁ _ (List.nodup_finRange b) ∅ fun _ _ => ⟨id, id⟩)
    hy hcr hsep hanti hkind hfirst hn
  -- the crossings
  have hinl : ∀ (x : Fin D₁.numCrossings) (i : ZMod 4),
      T.curve (comp (Sum.inl (Fin.natAdd D₂.numCrossings x, i)))
        (par (Sum.inl (Fin.natAdd D₂.numCrossings x, i))) = pt₁ (Sum.inl (x, i)) := fun x i =>
    (hcurve _).trans (congrArg pt (stackIncl_natAdd D₂ D₁ x i))
  have hinr : ∀ (x : Fin D₂.numCrossings) (i : ZMod 4),
      T.curve (comp (Sum.inl (Fin.castAdd D₁.numCrossings x, i)))
        (par (Sum.inl (Fin.castAdd D₁.numCrossings x, i))) = pt₂ (Sum.inl (x, i)) + v := fun x i =>
    (hcurve _).trans (congrArg pt (stackIncl_castAdd D₂ D₁ x i))
  refine ⟨comp, par, ?_, fun d => hP _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, i⟩
    refine hsame _ _ ?_
    show pt (stackIncl D₂ D₁ (Sum.inl (x, i + 2))) = pt (stackIncl D₂ D₁ (Sum.inl (x, i)))
    induction x using Fin.addCases with
    | left x =>
      rw [stackIncl_castAdd, stackIncl_castAdd]
      show T₂.curve _ _ + v = T₂.curve _ _ + v
      rw [show (Sum.inl (x, i + 2) : D₂.Dart) = Sum.inl (D₂.opp (x, i)) from rfl,
        (hopp₂ (x, i)).1, (hopp₂ (x, i)).2]
    | right x =>
      rw [stackIncl_natAdd, stackIncl_natAdd]
      show T₁.curve _ _ = T₁.curve _ _
      rw [show (Sum.inl (x, i + 2) : D₁.Dart) = Sum.inl (D₁.opp (x, i)) from rfl,
        (hopp₁ (x, i)).1, (hopp₁ (x, i)).2]
  · intro x
    induction x using Fin.addCases with
    | left x =>
      rw [hinr, hinr, proj_add, proj_add]
      exact ⟨fun e => (hpair₂ x).1 (add_right_cancel e), congrArg (· + proj v) (hpair₂ x).2⟩
    | right x =>
      rw [hinl, hinl]
      exact hpair₁ x
  · intro x
    induction x using Fin.addCases with
    | left x =>
      rw [hinr, hinr]
      show Fin.append D₂.oddOver D₁.oddOver _ = true ↔ _
      rw [Fin.append_left, hover₂]
      simp [InFront, proj_add, hv, hpt₂]
    | right x =>
      rw [hinl, hinl]
      show Fin.append D₂.oddOver D₁.oddOver _ = true ↔ _
      rw [Fin.append_right, hover₁]
  · intro x
    have hsmul : ∀ d d', ∀ {u u' : ℝ × ℝ × ℝ}, dir (stackIncl D₂ D₁ d) = u →
        dir (stackIncl D₂ D₁ d') = u' →
        (0 < det2 (proj (deriv (T.curve (comp d)) (par d)))
          (proj (deriv (T.curve (comp d')) (par d'))) ↔ 0 < det2 (proj u) (proj u')) := by
      intro d d' u u' e e'
      obtain ⟨r, hr, hd⟩ := hderiv d
      obtain ⟨r', hr', hd'⟩ := hderiv d'
      rw [hd, hd', e, e', proj_smul, proj_smul, det2_smul_smul]
      exact mul_pos_iff_of_pos_left (mul_pos hr hr')
    show out (stackIncl D₂ D₁ (Sum.inl (x, 0))) = out (stackIncl D₂ D₁ (Sum.inl (x, 1))) ↔ _
    induction x using Fin.addCases with
    | left x =>
      rw [stackIncl_castAdd, stackIncl_castAdd]
      exact (hdet₂ x).trans (hsmul _ _ (congrArg dir (stackIncl_castAdd D₂ D₁ x 0))
        (congrArg dir (stackIncl_castAdd D₂ D₁ x 1))).symm
    | right x =>
      rw [stackIncl_natAdd, stackIncl_natAdd]
      exact (hdet₁ x).trans (hsmul _ _ (congrArg dir (stackIncl_natAdd D₂ D₁ x 0))
        (congrArg dir (stackIncl_natAdd D₂ D₁ x 1))).symm
  · have hlow : ∀ x, (proj (pt₁ (Sum.inl (x, 0)))).2 < T₁.height := fun x => by
      obtain ⟨p, hp, q, -, -, hpx, -⟩ := hcross₁ (x, 0)
      refine lt_of_le_of_ne ?_ fun e => ?_
      · rw [← hpx]
        exact (T₁.snd_snd_mem_Icc_of_mem_carrier hp).2
      · obtain ⟨u, hu⟩ := T₁.mem_carrier_iff_exists.1
          (T₁.curve_mem_carrier_of_mem_familyDomain (hdom₁ (Sum.inl (x, 0))))
        obtain ⟨i, s, hs, hi, -⟩ := (T₁.mem_orientedCarrier_face_iff (Or.inr e)).1 hu
        rcases hs with rfl | rfl
        · exact T₁.proj_endPoint_notMem_crossings (i, false) (by
            rw [T₁.endPoint_false, hi]; exact hcross₁ (x, 0))
        · exact T₁.proj_endPoint_notMem_crossings (i, true) (by
            rw [T₁.endPoint_true, hi]; exact hcross₁ (x, 0))
    have hge : ∀ x, T₁.height ≤ (proj (pt₂ (Sum.inl (x, 0)) + v)).2 := fun x => by
      have := (T₂.snd_snd_mem_Icc_of_mem_carrier
        (T₂.curve_mem_carrier_of_mem_familyDomain (hdom₂ (Sum.inl (x, 0))))).1
      rw [proj_add_height]
      show T₁.height ≤ (proj (pt₂ _)).2 + T₁.height
      linarith [this, show (proj (pt₂ (Sum.inl (x, 0)))).2 = (pt₂ (Sum.inl (x, 0))).2.2 from rfl]
    refine ⟨fun x _ => ?_, fun x _ x' _ e => ?_, fun y hy' => ?_⟩
    · rw [h.crossings_eq]
      induction x using Fin.addCases with
      | left x => show proj _ ∈ _; erw [hinr]; exact Or.inr ⟨_, hcross₂ (x, 0), (proj_add_height _ _).symm⟩
      | right x => show proj _ ∈ _; erw [hinl]; exact Or.inl (hcross₁ (x, 0))
    · induction x using Fin.addCases with
      | left x =>
        induction x' using Fin.addCases with
        | left x' =>
          simp only [hinr, proj_add] at e
          rw [hbij₂.injOn (mem_univ x) (mem_univ x') (add_right_cancel e)]
        | right x' =>
          simp only [hinr, hinl] at e
          linarith [hlow x', hge x, congrArg Prod.snd e]
      | right x =>
        induction x' using Fin.addCases with
        | left x' =>
          simp only [hinr, hinl] at e
          linarith [hlow x, hge x', congrArg Prod.snd e]
        | right x' =>
          simp only [hinl] at e
          rw [hbij₁.injOn (mem_univ x) (mem_univ x') e]
    · rw [h.crossings_eq] at hy'
      rcases hy' with hy' | ⟨z, hz, rfl⟩
      · obtain ⟨x, -, rfl⟩ := hbij₁.surjOn hy'
        exact ⟨Fin.natAdd _ x, mem_univ _, congrArg proj (hinl x 0)⟩
      · obtain ⟨x, -, rfl⟩ := hbij₂.surjOn hz
        exact ⟨Fin.castAdd _ x, mem_univ _, by
          simp only [hinr, hv, proj_add_height]
          rfl⟩
  · intro i
    obtain ⟨e, he, hz, ho⟩ := hbotpt i
    exact ⟨e, (hend _ _ _ he).1, (hend _ _ _ he).2, ho, hz⟩
  · intro i i' hii
    simp only [hcurve]
    exact hbotm₁ hii
  · intro e hz
    have heq : T.endPoint e = ((T.endPoint e).1, 0, 0) :=
      Prod.ext rfl (Prod.ext (T.endPoint_mem_endLines e).2.2.1 hz)
    obtain ⟨i', hi'⟩ := (h.exists_arc_bot_iff (T.endPoint e).1 (t₀ := if e.2 then 1 else 0)
      (by cases e.2 <;> simp)).1 ⟨e.1, heq⟩
    obtain ⟨i, hi⟩ := hbots₁ (i', e.2) (by rw [show T₁.endPoint (i', e.2) = _ from hi'])
    exact ⟨i, (hcurve _).trans (hi.trans (hi'.trans heq.symm))⟩
  · intro i
    obtain ⟨e, he, hz, ho⟩ := htoppt i
    exact ⟨e, (hend _ _ _ he).1, (hend _ _ _ he).2, ho, hz⟩
  · intro i i' hii
    simp only [hcurve]
    show (pt₂ _ + v).1 < (pt₂ _ + v).1
    simp only [hv, Prod.fst_add, add_zero]
    exact htopm₂ hii
  · intro e hz
    have heq : T.endPoint e = ((T.endPoint e).1, 0, T.height) :=
      Prod.ext rfl (Prod.ext (T.endPoint_mem_endLines e).2.2.1 hz)
    obtain ⟨i', hi'⟩ := (h.exists_arc_top_iff (T.endPoint e).1 (t₀ := if e.2 then 1 else 0)
      (by cases e.2 <;> simp)).1 ⟨e.1, heq⟩
    obtain ⟨i, hi⟩ := htops₂ (i', e.2) (by rw [show T₂.endPoint (i', e.2) = _ from hi'])
    refine ⟨i, ?_⟩
    rw [hcurve]
    show pt₂ _ + v = _
    rw [show pt₂ (Sum.inr (Sum.inr i)) = _ from hi.trans hi', heq, h.height_eq]
    simp [hv]
  · intro d hd
    have hne : (stackJoin D₂ D₁).1 (stackIncl D₂ D₁ d) ≠ stackIncl D₂ D₁ d := fun e =>
      stackIncl_notMem D₂ D₁ d (((isPairing_stackJoin D₂ D₁).2 _).1 e)
    have hr : T.Runs T.crossings (T.curve (comp d) (par d))
        (T.curve (comp ((D₂.stack D₁).edge d)) (par ((D₂.stack D₁).edge d))) := by
      rw [hcurve, hcurve, show pt (stackIncl D₂ D₁ ((D₂.stack D₁).edge d)) =
        pt ((stackJoin D₂ D₁).1 (stackIncl D₂ D₁ d)) from
          congrArg pt (stackIncl_stackEdge D₂ D₁ d)]
      exact hruns _ hne hd
    obtain ⟨δ, hδ, hδ', hq, hno⟩ := hr.exists_next (hdom d) rfl
    obtain ⟨hc, hs⟩ := T.curve_eq_imp (hdom _) hδ' hq.symm
    rw [hc] at hs
    exact ⟨δ, hδ, hc, hs, hno⟩
  · exact hloops

end PD

end TangleB
