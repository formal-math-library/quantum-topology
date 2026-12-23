/-
Ascending states and the smoothing of a crossing.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Diagram.CrossingChanges
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.AscendingWalk
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.DescentSkein

/-!
# Ascending states and the smoothing of a crossing

Let `S` be a state of an oriented diagram that contains the crossing `x`.  The walk along the
diagram with `x` smoothed, for the rest of the state, is the walk of the diagram with the two
passages through `x` left out.  Hence the rest of `S` is an ascending state of the smoothed
diagram exactly when `S` is ascending off `x`, that is ascending for the diagram or for the
diagram with `x` changed; it cannot be ascending for both.

## Main results

* `LinkPoly.Descent.IsTime.of_delete`, `LinkPoly.Descent.exists_iterate_of_delete`: times for a
  map and for the map with two points left out.
* `LinkPoly.Descent.resolveDart_walk`: the walk of the smoothed diagram.
* `LinkPoly.Descent.AscOff`: the states that are ascending off a crossing;
  `LinkPoly.Descent.AscOff.asc_or`, `LinkPoly.Descent.not_asc_and_asc_switched`: they are
  ascending for exactly one of the two diagrams that differ at the crossing.
* `LinkPoly.Descent.ascOff_iff_asc_resolve`: they are the ascending states of the smoothed
  diagram.
-/

namespace FurtherProofs.RationalSurgery.LinkPoly

open FurtherProofs.RationalSurgery

namespace Descent

open _root_.Diagram PD FurtherProofs.RationalSurgery.Diagram.PD Equiv

section Delete

variable {α β : Type*} [DecidableEq α] {f : α → α} {g : β → β} {ρ : β → α} {p q : α}
  {I : α → Prop} {i₀ : α} {i₀' : β}

/-- Two points taken out of the orbits of a map.  Let the map `g`, read through the injection
`ρ`, be the map `f` with the points `p` and `q` left out: a point that `f` sends to `p` or to `q`
is sent on to the image of that point.  Then a time for `f` is a time for `g`, counted from the
base point, or from its image if the base point is left out. -/
theorem IsTime.of_delete {T : α → ℕ} (hT : IsTime f I i₀ T) (hρ : Function.Injective ρ)
    (hIp : I p) (hIq : I q)
    (hg : ∀ u, I (ρ u) →
      ρ (g u) = if f (ρ u) = p then f p else if f (ρ u) = q then f q else f (ρ u))
    (hi : ρ i₀' = if i₀ = p ∨ i₀ = q then f i₀ else i₀)
    (hfp : f p ≠ p ∧ f p ≠ q) (hfq : f q ≠ p ∧ f q ≠ q) :
    IsTime g (fun u => I (ρ u)) i₀' (fun u => T (ρ u)) := by
  refine ⟨fun a b ha hb h => hρ (hT.injective _ _ ha hb h), fun u hu hne => ?_⟩
  have hne' : ρ (g u) ≠ ρ i₀' := fun h => hne (hρ h)
  show T (ρ u) < T (ρ (g u))
  rw [hg u hu] at hne' ⊢
  by_cases h1 : f (ρ u) = p
  · rw [if_pos h1] at hne' ⊢
    have hpi : p ≠ i₀ := by
      rintro rfl
      exact hne' (by rw [hi, if_pos (Or.inl rfl)])
    have hfpi : f p ≠ i₀ := by
      intro h
      apply hne'
      rw [hi, if_neg, h]
      rintro (h' | h')
      · exact hfp.1 (h.trans h')
      · exact hfp.2 (h.trans h')
    have h2 := hT.step (ρ u) hu (by rw [h1]; exact hpi)
    rw [h1] at h2
    exact h2.trans (hT.step p hIp hfpi)
  · rw [if_neg h1] at hne' ⊢
    by_cases h2 : f (ρ u) = q
    · rw [if_pos h2] at hne' ⊢
      have hqi : q ≠ i₀ := by
        rintro rfl
        exact hne' (by rw [hi, if_pos (Or.inr rfl)])
      have hfqi : f q ≠ i₀ := by
        intro h
        apply hne'
        rw [hi, if_neg, h]
        rintro (h' | h')
        · exact hfq.1 (h.trans h')
        · exact hfq.2 (h.trans h')
      have h3 := hT.step (ρ u) hu (by rw [h2]; exact hqi)
      rw [h2] at h3
      exact h3.trans (hT.step q hIq hfqi)
    · rw [if_neg h2] at hne' ⊢
      refine hT.step (ρ u) hu fun h => hne' ?_
      rw [hi, if_neg, h]
      rintro (h' | h')
      · exact h1 (h.trans h')
      · exact h2 (h.trans h')

/-- Two points taken out of the orbits of a map, conversely: if the map `g` with the points `p`
and `q` left out has a time, every point lies on the orbit of the base point under `f`. -/
theorem exists_iterate_of_delete [Finite α] [Finite β] {T' : β → ℕ}
    (hT' : IsTime g (fun u => I (ρ u)) i₀' T') (hf : Function.Injective f)
    (hginj : Function.Injective g) (hI : ∀ a, I a → I (f a)) (hI' : ∀ a, I (f a) → I a)
    (hIp : I p) (hIq : I q) (hi₀ : I i₀)
    (hg : ∀ u, I (ρ u) →
      ρ (g u) = if f (ρ u) = p then f p else if f (ρ u) = q then f q else f (ρ u))
    (hi : ρ i₀' = if i₀ = p ∨ i₀ = q then f i₀ else i₀)
    (hfp : f p ≠ p ∧ f p ≠ q) (hfq : f q ≠ p ∧ f q ≠ q)
    (hsurj : ∀ a, I a → a ≠ p → a ≠ q → ∃ u, ρ u = a) {a : α} (ha : I a) :
    ∃ k, f^[k] i₀ = a := by
  have hIg : ∀ u, I (ρ u) → I (ρ (g u)) := by
    intro u hu
    rw [hg u hu]
    split_ifs
    · exact hI p hIp
    · exact hI q hIq
    · exact hI _ hu
  have hIi : I (ρ i₀') := by
    rw [hi]
    split_ifs
    · exact hI _ hi₀
    · exact hi₀
  have key : ∀ m, I (ρ (g^[m] i₀')) ∧ ∃ k, f^[k] i₀ = ρ (g^[m] i₀') := by
    intro m
    induction m with
    | zero =>
      refine ⟨hIi, ?_⟩
      by_cases h : i₀ = p ∨ i₀ = q
      · exact ⟨1, by show f i₀ = ρ i₀'; rw [hi, if_pos h]⟩
      · exact ⟨0, by show i₀ = ρ i₀'; rw [hi, if_neg h]⟩
    | succ m ih =>
      obtain ⟨ih1, k, hk⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨hIg _ ih1, ?_⟩
      rw [hg _ ih1]
      by_cases h1 : f (ρ (g^[m] i₀')) = p
      · rw [if_pos h1]
        exact ⟨k + 2, by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hk, h1]⟩
      · rw [if_neg h1]
        by_cases h2 : f (ρ (g^[m] i₀')) = q
        · rw [if_pos h2]
          exact ⟨k + 2, by
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hk, h2]⟩
        · rw [if_neg h2]
          exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk]⟩
  have hρ : ∀ u, I (ρ u) → ∃ k, f^[k] i₀ = ρ u := by
    intro u hu
    obtain ⟨m, rfl⟩ := hT'.exists_iterate hginj hIg hu
    exact (key m).2
  have hpre : ∀ b, I b → (∀ c, f c = b → c ≠ p ∧ c ≠ q) → ∃ k, f^[k] i₀ = b := by
    intro b hb hc
    obtain ⟨c, rfl⟩ := Finite.surjective_of_injective hf b
    obtain ⟨u, rfl⟩ := hsurj c (hI' _ hb) (hc c rfl).1 (hc c rfl).2
    obtain ⟨k, hk⟩ := hρ u (hI' _ hb)
    exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk]⟩
  by_cases hap : a = p
  · rw [hap]
    exact hpre p hIp fun c hc => ⟨fun h => hfp.1 (h ▸ hc), fun h => hfq.1 (h ▸ hc)⟩
  by_cases haq : a = q
  · rw [haq]
    exact hpre q hIq fun c hc => ⟨fun h => hfp.2 (h ▸ hc), fun h => hfq.2 (h ▸ hc)⟩
  obtain ⟨u, rfl⟩ := hsurj a ha hap haq
  exact hρ u ha

end Delete

section Smooth

variable {D : PD} {o : D.Orientation}

/-- A turn keeps the direction of a dart. -/
theorem out_turn (o : D.Orientation) (S : Finset D.Crossing) (d : D.Dart) :
    o.out (turn o S d) = o.out d := by
  unfold turn
  split_ifs
  · exact out_partner o d
  · rfl

/-- At every crossing a strand arrives on the over strand. -/
theorem exists_arriving_over (o : D.Orientation) (x : D.Crossing) :
    ∃ p : D.Dart, p.1 = x ∧ o.out p = false ∧ D.isOver p = true := by
  obtain ⟨i, -, hi, -, hio, -⟩ := exists_arriving o x
  exact ⟨(x, i), rfl, hi, hio⟩

/-- The partner of a dart of a smoothed diagram comes from the partner of its dart. -/
theorem resolveDart_partner {c : D.Crossing}
    {o' : (D.resolve c (D.orientedState o c)).Orientation}
    (ho' : ∀ u, o'.out u = o.out (D.resolveDart c (D.orientedState o c) u))
    (u : (D.resolve c (D.orientedState o c)).Dart) :
    D.resolveDart c (D.orientedState o c) (partner o' u) =
      partner o (D.resolveDart c (D.orientedState o c) u) := by
  have h1 : (D.resolveDart c (D.orientedState o c) (partner o' u)).1 =
      (D.resolveDart c (D.orientedState o c) u).1 := congrArg (skip c) (partner_fst o' u)
  have h2 : o.out (D.resolveDart c (D.orientedState o c) (partner o' u)) =
      o.out (D.resolveDart c (D.orientedState o c) u) := by
    rw [← ho', ← ho', out_partner]
  rcases eq_or_eq_partner o h1 h2 with h | h
  · exact absurd (D.resolveDart_injective c _ h) (partner_ne o' u)
  · exact h

/-- The turns of a smoothed diagram are the turns of the diagram. -/
theorem resolveDart_turn {c : D.Crossing} {o' : (D.resolve c (D.orientedState o c)).Orientation}
    (ho' : ∀ u, o'.out u = o.out (D.resolveDart c (D.orientedState o c) u))
    (S : Finset D.Crossing) (u : (D.resolve c (D.orientedState o c)).Dart) :
    D.resolveDart c (D.orientedState o c) (turn o' (skipPreimage c S) u) =
      turn o S (D.resolveDart c (D.orientedState o c) u) := by
  have hmem : u.1 ∈ skipPreimage c S ↔ (D.resolveDart c (D.orientedState o c) u).1 ∈ S :=
    mem_skipPreimage
  by_cases h : u.1 ∈ skipPreimage c S
  · have e1 : turn o' (skipPreimage c S) u = partner o' u := if_pos h
    have e2 : turn o S (D.resolveDart c (D.orientedState o c) u) =
        partner o (D.resolveDart c (D.orientedState o c) u) := if_pos (hmem.1 h)
    rw [e1, e2, resolveDart_partner ho']
  · have e1 : turn o' (skipPreimage c S) u = u := if_neg h
    have e2 : turn o S (D.resolveDart c (D.orientedState o c) u) =
        D.resolveDart c (D.orientedState o c) u := if_neg fun h' => h (hmem.2 h')
    rw [e1, e2]

/-- **The walk of a smoothed diagram.**  Let the crossing of the arriving dart `p` be in the
state `S`.  The walk along the diagram with this crossing smoothed, for the rest of the state, is
the walk of the diagram with the two passages through the crossing left out. -/
theorem resolveDart_walk {p : D.Dart} {o' : (D.resolve p.1 (D.orientedState o p.1)).Orientation}
    (ho' : ∀ u, o'.out u = o.out (D.resolveDart p.1 (D.orientedState o p.1) u))
    (hpo : o.out p = false) (hNp : nextPass D p ≠ p)
    (hNq : nextPass D (partner o p) ≠ partner o p) {S : Finset D.Crossing} (hS : p.1 ∈ S)
    (u : (D.resolve p.1 (D.orientedState o p.1)).Dart)
    (hu : o.out (D.resolveDart p.1 (D.orientedState o p.1) u) = false) :
    D.resolveDart p.1 (D.orientedState o p.1) (walk o' (skipPreimage p.1 S) u) =
      if walk o S (D.resolveDart p.1 (D.orientedState o p.1) u) = p then walk o S p
      else if walk o S (D.resolveDart p.1 (D.orientedState o p.1) u) = partner o p
      then walk o S (partner o p)
      else walk o S (D.resolveDart p.1 (D.orientedState o p.1) u) := by
  have h := resolveDart_nextPass_of_out o (p := p) (q := partner o p)
    (partner_ne o p).symm (partner_fst o p) hpo ((out_partner o p).trans hpo) hNp hNq
    (turn o' (skipPreimage p.1 S) u) (by rw [resolveDart_turn ho', out_turn]; exact hu)
  rw [resolveDart_turn ho'] at h
  rw [walk_of_mem o hS, walk_of_mem o (d := partner o p) (by rw [partner_fst]; exact hS),
    partner_partner, walk_apply]
  exact h

/-- The first dart of the walk of the smoothed diagram: the first dart of the walk, or the dart
after it if the walk starts at the smoothed crossing. -/
theorem exists_resolveDart_base {p : D.Dart} (hpo : o.out p = false)
    (hNp : nextPass D p ≠ p) (hNq : nextPass D (partner o p) ≠ partner o p)
    (hN1 : nextPass D (partner o p) ≠ p) (hN2 : nextPass D p ≠ partner o p)
    {i₀ : D.Dart} (hi₀ : o.out i₀ = false) :
    ∃ i₀' : (D.resolve p.1 (D.orientedState o p.1)).Dart,
      D.resolveDart p.1 (D.orientedState o p.1) i₀' =
        if i₀.1 = p.1 then nextPass D (partner o i₀) else i₀ := by
  apply D.exists_resolveDart_eq
  by_cases h : i₀.1 = p.1
  · rw [if_pos h]
    intro hc
    have hout : o.out (nextPass D (partner o i₀)) = false := by
      rw [out_nextPass, out_partner]
      exact hi₀
    rcases eq_or_eq_partner o h (hi₀.trans hpo.symm) with rfl | rfl
    · rcases eq_or_eq_partner o hc (hout.trans hpo.symm) with h' | h'
      · exact hN1 h'
      · exact hNq h'
    · rw [partner_partner] at hc hout
      rcases eq_or_eq_partner o hc (hout.trans hpo.symm) with h' | h'
      · exact hNp h'
      · exact hN2 h'
  · rw [if_neg h]
    exact h

/-- The set `S` of crossings is ascending off the crossing `x`: as `Asc`, but without the
condition that the over strand arrives first at `x`. -/
def AscOff (X : Σ D : PD, D.Orientation) (S : Finset X.1.Crossing) (x : X.1.Crossing)
    (i₀ : X.1.Dart) : Prop :=
  ∃ T : X.1.Dart → ℕ, IsTime (walk X.2 S) (fun d => X.2.out d = false) i₀ T ∧
    ∀ i, X.2.out i = false → i.1 ∈ S → i.1 ≠ x → X.1.isOver i = true →
      T i < T (partner X.2 i)

variable {X : Σ D : PD, D.Orientation}

/-- The ascending states of the diagram with the crossing `x` changed, in terms of the diagram:
the walk is the same, and the strands at `x` have changed their roles. -/
theorem asc_switched_iff (X : Σ D : PD, D.Orientation) (x : X.1.Crossing)
    (S : Finset X.1.Crossing) (i₀ : X.1.Dart) :
    Asc (switched X x) S i₀ ↔
      ∃ T : X.1.Dart → ℕ, IsTime (walk X.2 S) (fun d => X.2.out d = false) i₀ T ∧
        ∀ i, X.2.out i = false → i.1 ∈ S →
          (if i.1 = x then !X.1.isOver i else X.1.isOver i) = true → T i < T (partner X.2 i) :=
  Iff.rfl

/-- An ascending state is ascending off every crossing. -/
theorem Asc.ascOff {S : Finset X.1.Crossing} {i₀ : X.1.Dart} (h : Asc X S i₀)
    (x : X.1.Crossing) : AscOff X S x i₀ := by
  obtain ⟨T, hT, h⟩ := h
  exact ⟨T, hT, fun i hi hiS _ hov => h i hi hiS hov⟩

/-- An ascending state of the diagram with the crossing `x` changed is ascending off `x`. -/
theorem ascOff_of_asc_switched {S : Finset X.1.Crossing} {x : X.1.Crossing} {i₀ : X.1.Dart}
    (h : Asc (switched X x) S i₀) : AscOff X S x i₀ := by
  obtain ⟨T, hT, h⟩ := (asc_switched_iff X x S i₀).1 h
  refine ⟨T, hT, fun i hi hiS hix hov => h i hi hiS ?_⟩
  rw [if_neg hix]
  exact hov

/-- A state that is ascending off the crossing `x` is ascending for the diagram or for the
diagram with `x` changed: the times of the two passages through `x` are different. -/
theorem AscOff.asc_or {S : Finset X.1.Crossing} {x : X.1.Crossing} {i₀ : X.1.Dart}
    (h : AscOff X S x i₀) : Asc X S i₀ ∨ Asc (switched X x) S i₀ := by
  obtain ⟨T, hT, h⟩ := h
  obtain ⟨p, hpx, hpo, hpov⟩ := exists_arriving_over X.2 x
  have hq : X.1.isOver (partner X.2 p) = false := by rw [isOver_partner, hpov]; rfl
  have hqo : X.2.out (partner X.2 p) = false := (out_partner X.2 p).trans hpo
  have hcases : ∀ d : X.1.Dart, X.2.out d = false → d.1 = x → d = p ∨ d = partner X.2 p :=
    fun d hd hdx => eq_or_eq_partner X.2 (hdx.trans hpx.symm) (hd.trans hpo.symm)
  rcases lt_trichotomy (T p) (T (partner X.2 p)) with hlt | heq | hgt
  · left
    refine ⟨T, hT, fun d hd hdS hov => ?_⟩
    by_cases hdx : d.1 = x
    · rcases hcases d hd hdx with h' | h'
      · rw [h']
        exact hlt
      · rw [h', hq] at hov
        exact absurd hov (by decide)
    · exact h d hd hdS hdx hov
  · exact absurd (hT.injective _ _ hpo hqo heq).symm (partner_ne X.2 p)
  · right
    rw [asc_switched_iff]
    refine ⟨T, hT, fun d hd hdS hov => ?_⟩
    by_cases hdx : d.1 = x
    · rw [if_pos hdx] at hov
      rcases hcases d hd hdx with h' | h'
      · rw [h', hpov] at hov
        exact absurd hov (by decide)
      · rw [h', partner_partner]
        exact hgt
    · rw [if_neg hdx] at hov
      exact h d hd hdS hdx hov

/-- A state with the crossing `x` is not ascending both for the diagram and for the diagram with
`x` changed: the over strand cannot arrive first at `x` in both. -/
theorem not_asc_and_asc_switched {S : Finset X.1.Crossing} {x : X.1.Crossing} (hx : x ∈ S)
    {i₀ : X.1.Dart} (hi₀ : X.2.out i₀ = false) :
    ¬ (Asc X S i₀ ∧ Asc (switched X x) S i₀) := by
  rintro ⟨⟨T, hT, h⟩, hsw⟩
  obtain ⟨T', hT', h'⟩ := (asc_switched_iff X x S i₀).1 hsw
  obtain ⟨p, hpx, hpo, hpov⟩ := exists_arriving_over X.2 x
  have hqo : X.2.out (partner X.2 p) = false := (out_partner X.2 p).trans hpo
  have h1 := h p hpo (hpx ▸ hx) hpov
  have h2 := h' (partner X.2 p) hqo (by rw [partner_fst, hpx]; exact hx) (by
    rw [if_pos ((partner_fst X.2 p).trans hpx), isOver_partner, hpov]
    rfl)
  rw [partner_partner] at h2
  have h3 := (hT.lt_iff hT' (walk X.2 S).injective
    (fun a ha => (out_walk X.2 S a).trans ha) hi₀ hpo hqo).1 h1
  exact lt_asymm h2 h3

/-- A state without the crossing `x` is ascending for the diagram with `x` changed exactly when
it is ascending for the diagram. -/
theorem asc_switched_iff_of_notMem {S : Finset X.1.Crossing} {x : X.1.Crossing} (hx : x ∉ S)
    (i₀ : X.1.Dart) : Asc (switched X x) S i₀ ↔ Asc X S i₀ := by
  rw [asc_switched_iff]
  constructor
  · rintro ⟨T, hT, h⟩
    refine ⟨T, hT, fun i hi hiS hov => h i hi hiS ?_⟩
    rw [if_neg fun h' : i.1 = x => hx (h' ▸ hiS)]
    exact hov
  · rintro ⟨T, hT, h⟩
    refine ⟨T, hT, fun i hi hiS hov => h i hi hiS ?_⟩
    rwa [if_neg fun h' : i.1 = x => hx (h' ▸ hiS)] at hov

/-- A walk that carries a time has no fixed point among the arriving darts. -/
theorem IsTime.walk_ne {S : Finset D.Crossing} {i₀ : D.Dart} {T : D.Dart → ℕ}
    (hT : IsTime (walk o S) (fun d => o.out d = false) i₀ T) {d : D.Dart}
    (hd : o.out d = false) : walk o S d ≠ d := by
  intro hfix
  have hI : ∀ a : D.Dart, o.out a = false → o.out (walk o S a) = false :=
    fun a ha => (out_walk o S a).trans ha
  have hinj := (walk o S).injective
  obtain ⟨k, hk⟩ := hT.exists_iterate hinj hI hd
  have h0 : walk o S i₀ = i₀ := by
    apply hinj.iterate k
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hk, hfix]
  have hall : ∀ m, (walk o S)^[m] i₀ = i₀ := fun m => Function.iterate_fixed h0 m
  obtain ⟨m, hm⟩ := hT.exists_iterate hinj hI ((out_partner o d).trans hd)
  rw [hall] at hm hk
  exact partner_ne o d (hm.symm.trans hk)

/-- If a state with the crossing of the arriving dart `p` is ascending off some crossing, neither
of the two strands through the crossing of `p` comes back at once to the other one: the walk
would close up before it has seen all the darts. -/
theorem AscOff.nextPass_ne {S : Finset X.1.Crossing} {x : X.1.Crossing} {i₀ p : X.1.Dart}
    (h : AscOff X S x i₀) (hS : p.1 ∈ S) (hpo : X.2.out p = false) :
    nextPass X.1 (partner X.2 p) ≠ p ∧ nextPass X.1 p ≠ partner X.2 p := by
  obtain ⟨T, hT, -⟩ := h
  have h1 := hT.walk_ne hpo
  have h2 := hT.walk_ne ((out_partner X.2 p).trans hpo)
  rw [walk_of_mem X.2 hS] at h1
  rw [walk_of_mem X.2 (by rw [partner_fst]; exact hS), partner_partner] at h2
  exact ⟨h1, h2⟩

/-- **Ascending states and the smoothing of a crossing.**  Let `p` be a dart at which a strand
arrives at a crossing of the state `S`, and let neither of the two strands through this crossing
come back to it at once.  Then `S` is ascending off the crossing exactly when the rest of `S` is
an ascending state of the diagram with the crossing smoothed. -/
theorem ascOff_iff_asc_resolve {p : D.Dart}
    {o' : (D.resolve p.1 (D.orientedState o p.1)).Orientation}
    (ho' : ∀ u, o'.out u = o.out (D.resolveDart p.1 (D.orientedState o p.1) u))
    (hpo : o.out p = false)
    (hNp : nextPass D p ≠ p) (hNq : nextPass D (partner o p) ≠ partner o p)
    (hN1 : nextPass D (partner o p) ≠ p) (hN2 : nextPass D p ≠ partner o p)
    {S : Finset D.Crossing} (hS : p.1 ∈ S) {i₀ : D.Dart} (hi₀ : o.out i₀ = false)
    {i₀' : (D.resolve p.1 (D.orientedState o p.1)).Dart}
    (hi : D.resolveDart p.1 (D.orientedState o p.1) i₀' =
      if i₀.1 = p.1 then nextPass D (partner o i₀) else i₀) :
    AscOff ⟨D, o⟩ S p.1 i₀ ↔
      Asc ⟨D.resolve p.1 (D.orientedState o p.1), o'⟩ (skipPreimage p.1 S) i₀' := by
  have hρ : Function.Injective (D.resolveDart p.1 (D.orientedState o p.1)) :=
    D.resolveDart_injective p.1 _
  have hqo : o.out (partner o p) = false := (out_partner o p).trans hpo
  have hI : ∀ a : D.Dart, o.out a = false → o.out (walk o S a) = false :=
    fun a ha => (out_walk o S a).trans ha
  have hI' : ∀ a : D.Dart, o.out (walk o S a) = false → o.out a = false :=
    fun a ha => (out_walk o S a).symm.trans ha
  have hSq : (partner o p).1 ∈ S := by rw [partner_fst]; exact hS
  have hfp : walk o S p ≠ p ∧ walk o S p ≠ partner o p := by
    rw [walk_of_mem o hS]
    exact ⟨hN1, hNq⟩
  have hfq : walk o S (partner o p) ≠ p ∧ walk o S (partner o p) ≠ partner o p := by
    rw [walk_of_mem o hSq, partner_partner]
    exact ⟨hNp, hN2⟩
  have hg := fun u hu => resolveDart_walk ho' hpo hNp hNq hS u hu
  have hi' : D.resolveDart p.1 (D.orientedState o p.1) i₀' =
      if i₀ = p ∨ i₀ = partner o p then walk o S i₀ else i₀ := by
    rw [hi]
    by_cases h : i₀.1 = p.1
    · rw [if_pos h, if_pos (eq_or_eq_partner o h (hi₀.trans hpo.symm)),
        walk_of_mem o (h ▸ hS)]
    · rw [if_neg h, if_neg]
      rintro (rfl | rfl)
      · exact h rfl
      · exact h (partner_fst o p)
  have hsurj : ∀ a : D.Dart, o.out a = false → a ≠ p → a ≠ partner o p →
      ∃ u, D.resolveDart p.1 (D.orientedState o p.1) u = a := by
    intro a ha hap haq
    apply D.exists_resolveDart_eq
    intro h
    rcases eq_or_eq_partner o h (ha.trans hpo.symm) with h' | h'
    · exact hap h'
    · exact haq h'
  have hpred : (fun d : (D.resolve p.1 (D.orientedState o p.1)).Dart => o'.out d = false) =
      fun u => o.out (D.resolveDart p.1 (D.orientedState o p.1) u) = false :=
    funext fun u => by rw [ho']
  have hIg : ∀ u : (D.resolve p.1 (D.orientedState o p.1)).Dart,
      o.out (D.resolveDart p.1 (D.orientedState o p.1) u) = false →
      o.out (D.resolveDart p.1 (D.orientedState o p.1)
        (walk o' (skipPreimage p.1 S) u)) = false := by
    intro u hu
    exact (ho' _).symm.trans ((out_walk o' _ u).trans ((ho' u).trans hu))
  have hi₀' : o.out (D.resolveDart p.1 (D.orientedState o p.1) i₀') = false := by
    rw [hi']
    split_ifs
    · exact hI _ hi₀
    · exact hi₀
  constructor
  · rintro ⟨T, hT, h⟩
    refine ⟨fun u => T (D.resolveDart p.1 (D.orientedState o p.1) u), ?_, ?_⟩
    · show IsTime (walk o' (skipPreimage p.1 S)) (fun d => o'.out d = false) i₀' _
      rw [hpred]
      exact hT.of_delete hρ hpo hqo hg hi' hfp hfq
    · intro i hi hiS hov
      show T (D.resolveDart p.1 (D.orientedState o p.1) i) <
        T (D.resolveDart p.1 (D.orientedState o p.1) (partner o' i))
      rw [resolveDart_partner ho']
      exact h _ ((ho' i).symm.trans hi) (mem_skipPreimage.1 hiS)
        (D.resolveDart_fst_ne p.1 _ i) hov
  · rintro ⟨T', hT', h'⟩
    have hT'' : IsTime (walk o' (skipPreimage p.1 S))
        (fun u => o.out (D.resolveDart p.1 (D.orientedState o p.1) u) = false) i₀' T' := by
      rw [← hpred]
      exact hT'
    have horb : ∀ a : D.Dart, o.out a = false → ∃ k, (walk o S)^[k] i₀ = a :=
      fun a ha => exists_iterate_of_delete hT'' (walk o S).injective
        (walk o' (skipPreimage p.1 S)).injective hI hI' hpo hqo hi₀ hg hi' hfp hfq hsurj ha
    obtain ⟨T, hT⟩ := exists_isTime (I := fun d : D.Dart => o.out d = false)
      (walk o S).injective horb
    refine ⟨T, hT, fun i hi hiS hix hov => ?_⟩
    obtain ⟨u, rfl⟩ := D.exists_resolveDart_eq p.1 (D.orientedState o p.1) hix
    have hTρ := hT.of_delete hρ hpo hqo hg hi' hfp hfq
    have hpu : o.out (D.resolveDart p.1 (D.orientedState o p.1) (partner o' u)) = false := by
      rw [resolveDart_partner ho', out_partner]
      exact hi
    have h2 := (hTρ.lt_iff hT'' (walk o' (skipPreimage p.1 S)).injective hIg hi₀' hi hpu).2
      (h' u ((ho' u).trans hi) (mem_skipPreimage.2 hiS) hov)
    rw [← resolveDart_partner ho']
    exact h2

end Smooth

end Descent

end FurtherProofs.RationalSurgery.LinkPoly
