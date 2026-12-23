import Canon.Lemmas.BarNatan.SaddleCut
import Canon.Lemmas.BarNatan.SubstAssoc

/-!
# Closed curves through a window

Two arcs cross a window with four ends, and arcs outside join the ends to each other or to other
points. The closed curves that arise are counted from the arcs outside at the ends of the two arcs.

## Main result

* `Published3.Links.MovieSteps.card_closedCurve`
-/

open BarNatan

namespace Published3.Links.MovieSteps

variable {Z : Type*} {a : Fin 4 ⊕ Z → Fin 4 ⊕ Z} (ha : Function.Involutive a)
  (hne : ∀ x, a x ≠ x) {τ : Fin 4 → Fin 4} (hτ : Function.Involutive τ) (hτ' : ∀ q, τ q ≠ q)
  {p r : Fin 4}

include ha hne hτ' in
/-- If the arcs outside at the two ends of an arc in the window lead to the two other ends, then all
arcs outside at the window join ends. -/
theorem isLeft_of_isLeft (h₀ : (a (Sum.inl p)).isLeft) (h₁ : (a (Sum.inl (τ p))).isLeft)
    (h : a (Sum.inl p) ≠ Sum.inl (τ p)) (q : Fin 4) : (a (Sum.inl q)).isLeft := by
  obtain ⟨u, hu⟩ := Sum.isLeft_iff.1 h₀
  obtain ⟨v, hv⟩ := Sum.isLeft_iff.1 h₁
  have hu' : a (Sum.inl u) = Sum.inl p := by rw [← hu, ha]
  have hv' : a (Sum.inl v) = Sum.inl (τ p) := by rw [← hv, ha]
  have key : ∀ p t u v q : Fin 4, t ≠ p → u ≠ p → u ≠ t → v ≠ p → v ≠ t → u ≠ v →
      q = p ∨ q = t ∨ q = u ∨ q = v := by decide
  rcases key p (τ p) u v q (hτ' p) (fun e => hne _ (e ▸ hu)) (fun e => h (e ▸ hu))
    (fun e => h (by rw [← hv', e])) (fun e => hne _ (e ▸ hv))
    (fun e => hτ' p (Sum.inl_injective (ha.injective (hv.trans (e ▸ hu.symm))))) with
    rfl | rfl | rfl | rfl
  exacts [h₀, h₁, by rw [hu']; rfl, by rw [hv']; rfl]

/-- The curve through an arc whose two ends are joined by a seam. -/
theorem eq_or_eq_of_curveSetoid {Y : Type*} [Finite Y] {a b : Y → Y} (ha : Function.Involutive a)
    (hb : Function.Involutive b) {x y : Y} (h : a x = b x) (hy : (curveSetoid ha hb).r x y) :
    y = x ∨ y = a x := by
  refine (curveSetoid_eq_of_forall ha hb (fun y => y = x ∨ y = a x) (fun z => propext ?_)
    (fun z => propext ?_) hy).mp (.inl rfl)
  · rw [ha.eq_iff, ha.injective.eq_iff]
    exact or_comm
  · rw [hb.eq_iff, h, hb.injective.eq_iff]
    exact or_comm

variable [Fintype Z] [DecidableEq Z]

include hne hτ' in
/-- The closed curves that pass through a window along the arcs at the ends `p` and `r`: each of the
two arcs may be closed up by an arc outside, or both together by two arcs outside. -/
theorem card_closedCurve (hr : r ≠ p) (hr' : r ≠ τ p) :
    Fintype.card (ClosedCurve ha (windowSeam_involutive (D := Z) hτ)) =
      (if a (Sum.inl p) = Sum.inl (τ p) then 1 else 0) +
        (if a (Sum.inl r) = Sum.inl (τ r) then 1 else 0) +
        if (a (Sum.inl p)).isLeft ∧ (a (Sum.inl (τ p))).isLeft ∧ a (Sum.inl p) ≠ Sum.inl (τ p)
          then 1 else 0 := by
  have hb := windowSeam_involutive (D := Z) hτ
  -- the arcs of the window that represent closed curves
  let P : Bool → Prop := fun x => if x then a (Sum.inl r) = Sum.inl (τ r) else
    (a (Sum.inl p)).isLeft ∧ (a (Sum.inl (τ p))).isLeft
  have hcurve : ∀ q, a (Sum.inl q) = Sum.inl (τ q) → ∀ y, (curveSetoid ha hb).r (Sum.inl q) y →
      y = Sum.inl q ∨ y = Sum.inl (τ q) := fun q hq y hy => by
    rw [← hq]
    exact eq_or_eq_of_curveSetoid ha hb hq hy
  have hseam : ∀ q, windowSeam τ (Sum.inl q : Fin 4 ⊕ Z) ≠ Sum.inl q := fun q h =>
    hτ' q (Sum.inl_injective h)
  have hclosed : ∀ x, P x → ∀ y,
      (curveSetoid ha hb).r (Sum.inl (if x then r else p)) y → windowSeam τ y ≠ y := by
    rintro (_ | _) hx y hy
    · by_cases h : a (Sum.inl p) = Sum.inl (τ p)
      · obtain rfl | rfl := hcurve p h y hy
        exacts [hseam _, hseam _]
      have hl := isLeft_of_isLeft ha hne hτ' hx.1 hx.2 h
      obtain ⟨q, rfl⟩ : ∃ q, y = Sum.inl q := Sum.isLeft_iff.1 <|
        (curveSetoid_eq_of_forall ha hb Sum.isLeft (fun z => by
          rcases z with q | d
          · exact hl q
          · rcases h : a (Sum.inr d) with q | d'
            · have := hl q
              rw [← h, ha] at this
              exact absurd this Bool.false_ne_true
            · rfl) (fun z => by rcases z with q | d <;> rfl) hy).symm
      exact hseam q
    · obtain rfl | rfl := hcurve r hx y hy
      exacts [hseam _, hseam _]
  let F : {x // P x} → ClosedCurve ha hb := fun x => ClosedCurve.ofPoint ha hb _ (hclosed x.1 x.2)
  have hF : Function.Bijective F := by
    have hn : P true → ¬(curveSetoid ha hb).r (Sum.inl r) (Sum.inl p) := fun h h' => by
      obtain h | h := hcurve r h _ h'
      · exact hr (Sum.inl_injective h).symm
      · exact hr' (by rw [Sum.inl_injective h, hτ])
    refine ⟨?_, fun c => ?_⟩
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
      have h' := (ClosedCurve.ofPoint_eq_iff ha hb _ _).1 h
      cases x <;> cases y
      exacts [rfl, absurd ((curveSetoid ha hb).symm h') (hn hy), absurd h' (hn hx), rfl]
    · obtain ⟨z, hz, rfl⟩ := c.exists_ofPoint
      have hl : ∀ {y}, (curveSetoid ha hb).r z y → ∃ q, y = Sum.inl q := fun {y} hy => by
        rcases y with q | d
        exacts [⟨q, rfl⟩, absurd rfl (hz _ hy)]
      have harc : ∀ {y}, (curveSetoid ha hb).r z y → (curveSetoid ha hb).r z (a y) := fun hy =>
        (curveSetoid ha hb).trans hy (curveSetoid_apply_arc ha hb _)
      have hturn : ∀ {q}, (curveSetoid ha hb).r z (Sum.inl q) →
          (curveSetoid ha hb).r z (Sum.inl (τ q)) := fun hy =>
        (curveSetoid ha hb).trans hy (curveSetoid_apply_seam ha hb _)
      have key : ∀ p t r t' q : Fin 4, t ≠ p → r ≠ p → r ≠ t → t' ≠ r → t' ≠ p → t' ≠ t →
          q = p ∨ q = t ∨ q = r ∨ q = t' := by decide
      have hends := fun q => key p (τ p) r (τ r) q (hτ' p) hr hr' (hτ' r)
        (fun h => hr' (by rw [← h, hτ])) fun h => hr (hτ.injective h)
      by_cases h₀ : (curveSetoid ha hb).r z (Sum.inl p)
      · exact ⟨⟨false, Sum.isLeft_iff.2 (hl (harc h₀)), Sum.isLeft_iff.2 (hl (harc (hturn h₀)))⟩,
          (ClosedCurve.ofPoint_eq_iff ha hb _ _).2 ((curveSetoid ha hb).symm h₀)⟩
      have h₀' : ¬(curveSetoid ha hb).r z (Sum.inl (τ p)) := fun h => h₀ (hτ p ▸ hturn h)
      have hmem : (curveSetoid ha hb).r z (Sum.inl r) := by
        obtain ⟨q, hq⟩ := hl ((curveSetoid ha hb).refl z)
        have h := (curveSetoid ha hb).refl z
        nth_rw 2 [hq] at h
        obtain rfl | rfl | rfl | rfl := hends q
        exacts [absurd h h₀, absurd h h₀', h, hτ r ▸ hturn h]
      obtain ⟨v, hv⟩ := hl (harc hmem)
      have h := harc hmem
      rw [hv] at h
      obtain rfl | rfl | rfl | rfl := hends v
      · exact absurd h h₀
      · exact absurd h h₀'
      · exact absurd hv (hne _)
      · exact ⟨⟨true, hv⟩, (ClosedCurve.ofPoint_eq_iff ha hb _ _).2
          ((curveSetoid ha hb).symm hmem)⟩
  classical
  rw [← Fintype.card_congr (Equiv.ofBijective F hF), Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_bool]
  change (if a (Sum.inl r) = Sum.inl (τ r) then 1 else 0) +
    (if (a (Sum.inl p)).isLeft ∧ (a (Sum.inl (τ p))).isLeft then 1 else 0) = _
  by_cases h : a (Sum.inl p) = Sum.inl (τ p)
  · have h' : a (Sum.inl (τ p)) = Sum.inl p := by rw [← h, ha]
    simp [h, h', add_comm]
  · simp [h]

end Published3.Links.MovieSteps
