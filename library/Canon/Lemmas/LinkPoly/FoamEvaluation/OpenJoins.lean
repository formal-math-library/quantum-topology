/-
The circles of an open foam whose paths join neighbouring events.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.EventJoins
import Canon.Lemmas.LinkPoly.FoamEvaluation.EventPaths

/-!
# Open circles from joined events

At the two planes of a coloured slab foam the references join the points of equal numbers in two
lists of events.  If the paths of its arcs join the events of the two levels without crossing, the
parity of its circles is given by the gauges of the lists and the pairs with the down first.

* `GlFoam.eventsAt`: a list of events in a plane.
* `GlFoam.arcCircleCount_of_range`: circles depend on the set of arcs only.
* `GlFoam.SlabFoam.even_openCircleCount_join`: the parity.
-/

namespace GlFoam

/-- The events in the plane of height `z`. -/
def eventsAt (z : ℝ) (L : List (Bool × (ℝ × ℝ))) : List (Bool × ((ℝ × ℝ) × ℝ)) :=
  L.map fun x => (x.1, (x.2, z))

/-- Systems with the same set of arcs, none repeated, have the same circles. -/
theorem arcCircleCount_of_range {V E E' : Type*} {s t : E → V} {s' t' : E' → V}
    (h : Function.Injective fun e => (s e, t e)) (h' : Function.Injective fun e => (s' e, t' e))
    (hrange : Set.range (fun e => (s e, t e)) = Set.range fun e => (s' e, t' e)) :
    arcCircleCount s t = arcCircleCount s' t' := by
  let φ : E ≃ E' := (Equiv.ofInjective _ h).trans
    ((Equiv.setCongr hrange).trans (Equiv.ofInjective _ h').symm)
  have hφ : ∀ e, (s' (φ e), t' (φ e)) = (s e, t e) := fun e => by
    show (fun e => (s' e, t' e)) (φ e) = _
    simp only [φ, Equiv.trans_apply]
    exact Equiv.apply_ofInjective_symm h' _
  exact (arcCircleCount_congr φ Function.injective_id (fun e => congrArg Prod.fst (hφ e))
    fun e => congrArg Prod.snd (hφ e)).symm

namespace SlabFoam

variable {Γ Γ' : PlaneWeb} {N : ℕ} {i j : Fin N} {W : SlabFoam Γ Γ'}
  {y : Colouring N W.toFoam} {R : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop}
  {R₀ R₁ : Finset ((ℝ × ℝ) × (ℝ × ℝ))} {L₀ L₁ : List (Bool × (ℝ × ℝ))} {e : ℤ}

/-- **Circles of joined events.** -/
theorem even_openCircleCount_join (hb : FoamBetween.IsFillable (W.bottomPigments y))
    (ht : FoamBetween.IsFillable (W.topPigments y))
    (h₀ : IsLevelReference R₀ (y.startsAt i j 0) (y.endsAt i j 0))
    (h₁ : IsLevelReference R₁ (y.endsAt i j 1) (y.startsAt i j 1))
    (hR₀ : R₀ = ((eventPoints true L₀).zip (eventPoints false L₀)).toFinset)
    (hR₁ : R₁ = ((eventPoints true L₁).zip (eventPoints false L₁)).toFinset)
    (hb₀ : eventExcess L₀ = 0) (hb₁ : eventExcess L₁ = 0)
    (hn₀ : ∀ up, (eventPoints up L₀).Nodup) (hn₁ : ∀ up, (eventPoints up L₁).Nodup)
    (hR : HasArcs y i j R)
    (hexit : ∀ a b, R a b → ∃ w, (w.2 = 0 ∨ w.2 = 1) ∧ Relation.EqvGen R a w)
    (hjoin : IsEventJoin (Relation.EqvGen R) (eventsAt 1 L₁ ++ turnEvents (eventsAt 0 L₀)) e) :
    Even ((y.openCircleCount i j R₀ R₁ : ℤ) + R₀.card + (eventPoints true L₁).length +
      eventGauge 0 L₁ + eventGauge 0 L₀ + e) := by
  have hl₀ : (eventPoints true L₀).length = (eventPoints false L₀).length := by
    simp only [eventExcess] at hb₀
    omega
  have hl₁ : (eventPoints true L₁).length = (eventPoints false L₁).length := by
    simp only [eventExcess] at hb₁
    omega
  set L := eventsAt 1 L₁ ++ turnEvents (eventsAt 0 L₀) with hL
  set U := eventPoints true L with hU
  set D := eventPoints false L with hD
  have hU' : U = (eventPoints true L₁).map (fun p => (p, (1 : ℝ))) ++
      ((eventPoints false L₀).map fun p => (p, (0 : ℝ))).reverse := by
    rw [hU, hL, eventPoints_append, eventPoints_turnEvents, eventsAt, eventsAt,
      eventPoints_map (fun p : ℝ × ℝ => (p, (1 : ℝ))),
      eventPoints_map (fun p : ℝ × ℝ => (p, (0 : ℝ)))]
    rfl
  have hD' : D = (eventPoints false L₁).map (fun p => (p, (1 : ℝ))) ++
      ((eventPoints true L₀).map fun p => (p, (0 : ℝ))).reverse := by
    rw [hD, hL, eventPoints_append, eventPoints_turnEvents, eventsAt, eventsAt,
      eventPoints_map (fun p : ℝ × ℝ => (p, (1 : ℝ))),
      eventPoints_map (fun p : ℝ × ℝ => (p, (0 : ℝ)))]
    rfl
  obtain ⟨n, hu⟩ : ∃ n, U.length = n := ⟨_, rfl⟩
  have hd : D.length = n := by
    rw [← hu, hU', hD']
    simp [hl₀, hl₁]
  -- the sets of the points
  have m₀ : ∀ p, (p ∈ y.startsAt i j 0 ↔ p ∈ eventPoints true L₀) ∧
      (p ∈ y.endsAt i j 0 ↔ p ∈ eventPoints false L₀) := fun p => by
    rw [h₀.mem_up, h₀.mem_down, hR₀]
    constructor
    · conv_rhs => rw [← List.map_fst_zip hl₀.le]
      simp
    · conv_rhs => rw [← List.map_snd_zip hl₀.ge]
      simp
  have m₁ : ∀ p, (p ∈ y.endsAt i j 1 ↔ p ∈ eventPoints true L₁) ∧
      (p ∈ y.startsAt i j 1 ↔ p ∈ eventPoints false L₁) := fun p => by
    rw [h₁.mem_up, h₁.mem_down, hR₁]
    constructor
    · conv_rhs => rw [← List.map_fst_zip hl₁.le]
      simp
    · conv_rhs => rw [← List.map_snd_zip hl₁.ge]
      simp
  have hstarts : ∀ v : (ℝ × ℝ) × ℝ, v ∈ D ↔
      (v.2 = 0 ∧ v.1 ∈ y.startsAt i j 0) ∨ (v.2 = 1 ∧ v.1 ∈ y.startsAt i j 1) := by
    rintro ⟨p, z⟩
    simp only [hD', List.mem_append, List.mem_reverse, List.mem_map, Prod.mk.injEq, (m₀ p).1,
      (m₁ p).2]
    constructor
    · rintro (⟨q, hq, rfl, rfl⟩ | ⟨q, hq, rfl, rfl⟩)
      exacts [Or.inr ⟨rfl, hq⟩, Or.inl ⟨rfl, hq⟩]
    · rintro (⟨rfl, hq⟩ | ⟨rfl, hq⟩)
      exacts [Or.inr ⟨p, hq, rfl, rfl⟩, Or.inl ⟨p, hq, rfl, rfl⟩]
  have hends : ∀ v : (ℝ × ℝ) × ℝ, v ∈ U ↔
      (v.2 = 0 ∧ v.1 ∈ y.endsAt i j 0) ∨ (v.2 = 1 ∧ v.1 ∈ y.endsAt i j 1) := by
    rintro ⟨p, z⟩
    simp only [hU', List.mem_append, List.mem_reverse, List.mem_map, Prod.mk.injEq, (m₀ p).2,
      (m₁ p).1]
    constructor
    · rintro (⟨q, hq, rfl, rfl⟩ | ⟨q, hq, rfl, rfl⟩)
      exacts [Or.inr ⟨rfl, hq⟩, Or.inl ⟨rfl, hq⟩]
    · rintro (⟨rfl, hq⟩ | ⟨rfl, hq⟩)
      exacts [Or.inr ⟨p, hq, rfl, rfl⟩, Or.inl ⟨p, hq, rfl, rfl⟩]
  have hplane : ∀ z : ℝ, Function.Injective fun p : ℝ × ℝ => (p, z) := fun z p q e =>
    congrArg Prod.fst e
  have hnd : ∀ b b₀, b₀ = (!b) →
      ((eventPoints b L₁).map (fun p => (p, (1 : ℝ))) ++
        ((eventPoints b₀ L₀).map fun p => (p, (0 : ℝ))).reverse).Nodup := by
    rintro b _ rfl
    refine List.nodup_append.2
      ⟨(hn₁ b).map (hplane 1), List.nodup_reverse.2 ((hn₀ _).map (hplane 0)), ?_⟩
    intro x hx x' hx' exx
    simp only [List.mem_map, List.mem_reverse] at hx hx'
    obtain ⟨p, -, rfl⟩ := hx
    obtain ⟨q, -, rfl⟩ := hx'
    exact one_ne_zero (congrArg Prod.snd exx)
  have hUnd : U.Nodup := hU' ▸ hnd true false rfl
  have hDnd : D.Nodup := hD' ▸ hnd false true rfl
  let u : Fin n → (ℝ × ℝ) × ℝ := fun k => U[(k : ℕ)]'(hu ▸ k.isLt)
  let d : Fin n → (ℝ × ℝ) × ℝ := fun k => D[(k : ℕ)]'(hd ▸ k.isLt)
  have hui : Function.Injective u := fun a b e => Fin.ext ((hUnd.getElem_inj_iff).1 e)
  have hdi : Function.Injective d := fun a b e => Fin.ext ((hDnd.getElem_inj_iff).1 e)
  have hud : ∀ a b, u a ≠ d b := fun a b e => by
    have hm := List.getElem_mem (l := U) (hu ▸ a.isLt : (a : ℕ) < U.length)
    have hm' := List.getElem_mem (l := D) (hd ▸ b.isLt : (b : ℕ) < D.length)
    rw [show U[(a : ℕ)]'(hu ▸ a.isLt) = D[(b : ℕ)]'(hd ▸ b.isLt) from e, hends] at hm
    rw [hstarts] at hm'
    rcases hm with ⟨z, hp⟩ | ⟨z, hp⟩ <;> rcases hm' with ⟨z', hp'⟩ | ⟨z', hp'⟩
    · exact Set.disjoint_left.1 (disjoint_startsAt_endsAt W y i j (Or.inl rfl)) hp' hp
    · exact zero_ne_one (z.symm.trans z')
    · exact zero_ne_one (z'.symm.trans z)
    · exact Set.disjoint_left.1 (disjoint_startsAt_endsAt W y i j (Or.inr rfl)) hp' hp
  have hurange : ∀ v, (∃ k, u k = v) ↔ v ∈ U := fun v =>
    ⟨fun ⟨k, hk⟩ => hk ▸ List.getElem_mem _, fun hv => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      exact ⟨⟨k, hu ▸ hk⟩, rfl⟩⟩
  have hdrange : ∀ v, (∃ k, d k = v) ↔ v ∈ D := fun v =>
    ⟨fun ⟨k, hk⟩ => hk ▸ List.getElem_mem _, fun hv => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      exact ⟨⟨k, hd ▸ hk⟩, rfl⟩⟩
  obtain ⟨π, hπ, hsign⟩ := hjoin.exists_perm (fun _ _ => .symm _ _) n hu hd
  have hcount := openCircleCount_eq_paths hb ht h₀ h₁ hR hexit (P := Fin n) (sP := d)
    (tP := u ∘ π) hdi hπ (fun v => (hdrange v).trans (hstarts v))
    (fun v => (π.exists_congr_left.trans (by simp)).trans ((hurange v).trans (hends v)))
  -- the references are those by number
  have hrefs : arcCircleCount
      (Sum.elim d (Sum.elim (fun r : ↥R₀ => (r.1.2, (0 : ℝ))) fun r : ↥R₁ => (r.1.1, 1)))
      (Sum.elim (u ∘ π) (Sum.elim (fun r : ↥R₀ => (r.1.1, (0 : ℝ))) fun r : ↥R₁ => (r.1.2, 1))) =
      arcCircleCount (Sum.elim d u) (Sum.elim (u ∘ π) d) := by
    have hzip : ∀ v w, (v, w) ∈ U.zip D ↔
        (∃ r ∈ R₀, ((r.2, (0 : ℝ)), (r.1, (0 : ℝ))) = (v, w)) ∨
        ∃ r ∈ R₁, ((r.1, (1 : ℝ)), (r.2, (1 : ℝ))) = (v, w) := by
      intro v w
      have hrev : (eventPoints false L₀).reverse.zip (eventPoints true L₀).reverse =
          ((eventPoints false L₀).zip (eventPoints true L₀)).reverse := by
        refine (List.zip_of_prod ?_ ?_).symm
        · rw [List.map_reverse, List.map_fst_zip hl₀.ge]
        · rw [List.map_reverse, List.map_snd_zip hl₀.le]
      rw [hU', hD', List.zip_append (by simp [hl₁]), List.mem_append, ← List.map_reverse,
        ← List.map_reverse, List.zip_map, List.zip_map, hrev]
      simp only [List.mem_map, List.mem_reverse, hR₀, hR₁, List.mem_toFinset]
      rw [← List.zip_swap (eventPoints true L₀) (eventPoints false L₀)]
      simp only [List.mem_map]
      constructor
      · rintro (⟨r, hr, h⟩ | ⟨_, ⟨r, hr, rfl⟩, h⟩)
        exacts [Or.inr ⟨r, hr, h⟩, Or.inl ⟨r, hr, h⟩]
      · rintro (⟨r, hr, h⟩ | ⟨r, hr, h⟩)
        exacts [Or.inr ⟨_, ⟨r, hr, rfl⟩, h⟩, Or.inl ⟨r, hr, h⟩]
    have hpair : ∀ v w, (∃ k, u k = v ∧ d k = w) ↔ (v, w) ∈ U.zip D := fun v w => by
      rw [List.mem_iff_getElem]
      constructor
      · rintro ⟨k, rfl, rfl⟩
        exact ⟨k, by simp [hu, hd, k.isLt], List.getElem_zip⟩
      · rintro ⟨k, hk, h⟩
        simp only [List.length_zip, hu, hd, min_self] at hk
        rw [List.getElem_zip, Prod.mk.injEq] at h
        exact ⟨⟨k, hk⟩, h⟩
    refine arcCircleCount_of_range ?_ ?_ ?_
    · rintro (a | ⟨a, ha⟩ | ⟨a, ha⟩) (b | ⟨b, hb⟩ | ⟨b, hb⟩) eab <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Function.comp_apply] at eab
      · rw [hdi eab.1]
      · obtain ⟨k, hk, -⟩ := (hpair _ _).2 ((hzip _ _).2 (Or.inl ⟨b, hb, rfl⟩))
        exact absurd (hk.trans eab.1.symm) (hud k a)
      · obtain ⟨k, hk, -⟩ := (hpair _ _).2 ((hzip _ _).2 (Or.inr ⟨b, hb, rfl⟩))
        exact absurd (hk.trans eab.1.symm) (hud k a)
      · obtain ⟨k, hk, -⟩ := (hpair _ _).2 ((hzip _ _).2 (Or.inl ⟨a, ha, rfl⟩))
        exact absurd (hk.trans eab.1) (hud k b)
      · obtain rfl : a = b := Prod.ext eab.2.1 eab.1.1
        rfl
      · exact absurd eab.1.2 zero_ne_one
      · obtain ⟨k, hk, -⟩ := (hpair _ _).2 ((hzip _ _).2 (Or.inr ⟨a, ha, rfl⟩))
        exact absurd (hk.trans eab.1) (hud k b)
      · exact absurd eab.1.2 one_ne_zero
      · obtain rfl : a = b := Prod.ext eab.1.1 eab.2.1
        rfl
    · rintro (a | a) (b | b) eab <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Function.comp_apply] at eab
      · rw [hdi eab.1]
      · exact absurd eab.1.symm (hud b a)
      · exact absurd eab.1 (hud a b)
      · rw [hui eab.1]
    · ext ⟨v, w⟩
      simp only [Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq,
        Subtype.exists, exists_prop, Function.comp_apply]
      have key : (∃ k, u k = v ∧ d k = w) ↔ _ := (hpair v w).trans (hzip v w)
      simp only [Prod.mk.injEq] at key
      rw [key]
  rw [hrefs] at hcount
  have hpar := even_circles_numbered hui hdi hud π
  rw [← hcount, hsign, Fintype.card_fin, Int.negOnePow_eq_one_iff] at hpar
  have hgauge : eventGauge 0 L = eventGauge 0 L₁ + eventGauge 0 L₀ := by
    have hx₀ : eventExcess (eventsAt 0 L₀) = 0 := by
      simpa [eventExcess, eventsAt, eventPoints_map (fun p : ℝ × ℝ => (p, (0 : ℝ)))] using hb₀
    have hx₁ : eventExcess (eventsAt 1 L₁) = 0 := by
      simpa [eventExcess, eventsAt, eventPoints_map (fun p : ℝ × ℝ => (p, (1 : ℝ)))] using hb₁
    rw [hL, eventGauge_append, hx₁, zero_add, eventGauge_turnEvents hx₀, eventsAt, eventsAt,
      eventGauge_map (fun p : ℝ × ℝ => (p, (1 : ℝ))),
      eventGauge_map (fun p : ℝ × ℝ => (p, (0 : ℝ)))]
  have hn : n = (eventPoints true L₁).length + R₀.card := by
    rw [← hu, hU', hR₀, List.toFinset_card_of_nodup]
    · simp [hl₀]
    · exact List.Nodup.of_map Prod.fst (by rw [List.map_fst_zip hl₀.le]; exact hn₀ true)
  have hiff : Even ((y.openCircleCount i j R₀ R₁ : ℤ) + n) ↔ Even (eventGauge 0 L + e) := by
    rw [← hpar]
    exact_mod_cast Iff.rfl
  rw [hgauge, hn] at hiff
  push_cast at hiff
  have : ∀ a b : ℤ, (Even a ↔ Even b) → Even (a + b) := fun a b hab => by
    rw [Int.even_add]
    exact hab
  convert this _ _ hiff using 1
  ring

end SlabFoam

end GlFoam
