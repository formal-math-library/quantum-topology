import Canon.Lemmas.LatticeConjectures.WalkerWang.Doubling.Graph
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Weight

/-!
# The curves on two copies of a graph with cut edges

The chords of plaquette curves give chords in both copies, and these close up to curves, each of
which passes the middle of some edge. A curve that runs along no cut edge is the same curve in
the first copy, from the same start.

## Main definitions

* `LatticeConjectures.Doubling.curves`: the curves on the two copies.
* `LatticeConjectures.Doubling.cleanPlaquette`: the plaquette of a curve in the first copy.

## Main results

* `LatticeConjectures.Doubling.loop_curves`: a curve that meets no cut edge keeps its loop.
-/

open Function CombinatorialMapB

namespace LatticeConjectures.Doubling

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P)
  (b : {dir : E → D // Γ.IsBranching dir}) (τ : E → Bool)

/-- A curve is clean when it runs along no cut edge. -/
def IsClean (p : P) : Prop :=
  ∀ x ∈ L.loop p, x.2.1 = false → τ (Γ.edge x.1) = false

/-- The points on the sides of the hexagons of the copies. -/
abbrev Point : Type u :=
  (map Γ b τ).SidePoint (midCount L.mid) (cornerCount L.corner)

/-- The chord at a point, in its copy. -/
def chordFun (x : Point L b τ) : Point L b τ :=
  point Γ b τ x.1.2 (L.chord (down Γ b τ x))

/-- Chords go both ways. -/
theorem involutive_chordFun : Involutive (chordFun L b τ) := fun x =>
  congrArg (point Γ b τ x.1.2) (L.chord_chord (down Γ b τ x))

/-- The chords as a permutation. -/
def chordPerm : Equiv.Perm (Point L b τ) :=
  (involutive_chordFun L b τ).toPerm

/-- The chord in a copy is the chord. -/
theorem chordPerm_point (i : Bool) (x : Γ.SidePoint L.mid L.corner) :
    chordPerm L b τ (point Γ b τ i x) = point Γ b τ i (L.chord x) :=
  rfl

/-- The next point along a curve of the copies. -/
def nextPerm : Equiv.Perm (Point L b τ) :=
  (chordPerm L b τ).trans (Involutive.toPerm joinPoint joinPoint_joinPoint)

/-- The chord turns the direction of the curves round. -/
theorem chord_conj :
    chordPerm L b τ * nextPerm L b τ * (chordPerm L b τ)⁻¹ = (nextPerm L b τ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (Equiv.ext fun x => ?_)
  have hinv : (chordPerm L b τ)⁻¹ = chordPerm L b τ := Equiv.ext fun x =>
    (Equiv.Perm.inv_eq_iff_eq).2 (involutive_chordFun L b τ x).symm
  rw [hinv]
  change chordFun L b τ (joinPoint (chordFun L b τ (chordFun L b τ
    (joinPoint (chordFun L b τ x))))) = x
  rw [involutive_chordFun L b τ _, joinPoint_joinPoint, involutive_chordFun L b τ x]

/-- Two points lie on one curve of the copies. -/
def SameCurve (x y : Point L b τ) : Prop :=
  (nextPerm L b τ).SameCycle x y ∨ (nextPerm L b τ).SameCycle x (chordPerm L b τ y)

/-- Turning both points round keeps the cycle. -/
theorem sameCycle_chord {x y : Point L b τ} (h : (nextPerm L b τ).SameCycle x y) :
    (nextPerm L b τ).SameCycle (chordPerm L b τ x) (chordPerm L b τ y) := by
  have h' := h.conj (g := chordPerm L b τ)
  rwa [chord_conj, Equiv.Perm.sameCycle_inv] at h'

/-- Lying on one curve is an equivalence. -/
def setoid : Setoid (Point L b τ) where
  r := SameCurve L b τ
  iseqv := by
    have hc : ∀ z, chordPerm L b τ (chordPerm L b τ z) = z := involutive_chordFun L b τ
    refine ⟨fun x => Or.inl (Equiv.Perm.SameCycle.refl _ x), ?_, ?_⟩
    · intro x y h
      rcases h with h | h
      · exact Or.inl h.symm
      · right
        have h' := sameCycle_chord L b τ h
        rw [hc] at h'
        exact h'.symm
    · intro x y z h h'
      rcases h with h | h <;> rcases h' with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (h.trans h')
      · exact Or.inr (h.trans (sameCycle_chord L b τ h'))
      · have h2 := sameCycle_chord L b τ h'
        rw [hc] at h2
        exact Or.inl (h.trans h2)

/-- The curves of the copies. -/
abbrev Plaquette : Type u :=
  Quotient (setoid L b τ)

/-- Iterates of the next point of a clean curve stay in the first copy. -/
theorem iterate_point_start {p : P} (hp : IsClean L τ p) (n : ℕ) :
    (nextPerm L b τ)^[n] (point Γ b τ false (L.start p)) =
      point Γ b τ false (L.next^[n] (L.start p)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply']
    change joinPoint (point Γ b τ false (L.chord (L.next^[n] (L.start p)))) = _
    generalize hy : L.chord (L.next^[n] (L.start p)) = y
    have hnext : L.next (L.next^[n] (L.start p)) = joinPoint y := by
      rw [PlaquetteCurves.next, hy]
    rw [hnext]
    cases hc : y.2.1
    · refine joinPoint_point_mid Γ b τ false hc ?_
      have hmem : joinPoint y ∈ L.loop p :=
        L.entersAt_iff_mem_loop.1 ⟨n + 1, by
          change L.next^[n + 1] (L.start p) = _
          rw [iterate_succ_apply', hnext]⟩
      have h := hp _ hmem (joinPoint_mid hc).2.1
      rwa [(joinPoint_mid hc).1, edge_flip_apply] at h
    · exact joinPoint_point_corner Γ b τ false hc

/-- Each curve of the copies passes the middle of an edge. -/
theorem exists_mid (q : Plaquette L b τ) :
    ∃ x : Point L b τ, x.2.1 = false ∧ (⟦x⟧ : Plaquette L b τ) = q := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  rw [← point_down Γ b τ x]
  generalize x.1.2 = i
  generalize down Γ b τ x = y
  have key : ∀ (m : ℕ) (y : Γ.SidePoint L.mid L.corner), (L.next^[m] y).2.1 = false →
      ∃ z : Point L b τ, z.2.1 = false ∧ (⟦z⟧ : Plaquette L b τ) = ⟦point Γ b τ i y⟧ := by
    intro m
    induction m with
    | zero => exact fun y hy => ⟨point Γ b τ i y, hy, rfl⟩
    | succ m ih =>
      intro y hy
      have hch : (⟦point Γ b τ i (L.chord y)⟧ : Plaquette L b τ) = ⟦point Γ b τ i y⟧ :=
        Quotient.sound (Or.inr (by
          rw [chordPerm_point]))
      cases hc : (L.chord y).2.1
      · exact ⟨point Γ b τ i (L.chord y), hc, hch⟩
      · obtain ⟨z, hz, hz'⟩ := ih (L.next y) (by rwa [iterate_succ_apply] at hy)
        refine ⟨z, hz, hz'.trans (Quotient.sound (Or.inl ?_)).symm⟩
        have hstep : nextPerm L b τ (point Γ b τ i y) = point Γ b τ i (L.next y) :=
          joinPoint_point_corner Γ b τ i hc
        exact ⟨1, by rw [zpow_one, hstep]⟩
  have hback : ∀ p n (z : Γ.SidePoint L.mid L.corner), L.next^[n] (L.start p) = z →
      ∃ m, L.next^[m] z = L.start p := by
    rintro p n _ rfl
    have hper := minimalPeriod_pos_of_mem_periodicPts
      (L.isCurveFamily.next_injective.mem_periodicPts (L.start p))
    refine ⟨minimalPeriod L.next (L.start p) * n - n, ?_⟩
    have hn : n ≤ minimalPeriod L.next (L.start p) * n := Nat.le_mul_of_pos_left n hper
    rw [← iterate_add_apply, Nat.sub_add_cancel hn, iterate_mul,
      iterate_fixed iterate_minimalPeriod]
  obtain ⟨p, ⟨n, hn | hn⟩, -⟩ := L.cover y
  · obtain ⟨m, hm⟩ := hback p n y hn
    exact key m y (by rw [hm, L.start_mid])
  · obtain ⟨m, hm⟩ := hback p n _ hn
    obtain ⟨z, hz, hz'⟩ := key m (L.chord y) (by rw [hm, L.start_mid])
    refine ⟨z, hz, hz'.trans (Quotient.sound (Or.inr ?_))⟩
    rw [chordPerm_point]

/-- Clean plaquettes with one curve in the copies are equal. -/
theorem eq_of_class_eq {p q : P} (hp : IsClean L τ p)
    (h : (⟦point Γ b τ false (L.start p)⟧ : Plaquette L b τ) =
      ⟦point Γ b τ false (L.start q)⟧) : p = q := by
  refine (L.cover (L.start q)).unique ?_ ⟨0, Or.inl rfl⟩
  rcases Quotient.exact h with h | h
  · obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [← Equiv.Perm.iterate_eq_pow, iterate_point_start L b τ hp] at hn
    exact ⟨n, Or.inl (point_injective Γ b τ false hn)⟩
  · obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [← Equiv.Perm.iterate_eq_pow, iterate_point_start L b τ hp, chordPerm_point] at hn
    exact ⟨n, Or.inr (point_injective Γ b τ false hn)⟩

/-- The plaquette of the copies of a curve in the first copy. -/
def cleanPlaquette (p : P) : Plaquette L b τ :=
  ⟦point Γ b τ false (L.start p)⟧

open Classical in
/-- Where a curve of the copies starts: a clean one where the curve does. -/
noncomputable def startPoint (q : Plaquette L b τ) : Point L b τ :=
  if h : ∃ p, IsClean L τ p ∧ cleanPlaquette L b τ p = q then
    point Γ b τ false (L.start h.choose)
  else (exists_mid L b τ q).choose

/-- A curve starts at one of its points, on a middle. -/
theorem startPoint_spec (q : Plaquette L b τ) :
    (startPoint L b τ q).2.1 = false ∧ (⟦startPoint L b τ q⟧ : Plaquette L b τ) = q := by
  unfold startPoint
  by_cases h : ∃ p, IsClean L τ p ∧ cleanPlaquette L b τ p = q
  · rw [dif_pos h]
    exact ⟨L.start_mid h.choose, h.choose_spec.2⟩
  · rw [dif_neg h]
    exact (exists_mid L b τ q).choose_spec

/-- A clean curve starts where it does. -/
theorem startPoint_cleanPlaquette {p : P} (hp : IsClean L τ p) :
    startPoint L b τ (cleanPlaquette L b τ p) = point Γ b τ false (L.start p) := by
  have h : ∃ p', IsClean L τ p' ∧ cleanPlaquette L b τ p' = cleanPlaquette L b τ p := ⟨p, hp, rfl⟩
  rw [startPoint, dif_pos h, eq_of_class_eq L b τ h.choose_spec.1 h.choose_spec.2]

/-- The curves on the two copies. -/
noncomputable abbrev curves : PlaquetteCurves (map Γ b τ) (Plaquette L b τ) where
  trivalent := isTrivalent_map Γ b τ L.trivalent
  mid := midCount L.mid
  corner := cornerCount L.corner
  chord := chordPerm L b τ
  start := startPoint L b τ
  chord_chord := involutive_chordFun L b τ
  chord_ne x h := L.chord_ne (down Γ b τ x) (congrArg (down Γ b τ) h)
  chord_vert x := Prod.ext (L.chord_vert (down Γ b τ x)) rfl
  chord_sheet x := L.chord_sheet (down Γ b τ x)
  noncrossing x z := by
    obtain ⟨i, u, rfl⟩ : ∃ i u, x = point Γ b τ i u := ⟨_, _, (point_down Γ b τ x).symm⟩
    obtain ⟨j, w, rfl⟩ : ∃ j w, z = point Γ b τ j w := ⟨_, _, (point_down Γ b τ z).symm⟩
    intro hv hs hne
    obtain rfl : j = i := congrArg Prod.snd hv
    rw [arcPosition_point, chordPerm_point, chordPerm_point, arcPosition_point, arcPosition_point]
    exact L.noncrossing u w (congrArg Prod.fst hv) hs fun e => hne (congrArg (point Γ b τ j) e)
  start_mid q := (startPoint_spec L b τ q).1
  cover x := by
    have hiff : ∀ q, (∃ n, (fun y => joinPoint (chordPerm L b τ y))^[n] (startPoint L b τ q) = x ∨
        (fun y => joinPoint (chordPerm L b τ y))^[n] (startPoint L b τ q) = chordPerm L b τ x) ↔
          q = ⟦x⟧ := by
      intro q
      have hf : (fun y => joinPoint (chordPerm L b τ y)) = ⇑(nextPerm L b τ) := rfl
      simp only [hf, Equiv.Perm.iterate_eq_pow]
      constructor
      · rintro ⟨n, h | h⟩ <;> rw [← (startPoint_spec L b τ q).2] <;> refine Quotient.sound ?_
        · exact Or.inl ⟨n, by rw [zpow_natCast, h]⟩
        · exact Or.inr ⟨n, by rw [zpow_natCast, h]⟩
      · intro hq
        rcases Quotient.exact ((startPoint_spec L b τ q).2.trans hq) with h | h
        · obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
          exact ⟨n, Or.inl hn⟩
        · obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
          exact ⟨n, Or.inr hn⟩
    exact ⟨⟦x⟧, (hiff _).2 rfl, fun q hq => (hiff q).1 hq⟩

/-- A clean curve keeps its loop, in the first copy. -/
theorem loop_curves {p : P} (hp : IsClean L τ p) :
    (curves L b τ).loop (cleanPlaquette L b τ p) = (L.loop p).map (point Γ b τ false) := by
  have hs : (curves L b τ).start (cleanPlaquette L b τ p) = point Γ b τ false (L.start p) :=
    startPoint_cleanPlaquette L b τ hp
  have hit : ∀ n, (curves L b τ).next^[n] (point Γ b τ false (L.start p)) =
      point Γ b τ false (L.next^[n] (L.start p)) := iterate_point_start L b τ hp
  have hper : minimalPeriod (curves L b τ).next (point Γ b τ false (L.start p)) =
      minimalPeriod L.next (L.start p) :=
    minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
      unfold IsPeriodicPt IsFixedPt
      rw [hit]
      exact (point_injective Γ b τ false).eq_iff
  refine List.ext_getElem ?_ fun n h1 h2 => ?_
  · unfold PlaquetteCurves.loop
    rw [hs, hper]
    exact (List.length_iterate ..).trans
      ((List.length_map _).trans (List.length_iterate ..)).symm
  · simp only [PlaquetteCurves.loop, startPoint_cleanPlaquette L b τ hp]
    refine (List.getElem_iterate ..).trans ((hit n).trans ?_)
    exact ((List.getElem_map _).trans (congrArg _ (List.getElem_iterate ..))).symm

end LatticeConjectures.Doubling
