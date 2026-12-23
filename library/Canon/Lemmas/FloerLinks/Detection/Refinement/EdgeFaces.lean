/-
Lemmas only: the sheets round an edge and the signs that the sectors there see.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefineBalanced
import Canon.Lemmas.FloerLinks.Detection.Tongue.Sampled

/-!
# Sheets round an edge

At the first end of an edge the faces of the octants ahead that lie through the edge are its four
squares.  Two such faces of one acute sector are turned against each other, so they show the
sector the same side exactly when they enter the boundary at the edge with opposite signs.  Hence
a square alone with its sign at an edge has one sign on each of its sides and the other sectors
there see both; where all squares have one sign every sector sees both.

## Main results

* `FloerLinks.Detection.status_eq_iff_of_edgeTurn_ne`: sides and signs at an edge.
* `FloerLinks.Detection.status_eq_of_alone`: beside a square alone with its sign.
* `FloerLinks.Detection.sameSector_of_one_status`: a sector of one side is beside that square.
-/

open Grid.Cubical

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace IsExposed SameSector IsAcuteAt)

variable {ι : Type*} {sq : ι → Square} {τ : ι → ℤˣ} {P : Plane} {v : Vertex}

/-- The turn of a face of an octant round an edge. -/
def edgeTurn (P : Plane) (q : Bool) (o : Lattice.Octant) : Bool :=
  o.side (sidePlane P q) == (q == o.side (sidePlane P !q))

/-- An octant is given by its three sides at an edge. -/
theorem octant_ext_sidePlane {o o' : Lattice.Octant} (hP : o.side P = o'.side P) (q : Bool)
    (h₁ : o.side (sidePlane P q) = o'.side (sidePlane P q))
    (h₂ : o.side (sidePlane P !q) = o'.side (sidePlane P !q)) : o = o' := by
  obtain ⟨a, b, c⟩ := o
  obtain ⟨a', b', c'⟩ := o'
  cases P <;> cases q <;> simp_all [Lattice.Octant.side, sidePlane]

/-- The side planes differ from each other and from the plane across the edge. -/
theorem sidePlane_ne (P : Plane) (q : Bool) :
    sidePlane P q ≠ P ∧ sidePlane P q ≠ sidePlane P !q := by
  cases P <;> cases q <;> simp [sidePlane]

/-- A face ahead through the edge is one of its four squares. -/
theorem octantFace_eq_edgeSquare (o : Lattice.Octant) (hP : o.side P = true) (q : Bool) :
    octantFace v o (sidePlane P q) = edgeSquare P v q (!o.side (sidePlane P !q)) := by
  obtain ⟨a, b, c⟩ := o
  cases P <;> cases q <;> cases a <;> cases b <;> cases c <;>
    simp [octantFace, edgeSquare, sidePlane, backStep, Lattice.Octant.side, Plane.normal] at hP ⊢

/-- The sign of a square at an edge from the side it shows to an octant. -/
theorem edgeSign_eq_of_octantFace {o : Lattice.Octant} (hP : o.side P = true) {q : Bool} {t : ι}
    (h : sq t = octantFace v o (sidePlane P q)) :
    edgeSign sq τ t v (P.normal.translate v) =
      if (o.side (sidePlane P q) == (sq t).negSide (τ t)) = edgeTurn P q o then 1 else -1 := by
  rw [octantFace_eq_edgeSquare o hP] at h
  simp only [edgeSign, h, Lattice.boundary_edgeSquare, edgeTurn]
  rcases Int.units_eq_one_or (τ t) with e | e <;> rw [e] <;>
    cases P <;> cases q <;>
    simp [Square.negSide, edgeSquare, sidePlane, Plane.orientation] <;>
    cases o.side .xy <;> cases o.side .xz <;> cases o.side .yz <;> simp

/-- The sign of a square at an edge is a sign. -/
theorem edgeSign_eq_one_or {t : ι} {u w : Vertex} (h : edgeSign sq τ t u w ≠ 0) :
    edgeSign sq τ t u w = 1 ∨ edgeSign sq τ t u w = -1 := by
  have key : ∀ (P : Plane) (a : Vertex), (sq t).boundary a (P.normal.translate a) ≠ 0 →
      edgeSign sq τ t a (P.normal.translate a) = 1 ∨
        edgeSign sq τ t a (P.normal.translate a) = -1 := fun P a hne => by
    obtain ⟨q, b, e⟩ := exists_edgeSquare hne
    rw [edgeSign, ← e, Lattice.boundary_edgeSquare]
    rcases Int.units_eq_one_or (τ t) with e | e <;> rw [e] <;> cases P <;> cases q <;> cases b <;>
      simp [sidePlane, Plane.orientation]
  have hb := right_ne_zero_of_mul h
  obtain ⟨P, rfl | rfl⟩ := exists_axis_of_adjacent (adjacent_of_boundary_ne_zero hb)
  · exact key P u hb
  · rw [boundary_swap, neg_ne_zero] at hb
    simp only [edgeSign] at key ⊢
    rw [boundary_swap (sq t) w]
    rcases key P w hb with e | e <;> simp [mul_neg, e]

/-- A square on an edge is a face ahead of an octant at its first end. -/
theorem exists_octant_of_edgeSign {t : ι} (h : edgeSign sq τ t v (P.normal.translate v) ≠ 0) :
    ∃ o q, o.side P = true ∧ sq t = octantFace v o (sidePlane P q) := by
  obtain ⟨q, b, e⟩ := exists_edgeSquare (right_ne_zero_of_mul h)
  refine ⟨Lattice.edgeOctant P q b, q, ?_, e.symm.trans (Lattice.edgeSquare_eq_octantFace P v q b)⟩
  cases P <;> cases q <;> cases b <;> rfl

/-- **Sides and signs at an edge.**  Two faces turned against each other show the same side
exactly when their signs are opposite. -/
theorem status_eq_iff_of_edgeTurn_ne {o o' : Lattice.Octant} (hP : o.side P = true)
    (hP' : o'.side P = true) {q q' : Bool} {t t' : ι} (h : sq t = octantFace v o (sidePlane P q))
    (h' : sq t' = octantFace v o' (sidePlane P q')) (hne : edgeTurn P q o ≠ edgeTurn P q' o') :
    (o.side (sidePlane P q) == (sq t).negSide (τ t)) =
        (o'.side (sidePlane P q') == (sq t').negSide (τ t')) ↔
      edgeSign sq τ t' v (P.normal.translate v) = -edgeSign sq τ t v (P.normal.translate v) := by
  rw [edgeSign_eq_of_octantFace hP h, edgeSign_eq_of_octantFace hP' h']
  revert hne
  cases edgeTurn P q o <;> cases edgeTurn P q' o' <;>
    cases (o.side (sidePlane P q) == (sq t).negSide (τ t)) <;>
    cases (o'.side (sidePlane P q') == (sq t').negSide (τ t')) <;> simp

/-- **Faces of an acute sector at an edge are turned against each other.** -/
theorem eq_or_edgeTurn_ne {sheets : Set Square} (hac : IsAcuteAt sheets v) {o o' : Lattice.Octant}
    (hs : SameSector sheets v o o') (hP : o.side P = true) (hP' : o'.side P = true) {q q' : Bool}
    (he : IsExposed sheets v o (sidePlane P q)) (he' : IsExposed sheets v o' (sidePlane P q')) :
    (o' = o ∧ q' = q) ∨ edgeTurn P q o ≠ edgeTurn P q' o' := by
  rcases Bool.eq_or_eq_not q' q with rfl | rfl
  · have hx := hac o o' _ hs he he'
    by_cases hy : o.side (sidePlane P !q') = o'.side (sidePlane P !q')
    · exact .inl ⟨(octant_ext_sidePlane (hP.trans hP'.symm) q' hx hy).symm, rfl⟩
    · refine .inr ?_
      simp only [edgeTurn, ← hx]
      revert hy
      cases q' <;> cases o.side (sidePlane P _) <;> cases o.side (sidePlane P _) <;>
        cases o'.side (sidePlane P _) <;> simp
  · refine .inr fun e => ?_
    simp only [edgeTurn, Bool.not_not] at e
    by_cases hy : o.side (sidePlane P !q) = o'.side (sidePlane P !q)
    · -- only the side across the first face differs
      have hx : o.side (sidePlane P q) ≠ o'.side (sidePlane P q) := fun hx => by
        rw [← hx, ← hy] at e
        revert e
        cases q <;> cases o.side (sidePlane P _) <;> cases o.side (sidePlane P _) <;> simp
      have ho : o' = o.flip (sidePlane P q) := octant_ext_sidePlane
        (by rw [hP', Lattice.Octant.side_flip_of_ne _ (sidePlane_ne P q).1.symm, hP]) q
        (by rw [Lattice.Octant.side_flip_self]; revert hx; cases o.side _ <;> cases o'.side _ <;> simp)
        (by rw [Lattice.Octant.side_flip_of_ne _ (sidePlane_ne P q).2.symm, hy])
      subst ho
      exact hx (hac o _ _ hs he (Lattice.isExposed_flip_iff.2 he))
    · -- only the side across the second face differs
      have hx : o.side (sidePlane P q) = o'.side (sidePlane P q) := by
        revert e hy
        cases q <;> cases o.side (sidePlane P _) <;> cases o.side (sidePlane P _) <;>
          cases o'.side (sidePlane P _) <;> cases o'.side (sidePlane P _) <;> simp
      have ho : o = o'.flip (sidePlane P !q) := octant_ext_sidePlane
        (by rw [hP, Lattice.Octant.side_flip_of_ne _ (sidePlane_ne P !q).1.symm, hP']) q
        (by rw [Lattice.Octant.side_flip_of_ne _ (sidePlane_ne P q).2, hx])
        (by rw [Lattice.Octant.side_flip_self]; revert hy; cases o.side _ <;> cases o'.side _ <;> simp)
      subst ho
      exact hy (hac _ o' _ hs (Lattice.isExposed_flip_iff.2 he') he')

/-- **Beside a square alone with its sign** every face of the sector shows its side. -/
theorem status_eq_of_alone (hsq : Function.Injective sq) (hac : IsAcuteAt (Set.range sq) v)
    {t t' : ι}
    (halone : ∀ r, r ≠ t → edgeSign sq τ r v (P.normal.translate v) ≠ 0 →
      edgeSign sq τ r v (P.normal.translate v) = -edgeSign sq τ t v (P.normal.translate v))
    {o o' : Lattice.Octant} (hP : o.side P = true) (hP' : o'.side P = true) {q q' : Bool}
    (h : sq t = octantFace v o (sidePlane P q)) (h' : sq t' = octantFace v o' (sidePlane P q'))
    (hs : SameSector (Set.range sq) v o o') :
    (o'.side (sidePlane P q') == (sq t').negSide (τ t')) =
      (o.side (sidePlane P q) == (sq t).negSide (τ t)) := by
  rcases eq_or_edgeTurn_ne hac hs hP hP' ⟨t, h⟩ ⟨t', h'⟩ with ⟨rfl, rfl⟩ | hne
  · obtain rfl : t' = t := hsq (h'.trans h.symm)
    rfl
  · refine ((status_eq_iff_of_edgeTurn_ne hP hP' h h' hne).2 (halone t' (fun e => hne ?_) ?_)).symm
    · subst e
      have e₁ := edgeSign_eq_of_octantFace (τ := τ) hP h
      have e₂ := edgeSign_eq_of_octantFace (τ := τ) hP' h'
      have e₃ := h.symm.trans h'
      obtain rfl : q = q' := by
        have := congrArg Square.plane e₃
        revert this
        cases P <;> cases q <;> cases q' <;> simp [octantFace, sidePlane]
      rw [hac o o' _ hs ⟨t', h⟩ ⟨t', h'⟩] at e₁
      rw [e₁] at e₂
      revert e₂
      cases (o'.side (sidePlane P q) == (sq t').negSide (τ t')) <;> cases edgeTurn P q o <;>
        cases edgeTurn P q o' <;> simp
    · rw [edgeSign_eq_of_octantFace hP' h']
      split_ifs <;> simp

/-- **A sector at an edge has a face of each turn.** -/
theorem exists_turn {t : ι} (ht : edgeSign sq τ t v (P.normal.translate v) ≠ 0) {o : Lattice.Octant}
    (hP : o.side P = true) (d : Bool) :
    ∃ a q r, a.side P = true ∧ SameSector (Set.range sq) v o a ∧
      sq r = octantFace v a (sidePlane P q) ∧ edgeTurn P q a = d := by
  by_contra hn
  push Not at hn
  -- the next octant across the face of that turn
  let f : Lattice.Octant → Lattice.Octant := fun a =>
    if edgeTurn P true a = d then a.flip (sidePlane P true) else a.flip (sidePlane P false)
  have hstep : ∀ a : Lattice.Octant, a.side P = true → SameSector (Set.range sq) v o a →
      (f a).side P = true ∧ SameSector (Set.range sq) v o (f a) := by
    intro a ha hs
    have key : ∀ q, edgeTurn P q a = d →
        SameSector (Set.range sq) v o (a.flip (sidePlane P q)) := fun q hq =>
      hs.trans (SameSector.flip fun ⟨r, hr⟩ => hn a q r ha hs hr hq)
    have hside : ∀ q, (a.flip (sidePlane P q)).side P = true := fun q => by
      rw [Lattice.Octant.side_flip_of_ne a (sidePlane_ne P q).1.symm, ha]
    simp only [f]
    split_ifs with h
    · exact ⟨hside _, key _ h⟩
    · refine ⟨hside _, key false ?_⟩
      revert h
      simp only [edgeTurn, Bool.not_true, Bool.not_false]
      cases d <;> cases a.side (sidePlane P true) <;> cases a.side (sidePlane P false) <;> simp
  have hall : ∀ a : Lattice.Octant, a.side P = true → SameSector (Set.range sq) v o a := by
    intro a ha
    have h₁ := hstep o hP .refl
    have h₂ := hstep _ h₁.1 h₁.2
    have h₃ := hstep _ h₂.1 h₂.2
    have hcover : a = o ∨ a = f o ∨ a = f (f o) ∨ a = f (f (f o)) := by
      obtain ⟨o₁, o₂, o₃⟩ := o
      obtain ⟨a₁, a₂, a₃⟩ := a
      simp only [f]
      cases P <;> cases d <;> cases o₁ <;> cases o₂ <;> cases o₃ <;>
        cases a₁ <;> cases a₂ <;> cases a₃ <;>
        simp [edgeTurn, Lattice.Octant.side, Lattice.Octant.flip, sidePlane] at hP ha ⊢
    rcases hcover with rfl | rfl | rfl | rfl
    exacts [.refl, h₁.2, h₂.2, h₃.2]
  obtain ⟨a, q, ha, e⟩ := exists_octant_of_edgeSign ht
  have ha' : (a.flip (sidePlane P q)).side P = true := by
    rw [Lattice.Octant.side_flip_of_ne a (sidePlane_ne P q).1.symm, ha]
  have h₁ := hn a q t ha (hall _ ha) e
  have h₂ := hn _ q t ha' (hall _ ha') (by rw [Lattice.octantFace_flip]; exact e)
  revert h₁ h₂
  simp only [edgeTurn, Lattice.Octant.side_flip_self,
    Lattice.Octant.side_flip_of_ne a (sidePlane_ne P q).2.symm]
  cases d <;> cases a.side (sidePlane P q) <;> cases (q == a.side (sidePlane P !q)) <;> simp

/-- Faces of one side in a sector and of different turns have opposite signs. -/
theorem exists_opposite_of_one_status {t : ι}
    (ht : edgeSign sq τ t v (P.normal.translate v) ≠ 0) {o : Lattice.Octant}
    (hP : o.side P = true) {b : Bool}
    (hb : ∀ a q r, a.side P = true → SameSector (Set.range sq) v o a →
      sq r = octantFace v a (sidePlane P q) →
        (a.side (sidePlane P q) == (sq r).negSide (τ r)) = b) :
    ∃ a q r a' q' r', a.side P = true ∧ a'.side P = true ∧ SameSector (Set.range sq) v o a ∧
      SameSector (Set.range sq) v o a' ∧ sq r = octantFace v a (sidePlane P q) ∧
      sq r' = octantFace v a' (sidePlane P q') ∧
      edgeSign sq τ r v (P.normal.translate v) ≠ 0 ∧
      edgeSign sq τ r' v (P.normal.translate v) =
        -edgeSign sq τ r v (P.normal.translate v) := by
  obtain ⟨a, q, r, ha, hs, e, hd⟩ := exists_turn ht hP true
  obtain ⟨a', q', r', ha', hs', e', hd'⟩ := exists_turn ht hP false
  refine ⟨a, q, r, a', q', r', ha, ha', hs, hs', e, e', ?_,
    (status_eq_iff_of_edgeTurn_ne ha ha' e e' (by rw [hd, hd']; decide)).1
      ((hb a q r ha hs e).trans (hb a' q' r' ha' hs' e').symm)⟩
  rw [edgeSign_eq_of_octantFace ha e]
  split_ifs <;> simp

/-- **A sector of one side is beside the square alone with its sign.** -/
theorem sameSector_of_one_status {t : ι}
    (ht : edgeSign sq τ t v (P.normal.translate v) ≠ 0)
    (halone : ∀ r, r ≠ t → edgeSign sq τ r v (P.normal.translate v) ≠ 0 →
      edgeSign sq τ r v (P.normal.translate v) = -edgeSign sq τ t v (P.normal.translate v))
    {a o : Lattice.Octant} (ha : a.side P = true) (hP : o.side P = true) {q : Bool}
    (h : sq t = octantFace v a (sidePlane P q)) {b : Bool}
    (hb : ∀ a q r, a.side P = true → SameSector (Set.range sq) v o a →
      sq r = octantFace v a (sidePlane P q) →
        (a.side (sidePlane P q) == (sq r).negSide (τ r)) = b) :
    SameSector (Set.range sq) v o a ∨ SameSector (Set.range sq) v o (a.flip (sidePlane P q)) := by
  obtain ⟨a₁, q₁, r₁, a₂, q₂, r₂, ha₁, ha₂, hs₁, hs₂, e₁, e₂, hr₁, hopp⟩ :=
    exists_opposite_of_one_status ht hP hb
  obtain ⟨c, p, hc, hs, e⟩ : ∃ c p, c.side P = true ∧ SameSector (Set.range sq) v o c ∧
      sq t = octantFace v c (sidePlane P p) := by
    by_cases h₁ : r₁ = t
    · exact ⟨a₁, q₁, ha₁, hs₁, h₁ ▸ e₁⟩
    · by_cases h₂ : r₂ = t
      · exact ⟨a₂, q₂, ha₂, hs₂, h₂ ▸ e₂⟩
      · have := halone r₁ h₁ hr₁
        have := halone r₂ h₂ (by omega)
        omega
  have he := h.symm.trans e
  rw [octantFace_eq_edgeSquare a ha, octantFace_eq_edgeSquare c hc] at he
  have he := edgeSquare_injective (a₁ := (q, !a.side (sidePlane P !q)))
    (a₂ := (p, !c.side (sidePlane P !p))) he
  simp only [Prod.mk.injEq, Bool.not_inj_iff] at he
  obtain ⟨rfl, hy⟩ := he
  by_cases hx : a.side (sidePlane P q) = c.side (sidePlane P q)
  · exact .inl ((octant_ext_sidePlane (ha.trans hc.symm) q hx hy).symm ▸ hs)
  · refine .inr (?_ : SameSector _ v o (a.flip (sidePlane P q)))
    rw [show a.flip (sidePlane P q) = c from octant_ext_sidePlane
      (by rw [Lattice.Octant.side_flip_of_ne a (sidePlane_ne P q).1.symm, ha, hc]) q
      (by rw [Lattice.Octant.side_flip_self]; revert hx; cases a.side _ <;> cases c.side _ <;> simp)
      (by rw [Lattice.Octant.side_flip_of_ne a (sidePlane_ne P q).2.symm, hy])]
    exact hs

/-- An edge off the curve has a square alone with its sign. -/
theorem exists_alone {u w : Vertex} {t r r' : ι} (hr : edgeSign sq τ r u w ≠ 0)
    (hr' : edgeSign sq τ r' u w = -edgeSign sq τ r u w) (ht : edgeSign sq τ t u w ≠ 0)
    (hall : ∀ e, edgeSign sq τ e u w ≠ 0 → e ≠ r → e ≠ r' →
      ∀ e', edgeSign sq τ e' u w ≠ 0 → e' = r ∨ e' = r' ∨ e' = e) :
    ∃ t₀, edgeSign sq τ t₀ u w ≠ 0 ∧ ∀ e, e ≠ t₀ → edgeSign sq τ e u w ≠ 0 →
      edgeSign sq τ e u w = -edgeSign sq τ t₀ u w := by
  by_cases h : ∃ e, e ≠ r ∧ edgeSign sq τ e u w = edgeSign sq τ r u w
  · obtain ⟨e, her, he⟩ := h
    have her' : e ≠ r' := fun h => by
      rw [h, hr'] at he
      omega
    refine ⟨r', by omega, fun e' he' h' => ?_⟩
    rcases hall e (he ▸ hr) her her' e' h' with rfl | rfl | rfl
    · omega
    · exact absurd rfl he'
    · omega
  · push Not at h
    refine ⟨r, hr, fun e he h' => ?_⟩
    rcases edgeSign_eq_one_or h' with e₁ | e₁ <;> rcases edgeSign_eq_one_or hr with e₂ | e₂ <;>
      have := h e he <;> omega

end FloerLinks.Detection
