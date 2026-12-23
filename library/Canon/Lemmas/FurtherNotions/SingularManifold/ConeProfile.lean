import Canon.Lemmas.FurtherNotions.SingularManifold.Distance
import Canon.Lemmas.FurtherNotions.SingularManifold.WallSlides

/-!
# The coordinates of the points of the cones

In coordinates the point at the distance `t` on a cone differs from the point of the wall beneath it
in one coordinate.

## Main results

* `ConeMaps.CollarSystem.slide_cone_eq`: near a deeper stratum the cones follow a change of the
  distance from it.
* `ConeMaps.CollarSystem.IsBody.profile_cone`: the coordinates of the points of a cone.
-/

open Bundle HigherBord Set Function

open scoped ContDiff Manifold Topology

namespace CobordismSingularities

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  {S : ConeMaps X M}

namespace ConeMaps.CollarSystem

/-- Near a deeper stratum the cones follow a change of the distance from it: the point over the
moved point of the stratum is the moved point. -/
theorem slide_cone_eq (hS : S.IsSingularManifold) (C : S.CollarSystem) {i i' : Fin k}
    {j : Fin (k + 1)} (h : (j : ℕ) ≤ i) (hi : i < i') {x : S.linkPoints i (linkIdx h)}
    (hs : C.height i' i.succ x.1.2 < 4 * C.a) {t s : ℝ} (h0 : 0 < t) (ht : t < 4 * C.a)
    (h0' : 0 < s) (hs' : s < 4 * C.a) {y : S.Stratum j}
    (hy : y.1 = S.cone i (t, .mk (linkIdx h) x)) :
    ∃ h', (C.slide i' j (s, y)).1 = S.cone i (t, .mk (linkIdx h)
      ⟨(x.1.1, C.slide i' i.succ (s, x.1.2)), h'⟩) := by
  let d : Fin (i' : ℕ) := ⟨i, hi⟩
  let l : Fin ((d : ℕ) + 1) := ⟨j, Nat.lt_succ_of_le h⟩
  have hw : ∀ {r} (x : S.Stratum i'.succ), r < 4 * C.a → r < S.width x.1 :=
    fun _ h => h.trans (C.lt_width _)
  obtain ⟨x₁, hx₁, e₁⟩ := C.exists_cone i' i.succ hi x.1.2 hs
  have hp := C.height_pos i' i.succ x.1.2
  obtain ⟨p, hm⟩ := (hS.hasLinkLabel (i := i') (j := d.succ) (y := x.1.2) hx₁ hp (hw _ hs)
    e₁).exists_mem_linkWall (i' := d) (j := l) (e' := x.1.1) x.2
  obtain ⟨q₁, H₁⟩ := hS.nested i' d l x₁.1.2 x₁.1.1 x.1.1 p x₁.2 hx₁ hm _ t hp (hw _ hs) h0.le
    (hw _ ht)
  obtain ⟨q₂, H₂⟩ := hS.nested i' d l x₁.1.2 x₁.1.1 x.1.1 p x₁.2 hx₁ hm s t h0' (hw _ hs') h0.le
    (hw _ ht)
  obtain ⟨q₃, H₃⟩ := H₁ x.1.2 e₁
  obtain ⟨q₄, H₄⟩ := H₂ (C.slide i' i.succ (s, x.1.2))
    (C.slide_eq (i := i') (j := i.succ) hi hx₁ hp hs h0' hs' e₁)
  have hy' := hy.trans H₃
  refine ⟨q₄, (C.slide_eq (h.trans hi.le) (hS.mem_openLinkPoints hp (hw _ hs)
    ((congrArg S.codim hy').symm.trans y.2)) hp hs h0' hs' hy').trans H₄.symm⟩

variable {C : S.CollarSystem} {β : ∀ c : Fin (k + 1), S.Stratum c → ℕ → ℝ} {r : ℕ}

/-- Moving the point of the link off the walls changes only radial coordinates. -/
theorem IsBody.exists_offWalls (hS : S.IsSingularManifold) (B : C.IsBody r β) {i : Fin k}
    {j : Fin (k + 1)} (h : (j : ℕ) ≤ i) {x : S.linkPoints i (linkIdx h)} {t : ℝ} (h0 : 0 < t)
    (ht : t < 4 * C.a) {y : S.Stratum j} (hy : y.1 = S.cone i (t, .mk (linkIdx h) x)) {c : ℕ}
    (hc : c ≤ i - j) :
    ∃ h', ∃ z : S.Stratum j,
      z.1 = S.cone i (t, .mk (linkIdx h) ⟨(C.offWalls c x.1.1, x.1.2), h'⟩) ∧
        ∀ q, k ≤ q → C.profile β j z q = C.profile β j y q := by
  have ha := C.pos
  induction c with
  | zero =>
    simp only [offWalls, mapFirst_zero]
    exact ⟨x.2, y, hy, fun q _ => rfl⟩
  | succ c ih =>
    obtain ⟨h', z, hz, hq⟩ := ih (by omega)
    have hc' : C.offWalls c x.1.1 c = x.1.1 c := if_neg (lt_irrefl c)
    have e1 : C.offWalls (c + 1) x.1.1 = update (C.offWalls c x.1.1) c (squeeze C.a (x.1.1 c)) :=
      mapFirst_succ _ _ _
    rcases le_or_gt C.a (x.1.1 c) with h1 | h1
    · rw [squeeze_of_le h1, ← hc', update_eq_self] at e1
      simp only [e1]
      exact ⟨h', z, hz, hq⟩
    · let i' : Fin k := ⟨i - 1 - c, by omega⟩
      have hi : i' < i := Fin.lt_def.2 (by simp only [i']; omega)
      have hj : (j : ℕ) ≤ i' := by simp only [i']; omega
      have hr : radialCoord i i' = c := by simp only [i', radialCoord]; omega
      have h2 : 0 ≤ x.1.1 c := nonneg_of_mem_linkVectors x.2 (by simp only; omega)
      have h3 := half_le_squeeze (a := C.a) h2
      obtain ⟨h4, h5⟩ := C.height_link i i' j hj hi _ (hS.mem_openLinkPoints h0
        (ht.trans (C.lt_width _)) ((congrArg S.codim hz).symm.trans z.2)) t h0 ht z hz
      simp only [hr, hc'] at h4 h5
      obtain ⟨h6, h7⟩ := (h5 (by linarith)).1 (squeeze C.a (x.1.1 c)) (by linarith)
        (by linarith [squeeze_lt h1])
      simp only [e1]
      exact ⟨h6, _, h7, fun q hq' => (B.profile_slide hj (h4.trans_le (min_le_of_left_le h1.le))
        (by linarith) (squeeze_lt h1).le (radialCoord_lt.trans_le hq').ne').trans (hq q hq')⟩

/-- Moving the point of the deeper stratum beneath along the collars changes only radial
coordinates. -/
theorem IsBody.exists_stretch (hS : S.IsSingularManifold) (B : C.IsBody r β) {i : Fin k}
    {j : Fin (k + 1)} (h : (j : ℕ) ≤ i) {x : S.linkPoints i (linkIdx h)} {t : ℝ} (h0 : 0 < t)
    (ht : t < 4 * C.a) {y : S.Stratum j} (hy : y.1 = S.cone i (t, .mk (linkIdx h) x))
    (hx : ∀ q < k - (i.succ : ℕ), 0 < stretch C.a (C.profile β i.succ x.1.2 q)) {c : ℕ}
    (hc : c ≤ k - (i.succ : ℕ)) :
    ∃ s : S.Stratum i.succ,
      C.profile β i.succ s = mapFirst (stretch C.a) c (C.profile β i.succ x.1.2) ∧
      ∃ h', ∃ z : S.Stratum j, z.1 = S.cone i (t, .mk (linkIdx h) ⟨(x.1.1, s), h'⟩) ∧
        ∀ q, k ≤ q → C.profile β j z q = C.profile β j y q := by
  have ha := C.pos
  induction c with
  | zero => exact ⟨x.1.2, (mapFirst_zero _ _).symm, x.2, y, hy, fun q _ => rfl⟩
  | succ c ih =>
    obtain ⟨s, hs, h', z, hz, hq⟩ := ih (by omega)
    have hc' : mapFirst (stretch C.a) c (C.profile β i.succ x.1.2) c =
      C.profile β i.succ x.1.2 c := if_neg (lt_irrefl c)
    have h2 := hx c (by omega)
    set τ := C.profile β i.succ x.1.2 c with hτ
    have e1 := mapFirst_succ (stretch C.a) c (C.profile β i.succ x.1.2)
    rw [← hs, ← hτ] at e1
    rw [← hs] at hc'
    rcases le_or_gt C.a τ with h1 | h1
    · rw [stretch_of_le h1, ← hc', update_eq_self] at e1
      exact ⟨s, e1.symm, h', z, hz, hq⟩
    · have hik : (i.succ : ℕ) = i + 1 := rfl
      let i' : Fin k := ⟨k - 1 - c, by omega⟩
      have hi : i < i' := Fin.lt_def.2 (by simp only [i']; omega)
      have hr : radialCoord k i' = c := by simp only [i', radialCoord]; omega
      have h3 : C.height i' i.succ s < C.a := by
        rw [← levelOff_lt_iff ha (by linarith), ← B.profile_radial (j := i.succ) hi, hr, hc']
        exact h1
      have h4 : stretch C.a τ < C.a := (min_le_left _ _).trans_lt h1
      obtain ⟨h5, h6, -⟩ := C.apply_cone i j h ⟨s⟩ _ (hS.mem_openLinkPoints h0
        (ht.trans (C.lt_width _)) ((congrArg S.codim hz).symm.trans z.2)) t h0 ht z hz
      have h7 := C.height_foot i' i j h hi ⟨s⟩ z (h5.trans_lt ht)
      rw [h6] at h7
      obtain ⟨h8, h9⟩ := slide_cone_eq hS C h hi (h3.trans (by linarith)) h0 ht h2
        (h4.trans (by linarith)) hz
      refine ⟨C.slide i' i.succ (stretch C.a τ, s), ?_, h8, _, h9, fun q hq' =>
        (B.profile_slide (h.trans hi.le) (h7.symm.trans_le h3.le) h2 h4.le
          (radialCoord_lt.trans_le hq').ne').trans (hq q hq')⟩
      rw [e1]
      funext q
      by_cases hqc : q = c
      · rw [hqc, update_self, ← hr, B.profile_radial (j := i.succ) hi,
          C.height_slide (j := i.succ) hi (by linarith) h2 (by linarith),
          levelOff_of_le ha (by linarith)]
      · rw [update_of_ne hqc]
        exact B.profile_slide (j := i.succ) hi h3.le h2 h4.le (hr ▸ hqc)

/-- In coordinates the point at the distance `t` on a cone differs from the point of the wall
beneath it in the radial coordinate. -/
theorem IsBody.profile_cone (hS : S.IsSingularManifold) (B : C.IsBody r β) {i : Fin k}
    {j : Fin (k + 1)} (h : (j : ℕ) ≤ i) {x : S.linkPoints i (linkIdx h)}
    (hx : x ∈ S.openLinkPoints i (linkIdx h)) {v : S.Stratum i.succ}
    (hv : C.profile β i.succ x.1.2 =
      mapFirst (stretch C.a) (k - (i.succ : ℕ)) (C.profile β i.succ v))
    (hq : (C.offWalls (i - j) x.1.1, v) ∈ S.linkPoints i (linkIdx h)) {w y : S.Stratum j}
    (hw : w.1 = S.cone i (C.a / 2, .mk (linkIdx h) ⟨_, hq⟩)) {t : ℝ} (h0 : 0 < t) (ht : t < C.a)
    (hy : y.1 = S.cone i (t, .mk (linkIdx h) x)) :
    C.profile β j y =
      update (mapFirst (stretch C.a) (k - j) (C.profile β j w)) (radialCoord k i) t := by
  have ha := C.pos
  have ht4 : t < 4 * C.a := by linarith
  have hik : (i.succ : ℕ) = i + 1 := rfl
  have hpos : ∀ q < k - (i.succ : ℕ), 0 < stretch C.a (C.profile β i.succ v q) := fun q hq => by
    have e1 : C.profile β i.succ x.1.2 q = stretch C.a (C.profile β i.succ v q) :=
      (congrFun hv q).trans (if_pos hq)
    let i' : Fin k := ⟨k - 1 - q, by omega⟩
    have hr : radialCoord k i' = q := by simp only [i', radialCoord]; omega
    rw [← e1, ← hr, B.profile_radial (j := i.succ) (i := i') (by simp only [i']; omega)]
    exact levelOff_pos ha (C.height_pos _ _ _)
  obtain ⟨s, hs, h1, z, hz, hzq⟩ := B.exists_stretch hS h (half_pos ha) (by linarith) hw hpos le_rfl
  obtain rfl : s = x.1.2 := (B.isProfile i.succ).injective
    (funext fun p : Fin r => congrFun (hs.trans hv.symm) p)
  obtain ⟨h2, z', hz', hzq'⟩ := B.exists_offWalls hS h h0 ht4 hy le_rfl
  have hzo := hS.mem_openLinkPoints h0 (ht4.trans (C.lt_width _))
    ((congrArg S.codim hz').symm.trans z'.2)
  -- the coordinates of the blocks
  have hfar : ∀ q, k ≤ q → C.profile β j y q = C.profile β j w q := fun q hq => by
    have e : z = C.slide i j (C.a / 2, z') := Subtype.ext
      (hz.trans (C.slide_eq h hzo h0 ht4 (half_pos ha) (by linarith) hz').symm)
    rw [← hzq q hq, ← hzq' q hq, e, B.profile_slide h ((C.height_eq h hzo h0 ht4
      hz').trans_le ht.le) (half_pos ha) (half_le_self ha.le) (radialCoord_lt.trans_le hq).ne']
  have hwo : (⟨(C.offWalls (i - j) x.1.1, v), hq⟩ : S.linkPoints i (linkIdx h)) ∈
      S.openLinkPoints i (linkIdx h) :=
    offWalls_mem_openLinkPoints h (fun q hq => nonneg_of_mem_linkVectors x.2 hq) hq
  obtain ⟨hy1, hy2, -⟩ := C.apply_cone i j h ⟨v⟩ x hx t h0 ht4 y hy
  obtain ⟨hw1, hw2, -⟩ := C.apply_cone i j h ⟨v⟩ _ hwo _ (half_pos ha) (by linarith) w hw
  funext q
  rcases le_or_gt k q with hkq | hkq
  · rw [hfar q hkq, update_of_ne (radialCoord_lt.trans_le hkq).ne']
    exact (if_neg (by omega)).symm
  rcases le_or_gt (k - j) q with hjq | hjq
  · have h3 : q ∉ stratumCoords k j := by
      rintro (h | h)
      · omega
      · exact absurd h.1 (by omega)
    have h4 : q ≠ radialCoord k i := fun e => by
      have := radialCoord_lt_sub h
      omega
    rw [B.profile_eq_zero h3, update_of_ne h4]
    exact ((if_neg (by omega)).trans (B.profile_eq_zero h3)).symm
  obtain ⟨i', rfl⟩ : ∃ i' : Fin k, q = radialCoord k i' :=
    ⟨⟨k - 1 - q, by omega⟩, by simp only [radialCoord]; omega⟩
  have hj : (j : ℕ) ≤ i' := by
    simp only [radialCoord] at hjq
    omega
  have hne : i' ≠ i → update (mapFirst (stretch C.a) (k - j) (C.profile β j w)) (radialCoord k i) t
      (radialCoord k i') = stretch C.a (levelOff C.a (C.height i' j w)) := fun hne => by
    rw [update_of_ne fun e => hne (eq_of_radialCoord_eq e), mapFirst, if_pos hjq,
      B.profile_radial hj]
  rw [B.profile_radial hj]
  rcases lt_trichotomy i' i with hi | rfl | hi
  · have h3 : C.offWalls (i - j) x.1.1 (radialCoord i i') =
        squeeze C.a (x.1.1 (radialCoord i i')) :=
      if_pos (radialCoord_lt_sub (k := i) (i := ⟨i', hi⟩) hj)
    rw [hne hi.ne, (C.height_link i i' j hj hi x hx t h0 ht4 y hy).1,
      (C.height_link i i' j hj hi _ hwo _ (half_pos ha) (by linarith) w hw).1]
    simp only [h3]
    rcases le_total (x.1.1 (radialCoord i i')) C.a with h4 | h4
    · have h5 : squeeze C.a (x.1.1 (radialCoord i i')) ≤ C.a := max_le h4 (by linarith)
      rw [min_eq_left (by linarith), min_eq_left (by linarith), levelOff_of_le ha (by linarith),
        levelOff_of_le ha (by linarith), stretch_squeeze]
    · rw [squeeze_of_le h4, stretch_of_le ((le_levelOff_iff ha (by linarith)).2
        (le_min h4 (by linarith)))]
  · rw [update_self, hy1, levelOff_of_le ha (by linarith)]
  · have h3 := C.height_foot i' i j h hi ⟨v⟩ y (hy1.trans_lt ht4)
    have h4 := C.height_foot i' i j h hi ⟨v⟩ w (hw1.trans_lt (by linarith))
    have h5 := (congrFun hv (radialCoord k i')).trans (if_pos (radialCoord_lt_sub hi))
    rw [B.profile_radial (j := i.succ) hi, B.profile_radial (j := i.succ) hi] at h5
    rw [hne hi.ne', ← h3, ← h4, hy2, hw2, h5]

end ConeMaps.CollarSystem

end CobordismSingularities
