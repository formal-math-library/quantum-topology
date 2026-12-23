/-
Dots on the two bundles of a band site pass the steps of a turnback exactly.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PassClasses
import Canon.Lemmas.FoamCategories.Kirby.Windows.InnerDots

/-!
# Dots at the cut

A dot at a point below or above the middle stage, on one of the two bundles, passes maps of
windows away from that stage.  At the cut the two bundles are straight below and above, so the
dot is one at an end of the window of three stages, and the isomorphisms between two such windows
can be chosen at all shifts of the middle stage so that they pass it exactly.

## Main definitions

* `FoamCat.TangleMarking.passPoint`: a point of the two bundles in a state of the way.
* `FoamCat.TangleMarking.IsBandSite.IsDotPass`: families that pass the dots of the site.

## Main results

* `FoamCat.PassRows.exists_dotFamily`, `FoamCat.PassRows.exists_dotLifts`: the isomorphisms at
  the cut.
* `FoamCat.TangleMarking.IsBandSite.exists_passDot`: the dots.
* `FoamCat.TangleMarking.IsBandSite.IsDotPass.comp`: composites.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

namespace PassRows

variable {R R' : PassRows} (hR : R.Valid) (hR' : R'.Valid)
  (hl : stackPieces R.lowLeft R.highLeft = stackPieces R'.lowLeft R'.highLeft)
  (hr : stackPieces R.lowRight R.highRight = stackPieces R'.lowRight R'.highRight)
  {a b a' b' : ℕ} {k : Type} [Field k] {β : List PlanarPiece}

include hR

/-- A strand of the two bundles runs straight through the row below. -/
theorem Valid.strandAfter_low {p : ℕ} (hp : p < a + b) :
    strandAfter (sideWord (R.low a b)) ((sideBottoms R.lowLeft).sum + p) =
      some ((sideTops R.lowLeft).sum + p) := by
  obtain ⟨s, -⟩ := hR.sides a b 0 0
  have hc : ∀ z ∈ R.low a b, wordCrossings z.2 = 0 := fun z hz => by
    simp only [low, List.mem_append, List.mem_cons] at hz
    rcases hz with hz | rfl | rfl | hz
    exacts [hR.planarLow z (List.mem_append_left _ hz), rfl, rfl,
      hR.planarLow z (List.mem_append_right _ hz)]
  rcases Nat.lt_or_ge p a with h | h
  · have e := strandAfter_sideWord s hc (P := R.lowLeft.length) (n := a) (w := []) (x := p) (y := p)
      (by simp [low]) h rfl
    simpa [low, sideBottoms, sideTops, List.take_append] using e
  · have e := strandAfter_sideWord s hc (P := R.lowLeft.length + 1) (n := b) (w := [])
      (x := p - a) (y := p - a)
      (by simp [low]) (by omega) rfl
    simpa [low, sideBottoms, sideTops, List.take_append, List.take_of_length_le, wordAfter,
      show a + (p - a) = p by omega, Nat.add_assoc] using e

/-- A strand of the two bundles runs straight through the row above. -/
theorem Valid.strandAfter_high {p : ℕ} (hp : p < a' + b') :
    strandAfter (sideWord (R.high a' b')) ((sideTops R.lowLeft).sum + p) =
      some ((sideTops R.highLeft).sum + p) := by
  obtain ⟨-, s⟩ := hR.sides 0 0 a' b'
  have hc : ∀ z ∈ R.high a' b', wordCrossings z.2 = 0 := fun z hz => by
    simp only [high, List.mem_append, List.mem_cons] at hz
    rcases hz with hz | rfl | rfl | hz
    exacts [hR.planarHigh z (List.mem_append_left _ hz), rfl, rfl,
      hR.planarHigh z (List.mem_append_right _ hz)]
  have hle := hR.leftEq
  simp only [sideBottoms] at hle
  rcases Nat.lt_or_ge p a' with h | h
  · have e := strandAfter_sideWord s hc (P := R.highLeft.length) (n := a') (w := []) (x := p)
      (y := p) (by simp [high]) h rfl
    simpa [high, sideBottoms, sideTops, List.take_append, ← hle] using e
  · have e := strandAfter_sideWord s hc (P := R.highLeft.length + 1) (n := b') (w := [])
      (x := p - a') (y := p - a')
      (by simp [high]) (by omega) rfl
    simpa [high, sideBottoms, sideTops, List.take_append, List.take_of_length_le, wordAfter, ← hle,
      show a' + (p - a') = p by omega, Nat.add_assoc] using e

include hR' hl hr

/-- **The isomorphisms at the cut at all shifts of the middle stage**, exact on the dots of the
two bundles. -/
theorem exists_dotFamily (hβ : IsPlanarWord (a + b) (a' + b') β) {m c : ℕ}
    (hm : (sideBottoms (R.low a b)).sum = m) (hc : (sideTops (R.high a' b')).sum = c)
    (hx qx hy hz qz : ℤ)
    (hu : wordAfter m (sideWord (R.low a b)) = (sideTops (R.low a b)).sum)
    (hv : wordAfter (sideBottoms (R.high a' b')).sum (sideWord (R.high a' b')) = c)
    (hu' : wordAfter m (sideWord (R'.low a b)) = (sideTops (R'.low a b)).sum)
    (hv' : wordAfter (sideBottoms (R'.high a' b')).sum (sideWord (R'.high a' b')) = c) :
    ∃ G : ∀ g, towerArrow k m
        [(hx, qx, sideWord (R.low a b)), (hy, g, R.middle β), (hz, qz, sideWord (R.high a' b'))]
        (towerAfter_triple hx hy hz hu (hR.planar_middle hβ).after hv qx g qz) ⟶
      towerArrow k m [(hx, qx, sideWord (R'.low a b)), (hy, g, R'.middle β),
          (hz, qz, sideWord (R'.high a' b'))]
        (towerAfter_triple hx hy hz hu' (hR'.planar_middle hβ).after hv' qx g qz),
      (∀ g, IsIso (G g)) ∧
      ∀ {P : ℕ ⊕ ℕ}, Sum.elim (· < a + b) (· < a' + b') P → ∀ {p p'},
        IsPointAt (m := (sideTops (R.low a b)).sum) (c := (sideBottoms (R.high a' b')).sum)
          (Sum.map ((sideTops R.lowLeft).sum + ·) ((sideTops R.lowLeft).sum + ·) P) p →
        IsPointAt (m := (sideTops (R'.low a b)).sum) (c := (sideBottoms (R'.high a' b')).sum)
          (Sum.map ((sideTops R'.lowLeft).sum + ·) ((sideTops R'.lowLeft).sum + ·) P) p' → ∀ g,
        innerDot hx hy hz hu (hR.planar_middle hβ).after hv qx g qz p ≫ G (g + 2) =
          G g ≫ innerDot hx hy hz hu' (hR'.planar_middle hβ).after hv' qx g qz p' := by
  obtain ⟨G₀, hG₀⟩ := exists_iso hR hR' hl hr hm hβ (hx := hx) (h := hy) (hz := hz) (qx := qx)
    (g := 0) (qz := qz) (k := k) rfl rfl
    (towerAfter_triple hx hy hz hu (hR.planar_middle hβ).after hv qx 0 qz)
    (towerAfter_triple hx hy hz hu' (hR'.planar_middle hβ).after hv' qx 0 qz)
  obtain ⟨G, hG, hdot⟩ := exists_innerFamily hx hy hz hu (hR.planar_middle hβ).after hv hu'
    (hR'.planar_middle hβ).after hv' qx qz G₀
  refine ⟨G, hG, fun {P} hP {p p'} hp hp' g => ?_⟩
  obtain ⟨s₁, s₂⟩ := hR.sides a b a' b'
  obtain ⟨s₁', s₂'⟩ := hR'.sides a b a' b'
  have f₁ := hm ▸ (fits_sideWord s₁).1
  have f₁' : Fits m (sideWord (R'.low a b)) := by
    have := (fits_sideWord s₁').1
    rwa [(outer_eq hR hR' hl hr a b a' b').1, hm] at this
  have el := sideBottoms_stack hR.leftEq
  have el' := sideBottoms_stack hR'.leftEq
  rw [← hl] at el'
  have hbot : (sideBottoms R.lowLeft).sum = (sideBottoms R'.lowLeft).sum :=
    congrArg List.sum (el.1.symm.trans el'.1)
  have htop : (sideTops R.highLeft).sum = (sideTops R'.highLeft).sum :=
    congrArg List.sum (el.2.symm.trans el'.2)
  rcases P with q | q
  · have hq : q < a + b := hP
    have hb : (sideBottoms R.lowLeft).sum + q < m := by
      rw [← hm]
      simp [low, sideBottoms]
      omega
    have ht : (sideTops R.lowLeft).sum + q < (sideTops (R.low a b)).sum := by
      simp [low, sideTops, wordAfter]
      omega
    have ht' : (sideTops R'.lowLeft).sum + q < (sideTops (R'.low a b)).sum := by
      simp [low, sideTops, wordAfter]
      omega
    obtain rfl := hp.unique (isPointAt_below ht)
    obtain rfl := hp'.unique (isPointAt_below ht')
    exact hdot
      (leavesAt_strandAfter_below hx hy hz hu (hR.planar_middle hβ).after hv f₁ hb ht
        (hR.strandAfter_low hq))
      (leavesAt_strandAfter_below hx hy hz hu' (hR'.planar_middle hβ).after hv' f₁' hb ht'
        (by rw [hbot]; exact hR'.strandAfter_low hq)) g
  · have hq : q < a' + b' := hP
    have hc' : (sideTops R.highLeft).sum + q < c := by
      rw [← hc]
      simp [high, sideTops, wordAfter]
      omega
    have hl₁ := hR.leftEq
    have hl₂ := hR'.leftEq
    simp only [sideBottoms] at hl₁ hl₂
    have ht : (sideTops R.lowLeft).sum + q < (sideBottoms (R.high a' b')).sum := by
      simp [high, sideBottoms, hl₁]
      omega
    have ht' : (sideTops R'.lowLeft).sum + q < (sideBottoms (R'.high a' b')).sum := by
      simp [high, sideBottoms, hl₂]
      omega
    obtain rfl := hp.unique (isPointAt_above ht)
    obtain rfl := hp'.unique (isPointAt_above ht')
    exact hdot
      (leavesAt_strandAfter_above hx hy hz hu (hR.planar_middle hβ).after hv
        (fits_sideWord s₂).1 ht hc' (hR.strandAfter_high hq))
      (leavesAt_strandAfter_above hx hy hz hu' (hR'.planar_middle hβ).after hv'
        (fits_sideWord s₂').1 ht' hc' (by
          rw [htop]
          exact hR'.strandAfter_high hq)) g

/-- **The isomorphisms at the cut in towers**: their lifts pass the dots of the two bundles. -/
theorem exists_dotLifts (hβ : IsPlanarWord (a + b) (a' + b') β) {n₀ e m c : ℕ}
    {lo hi lo' hi' : List (ℕ × List PlanarPiece)} (eL : lo = R.low a b) (eU : hi = R.high a' b')
    (eL' : lo' = R'.low a b) (eU' : hi' = R'.high a' b') (hm : (sideBottoms lo).sum = m)
    (hc : (sideTops hi).sum = c) {hx qx hy hz qz : ℤ} {S S' : ℤ → List TowerStage}
    {hS : ∀ g, towerAfter n₀ (S g) = e} {hS' : ∀ g, towerAfter n₀ (S' g) = e}
    {pre post : List TowerStage}
    (eS : ∀ g, S g = pre ++
      ([(hx, qx, sideWord lo), (hy, g, R.middle β), (hz, qz, sideWord hi)] ++ post))
    (eS' : ∀ g, S' g = pre ++
      ([(hx, qx, sideWord lo'), (hy, g, R'.middle β), (hz, qz, sideWord hi')] ++ post))
    (hpre : towerAfter n₀ pre = m) (hpost : towerAfter c post = e) :
    ∃ φ : ∀ g, towerArrow k n₀ (S g) (hS g) ⟶ towerArrow k n₀ (S' g) (hS' g),
      (∀ g, IsIso (φ g)) ∧
      (∀ g, ∃ (hb : towerAfter m
          [(hx, qx, sideWord lo), (hy, g, R.middle β), (hz, qz, sideWord hi)] = c)
        (hb' : towerAfter m
          [(hx, qx, sideWord lo'), (hy, g, R'.middle β), (hz, qz, sideWord hi')] = c)
        (G : towerArrow k m _ hb ⟶ towerArrow k m _ hb'),
          IsIso G ∧ IsLift pre.length G (φ g)) ∧
      ∀ {P : ℕ ⊕ ℕ}, Sum.elim (· < a + b) (· < a' + b') P → ∀ {g : ℤ}
        {D : towerArrow k n₀ (S g) (hS g) ⟶ towerArrow k n₀ (S (g + 2)) (hS (g + 2))}
        {D' : towerArrow k n₀ (S' g) (hS' g) ⟶ towerArrow k n₀ (S' (g + 2)) (hS' (g + 2))},
        IsPointDot (pre.length + 1)
          (Sum.map ((sideTops R.lowLeft).sum + ·) ((sideTops R.lowLeft).sum + ·) P) D →
        IsPointDot (pre.length + 1)
          (Sum.map ((sideTops R'.lowLeft).sum + ·) ((sideTops R'.lowLeft).sum + ·) P) D' →
        D ≫ φ (g + 2) = φ g ≫ D' := by
  subst eL eU eL' eU'
  obtain ⟨p, p'⟩ := hR.planar_rows a b a' b'
  obtain ⟨r, r'⟩ := hR'.planar_rows a b a' b'
  obtain ⟨o₁, o₂⟩ := outer_eq hR hR' hl hr a b a' b'
  have hu := hm ▸ p.after
  have hv := hc ▸ p'.after
  have hu' := (o₁.trans hm) ▸ r.after
  have hv' := (o₂.trans hc) ▸ r'.after
  have hw := (hR.planar_middle hβ).after
  have hw' := (hR'.planar_middle hβ).after
  obtain ⟨G, hG, hdot⟩ := exists_dotFamily hR hR' hl hr hβ hm hc hx qx hy hz qz hu hv hu' hv'
    (k := k)
  choose φ hφ using fun g => exists_isLift (k := k) (G g) (hS := hS g) (hS' := hS' g) (eS g)
    (eS' g) hpre hpost
  refine ⟨φ, fun g => (hφ g).isIso, fun g => ⟨_, _, G g, hG g, hφ g⟩,
    fun {P} hP {g D D'} hD hD' => ?_⟩
  have place : ∀ {Q : PassRows}, Q.Valid → ∃ y, IsPointAt (m := (sideTops (Q.low a b)).sum)
      (c := (sideBottoms (Q.high a' b')).sum)
      (Sum.map ((sideTops Q.lowLeft).sum + ·) ((sideTops Q.lowLeft).sum + ·) P) y := by
    intro Q hQ
    rcases P with z | z
    · have : (sideTops Q.lowLeft).sum + z < (sideTops (Q.low a b)).sum := by
        simp [low, sideTops, wordAfter] at hP ⊢
        omega
      exact ⟨_, isPointAt_below this⟩
    · have hle := hQ.leftEq
      simp only [sideBottoms] at hle
      have : (sideTops Q.lowLeft).sum + z < (sideBottoms (Q.high a' b')).sum := by
        simp [high, sideBottoms, hle] at hP ⊢
        omega
      exact ⟨_, isPointAt_above this⟩
  obtain ⟨y, hy₀⟩ := place hR
  obtain ⟨y', hy₀'⟩ := place hR'
  have l := hD.isLift_innerDot hx hy hz hu hw hv hy₀ (eS g) (eS (g + 2)) hpre hpost
  have l' := hD'.isLift_innerDot hx hy hz hu' hw' hv' hy₀' (eS' g) (eS' (g + 2)) hpre hpost
  have h₁ := l.comp (hφ (g + 2))
  rw [hdot hP hy₀ hy₀' g] at h₁
  exact h₁.eq ((hφ g).comp l')

end PassRows

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {m : Fin r → ℕ} {i : Fin r} {a P₀ : ℕ}

variable (M m i a P₀) in
/-- The point `P` of the two bundles as a point of the middle stage in a state of the way. -/
abbrev passPoint (x : ℕ) (e : Bool) : ℕ ⊕ ℕ → ℕ ⊕ ℕ :=
  Sum.map ((sideTops (M.passRows m i a P₀ x e).lowLeft).sum + ·)
    ((sideTops (M.passRows m i a P₀ x e).lowLeft).sum + ·)

namespace IsBandSite

variable {x x' x'' : ℕ} {e e' e'' : Bool} (h : M.IsBandSite m i a P₀) {k : Type} [Field k]
  {hst : IsPassState (M.path i).length x e} {hst' : IsPassState (M.path i).length x' e'}
  {hst'' : IsPassState (M.path i).length x'' e''} {q q' : ℕ → ℤ}

/-- **The family passes the dots of the site exactly**: a dot below or above the middle stage on
a strand of one of the two bundles becomes the dot at the point in its place. -/
def IsDotPass (φ : h.PassFamily k hst hst' q q') : Prop :=
  ∀ {g g' : ℤ} {β : List PlanarPiece} {hβ : IsPlanarWord h.siteWidth h.siteWidth' β}
    {P : ℕ ⊕ ℕ}, Sum.elim (· < h.siteWidth) (· < h.siteWidth') P →
    ∀ {D : h.passArrow k hst q q' g hβ ⟶ h.passArrow k hst q q' g' hβ}
      {D' : h.passArrow k hst' q q' g hβ ⟶ h.passArrow k hst' q q' g' hβ},
      IsPointDot (2 * (M.point i).1 + 1) (M.passPoint m i a P₀ x e P) D →
      IsPointDot (2 * (M.point i).1 + 1) (M.passPoint m i a P₀ x' e' P) D' →
      D ≫ φ g' β hβ = φ g β hβ ≫ D'

variable (hst q q')

include hst in
/-- The points of the site are points of the middle stage. -/
theorem exists_passPoint {P : ℕ ⊕ ℕ} (hP : Sum.elim (· < h.siteWidth) (· < h.siteWidth') P) :
    ∃ y : Fin ((M.midBelow m i x e).sum + (M.midAbove m i x e).sum),
      IsPointAt (M.passPoint m i a P₀ x e P) y := by
  obtain ⟨el, -⟩ := h.midBelow_eq_midAbove (x := x) (e := e)
  have s₁ := congrArg List.sum (eq_take_pair_drop (h.getElem?_midBelow hst (Or.inl rfl))
    (h.getElem?_midBelow hst (Or.inr rfl)))
  have s₂ := congrArg List.sum (eq_take_pair_drop (h.getElem?_midAbove hst (Or.inl rfl))
    (h.getElem?_midAbove hst (Or.inr rfl)))
  simp only [List.sum_append, List.sum_cons, ← el] at s₁ s₂
  have e₀ : (sideTops (M.passRows m i a P₀ x e).lowLeft).sum =
      ((M.midBelow m i x e).take P₀).sum := by
    rw [← h.tops_passLower hst]
    simp [passRows, List.map_take]
  rcases P with p | p
  · exact ⟨_, isPointAt_below (show _ + p < _ by simp only [Sum.elim_inl, siteWidth] at hP; omega)⟩
  · exact ⟨_, isPointAt_above (show _ + p < _ by simp only [Sum.elim_inr, siteWidth'] at hP; omega)⟩

/-- The dot at a point of the middle stage, by any names of the word and the strands there. -/
theorem exists_passDot {g : ℤ} {β : List PlanarPiece}
    (hβ : IsPlanarWord h.siteWidth h.siteWidth' β) {n c : ℕ} {w : List PlanarPiece}
    (hw : wordAfter n w = c) (en : n = (M.midBelow m i x e).sum)
    (ec : c = (M.midAbove m i x e).sum) (ew : w = (M.passRows m i a P₀ x e).middle β)
    {Q : ℕ ⊕ ℕ} {y : Fin (n + c)} (hy : IsPointAt Q y) :
    ∃ D : h.passArrow k hst q q' g hβ ⟶ h.passArrow k hst q q' (g + 2) hβ,
      IsPointDot (2 * (M.point i).1 + 1) Q D ∧
      IsLift (B := [((0 : ℤ), g, w)]) (B' := [((0 : ℤ), g + 2, w)]) (hB := hw) (hB' := hw)
        (2 * (M.point i).1 + 1) (stageDot 0 g w hw y) D := by
  subst en ec ew
  obtain ⟨D, hD⟩ := h.exists_passLift hst q q' hβ hβ
    (stageDot (k := k) 0 g _ (h.planar_passMiddle hst hβ).after y)
  exact ⟨D, ⟨_, _, _, _, _, _, y, hy, hD⟩, hD⟩

/-- A dot of the middle stage raises its shift by two. -/
theorem shift_of_passDot {g g' : ℤ} {β : List PlanarPiece}
    {hβ : IsPlanarWord h.siteWidth h.siteWidth' β} {Q : ℕ ⊕ ℕ}
    {D : h.passArrow k hst q q' g hβ ⟶ h.passArrow k hst q q' g' hβ}
    (hD : IsPointDot (2 * (M.point i).1 + 1) Q D) : g' = g + 2 := by
  obtain ⟨m₀, c₀, h₀, q₀, w₀, hw₀, y, -, l⟩ := hD
  obtain ⟨pre, post, -, -, eS, eS', hl, -⟩ := id l
  have hlen : ((stateTower T.layers (cableBase m) (M.reachedMultiplicity m i x)
      (M.passLower m i a x e) q).take (2 * (M.point i).1 + 1)).length =
        2 * (M.point i).1 + 1 := by
    rw [take_stateTower h.lt.le, List.length_append, length_flatMap_stateLevel h.lt.le]
    rfl
  simp only [passTower, middleTower, List.singleton_append] at eS eS'
  obtain ⟨-, k₁, -⟩ := cut_stage (y := (h₀, q₀, w₀)) eS (hlen.trans hl.symm)
  obtain ⟨-, k₂, -⟩ := cut_stage (y := (h₀, q₀ + 2, w₀)) eS' (hlen.trans hl.symm)
  simp only [Prod.mk.injEq] at k₁ k₂
  omega

variable {hst q q' h}

/-- **Composites of families that pass the dots.** -/
theorem IsDotPass.comp {φ : h.PassFamily k hst hst' q q'} {ψ : h.PassFamily k hst' hst'' q q'}
    (hφ : h.IsDotPass φ) (hψ : h.IsDotPass ψ) :
    h.IsDotPass fun g β hβ => φ g β hβ ≫ ψ g β hβ := by
  intro g g' β hβ P hP D D' hD hD'
  obtain rfl := h.shift_of_passDot hst q q' hD
  obtain ⟨y, hy⟩ := h.exists_passPoint hst' hP
  obtain ⟨E, hE, -⟩ := h.exists_passDot (k := k) hst' q q' hβ (g := g)
    (h.planar_passMiddle hst' hβ).after rfl rfl rfl hy
  rw [← Category.assoc, hφ hP hD hE, Category.assoc, hψ hP hE hD', ← Category.assoc]

/-- **A lift of one map away from the middle stage passes the dots**, where the two states have
one middle stage. -/
theorem isDotPass_of_lift {φ : h.PassFamily k hst hst' q q'} {pos n c : ℕ}
    {B B' : List TowerStage} {hB : towerAfter n B = c} {hB' : towerAfter n B' = c}
    {G : towerArrow k n B hB ⟶ towerArrow k n B' hB'} (hφ : ∀ g β hβ, IsLift pos G (φ g β hβ))
    (hlB : B.length = 3) (hlB' : B'.length = 3)
    (hpos : pos + 3 ≤ 2 * (M.point i).1 + 1 ∨ 2 * (M.point i).1 + 2 ≤ pos)
    (eb : (M.midBelow m i x' e').sum = (M.midBelow m i x e).sum)
    (ea : (M.midAbove m i x' e').sum = (M.midAbove m i x e).sum)
    (eo : (sideTops (M.passRows m i a P₀ x' e').lowLeft).sum =
      (sideTops (M.passRows m i a P₀ x e).lowLeft).sum)
    (ew : ∀ β, (M.passRows m i a P₀ x' e').middle β = (M.passRows m i a P₀ x e).middle β) :
    h.IsDotPass φ := by
  intro g g' β hβ P hP D D' hD hD'
  obtain rfl := h.shift_of_passDot hst q q' hD
  obtain ⟨y, hy⟩ := h.exists_passPoint hst hP
  obtain ⟨E, hE, lE⟩ := h.exists_passDot (k := k) hst q q' hβ (g := g)
    (h.planar_passMiddle hst hβ).after rfl rfl rfl hy
  obtain ⟨E', hE', lE'⟩ := h.exists_passDot (k := k) hst' q q' hβ (g := g)
    (h.planar_passMiddle hst hβ).after eb.symm ea.symm (ew β).symm hy
  obtain rfl := hD.eq hE
  obtain rfl : D' = E' := hD'.eq (by simpa only [passPoint, eo] using hE')
  rcases hpos with hpos | hpos
  · exact ((hφ g β hβ).comm lE' lE (hφ (g + 2) β hβ) (hlB.trans hlB'.symm) (by omega)).symm
  · exact lE.comm (hφ (g + 2) β hβ) (hφ g β hβ) lE' rfl (by simp; omega)

end IsBandSite

end TangleMarking

end FoamCat

end
