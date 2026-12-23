/-
The twin piece of a passage through a triangle.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Geometry.Proofs.DiscStage
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Birth
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.TwinRegular

/-!
# Twin pieces through a triangle

Two families with one shadow at the ends of an interval, which rest outside the disc of a triangle
and at each end keep the ranks of its arcs, one marked double point of the pair being the meeting
of two of the arcs and the other staying outside, make a twin piece.  The ends are drawn by the
drawings of the layered triangle, switched at the pairs of reversed rank, and the maps are those of
the windows of the two families.

## Main results

* `KhovanovStudies.LasagnaBraid.isTwinPiece_of_drawings`: one pair of twin drawings with twin maps
  suffices.
* `KhovanovStudies.LasagnaBraid.isTwinPiece_of_triangle`: **the passage through a triangle.**
-/

noncomputable section

open Set GlFoam FoamCat FoamCat.DrawingCode
open Diagram (PlaneDiagram planeDet vertProj)
open FloerLinks FloerLinks.Sweep FloerLinks.ThirdMove FloerLinks.MoveStep
open FloerLinks.Picture (toPlane)
open Knot (Link LinkCobordism)
open FurtherProofs.LasagnaBraid
open scoped Manifold

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ}
  {Q R : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {s t : ℝ}
  {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- The constant isotopy followed by a piece of a family is isotopic to it. -/
theorem isIsotopic_refl_alongTo (hQ : Link.IsLinkFamily Q) (s t : ℝ) :
    ((Link.Isotopy.refl (Q s)).trans
      (Link.Isotopy.alongTo hQ (rfl : Q s = Q s) (rfl : Q t = Q t))).IsIsotopic
        (Link.Isotopy.alongTo hQ (rfl : Q s = Q s) (rfl : Q t = Q t)) :=
  Link.Isotopy.along_self hQ s ▸ Link.Isotopy.isIsotopic_along_trans hQ s s t

set_option maxHeartbeats 1000000 in
-- the drawings of both twins at both ends carry large types to unify
/-- **One pair of twin drawings with twin maps suffices** for a twin piece. -/
theorem isTwinPiece_of_drawings (hN : 2 ≤ N) (hQ : Link.IsLinkFamily Q) (hR : Link.IsLinkFamily R)
    {M M' : Fin 2 → Fin n × ℝ} (h₀ : IsTwinAt (Q s) (R s) M) (h₁ : IsTwinAt (Q t) (R t) M')
    {a : SameLink.Drawing (Q s)} {b : SameLink.Drawing (Q t)}
    {p q : Fin a.diagram.numCrossings} {p' q' : Fin b.diagram.numCrossings}
    (ha : IsTwinDrawing a (R s) M p q) (hb : IsTwinDrawing b (R t) M' p' q')
    {F : GradedChainMap N a.diagram b.diagram 0}
    {G : GradedChainMap N (switchAt a.diagram {p, q}) (switchAt b.diagram {p', q'}) 0}
    (hFG : IsPairCarried N a.diagram b.diagram p q p' q' F G)
    (hp : LocalMaps.IsPowerNormal 0 F) (hp' : LocalMaps.IsPowerNormal 0 G)
    (hd : CarriesDots N a b F)
    (hd' : CarriesDots N (switchedDrawing a {p, q} ha.2.2) (switchedDrawing b {p', q'} hb.2.2) G)
    (hm : ∀ S : LinkCobordism (Q s) (Q t),
      S.IsTrackOf (Link.Isotopy.alongTo hQ (rfl : Q s = Q s) (rfl : Q t = Q t)) →
        IsMovieMap N k a.toDrawnLink b.toDrawnLink S (F.homologyMap k))
    (hm' : ∀ S : LinkCobordism (R s) (R t),
      S.IsTrackOf (Link.Isotopy.alongTo hR (rfl : R s = R s) (rfl : R t = R t)) →
        IsMovieMap N k (switchedDrawing a {p, q} ha.2.2).toDrawnLink
          (switchedDrawing b {p', q'} hb.2.2).toDrawnLink S (G.homologyMap k)) :
    IsTwinPiece N k (Link.Isotopy.alongTo hQ (rfl : Q s = Q s) (rfl : Q t = Q t))
      (Link.Isotopy.alongTo hR (rfl : R s = R s) (rfl : R t = R t)) M M' := by
  intro a₀ b₀ p₀ q₀ p₁ q₁ ha₀ hb₀
  obtain ⟨F₀, G₀, c₀, x₀, x₀', d₀, d₀', m₀, m₀'⟩ :=
    isTwinPiece_refl (k := k) hN h₀ a₀ a p₀ q₀ p q ha₀ ha
  obtain ⟨F₁, G₁, c₁, x₁, x₁', d₁, d₁', m₁, m₁'⟩ :=
    isTwinPiece_refl (k := k) hN h₁ b b₀ p' q' p₁ q₁ hb hb₀
  obtain ⟨H, eH, xH, dH, mH⟩ := exists_compose_piece x₀ hp d₀ hd m₀ hm
  obtain ⟨H', eH', xH', dH', mH'⟩ := exists_compose_piece
    (a := switchedDrawing a₀ {p₀, q₀} ha₀.2.2) (b := switchedDrawing a {p, q} ha.2.2)
    (c := switchedDrawing b {p', q'} hb.2.2) x₀' hp' d₀' hd' m₀' hm'
  obtain ⟨K, eK, xK, dK, mK⟩ := exists_compose_piece xH x₁ dH d₁
    (isMovieMap_of_isIsotopic (isIsotopic_refl_alongTo hQ s t) mH) m₁
  obtain ⟨K', eK', xK', dK', mK'⟩ := exists_compose_piece
    (a := switchedDrawing a₀ {p₀, q₀} ha₀.2.2) (b := switchedDrawing b {p', q'} hb.2.2)
    (c := switchedDrawing b₀ {p₁, q₁} hb₀.2.2) xH' x₁' dH' d₁'
    (isMovieMap_of_isIsotopic (isIsotopic_refl_alongTo hR s t) mH') m₁'
  exact ⟨K, K', .comp (.comp c₀ hFG eH eH') c₁ eK eK', xK, xK', dK, dK',
    isMovieMap_of_isIsotopic (isIsotopic_alongTo_refl hQ s t) mK,
    isMovieMap_of_isIsotopic (isIsotopic_alongTo_refl hR s t) mK'⟩

/-- The shadow of a point is over the disc if and only if it is near the centre. -/
theorem planeProj_mem_roundDisc (hr : 0 < r) (p : EuclideanSpace ℝ (Fin 3)) :
    planeProj p ∈ roundDisc (toPlane c) r ↔ vertProj p ∈ Metric.closedBall c r := by
  rw [← toPlane_vertProj, (toPlane_mem_roundDisc hr).1, Metric.mem_closedBall]

/-- A tangle map over the disc of what rests outside carries the dots, if each component has a
simple point outside. -/
theorem carriesDots_of_still (hs : IsStillOutside Q s t c r) (hr : 0 < r)
    {a : SameLink.Drawing (Q s)} {b : SameLink.Drawing (Q t)} {U : Set (ℝ × ℝ)} {m : ℕ}
    (hag : AgreeOutside a.diagram b.diagram U m) (hχ : EqOn a.chart b.chart (interior U)ᶜ)
    (himg : a.chart '' U = roundDisc (toPlane c) r)
    (hθ : ∀ i, ∃ θ, vertProj (Q s i θ) ∉ Metric.closedBall c r ∧ ¬ IsDouble (Q s) (Q s i θ))
    {F : GradedChainMap N a.diagram b.diagram 0} (hT : TangleMaps.IsTangleMap U m F) :
    CarriesDots N a b F := by
  refine carriesDots_of_forall_exists fun i => ?_
  obtain ⟨θ, hout, hnd⟩ := hθ i
  obtain ⟨o, o', ho, ho', hpr⟩ := exists_outer_piece hs.eq_closedBall hag hχ
    (fun i θ hout hnd => ⟨θ, fun h => hout ((planeProj_mem_roundDisc hr _).1 (himg ▸ h)),
      fun u hu => by
        obtain rfl : u = θ := by simpa using hu
        exact ⟨hout, hnd⟩⟩) hout hnd Fin.elim0 Fin.elim0
  exact ⟨θ, θ, o, o', ho, ho', isCarried_of_isTangleMap hT (fun e => e.elim0)
    fun _ => ⟨o, o', .refl _, hpr, .refl _⟩⟩

/-- The two sides of a move have the same pair at opposite places. -/
theorem sidePair_not (l : Bool) (v : Fin 3) : sidePair (!l) (Fin.rev v) = sidePair l v := by
  cases l <;> simp [sidePair]

/-- The places of the pairs are found from the pairs as the pairs from the places. -/
theorem sidePair_sidePair (l : Bool) (v : Fin 3) : sidePair l (sidePair l v) = v := by
  cases l <;> simp [sidePair]

/-- The number of the place of a pair that is not the middle one is first or last, on the two
sides in turn. -/
theorem sidePair_ends (l : Bool) {z : Fin 3} (hz : z ≠ 1) :
    (sidePair l z : ℕ) = 0 ∧ (sidePair (!l) z : ℕ) = 2 ∨
      (sidePair l z : ℕ) = 2 ∧ (sidePair (!l) z : ℕ) = 0 := by
  revert z
  cases l <;> decide

variable {D : Fin 2 → PlaneDiagram n} {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ}
  {pt : Fin 2 → Fin 3 → Fin 3 → ℝ}

set_option maxHeartbeats 1000000 in
-- the drawings of both twins at both ends carry large types to unify
/-- **The passage through a triangle is a twin piece.** -/
theorem isTwinPiece_of_triangle (hN : 2 ≤ N) (hQ : Link.IsLinkFamily Q) (hR : Link.IsLinkFamily R)
    (h : IsShadowTriangle D c r I lo hi pt) (hP : ∀ e, (D e).IsProjectionOf (Q (![s, t] e)))
    (htr : ∀ e v, EntersTransversally (D e (I v)) c (lo v) ∧
      LeavesTransversally (D e (I v)) c (hi v))
    (hpos : ∀ v w, v < w → 0 < planeDet (deriv (D 0 (I v)) (pt 0 v w))
      (deriv (D 0 (I w)) (pt 0 w v)))
    (hsQ : IsStillOutside Q s t c r) (hsR : IsStillOutside R s t c r) {rk rk' : Fin 3 → ℕ}
    (hrk : Function.Injective rk) (hrk' : Function.Injective rk')
    (hh : ∀ e v w, v ≠ w → rk w < rk v →
      Q (![s, t] e) (I w) (pt e w v) 2 < Q (![s, t] e) (I v) (pt e v w) 2)
    (hh' : ∀ e v w, v ≠ w → rk' w < rk' v →
      R (![s, t] e) (I w) (pt e w v) 2 < R (![s, t] e) (I v) (pt e v w) 2)
    {z : Fin 3} (hz : z ≠ 1)
    (hext : (∀ v, v ≠ z → rk v < rk z) ∨ ∀ v, v ≠ z → rk z < rk v)
    {M M' : Fin 2 → Fin n × ℝ} (h₀ : IsTwinAt (Q s) (R s) M) (h₁ : IsTwinAt (Q t) (R t) M')
    (hM : vertProj (Q s (M 0).1 (M 0).2) = pairPoint D I pt 0 z)
    (hM' : vertProj (Q t (M' 0).1 (M' 0).2) = pairPoint D I pt 1 z)
    (hout : vertProj (Q s (M 1).1 (M 1).2) ∉ Metric.closedBall c r) (hM₁ : M' 1 = M 1) :
    IsTwinPiece N k (Link.Isotopy.alongTo hQ (rfl : Q s = Q s) (rfl : Q t = Q t))
      (Link.Isotopy.alongTo hR (rfl : R s = R s) (rfl : R t = R t)) M M' := by
  classical
  have hr := h.pos
  have hD : ∀ e i θ, D e i θ = vertProj (Q (![s, t] e) i θ) := fun e => (hP e).1
  -- the layered links and their drawings
  obtain ⟨L, P, hPL, hPD, hshL, hkeep, hlay, hA⟩ := exists_relayered hP h hpos
  obtain ⟨ρ, A, l, m, a₀, b₀, hρ, hU, hag₀, hra, hrb, hca, hcb, heq, hin, hin', hpa, hpb⟩ :=
    exists_drawings_triangle h hPL hPD hlay hA htr
  have hprojL : ∀ e i θ, planeProj (L e i θ) = toPlane (D e i θ) := fun e i θ => by
    rw [hshL, hD, toPlane_vertProj]
  -- their switched drawings draw the first links
  have ha' : Draws (switchAt a₀.diagram (reversedPlaces a₀.diagram m rk l)) (Q s) a₀.chart :=
    draws_reversedPlaces h 0 a₀.draws hag₀.2.2.2.2.2.1 hin hca hpa (hprojL 0)
      (fun i θ => (hshL 0 i θ).symm) (hkeep 0) (hlay 0) hrk (hh 0)
  have hb' : Draws (switchAt b₀.diagram (reversedPlaces b₀.diagram m rk (!l))) (Q t) b₀.chart :=
    draws_reversedPlaces h 1 b₀.draws hag₀.2.2.2.2.2.2.1 hin' hcb hpb (hprojL 1)
      (fun i θ => (hshL 1 i θ).symm) (hkeep 1) (hlay 1) hrk (hh 1)
  let a : SameLink.Drawing (Q s) := switchedDrawing a₀ _ ha'
  let b : SameLink.Drawing (Q t) := switchedDrawing b₀ _ hb'
  have hag : AgreeOutside a.diagram b.diagram (roundDisc (toPlane c) ρ) m :=
    agreeOutside_switchAt hag₀ fun u v huv hlt => iff_of_false
      (fun hu => (le_of_mem_reversedPlaces hu).not_gt hlt)
      fun hv => (le_of_mem_reversedPlaces hv).not_gt (huv ▸ hlt)
  have hna : a.diagram.numCrossings = m + 3 :=
    numCrossings_of_sameInside (F := a₀.diagram) hin
  have hnb : b.diagram.numCrossings = m + 3 :=
    numCrossings_of_sameInside (F := b₀.diagram) hin'
  -- the marked crossings
  let p : Fin a.diagram.numCrossings := ⟨m + (sidePair l z : ℕ), by omega⟩
  let p' : Fin b.diagram.numCrossings := ⟨m + (sidePair (!l) z : ℕ), by omega⟩
  have hpp : ∀ o, Placement.IsCrossPoint a.diagram p o →
      a.chart o = planeProj (Q s (M 0).1 (M 0).2) := fun o ho => by
    rw [← toPlane_vertProj, hM]
    refine (hpa p (sidePair l z) rfl o ((isCrossPoint_switchAt _ _ _).1 ho)).trans ?_
    rw [sidePair_sidePair]
  have hpp' : ∀ o, Placement.IsCrossPoint b.diagram p' o →
      b.chart o = planeProj (Q t (M' 0).1 (M' 0).2) := fun o ho => by
    rw [← toPlane_vertProj, hM']
    refine (hpb p' (sidePair (!l) z) rfl o ((isCrossPoint_switchAt _ _ _).1 ho)).trans ?_
    rw [sidePair_sidePair]
  obtain ⟨hx, w, hw, hne, hxw⟩ := h₀.double 1
  obtain ⟨q, hq⟩ := Placement.exists_crossPoint_of_double a.draws hx hw hne.symm hxw.symm
  obtain ⟨hqm, q', hqq, hq', hch⟩ := exists_outer_crossing (a := a) (b := b) hag heq hq
    fun hU => hout ((planeProj_mem_roundDisc hr _).1 (hca.subset
      ⟨_, hU, a.chart.apply_symm_apply _⟩))
  have hqp : ∀ o, Placement.IsCrossPoint a.diagram q o →
      a.chart o = planeProj (Q s (M 1).1 (M 1).2) := fun o ho => by
    rw [Placement.crossPoint_unique ho hq, Homeomorph.apply_symm_apply]
  have hqp' : ∀ o, Placement.IsCrossPoint b.diagram q' o →
      b.chart o = planeProj (Q t (M' 1).1 (M' 1).2) := fun o ho => by
    rw [Placement.crossPoint_unique ho hq', hch, Homeomorph.apply_symm_apply, hM₁,
      hsQ.eq right_mem_uIcc (.inr fun hb => hout (Metric.ball_subset_closedBall hb))]
  have hta : IsTwinDrawing a (R s) M p q := isTwinDrawing_of_marks h₀ a hpp hqp
  have htb : IsTwinDrawing b (R t) M' p' q' := isTwinDrawing_of_marks h₁ b hpp' hqp'
  let a' : SameLink.Drawing (R s) := switchedDrawing a {p, q} hta.2.2
  let b' : SameLink.Drawing (R t) := switchedDrawing b {p', q'} htb.2.2
  have hag' : AgreeOutside a'.diagram b'.diagram (roundDisc (toPlane c) ρ) m :=
    agreeOutside_switchAt hag fun u v huv hlt => by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, p, p']
      omega
  -- the windows of the two families
  have hsh : ∀ e i θ, planeProj (R (![s, t] e) i θ) = planeProj (Q (![s, t] e) i θ) :=
    Fin.forall_fin_two.2 ⟨h₀.shadow, h₁.shadow⟩
  have hrkc : ∀ {f : Fin 3 → ℕ}, Function.Injective f →
      ∀ e : Fin 2, Function.Injective ((fun _ : Fin 2 => f) e) := fun hf _ => hf
  obtain ⟨S₁, hw₁⟩ := isWindowStage_triangle hQ hsQ h (htr 0) hD (fun e => ⟨_, hP e⟩)
    (hrkc hrk) hh (a := a) (b := b) hρ hag hra hrb hca hcb heq
  obtain ⟨S₂, hw₂⟩ := isWindowStage_triangle hR hsR h (htr 0)
    (fun e i θ => (hD e i θ).trans (Sweep.vertProj_eq_iff.2 (hsh e i θ).symm))
    (fun e => exists_isProjectionOf_of_shadow (hP e) (hsh e)) (hrkc hrk') hh' (a := a') (b := b')
    hρ hag' hra hrb hca hcb heq
  obtain ⟨F, hF, hFp, hFm⟩ := exists_windowMap (k := k) hN hw₁
  obtain ⟨G, hG, hGp, hGm⟩ := exists_windowMap (k := k) hN hw₂
  -- the twin maps
  refine isTwinPiece_of_drawings hN hQ hR h₀ h₁ hta htb (F := F) (G := G) ?_ hFp hGp ?_ ?_ hFm hGm
  · refine .passage hF hG hFp hGp (fun H hH hHp => isHomotopic_of_windowStage hN hw₁ hH hHp hF hFp)
      (fun H hH hHp => isHomotopic_of_windowStage hN hw₂ hH hHp hG hGp) ?_ hqm hqq
      (Nat.le_add_right _ _) (Nat.le_add_right _ _) ?_ (fun u u' hu hu' huu => ?_)
      fun u u' hu hu' hup hup' => ?_
    · refine ⟨A, l, reversedPlaces a₀.diagram m rk l, reversedPlaces b₀.diagram m rk (!l), hU.symm,
        fun _ h => le_of_mem_reversedPlaces h, fun _ h => le_of_mem_reversedPlaces h, ?_, ?_⟩
      · show SameInside _ (switchAt (switchAt a₀.diagram _) _) _ _ _
        rwa [switchAt_switchAt]
      · show SameInside _ (switchAt (switchAt b₀.diagram _) _) _ _ _
        rwa [switchAt_switchAt]
    · simp only [p, p']
      rcases sidePair_ends l hz with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> simp [e₁, e₂]
    · obtain ⟨v, hv⟩ : ∃ v : Fin 3, (u : ℕ) = m + v :=
        ⟨⟨u - m, by have := u.isLt; omega⟩, by simp; omega⟩
      refine (crossingSign_reversedPlaces hin rk hv).trans
        (.trans ?_ (crossingSign_reversedPlaces hin' rk (v := Fin.rev v)
          (show (u' : ℕ) = m + (Fin.rev v : ℕ) by rw [Fin.val_rev]; omega)).symm)
      exact if_congr (by rw [sidePair_not]) rfl rfl
    · obtain ⟨v, hv⟩ : ∃ v : Fin 3, (u : ℕ) = m + v :=
        ⟨⟨u - m, by have := u.isLt; omega⟩, by simp; omega⟩
      obtain ⟨v', hv'⟩ : ∃ v : Fin 3, (u' : ℕ) = m + v :=
        ⟨⟨u' - m, by have := u'.isLt; omega⟩, by simp; omega⟩
      have key : ∀ {u : Fin a.diagram.numCrossings} {v : Fin 3}, (u : ℕ) = m + v → u ≠ p →
          sidePair l v ≠ z := fun {u v} hv hu he =>
        hu (Fin.ext (by simp only [p, ← he, sidePair_sidePair]; exact hv))
      refine (crossingSign_reversedPlaces hin rk hv).trans
        (.trans ?_ (crossingSign_reversedPlaces hin rk hv').symm)
      exact if_congr (isReversedPair_iff_of_extreme hz hext (key hv hup) (key hv' hup')) rfl rfl
  · have hsimple : ∀ i, ∃ θ, vertProj (Q s i θ) ∉ Metric.closedBall c r ∧
        ¬ IsDouble (Q s) (Q s i θ) := fun i => by
      obtain ⟨θ, ho, hd⟩ := exists_outer_simple hA (hPL 0) i
      exact ⟨θ, (Sweep.vertProj_eq_iff.2 (hshL 0 i θ)) ▸ ho,
        fun hq => hd (isDouble_of_shadow (hshL 0) hq)⟩
    exact carriesDots_of_still hsQ hr hag heq hca hsimple hF
  · refine carriesDots_of_still hsR hr hag' heq hca (fun i => ?_) hG
    obtain ⟨θ, ho, hd⟩ := exists_outer_simple hA (hPL 0) i
    have hshR : ∀ i u, planeProj (R s i u) = planeProj (L 0 i u) := fun i u =>
      (hsh 0 i u).trans (hshL 0 i u).symm
    exact ⟨θ, (Sweep.vertProj_eq_iff.2 (hshR i θ)).symm ▸ ho,
      fun hq => hd (isDouble_of_shadow (fun i u => (hshR i u).symm) hq)⟩

end KhovanovStudies.LasagnaBraid

end
