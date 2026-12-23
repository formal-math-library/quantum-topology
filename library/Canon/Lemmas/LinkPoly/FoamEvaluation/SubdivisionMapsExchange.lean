/-
Straight foams of subdivisions and membrane foams in the two orders.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SubdivisionMapsCircles
import Canon.Lemmas.LinkPoly.FoamEvaluation.StoreyCircles
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepPieces

/-!
# Subdivisions and membranes

A straight foam followed by a membrane foam has the colour matrix of the membrane foam of the webs
before the subdivision followed by their straight foam, when the membranes correspond colouring by
colouring, with the same surfaces and circles: then filled pairs have equal weights.

* `GlFoam.FoamBetween.colourWeight_fillPair_eq`: equal weights from surfaces and circles.
* `GlFoam.IsSubdivision.colourMatrix_downFoam_membrane`: the exchange.
-/

namespace GlFoam

open Triangulation

namespace FoamBetween

variable {N : ℕ} {Γ Γ₁ Γ₂ Γ' : PlaneWeb}

open Classical in
/-- The surfaces that a curve selection cuts out of a filled pair add up. -/
theorem eulerChar_fillPair_select {W : FoamBetween Γ Γ₁} {W' : FoamBetween Γ₁ Γ'}
    (p : ColouringPair N W W') (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween Γ' PlaneWeb.empty) (x : Colouring N F.toFoam) (z : Colouring N G.toFoam)
    (hx : F.topPigments x = W.bottomPigments p.1.1)
    (hz : W'.topPigments p.1.2 = G.bottomPigments z) {S : Finset (Fin N) → Prop}
    (hS : IsCurveSelection S) :
    eulerChar (((F.stack W).stack W').stack G).vertex
        (Finset.univ.filter fun t => S ((fillPair p F G x z hx hz).pigments t)) =
      eulerChar F.vertex (Finset.univ.filter fun t => S (x.pigments t)) +
        eulerChar W.vertex (Finset.univ.filter fun t => S (p.1.1.pigments t)) +
        eulerChar W'.vertex (Finset.univ.filter fun t => S (p.1.2.pigments t)) +
        eulerChar G.vertex (Finset.univ.filter fun t => S (z.pigments t)) := by
  obtain ⟨hFx, hWy⟩ := restrict_glueColouring F W x p.1.1 hx
  have e₂ : (F.stack W).topPigments (F.glueColouring W x p.1.1 hx) =
      W'.bottomPigments p.1.2 := by rw [topPigments_stack, hWy, p.2]
  obtain ⟨h₂, hW'⟩ := restrict_glueColouring (F.stack W) W' _ _ e₂
  have e₃ : ((F.stack W).stack W').topPigments
      ((F.stack W).glueColouring W' (F.glueColouring W x p.1.1 hx) p.1.2 e₂) =
        G.bottomPigments z := by rw [topPigments_stack, hW', hz]
  obtain ⟨h₃, hG⟩ := restrict_glueColouring ((F.stack W).stack W') G _ z e₃
  have k₃ := ((F.stack W).stack W').eulerChar_stack G S (fillPair p F G x z hx hz)
  have k₂ := (F.stack W).eulerChar_stack W' S
    ((F.stack W).glueColouring W' (F.glueColouring W x p.1.1 hx) p.1.2 e₂)
  have k₁ := F.eulerChar_stack W S (F.glueColouring W x p.1.1 hx)
  unfold fillPair at k₃ ⊢
  rw [h₃, hG, hS.2 _ _ (((F.stack W).stack W').isColouring_topPigments _), k₂, h₂, hW',
    hS.2 _ _ ((F.stack W).isColouring_topPigments _), k₁, hFx, hWy,
    hS.2 _ _ (F.isColouring_topPigments _)] at k₃
  rw [k₃]
  ring

open Classical in
/-- Filled pairs with the same surfaces and as many positive circles have the same weight. -/
theorem colourWeight_fillPair_eq {W : FoamBetween Γ Γ₁} {W' : FoamBetween Γ₁ Γ'}
    {V : FoamBetween Γ Γ₂} {V' : FoamBetween Γ₂ Γ'} (p : ColouringPair N W W')
    (q : ColouringPair N V V') (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween Γ' PlaneWeb.empty) (x : Colouring N F.toFoam) (z : Colouring N G.toFoam)
    (hx : F.topPigments x = W.bottomPigments p.1.1)
    (hz : W'.topPigments p.1.2 = G.bottomPigments z)
    (hx' : F.topPigments x = V.bottomPigments q.1.1)
    (hz' : V'.topPigments q.1.2 = G.bottomPigments z)
    (hχ : ∀ S : Finset (Fin N) → Prop, IsCurveSelection S →
      eulerChar W.vertex (Finset.univ.filter fun t => S (p.1.1.pigments t)) +
          eulerChar W'.vertex (Finset.univ.filter fun t => S (p.1.2.pigments t)) =
        eulerChar V.vertex (Finset.univ.filter fun t => S (q.1.1.pigments t)) +
          eulerChar V'.vertex (Finset.univ.filter fun t => S (q.1.2.pigments t)))
    (hcirc : ∀ i j, (fillPair p F G x z hx hz).positiveCircleCount i j =
      (fillPair q F G x z hx' hz').positiveCircleCount i j) :
    (fillPair p F G x z hx hz).colourWeight = (fillPair q F G x z hx' hz').colourWeight := by
  have key : ∀ S : Finset (Fin N) → Prop, IsCurveSelection S →
      eulerChar (((F.stack W).stack W').stack G).vertex
          (Finset.univ.filter fun t => S ((fillPair p F G x z hx hz).pigments t)) =
        eulerChar (((F.stack V).stack V').stack G).vertex
          (Finset.univ.filter fun t => S ((fillPair q F G x z hx' hz').pigments t)) := fun S hS => by
    rw [eulerChar_fillPair_select p F G x z hx hz hS,
      eulerChar_fillPair_select q F G x z hx' hz' hS]
    linarith [hχ S hS]
  have hm : ∀ i, eulerChar (((F.stack W).stack W').stack G).vertex
      ((fillPair p F G x z hx hz).monochrome i) = eulerChar (((F.stack V).stack V').stack G).vertex
      ((fillPair q F G x z hx' hz').monochrome i) := fun i => by
    have := key _ (isCurveSelection_monochrome i)
    unfold Colouring.monochrome
    convert this using 3
  have hb : ∀ i j, eulerChar (((F.stack W).stack W').stack G).vertex
      ((fillPair p F G x z hx hz).bichrome i j) = eulerChar (((F.stack V).stack V').stack G).vertex
      ((fillPair q F G x z hx' hz').bichrome i j) := fun i j => by
    have := key _ (isCurveSelection_bichrome i j)
    unfold Colouring.bichrome
    convert this using 3
  show (-1) ^ (fillPair p F G x z hx hz).sign / (fillPair p F G x z hx hz).denominator =
    (-1) ^ (fillPair q F G x z hx' hz').sign / (fillPair q F G x z hx' hz').denominator
  simp only [Colouring.sign, Colouring.denominator, hm, hb, hcirc]

/-- A middle edge of a filled pair is followed by another at each end that is in the middle. -/
theorem exists_other_middleEdge {W : FoamBetween Γ Γ₁} {W' : FoamBetween Γ₁ Γ'}
    (p : ColouringPair N W W') (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween Γ' PlaneWeb.empty) (x : Colouring N F.toFoam) (z : Colouring N G.toFoam)
    (hx : F.topPigments x = W.bottomPigments p.1.1)
    (hz : W'.topPigments p.1.2 = G.bottomPigments z) {i j : Fin N} {ε : Sym2 ((ℝ × ℝ) × ℝ)}
    {v : (ℝ × ℝ) × ℝ} (hε : MiddleEdge p i j ε) (hv : v ∈ ε) (h₁ : 1 / 8 < v.2)
    (h₂ : v.2 < 1 / 2) : ∃ ε', MiddleEdge p i j ε' ∧ ε' ≠ ε ∧ v ∈ ε' := by
  obtain ⟨s, hs, rfl⟩ :=
    (exists_circleSide_fillPair p F G x z hx hz i j).2.1 ε hε
  obtain ⟨s', hs', hne, hsv⟩ := (fillPair p F G x z hx hz).exists_other_circleSide
    (isClosed_stack _ _) hs ((Sym2.mem_iff.1 hv).imp Eq.symm Eq.symm)
  have hv' : v ∈ edge (((F.stack W).stack W').stack G).vertex s' :=
    Sym2.mem_iff.2 (hsv.imp Eq.symm Eq.symm)
  refine ⟨_, ?_, hne, hv'⟩
  rcases circleSide_fillPair_cases p F G x z hx hz i j hs' with
    ⟨u, -, he, -⟩ | hm | ⟨u, -, he, -⟩
  · rcases (storey_mem_outside F G).1 u v (he ▸ hv') with h' | h' <;> linarith
  · exact hm
  · rcases (storey_mem_outside F G).2 u v (he ▸ hv') with h' | h' <;> linarith

end FoamBetween

/-- On a ring of four points paths lead out from the edges present, if one edge is absent and each
edge present leads out or is followed by the next. -/
theorem exists_reachable_of_ring {β : Type*} {K : SimpleGraph β} {O : β → Prop} {Q : Fin 4 → β}
    {E : Fin 4 → Prop} (hreach : ∀ k, E k → K.Reachable (Q k) (Q (k + 1)))
    (hnot : ∃ k, ¬ E k)
    (hnext : ∀ k, E k → (∃ w, O w ∧ K.Reachable (Q (k + 1)) w) ∨ E (k + 1))
    {k : Fin 4} (hk : E k) : ∃ w, O w ∧ K.Reachable (Q k) w := by
  by_contra H
  have step : ∀ l, E l ∧ ¬ (∃ w, O w ∧ K.Reachable (Q l) w) →
      E (l + 1) ∧ ¬ (∃ w, O w ∧ K.Reachable (Q (l + 1)) w) := fun l ⟨hl, hno⟩ => by
    have hno' : ¬ ∃ w, O w ∧ K.Reachable (Q (l + 1)) w := fun ⟨w, hw, hr⟩ =>
      hno ⟨w, hw, (hreach l hl).trans hr⟩
    exact ⟨(hnext l hl).resolve_left hno', hno'⟩
  obtain ⟨m, hm⟩ := hnot
  have e₁ := step k ⟨hk, H⟩
  have e₂ := step _ e₁
  have e₃ := step _ e₂
  obtain rfl | rfl | rfl | rfl : m = k ∨ m = k + 1 ∨ m = k + 1 + 1 ∨ m = k + 1 + 1 + 1 := by omega
  exacts [hm hk, hm e₁.1, hm e₂.1, hm e₃.1]

namespace IsSubdivision

open FoamBetween

variable {N : ℕ} {Γ Γ' Γ₁ Γ₁' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges}
  {parent₁ : Fin Γ₁'.numEdges → Fin Γ₁.numEdges} (h : IsSubdivision Γ Γ' parent)
  (h₁ : IsSubdivision Γ₁ Γ₁' parent₁) {P P' : Fin 4 → ℝ × ℝ} (hs : IsSquareStep Γ Γ₁ P)
  (hs' : IsSquareStep Γ' Γ₁' P')
  (lift : Colouring N (membraneFoam hs) ≃ Colouring N (membraneFoam hs'))
  (hlb : ∀ y, (membrane hs').bottomPigments (lift y) = (membrane hs).bottomPigments y ∘ parent)
  (hlt : ∀ y, (membrane hs').topPigments (lift y) = (membrane hs).topPigments y ∘ parent₁)

/-- A colouring of the web under a pair of a straight and a membrane foam is that of the membrane
of the webs before the subdivision. -/
theorem bottom_lift_symm (p : ColouringPair N h.downFoam (membrane hs'))
    (hlb : ∀ y, (membrane hs').bottomPigments (lift y) = (membrane hs).bottomPigments y ∘ parent) :
    (membrane hs).bottomPigments (lift.symm p.1.2) = h.downFoam.bottomPigments p.1.1 := by
  have e := (congrArg (membrane hs').bottomPigments (lift.apply_symm_apply p.1.2)).symm.trans
    (hlb (lift.symm p.1.2))
  have := congrArg h.pushforward
    (e.symm.trans (p.2.symm.trans (h.carriesColourings_down.top_eq p.1.1)))
  rwa [h.pushforward_pullback, h.pushforward_pullback] at this

include hlb hlt in
/-- The pairs in the two orders correspond. -/
theorem exists_pairEquiv :
    ∃ σ : ColouringPair N h.downFoam (membrane hs') ≃ ColouringPair N (membrane hs) h₁.downFoam,
      ∀ p, lift (σ p).1.1 = p.1.2 ∧
        (membrane hs).bottomPigments (σ p).1.1 = h.downFoam.bottomPigments p.1.1 ∧
        h₁.downFoam.topPigments (σ p).1.2 = (membrane hs').topPigments p.1.2 := by
  have ex₁ := fun y : Colouring N (membraneFoam hs) =>
    h₁.carriesColourings_down.exists_bottom _ ((membrane hs).isColouring_topPigments y)
  have ex := fun y : Colouring N (membraneFoam hs) =>
    h.carriesColourings_down.exists_bottom _ ((membrane hs).isColouring_bottomPigments y)
  let fwd : ColouringPair N h.downFoam (membrane hs') → ColouringPair N (membrane hs) h₁.downFoam :=
    fun p => ⟨(lift.symm p.1.2, (ex₁ (lift.symm p.1.2)).choose),
      (ex₁ (lift.symm p.1.2)).choose_spec.symm⟩
  let bwd : ColouringPair N (membrane hs) h₁.downFoam → ColouringPair N h.downFoam (membrane hs') :=
    fun q => ⟨((ex q.1.1).choose, lift q.1.1), by
      rw [h.carriesColourings_down.top_eq, (ex q.1.1).choose_spec]
      exact (hlb q.1.1).symm⟩
  have hbottom : ∀ p : ColouringPair N h.downFoam (membrane hs'),
      (membrane hs).bottomPigments (lift.symm p.1.2) = h.downFoam.bottomPigments p.1.1 :=
    fun p => h.bottom_lift_symm hs hs' lift p hlb
  refine ⟨⟨fwd, bwd, fun p => ?_, fun q => ?_⟩, fun p => ⟨lift.apply_symm_apply _, hbottom p, ?_⟩⟩
  · refine Subtype.ext (Prod.ext (h.carriesColourings_down.eq_of_bottom _ _ ?_)
      (lift.apply_symm_apply _))
    exact (ex (lift.symm p.1.2)).choose_spec.trans (hbottom p)
  · have e : lift.symm (lift q.1.1) = q.1.1 := lift.symm_apply_apply _
    refine Subtype.ext (Prod.ext e (h₁.carriesColourings_down.eq_of_bottom _ _ ?_))
    exact ((ex₁ (lift.symm (lift q.1.1))).choose_spec.trans
      (congrArg _ e)).trans q.2
  · show h₁.downFoam.topPigments (ex₁ (lift.symm p.1.2)).choose = _
    rw [h₁.carriesColourings_down.top_eq, (ex₁ (lift.symm p.1.2)).choose_spec]
    exact (hlt _).symm.trans (congrArg _ (lift.apply_symm_apply _))

/-- The edges of the circles of two pigments in a coloured membrane foam, with their ends. -/
theorem membrane_edge_cases (y : Colouring N (membraneFoam hs)) {i j : Fin N}
    {u : (membraneFoam hs).Side} (hu : y.IsCircleSide i j u) :
    (∃ p, edge (membraneFoam hs).vertex u = s((p, (0 : ℝ)), (p, 1 / 2)) ∧
      Parted (Γ.coloursAt ((membrane hs).bottomPigments y) p) i j) ∨
    (∃ p, edge (membraneFoam hs).vertex u = s((p, (1 : ℝ)), (p, 1 / 2)) ∧
      Parted (Γ₁.coloursAt ((membrane hs).topPigments y) p) i j) ∨
    ∃ k, edge (membraneFoam hs).vertex u = s((P k, (1 / 2 : ℝ)), (P (k + 1), 1 / 2)) := by
  obtain ⟨a, ha⟩ : ∃ a, y.pigments (membraneFan Γ Γ₁ (Sum.inr (Sum.inr ())) 0) = {a} :=
    Finset.card_eq_one.1 ((y.2.1 _).trans (membraneLabel_membraneFan _ _))
  rcases y.membrane_circleSide_cases
      (γ := (membrane hs).bottomPigments y) (γ' := (membrane hs).topPigments y) (a := a)
      (fun e l => by rw [pigments_membraneFan, ← bottomPigments_membrane])
      (fun e l => by rw [pigments_membraneFan, ← topPigments_membrane])
      (fun l => by rw [pigments_membraneFan, ha]) hu with
    h' | h' | ⟨k, hk, -⟩
  exacts [Or.inl h', Or.inr (Or.inl h'), Or.inr (Or.inr ⟨_, hk⟩)]

/-- Over and under the points at which the two webs part the pigments run circles of a membrane
foam. -/
theorem membrane_verticals (y : Colouring N (membraneFoam hs)) {i j : Fin N} {p : ℝ × ℝ} :
    (Parted (Γ.coloursAt ((membrane hs).bottomPigments y) p) i j →
      ∃ u, y.IsCircleSide i j u ∧
        edge (membraneFoam hs).vertex u = s((p, (0 : ℝ)), (p, 1 / 2))) ∧
    (Parted (Γ₁.coloursAt ((membrane hs).topPigments y) p) i j →
      ∃ u, y.IsCircleSide i j u ∧
        edge (membraneFoam hs).vertex u = s((p, (1 : ℝ)), (p, 1 / 2))) :=
  ⟨y.exists_circleSide_lowerVertical
      (fun e l => by rw [pigments_membraneFan, ← bottomPigments_membrane]),
    y.exists_circleSide_upperVertical
      (fun e l => by rw [pigments_membraneFan, ← topPigments_membrane])⟩

variable (hedge : ∀ y i j ε,
    (∃ u, (lift y).IsCircleSide i j u ∧ edge (membraneFoam hs').vertex u = ε) ↔
      ∃ u, y.IsCircleSide i j u ∧ edge (membraneFoam hs).vertex u = ε)
  (hnot : ∀ (y : Colouring N (membraneFoam hs)) i j, ∃ k, ¬ ∃ u, y.IsCircleSide i j u ∧
    edge (membraneFoam hs).vertex u = s((P k, (1 / 2 : ℝ)), (P (k + 1), 1 / 2)))

include hedge hnot in
open Classical in
/-- Corresponding pairs have as many positive circles. -/
theorem positiveCircleCount_exchange (p : ColouringPair N h.downFoam (membrane hs'))
    (q : ColouringPair N (membrane hs) h₁.downFoam) (hq : lift q.1.1 = p.1.2)
    (F : FoamBetween PlaneWeb.empty Γ) (G : FoamBetween Γ₁' PlaneWeb.empty)
    (x : Colouring N F.toFoam) (z : Colouring N G.toFoam)
    (hx : F.topPigments x = h.downFoam.bottomPigments p.1.1)
    (hz : (membrane hs').topPigments p.1.2 = G.bottomPigments z)
    (hx' : F.topPigments x = (membrane hs).bottomPigments q.1.1)
    (hz' : h₁.downFoam.topPigments q.1.2 = G.bottomPigments z) (i j : Fin N) :
    (fillPair p F G x z hx hz).positiveCircleCount i j =
      (fillPair q F G x z hx' hz').positiveCircleCount i j := by
  set y := q.1.1 with hy
  set γ := (membrane hs).bottomPigments y with hγ
  set γ₁ := (membrane hs).topPigments y with hγ₁
  have hTγ : h.downFoam.bottomPigments p.1.1 = γ := hx.symm.trans hx'
  have hTγ₁ : h₁.downFoam.bottomPigments q.1.2 = γ₁ := q.2.symm
  -- the circle edges of the four foams
  have hT := h.straight_circleEdge_iff p.1.1 (γ := γ)
    (fun u => ((h.downFoam_pigments p.1.1).1 u).trans (by rw [hTγ])) i j
  have hT₁ := h₁.straight_circleEdge_iff q.1.2 (γ := γ₁)
    (fun u => ((h₁.downFoam_pigments q.1.2).1 u).trans (by rw [hTγ₁])) i j
  have hM : ∀ ε, (∃ u, p.1.2.IsCircleSide i j u ∧ edge (membraneFoam hs').vertex u = ε) ↔
      ∃ u, y.IsCircleSide i j u ∧ edge (membraneFoam hs).vertex u = ε := by
    rw [← hq]; exact hedge y i j
  have lev : subdivisionLevel false 0 = 0 ∧ subdivisionLevel false 1 = 1 / 3 ∧
      subdivisionLevel false 2 = 2 / 3 ∧ subdivisionLevel false 3 = 1 := by
    norm_num [subdivisionLevel]
  let E : Fin 4 → Prop := fun k => ∃ u, y.IsCircleSide i j u ∧
    edge (membraneFoam hs).vertex u = s((P k, (1 / 2 : ℝ)), (P (k + 1), 1 / 2))
  -- paths in the middle storeys
  have inP : ∀ K : SimpleGraph ((ℝ × ℝ) × ℝ),
      (∀ a b, MiddleEdge p i j s(a, b) → K.Reachable a b) →
      (∀ a b, (∃ u, y.IsCircleSide i j u ∧ edge (membraneFoam hs).vertex u = s(a, b)) →
        K.Reachable (secondStorey a) (secondStorey b)) ∧
      ∀ pt, (Parted (Γ.coloursAt γ pt) i j → K.Reachable (pt, 1 / 8) (pt, 1 / 6) ∧
          K.Reachable (pt, 1 / 8) (pt, 5 / 24) ∧ K.Reachable (pt, 1 / 8) (pt, 1 / 4) ∧
          K.Reachable (pt, 1 / 8) (pt, 3 / 8)) ∧
        (Parted (Γ₁.coloursAt γ₁ pt) i j → K.Reachable (pt, 3 / 8) (pt, 1 / 2)) := by
    intro K hK
    have hmem : ∀ a b, (∃ u, y.IsCircleSide i j u ∧
        edge (membraneFoam hs).vertex u = s(a, b)) →
        K.Reachable (secondStorey a) (secondStorey b) := fun a b hab => by
      obtain ⟨u, hu, he⟩ := (hM _).2 hab
      exact hK _ _ (Or.inr ⟨u, hu, (congrArg (Sym2.map secondStorey) he).trans (by simp)⟩)
    refine ⟨hmem, fun pt => ⟨fun hp => ?_, fun hp => ?_⟩⟩
    · have st : ∀ (l : Fin 3), K.Reachable (firstStorey (pt, subdivisionLevel false l.castSucc))
          (firstStorey (pt, subdivisionLevel false l.succ)) := fun l => by
        obtain ⟨u, hu, he⟩ := (hT _).2 ⟨pt, l, hp, rfl⟩
        exact hK _ _ (Or.inl ⟨u, hu, (congrArg (Sym2.map firstStorey) he).trans (by simp)⟩)
      have s₀ := st 0
      have s₁ := st 1
      have s₂ := st 2
      have s₃ := hmem _ _ ((membrane_verticals hs y).1 hp)
      simp [firstStorey, secondStorey, lev] at s₀ s₁ s₂ s₃
      norm_num at s₀ s₁ s₂ s₃ ⊢
      exact ⟨s₀, s₀.trans s₁, s₀.trans (s₁.trans s₂), (s₀.trans (s₁.trans s₂)).trans s₃⟩
    · have s₃ := hmem _ _ ((membrane_verticals hs y).2 hp)
      simp [secondStorey] at s₃
      norm_num at s₃ ⊢
      exact s₃.symm
  have inQ : ∀ K : SimpleGraph ((ℝ × ℝ) × ℝ),
      (∀ a b, MiddleEdge q i j s(a, b) → K.Reachable a b) →
      (∀ a b, (∃ u, y.IsCircleSide i j u ∧ edge (membraneFoam hs).vertex u = s(a, b)) →
        K.Reachable (firstStorey a) (firstStorey b)) ∧
      ∀ pt, (Parted (Γ.coloursAt γ pt) i j → K.Reachable (pt, 1 / 8) (pt, 3 / 16)) ∧
        (Parted (Γ₁.coloursAt γ₁ pt) i j → K.Reachable (pt, 3 / 16) (pt, 1 / 2) ∧
          K.Reachable (pt, 1 / 4) (pt, 1 / 2) ∧ K.Reachable (pt, 1 / 3) (pt, 1 / 2) ∧
          K.Reachable (pt, 5 / 12) (pt, 1 / 2)) := by
    intro K hK
    have hmem : ∀ a b, (∃ u, y.IsCircleSide i j u ∧
        edge (membraneFoam hs).vertex u = s(a, b)) →
        K.Reachable (firstStorey a) (firstStorey b) := by
      rintro a b ⟨u, hu, he⟩
      exact hK _ _ (Or.inl ⟨u, hu, (congrArg (Sym2.map firstStorey) he).trans (by simp)⟩)
    refine ⟨hmem, fun pt => ⟨fun hp => ?_, fun hp => ?_⟩⟩
    · have s₃ := hmem _ _ ((membrane_verticals hs y).1 hp)
      simp [firstStorey] at s₃
      norm_num at s₃ ⊢
      exact s₃
    · have st : ∀ (l : Fin 3), K.Reachable (secondStorey (pt, subdivisionLevel false l.castSucc))
          (secondStorey (pt, subdivisionLevel false l.succ)) := fun l => by
        obtain ⟨u, hu, he⟩ := (hT₁ _).2 ⟨pt, l, hp, rfl⟩
        exact hK _ _ (Or.inr ⟨u, hu, (congrArg (Sym2.map secondStorey) he).trans (by simp)⟩)
      have s₀ := st 0
      have s₁ := st 1
      have s₂ := st 2
      have s₃ := (hmem _ _ ((membrane_verticals hs y).2 hp)).symm
      simp [firstStorey, secondStorey, lev] at s₀ s₁ s₂ s₃
      norm_num at s₀ s₁ s₂ s₃ ⊢
      exact ⟨s₃.trans (s₀.trans (s₁.trans s₂)), s₀.trans (s₁.trans s₂), s₁.trans s₂, s₂⟩
  -- the shapes of the middle edges
  have casesP : ∀ ε, MiddleEdge p i j ε →
      (∃ pt a b, Parted (Γ.coloursAt γ pt) i j ∧ ε = s((pt, a), (pt, b)) ∧
        (a, b) ∈ ([(1 / 8, 1 / 6), (1 / 6, 5 / 24), (5 / 24, 1 / 4), (1 / 4, 3 / 8)] :
          List (ℝ × ℝ))) ∨
      (∃ pt, Parted (Γ₁.coloursAt γ₁ pt) i j ∧ ε = s((pt, 1 / 2), (pt, 3 / 8))) ∨
      ∃ k, ε = s((P k, 3 / 8), (P (k + 1), 3 / 8)) ∧ E k := by
    rintro ε (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · obtain ⟨pt, l, hp, he⟩ := (hT _).1 ⟨u, hu, rfl⟩
      refine Or.inl ⟨pt, (subdivisionLevel false l.castSucc + 1) / 8,
        (subdivisionLevel false l.succ + 1) / 8, hp,
        (congrArg (Sym2.map firstStorey) he).trans (by simp [firstStorey]), ?_⟩
      fin_cases l <;> norm_num [subdivisionLevel]
    · obtain ⟨w, hw, he⟩ := (hM _).1 ⟨u, hu, rfl⟩
      have he' : edge (membrane hs').vertex u = edge (membraneFoam hs).vertex w := he.symm
      rw [he']
      rcases membrane_edge_cases hs y hw with ⟨pt, e, hp⟩ | ⟨pt, e, hp⟩ | ⟨k, e⟩
      · exact Or.inl ⟨pt, 1 / 4, 3 / 8, hp, by rw [e]; norm_num [secondStorey], by simp⟩
      · exact Or.inr (Or.inl ⟨pt, hp, by rw [e]; norm_num [secondStorey]⟩)
      · exact Or.inr (Or.inr ⟨k, by rw [e]; norm_num [secondStorey], w, hw, e⟩)
  have casesQ : ∀ ε, MiddleEdge q i j ε →
      (∃ pt, Parted (Γ.coloursAt γ pt) i j ∧ ε = s((pt, 1 / 8), (pt, 3 / 16))) ∨
      (∃ pt a b, Parted (Γ₁.coloursAt γ₁ pt) i j ∧ ε = s((pt, a), (pt, b)) ∧
        (a, b) ∈ ([(1 / 4, 3 / 16), (1 / 4, 1 / 3), (1 / 3, 5 / 12), (5 / 12, 1 / 2)] :
          List (ℝ × ℝ))) ∨
      ∃ k, ε = s((P k, 3 / 16), (P (k + 1), 3 / 16)) ∧ E k := by
    rintro ε (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · rcases membrane_edge_cases hs y hu with ⟨pt, e, hp⟩ | ⟨pt, e, hp⟩ | ⟨k, e⟩
      · exact Or.inl ⟨pt, hp, (congrArg (Sym2.map firstStorey) e).trans
          (by norm_num [firstStorey])⟩
      · exact Or.inr (Or.inl ⟨pt, 1 / 4, 3 / 16, hp, (congrArg (Sym2.map firstStorey) e).trans
          (by norm_num [firstStorey]), by simp⟩)
      · exact Or.inr (Or.inr ⟨k, (congrArg (Sym2.map firstStorey) e).trans
          (by norm_num [firstStorey]), u, hu, e⟩)
    · obtain ⟨pt, l, hp, he⟩ := (hT₁ _).1 ⟨u, hu, rfl⟩
      refine Or.inr (Or.inl ⟨pt, (subdivisionLevel false l.castSucc + 1) / 4,
        (subdivisionLevel false l.succ + 1) / 4, hp,
        (congrArg (Sym2.map secondStorey) he).trans (by simp [secondStorey]), ?_⟩)
      fin_cases l <;> norm_num [subdivisionLevel]
  have orient : ∀ {K : SimpleGraph ((ℝ × ℝ) × ℝ)} (f : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) {a b u v},
      s(a, b) = s(u, v) → K.Reachable (f u) (f v) → K.Reachable (f a) (f b) := by
    intro K f a b u v e r
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [r, r.symm]
  let f : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun v =>
    if v.2 = 3 / 8 then (v.1, 3 / 16) else if 1 / 8 < v.2 ∧ v.2 < 1 / 2 then (v.1, 1 / 8) else v
  let g : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun v =>
    if v.2 = 3 / 16 then (v.1, 3 / 8) else if 1 / 8 < v.2 ∧ v.2 < 1 / 2 then (v.1, 1 / 2) else v
  refine positiveCircleCount_fillPair_eq p q F G x z hx hz hx' hz' i j f g ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_
  · rintro ⟨pt, t⟩ (ht | ht) <;> simp only at ht <;> simp only [f] <;>
      rw [if_neg (by intro e; linarith), if_neg (by rintro ⟨e₁, e₂⟩; linarith)]
  · rintro ⟨pt, t⟩ (ht | ht) <;> simp only at ht <;> simp only [g] <;>
      rw [if_neg (by intro e; linarith), if_neg (by rintro ⟨e₁, e₂⟩; linarith)]
  · intro v hv
    suffices ∀ e, MiddleEdge p i j e → v ∈ e → e = if v.2 ≤ 1 / 8 then
        s((v.1, 1 / 8), (v.1, 1 / 6)) else s((v.1, 1 / 2), (v.1, 3 / 8)) from
      fun e e' he he' hve hve' => (this e he hve).trans (this e' he' hve').symm
    intro e he hve
    rcases casesP e he with ⟨pt, a, b, -, rfl, hab⟩ | ⟨pt, -, rfl⟩ | ⟨k, rfl, -⟩ <;>
      rcases Sym2.mem_iff.1 hve with rfl | rfl <;> simp at hv ⊢
    · fin_cases hab <;> first
        | (norm_num at hv; done)
        | norm_num
    · fin_cases hab <;> norm_num at hv
    all_goals norm_num at hv <;> norm_num
  · intro v hv
    suffices ∀ e, MiddleEdge q i j e → v ∈ e → e = if v.2 ≤ 1 / 8 then
        s((v.1, 1 / 8), (v.1, 3 / 16)) else s((v.1, 5 / 12), (v.1, 1 / 2)) from
      fun e e' he he' hve hve' => (this e he hve).trans (this e' he' hve').symm
    intro e he hve
    rcases casesQ e he with ⟨pt, -, rfl⟩ | ⟨pt, a, b, -, rfl, hab⟩ | ⟨k, rfl, -⟩ <;>
      rcases Sym2.mem_iff.1 hve with rfl | rfl <;> simp at hv ⊢
    all_goals first
      | (fin_cases hab <;> first
          | (norm_num at hv; done)
          | norm_num)
      | norm_num at hv
  · intro e v he hve K hK
    obtain ⟨hmem, hv₀⟩ := inP K hK
    have low : ∀ pt, Parted (Γ.coloursAt γ pt) i j → ∀ t ∈ ([1 / 8, 1 / 6, 5 / 24, 1 / 4, 3 / 8] :
        List ℝ), ∃ w : (ℝ × ℝ) × ℝ, (w.2 ≤ 1 / 8 ∨ 1 / 2 ≤ w.2) ∧ K.Reachable (pt, t) w := by
      intro pt hp t ht
      obtain ⟨r₁, r₂, r₃, r₄⟩ := (hv₀ pt).1 hp
      refine ⟨(pt, 1 / 8), Or.inl le_rfl, ?_⟩
      fin_cases ht
      exacts [.refl _, r₁.symm, r₂.symm, r₃.symm, r₄.symm]
    rcases casesP e he with ⟨pt, a, b, hp, rfl, hab⟩ | ⟨pt, hp, rfl⟩ | ⟨k, rfl, hk⟩
    · fin_cases hab <;> rcases Sym2.mem_iff.1 hve with rfl | rfl <;> apply low pt hp <;> simp
    · refine ⟨(pt, 1 / 2), Or.inr le_rfl, ?_⟩
      rcases Sym2.mem_iff.1 hve with rfl | rfl
      exacts [.refl _, (hv₀ pt).2 hp]
    · have hreach : ∀ l, E l → K.Reachable (P l, (3 / 8 : ℝ)) (P (l + 1), 3 / 8) := fun l hl => by
        have r := hmem _ _ hl
        simp [secondStorey] at r
        norm_num at r ⊢
        exact r
      have out : ∀ l, E l → ∃ w : (ℝ × ℝ) × ℝ, (w.2 ≤ 1 / 8 ∨ 1 / 2 ≤ w.2) ∧
          K.Reachable (P l, 3 / 8) w := fun l hl => by
        refine exists_reachable_of_ring (Q := fun l => (P l, (3 / 8 : ℝ))) hreach (hnot y i j)
          (fun m hm => ?_) hl
        obtain ⟨u, hu, he'⟩ := (hM _).2 hm
        obtain ⟨ε', hε', hne, hv'⟩ := exists_other_middleEdge p F G x z hx hz
          (ε := s((P m, (3 / 8 : ℝ)), (P (m + 1), 3 / 8))) (v := (P (m + 1), 3 / 8))
          (Or.inr ⟨u, hu, (congrArg (Sym2.map secondStorey) he').trans
            (by norm_num [secondStorey])⟩) (Sym2.mem_mk_right _ _) (by norm_num) (by norm_num)
        rcases casesP ε' hε' with ⟨pt, a, b, hp, rfl, hab⟩ | ⟨pt, hp, rfl⟩ | ⟨l', rfl, hl'⟩
        · left
          obtain rfl : P (m + 1) = pt := by
            rcases Sym2.mem_iff.1 hv' with e | e <;> exact congrArg Prod.fst e
          obtain ⟨w, hw, hr⟩ := low _ hp (3 / 8) (by simp)
          exact ⟨w, hw, hr⟩
        · left
          obtain rfl : P (m + 1) = pt := by
            rcases Sym2.mem_iff.1 hv' with e | e <;> exact congrArg Prod.fst e
          exact ⟨(_, 1 / 2), Or.inr le_rfl, (hv₀ _).2 hp⟩
        · right
          rcases Sym2.mem_iff.1 hv' with e | e <;>
            have := hs.corner_injective (congrArg Prod.fst e)
          · exact this ▸ hl'
          · exact absurd (by rw [add_right_cancel this]) hne
      rcases Sym2.mem_iff.1 hve with rfl | rfl
      · exact out k hk
      · obtain ⟨w, hw, hr⟩ := out k hk
        exact ⟨w, hw, (hreach k hk).symm.trans hr⟩
  · intro e v he hve K hK
    obtain ⟨hmem, hv₀⟩ := inQ K hK
    have high : ∀ pt, Parted (Γ₁.coloursAt γ₁ pt) i j → ∀ t ∈ ([3 / 16, 1 / 4, 1 / 3, 5 / 12,
        1 / 2] : List ℝ), ∃ w : (ℝ × ℝ) × ℝ, (w.2 ≤ 1 / 8 ∨ 1 / 2 ≤ w.2) ∧
          K.Reachable (pt, t) w := by
      intro pt hp t ht
      obtain ⟨r₁, r₂, r₃, r₄⟩ := (hv₀ pt).2 hp
      refine ⟨(pt, 1 / 2), Or.inr le_rfl, ?_⟩
      fin_cases ht
      exacts [r₁, r₂, r₃, r₄, .refl _]
    rcases casesQ e he with ⟨pt, hp, rfl⟩ | ⟨pt, a, b, hp, rfl, hab⟩ | ⟨k, rfl, hk⟩
    · refine ⟨(pt, 1 / 8), Or.inl le_rfl, ?_⟩
      rcases Sym2.mem_iff.1 hve with rfl | rfl
      exacts [.refl _, ((hv₀ pt).1 hp).symm]
    · fin_cases hab <;> rcases Sym2.mem_iff.1 hve with rfl | rfl <;> apply high pt hp <;> simp
    · have hreach : ∀ l, E l → K.Reachable (P l, (3 / 16 : ℝ)) (P (l + 1), 3 / 16) := fun l hl => by
        have r := hmem _ _ hl
        simp [firstStorey] at r
        norm_num at r ⊢
        exact r
      have out : ∀ l, E l → ∃ w : (ℝ × ℝ) × ℝ, (w.2 ≤ 1 / 8 ∨ 1 / 2 ≤ w.2) ∧
          K.Reachable (P l, 3 / 16) w := fun l hl => by
        refine exists_reachable_of_ring (Q := fun l => (P l, (3 / 16 : ℝ))) hreach (hnot y i j)
          (fun m hm => ?_) hl
        obtain ⟨u, hu, he'⟩ := hm
        obtain ⟨ε', hε', hne, hv'⟩ := exists_other_middleEdge q F G x z hx' hz'
          (ε := s((P m, (3 / 16 : ℝ)), (P (m + 1), 3 / 16))) (v := (P (m + 1), 3 / 16))
          (Or.inl ⟨u, hu, (congrArg (Sym2.map firstStorey) he').trans
            (by norm_num [firstStorey])⟩) (Sym2.mem_mk_right _ _) (by norm_num) (by norm_num)
        rcases casesQ ε' hε' with ⟨pt, hp, rfl⟩ | ⟨pt, a, b, hp, rfl, hab⟩ | ⟨l', rfl, hl'⟩
        · left
          obtain rfl : P (m + 1) = pt := by
            rcases Sym2.mem_iff.1 hv' with e | e <;> exact congrArg Prod.fst e
          exact ⟨(_, 1 / 8), Or.inl le_rfl, ((hv₀ _).1 hp).symm⟩
        · left
          obtain rfl : P (m + 1) = pt := by
            rcases Sym2.mem_iff.1 hv' with e | e <;> exact congrArg Prod.fst e
          obtain ⟨w, hw, hr⟩ := high _ hp (3 / 16) (by simp)
          exact ⟨w, hw, hr⟩
        · right
          rcases Sym2.mem_iff.1 hv' with e | e <;>
            have := hs.corner_injective (congrArg Prod.fst e)
          · exact this ▸ hl'
          · exact absurd (by rw [add_right_cancel this]) hne
      rcases Sym2.mem_iff.1 hve with rfl | rfl
      · exact out k hk
      · obtain ⟨w, hw, hr⟩ := out k hk
        exact ⟨w, hw, (hreach k hk).symm.trans hr⟩
  · intro a b hab K hK
    obtain ⟨hmem, hv₀⟩ := inQ K hK
    rcases casesP _ hab with ⟨pt, c, d, hp, e, hcd⟩ | ⟨pt, hp, e⟩ | ⟨k, e, hy'⟩ <;>
      refine orient f e ?_
    · fin_cases hcd <;> norm_num [f]
      exact (hv₀ pt).1 hp
    · norm_num [f]
      exact ((hv₀ pt).2 hp).1.symm
    · have r := hmem _ _ hy'
      simp [firstStorey] at r
      norm_num [f] at r ⊢
      exact r
  · intro a b hab K hK
    obtain ⟨hmem, hv₀⟩ := inP K hK
    rcases casesQ _ hab with ⟨pt, hp, e⟩ | ⟨pt, c, d, hp, e, hcd⟩ | ⟨k, e, hy'⟩ <;>
      refine orient g e ?_
    · norm_num [g]
      exact ((hv₀ pt).1 hp).2.2.2
    · fin_cases hcd <;> norm_num [g]
      exact ((hv₀ pt).2 hp).symm
    · have r := hmem _ _ hy'
      simp [secondStorey] at r
      norm_num [g] at r ⊢
      exact r

include hlb hlt hedge hnot in
open Classical in
/-- **Exchange.**  A straight foam and then a membrane foam have the colour matrices of the
membrane foam and then the straight foam. -/
theorem colourMatrix_downFoam_membrane
    (hχ : ∀ y (S : Finset (Fin N) → Prop), IsCurveSelection S →
      eulerChar (membraneFoam hs').vertex (Finset.univ.filter fun t => S ((lift y).pigments t)) =
        eulerChar (membraneFoam hs).vertex (Finset.univ.filter fun t => S (y.pigments t))) :
    colourMatrix N h.downFoam * colourMatrix N (membrane hs') =
      colourMatrix N (membrane hs) * colourMatrix N h₁.downFoam := by
  obtain ⟨σ, hσ⟩ := h.exists_pairEquiv h₁ hs hs' lift hlb hlt
  have num : ∀ {Δ Δ' : PlaneWeb} {par : Fin Δ'.numEdges → Fin Δ.numEdges}
      (k : IsSubdivision Δ Δ' par) (c : Colouring N k.downFoam.toFoam),
      k.downFoam.numerator c = 1 := fun k c => by
    simp [DecoratedFoam.numerator, k.carriesColourings_down.decoration_eq_one (N := N)]
  refine colourMatrix_mul_eq (num h) (numerator_membrane hs') (numerator_membrane hs) (num h₁)
    σ (fun p => (hσ p).2.1) (fun p => (hσ p).2.2) fun p F G x z hx hz hx' hz' => ?_
  refine colourWeight_fillPair_eq p (σ p) F G x z hx hz hx' hz' ?_
    (h.positiveCircleCount_exchange h₁ hs hs' lift hedge hnot p (σ p) (hσ p).1 F G x z
      hx hz hx' hz')
  intro S hS
  have e₀ : eulerChar h.downFoam.vertex (Finset.univ.filter fun t => S (p.1.1.pigments t)) = 0 :=
    h.eulerChar_straight_select p.1.1 (h.downFoam.isColouring_bottomPigments p.1.1)
      (h.downFoam_pigments p.1.1).1 hS
  have e₁ : eulerChar h₁.downFoam.vertex
      (Finset.univ.filter fun t => S ((σ p).1.2.pigments t)) = 0 :=
    h₁.eulerChar_straight_select (σ p).1.2 (h₁.downFoam.isColouring_bottomPigments _)
      (h₁.downFoam_pigments (σ p).1.2).1 hS
  have e₂ : eulerChar (membrane hs').vertex
      (Finset.univ.filter fun t => S ((lift (σ p).1.1).pigments t)) =
        eulerChar (membrane hs).vertex (Finset.univ.filter fun t => S ((σ p).1.1.pigments t)) :=
    hχ (σ p).1.1 S hS
  rw [(hσ p).1] at e₂
  rw [e₀, e₁, zero_add, add_zero]
  exact e₂

end IsSubdivision

end GlFoam
