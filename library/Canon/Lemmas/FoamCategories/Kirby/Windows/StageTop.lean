/-
Canonical classes of one planar stage, lifted to towers.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandPlanar
import Canon.Lemmas.FoamCategories.Kirby.Windows.PointDots

/-!
# Moves of one stage

The canonical class between two planar stages lifts to the towers around them.  The lift is
determined by its place and passes every dot at a point of a stage exactly: at another stage as
the lifts commute, at its own as dots at boundary points are natural.

## Main definitions

* `FoamCat.IsTopMove`: the lift of a canonical class at a place.

## Main results

* `FoamCat.IsTopMove.eq`, `FoamCat.IsTopMove.exists_isLift`: it is determined by its place.
* `FoamCat.IsTopMove.comm_dot`: it passes dots.
* `FoamCat.IsTopMove.comp_back`: with the move back it is two dots.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

variable {k : Type} [CommRing k]

variable {n b pos : ℕ} {S S' : List TowerStage} {hS : towerAfter n S = b}
  {hS' : towerAfter n S' = b}

/-- **The lift of the canonical class of a stage** at the place `pos`. -/
def IsTopMove (pos : ℕ) (f : towerArrow k n S hS ⟶ towerArrow k n S' hS') : Prop :=
  ∃ (m c : ℕ) (h q q' : ℤ) (w w' : List PlanarPiece) (hp : IsPlanarWord m c w)
    (hp' : IsPlanarWord m c w') (ht : IsTopPair (planarObj k hp q) (planarObj k hp' q')),
    IsLift (B := [(h, q, w)]) (B' := [(h, q', w')]) (hB := hp.after) (hB' := hp'.after) pos
      (topClass h ht) f

variable {m c : ℕ} {h q q' : ℤ} {w w' : List PlanarPiece} {pre post : List TowerStage}

/-- **A move exists** at every stage with a canonical class. -/
theorem exists_isTopMove (hp : IsPlanarWord m c w) (hp' : IsPlanarWord m c w')
    (ht : IsTopPair (planarObj k hp q) (planarObj k hp' q')) (hm : towerAfter n pre = m)
    (hc : towerAfter c post = b) (eS : S = pre ++ ([(h, q, w)] ++ post))
    (eS' : S' = pre ++ ([(h, q', w')] ++ post)) :
    ∃ f : towerArrow k n S hS ⟶ towerArrow k n S' hS', IsTopMove pre.length f :=
  (exists_isLift (B := [(h, q, w)]) (B' := [(h, q', w')]) (hB := hp.after) (hB' := hp'.after)
    (topClass h ht) eS eS' hm hc).imp fun _ hf => ⟨m, c, h, q, q', w, w', hp, hp', ht, hf⟩

namespace IsTopMove

variable {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}

/-- The move is the lift of the class between the stages that are there. -/
theorem exists_isLift (hf : IsTopMove pos f) (hl : pre.length = pos) (hm : towerAfter n pre = m)
    (eS : S = pre ++ ([(h, q, w)] ++ post)) {post' : List TowerStage}
    (eS' : S' = pre ++ ([(h, q', w')] ++ post')) (hp : IsPlanarWord m c w)
    (hp' : IsPlanarWord m c w') :
    ∃ ht : IsTopPair (planarObj k hp q) (planarObj k hp' q'),
      IsLift (B := [(h, q, w)]) (B' := [(h, q', w')]) (hB := hp.after) (hB' := hp'.after) pos
        (topClass h ht) f := by
  obtain ⟨m₁, c₁, h₁, q₁, q₁', w₁, w₁', hp₁, hp₁', ht, hl'⟩ := hf
  have a := hl'
  obtain ⟨A, R, hA, hR, eA, eA', hlA, -⟩ := a
  obtain ⟨rfl, e, -⟩ := cut_stage (eS.symm.trans eA) (hl.trans hlA.symm)
  obtain ⟨-, e', -⟩ := cut_stage (eS'.symm.trans eA') rfl
  simp only [Prod.mk.injEq] at e e'
  obtain ⟨rfl, rfl, rfl⟩ := e
  obtain ⟨-, rfl, rfl⟩ := e'
  obtain rfl : m = m₁ := hm.symm.trans hA
  obtain rfl : c = c₁ := hp.after.symm.trans hp₁.after
  exact ⟨ht, hl'⟩

/-- **A move is determined by its place.** -/
theorem eq (hf : IsTopMove pos f) {f' : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    (hf' : IsTopMove pos f') : f = f' := by
  obtain ⟨m₁, c₁, h₁, q₁, q₁', w₁, w₁', hp₁, hp₁', ht, hl'⟩ := hf
  have a := hl'
  obtain ⟨A, R, hA, hR, eA, eA', hlA, -⟩ := a
  obtain ⟨ht', hl''⟩ := hf'.exists_isLift hlA hA eA eA' hp₁ hp₁'
  exact hl'.eq hl''

variable {T T' : List TowerStage} {hT : towerAfter n T = b} {hT' : towerAfter n T' = b}
  {D : towerArrow k n S hS ⟶ towerArrow k n T hT}
  {D' : towerArrow k n S' hS' ⟶ towerArrow k n T' hT'}
  {f' : towerArrow k n T hT ⟶ towerArrow k n T' hT'} {pos' : ℕ} {P : ℕ ⊕ ℕ}

/-- **A move passes every dot at a point.** -/
theorem comm_dot (hf : IsTopMove pos f) (hf' : IsTopMove pos f') (hD : IsPointDot pos' P D)
    (hD' : IsPointDot pos' P D') : D ≫ f' = f ≫ D' := by
  obtain ⟨m₁, c₁, h₁, q₁, q₁', w₁, w₁', hp₁, hp₁', ht, l⟩ := hf
  obtain ⟨m₂, c₂, h₂, q₂, q₂', w₂, w₂', hp₂, hp₂', ht₂, l'⟩ := hf'
  obtain ⟨md, cd, hd, qd, wd, hwd, x, hx, d⟩ := hD
  obtain ⟨md', cd', hd', qd', wd', hwd', x', hx', d'⟩ := hD'
  have a₁ := l
  have a₂ := l'
  have a₃ := d
  have a₄ := d'
  obtain ⟨A, R, hA, hR, eS, eS', hlA, -⟩ := a₁
  obtain ⟨A₂, R₂, hA₂, hR₂, eT, eT', hl₂, -⟩ := a₂
  obtain ⟨E, U, hE, hU, eD, eD₁, hlE, -⟩ := a₃
  obtain ⟨E', U', hE', hU', eD', eD₁', hlE', -⟩ := a₄
  rcases Decidable.eq_or_ne pos' pos with rfl | hne
  · obtain ⟨rfl, k₁, rfl⟩ := cut_stage (eS.symm.trans eD) (hlA.trans hlE.symm)
    obtain ⟨rfl, k₂, rfl⟩ := cut_stage (eS'.symm.trans eD') (hlA.trans hlE'.symm)
    obtain ⟨rfl, k₃, rfl⟩ := cut_stage (eD₁.symm.trans eT) (hlE.trans hl₂.symm)
    obtain ⟨-, k₄, -⟩ := cut_stage (eD₁'.symm.trans eT') (hlE.trans hl₂.symm)
    simp only [Prod.mk.injEq] at k₁ k₂ k₃ k₄
    obtain ⟨rfl, rfl, rfl⟩ := k₁
    obtain ⟨rfl, rfl, rfl⟩ := k₂
    obtain ⟨rfl, rfl, rfl⟩ := k₃
    obtain ⟨-, rfl, rfl⟩ := k₄
    obtain rfl : m₁ = md := hA.symm.trans hE
    obtain rfl : m₁ = md' := hA.symm.trans hE'
    obtain rfl : m₁ = m₂ := hA.symm.trans hA₂
    obtain rfl : c₁ = cd := hp₁.after.symm.trans hwd
    obtain rfl : c₁ = cd' := hp₁'.after.symm.trans hwd'
    obtain rfl : c₁ = c₂ := hp₁.after.symm.trans hp₂.after
    obtain rfl := hx.unique hx'
    have e := d.comp l'
    rw [stageDot_topClass h₁ ht ht₂ x] at e
    exact e.eq (l.comp d')
  · have hlt : A.length < E.length ∨ E.length < A.length := by omega
    obtain ⟨k₁, j₁⟩ := stage_outside (eD.symm.trans eS) (eD₁.symm.trans eT) rfl
      (hlA.trans hl₂.symm) (by rcases hlt with h | h <;> [left; right] <;> (try simp) <;> omega)
      hE hwd hwd
    obtain ⟨k₂, j₂⟩ := stage_outside (eD'.symm.trans eS') (eD₁'.symm.trans eT') rfl
      (hlA.trans hl₂.symm) (by rcases hlt with h | h <;> [left; right] <;> (try simp) <;> omega)
      hE' hwd' hwd'
    obtain ⟨k₃, j₃⟩ := stage_outside (eS.symm.trans eD) (eS'.symm.trans eD') rfl
      (hlE.trans hlE'.symm) (by rcases hlt with h | h <;> [right; left] <;> (try simp) <;> omega)
      hA hp₁.after hp₁'.after
    simp only [Prod.mk.injEq] at k₁ k₂ k₃
    obtain ⟨rfl, rfl, rfl⟩ := k₁
    obtain ⟨-, rfl, rfl⟩ := k₂
    obtain ⟨rfl, rfl, rfl⟩ := k₃
    obtain rfl : m₁ = m₂ := hA.symm.trans (j₁.trans hA₂)
    obtain rfl : c₁ = c₂ := hp₁.after.symm.trans hp₂.after
    obtain rfl : md = md' := hE.symm.trans (j₃.trans hE')
    obtain rfl : cd = cd' := hwd.symm.trans hwd'
    obtain rfl := hx.unique hx'
    rcases hlt with hlt | hlt
    · exact (IsLift.comm l d' d l' rfl (by simp; omega)).symm
    · exact IsLift.comm d l' l d' rfl (by simp; omega)

/-- **A move and the move back** are the dots at the two ends of an arc that is new in between. -/
theorem comp_back [Nontrivial k] {f₁ : towerArrow k n S' hS' ⟶ towerArrow k n T hT}
    {d d' : towerArrow k n S hS ⟶ towerArrow k n T hT} {D₀ D₁ : Diagram m c}
    {u : Fin m ⊕ Fin c} {P' : ℕ ⊕ ℕ} (hf : IsTopMove pos f) (hf₁ : IsTopMove pos f₁)
    (hd : IsPointDot pos P d) (hd' : IsPointDot pos P' d') (hl : pre.length = pos)
    (hm : towerAfter n pre = m) (eS : S = pre ++ ([(h, q, w)] ++ post))
    (eS' : S' = pre ++ ([(h, q + 1, w')] ++ post)) (eT : T = pre ++ ([(h, q + 2, w)] ++ post))
    (hp : IsPlanarWord m c w) (hp' : IsPlanarWord m c w') (hs : HasSmoothing k m w D₀ 0)
    (hs' : HasSmoothing k m w' D₁ 0) (hu : D₁.1 u ≠ D₀.1 u)
    (hP : Sum.map Fin.val Fin.val u = P) (hP' : Sum.map Fin.val Fin.val (D₁.1 u) = P') :
    f ≫ f₁ = d + d' := by
  obtain ⟨ht, l⟩ := hf.exists_isLift hl hm eS eS' hp hp'
  obtain ⟨ht', l'⟩ := hf₁.exists_isLift hl hm eS' eT hp' hp
  have key : ∀ {e : towerArrow k n S hS ⟶ towerArrow k n T hT} {R : ℕ ⊕ ℕ} {z : Fin m ⊕ Fin c},
      IsPointDot pos R e → Sum.map Fin.val Fin.val z = R →
      IsLift (B := [(h, q, w)]) (B' := [(h, q + 2, w)]) (hB := hp.after) (hB' := hp.after) pos
        (stageDot h q w hp.after (boundaryEquiv m c z)) e := by
    rintro e R z ⟨m₁, c₁, h₁, q₁, w₁, hw₁, x, hx, le⟩ hz
    have a := le
    obtain ⟨A, U, hA, -, eA, -, hlA, -⟩ := a
    obtain ⟨rfl, k₁, -⟩ := cut_stage (eS.symm.trans eA) (hl.trans hlA.symm)
    simp only [Prod.mk.injEq] at k₁
    obtain ⟨rfl, rfl, rfl⟩ := k₁
    obtain rfl : m = m₁ := hm.symm.trans hA
    obtain rfl : c = c₁ := hp.after.symm.trans hw₁
    obtain rfl := hx.unique (show IsPointAt R (boundaryEquiv m c z) by simpa [IsPointAt] using hz)
    exact le
  have e := l.comp l'
  rw [topClass_comp_back h ht hs hs' ht' (by ring) hu] at e
  exact e.eq ((key hd hP).add (key hd' hP'))

end IsTopMove

end FoamCat

end
