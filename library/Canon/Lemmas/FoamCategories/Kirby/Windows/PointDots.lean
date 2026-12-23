/-
Dots at boundary points of stages, as maps of towers.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.DotAlgebra
import Canon.Lemmas.FoamCategories.Kirby.Windows.Exchange
import Canon.Lemmas.FoamCategories.Kirby.Windows.StrandTrack

/-!
# Dots in towers

A dot at a point below or above a stage of a tower is the lift of the dot of the stage.  It is
determined by its place, two at one point vanish, any two commute, and the two ends of a strand
through the stage give one dot.

## Main definitions

* `FoamCat.IsPointDot`: the dot at a point below or above a stage of a tower.

## Main results

* `FoamCat.IsDotMap.isPointDot`: the map of a dot on straight strands.
* `FoamCat.IsPointDot.congr`, `FoamCat.IsPointDot.of_strand`: points with one dot.
* `FoamCat.IsPointDot.comp_self`, `FoamCat.IsPointDot.comm`: two dots.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n b pos : ℕ}

/-- The point `P` of a stage with `m` strands below and `c` above. -/
def IsPointAt {m c : ℕ} (P : ℕ ⊕ ℕ) (x : Fin (m + c)) : Prop :=
  Sum.map Fin.val Fin.val ((boundaryEquiv m c).symm x) = P

theorem IsPointAt.unique {m c : ℕ} {P : ℕ ⊕ ℕ} {x y : Fin (m + c)} (hx : IsPointAt P x)
    (hy : IsPointAt P y) : x = y :=
  (boundaryEquiv m c).symm.injective
    ((Fin.val_injective.sumMap Fin.val_injective) (hx.trans hy.symm))

theorem isPointAt_below {m c : ℕ} {p : ℕ} (hp : p < m) :
    IsPointAt (Sum.inl p) (boundaryEquiv m c (Sum.inl ⟨p, hp⟩)) := by
  simp [IsPointAt]

theorem isPointAt_above {m c : ℕ} {p : ℕ} (hp : p < c) :
    IsPointAt (Sum.inr p) (boundaryEquiv m c (Sum.inr ⟨p, hp⟩)) := by
  simp [IsPointAt]

/-- **The dot at the point `P` of the stage at the place `pos` of a tower.** -/
def IsPointDot (pos : ℕ) (P : ℕ ⊕ ℕ) {S S' : List TowerStage} {hS : towerAfter n S = b}
    {hS' : towerAfter n S' = b} (f : towerArrow k n S hS ⟶ towerArrow k n S' hS') : Prop :=
  ∃ (m c : ℕ) (h q : ℤ) (w : List PlanarPiece) (hw : wordAfter m w = c) (x : Fin (m + c)),
    IsPointAt P x ∧
      IsLift (B := [(h, q, w)]) (B' := [(h, q + 2, w)]) (hB := hw) (hB' := hw) pos
        (stageDot h q w hw x) f

variable {P P' : ℕ ⊕ ℕ} {S S' S'' : List TowerStage} {hS : towerAfter n S = b}
  {hS' : towerAfter n S' = b} {hS'' : towerAfter n S'' = b}
  {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}

/-- A dot exists at every point of a stage. -/
theorem exists_isPointDot {m c : ℕ} {pre post : List TowerStage} {h q : ℤ} {w : List PlanarPiece}
    (hw : wordAfter m w = c) (hm : towerAfter n pre = m) (hc : towerAfter c post = b)
    (eS : S = pre ++ ([(h, q, w)] ++ post)) (eS' : S' = pre ++ ([(h, q + 2, w)] ++ post))
    (x : Fin (m + c)) (hx : IsPointAt P x) :
    ∃ f : towerArrow k n S hS ⟶ towerArrow k n S' hS', IsPointDot pre.length P f :=
  (exists_isLift (B := [(h, q, w)]) (B' := [(h, q + 2, w)]) (hB := hw) (hB' := hw)
    (stageDot h q w hw x) eS eS' hm hc).imp fun _ hf =>
    ⟨m, c, h, q, w, hw, x, hx, hf⟩

/-- The stage at the place of a lift of one stage. -/
theorem cut_stage {x y : TowerStage} {pre pre' post post' : List TowerStage}
    (e : pre ++ ([x] ++ post) = pre' ++ ([y] ++ post')) (hl : pre.length = pre'.length) :
    pre = pre' ∧ x = y ∧ post = post' := by
  obtain ⟨h₁, h₂⟩ := List.append_inj e hl
  simp only [List.singleton_append, List.cons.injEq] at h₂
  exact ⟨h₁, h₂⟩

namespace IsPointDot

/-- **A dot is determined by its place.** -/
theorem eq (hf : IsPointDot pos P f) {f' : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    (hf' : IsPointDot pos P f') : f = f' := by
  obtain ⟨m, c, h, q, w, hw, x, hx, l⟩ := hf
  obtain ⟨m', c', h', q', w', hw', x', hx', l'⟩ := hf'
  obtain ⟨pre, post, hpre, hpost, eS, eS', hl, rfl⟩ := l
  obtain ⟨pre', post', hpre', hpost', eT, eT', hl', rfl⟩ := l'
  obtain ⟨rfl, e, rfl⟩ := cut_stage (eS.symm.trans eT) (hl.trans hl'.symm)
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  obtain rfl : m = m' := hpre.symm.trans hpre'
  obtain rfl : c = c' := hw.symm.trans hw'
  obtain rfl := hx.unique hx'
  rfl

/-- A dot at a point that carries the same dot of the stage. -/
theorem congr {m c : ℕ} {pre post : List TowerStage} {h q : ℤ} {w : List PlanarPiece}
    {hw : wordAfter m w = c} (eS : S = pre ++ ([(h, q, w)] ++ post)) (hm : towerAfter n pre = m)
    (hl : pre.length = pos) {x y : Fin (m + c)} (hx : IsPointAt P x) (hy : IsPointAt P' y)
    (e : DotSlides (castTop hw (wordComplex k m w)) x y 1) (hf : IsPointDot pos P f) :
    IsPointDot pos P' f := by
  obtain ⟨m', c', h', q', w', hw', x', hx', l⟩ := hf
  have l₀ := l
  obtain ⟨pre', post', hpre', hpost', eT, eT', hl', -⟩ := l₀
  obtain ⟨rfl, e', rfl⟩ := cut_stage (eS.symm.trans eT) (hl.trans hl'.symm)
  simp only [Prod.mk.injEq] at e'
  obtain ⟨rfl, rfl, rfl⟩ := e'
  obtain rfl : m = m' := hm.symm.trans hpre'
  obtain rfl : c = c' := hw.symm.trans hw'
  obtain rfl := hx.unique hx'
  rw [stageDot_eq_of_slides h q e] at l
  exact ⟨_, _, h, q, w, hw, y, hy, l⟩

/-- **The dot at the lower end of a strand is that at the upper end.** -/
theorem of_strand {pre post : List TowerStage} {h q : ℤ} {w : List PlanarPiece} {p p' : ℕ}
    (eS : S = pre ++ ([(h, q, w)] ++ post)) (hl : pre.length = pos)
    (hfit : Fits (towerAfter n pre) w) (hp : p < towerAfter n pre)
    (hs : strandAfter w p = some p') :
    IsPointDot pos (Sum.inl p) f ↔ IsPointDot pos (Sum.inr p') f := by
  obtain ⟨hp', hd⟩ := dotSlides_strandAfter (k := k) hfit hp hs
  exact ⟨congr (hw := rfl) eS rfl hl (isPointAt_below hp) (isPointAt_above hp') hd,
    congr (hw := rfl) eS rfl hl (isPointAt_above hp') (isPointAt_below hp) (hd.symm (one_mul 1))⟩

/-- **Two dots at one point vanish.** -/
theorem comp_self (hf : IsPointDot pos P f)
    {f' : towerArrow k n S' hS' ⟶ towerArrow k n S'' hS''} (hf' : IsPointDot pos P f') :
    f ≫ f' = 0 := by
  obtain ⟨m, c, h, q, w, hw, x, hx, l⟩ := hf
  obtain ⟨m', c', h', q', w', hw', x', hx', l'⟩ := hf'
  have l₀ := l
  have l₀' := l'
  obtain ⟨pre, post, hpre, hpost, eS, eS', hl, -⟩ := l₀
  obtain ⟨pre', post', hpre', hpost', eT, eT', hl', -⟩ := l₀'
  obtain ⟨rfl, e, rfl⟩ := cut_stage (eS'.symm.trans eT) (hl.trans hl'.symm)
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  obtain rfl : m = m' := hpre.symm.trans hpre'
  obtain rfl : c = c' := hw.symm.trans hw'
  obtain rfl := hx.unique hx'
  have hc := l.comp l'
  rw [stageDot_self] at hc
  have h0 := hc.smul (0 : k)
  rw [smul_zero] at h0
  exact (hc.eq h0).trans (zero_smul k _)

end IsPointDot

/-- A stage outside a window stays, and so do the strands below it. -/
theorem stage_outside {W W' pre post A A' R R' : List TowerStage} {x x' : TowerStage} {m c : ℕ}
    (e : pre ++ (W ++ post) = A ++ x :: R) (e' : pre ++ (W' ++ post) = A' ++ x' :: R')
    (hlen : W.length = W'.length) (hA : A.length = A'.length)
    (hout : A.length < pre.length ∨ pre.length + W.length ≤ A.length)
    (hpre : towerAfter n pre = m) (hW : towerAfter m W = c) (hW' : towerAfter m W' = c) :
    x = x' ∧ towerAfter n A = towerAfter n A' := by
  rcases hout with h | h
  · obtain ⟨D, h₁, h₂⟩ | ⟨D, h₁, h₂⟩ := List.append_eq_append_iff.1 e.symm
    · obtain ⟨d, D, rfl⟩ := List.exists_cons_of_ne_nil (l := D) fun hD => by
        rw [hD, List.append_nil] at h₁
        rw [h₁] at h
        omega
      simp only [List.cons_append, List.cons.injEq] at h₂
      obtain ⟨rfl, -⟩ := h₂
      subst h₁
      simp only [List.append_assoc, List.cons_append] at e'
      obtain ⟨rfl, h₃⟩ := List.append_inj e' hA
      exact ⟨(List.cons.inj h₃).1, rfl⟩
    · have := congrArg List.length h₁
      simp only [List.length_append] at this
      omega
  · obtain ⟨D, rfl⟩ : ∃ D, A = pre ++ W ++ D := by
      obtain ⟨D, h₁, -⟩ | ⟨D, h₁, -⟩ := List.append_eq_append_iff.1
        ((List.append_assoc pre W post).trans e)
      · exact ⟨D, h₁⟩
      · have := congrArg List.length h₁
        simp only [List.length_append] at this
        obtain rfl : D = [] := List.length_eq_zero_iff.1 (by omega)
        exact ⟨[], by simpa using h₁.symm⟩
    simp only [List.append_assoc, List.append_cancel_left_eq] at e
    subst e
    have h₁ : pre ++ W' ++ D ++ x :: R = A' ++ x' :: R' := by rw [← e']; simp
    obtain ⟨rfl, h₂⟩ := List.append_inj h₁ (by
      simp only [List.length_append] at hA ⊢
      omega)
    refine ⟨(List.cons.inj h₂).1, ?_⟩
    simp only [towerAfter_append, hpre, hW, hW']

namespace IsPointDot

variable {T T' : List TowerStage} {hT : towerAfter n T = b} {hT' : towerAfter n T' = b}
  {pos' : ℕ} {f₁ : towerArrow k n S' hS' ⟶ towerArrow k n T' hT'}
  {e : towerArrow k n S hS ⟶ towerArrow k n T hT}
  {e₁ : towerArrow k n T hT ⟶ towerArrow k n T' hT'}

theorem comm_of_lt (hf : IsPointDot pos P f) (hf₁ : IsPointDot pos' P' f₁)
    (he : IsPointDot pos' P' e) (he₁ : IsPointDot pos P e₁) (hlt : pos < pos') :
    f ≫ f₁ = e ≫ e₁ := by
  obtain ⟨m, c, h, q, w, hw, x, hx, l⟩ := hf
  obtain ⟨m₁, c₁, h₁, q₁, w₁, hw₁, x₁, hx₁, l₁⟩ := hf₁
  obtain ⟨m₂, c₂, h₂, q₂, w₂, hw₂, x₂, hx₂, l₂⟩ := he
  obtain ⟨m₃, c₃, h₃, q₃, w₃, hw₃, x₃, hx₃, l₃⟩ := he₁
  have a := l
  have a₁ := l₁
  have a₂ := l₂
  have a₃ := l₃
  obtain ⟨A, R, hA, hR, eS, eS', hl, -⟩ := a
  obtain ⟨A₁, R₁, hA₁, hR₁, eT₁, -, hl₁, -⟩ := a₁
  obtain ⟨A₂, R₂, hA₂, hR₂, eS₂, eT₂, hl₂, -⟩ := a₂
  obtain ⟨A₃, R₃, hA₃, hR₃, eT₃, -, hl₃, -⟩ := a₃
  obtain ⟨k₁, k₂⟩ := stage_outside (eS.symm.trans eS₂) (eS'.symm.trans eT₁) rfl
    (hl₂.trans hl₁.symm) (Or.inr (by simp; omega)) hA hw hw
  obtain ⟨k₃, k₄⟩ := stage_outside (eS₂.symm.trans eS) (eT₂.symm.trans eT₃) rfl
    (hl.trans hl₃.symm) (Or.inl (by omega)) hA₂ hw₂ hw₂
  simp only [Prod.mk.injEq] at k₁ k₃
  obtain ⟨rfl, rfl, rfl⟩ := k₁
  obtain ⟨rfl, rfl, rfl⟩ := k₃
  obtain rfl : m₂ = m₁ := hA₂.symm.trans (k₂.trans hA₁)
  obtain rfl : m = m₃ := hA.symm.trans (k₄.trans hA₃)
  obtain rfl : c₂ = c₁ := hw₂.symm.trans hw₁
  obtain rfl : c = c₃ := hw.symm.trans hw₃
  obtain rfl := hx.unique hx₃
  obtain rfl := hx₂.unique hx₁
  exact IsLift.comm l l₁ l₂ l₃ rfl (by simp; omega)

/-- **Two dots commute.** -/
theorem comm (hf : IsPointDot pos P f) (hf₁ : IsPointDot pos' P' f₁)
    (he : IsPointDot pos' P' e) (he₁ : IsPointDot pos P e₁) : f ≫ f₁ = e ≫ e₁ := by
  rcases lt_trichotomy pos pos' with h | rfl | h
  · exact hf.comm_of_lt hf₁ he he₁ h
  · obtain ⟨m, c, h, q, w, hw, x, hx, l⟩ := hf
    obtain ⟨m₁, c₁, h₁, q₁, w₁, hw₁, x₁, hx₁, l₁⟩ := hf₁
    obtain ⟨m₂, c₂, h₂, q₂, w₂, hw₂, x₂, hx₂, l₂⟩ := he
    obtain ⟨m₃, c₃, h₃, q₃, w₃, hw₃, x₃, hx₃, l₃⟩ := he₁
    have a := l
    have a₁ := l₁
    have a₂ := l₂
    have a₃ := l₃
    obtain ⟨A, R, hA, hR, eS, eS', hl, -⟩ := a
    obtain ⟨A₁, R₁, hA₁, hR₁, eT₁, -, hl₁, -⟩ := a₁
    obtain ⟨A₂, R₂, hA₂, hR₂, eS₂, eT₂, hl₂, -⟩ := a₂
    obtain ⟨A₃, R₃, hA₃, hR₃, eT₃, -, hl₃, -⟩ := a₃
    obtain ⟨rfl, k₁, rfl⟩ := cut_stage (eS'.symm.trans eT₁) (hl.trans hl₁.symm)
    obtain ⟨rfl, k₂, rfl⟩ := cut_stage (eS.symm.trans eS₂) (hl.trans hl₂.symm)
    obtain ⟨rfl, k₃, rfl⟩ := cut_stage (eT₂.symm.trans eT₃) (hl₂.trans hl₃.symm)
    simp only [Prod.mk.injEq] at k₁ k₂ k₃
    obtain ⟨rfl, rfl, rfl⟩ := k₁
    obtain ⟨rfl, rfl, rfl⟩ := k₂
    obtain ⟨rfl, rfl, rfl⟩ := k₃
    obtain rfl : m = m₁ := hA.symm.trans hA₁
    obtain rfl : m = m₂ := hA.symm.trans hA₂
    obtain rfl : m = m₃ := hA.symm.trans hA₃
    obtain rfl : c = c₁ := hw.symm.trans hw₁
    obtain rfl : c = c₂ := hw.symm.trans hw₂
    obtain rfl : c = c₃ := hw.symm.trans hw₃
    obtain rfl := hx.unique hx₃
    obtain rfl := hx₂.unique hx₁
    have hc := l₂.comp l₃
    rw [← stageDot_comm (k := k) h q x x₂] at hc
    exact (l.comp l₁).eq hc
  · exact (he.comm_of_lt he₁ hf hf₁ h).symm

end IsPointDot

/-- **The map of a dot on straight strands is the dot at the point below.** -/
theorem IsDotMap.isPointDot {p : ℕ} (hf : IsDotMap p pos S S' hS hS' f) :
    IsPointDot pos (Sum.inl p) f := by
  obtain ⟨pre, post, a, q, hp, eS, eS', hpost, h₁, h₁', hl, rfl⟩ := hf.eq_extend
  refine ⟨towerAfter n pre, towerAfter n pre, a, q, [], rfl, Fin.castAdd _ ⟨p, hp⟩,
    isPointAt_below hp, pre, post, rfl, hpost, eS, eS', hl, ?_⟩
  refine congrArg (eqToHom _ ≫ ·) (congrArg (· ≫ eqToHom _) ?_)
  exact congrArg (fun g => windowMap (B := [(a, q, [])]) (B' := [(a, q + 2, [])]) pre post rfl
    hpost (hB := rfl) (hB' := rfl) g) (stageDot_nil a q rfl ⟨p, hp⟩).symm

end FoamCat

end
