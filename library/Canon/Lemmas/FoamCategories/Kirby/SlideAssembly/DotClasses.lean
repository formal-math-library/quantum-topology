/-
Dots pass canonical classes of a stage exactly.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteArrows
import Canon.Lemmas.FoamCategories.Kirby.Windows.PointDots

/-!
# Dots and classes of a stage

A dot at another stage commutes with the lift of a class of one stage, and a dot at that stage
passes the lifts of one multiple of its canonical classes.  So a dot anywhere in the towers of a
site passes the lifts of canonical classes of the middle stage with no scalar.

## Main results

* `FoamCat.IsPointDot.comm_lift`: a dot at another stage.
* `FoamCat.IsPointDot.comm_topClass`: a dot at the stage of the class.
* `FoamCat.IsPointDot.exists_replace`: a dot stays when another stage is replaced.
* `FoamCat.TangleMarking.IsBandSite.pointDot_siteLift`: dots in the towers of a site.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

namespace IsPointDot

variable {k : Type} [Field k] {n b pos pos' m c : ℕ} {P : ℕ ⊕ ℕ}
  {S S' T T' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
  {hT : towerAfter n T = b} {hT' : towerAfter n T' = b}
  {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
  {f₁ : towerArrow k n T hT ⟶ towerArrow k n T' hT'}
  {F : towerArrow k n S hS ⟶ towerArrow k n T hT}
  {F' : towerArrow k n S' hS' ⟶ towerArrow k n T' hT'}

/-- **A dot at another stage commutes with the lifts of a map of one stage.** -/
theorem comm_lift {y y' : TowerStage} {hy : towerAfter m [y] = c} {hy' : towerAfter m [y'] = c}
    {V : towerArrow k m [y] hy ⟶ towerArrow k m [y'] hy'} (hf : IsPointDot pos P f)
    (hf₁ : IsPointDot pos P f₁) (hF : IsLift pos' V F) (hF' : IsLift pos' V F')
    (hne : pos ≠ pos') : f ≫ F' = F ≫ f₁ := by
  obtain ⟨m₀, c₀, h, q, w, hw, x, hx, l⟩ := hf
  obtain ⟨m₁, c₁, h₁, q₁, w₁, hw₁, x₁, hx₁, l₁⟩ := hf₁
  have a := l
  have a₁ := l₁
  have b₀ := hF
  obtain ⟨A, R, hA, hR, eS, eS', hl, -⟩ := a
  obtain ⟨A₁, R₁, hA₁, hR₁, eT, eT', hl₁, -⟩ := a₁
  obtain ⟨B, Q, hB, hQ, eS₂, eT₂, hlB, -⟩ := b₀
  obtain ⟨k₁, k₂⟩ := stage_outside (eS₂.symm.trans eS) (eT₂.symm.trans eT) rfl
    (hl.trans hl₁.symm)
    (by rcases hne.lt_or_gt with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by simp; omega)) hB hy hy'
  simp only [Prod.mk.injEq] at k₁
  obtain ⟨rfl, rfl, rfl⟩ := k₁
  obtain rfl : m₀ = m₁ := hA.symm.trans (k₂.trans hA₁)
  obtain rfl : c₀ = c₁ := hw.symm.trans hw₁
  obtain rfl := hx.unique hx₁
  rcases hne.lt_or_gt with h | h
  · exact IsLift.comm l hF' hF l₁ rfl (by simp; omega)
  · exact (IsLift.comm hF l₁ l hF' rfl (by simp; omega)).symm

/-- **A dot at the stage passes the lifts of one multiple of the canonical classes.** -/
theorem comm_topClass {h q q' : ℤ} {w w' : List PlanarPiece} {hp : IsPlanarWord m c w}
    {hp' : IsPlanarWord m c w'} (ht : IsTopPair (planarObj k hp q) (planarObj k hp' q'))
    (ht' : IsTopPair (planarObj k hp (q + 2)) (planarObj k hp' (q' + 2))) {s : k}
    (hf : IsPointDot pos P f) (hf₁ : IsPointDot pos P f₁)
    (hF : IsLift pos (s • topClass h ht) F) (hF' : IsLift pos (s • topClass h ht') F') :
    f ≫ F' = F ≫ f₁ := by
  obtain ⟨m₀, c₀, h₀, q₀, w₀, hw, x, hx, l⟩ := hf
  obtain ⟨m₁, c₁, h₁, q₁, w₁, hw₁, x₁, hx₁, l₁⟩ := hf₁
  have a := l
  have a₁ := l₁
  have b₀ := hF
  obtain ⟨A, R, hA, hR, eS, eS', hl, -⟩ := a
  obtain ⟨A₁, R₁, hA₁, hR₁, eT, eT', hl₁, -⟩ := a₁
  obtain ⟨B, Q, hB, hQ, eS₂, eT₂, hlB, -⟩ := b₀
  obtain ⟨rfl, k₀, rfl⟩ := cut_stage (eS.symm.trans eS₂) (hl.trans hlB.symm)
  obtain ⟨rfl, k₁, rfl⟩ := cut_stage (eT.symm.trans eT₂) (hl₁.trans hlB.symm)
  simp only [Prod.mk.injEq] at k₀ k₁
  obtain ⟨rfl, rfl, rfl⟩ := k₀
  obtain ⟨rfl, rfl, rfl⟩ := k₁
  obtain rfl : m₀ = m := hA.symm.trans hB
  obtain rfl : m₁ = m₀ := hA₁.symm.trans hB
  obtain rfl : c₀ = c := hw.symm.trans hp.after
  obtain rfl : c₁ = c₀ := hw₁.symm.trans hp'.after
  obtain rfl := hx.unique hx₁
  refine (l.comp hF').eq ?_
  rw [Linear.comp_smul, stageDot_topClass _ ht ht' x, ← Linear.smul_comp]
  exact hF.comp l₁

/-- **A dot stays when another stage is replaced** by one on the same strands. -/
theorem exists_replace {U U' V V' : List TowerStage} {γ γ₁ : TowerStage} (hf : IsPointDot pos P f)
    (eS : S = U ++ γ₁ :: V) (eS' : S' = U' ++ γ₁ :: V') (eT : T = U ++ γ :: V)
    (eT' : T' = U' ++ γ :: V') (hlen : U.length = U'.length) (hne : pos ≠ U.length)
    (hγ : towerAfter (towerAfter n U) [γ] = towerAfter (towerAfter n U) [γ₁]) :
    ∃ g : towerArrow k n T hT ⟶ towerArrow k n T' hT', IsPointDot pos P g := by
  obtain ⟨m₀, c₀, h, q, w, hw, x, hx, l⟩ := hf
  obtain ⟨A, R, hA, hR, e, e', hl, -⟩ := id l
  rcases hne.lt_or_gt with hlt | hlt
  · obtain ⟨mid, rfl, rfl⟩ : ∃ mid, U = A ++ ([(h, q, w)] ++ mid) ∧ R = mid ++ γ₁ :: V := by
      rcases List.append_eq_append_iff.1
        ((List.append_assoc A [(h, q, w)] R).trans (e.symm.trans eS)) with
        ⟨mid, h₁, h₂⟩ | ⟨mid, hm, h₂⟩
      · exact ⟨mid, by simp [h₁], h₂⟩
      · have := congrArg List.length hm
        simp only [List.length_append, List.length_singleton] at this
        obtain rfl : mid = [] := List.length_eq_zero_iff.1 (by omega)
        exact ⟨[], by simpa using hm.symm, by simpa using h₂.symm⟩
    have eU : U' = A ++ ([(h, q + 2, w)] ++ mid) ∧ V' = V := by
      have key : U' ++ γ₁ :: V' = (A ++ ([(h, q + 2, w)] ++ mid)) ++ γ₁ :: V := by
        rw [← eS', e']
        simp
      obtain ⟨rfl, h₂⟩ := List.append_inj key (by
        simp only [List.length_append, List.length_singleton] at hlen ⊢
        omega)
      exact ⟨rfl, (List.cons.inj h₂).2⟩
    obtain ⟨rfl, rfl⟩ := eU
    obtain ⟨g, hg⟩ := exists_isPointDot (k := k) (P := P) (h := h) (q := q) (hS := hT) (hS' := hT')
      hw hA
      (post := mid ++ γ :: V') (by
        have := hT
        rw [eT, towerAfter_append, towerAfter_append, hA, towerAfter_append] at this
        rw [towerAfter_append]
        exact (congrArg (fun z => towerAfter (towerAfter z mid) _) hw.symm).trans this)
      (by rw [eT]; simp) (by rw [eT']; simp) x hx
    exact ⟨g, hl ▸ hg⟩
  · obtain ⟨mid, rfl, rfl⟩ : ∃ mid, A = U ++ γ₁ :: mid ∧ V = mid ++ ([(h, q, w)] ++ R) := by
      rcases List.append_eq_append_iff.1
        ((List.append_assoc U [γ₁] V).trans (eS.symm.trans e)) with
        ⟨mid, h₁, h₂⟩ | ⟨mid, hm, h₂⟩
      · exact ⟨mid, by simp [h₁], h₂⟩
      · have := congrArg List.length hm
        simp only [List.length_append, List.length_singleton] at this
        obtain rfl : mid = [] := List.length_eq_zero_iff.1 (by omega)
        exact ⟨[], by simpa using hm.symm, by simpa using h₂.symm⟩
    have eU : U' = U ∧ V' = mid ++ ([(h, q + 2, w)] ++ R) := by
      have key : U' ++ γ₁ :: V' = U ++ γ₁ :: (mid ++ ([(h, q + 2, w)] ++ R)) := by
        rw [← eS', e']
        simp
      obtain ⟨rfl, h₂⟩ := List.append_inj key hlen.symm
      exact ⟨rfl, (List.cons.inj h₂).2⟩
    obtain ⟨rfl, rfl⟩ := eU
    obtain ⟨g, hg⟩ := exists_isPointDot (k := k) (P := P) (h := h) (q := q) (hS := hT)
      (hS' := hT') hw (pre := U' ++ γ :: mid) (by
        rw [← hA, show U' ++ γ :: mid = (U' ++ [γ]) ++ mid by simp,
          show U' ++ γ₁ :: mid = (U' ++ [γ₁]) ++ mid by simp]
        simp only [towerAfter_append, hγ]) hR
      (by rw [eT]; simp) (by rw [eT']; simp) x hx
    refine ⟨g, ?_⟩
    rwa [show pos = (U' ++ γ :: mid).length by simp at hl ⊢; omega]

end IsPointDot

namespace TangleMarking.IsBandSite

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {m : Fin r → ℕ} {i : Fin r} {a P₀ : ℕ} {k : Type} [Field k] (h : M.IsBandSite m i a P₀)

/-- **A dot in the towers of a site passes the canonical classes of the middle stage** with no
scalar: the lifts are those of one multiple, at the shifts that the dot leaves there or moves. -/
theorem pointDot_siteLift {q q' p p' : ℕ → ℤ} {g g₁ g' g₁' : ℤ} {β β₁ : List PlanarPiece}
    {hβ : M.IsSiteWord m i P₀ β} {hβ₁ : M.IsSiteWord m i P₀ β₁}
    (ht : IsTopPair (planarObj k hβ g) (planarObj k hβ₁ g₁))
    (ht' : IsTopPair (planarObj k hβ g') (planarObj k hβ₁ g₁')) {s : k} {pos : ℕ} {P : ℕ ⊕ ℕ}
    (hpos : pos ≠ 2 * (M.point i).1 + 1 ∧ g' = g ∧ g₁' = g₁ ∨
      pos = 2 * (M.point i).1 + 1 ∧ g' = g + 2 ∧ g₁' = g₁ + 2)
    {f : h.siteArrow k q q' g hβ ⟶ h.siteArrow k p p' g' hβ}
    {f₁ : h.siteArrow k q q' g₁ hβ₁ ⟶ h.siteArrow k p p' g₁' hβ₁}
    {F : h.siteArrow k q q' g hβ ⟶ h.siteArrow k q q' g₁ hβ₁}
    {F' : h.siteArrow k p p' g' hβ ⟶ h.siteArrow k p p' g₁' hβ₁}
    (hf : IsPointDot pos P f) (hf₁ : IsPointDot pos P f₁)
    (hF : IsLift (2 * (M.point i).1 + 1) (s • topClass 0 ht) F)
    (hF' : IsLift (2 * (M.point i).1 + 1) (s • topClass 0 ht') F') :
    f ≫ F' = F ≫ f₁ := by
  rcases hpos with ⟨hne, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact hf.comm_lift hf₁ hF hF' hne
  · exact hf.comm_topClass ht ht' hf₁ hF hF'

end TangleMarking.IsBandSite

end FoamCat

end
