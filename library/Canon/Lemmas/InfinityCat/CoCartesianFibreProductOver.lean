import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration

/-!
# Fibre products over a map of bases

A coCartesian fibration over the nerve of a category, a map of bases, and over the second base a
map of coCartesian fibrations that is an isofibration: the fibre product of the first with the
second along a map over the bases is a coCartesian fibration over the first base, and its
coCartesian edges are given componentwise.

## Main results

* `InfinityCat.isCoCartesianFibration_fibreProduct_over`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

variable {D D' : Type u} [Category.{0} D] [Category.{0} D'] {X A M P : SSet.{u}}
  {qX : X ⟶ nerve D} {p : A ⟶ nerve D'} {r : M ⟶ A} {a : X ⟶ A} {ρ : nerve D ⟶ nerve D'}
  {t : P ⟶ X} {w : P ⟶ M}

/-- A coCartesian fibration and one over a second base that maps to a third by an isofibration
have as fibre product a coCartesian fibration over the first base, and an edge is coCartesian
exactly if both its components are. -/
theorem isCoCartesianFibration_fibreProduct_over (sq : IsPullback w t r a) (h : a ≫ p = qX ≫ ρ)
    (hX : IsCoCartesianFibration qX) (hp : IsCoCartesianFibration p) (hr : IsIsofibration r)
    (hM : IsCoCartesianFibration (r ≫ p))
    (ha : ∀ e, IsCoCartesianEdge qX e → IsCoCartesianEdge p (a.app _ e))
    (hr' : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e)) :
    IsCoCartesianFibration (t ≫ qX) ∧ ∀ e, IsCoCartesianEdge (t ≫ qX) e ↔
      IsCoCartesianEdge qX (t.app _ e) ∧ IsCoCartesianEdge (r ≫ p) (w.app _ e) := by
  have hZ := IsPullback.of_hasPullback p ρ
  have hY := IsPullback.of_hasPullback (r ≫ p) ρ
  let u : X ⟶ pullback p ρ := pullback.lift a qX h
  let v : pullback (r ≫ p) ρ ⟶ pullback p ρ :=
    pullback.lift (pullback.fst _ _ ≫ r) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
  have hv : IsPullback (pullback.fst (r ≫ p) ρ) v r (pullback.fst p ρ) := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd p ρ) (v₂₂ := p) (h₃₁ := ρ) ?_
      (pullback.lift_fst _ _ _).symm hZ
    rw [pullback.lift_snd]
    exact hY
  let b : P ⟶ pullback (r ≫ p) ρ := pullback.lift w (t ≫ qX)
    (by rw [reassoc_of% sq.w, h, Category.assoc])
  have hb : IsPullback b t v u := by
    refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (h₂₂ := pullback.fst _ _) ?_ ?_ hv
    · rw [pullback.lift_fst, pullback.lift_fst]
      exact sq
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
          pullback.lift_fst, sq.w]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]
  have hZc := hp.of_isPullback hZ
  have := hZc.1
  have hviso : IsIsofibration v := by
    have : Quasicategory (pullback p ρ) := quasicategory_of_innerFibration (pullback.snd p ρ)
    exact hr.of_isPullback hv
  have := hviso.2.2.1
  have hvq : v ≫ pullback.snd p ρ = pullback.snd (r ≫ p) ρ := pullback.lift_snd _ _ _
  have huq : u ≫ pullback.snd p ρ = qX := pullback.lift_snd _ _ _
  have hYc := hM.of_isPullback hY
  have hu' : ∀ e, IsCoCartesianEdge qX e → IsCoCartesianEdge (pullback.snd p ρ) (u.app _ e) :=
    fun e he => (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp hZ _).1 (by
      rw [← NatTrans.comp_app_apply, pullback.lift_fst]
      exact ha e he)
  have hv' : ∀ e, IsCoCartesianEdge (pullback.snd (r ≫ p) ρ) e →
      IsCoCartesianEdge (pullback.snd p ρ) (v.app _ e) :=
    fun e he => (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp hZ _).1 (by
      rw [← NatTrans.comp_app_apply, pullback.lift_fst]
      exact hr' _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hM hY _).2 he))
  have hfib : ∀ s, IsIsofibration (fibreMap v hvq s) := fun s => by
    have key : ∀ (q' : pullback (r ≫ p) ρ ⟶ nerve D) (h : v ≫ pullback.snd p ρ = q'),
        IsIsofibration (fibreMap v h s) := by
      rintro _ rfl
      exact isIsofibration_fibreMap _ _ hviso s
    exact key _ _
  have hbw : ∀ e, IsCoCartesianEdge (pullback.snd (r ≫ p) ρ) (b.app _ e) ↔
      IsCoCartesianEdge (r ≫ p) (w.app _ e) := fun e => by
    rw [← Straightening.isCoCartesianEdge_app_iff_of_isPullback hM hY, ← NatTrans.comp_app_apply,
      pullback.lift_fst]
  have hP := isCoCartesianFibration_fibreProduct hb huq hvq hX hYc hZc hu' hv' hfib
  have hedge : ∀ {e}, IsCoCartesianEdge qX (t.app _ e) → IsCoCartesianEdge (r ≫ p) (w.app _ e) →
      IsCoCartesianEdge (t ≫ qX) e := fun h₁ h₂ =>
    isCoCartesianEdge_fibreProduct hb hvq hZc.1 hv' ((hbw _).2 h₂) h₁
  have hlift := exists_isCoCartesianEdge_fibreProduct hb huq hvq hX hYc hZc hu' hv' hfib
  refine ⟨hP, fun e => ⟨fun he => ⟨?_, (hbw e).1 ?_⟩, fun he => hedge he.1 he.2⟩⟩
  · refine isCoCartesianEdge_map_of_exists_lift hP.1 hX.1 t (fun x f hf => ?_) he
    obtain ⟨e, h₁, h₂, h₃, h₄⟩ := hlift x f hf
    exact ⟨e, h₁, h₂, hedge h₄ ((hbw e).1 h₃), h₄⟩
  · refine isCoCartesianEdge_map_of_exists_lift hP.1 hYc.1 b (fun x f hf => ?_) he
    obtain ⟨e, h₁, h₂, h₃, h₄⟩ := hlift x f hf
    exact ⟨e, h₁, h₂, hedge h₄ ((hbw e).1 h₃), h₃⟩

end InfinityCat
