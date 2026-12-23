import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.FunctorSmallColimits
import Canon.Lemmas.InfinityCat.Stable.IndOfRightExact
import Canon.Lemmas.InfinityCat.PrLLimits.DualityCones

/-!
# Limits commute with limits

A cone is a limit exactly when its reversal is a colimit cylinder in the opposite, so the theorem
that colimits commute with colimits says that a map which is vertex by vertex the limit of a
family of maps that carry a given cone to limits carries that cone to a limit.

See more: Lurie, *Higher topos theory*, Lemma 5.5.2.3.

## Main results

* `InfinityCat.isFinalCone_iff_opCylinder`: limits are colimits in the opposite.
* `InfinityCat.isFinalCone_comp_of_finalFamily`: limits commute with limits.
* `InfinityCat.isFinalCone_homOfVertex_of_evalAt`: a pointwise limit of maps keeps the limits that
  they keep.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {K L D E X : SSet.{u}}

/-- A cone is a limit exactly when its reversal is a colimit cylinder in the opposite. -/
theorem isFinalCone_iff_opCylinder [Quasicategory X] {h : K ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌}
    (hx : ι₀ ≫ h = SSet.const x) :
    IsFinalCone h x ↔
      IsColimitCocone (opCylinder K ≫ opFunctor.map h) (opObjEquiv.symm x : X.op _⦋0⦌) := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨p, hp⟩ : ∃ p, ι₁ ≫ h = p := ⟨_, rfl⟩
  obtain ⟨c, rfl, rfl⟩ := exists_coneCylinder_eq h x hx hp
  have e : (opCylinder K ≫ opFunctor.map (coneCylinder c)) =
      coconeCylinder ((coneOpIso K p).hom.app _ (opObjEquiv.symm c)) := by
    rw [coconeCylinder_coneOpIso]
    rfl
  rw [← isLimitCone_iff_isFinalCone, isLimitCone_iff_isColimitCocone_coneOpIso, e,
    ← coconeApex_coneOpIso]
  exact ⟨isColimitCocone_of_sset, IsColimitCocone.sset⟩

/-- **Limits commute with limits.**  A map `f` that is vertex by vertex the limit of a family of
maps carrying the cone `c` to limits carries `c` to a limit, as soon as the image of its diagram
has a limit. -/
theorem isFinalCone_comp_of_finalFamily [Quasicategory E] {H : (L ⊗ D) ⊗ Δ[1] ⟶ E} {f : D ⟶ E}
    (H₀ : ι₀ ≫ H = snd L D ≫ f)
    (hlim : ∀ d : D _⦋0⦌,
      IsFinalCone (lift (𝟙 L) (SSet.const d) ▷ Δ[1] ≫ H) (f.app _ d))
    {c : K ⊗ Δ[1] ⟶ D} {d₀ : D _⦋0⦌} (hc : ι₀ ≫ c = SSet.const d₀)
    (hrow : ∀ l : L _⦋0⦌, IsFinalCone (c ≫ lift (SSet.const l) (𝟙 D) ≫ ι₁ ≫ H)
      ((lift (SSet.const l) (𝟙 D) ≫ ι₁ ≫ H).app _ d₀))
    (hE : ∀ p : K ⟶ E, ∃ (η : K ⊗ Δ[1] ⟶ E) (y : E _⦋0⦌),
      ι₁ ≫ η = p ∧ ι₀ ≫ η = SSet.const y ∧ IsFinalCone η y) :
    IsFinalCone (c ≫ f) (f.app _ d₀) := by
  have : Quasicategory E.op := SSet.JoyalHorn.quasicategory_op
  let H' : (L.op ⊗ D.op) ⊗ Δ[1] ⟶ E.op :=
    opPair L D ▷ Δ[1] ≫ opCylinder (L ⊗ D) ≫ opFunctor.map H
  let c' : K.op ⊗ Δ[1] ⟶ D.op := opCylinder K ≫ opFunctor.map c
  have hc' : ι₁ ≫ c' = SSet.const (opObjEquiv.symm d₀ : D.op _⦋0⦌) := by
    rw [reassoc_of% ι₁_opCylinder, ← Functor.map_comp, hc, opFunctor_map_const]
  have hH₁ : ι₁ ≫ H' = snd L.op D.op ≫ opFunctor.map f := by
    rw [ι₁_comp_assoc, reassoc_of% ι₁_opCylinder, ← Functor.map_comp, H₀]
    rfl
  have hd : ∀ d : D _⦋0⦌, ι₀ ≫ lift (𝟙 L) (SSet.const d) ▷ Δ[1] ≫ H = SSet.const (f.app _ d) :=
    fun d => by
      rw [ι₀_comp_assoc, H₀, lift_snd_assoc, SSet.const_comp]
  obtain ⟨η, y, hη₁, hη₀, hη⟩ := hE ((ι₁ ≫ c) ≫ f)
  have key := isColimitCocone_comp_of_colimitFamily (H := H') hH₁ (fun d => ?_) hc' (fun l => ?_)
    ⟨opCylinder K ≫ opFunctor.map η, opObjEquiv.symm y, ?_,
      (isFinalCone_iff_opCylinder hη₀).1 hη⟩
  · refine (isFinalCone_iff_opCylinder (by rw [reassoc_of% hc, SSet.const_comp])).2 ?_
    rw [Functor.map_comp, ← Category.assoc]
    exact key
  · obtain ⟨d, rfl⟩ := opObjEquiv.symm.surjective d
    exact (isFinalCone_iff_opCylinder (hd d)).1 (hlim d)
  · obtain ⟨l, rfl⟩ := opObjEquiv.symm.surjective l
    exact (isFinalCone_iff_opCylinder
      (by rw [reassoc_of% hc, SSet.const_comp])).1 (hrow l)
  · rw [reassoc_of% ι₀_opCylinder, ← Functor.map_comp, hη₁, Functor.map_comp,
      reassoc_of% ι₀_opCylinder, ← Functor.map_comp]
    rfl

/-- **A pointwise limit of maps keeps every cone that the maps carry to limits.** -/
theorem isFinalCone_homOfVertex_of_evalAt [Quasicategory E] {h : L ⊗ Δ[1] ⟶ (ihom X).obj E}
    {x : ((ihom X).obj E) _⦋0⦌} (h₀ : ι₀ ≫ h = SSet.const x)
    (hh : ∀ v : X _⦋0⦌, IsFinalCone (h ≫ SSet.evalAt E v) ((SSet.evalAt E v).app _ x))
    (b : D ⟶ X) {c : K ⊗ Δ[1] ⟶ D} {d₀ : D _⦋0⦌} (hc : ι₀ ≫ c = SSet.const d₀)
    (hrow : ∀ l : L _⦋0⦌, IsFinalCone (c ≫ b ≫ homOfVertex ((ι₁ ≫ h).app _ l))
      ((b ≫ homOfVertex ((ι₁ ≫ h).app _ l)).app _ d₀))
    (hE : ∀ p : K ⟶ E, ∃ (η : K ⊗ Δ[1] ⟶ E) (y : E _⦋0⦌),
      ι₁ ≫ η = p ∧ ι₀ ≫ η = SSet.const y ∧ IsFinalCone η y) :
    IsFinalCone (c ≫ b ≫ homOfVertex x) ((b ≫ homOfVertex x).app _ d₀) := by
  let H : (L ⊗ D) ⊗ Δ[1] ⟶ E :=
    lift (fst _ _ ≫ snd L D ≫ b) (lift (fst _ _ ≫ fst L D) (snd _ _)) ≫ MonoidalClosed.uncurry h
  refine isFinalCone_comp_of_finalFamily (H := H) ?_ (fun d => ?_) hc (fun l => ?_) hE
  · rw [homOfVertex_eq_lift_ev]
    have e := congrArg MonoidalClosed.uncurry h₀
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_eq (SSet.const x)] at e
    ext m ⟨l, y⟩
    exact congrArg (fun φ : X ⊗ L ⟶ E => φ.app m (b.app m y, l)) e
  · have e₁ : lift (𝟙 L) (SSet.const d) ▷ Δ[1] ≫ H = h ≫ SSet.evalAt E (b.app _ d) := by
      rw [comp_evalAt, ← SSet.const_comp]
      ext m ⟨l, t⟩
      rfl
    rw [e₁, NatTrans.comp_app_apply, ← evalAt_app_eq_homOfVertex_app]
    exact hh _
  · have e₁ : lift (SSet.const l) (𝟙 D) ≫ ι₁ ≫ H = b ≫ homOfVertex ((ι₁ ≫ h).app _ l) := by
      rw [homOfVertex_app_eq, MonoidalClosed.uncurry_natural_left]
      ext m y
      rfl
    rw [e₁]
    exact hrow l

end InfinityCat
