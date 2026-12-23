/-
Lifts of homotopy fixed points that lie over the fixed point they lift.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.FixedComparison
import Canon.Lemmas.FusionFieldTheory.FixedPoints.HomotopyFibres

/-!
# Lifts over a given homotopy fixed point

A lift along an equivariant map with discrete homotopy fibres of a homotopy fixed point `r` can be
chosen with image in the component of `r`, and not only with underlying point in the component of
the given one: the pullback along `r` has such fixed points, and any two equivariant self maps of
the universal space are joined by an edge.

* `FusionFieldTheory.π₀_mk_universalSpace_fixedPoint`: fixed points of the universal space.
* `FusionFieldTheory.exists_fixedPoint_lift_over`: lifting along a fibration.
* `FusionFieldTheory.exists_fixedPoint_lift_over_of_π₀`: lifting along a map.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace FusionFieldTheory

open homotopyFixedPoints (universalSpace)

variable {G Y R : SSet.{u}} [GrpObj G] [ModObj G Y] [ModObj G R]

variable (G) in
/-- All homotopy fixed points of the universal space lie in one component. -/
theorem π₀_mk_universalSpace_fixedPoint (a b : (homotopyFixedPoints G (universalSpace G)) _⦋0⦌) :
    SSet.π₀.mk a = SSet.π₀.mk b := by
  obtain ⟨e⟩ := nonempty_edge_of_free (fun _ p => smulApp_universalSpace_injective G p)
    (exists_universalSpace_boundary_filler G) a b
  exact SSet.π₀.sound e

/-- The underlying point of the image of a homotopy fixed point. -/
theorem forget_app_mapFixedPoints (f : Y ⟶ R) [IsModHom G f] {n : SimplexCategoryᵒᵖ}
    (h : (homotopyFixedPoints G Y).obj n) :
    (homotopyFixedPoints.forget G R).app n ((mapFixedPoints f).app n h) =
      f.app n ((homotopyFixedPoints.forget G Y).app n h) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (mapFixedPoints_forget (G := G) f) n) h

/-- The map underlying a homotopy fixed point is equivariant. -/
theorem isModHom_fixedPointMap (r : (homotopyFixedPoints G R) _⦋0⦌) :
    IsModHom G (fixedPointMap r) :=
  (isModHom_iff_smulApp G _ _ _).2 fun c g e => r.2 c (c.unop.const ⦋0⦌ 0).op g e

/-- **Lifting over a fixed point.** Along an equivariant Kan fibration lifting against the
boundaries of dimension at least two, a homotopy fixed point `r` over `f y` lifts to one with
underlying point in the component of `y` and image in the component of `r`. -/
theorem exists_fixedPoint_lift_over (f : Y ⟶ R) [IsModHom G f] [Fibration f]
    (hG : ∀ g : G _⦋0⦌, ∃ e : G _⦋1⦌, G.δ 1 e = oneApp G _ ∧ G.δ 0 e = g)
    (hf : ∀ n, 2 ≤ n → HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι f)
    (y : Y _⦋0⦌) (r : (homotopyFixedPoints G R) _⦋0⦌)
    (hr : (homotopyFixedPoints.forget G R).app (op ⦋0⦌) r = f.app _ y) :
    ∃ h : (homotopyFixedPoints G Y) _⦋0⦌,
      SSet.π₀.mk ((homotopyFixedPoints.forget G Y).app (op ⦋0⦌) h) = SSet.π₀.mk y ∧
        SSet.π₀.mk ((mapFixedPoints f).app (op ⦋0⦌) h) = SSet.π₀.mk r := by
  let W := fixedPointPullback f r
  let _ := fixedPointPullbackModObj f r
  let p : (W : SSet.{u}) ⟶ universalSpace G := W.ι ≫ fst _ _
  let q : (W : SSet.{u}) ⟶ Y := W.ι ≫ snd _ _
  have hp : IsModHom G p := (isModHom_iff_smulApp G _ _ _).2 fun _ _ _ => rfl
  have hq : IsModHom G q := (isModHom_iff_smulApp G _ _ _).2 fun _ _ _ => rfl
  have hlift : ∀ {A B : SSet.{u}} (i : A ⟶ B) [HasLiftingProperty i f],
      HasLiftingProperty i p := fun i _ => ⟨fun {F σ} sq => by
    have hw : (F ≫ W.ι ≫ snd _ _) ≫ f = i ≫ σ ≫ fixedPointMap r := by
      ext c x
      exact ((F.app c x).2).symm.trans
        (congrArg (fun ψ => (fixedPointMap r).app c (ψ.app c x)) sq.w)
    have sq' : CommSq (F ≫ W.ι ≫ snd _ _) i f (σ ≫ fixedPointMap r) := ⟨hw⟩
    refine CommSq.HasLift.mk' ⟨SSet.Subcomplex.lift (lift σ sq'.lift) ?_, ?_, ?_⟩
    · rintro c _ ⟨x, rfl⟩
      exact (congrArg (fun ψ => ψ.app c x) sq'.fac_right).symm
    · ext c x
      exact Subtype.ext (Prod.ext (congrArg (fun ψ => ψ.app c x) sq.w).symm
        (congrArg (fun ψ => ψ.app c x) sq'.fac_left))
    · ext c x
      rfl⟩
  have : Fibration p := by
    rw [fibration_iff]
    intro A B j hj
    have : HasLiftingProperty j f := ((fibration_iff f).1 inferInstance) j hj
    exact hlift j
  have hr' : (fixedPointMap r).app (op ⦋0⦌) (universalSpaceUnit G) = f.app _ y := by
    refine Eq.trans ?_ hr
    refine Eq.trans ?_ (homotopyFixedPoints.forget_app_apply G R _ r).symm
    exact congrArg (fun b => r.1.app (op ⦋0⦌) b (universalSpaceUnit G))
      (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
  let w : (W : SSet.{u}) _⦋0⦌ := ⟨(universalSpaceUnit G, y), hr'⟩
  let one : (homotopyFixedPoints G (universalSpace G)) _⦋0⦌ :=
    ⟨Functor.HomObj.ofNatTrans (𝟙 _),
      (ofNatTrans_mem_equivariantHom_iff G _ _ _ _).2 (CobordismLow.isModHom_id)⟩
  obtain ⟨h', hh'⟩ := exists_fixedPoint_lift p hG
    (fun n hn => have := hf n hn; hlift _) w one
    (by
      refine (homotopyFixedPoints.forget_app_apply G _ _ one).trans ?_
      rfl)
  have := isModHom_fixedPointMap r
  refine ⟨(mapFixedPoints q).app (op ⦋0⦌) h', ?_, ?_⟩
  · have e := congrArg (fun t => t.app (op ⦋0⦌) h') (mapFixedPoints_forget (G := G) q)
    refine (congrArg SSet.π₀.mk e).trans ?_
    exact (SSet.mapπ₀_mk q _).symm.trans ((congrArg (SSet.mapπ₀ q) hh').trans
      (SSet.mapπ₀_mk q w))
  · have e : (mapFixedPoints f).app (op ⦋0⦌) ((mapFixedPoints q).app (op ⦋0⦌) h') =
        (mapFixedPoints (fixedPointMap r)).app (op ⦋0⦌) ((mapFixedPoints p).app (op ⦋0⦌) h') := by
      refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
      ext x
      exact (h'.1.app c b x).2.symm
    rw [e, ← SSet.mapπ₀_mk, π₀_mk_universalSpace_fixedPoint G _ one, SSet.mapπ₀_mk]
    refine congrArg SSet.π₀.mk (Subtype.ext (Functor.HomObj.ext
      (funext fun c => funext fun b => ?_)))
    ext x
    exact congrArg (fun b => r.1.app c b x)
      (congrArg Quiver.Hom.op (Subsingleton.elim _ _))

/-- **Lifting over a fixed point along a map**: along an equivariant map of Kan complexes with
discrete homotopy fibres, a homotopy fixed point `r` in the component of `f y` lifts to one in the
component of `y` with image in the component of `r`. -/
theorem exists_fixedPoint_lift_over_of_π₀ [SSet.KanComplex Y] [SSet.KanComplex R] (f : Y ⟶ R)
    [IsModHom G f] (hG : ∀ g : G _⦋0⦌, ∃ e : G _⦋1⦌, G.δ 1 e = oneApp G _ ∧ G.δ 0 e = g)
    (hf : ∀ n, 2 ≤ n → HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      (hoPullback.snd f (𝟙 R)))
    (y : Y _⦋0⦌) (r : (homotopyFixedPoints G R) _⦋0⦌)
    (hr : SSet.π₀.mk ((homotopyFixedPoints.forget G R).app (op ⦋0⦌) r) =
      SSet.π₀.mk (f.app _ y)) :
    ∃ h : (homotopyFixedPoints G Y) _⦋0⦌,
      SSet.π₀.mk ((homotopyFixedPoints.forget G Y).app (op ⦋0⦌) h) = SSet.π₀.mk y ∧
        SSet.π₀.mk ((mapFixedPoints f).app (op ⦋0⦌) h) = SSet.π₀.mk r := by
  have := CobordismLow.isModHom_id (G := G) (P := R)
  let _ := CobordismLow.pathModObj G R
  let _ := CobordismLow.hoPullbackModObj (G := G) f (𝟙 R)
  have hfst := CobordismLow.isModHom_hoPullback_fst (G := G) f (𝟙 R)
  have hsnd := CobordismLow.isModHom_hoPullback_snd (G := G) f (𝟙 R)
  let _ := tensorModObj G Y R
  let _ := tensorModObj G R R
  have := CobordismLow.isModHom_cospan (G := G) f (𝟙 R)
  have := CobordismLow.isModHom_ends (G := G) (Z := R)
  have hpath : IsModHom G (hoPullback.path f (𝟙 R)) := (isModHom_iff_smulApp G _ _ _).2
    fun n g x => CobordismLow.snd_pullbackSmul_app (G := G) _ _ g x
  have hev : ∀ i, IsModHom G (pathSpace.ev R i) := CobordismLow.isModHom_pathSpace_ev G R
  have := fibration_hoPullback_snd f (𝟙 R)
  let r₀ := (homotopyFixedPoints.forget G R).app (op ⦋0⦌) r
  obtain ⟨p, hp₀, hp₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge (f.app _ y) r₀).2
    (nonempty_edge_of_π₀_mk_eq R hr.symm)
  let q : Δ[0] ⟶ hoPullback f (𝟙 R) := hoPullback.mk (SSet.const y) (SSet.const r₀) p
    (by rw [SSet.const_comp, hp₀]) (by rw [Category.comp_id, hp₁])
  let m := SSet.yonedaEquiv q
  have hm₁ : (hoPullback.fst f (𝟙 R)).app _ m = y := by
    rw [← SSet.yonedaEquiv_comp, hoPullback.mk_fst, SSet.yonedaEquiv_const]
  have hm₂ : (hoPullback.snd f (𝟙 R)).app _ m = r₀ := by
    rw [← SSet.yonedaEquiv_comp, hoPullback.mk_snd, SSet.yonedaEquiv_const]
  obtain ⟨h, hh, hs⟩ := exists_fixedPoint_lift_over (hoPullback.snd f (𝟙 R)) hG hf m r hm₂.symm
  refine ⟨(mapFixedPoints (hoPullback.fst f (𝟙 R))).app (op ⦋0⦌) h, ?_, ?_⟩
  · have e := congrArg (fun t => t.app (op ⦋0⦌) h)
      (mapFixedPoints_forget (G := G) (hoPullback.fst f (𝟙 R)))
    refine (congrArg SSet.π₀.mk e).trans ?_
    exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ (hoPullback.fst f (𝟙 R))) hh).trans
      ((SSet.mapπ₀_mk _ m).trans (congrArg SSet.π₀.mk hm₁)))
  · let γ := (fixedPointPath G R).app (op ⦋0⦌)
      ((mapFixedPoints (hoPullback.path f (𝟙 R))).app (op ⦋0⦌) h)
    have hγ : ∀ i, (pathSpace.ev (homotopyFixedPoints G R) i).app (op ⦋0⦌) γ =
        (mapFixedPoints (pathSpace.ev R i)).app (op ⦋0⦌)
          ((mapFixedPoints (hoPullback.path f (𝟙 R))).app (op ⦋0⦌) h) := fun i => by
      exact congrArg (fun t : homotopyFixedPoints G (pathSpace R) ⟶ homotopyFixedPoints G R =>
        t.app (op ⦋0⦌) ((mapFixedPoints (hoPullback.path f (𝟙 R))).app (op ⦋0⦌) h))
          (fixedPointPath_ev (G := G) (R := R) i)
    obtain ⟨e⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).1
      ⟨SSet.yonedaEquiv.symm γ,
        SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          SSet.yonedaEquiv_const, hγ 0]),
        SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          SSet.yonedaEquiv_const, hγ 1])⟩
    refine Eq.trans ?_ ((SSet.π₀.sound e).trans (Eq.trans ?_ hs))
    · refine congrArg SSet.π₀.mk (Subtype.ext (Functor.HomObj.ext
        (funext fun c => funext fun b => ?_)))
      ext x
      exact congrArg (fun t => t.app c (h.1.app c b x))
        (hoPullback.condition₀ (f := f) (g := 𝟙 R))
    · refine congrArg SSet.π₀.mk (Subtype.ext (Functor.HomObj.ext
        (funext fun c => funext fun b => ?_)))
      ext x
      exact (congrArg (fun t => t.app c (h.1.app c b x))
        (hoPullback.condition₁ (f := f) (g := 𝟙 R))).symm

end FusionFieldTheory
