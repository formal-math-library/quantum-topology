import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.Stable.CornerUnique
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner

/-!
# Stability from squares that are both pushouts and pullbacks

A quasicategory with a zero object is stable as soon as every edge is, up to equivalence of
arrows, the upper edge of a null square that is both a pushout and a pullback, and likewise the
right edge of such a square (Lurie, *Higher algebra*, 1.1.1.9).  A null pushout square is then
equivalent to the given one on the same upper edge, so it is a pullback, and dually.

## Main results

* `InfinityCat.isPullbackSquare_of_invertible`: invariance of pullback squares.
* `InfinityCat.exists_square_edge_eq`: replacing an edge of a square by an equivalent one.
* `InfinityCat.isStableCategory_of_biCartesian`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

noncomputable section

namespace InfinityCat

attribute [local instance] SSet.opFunctor_isEquivalence SSet.opFunctor_monoidalClosedFunctor

variable {C : SSet.{u}} [Quasicategory C]

/-- Equivalent squares have equivalent reversals. -/
theorem exists_invertible_opSquare {z w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (e : Edge (homVertexEquiv _ C z) (homVertexEquiv _ C w))
    (he : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C).IsInvertibleEdge e.edge) :
    ∃ e' : Edge (homVertexEquiv _ C.op (opSquare w)) (homVertexEquiv _ C.op (opSquare z)),
      ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C.op).IsInvertibleEdge e'.edge := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  let H : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C := uncurry (SSet.yonedaEquiv.symm e.edge)
  let r : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1]).op :=
    lift (snd _ _ ≫ intervalReverse) (fst _ _ ≫ intervalReverse) ≫ opPair _ _
  let H' : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C.op :=
    lift (fst _ _ ≫ r) (snd _ _ ≫ intervalReverse) ≫ opPair _ _ ≫ opFunctor.map H
  have hc : curry H = SSet.yonedaEquiv.symm e.edge := MonoidalClosed.curry_uncurry _
  have hH₀ : ι₀ ≫ H = z := by
    refine (homVertexEquiv _ C).injective ?_
    rw [← e.src_eq, ← SSet.yonedaEquiv.apply_symm_apply e.edge, ← hc, δ_one_yonedaEquiv,
      ← (homVertexEquiv _ C).symm.injective.eq_iff, homVertexEquiv_symm_app_eq_lift_comp_uncurry,
      MonoidalClosed.uncurry_curry, Equiv.symm_apply_apply]
    rfl
  have hH₁ : ι₁ ≫ H = w := by
    refine (homVertexEquiv _ C).injective ?_
    rw [← e.tgt_eq, ← SSet.yonedaEquiv.apply_symm_apply e.edge, ← hc, δ_zero_yonedaEquiv,
      ← (homVertexEquiv _ C).symm.injective.eq_iff, homVertexEquiv_symm_app_eq_lift_comp_uncurry,
      MonoidalClosed.uncurry_curry, Equiv.symm_apply_apply]
    rfl
  have hH'₀ : ι₀ ≫ H' = opSquare w := by
    rw [← hH₁]
    ext d ⟨s, t⟩
    refine congrArg (fun v => opObjEquiv.symm (H.app _ v)) (Prod.ext rfl ?_)
    exact SSet.stdSimplex.ext _ _ fun _ => rfl
  have hH'₁ : ι₁ ≫ H' = opSquare z := by
    rw [← hH₀]
    ext d ⟨s, t⟩
    refine congrArg (fun v => opObjEquiv.symm (H.app _ v)) (Prod.ext rfl ?_)
    exact SSet.stdSimplex.ext _ _ fun _ => rfl
  let e' : Edge (homVertexEquiv _ C.op (opSquare w)) (homVertexEquiv _ C.op (opSquare z)) :=
    Edge.mk (SSet.yonedaEquiv (curry H'))
      (by
        rw [δ_one_yonedaEquiv, ← (homVertexEquiv _ C.op).symm.injective.eq_iff,
          homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry,
          Equiv.symm_apply_apply]
        exact hH'₀)
      (by
        rw [δ_zero_yonedaEquiv, ← (homVertexEquiv _ C.op).symm.injective.eq_iff,
          homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry,
          Equiv.symm_apply_apply]
        exact hH'₁)
  refine ⟨e', isInvertibleEdge_curry_of_components H' fun v => ?_⟩
  let v' : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋0⦌ := opObjEquiv (r.app _ v)
  let c := edgeOfHom (lift (SSet.const v') (𝟙 (Δ[1] : SSet.{u})) ≫ H)
  have hcomp : C.IsInvertibleEdge c.edge := by
    change C.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const v') (𝟙 _) ≫ H))
    rw [component_uncurry]
    exact LocalizationExistence.isInvertibleEdge_app _ he
  have hop := (isInvertibleEdge_iff_edge _).1 ((isInvertibleEdge_iff_edge c).2 hcomp).opEdge
  refine (congrArg C.op.IsInvertibleEdge ?_).mp hop
  refine congrArg (fun t => opObjEquiv.symm (H.app (op ⦋1⦌) t)) (Prod.ext ?_ ?_)
  · rfl
  · exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- **Pullback squares are stable under invertible edges of squares.** -/
theorem isPullbackSquare_of_invertible {z z' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (e : Edge (homVertexEquiv _ C z) (homVertexEquiv _ C z'))
    (he : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C).IsInvertibleEdge e.edge)
    (h : IsPullbackSquare ((unitSquareTriangle 0 1).map z') ((unitSquareTriangle 1 0).map z')) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨e', he'⟩ := exists_invertible_opSquare e he
  obtain ⟨I⟩ := he'
  let a : Edge (homVertexEquiv _ C.op (opSquare z)) (homVertexEquiv _ C.op (opSquare z')) :=
    I.inv.ofEq e'.tgt_eq e'.src_eq
  have ha : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C.op).IsInvertibleEdge a.edge :=
    ⟨({ inv := Edge.mk' e'.edge, homInvId := I.invHomId, invHomId := I.homInvId } :
      I.inv.InvStruct).ofEq rfl⟩
  rw [isPullbackSquare_iff_opSquare] at h ⊢
  exact isPushoutSquare_of_invertible a ha h

/-- **An edge of a square can be replaced by an equivalent one**, keeping pushouts, pullbacks
and zero lower left corners. -/
theorem exists_square_edge_eq (j : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) [Mono j]
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (φ : (Δ[1] : SSet.{u}) ⟶ C)
    (b : Edge (homVertexEquiv _ C (j ≫ z)) (homVertexEquiv _ C φ))
    (hb : ((ihom (Δ[1] : SSet.{u})).obj C).IsInvertibleEdge b.edge) :
    ∃ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, j ≫ w = φ ∧
      (IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) →
        IsZeroVertex C (w.app _ (unitSquareVertex 0 1))) ∧
      (IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
        IsPushoutSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w)) ∧
      (IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
        IsPullbackSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w)) := by
  obtain ⟨I⟩ := hb
  obtain ⟨v, E, ⟨J⟩, hE⟩ := (isIsofibration_pre (Y := C) j).2.2.2 (homVertexEquiv _ C z) _
    (b.ofEq (pre_app_homVertexEquiv _ _).symm rfl) ⟨I.ofEq rfl⟩
  obtain ⟨w, rfl⟩ := (homVertexEquiv _ C).surjective v
  have hw : j ≫ w = φ := (homVertexEquiv _ C).injective ((pre_app_homVertexEquiv _ _).symm.trans
    ((E.map ((pre j).app C)).tgt_eq.symm.trans
      ((congrArg (((ihom (Δ[1] : SSet.{u})).obj C).δ 0) hE).trans b.tgt_eq)))
  refine ⟨w, hw, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · let E' : Edge (z.app _ (unitSquareVertex 0 1)) (w.app _ (unitSquareVertex 0 1)) :=
      (E.map (SSet.evalAt C (unitSquareVertex 0 1))).ofEq (evalAt_app_diagramVertex z _)
        (evalAt_app_diagramVertex w _)
    have : IsIso (Truncated.HomotopyCategory.homMk E'.toTruncated) :=
      isIso_homMk_of_invStruct ((J.map _).ofEq rfl)
    exact isZeroVertex_of_iso (@asIso _ _ _ _ _ this) h
  · exact isPushoutSquare_of_invertible J.inv
      ⟨({ inv := E, homInvId := J.invHomId, invHomId := J.homInvId } :
        J.inv.InvStruct).ofEq rfl⟩ h
  · exact isPullbackSquare_of_invertible J.inv
      ⟨({ inv := E, homInvId := J.invHomId, invHomId := J.homInvId } :
        J.inv.InvStruct).ofEq rfl⟩ h

/-- A null pushout square with the upper edge of a null square that is both a pushout and a
pullback is a pullback. -/
theorem isPullbackSquare_of_upperEdge_eq {z z₀ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hz : IsZeroVertex C (z.app _ (unitSquareVertex 0 1)))
    (hz₀ : IsZeroVertex C (z₀.app _ (unitSquareVertex 0 1)))
    (htop : z₀.app _ (unitSquareEdge 0 0 1 0).edge = z.app _ (unitSquareEdge 0 0 1 0).edge)
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (h₀ : IsPushoutSquare ((unitSquareTriangle 0 1).map z₀) ((unitSquareTriangle 1 0).map z₀))
    (h₁ : IsPullbackSquare ((unitSquareTriangle 0 1).map z₀) ((unitSquareTriangle 1 0).map z₀)) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  obtain ⟨b, ⟨I⟩⟩ := exists_invertible_span hz hz₀ htop
  obtain ⟨E, -, hE⟩ := IsInitialOver.exists_invertible_lift
    (isInitialExtension_squareSpan_of_isPushoutSquare z h)
    (isInitialExtension_squareSpan_of_isPushoutSquare z₀ h₀)
    (b.ofEq (pre_app_homVertexEquiv _ _).symm (pre_app_homVertexEquiv _ _).symm) (I.ofEq rfl)
  exact isPullbackSquare_of_invertible E hE h₁

/-- The upper edge of the square, as a map. -/
theorem mono_unitSquareEdge_upper :
    Mono (SSet.yonedaEquiv.symm (unitSquareEdge.{u} 0 0 1 0).edge :
      (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) := by
  refine mono_of_mono_fac (f := fst (Δ[1] : SSet.{u}) Δ[1]) (h := 𝟙 (Δ[1] : SSet.{u})) ?_
  refine SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- The right edge of the square, as a map. -/
theorem mono_unitSquareEdge_right :
    Mono (SSet.yonedaEquiv.symm (unitSquareEdge.{u} 1 0 1 1).edge :
      (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) := by
  refine mono_of_mono_fac (f := snd (Δ[1] : SSet.{u}) Δ[1]) (h := 𝟙 (Δ[1] : SSet.{u})) ?_
  refine SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- Replacing a chosen edge of a null square that is both a pushout and a pullback. -/
theorem exists_biCartesian_edge_eq (ε : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋1⦌)
    [Mono (SSet.yonedaEquiv.symm ε)]
    {x y : C _⦋0⦌} (g : Edge x y) (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hz : IsZeroVertex C (z.app _ (unitSquareVertex 0 1)))
    (hpo : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (hpb : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (b : Edge (homVertexEquiv _ C (SSet.yonedaEquiv.symm (z.app _ ε)))
      (homVertexEquiv _ C (SSet.yonedaEquiv.symm g.edge)))
    (hb : ((ihom (Δ[1] : SSet.{u})).obj C).IsInvertibleEdge b.edge) :
    ∃ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, w.app _ ε = g.edge ∧
      IsZeroVertex C (w.app _ (unitSquareVertex 0 1)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) := by
  obtain ⟨I⟩ := hb
  obtain ⟨w, hw, hnull, hpo', hpb'⟩ := exists_square_edge_eq (SSet.yonedaEquiv.symm ε) z
    (SSet.yonedaEquiv.symm g.edge)
    (b.ofEq (congrArg _ (SSet.yonedaEquiv_symm_comp ε z).symm) rfl) ⟨I.ofEq rfl⟩
  rw [SSet.yonedaEquiv_symm_comp] at hw
  exact ⟨w, SSet.yonedaEquiv.symm.injective hw, hnull hz, hpo' hpo, hpb' hpb⟩

/-- **A quasicategory with a zero object is stable as soon as every edge is equivalent to the
upper edge, and to the right edge, of a null square that is both a pushout and a pullback.** -/
theorem isStableCategory_of_biCartesian (h₀ : ∃ v, IsZeroVertex C v)
    (hcofib : ∀ {x y : C _⦋0⦌} (g : Edge x y), ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
      ∃ b : Edge (homVertexEquiv (Δ[1] : SSet.{u}) C
          (SSet.yonedaEquiv.symm (z.app _ (unitSquareEdge 0 0 1 0).edge)))
        (homVertexEquiv (Δ[1] : SSet.{u}) C (SSet.yonedaEquiv.symm g.edge)),
        ((ihom (Δ[1] : SSet.{u})).obj C).IsInvertibleEdge b.edge)
    (hfib : ∀ {x y : C _⦋0⦌} (f : Edge x y), ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
      ∃ b : Edge (homVertexEquiv (Δ[1] : SSet.{u}) C
          (SSet.yonedaEquiv.symm (z.app _ (unitSquareEdge 1 0 1 1).edge)))
        (homVertexEquiv (Δ[1] : SSet.{u}) C (SSet.yonedaEquiv.symm f.edge)),
        ((ihom (Δ[1] : SSet.{u})).obj C).IsInvertibleEdge b.edge) :
    IsStableCategory C := by
  have := mono_unitSquareEdge_upper.{u}
  have := mono_unitSquareEdge_right.{u}
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have hcofib' : ∀ {x y : C _⦋0⦌} (g : Edge x y), ∃ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      w.app _ (unitSquareEdge 0 0 1 0).edge = g.edge ∧
      IsZeroVertex C (w.app _ (unitSquareVertex 0 1)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) :=
    fun {x y} g => by
      obtain ⟨z, hz, hpo, hpb, b, hb⟩ := hcofib g
      exact exists_biCartesian_edge_eq _ g z hz hpo hpb b hb
  have hfib' : ∀ {x y : C _⦋0⦌} (f : Edge x y), ∃ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      w.app _ (unitSquareEdge 1 0 1 1).edge = f.edge ∧
      IsZeroVertex C (w.app _ (unitSquareVertex 0 1)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) :=
    fun {x y} f => by
      obtain ⟨z, hz, hpo, hpb, b, hb⟩ := hfib f
      exact exists_biCartesian_edge_eq _ f z hz hpo hpb b hb
  refine isStableCategory_of_squares h₀ (fun f => ?_) (fun g => ?_)
    fun z hz => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨w, hf, hw, -, hpb⟩ := hfib' f
    exact ⟨w, hf, hw, hpb⟩
  · obtain ⟨w, hg, hw, hpo, -⟩ := hcofib' g
    exact ⟨w, hg, hw, hpo⟩
  · obtain ⟨z₀, he, hz₀, hpo, hpb⟩ := hfib' ((unitSquareEdge 1 0 1 1).map z)
    rw [isPushoutSquare_iff_opSquare]
    exact isPullbackSquare_of_upperEdge_eq (isZeroVertex_opSquare.2 hz)
      (isZeroVertex_opSquare.2 hz₀)
      (by rw [opSquare_app_upperEdge, opSquare_app_upperEdge]; exact congrArg _ he)
      ((isPullbackSquare_iff_opSquare z).1 h) ((isPullbackSquare_iff_opSquare z₀).1 hpb)
      ((isPushoutSquare_iff_opSquare z₀).1 hpo)
  · obtain ⟨z₀, he, hz₀, hpo, hpb⟩ := hcofib' ((unitSquareEdge 0 0 1 0).map z)
    exact isPullbackSquare_of_upperEdge_eq hz hz₀ he h hpo hpb

end InfinityCat

end
