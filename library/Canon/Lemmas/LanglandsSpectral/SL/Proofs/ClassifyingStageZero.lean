import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.Postnikov.ZeroHomology
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.LiftedPoints
import Canon.Lemmas.LanglandsSpectral.LS.Chart.Proofs.ClassifyingInjective
import Canon.Lemmas.LanglandsSpectral.SL.KoszulPointMaps
import Canon.Lemmas.LanglandsSpectral.SL.PointsFromStageZero
import Canon.Lemmas.LanglandsStatement.LocalSystems.Proofs.PostnikovLocal

/-!
# Torsors over semifree algebras are those over their components

The classifying stack of a smooth affine group has smooth paths, so two points with joined
transports along an edge that is bijective on `π₀` are joined.  Along the Postnikov tower every
point over the discrete algebra under a semifree one lifts, as deformations along split
extensions are connected.

## Main results

* `LanglandsSpectral.π₀_mk_eq_of_isIso_edgeMap`: uniqueness.
* `LanglandsSpectral.exists_transports_of_isIso_edgeMap`: existence.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat CommDGAlgCat DerivedGeometry
open SSet (leftFibrations hoObj edgeClass)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

/-- The map of an edge on `π₀` is invertible exactly when it is bijective. -/
theorem isIso_edgeMap_iff_bijective {k : Type u} [CommRing k] [Algebra ℚ k]
    {a b : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge a b) :
    IsIso (edgeMap (animatedAlgebras.piZero k) e) ↔
      Function.Bijective (nerve.homEquiv (e.map (animatedAlgebras.piZero k))).hom :=
  ConcreteCategory.isIso_iff_bijective (nerve.homEquiv (e.map (animatedAlgebras.piZero k)))

/-- The resolved map of a map bijective on `H₀` is invertible on `π₀`. -/
theorem isIso_edgeMap_resolutionEdge {k : Type u} [CommRing k] [Algebra ℚ k]
    {A B : CommDGAlgCat.{u} k} (hA : ∀ i < 0, A.obj.deg i = ⊥) (hB : ∀ i < 0, B.obj.deg i = ⊥)
    {f : A ⟶ B} (hf : Function.Bijective (homologyZeroMap f)) :
    IsIso (edgeMap (animatedAlgebras.piZero k) (resolutionEdge f)) := by
  have hbij : RingHom.RespectsIso (fun f => Function.Bijective f) :=
    ⟨fun _ i h => i.bijective.comp h, fun _ i h => h.comp i.bijective⟩
  have h₃ := (animatedAlgebras.homEquiv_map_piZero_iff (P := fun f => Function.Bijective f) hbij
    (resolutionEdge f)).2 (piZeroMap_resolutionEdge (P := fun f => Function.Bijective f) hbij f
      (bijective_homologyZeroMap_resolutionMap hB hA hf))
  exact (isIso_edgeMap_iff_bijective _).2 h₃

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

/-- **Points of a classifying stack with joined transports along an edge invertible on `π₀` are
joined.** -/
theorem π₀_mk_eq_of_isIso_edgeMap (hη : IsClassifyingStack k H η)
    {u v : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌} (g : SSet.Edge u v)
    (hg : IsIso (edgeMap (animatedAlgebras.piZero k) g))
    {x x' : (pullback Z.obj.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌}
    {y : (pullback Z.obj.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌}
    (hx : Transports (W := Z.obj) (edgeClass g) x y)
    (hx' : Transports (W := Z.obj) (edgeClass g) x' y) :
    SSet.π₀.mk x = SSet.π₀.mk x' := by
  replace hg := (isIso_edgeMap_iff_bijective g).1 hg
  exact π₀_mk_eq_of_smooth_ends Z.property (isAffineMorphismWith_ends_classifyingStack hη)
    hg.2 (fun a b ha hb => (congrArg (· * b) (hg.1 (ha.trans (map_zero _).symm))).trans
      (zero_mul b)) hx hx'

/-- A point over the discrete algebra of the components of a semifree algebra comes from a point
over its resolution. -/
theorem exists_transports_resolvedPoint (hη : IsClassifyingStack k H η) {K : CommDGAlgCat.{u} k}
    (hK : ∀ i < 0, K.obj.deg i = ⊥) (hsK : IsSemifree K) {R : CommAlgCat.{u} k}
    (r : SSet.Edge (resolvedPoint K) (discreteVertex R))
    (hr : IsIso (edgeMap (animatedAlgebras.piZero k) r))
    (x : (pullback Z.obj.hom (SSet.const (X := Δ[0]) (discreteVertex R))) _⦋0⦌) :
    ∃ w : (pullback Z.obj.hom (SSet.const (X := Δ[0]) (resolvedPoint K))) _⦋0⦌,
      Transports (W := Z.obj) (edgeClass r) w x := by
  have := animatedAlgebras.quasicategory k
  let E₀ : SSet.Edge (resolvedPoint K) (resolvedPoint (postnikov hK 0)) :=
    resolutionEdge (postnikovMap hK 0)
  obtain ⟨R', j, hj⟩ := exists_invertible_discreteEdge (postnikov_zero_discrete hK)
  have : IsIso (edgeClass j) := (isInvertibleEdge_iff_isIso_class j).1 hj
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (edgeClass E₀ ≫ inv (edgeClass j))
  obtain ⟨θ, hθ⟩ := exists_discreteEdge_factor r hr c
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq (edgeClass (discreteEdge θ) ≫ edgeClass j)
  have hra : edgeClass r ≫ edgeClass a = edgeClass E₀ :=
    (congrArg (edgeClass r ≫ ·) ha).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ edgeClass j) (hθ.trans hc)).trans ((Category.assoc _ _ _).trans
        ((congrArg (edgeClass E₀ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _)))))
  have hia : IsIso (edgeMap (animatedAlgebras.piZero k) a) := by
    obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff r a E₀).2 hra
    have h := isIso_edgeMap_resolutionEdge hK (postnikov_connective hK 0)
      (bijective_homologyZeroMap_postnikovMap hK 0)
    change IsIso (edgeMap (animatedAlgebras.piZero k) E₀) at h
    rw [← edgeMap_comp _ t] at h
    exact IsIso.of_isIso_comp_left (edgeMap (animatedAlgebras.piZero k) r) _
  obtain ⟨p₀, hp₀⟩ := Transports.exists_right (W := Z.obj) Z.property (edgeClass a) x
  obtain ⟨p, hp⟩ := exists_transports_postnikovMap_zero (V := Z.obj) Z.property
    (isPostnikovLocal_classifyingStack hη)
    (fun _ => injectiveOnShift_classifyingStack hη (by positivity)) hK hsK p₀
  obtain ⟨z, hz⟩ := Transports.exists_right (W := Z.obj) Z.property (edgeClass r) p
  exact ⟨p, hz.congr (W := Z.obj) Z.property rfl
    (π₀_mk_eq_of_isIso_edgeMap hη a hia (hz.div' (W := Z.obj) Z.property hp hra) hp₀)⟩

/-- **A point over the discrete algebra of the components of a semifree algebra comes from a
point over that algebra.** -/
theorem exists_transports_of_isIso_edgeMap (hη : IsClassifyingStack k H η)
    (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) {R : CommAlgCat.{u} k}
    (r : SSet.Edge ((toAnimated k).app _ (algebraVertex S)) (discreteVertex R))
    (hr : IsIso (edgeMap (animatedAlgebras.piZero k) r))
    (x : (pullback Z.obj.hom (SSet.const (X := Δ[0]) (discreteVertex R))) _⦋0⦌) :
    ∃ w : (pullback Z.obj.hom
        (SSet.const (X := Δ[0]) ((toAnimated k).app _ (algebraVertex S)))) _⦋0⦌,
      Transports (W := Z.obj) (edgeClass r) w x := by
  have := animatedAlgebras.quasicategory k
  have hS : ∀ i < 0, S.1.obj.deg i = ⊥ := fun i hi =>
    (Submodule.eq_bot_iff _).2 fun a ha => eq_zero_of_isSemifree_of_neg S.2 i hi a ha
  let j : SSet.Edge (resolvedPoint S.1) ((toAnimated k).app _ (algebraVertex S)) :=
    (edgeOfHom (resolvedAlgebra S.1) S
      (homOfMap (X := resolvedAlgebra S.1) (Y := S) (resolutionProj S.1))).map (toAnimated k)
  have hj : InfinityCat.IsInvertibleEdge j := InfinityCat.IsInvertibleEdge.map
    (IsHomologyBijective.isInvertibleEdge (X := resolvedAlgebra S.1) (Y := S)
      (f := resolutionProj S.1) (isHomologyBijective_resolutionProj hS)) (toAnimated k)
  obtain ⟨r', ⟨t⟩⟩ := InfinityCat.exists_compStruct j r
  have hij : IsIso (edgeMap (animatedAlgebras.piZero k) j) :=
    (isInvertibleEdge_iff_isIso_homEquiv _).1 (hj.map _)
  have hr' : IsIso (edgeMap (animatedAlgebras.piZero k) r') := by
    rw [← edgeMap_comp _ t]
    exact IsIso.comp_isIso
  obtain ⟨w', hw'⟩ := exists_transports_resolvedPoint hη hS S.2 r' hr' x
  obtain ⟨w, hw⟩ := Transports.exists_right (W := Z.obj) Z.property (edgeClass j) w'
  exact ⟨w, hw.div' (W := Z.obj) Z.property hw'
    ((TwoCells.nonempty_compStruct_iff j r r').1 ⟨t⟩)⟩

end LanglandsSpectral

end
