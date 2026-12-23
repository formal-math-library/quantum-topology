import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteClasses
import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteFibres
import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteModels
import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.CorepresentedLifts
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SliceDiscretePoints
import Canon.Lemmas.LanglandsSpectral.ICN.PointsOverStageZero
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiscreteEdges

/-!
# A smooth chart reaches a point when it reaches its classical truncation

Let `W` be a Postnikov local left fibration over animated algebras with connected deformations
along split extensions and `x` a point over a smooth algebra.  A point over a semifree algebra
receives an edge from `x` as soon as the discrete point under it does: the map of algebras lifts,
as the algebra is smooth, and the lifted point is the given one by uniqueness.

## Main results

* `LanglandsSpectral.nonempty_edge_of_edge_discretePoint`: the theorem.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat CommDGAlgCat
open DerivedGeometry DerivedGeometry.Prestack
open SSet (leftFibrations hoObj edgeClass)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

section

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- The stage zero of a connective algebra is in degree zero. -/
theorem postnikov_zero_discrete {A : CommDGAlgCat.{u} k} (hA : ∀ i < 0, A.obj.deg i = ⊥) :
    ∀ i ≠ 0, (postnikov hA 0).obj.deg i = ⊥ := fun i hi =>
  (Submodule.eq_bot_iff _).2 fun x hx => by
    rcases lt_or_gt_of_ne hi with h | h
    · exact eq_zero_of_connective (postnikov_connective hA 0) h hx
    · exact eq_zero_of_lt_deg hA (by simpa using h) hx

omit [Algebra ℚ k] in
/-- An edge to a discrete algebra that is bijective on `π₀` factors every other one. -/
theorem exists_discreteEdge_factor {X : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    {R S : CommAlgCat.{u} k} (r : SSet.Edge X (discreteVertex R))
    (hr : IsIso (edgeMap (animatedAlgebras.piZero k) r)) (c : SSet.Edge X (discreteVertex S)) :
    ∃ θ : R ⟶ S, edgeClass r ≫ edgeClass (discreteEdge θ) = edgeClass c := by
  have := animatedAlgebras.quasicategory k
  let θ : R ⟶ S := (discreteRingIso R).inv ≫ inv (edgeMap (animatedAlgebras.piZero k) r) ≫
    edgeMap (animatedAlgebras.piZero k) c ≫ (discreteRingIso S).hom
  obtain ⟨t, ht⟩ := TwoCells.exists_homMk_eq (edgeClass r ≫ edgeClass (discreteEdge θ))
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff r (discreteEdge θ) t).2 ht.symm
  refine ⟨θ, ht.symm.trans (edgeClass_eq_of_edgeMap_piZero_eq t c ?_)⟩
  rw [← edgeMap_comp _ s, ← cancel_mono (discreteRingIso S).hom, Category.assoc,
    edgeMap_discreteEdge]
  simp only [θ, Iso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc]

omit [Algebra ℚ k] in
/-- Whether `π₀` of an edge is an isomorphism does not depend on the names of its ends. -/
theorem isIso_edgeMap_ofEq {x x' y y' : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge x y) (hx : x = x') (hy : y = y')
    (h : IsIso (edgeMap (animatedAlgebras.piZero k) e)) :
    IsIso (edgeMap (animatedAlgebras.piZero k) (e.ofEq hx hy)) := by
  subst hx hy
  exact h

end

variable {k : Type u} [Field k] [CharZero k] {W : DerivedGeometry.Prestack k}

attribute [local instance] DivisionRing.toRatAlgebra

/-- **A smooth chart reaches a point when it reaches the discrete point under it.** -/
theorem nonempty_edge_of_edge_discretePoint (hl : IsPostnikovLocal W.obj)
    (h : ∀ n : ℕ, InjectiveOnShift W.obj (n + 1 : ℕ)) (x : DiscretePoint W.proj)
    [Algebra.Smooth k x.R] {S : CommDGAlgCat.{u} k} (hS : ∀ i < 0, S.obj.deg i = ⊥)
    (hsS : IsSemifree S) {y : W.points _⦋0⦌} (hy : W.proj.app _ y = resolvedPoint S)
    (z : DiscretePoint W.proj) (ε : SSet.Edge y z.pt)
    (hε : IsIso (pointMap (animatedAlgebras.piZero k) W.proj ε)) (d : SSet.Edge x.pt z.pt) :
    Nonempty (SSet.Edge x.pt y) := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have hW : leftFibrations W.obj.hom := W.property
  have : SSet.Quasicategory W.points := quasicategory_of_leftFibrations W.property
  let E₀ : SSet.Edge (resolvedPoint S) (resolvedPoint (postnikov hS 0)) :=
    (algebraEdge (R := resolvedAlgebra S) (S := resolvedAlgebra (postnikov hS 0))
      (resolutionMap (postnikovMap hS 0))).map (toAnimated k)
  have hE₀ : edgeClass E₀ = resolvedClass (postnikovMap hS 0) := rfl
  obtain ⟨R, j, hj⟩ := exists_invertible_discreteEdge (postnikov_zero_discrete hS)
  have : IsIso (edgeClass j) := (isInvertibleEdge_iff_isIso_class j).1 hj
  let r : SSet.Edge (resolvedPoint S) (discreteVertex z.R) := (ε.map W.proj).ofEq hy z.over
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (edgeClass E₀ ≫ inv (edgeClass j))
  obtain ⟨θ, hθ⟩ := exists_discreteEdge_factor r (isIso_edgeMap_ofEq (ε.map W.proj) hy z.over hε) c
  have hu : edgeClass r ≫ edgeClass (discreteEdge θ) ≫ edgeClass j = edgeClass E₀ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ edgeClass j) (hθ.trans hc)).trans
      ((Category.assoc _ _ _).trans ((congrArg (edgeClass E₀ ≫ ·) (IsIso.inv_hom_id _)).trans
        (Category.comp_id _))))
  -- the point under the given one over the stage zero receives an edge from the chart
  obtain ⟨Y, hY⟩ := exists_fibre_point (W := W.obj) y hy
  obtain ⟨Z, hZ⟩ := exists_fibre_point (W := W.obj) z.pt z.over
  obtain ⟨Y₀, hY₀⟩ := Transports.exists_right (W := W.obj) hW (edgeClass E₀) Y
  have hYZ : Transports (W := W.obj) (edgeClass r) Y Z :=
    Transports.of_edge r (ε.ofEq hY.symm hZ.symm) rfl
  obtain ⟨δ, -, -, -⟩ := hYZ.div' (W := W.obj) hW hY₀ hu
  obtain ⟨d₀, -⟩ := TwoCells.exists_homMk_eq (edgeClass (d.ofEq rfl hZ.symm) ≫ edgeClass δ)
  -- its lift over the algebra
  obtain ⟨w, hw, -⟩ := exists_slicePointEdge_eq d₀
  let σ := altSlice.forget (SSet.const x.pt : Δ[0] ⟶ W.points)
  have hσW : leftFibrations (σ ≫ W.proj) :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
      (altSlice.leftFibrations_forget _) hW
  obtain ⟨s, e, he⟩ := exists_edge_over_of_isStronglyInitial x.R hT hσW
    (HomInitial.isStronglyInitial_identity x.pt) (DiscretePoint.identity x).over hS
    (postnikov_connective hS 0) (bijective_homologyZeroMap_postnikovMap hS 0) w
    ((congrArg (W.proj.app _) hw).trans (hom_app_fst (W := W.obj) Y₀))
  have hs : W.proj.app _ (σ.app _ s) = resolvedPoint S :=
    ((e.map (σ ≫ W.proj)).src_eq).symm.trans
      ((congrArg ((animatedAlgebras k : SSet.{u + 1}).δ 1) he).trans E₀.src_eq)
  obtain ⟨X₁, hX₁⟩ := exists_fibre_point (W := W.obj) (σ.app _ s) hs
  have hX₁Y₀ : Transports (W := W.obj) (edgeClass E₀) X₁ Y₀ :=
    Transports.of_edge E₀ ((e.map σ).ofEq hX₁.symm hw) he
  -- the lift is the given point
  have key := π₀_mk_eq_of_transports_postnikovMap hW hl h hS hsS hX₁Y₀ hY₀
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW (resolvedPoint S)
  obtain ⟨v⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ key
  obtain ⟨f, -⟩ := TwoCells.exists_homMk_eq (edgeClass (slicePointEdge s) ≫
    edgeClass ((v.map (pullback.fst _ _)).ofEq hX₁ hY))
  exact ⟨f⟩

end LanglandsSpectral

end
