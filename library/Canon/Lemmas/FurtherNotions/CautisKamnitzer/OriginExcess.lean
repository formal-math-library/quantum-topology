/-
Excess intersection at the origin of the line.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.DerivedExternalTriangle
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.DerivedTensorSymmetry
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackUnit
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TensorUnit
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistDerivedTensor
import Canon.Lemmas.FurtherNotions.CautisKamnitzer.WeightPart

/-!
# Excess intersection at the origin of the line

On the line with the coordinate of weight one the origin meets itself in excess: the derived
restriction of its sheaf to the origin, and the derived tensor product of the sheaf with itself,
have the weight zero in the degree zero and the weight one in the degree minus one.
-/

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram DerivedCategory Pretriangulated

open FurtherTheory EquivariantSheaf

noncomputable section

namespace FurtherNotions.CautisKamnitzer

/-- On an affine variety the functions whose constants have the weight `a` are the structure sheaf
twisted by `a`. -/
theorem nonempty_corep_iso_twist {P : Type} [Preorder P] {X : GradedRingDiagram P} {U : P}
    (hU : ∀ V, U ≤ V) (a : ℤ) : Nonempty (Linear.RightModule.corep ℂ (⟨U, a⟩ : X.Site) ≅
      (X.twist a).obj (unitSheaf X)) := by
  let M := (X.twist a).obj (unitSheaf X)
  let x : (unitSheaf X).obj.obj (⟨U, a - a⟩ : X.Site) :=
    unitSection ⟨U, a - a⟩ ⟨1, (sub_self a).symm ▸ one_mem_piece U⟩
  let φ : Linear.RightModule.corep ℂ (⟨U, a⟩ : X.Site) ⟶ M := corepDesc M x
  have hφ (B : X.Site) (f : (⟨U, a⟩ : X.Site) ⟶ B) :
      unitValue (⟨B.pos, B.wt - a⟩ : X.Site) (φ.hom.app B f) = f.1 := by
    refine (unitValue_map ((Site.shiftWeight a).map f) (hU B.pos) x).trans ?_
    have h (r : X.ring B.pos) : X.res (hU B.pos) (1 : X.ring U) * r = r := by
      rw [map_one, one_mul]
    exact (h _).trans (Site.shiftWeight_map_val a f)
  have : IsIso φ := isIso_of_isIso_app _ fun B =>
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun f g h => Subtype.ext ((hφ B f).symm.trans
      ((congrArg (unitValue (⟨B.pos, B.wt - a⟩ : X.Site)) h).trans (hφ B g))), fun y =>
      ⟨⟨unitValue (⟨B.pos, B.wt - a⟩ : X.Site) y, unitValue_mem _ y, fun hn => absurd (hU _) hn⟩,
        unitValue_injective _ (hφ B _)⟩⟩
  exact ⟨asIso φ⟩

/-- The weights of a cone: if no weight occurs both in the source and in the target of a map, the
cone has those of the target and, one degree lower, those of the source. -/
theorem nontrivial_homology_cone {Q : Type} [Preorder Q] {Y : GradedRingDiagram Q}
    {T : Triangle (DerivedCategory Y.Modules)} (hT : T ∈ distTriang _) (A : Y.Site)
    (h : ∀ i, IsZero (((homologyFunctor Y.Modules i).obj T.obj₁).obj.obj A) ∨
      IsZero (((homologyFunctor Y.Modules i).obj T.obj₂).obj.obj A)) (i : ℤ) :
    IsZero (((homologyFunctor Y.Modules i).obj T.obj₃).obj.obj A) ↔
      IsZero (((homologyFunctor Y.Modules i).obj T.obj₂).obj.obj A) ∧
        IsZero (((homologyFunctor Y.Modules (i + 1)).obj T.obj₁).obj.obj A) := by
  let V := Linear.RightModule.valueAt ℂ A
  have e₂ := (HomologySequence.exact₂ T hT i).map V
  have e₃ := (HomologySequence.exact₃ T hT i (i + 1) rfl).map V
  have e₁ := (HomologySequence.exact₁ T hT i (i + 1) rfl).map V
  refine ⟨fun h₃ => ⟨(h i).elim (fun h₁ => ?_) id, (h (i + 1)).elim id fun h₂ => ?_⟩, fun h' => ?_⟩
  · exact e₂.isZero_of_both_zeros (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)
  · exact e₁.isZero_of_both_zeros (h₃.eq_of_src _ _) (h₂.eq_of_tgt _ _)
  · exact e₃.isZero_of_both_zeros (h'.1.eq_of_src _ _) (h'.2.eq_of_tgt _ _)

/-- The weights of a twist of a module that has the weight zero alone. -/
theorem isZero_homology_twist {Q : Type} [Preorder Q] {Y : GradedRingDiagram Q} {N : Y.Modules}
    (hN : ∀ A, Nontrivial (N.obj.obj A) ↔ A.wt = 0) {B : DerivedCategory Y.Modules} {k : ℤ}
    (e : B ≅ (Y.derivedTwist k).obj ((singleFunctor _ 0).obj N)) (i : ℤ) (A : Y.Site) :
    IsZero (((homologyFunctor Y.Modules i).obj B).obj.obj A) ↔ ¬ (i = 0 ∧ A.wt = k) := by
  refine ((Linear.RightModule.valueAt ℂ A).mapIso ((homologyFunctor Y.Modules i).mapIso
    (e ≪≫ (derivedTwistSingleIso Y k 0).app N))).isZero_iff.trans
      (ModuleCat.isZero_iff_subsingleton.trans (not_nontrivial_iff_subsingleton.symm.trans
        (not_congr ((nontrivial_homology_single (Linear.RightModule.valueAt ℂ A) _ 0 i).trans (and_congr_right fun _ =>
          (hN (⟨A.pos, A.wt - k⟩ : Y.Site)).trans sub_eq_zero)))))

/-- The weights of an object that is restricted to the origin in excess. -/
theorem nontrivial_homology_excess {Q : Type} [Preorder Q] {Y : GradedRingDiagram Q} {N : Y.Modules}
    (hN : ∀ A, Nontrivial (N.obj.obj A) ↔ A.wt = 0) {T : Triangle (DerivedCategory Y.Modules)}
    (hT : T ∈ distTriang _) (e₁ : T.obj₁ ≅ (Y.derivedTwist 1).obj ((singleFunctor _ 0).obj N))
    (e₂ : T.obj₂ ≅ (Y.derivedTwist 0).obj ((singleFunctor _ 0).obj N)) (i : ℤ) (A : Y.Site) :
    Nontrivial (((homologyFunctor Y.Modules i).obj T.obj₃).obj.obj A) ↔
      i = 0 ∧ A.wt = 0 ∨ i = -1 ∧ A.wt = 1 := by
  rw [← not_subsingleton_iff_nontrivial, ← ModuleCat.isZero_iff_subsingleton,
    nontrivial_homology_cone hT A (fun i => by
      rw [isZero_homology_twist hN e₁, isZero_homology_twist hN e₂]; omega) i,
    isZero_homology_twist hN e₁, isZero_homology_twist hN e₂]
  omega

/-- The functions on the line in one degree, as the structure sheaf twisted. -/
def lineSingleIso (a : ℤ) : (singleFunctor weightOneLine.Modules 0).obj
      (Linear.RightModule.corep ℂ (lineAt a)) ≅
    (weightOneLine.derivedTwist a).obj ((singleFunctor _ 0).obj (unitSheaf weightOneLine)) :=
  (singleFunctor _ 0).mapIso (nonempty_corep_iso_twist (fun _ => le_rfl) a).some ≪≫
    ((derivedTwistSingleIso weightOneLine a 0).app _).symm

/-- The functions of a point have the weight zero. -/
theorem nontrivial_unitSheaf_point_iff (A : point.Site) :
    Nontrivial ((unitSheaf point).obj.obj A) ↔ A.wt = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨y, hy⟩ := @exists_ne _ h 0
    by_contra hA
    refine hy (unitValue_injective A ((pointScalar_eq_zero (A := ⟨PUnit.unit, 0⟩) (B := A)
      (Ne.symm hA) ⟨unitValue A y, ?_, fun hn => absurd le_rfl hn⟩).trans (map_zero _).symm))
    exact (sub_zero A.wt).symm ▸ unitValue_mem A y
  · refine nontrivial_of_ne (unitSection A ⟨1, h ▸ one_mem_piece A.pos⟩) 0 fun h' =>
      one_ne_zero (α := ℂ) ?_
    exact (congrArg (unitValue A) h').trans (map_zero _)

/-- **The derived restriction of the sheaf of the origin to the origin** has the weight zero in the
degree zero and the weight one in the degree minus one. -/
theorem nontrivial_pullback_origin_iff (i : ℤ) (A : point.Site) :
    Nontrivial (((homologyFunctor point.Modules i).obj ((derivedPullback weightOneLineOrigin).obj
      ((singleFunctor _ 0).obj originSheaf))).obj.obj A) ↔ i = 0 ∧ A.wt = 0 ∨ i = -1 ∧ A.wt = 1 :=
  let e (a : ℤ) := (derivedPullback weightOneLineOrigin).mapIso (lineSingleIso a) ≪≫
    (derivedTwistPullbackIso weightOneLineOrigin a).app _ ≪≫
    (point.derivedTwist a).mapIso (derivedPullbackUnitIso weightOneLineOrigin)
  nontrivial_homology_excess nontrivial_unitSheaf_point_iff
    ((derivedPullback weightOneLineOrigin).map_distinguished _
      shortExact_originSheaf.singleTriangle_distinguished) (e 1) (e 0) i A

/-- The tensor product with a twist of the structure sheaf is the twist. -/
def tensorTwistUnitIso {P : Type} [Preorder P] (X : GradedRingDiagram P)
    (A : DerivedCategory X.Modules) (a : ℤ) :
    ((derivedTensor X).obj A).obj ((X.derivedTwist a).obj ((singleFunctor _ 0).obj (unitSheaf X))) ≅
      (X.derivedTwist a).obj A :=
  ((derivedTensorTwistRightIso X a).app A).app _ ≪≫ (X.derivedTwist a).mapIso
    (((derivedTensorSymmetry X).app A).app _ ≪≫ (derivedTensorUnitIso X).app A)

/-- **The derived tensor product of the sheaf of the origin with itself** has the weight zero in the
degree zero and the weight one in the degree minus one. -/
theorem nontrivial_tensor_origin_iff (i : ℤ) (A : weightOneLine.Site) :
    Nontrivial (((homologyFunctor weightOneLine.Modules i).obj (((derivedTensor weightOneLine).obj
      ((singleFunctor _ 0).obj originSheaf)).obj ((singleFunctor _ 0).obj originSheaf))).obj.obj A) ↔
        i = 0 ∧ A.wt = 0 ∨ i = -1 ∧ A.wt = 1 := by
  let O := (singleFunctor weightOneLine.Modules 0).obj originSheaf
  let T := HomologicalComplex₂.derivedTotalisation _
    (isInvertedBy_externalLeft weightOneLine weightOneLine (Q.objPreimage O))
  let e : T ⋙ derivedPullback (Map.diagonal weightOneLine) ≅ (derivedTensor weightOneLine).obj O :=
    Functor.isoWhiskerRight (derivedExternalProductLeftIso weightOneLine weightOneLine O) _
  let e' (a : ℤ) := e.app _ ≪≫ ((derivedTensor weightOneLine).obj O).mapIso (lineSingleIso a) ≪≫
    tensorTwistUnitIso weightOneLine O a
  refine ((Linear.RightModule.valueAt ℂ A).mapIso ((homologyFunctor _ i).mapIso
    (e.app O))).toLinearEquiv.toEquiv.nontrivial_congr.symm.trans
      (nontrivial_homology_excess (N := originSheaf) (fun A => nontrivial_originSheaf_iff A.wt)
        ((derivedPullback (Map.diagonal weightOneLine)).map_distinguished _ (T.map_distinguished _
          shortExact_originSheaf.singleTriangle_distinguished)) (e' 1) (e' 0) i A)

end FurtherNotions.CautisKamnitzer

end
