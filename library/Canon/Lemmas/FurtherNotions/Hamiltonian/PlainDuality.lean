/-
Field theories that send the cylinder with both circles incoming to the cotangent bundle.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.FieldTheoryLaws
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.NegatingPoint
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PrincipalTriple
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SpecialLinearIntegral
import Canon.Lemmas.FurtherNotions.Hamiltonian.DiscDuality
import Canon.Lemmas.FurtherNotions.Hamiltonian.Moments
import Canon.Lemmas.StatementNotions.CotangentPoints

/-!
# Duality without an involution

Moore and Tachikawa send the cylinder with both circles incoming to `T*G`, without an involution of
the group.  In such a theory every odd invariant function on `𝔤*` vanishes at the moments of the
value of the disc whose negatives are conjugate to moments.  For `SL₃` and the Kostant slice the
determinant does not, so that no theory whose value on the disc is that of the slice is of this kind.

## Main results

* `FurtherNotions.Hamiltonian.eq_zero_of_odd`: odd invariant functions vanish.
* `GarsideBaxter.MooreTachikawa.SlThree.exists_not_isCotangentAlong`: there is no such theory for
  `SL₃`.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup RightComodule HamiltonianAlgebra
open CategoryTheory BordismB BordismB.ClosedOrientedManifold
open FurtherTheory.GinzburgKazhdan (cotangentEval_baseFunction cotangentEval_fibreFunction)
open GarsideBaxter.MooreTachikawa (isProduct_iff isCotangent_iff)

namespace FurtherNotions.Hamiltonian

variable {G : ComplexAlgebraicGroup} {α : Type} {X : HamiltonianAlgebra fun _ : α ↦ G}

/-- The moments of a point of a cotangent bundle are opposite up to the adjoint action. -/
theorem exists_adjoint_of_isCotangentAlong {u : Unit ⊕ Unit ≃ α} (hX : X.IsCotangentAlong u)
    (χ : X.carrier →ₐ[ℂ] ℂ) : ∃ g : G.Point, ∀ ξ, χ ((X.action (u (.inr ()))).comoment ξ) =
      -χ ((X.action (u (.inl ()))).comoment (PointDerivation.adjoint g ξ)) := by
  obtain ⟨e, he⟩ := hX
  let ε : G.CotangentFunctions →ₐ[ℂ] ℂ := χ.comp e.toAlgHom
  let g : G.Point := ε.comp Algebra.TensorProduct.includeLeft
  let ν : Module.Dual ℂ G.LieAlg :=
    { toFun := fun η ↦ ε (fibreFunction η)
      map_add' := fun η η' ↦ by simp [fibreFunction, tmul_add]
      map_smul' := fun r η ↦ by simp [fibreFunction] }
  have hε : ε = cotangentEval g ν := cotangentFunctions_algHom_ext (fun f ↦ by
    rw [cotangentEval_baseFunction]; rfl) fun η ↦ by rw [cotangentEval_fibreFunction]; rfl
  have h : ∀ x, χ x = cotangentEval g ν (e.symm x) := fun x ↦ by
    rw [← hε]
    exact congrArg χ (e.apply_symm_apply x).symm
  refine ⟨g, fun ξ ↦ ?_⟩
  rw [h, h]
  refine (StatementNotions.cotangentEval_comoment_right he g ν ξ).trans (congrArg Neg.neg ?_)
  refine Eq.trans ?_ (StatementNotions.cotangentEval_comoment_left he g ν _).symm
  rw [adjoint_pointInv_adjoint]

/-- A cotangent bundle has a point with any moment and its negative, moved by any point of the
group. -/
theorem exists_point_of_isCotangentAlong {u : Unit ⊕ Unit ≃ α} (hX : X.IsCotangentAlong u)
    (ν : Module.Dual ℂ G.LieAlg) (g : G.Point) : ∃ χ : X.carrier →ₐ[ℂ] ℂ,
      (∀ ξ, χ ((X.action (u (.inl ()))).comoment ξ) = ν ξ) ∧
        ∀ ξ, χ ((X.action (u (.inr ()))).comoment ξ) = -ν (PointDerivation.adjoint g ξ) := by
  obtain ⟨e, he⟩ := hX
  refine ⟨(cotangentEval g (ν ∘ₗ PointDerivation.adjoint g)).comp e.symm.toAlgHom, fun ξ ↦ ?_,
    fun ξ ↦ StatementNotions.cotangentEval_comoment_right he g _ ξ⟩
  refine (StatementNotions.cotangentEval_comoment_left he g _ ξ).trans (congrArg ν ?_)
  have h := adjoint_pointInv_adjoint (pointInv g) ξ
  rwa [show pointInv (pointInv g) = g from
    congrArg WithConv.ofConv (inv_inv (WithConv.toConv g))] at h

/-- Isomorphic algebras have points with the same moments. -/
theorem exists_point_of_isomorphic {σ : Type} {H : σ → ComplexAlgebraicGroup}
    {V W : HamiltonianAlgebra H} (h : V.Isomorphic W) (χ : V.carrier →ₐ[ℂ] ℂ) :
    ∃ χ' : W.carrier →ₐ[ℂ] ℂ,
      ∀ s ξ, χ' ((W.action s).comoment ξ) = χ ((V.action s).comoment ξ) := by
  obtain ⟨e, -, -, he⟩ := isomorphic_iff.1 h
  exact ⟨χ.comp e.symm.toAlgHom, fun s ξ ↦ congrArg χ ((e.symm_apply_eq).2 (he s ξ).symm)⟩

/-- Every component of two circles is one of the two circles. -/
theorem forall_components_two {P : ConnectedComponents (circle.sum circle).carrier → Prop}
    (hl : P (componentsInl circle circle (circleComponent ())))
    (hr : P (componentsInr circle circle (circleComponent ()))) (k) : P k := by
  obtain ⟨k | k, rfl⟩ :=
    (ConnectedComponents.equivSum circle.carrier circle.carrier).symm.surjective k
  · obtain ⟨⟨⟩, rfl⟩ := circleComponent.surjective k
    exact hl
  · obtain ⟨⟨⟩, rfl⟩ := circleComponent.surjective k
    exact hr

section Theory

variable {Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
    HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G}
  (hZ : IsFieldTheory Z False ∨ IsReducedFieldTheory Z False)
include hZ

/-- Gluing goes to a composite. -/
theorem isComposite_or_isReducedComposite {M N P : ClosedOrientedManifold 1} (f : M ⟶ N)
    (g : N ⟶ P) : IsComposite (Z f).split (Z g).split (Z (f ≫ g)).split ∨
      IsReducedComposite (Z f).split (Z g).split (Z (f ≫ g)).split :=
  hZ.imp (fun h ↦ (isFieldTheory_iff.1 h).2 f g) fun h ↦ (isReducedFieldTheory_iff.1 h).2 f g

/-- A point of a surface with two incoming circles and a point of the disc with opposite moments at
the second circle give a point of the surface with the disc glued in. -/
theorem exists_point_glue_disc {P : ClosedOrientedManifold 1} (f : circle.sum circle ⟶ P)
    (r : (Z f).carrier →ₐ[ℂ] ℂ) (d : (Z (Hom.mk disc)).carrier →ₐ[ℂ] ℂ)
    (h : ∀ ξ, d (((Z (Hom.mk disc)).action (.inr (circleComponent ()))).comoment ξ) +
      r (((Z f).action (.inl (componentsInr circle circle (circleComponent ())))).comoment ξ) = 0) :
    ∃ χ : (Z (Hom.tensor (𝟙 circle) (Hom.mk disc) ≫ f)).carrier →ₐ[ℂ] ℂ,
      (∀ ξ, χ (((Z (Hom.tensor (𝟙 circle) (Hom.mk disc) ≫ f)).action (.inl (componentsInl circle
        (ClosedOrientedManifold.empty 1) (circleComponent ())))).comoment ξ) =
          r (((Z f).action (.inl (componentsInl circle circle (circleComponent ())))).comoment ξ)) ∧
      ∀ m ξ, χ (((Z (Hom.tensor (𝟙 circle) (Hom.mk disc) ≫ f)).action (.inr m)).comoment ξ) =
        r (((Z f).action (.inr m)).comoment ξ) := by
  have hm : IsMonoidalAssignment Z False := hZ.elim And.left And.left
  obtain ⟨x, hx, hx'⟩ := exists_point_of_isCotangentAlong (X := Z (𝟙 circle))
    (isCotangentValue_iff.1 hm.1)
    (r.toLinearMap ∘ₗ ((Z f).action
        (.inl (componentsInl circle circle (circleComponent ())))).comoment) unitPoint
  obtain ⟨-, e, -, -, -, hl, hr⟩ := isProduct_iff.1 (hm.2.2.1 (𝟙 circle) (Hom.mk disc))
  let w : (Z (Hom.tensor (𝟙 circle) (Hom.mk disc))).carrier →ₐ[ℂ] ℂ :=
    (Algebra.TensorProduct.lift x d fun _ _ ↦ Commute.all _ _).comp e.symm.toAlgHom
  have hwl : ∀ i ξ, w (((Z (Hom.tensor (𝟙 circle) (Hom.mk disc))).action
      (Sum.map (componentsInl circle (ClosedOrientedManifold.empty 1))
        (componentsInl circle circle) i)).comoment ξ) =
        x (((Z (𝟙 circle)).action i).comoment ξ) := fun i ξ ↦ by
    rw [← hl]
    simp [w]
  have hwr : ∀ i ξ, w (((Z (Hom.tensor (𝟙 circle) (Hom.mk disc))).action
      (Sum.map (componentsInr circle (ClosedOrientedManifold.empty 1))
        (componentsInr circle circle) i)).comoment ξ) =
        d (((Z (Hom.mk disc)).action i).comoment ξ) := fun i ξ ↦ by
    rw [← hr]
    simp [w]
  obtain ⟨χ, hχ, hχ'⟩ := exists_point_of_isComposite (isComposite_or_isReducedComposite hZ
    (Hom.tensor (𝟙 circle) (Hom.mk disc)) f) w r (forall_components_two
      (fun ξ ↦ (congrArg (· + _) ((hwl (.inr (circleComponent ())) ξ).trans
        ((hx' ξ).trans (congrArg Neg.neg (congrArg _ (PointDerivation.adjoint_one ξ)))))).trans
          (neg_add_cancel _))
      fun ξ ↦ (congrArg (· + _) (hwr (.inr (circleComponent ())) ξ)).trans (h ξ))
  exact ⟨χ, fun ξ ↦ (hχ _ _).trans ((hwl (.inl (circleComponent ())) _).trans (hx _)), hχ'⟩

/-- A point of a surface with the disc glued to its second incoming circle comes from points of the
surface and of the disc with opposite moments there. -/
theorem exists_point_of_glue_disc [Algebra.Smooth ℂ G.functions] {μ : G.functions →ₗ[ℂ] ℂ}
    (hμ : IsNormalizedIntegral μ)
    (hfin : ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), Algebra.FiniteType ℂ (Z f).carrier)
    {P : ClosedOrientedManifold 1} (f : circle.sum circle ⟶ P)
    (χ : (Z (Hom.tensor (𝟙 circle) (Hom.mk disc) ≫ f)).carrier →ₐ[ℂ] ℂ) :
    ∃ (r : (Z f).carrier →ₐ[ℂ] ℂ) (d : (Z (Hom.mk disc)).carrier →ₐ[ℂ] ℂ) (g : G.Point),
      (∀ ξ, d (((Z (Hom.mk disc)).action (.inr (circleComponent ()))).comoment ξ) +
        r (((Z f).action (.inl (componentsInr circle circle (circleComponent ())))).comoment ξ) =
          0) ∧
      (∀ ξ, r (((Z f).action
        (.inl (componentsInl circle circle (circleComponent ())))).comoment ξ) =
          χ (((Z (Hom.tensor (𝟙 circle) (Hom.mk disc) ≫ f)).action (.inl (componentsInl circle
            (ClosedOrientedManifold.empty 1) (circleComponent ())))).comoment
              (PointDerivation.adjoint g ξ))) ∧
      ∀ m ξ, χ (((Z (Hom.tensor (𝟙 circle) (Hom.mk disc) ≫ f)).action (.inr m)).comoment ξ) =
        r (((Z f).action (.inr m)).comoment ξ) := by
  have hm : IsMonoidalAssignment Z False := hZ.elim And.left And.left
  have : Finite (ConnectedComponents (circle.sum circle).carrier) :=
    .of_surjective (Sum.elim (fun _ : Unit ↦ componentsInl circle circle (circleComponent ()))
      fun _ : Unit ↦ componentsInr circle circle (circleComponent ()))
      (forall_components_two ⟨.inl (), rfl⟩ ⟨.inr (), rfl⟩)
  have : Algebra.FiniteType ℂ (Z (Hom.tensor (𝟙 circle) (Hom.mk disc))).split.carrier := hfin _
  have : Algebra.FiniteType ℂ (Z f).split.carrier := hfin f
  obtain ⟨w, r, hwr, hl, hr⟩ := exists_point_pair_of_isComposite (μ := fun _ ↦ μ) (fun _ ↦ hμ)
    (isComposite_or_isReducedComposite hZ (Hom.tensor (𝟙 circle) (Hom.mk disc)) f) χ
  obtain ⟨-, e, -, -, -, hel, her⟩ := isProduct_iff.1 (hm.2.2.1 (𝟙 circle) (Hom.mk disc))
  let x : (Z (𝟙 circle)).carrier →ₐ[ℂ] ℂ :=
    (w.comp e.toAlgHom).comp Algebra.TensorProduct.includeLeft
  let d : (Z (Hom.mk disc)).carrier →ₐ[ℂ] ℂ :=
    (w.comp e.toAlgHom).comp Algebra.TensorProduct.includeRight
  obtain ⟨g, hg⟩ := exists_adjoint_of_isCotangentAlong (X := Z (𝟙 circle))
    (isCotangentValue_iff.1 hm.1) x
  have hwx : ∀ i ξ, w (((Z (Hom.tensor (𝟙 circle) (Hom.mk disc))).action
      (Sum.map (componentsInl circle (ClosedOrientedManifold.empty 1))
        (componentsInl circle circle) i)).comoment ξ) =
        x (((Z (𝟙 circle)).action i).comoment ξ) := fun i ξ ↦ congrArg w (hel i ξ).symm
  have hwd : ∀ i ξ, w (((Z (Hom.tensor (𝟙 circle) (Hom.mk disc))).action
      (Sum.map (componentsInr circle (ClosedOrientedManifold.empty 1))
        (componentsInr circle circle) i)).comoment ξ) =
        d (((Z (Hom.mk disc)).action i).comoment ξ) := fun i ξ ↦ congrArg w (her i ξ).symm
  refine ⟨r, d, g, fun ξ ↦ ?_, fun ξ ↦ ?_, hr⟩
  · exact (congrArg (· + _) (hwd (.inr (circleComponent ())) ξ).symm).trans
      (hwr (componentsInr circle circle (circleComponent ())) ξ)
  · refine (eq_neg_of_add_eq_zero_right
      (hwr (componentsInl circle circle (circleComponent ())) ξ)).trans ?_
    refine (congrArg Neg.neg ((hwx (.inr (circleComponent ())) ξ).trans (hg ξ))).trans
      ((neg_neg _).trans ?_)
    exact (hwx (.inl (circleComponent ())) _).symm.trans (hl _ _).symm

/-- With the disc glued to one of its incoming circles the pair of pants is a cotangent bundle. -/
theorem exists_adjoint_of_glue_disc
    (χ : (Z (Hom.tensor (𝟙 circle) (Hom.mk disc) ≫ Hom.mk pants)).carrier →ₐ[ℂ] ℂ) :
    ∃ g : G.Point, ∀ ξ,
      χ (((Z (Hom.tensor (𝟙 circle) (Hom.mk disc) ≫ Hom.mk pants)).action
        (.inr (circleComponent ()))).comoment ξ) =
      -χ (((Z (Hom.tensor (𝟙 circle) (Hom.mk disc) ≫ Hom.mk pants)).action (.inl (componentsInl
        circle (ClosedOrientedManifold.empty 1) (circleComponent ())))).comoment
          (PointDerivation.adjoint g ξ)) := by
  have hm : IsMonoidalAssignment Z False := hZ.elim And.left And.left
  have hiso := hm.2.2.2.1 (sumEmpty circle) (preserves_sumEmpty circle) (𝟙 circle)
  rw [← show Hom.tensor (𝟙 circle) (Hom.mk disc) ≫ Hom.mk pants =
      Hom.ofDiffeo (sumEmpty circle) (preserves_sumEmpty circle) ≫ 𝟙 circle from
    whiskerLeft_mk_disc_comp_mk_pants.trans (Category.comp_id _).symm] at hiso
  obtain ⟨χ', h'⟩ := exists_point_of_isomorphic hiso χ
  obtain ⟨g, hg⟩ := exists_adjoint_of_isCotangentAlong (X := Z (𝟙 circle))
    (isCotangentValue_iff.1 hm.1) χ'
  exact ⟨g, fun ξ ↦ (h' (.inr (circleComponent ())) ξ).symm.trans ((hg ξ).trans (congrArg Neg.neg
    (h' (.inl (componentsInl circle (ClosedOrientedManifold.empty 1) (circleComponent ()))) _)))⟩

variable [Algebra.Smooth ℂ G.functions] {μ : G.functions →ₗ[ℂ] ℂ} (hμ : IsNormalizedIntegral μ)
  (hfin : ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), Algebra.FiniteType ℂ (Z f).carrier)
  {v} (hv : (Z (Hom.mk pants ≫ Hom.mk BordismB.cap)).IsCotangentAlong v)
include hμ hfin hv

/-- If the cylinder with both circles incoming goes to `T*G`, the moments of the value of the disc
with its circle incoming are moments of the value with its circle outgoing. -/
theorem exists_disc_point (c : (Z (Hom.mk BordismB.cap)).carrier →ₐ[ℂ] ℂ) (k : G.Point) :
    ∃ d : (Z (Hom.mk disc)).carrier →ₐ[ℂ] ℂ, ∀ ξ,
      d (((Z (Hom.mk disc)).action (.inr (circleComponent ()))).comoment ξ) =
        c (((Z (Hom.mk BordismB.cap)).action (.inl (circleComponent ()))).comoment
          (PointDerivation.adjoint k ξ)) := by
  have hm : IsMonoidalAssignment Z False := hZ.elim And.left And.left
  have heq : Hom.comp (Hom.tensor (𝟙 circle) (Hom.mk disc))
      (Hom.comp (Hom.mk pants) (Hom.mk BordismB.cap)) =
        Hom.comp (Hom.ofDiffeo (sumEmpty circle) (preserves_sumEmpty circle))
          (Hom.mk BordismB.cap) :=
    (Hom.comp_assoc _ _ _).symm.trans (congrArg₂ Hom.comp whiskerLeft_mk_disc_comp_mk_pants rfl)
  have hiso := Eq.mpr (congrArg (fun f ↦ (Z f).Isomorphic
    ((Z (Hom.mk BordismB.cap)).reindex ((componentsCongr (sumEmpty circle)).sumCongr
      (Equiv.refl (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier))))) heq)
    (hm.2.2.2.1 (sumEmpty circle) (preserves_sumEmpty circle) (Hom.mk BordismB.cap))
  obtain ⟨χ, hχ⟩ := exists_point_of_isomorphic (GarsideBaxter.MooreTachikawa.isomorphic_symm hiso) c
  obtain ⟨r, d, g, hd, hr, -⟩ := exists_point_of_glue_disc hZ hμ hfin _ χ
  have := isEmpty_components_empty 1
  let w : Unit ⊕ Unit ≃ ConnectedComponents (circle.sum circle).carrier ⊕
      ConnectedComponents (ClosedOrientedManifold.empty 1).carrier :=
    ((circleComponent.sumCongr circleComponent).trans
      (ConnectedComponents.equivSum circle.carrier circle.carrier).symm).trans
        (Equiv.sumEmpty _ _).symm
  obtain ⟨h, hh⟩ := exists_adjoint_of_isCotangentAlong (isCotangentAlong_of_equiv hv w) r
  have hdc : ∀ ξ, d (((Z (Hom.mk disc)).action (.inr (circleComponent ()))).comoment ξ) =
      c (((Z (Hom.mk BordismB.cap)).action (.inl (circleComponent ()))).comoment
        (PointDerivation.adjoint g (PointDerivation.adjoint h ξ))) := fun ξ ↦ by
    refine (eq_neg_of_add_eq_zero_left (hd ξ)).trans ((congrArg Neg.neg (hh ξ)).trans
      ((neg_neg _).trans ((hr _).trans (hχ _ _))))
  let m : G.Point := ((WithConv.toConv g * WithConv.toConv h)⁻¹ * WithConv.toConv k).ofConv
  refine ⟨d.comp (((Z (Hom.mk disc)).action (.inr (circleComponent ()))).act m), fun ξ ↦ ?_⟩
  rw [AlgHom.comp_apply, HamiltonianAction.act_comoment_adjoint, hdc,
    PointDerivation.adjoint_adjoint, PointDerivation.adjoint_adjoint]
  rw [WithConv.toConv_ofConv, WithConv.toConv_ofConv, mul_inv_cancel_left, WithConv.ofConv_toConv]

/-- If the cylinder with both circles incoming goes to `T*G`, an odd function on `𝔤*` that is
invariant under `G` vanishes at every moment of the value of the disc whose negative is conjugate to
a moment. -/
theorem eq_zero_of_odd (F : Module.Dual ℂ G.LieAlg → ℂ) (hodd : ∀ ν, F (-ν) = -F ν)
    (hinv : ∀ (g : G.Point) ν, F (ν ∘ₗ PointDerivation.adjoint g) = F ν)
    {U : HamiltonianAlgebra fun _ : Unit ↦ G} (hU : IsCapValue Z U) (p q : U.carrier →ₐ[ℂ] ℂ)
    (g : G.Point) (hpq : ∀ ξ, q ((U.action ()).comoment ξ) =
      -p ((U.action ()).comoment (PointDerivation.adjoint g ξ))) :
    F (q.toLinearMap ∘ₗ (U.action ()).comoment) = 0 := by
  have hm : IsMonoidalAssignment Z False := hZ.elim And.left And.left
  obtain ⟨p', hp'⟩ := exists_point_of_isomorphic (hU : U.Isomorphic _) p
  obtain ⟨q', hq'⟩ := exists_point_of_isomorphic (hU : U.Isomorphic _) q
  -- a point of the pair of pants
  obtain ⟨x, hx, hx'⟩ := exists_point_of_isCotangentAlong (X := Z (𝟙 circle))
    (isCotangentValue_iff.1 hm.1)
    (-(p.toLinearMap ∘ₗ (U.action ()).comoment)) g
  have hiso := hm.2.2.2.1 (sumEmpty circle) (preserves_sumEmpty circle) (𝟙 circle)
  rw [← show Hom.tensor (𝟙 circle) (Hom.mk disc) ≫ Hom.mk pants =
      Hom.ofDiffeo (sumEmpty circle) (preserves_sumEmpty circle) ≫ 𝟙 circle from
    whiskerLeft_mk_disc_comp_mk_pants.trans (Category.comp_id _).symm] at hiso
  obtain ⟨χ, hχ⟩ := exists_point_of_isomorphic (GarsideBaxter.MooreTachikawa.isomorphic_symm hiso) x
  obtain ⟨r, d, k, hd, hr, hr'⟩ := exists_point_of_glue_disc hZ hμ hfin _ χ
  let a := r.toLinearMap ∘ₗ ((Z (Hom.mk pants)).action
    (.inl (componentsInl circle circle (circleComponent ())))).comoment
  let b := r.toLinearMap ∘ₗ ((Z (Hom.mk pants)).action
    (.inl (componentsInr circle circle (circleComponent ())))).comoment
  let c := r.toLinearMap ∘ₗ ((Z (Hom.mk pants)).action (.inr (circleComponent ()))).comoment
  have ha : ∀ ξ, a ξ = -p ((U.action ()).comoment (PointDerivation.adjoint k ξ)) := fun ξ ↦
    (hr ξ).trans ((hχ _ _).trans (hx _))
  have hc : c = -(q.toLinearMap ∘ₗ (U.action ()).comoment) := LinearMap.ext fun ξ ↦
    (hr' _ _).symm.trans ((hχ _ _).trans ((hx' ξ).trans (congrArg Neg.neg (hpq ξ).symm)))
  have odd : ∀ {s t : Module.Dual ℂ G.LieAlg} {h : G.Point},
      (∀ ξ, t ξ = -s (PointDerivation.adjoint h ξ)) → F t = -F s := fun {s t h} ht ↦ by
    rw [show t = -(s ∘ₗ PointDerivation.adjoint h) from LinearMap.ext ht, hodd, hinv]
  -- the disc glued to the second circle
  have h₁ : F c = -F a := by
    obtain ⟨χ₁, hl, hr⟩ := exists_point_glue_disc hZ (Hom.mk pants) r d hd
    obtain ⟨g₁, hg₁⟩ := exists_adjoint_of_glue_disc hZ χ₁
    exact odd fun ξ ↦ (hr _ ξ).symm.trans ((hg₁ ξ).trans (congrArg Neg.neg (hl _)))
  -- the disc glued to the first circle
  have h₂ : F c = -F b := by
    have hswap := hm.2.2.2.1 (sumComm circle circle) (preserves_sumComm circle circle) (Hom.mk pants)
    rw [show (Hom.ofDiffeo (sumComm circle circle) (preserves_sumComm circle circle) ≫
      Hom.mk pants : circle.sum circle ⟶ circle) = Hom.mk pants from
        braiding_hom_comp_mk_pants] at hswap
    obtain ⟨r₂, hr₂⟩ :=
      exists_point_of_isomorphic (GarsideBaxter.MooreTachikawa.isomorphic_symm hswap) r
    obtain ⟨d₂, hd₂⟩ := exists_disc_point hZ hμ hfin hv p' k
    obtain ⟨χ₂, hl, hr⟩ := exists_point_glue_disc hZ (Hom.mk pants) r₂ d₂ fun ξ ↦
      (congrArg₂ (· + ·) ((hd₂ ξ).trans (hp' () _))
        ((hr₂ (.inl (componentsInr circle circle (circleComponent ()))) ξ).trans (ha ξ))).trans
          (add_neg_cancel _)
    obtain ⟨g₂, hg₂⟩ := exists_adjoint_of_glue_disc hZ χ₂
    exact odd fun ξ ↦ (hr₂ (.inr (circleComponent ())) ξ).symm.trans ((hr _ ξ).symm.trans
      ((hg₂ ξ).trans (congrArg Neg.neg ((hl _).trans
        (hr₂ (.inl (componentsInl circle circle (circleComponent ()))) _)))))
  -- the disc glued to the third circle
  have h₃ : F b = -F a := by
    obtain ⟨χ₃, hl, -⟩ := exists_point_of_isComposite (isComposite_or_isReducedComposite hZ
      (Hom.mk pants) (Hom.mk BordismB.cap)) r q' (circleComponent.surjective.forall.2 fun _ ξ ↦
        (congrArg₂ (· + ·) (LinearMap.congr_fun hc ξ) (hq' () ξ)).trans (neg_add_cancel _))
    have := isEmpty_components_empty 1
    let w : Unit ⊕ Unit ≃ ConnectedComponents (circle.sum circle).carrier ⊕
        ConnectedComponents (ClosedOrientedManifold.empty 1).carrier :=
      ((circleComponent.sumCongr circleComponent).trans
        (ConnectedComponents.equivSum circle.carrier circle.carrier).symm).trans
          (Equiv.sumEmpty _ _).symm
    obtain ⟨g₃, hg₃⟩ := exists_adjoint_of_isCotangentAlong (isCotangentAlong_of_equiv hv w) χ₃
    exact odd fun ξ ↦ (hl _ ξ).symm.trans ((hg₃ ξ).trans (congrArg Neg.neg (hl _ _)))
  rw [← neg_neg (q.toLinearMap ∘ₗ (U.action ()).comoment), ← hc, hodd]
  linear_combination (-1 / 2 : ℂ) * h₁ - (1 / 2 : ℂ) * h₂ + (1 / 2 : ℂ) * h₃

end Theory

end FurtherNotions.Hamiltonian

namespace GarsideBaxter.MooreTachikawa.SlThree

open FurtherNotions.Hamiltonian

/-- The Jordan block of `𝔰𝔩₃` is in a principal triple such that no field theory of finite type
sends the disc to `SL₃` times the Kostant slice and the cylinder with both circles incoming to
`T*G`. -/
theorem exists_not_isCotangentAlong [LieAlgebra.IsSemisimple ℂ (specialLinear 3).LieAlg] :
    ∃ (e h f : (specialLinear 3).LieAlg) (hehf : IsPrincipalSl2Triple e h f),
      ∀ Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
        fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ specialLinear 3,
      IsFieldTheory Z False ∨ IsReducedFieldTheory Z False →
      (∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), Algebra.FiniteType ℂ (Z f).carrier) →
      (∃ S, IsSliceBundle (kostantSlice hehf) S ∧ IsCapValue Z S) →
      ¬ ∃ v, (Z (Hom.mk pants ≫ Hom.mk BordismB.cap)).IsCotangentAlong v := by
  obtain ⟨e, h, f, hehf, hK⟩ := exists_principalTriple_slice
  refine ⟨e, h, f, hehf, fun Z hZ hfin ⟨S, hS, hcap⟩ ⟨v, hv⟩ ↦ ?_⟩
  have : Algebra.Smooth ℂ (specialLinear 3).functions := SpecialLinearFunctions.smooth
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral_specialLinearGroup 3
  obtain ⟨p, hp⟩ := exists_sliceBundle_point hS (hK (-1))
  obtain ⟨q, hq⟩ := exists_sliceBundle_point hS (hK 1)
  obtain ⟨g, hg⟩ := exists_negating_point
  have key := eq_zero_of_odd hZ hμ hfin hv cubicMoment cubicMoment_neg
    (fun g ν ↦ cubicMoment_comp_adjoint ν g) hcap p q (pointInv g) fun ξ ↦ by
      have h1 := LinearMap.congr_fun (hg (-1)) ξ
      rw [neg_neg] at h1
      exact (LinearMap.congr_fun hq ξ).trans ((neg_eq_iff_eq_neg.2 h1).symm.trans
        (congrArg Neg.neg (LinearMap.congr_fun hp _).symm))
  rw [hq, cubicMoment_traceDual (trace_jordanSliceMatrix 1), det_jordanSliceMatrix] at key
  norm_num at key

end GarsideBaxter.MooreTachikawa.SlThree
