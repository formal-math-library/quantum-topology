/-
Composites of two copies of the value of the three-holed sphere.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Gluing
import Canon.Lemmas.Bordism.FourHoles
import Canon.Lemmas.FurtherNotions.Hamiltonian.DiscDuality

/-!
# The sphere with four holes

In a field theory that respects duality two copies of the value of the three-holed sphere, composed
along a circle, give the value of the sphere with four holes.  So the composite is symmetric in the
four circles: the value of the three-holed sphere is associative as a product.

## Main results

* `FurtherNotions.Hamiltonian.isIsomorphicAlong_mk_pants`: the value of the pair of pants is that of
  the three-holed sphere.
* `HamiltonianAlgebra.IsReducedFieldTheory.pants_associative`: every composite of two copies of it
  is symmetric.
-/

noncomputable section

open TensorProduct RightComodule
open HamiltonianAlgebra (isomorphic_iff)
open scoped Manifold ContDiff

namespace FurtherNotions.Hamiltonian

section Theory

open CategoryTheory BordismB BordismB.ClosedOrientedManifold HamiltonianAlgebra
open GarsideBaxter (MooreTachikawa.prod)
open GarsideBaxter.MooreTachikawa hiding prod

variable {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]
  {Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
    HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G}

/-- The ends of two bordisms into the circle left after gluing them along it. -/
def pairedLegs (M N : ClosedOrientedManifold 1) :
    ConnectedComponents (M.sum N).carrier ⊕
      ConnectedComponents (ClosedOrientedManifold.empty 1).carrier →
      (ConnectedComponents M.carrier ⊕ ConnectedComponents circle.carrier) ⊕
        (ConnectedComponents N.carrier ⊕ ConnectedComponents circle.carrier) :=
  haveI := isEmpty_components_empty 1
  Sum.elim (Sum.map .inl .inl ∘ ConnectedComponents.equivSum M.carrier N.carrier) isEmptyElim

/-- Two bordisms into the circle, glued by the cylinder with both circles incoming, go to the
contraction of the product of their values along the two circles. -/
theorem isContraction_pairing {μ : G.functions →ₗ[ℂ] ℂ} (hμ : IsNormalizedIntegral μ)
    (hZ : IsReducedFieldTheory Z True)
    {M N : ClosedOrientedManifold 1} (f : M ⟶ circle) (g : N ⟶ circle)
    [Algebra.FiniteType ℂ (Z f).carrier] :
    IsContraction (MooreTachikawa.prod (Z f) (Z g))
      (fun _ : Unit ↦ .inl (.inr (circleComponent ())))
      (fun _ ↦ .inr (.inr (circleComponent ()))) (pairedLegs M N)
      (Z (Hom.tensor f g ≫ Hom.mk pants ≫ Hom.mk BordismB.cap)) := by
  have := isEmpty_components_empty 1
  have := hZ.isReduced f
  have := hZ.isReduced g
  let two : Unit ⊕ Unit ≃ ConnectedComponents (circle.sum circle).carrier :=
    (Equiv.sumComm Unit Unit).trans ((circleComponent.sumCongr circleComponent).trans
      (ConnectedComponents.equivSum circle.carrier circle.carrier).symm)
  let w := two.trans (Equiv.sumEmpty (ConnectedComponents (circle.sum circle).carrier)
    (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier)).symm
  have : Finite (ConnectedComponents (circle.sum circle).carrier) := .of_equiv _ two
  let V := (Z (Hom.mk pants ≫ Hom.mk BordismB.cap)).reindex w
  have hV : V.split.IsCotangent := isCotangentAlong_of_equiv hZ.isCotangentAlong_tube w
  have hT := (isReducedFieldTheory_iff.1 hZ).2 (Hom.tensor f g) (Hom.mk pants ≫ Hom.mk BordismB.cap)
  have hX := hZ.1.2.2.1 f g
  have hp := (isProduct_iff.1 hX).1
  let A := Equiv.ofBijective _ hp
  have hΦ := isomorphic_trans (prod_congr (prod_isomorphic_of_isProduct hX hp) (isomorphic_refl V))
    (prod_reindex (Z (Hom.tensor f g)) (Z (Hom.mk pants ≫ Hom.mk BordismB.cap)) A w)
  have hc := (isContraction_of_isReducedComposite hμ hT).comp_equiv two
  have hleg : Function.Injective (Sum.elim (pairedLegs M N) (Sum.elim
      (fun _ : Unit ↦ .inl (.inr (circleComponent ())))
      fun _ : Unit ↦ .inr (.inr (circleComponent ())))) := by
    have hr : Function.Injective (Sum.map Sum.inl Sum.inl :
        ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier →
          (ConnectedComponents M.carrier ⊕ ConnectedComponents circle.carrier) ⊕
            (ConnectedComponents N.carrier ⊕ ConnectedComponents circle.carrier)) :=
      Sum.inl_injective.sumMap Sum.inl_injective
    refine (((hr.comp (ConnectedComponents.equivSum M.carrier N.carrier).injective).sumElim
      (Function.injective_of_subsingleton _) fun _ c ↦ isEmptyElim c)).sumElim ?_ ?_
    · rintro (_ | _) (_ | _) h <;> simp at h ⊢
    · rintro (x | c) k
      · show Sum.map _ _ (ConnectedComponents.equivSum M.carrier N.carrier x) ≠ _
        rcases ConnectedComponents.equivSum M.carrier N.carrier x with x | x <;>
          rcases k with _ | _ <;> simp
      · exact isEmptyElim c
  obtain ⟨T, hT'⟩ := exists_isContraction (X := MooreTachikawa.prod (Z f) (Z g)) hleg
  have h := isContraction_through hμ hV (Z f) (Z g) hleg hT'
  have h' : IsContraction (MooreTachikawa.prod (MooreTachikawa.prod (Z f) (Z g)) V)
      (Sum.elim (fun _ : Unit ↦ .inl (.inr (.inr (circleComponent ()))))
        fun _ : Unit ↦ .inl (.inl (.inr (circleComponent ()))))
      (Sum.elim (fun _ : Unit ↦ .inr (.inl ())) fun _ : Unit ↦ .inr (.inr ()))
      (Sum.inl ∘ pairedLegs M N) (Z (Hom.tensor f g ≫ Hom.mk pants ≫ Hom.mk BordismB.cap)) := by
    refine IsContraction.of_isomorphic_source ((isContraction_reindex_iff (A.sumCongr w)).2 ?_) hΦ
    convert hc using 1
    · exact funext fun k ↦ by rcases k with _ | _ <;> rfl
    · exact funext fun k ↦ by rcases k with _ | _ <;> rfl
    · funext c
      rcases c with x | c
      · obtain ⟨x, rfl⟩ := (ConnectedComponents.equivSum M.carrier N.carrier).symm.surjective x
        show (A.sumCongr w)
          (.inl (Sum.map _ _ (ConnectedComponents.equivSum M.carrier N.carrier _))) = _
        rw [Equiv.apply_symm_apply]
        rcases x with x | x <;> rfl
      · exact isEmptyElim c
  exact hT'.of_isomorphic (h.isomorphic h')

/-- The ends of the pair of pants: the outgoing circle first. -/
def pantsEnds :
    Fin 3 ≃ ConnectedComponents (circle.sum circle).carrier ⊕ ConnectedComponents circle.carrier :=
  ((finSumFinEquiv (m := 1) (n := 2)).symm.trans (Equiv.sumComm _ _)).trans
    (((((finSumFinEquiv (m := 1) (n := 1)).symm.trans (finOneEquiv.sumCongr finOneEquiv)).trans
      (circleComponent.sumCongr circleComponent)).trans
        (ConnectedComponents.equivSum circle.carrier circle.carrier).symm).sumCongr
          (finOneEquiv.trans circleComponent))

/-- The value of the sphere with three incoming circles is that of the pair of pants. -/
theorem isIsomorphicAlong_mk_pants {μ : G.functions →ₗ[ℂ] ℂ} (hμ : IsNormalizedIntegral μ)
    (hZ : IsReducedFieldTheory Z True)
    {W : HamiltonianAlgebra fun _ : Fin 3 ↦ G} (hW : IsPantsValue Z W) :
    W.IsIsomorphicAlong (Z (Hom.mk pants)) pantsEnds := by
  classical
  have := hZ.isReduced (Hom.mk pants)
  let s : Unit ⊕ Unit ≃ _ := (Equiv.sumComm Unit Unit).trans cylinderEnds
  let C := (Z (𝟙 circle)).reindex s
  have hC : C.split.IsCotangent := isCotangent_reindex_sumComm (isCotangentValue_iff.1 hZ.1.1)
  have : Algebra.FiniteType ℂ (Z (𝟙 circle)).carrier := by
    obtain ⟨ε, -⟩ := isCotangent_iff.1 hC
    have := ComplexAlgebraicGroup.finiteType_cotangentFunctions G
    exact Algebra.FiniteType.equiv this ε
  have h := isContraction_pairing hμ hZ (𝟙 circle) (Hom.mk pants)
  have hrel := hZ.1.2.2.2.1 (sumAssoc circle circle circle) (preserves_sumAssoc circle circle circle)
    (Hom.tensor (𝟙 circle) (Hom.mk pants) ≫ Hom.mk pants ≫ Hom.mk BordismB.cap)
  let r := (componentsCongr (sumAssoc circle circle circle)).sumCongr
    (Equiv.refl (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier))
  have hW' : W.Isomorphic ((Z (Hom.tensor (𝟙 circle) (Hom.mk pants) ≫ Hom.mk pants ≫
      Hom.mk BordismB.cap)).reindex (threeCircles.trans r)) := by
    refine isomorphic_trans hW (isomorphic_trans (isomorphic_reindex ?_ threeCircles)
      (reindex_reindex _ _ _))
    rw [threeIncoming_eq_rightBracketing]
    exact hrel
  have h₁ := (IsContraction.of_isomorphic_source
    (isContraction_cotangent hC (Z (Hom.mk pants)) (.inr (circleComponent ())))
      (isomorphic_symm (isomorphic_trans (prod_congr (isomorphic_refl C) (reindex_refl _))
        (prod_reindex (Z (𝟙 circle)) (Z (Hom.mk pants)) s (Equiv.refl _))))).reindex pantsEnds
  have h₂ := (h.reindex (threeCircles.trans r)).of_isomorphic (isomorphic_symm hW')
  refine IsContraction.isomorphic h₂ ?_
  convert (isContraction_reindex_iff (s.sumCongr (Equiv.refl _))).1 h₁ using 1
  · rfl
  · rfl
  · let L : ConnectedComponents (circle.sum circle).carrier ⊕ ConnectedComponents circle.carrier →
        (Unit ⊕ Unit) ⊕ _ := fun b ↦ @ite _ (b = .inr (circleComponent ()))
          (Classical.propDecidable _) (.inl (.inr ())) (.inr b)
    have h0 : L (.inr (circleComponent ())) = .inl (.inr ()) := if_pos rfl
    have h1 : ∀ x, L (.inl x) = .inr (.inl x) := fun x ↦ if_neg Sum.inl_ne_inr
    funext i
    fin_cases i
    exacts [(congrArg (s.sumCongr (Equiv.refl _)) h0).symm,
      (congrArg (s.sumCongr (Equiv.refl _)) (h1 _)).symm,
      (congrArg (s.sumCongr (Equiv.refl _)) (h1 _)).symm]

/-- The ends of the sphere with four incoming circles, from left to right. -/
def fourCircles :
    Fin 4 ≃ ConnectedComponents ((circle.sum circle).sum (circle.sum circle)).carrier ⊕
      ConnectedComponents (ClosedOrientedManifold.empty 1).carrier :=
  haveI := isEmpty_components_empty 1
  let two : Fin 2 ≃ ConnectedComponents (circle.sum circle).carrier :=
    ((finSumFinEquiv (m := 1) (n := 1)).symm.trans (finOneEquiv.sumCongr finOneEquiv)).trans
      ((circleComponent.sumCongr circleComponent).trans
        (ConnectedComponents.equivSum circle.carrier circle.carrier).symm)
  ((finSumFinEquiv (m := 2) (n := 2)).symm.trans ((two.sumCongr two).trans
    (ConnectedComponents.equivSum (circle.sum circle).carrier
      (circle.sum circle).carrier).symm)).trans (Equiv.sumEmpty _ _).symm

/-- Two copies of the value of the three-holed sphere, composed along a circle, give the value of
the sphere with four incoming circles. -/
theorem isReducedComposite_fourIncoming {μ : G.functions →ₗ[ℂ] ℂ} (hμ : IsNormalizedIntegral μ)
    (hZ : IsReducedFieldTheory Z True)
    {W : HamiltonianAlgebra fun _ : Fin 3 ↦ G} [Algebra.FiniteType ℂ W.carrier]
    (hW : IsPantsValue Z W) :
    IsReducedComposite (W.reindex (finSumFinEquiv (m := 2) (n := 1))).split
      (W.reindex (finSumFinEquiv (m := 1) (n := 2))).split
      (((Z fourIncoming).reindex fourCircles).reindex
        (finSumFinEquiv (m := 2) (n := 2))).split := by
  have hP : W.Isomorphic ((Z (Hom.mk pants)).reindex pantsEnds) :=
    isIsomorphicAlong_mk_pants hμ hZ hW
  have : Algebra.FiniteType ℂ (Z (Hom.mk pants)).carrier := by
    obtain ⟨ε, -⟩ := isomorphic_iff.1 hP
    exact Algebra.FiniteType.equiv ‹Algebra.FiniteType ℂ W.carrier› ε
  have h := isContraction_pairing hμ hZ (Hom.mk pants) (Hom.mk pants)
  let u := (finSumFinEquiv (m := 2) (n := 1)).trans ((finRotate 3).trans pantsEnds)
  let w := (finSumFinEquiv (m := 1) (n := 2)).trans pantsEnds
  have hu : (W.reindex (finSumFinEquiv (m := 2) (n := 1))).Isomorphic
      ((Z (Hom.mk pants)).reindex u) :=
    isomorphic_trans (isomorphic_reindex (isomorphic_trans (hZ.1.pants_symm hW (finRotate 3))
      (isomorphic_trans (isomorphic_reindex hP _) (reindex_reindex _ _ _))) _)
      (reindex_reindex _ _ _)
  have hw : (W.reindex (finSumFinEquiv (m := 1) (n := 2))).Isomorphic
      ((Z (Hom.mk pants)).reindex w) :=
    isomorphic_trans (isomorphic_reindex hP _) (reindex_reindex _ _ _)
  have hΦ := isomorphic_trans (prod_congr hu hw) (prod_reindex _ _ u w)
  refine isReducedComposite_of_isContraction hμ (IsContraction.of_isomorphic_source
    ((isContraction_reindex_iff (u.sumCongr w)).2 ?_) hΦ)
  convert ((h.reindex fourCircles).reindex (finSumFinEquiv (m := 2) (n := 2))).comp_equiv
    (Equiv.equivPUnit (Fin 1)) using 1
  · exact funext fun k ↦ by fin_cases k; rfl
  · exact funext fun k ↦ by fin_cases k; rfl
  · exact funext fun k ↦ by rcases k with k | k <;> fin_cases k <;> rfl
  · rfl

omit [Algebra.Smooth ℂ G.functions] in
/-- The value of the sphere with four incoming circles is symmetric in them. -/
theorem isomorphic_reindex_fourIncoming {dual : Prop} (hZ : IsMonoidalAssignment Z dual)
    (σ : Equiv.Perm (Fin 4)) :
    ((Z fourIncoming).reindex fourCircles).Isomorphic
      (((Z fourIncoming).reindex fourCircles).reindex σ) := by
  refine isomorphic_reindex_of_swap (fun i ↦ ?_) σ
  fin_cases i
  · refine hZ.isomorphic_reindex_of_ofDiffeo_comp (isomorphic_refl _) _ _
      braiding_left_comp_fourIncoming _ fun i ↦ ?_
    fin_cases i <;> rfl
  · refine hZ.isomorphic_reindex_of_ofDiffeo_comp (isomorphic_refl _) _ _
      tensorμ_comp_fourIncoming _ fun i ↦ ?_
    fin_cases i <;> rfl
  · refine hZ.isomorphic_reindex_of_ofDiffeo_comp (isomorphic_refl _) _ _
      braiding_right_comp_fourIncoming _ fun i ↦ ?_
    fin_cases i <;> rfl

/-- The value of the three-holed sphere is associative: two copies of it have a composite along a
circle, and every composite of them is symmetric in the four other circles. -/
theorem _root_.HamiltonianAlgebra.IsReducedFieldTheory.pants_associative {μ : G.functions →ₗ[ℂ] ℂ}
    (hμ : IsNormalizedIntegral μ) (hZ : IsReducedFieldTheory Z True)
    {W : HamiltonianAlgebra fun _ : Fin 3 ↦ G} [Algebra.FiniteType ℂ W.carrier]
    (hW : IsPantsValue Z W) :
    (∃ Q : HamiltonianAlgebra fun _ : Fin 4 ↦ G,
      IsReducedComposite (W.reindex (finSumFinEquiv (m := 2) (n := 1))).split
        (W.reindex (finSumFinEquiv (m := 1) (n := 2))).split
        (Q.reindex (finSumFinEquiv (m := 2) (n := 2))).split) ∧
      ∀ Q : HamiltonianAlgebra fun _ : Fin 4 ↦ G,
        IsReducedComposite (W.reindex (finSumFinEquiv (m := 2) (n := 1))).split
          (W.reindex (finSumFinEquiv (m := 1) (n := 2))).split
          (Q.reindex (finSumFinEquiv (m := 2) (n := 2))).split →
        ∀ σ : Equiv.Perm (Fin 4), Q.Isomorphic (Q.reindex σ) := by
  have h := isReducedComposite_fourIncoming hμ hZ hW
  refine ⟨⟨_, h⟩, fun Q hQ σ ↦ ?_⟩
  have e : Q.Isomorphic ((Z fourIncoming).reindex fourCircles) :=
    (IsReducedComposite.isomorphic (isomorphic_refl _) (isomorphic_refl _) hQ h).of_reindex_split
  exact isomorphic_trans e (isomorphic_trans (isomorphic_reindex_fourIncoming hZ.1 σ)
    (isomorphic_reindex (isomorphic_symm e) σ))

end Theory

end FurtherNotions.Hamiltonian

end
