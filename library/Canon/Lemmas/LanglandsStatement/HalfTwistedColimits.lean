import Canon.LanglandsStatement.Hecke.Twist
import Canon.Lemmas.DerivedGeometry.NegatedSheaves.Colimits

/-!
# Colimits of half-twisted D-modules

The loops of an involution of the points of a prestack in groupoids are involutive, so the
D-modules that it negates are closed under small colimits.  Half-twisted D-modules are an example.

## Main results

* `LanglandsStatement.isInvolutiveLoop_of_mem_automorphismLoops`
* `LanglandsStatement.isClosedUnderSmallColimits_automorphismLoops`
* `LanglandsStatement.isClosedUnderSmallColimits_halfTwisted`
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsStatement

/-- The loops of an involution of the points are involutive. -/
theorem isInvolutiveLoop_of_mem_automorphismLoops {k : Type u} [CommRing k]
    {W : ClassicalPrestack k} {ν : ∀ P : W.obj, P ⟶ P} (hν : ∀ P, ν P ≫ ν P = 𝟙 P)
    {e : (Prestack.dgPoints W.deRham : SSet.{u + 1}) _⦋1⦌} (he : e ∈ automorphismLoops ν) :
    Prestack.IsInvolutiveLoop e := by
  obtain ⟨P, a, R, h₁, h₂⟩ := he
  obtain ⟨⟨⟨⟨p, b⟩, hp⟩, S⟩, hS⟩ := e
  obtain ⟨rfl, rfl⟩ : p = ComposableArrows.mk₁ (ν P) ∧ b = (animatedAlgebras k).σ 0 a :=
    Prod.ext_iff.1 h₁
  obtain rfl : S = (DGAlgebra k).σ 0 R := h₂
  have δ₀ {X : SSet.{u + 1}} (x : X _⦋0⦌) : X.δ 0 (X.σ 0 (X.σ 0 x)) = X.σ 0 x :=
    SSet.δ_comp_σ_self_apply (0 : Fin 2) _
  have δ₁ {X : SSet.{u + 1}} (x : X _⦋0⦌) : X.δ 1 (X.σ 0 (X.σ 0 x)) = X.σ 0 x :=
    SSet.δ_comp_σ_succ_apply (0 : Fin 2) _
  have hδ {X : SSet.{u + 1}} (x : X _⦋0⦌) : X.δ 1 (X.σ 0 x) = x :=
    SSet.δ_comp_σ_succ_apply (0 : Fin 1) x
  have δ₂ {X : SSet.{u + 1}} (x : X _⦋0⦌) : X.δ 2 (X.σ 0 (X.σ 0 x)) = X.σ 0 x :=
    (SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).trans (congrArg _ (hδ x))
  -- the automorphism is constant on algebras
  have hc := Eq.trans (show _ = _ from hp)
    (SSet.σ_naturality_apply (animatedAlgebras.reducedPiZero k) 0 a)
  have ha : (animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) a =
      ComposableArrows.mk₀ (W.p.obj P) :=
    ComposableArrows.ext₀ (congrArg (fun z : ComposableArrows (CommAlgCat.{u} k) 1 => z.obj 0)
      hc.symm)
  rw [ha, nerve.σ₀_mk₀_eq] at hc
  have hP : W.p.map (ν P) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ :=
    Functor.congr_hom hc (homOfLE (Fin.zero_le (1 : Fin 2)))
  have ht : W.pointsProjection.app (op ⦋2⦌) (ComposableArrows.mk₂ (ν P) (ν P)) =
      (animatedAlgebras.reducedPiZero k).app (op ⦋2⦌)
        ((animatedAlgebras k).σ 0 ((animatedAlgebras k).σ 0 a)) := by
    rw [SSet.σ_naturality_apply, SSet.σ_naturality_apply, ha]
    exact ComposableArrows.ext₂ rfl rfl rfl hP hP
  have hR : (animatedAlgebras k).σ 0 ((animatedAlgebras k).σ 0 a) =
      (toAnimated k).app (op ⦋2⦌) ((DGAlgebra k).σ 0 ((DGAlgebra k).σ 0 R)) :=
    (congrArg ((animatedAlgebras k).σ 0) hS).trans (SSet.σ_naturality_apply (toAnimated k) 0 _).symm
  have hid {A B : W.obj} (f : A ⟶ B) : f = 𝟙 A ≫ f ≫ 𝟙 B :=
    ((Category.id_comp _).trans (Category.comp_id f)).symm
  refine ⟨⟨(⟨(ComposableArrows.mk₂ (ν P) (ν P), _), ht⟩, _), hR⟩, ?_, ?_, ?_,
    congrArg (fun z => (DGAlgebra k).σ 0 ((DGAlgebra k).σ 0 z)) (hδ R).symm⟩
  · exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
      (ComposableArrows.ext₁ rfl rfl (hid (ν P))) (δ₂ a))) (δ₂ R))
  · exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
      (ComposableArrows.ext₁ rfl rfl (hid (ν P))) (δ₀ a))) (δ₀ R))
  · exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
      (ComposableArrows.ext₁ rfl rfl ((hν P).trans (hid (𝟙 P))))
        ((δ₁ a).trans (congrArg ((animatedAlgebras k).σ 0) (hδ a).symm))))
      ((δ₁ R).trans (congrArg ((DGAlgebra k).σ 0) (hδ R).symm)))

variable {k : Type u} [Field k] [CharZero k]

/-- **The D-modules that an involution negates are closed under small colimits.** -/
theorem isClosedUnderSmallColimits_automorphismLoops {W : ClassicalPrestack k}
    {ν : ∀ P : W.obj, P ⟶ P} (hν : ∀ P, ν P ≫ ν P = 𝟙 P) :
    IsClosedUnderSmallColimits.{u} (Prestack.QCoh W.deRham : SSet.{u + 1})
      {F | ∀ e ∈ automorphismLoops ν, Prestack.IsNegatedBy W.deRham F e} :=
  Prestack.isClosedUnderSmallColimits_negatedSheaves fun _ =>
    isInvolutiveLoop_of_mem_automorphismLoops hν

/-- **Half-twisted D-modules are closed under small colimits.** -/
theorem isClosedUnderSmallColimits_halfTwisted {X : ClassicalPrestack k} (L : StackLine X) :
    IsClosedUnderSmallColimits.{u} (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1})
      {F | ∀ e ∈ negLoops L, Prestack.IsNegatedBy (squareRootGerbe L).deRham F e} :=
  isClosedUnderSmallColimits_automorphismLoops (W := squareRootGerbe L)
    (ν := (gerbeNeg L).hom.app) fun P => (gerbeNeg L).hom_inv_id_app P

end LanglandsStatement

end
