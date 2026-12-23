import Canon.HomologyTheories.Proofs.Monoidal.Monoidal
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Monoidal.DiscsCofinal
import Canon.Lemmas.InfinityCat.LocalizationRestriction

/-!
# Extensions from disks are symmetric monoidal

A map on the finite families of manifolds of a class over pointed finite sets whose section has
colimit cocones on the disks over every family, and which is symmetric monoidal on disks, is a
symmetric monoidal functor: the open disks of the target of a push index cofinal families of disks
over both of its ends, and their pushes form a transformation.

See more: Lurie, *Higher algebra*, the proof of Theorem 5.5.2.5.

## Main results

* `FurtherTheory.GluedHomology.isSymMonFunctor_of_hasSectionColimit`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat InfinityCat.OperadicNerve
open InfinityCat.Rectification FactorizationHomology
open Canon (SegalGamma)
open Canon.RelativeExtension (sliceCocone vertexValue vertexObj slice)
open FactorizationHomology.Bridge (HasSectionColimit)

open HomologyTheories FactorizationHomology

namespace FurtherTheory.GluedHomology

noncomputable section

variable {n : ℕ} {P : ManifoldClass.{u} n} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- A map on manifolds whose restriction to disks is a symmetric monoidal functor sends the
coCartesian edges of morphisms between families of disks to coCartesian edges. -/
theorem isCoCartesianEdge_app_edge {F : MfldOp P ⟶ V}
    (hF : IsSymMonFunctor ((DiskOp P).ι ≫ MfldOp.proj P) q ((DiskOp P).ι ≫ F))
    {X Y : Fam (Mfld.forget P) Mfld.continuous_comp} (f : X ⟶ Y)
    (hX : ∀ i, (X.2 i).IsDiskUnion) (hY : ∀ j, (Y.2 j).IsDiskUnion)
    (hf : IsCoCartesianEdge (MfldOp.proj P) (edge f)) :
    IsCoCartesianEdge q (F.app _ (edge f)) :=
  have hX' : IsDiskVertex P ((MfldOp P).δ 1 (edge f)) := by
    rw [δ_one_edge]
    exact hX
  have hY' : IsDiskVertex P ((MfldOp P).δ 0 (edge f)) := by
    rw [δ_zero_edge]
    exact hY
  hF.2 ⟨edge f, mem_fullSubcomplex_of_edge (SSet.Edge.mk' (edge f)) hX' hY'⟩
    (isCoCartesianEdge_fullSubcomplex_ι_comp (MfldOp.proj P) _ _ hf)

/-- An extension from disks with colimit cocones over all families is a symmetric monoidal
functor. -/
theorem isSymMonFunctor_of_hasSectionColimit (hq : IsSymmetricMonoidal q)
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → InfinityCat.IsSifted K →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q)
    (hsmall : ∀ x, ¬ IsDiskVertex P x →
      ∃ (K : SSet.{u + 1}) (i : K ⟶ (slice (IsDiskVertex P) x : SSet.{u + 1})),
        (∀ m, Small.{u} (K.obj m)) ∧ SSet.IsSifted_o K ∧ SSet.rightAnodyne i)
    (b : MfldOp P ⟶ elements q)
    (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = MfldOp.proj P)
    (hcol : ∀ x, ¬ IsDiskVertex P x → HasSectionColimit (IsDiskVertex P) b hb x)
    (hdisks : IsSymMonFunctor ((DiskOp P).ι ≫ MfldOp.proj P) q
      ((DiskOp P).ι ≫ b ≫ elementsToTotal q)) :
    IsSymMonFunctor (MfldOp.proj P) q (b ≫ elementsToTotal q) := by
  have hcol' : ∀ (x : (MfldOp P) _⦋0⦌) (c : SegalGamma)
      (h : vertexObj (MfldOp.proj P ≫ toSegalNerve) x ⟶ c),
      SSet.IsColimitCylinder (sliceCocone _ (P := IsDiskVertex P) (sectionOfMap _ hb) x h)
        (vertexValue _ (sectionOfMap _ hb) x h) := fun x c h => by
    have : SSet.Quasicategory ((FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj c) :=
      quasicategory_straightenObj hq.isCoCartesianFibration _
    by_cases hx : IsDiskVertex P x
    · exact Canon.RelativeExtension.isColimitCylinder_sliceCocone_of_prop _ hx h
    · obtain ⟨K, i, hKs, hK, hi⟩ := hsmall x hx
      exact isColimitCylinder_sliceCocone hq _ x i hi hK
        (hV K hKs (isSifted_of_isSifted_o hK)) (hcol x hx) h
  refine isSymMonFunctor_of_pushDiagrams hq
    (let ⟨S₀, _, h, hu⟩ := Mfld.exists_empty P; ⟨S₀, h, hu⟩)
    Mfld.exists_sum b hb hcol' (fun A B f hA hB hf => ?_) fun X l α Y inc hY => ?_
  · exact isCoCartesianEdge_app_edge hdisks f hA hB hf
  · obtain ⟨η, hη, hcc⟩ := exists_pushDiscsTransformation X α Y inc hY
    exact ⟨_, inferInstance, _, _, η, congrArg edge hη, fun t => hcc _,
      isCofinalDiagram_discsFamilyDiagram X _
        (isCofinal_sourceDiscs X α Y inc hY),
      isCofinalDiagram_discsFamilyDiagram _ _
        (isCofinal_targetDiscs X α Y)⟩

end

end FurtherTheory.GluedHomology
