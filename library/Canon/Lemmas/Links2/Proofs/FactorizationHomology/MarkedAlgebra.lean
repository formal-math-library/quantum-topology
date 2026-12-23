import Canon.Bridge.Proofs.FactorizationHomology.Existence.Marked
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence

/-!
# The algebra of marked discs of a braided module category

The proofs construct marked factorization homology from the braided square-zero extension of a
balanced braided category by a balanced braided module category. This extension gives coherent data
on the unions of marked and unmarked discs. They are the module at a marked point that the official
predicate describes.

## Main results

* `Published2.Links.FactorizationHomology.exists_isMarkedPointModuleOf_markedAlgebra`
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
open Canon
open FactorizationHomology FactorizationHomology.Bridge PrTensor PrTensor.PrOp.Fam
open MarkedPointSurface Mkd2Op

noncomputable section

namespace Published2.Links.FactorizationHomology

/-- **The modules at a marked point agree.** Let `(M, E, φ)` be a balanced braided module category
over the balanced braided category `(A, θ)`. The map on marked discs that the proofs take from the
braided square-zero extension of `A` by `M` is naturally equivalent, over the operators, to a map
that gives the marked plane the braided module category `(M, E)`. -/
theorem exists_isMarkedPointModuleOf_markedAlgebra {k : Type w} [Field k] (A : Pr.{w, w, w+1} k)
    [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
    {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : TensorCat.IsTwist θ)
    (M : Pr.{w, w, w+1} k) [MonoidalRightAction A.carrier M.carrier]
    [Pr.IsRightModuleCategory k A M]
    (E : TensorCat.BraidedModuleCategory A.carrier M.carrier) (φ : 𝟭 M.carrier ≅ 𝟭 M.carrier)
    (hφ : E.IsBalancedBy θ φ) :
    letI := SquareZero.braided E
    letI := HalfPlane.balancedOfTwist _ (SquareZero.isTwist_twist E θ φ hθ hφ)
    ∀ {σ : DiscCocone k (SquareZero A M) (SquareZero A M) HalfPlane.orientation}
      {ψ : σ.oneDisc HalfPlane.whole ≅ 𝟭 (SquareZero A M)} (V : HalfPlane.ValComparison σ ψ),
      ∃ H : (Disk2MkdOp.{w + 1}).toSSet ⟶ PrOp.{w} k,
        AreNaturallyEquivalentOver (PrOp.proj k)
          ((markedAlgebra V).toDisk2MkdMap fun _ h => h) H ∧ IsMarkedPointModuleOf H A M E := by
  let := SquareZero.braided E
  let := HalfPlane.balancedOfTwist _ (SquareZero.isTwist_twist E θ φ hθ hφ)
  intro σ ψ V
  have hA := isCocontinuousMultilinear_prTensor (k := k) A
  have hM := isCocontinuousMultilinear_prAction (k := k) A M
  have hV := hasMarkedProjections_markedAlgebra V
  obtain ⟨Std₀, h₀, hends, hc, hdisk⟩ := exists_unmarkedPrescription V hA
    (isCocontinuousMultilinear_prTensor (k := k) (SquareZero.pr A M)) hθ (fun _ _ => rfl)
    fun _ => rfl
  obtain ⟨Std, hStd, hsub, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
    (markedPlanes (isStable_planesPseudo V)).exists_isConsistent_standard hV h₀
      (fun q hq n c hcol => ne_piecesVertex_of_marks_eq_empty (hends q hq).1 c hcol)
      (h := dotMaps_ne) (attachCell hM V) (mulBesideCell hA V)
      (dotBesideCell hM V (HalfPlane.dotRead (A := SquareZero.pr A M) σ ψ)) (emptyBesideCell V)
      (memberCell V) (forgetFirstCell V)
      ((markedPlanes (isStable_planesPseudo V)).comp (markedHom keepsMarks_mulBeside) _
        (markedHom keepsMarks_mulBeside ≫ _) rfl ≫ hcomp (mulBesideCell hA V) (memberCell V))
  have p := fun {a b : (Mkd2Op.{w + 1}).1 _⦋0⦌} {e : SSet.Edge a b}
    {q : (FamPseudoOn.markedMap hV).Replacement e} hq =>
      CellMap.prescribed_eq hStd (a := a) (b := b) (e := e) (r := q) hq
  obtain ⟨tensor, left, assoc, unit₂, unit, hlifts, hact⟩ := exists_action_simplices hA hM hV hStd
    (p h₁) (p h₂) (p h₃) (p h₄) (attach_assoc_pieces hA hM V) (attach_unit_pieces hM V)
  obtain ⟨γ, hγ, x, hx⟩ := exists_centreLoop_lift.{w + 1}
  obtain ⟨q, hq, ex⟩ := exists_partHomotopy_of_lift
    (A := coveringClass.{w + 1}.pieces markedPiece pairColour)
    (C := coveringClass.{w + 1}.pieces markedPiece oneColour)
    isFirstMarked_pairColour isFirstMarked_oneColour forgetFam_obj_pairColour rfl
    forgetFam_attach forgetFam_attach hx
  have hloop : ((FamPseudoOn.markedMap hV).gauged hStd).toHom.app _ x =
      PrOp.homotopy (monodromyCell A M hM E) := by
    rw [ex]
    exact ((markedPlanes (isStable_planesPseudo V)).gauged_app_partHomotopy hV hStd rfl rfl q
      (p h₁) (p h₁)).trans (loopCell_eq_monodromy hM V E (SquareZero.braiding_snd_inv E) q
        fun t => (hq t).trans (heq_of_eq (hγ t)))
  have hFH := CellMap.isMarkedSurfaceFactorizationHomology_gauged (FamPseudoOn.markedMap hV) hStd
    ((congrArg (IsMarkedSurfaceFactorizationHomology.{w + 1, w} (PrOp.proj k))
      (CellMap.toHom_ofHom ((FamPseudoOn.markedExtension hV).toMkd2Map fun _ => trivial))).mpr
      (FamPseudoOn.isMarkedSurfaceFactorizationHomology_markedExtension hV
        (markedPlanes (isStable_planesPseudo V)).toMarkedPseudo_isMarkedFusing))
  refine ⟨(Disk2MkdOp.{w + 1}).ι ≫ ((FamPseudoOn.markedMap hV).gauged hStd).toHom, ?_,
    ⟨⟨tensor, hlifts.1.mem_disk2MkdOp⟩, ⟨left, hlifts.2.1.mem_disk2MkdOp⟩,
      ⟨assoc, hlifts.2.2.1.mem_disk2MkdOp⟩, ⟨unit₂, hlifts.2.2.2.1.mem_disk2MkdOp⟩,
      ⟨unit, hlifts.2.2.2.2.mem_disk2MkdOp⟩, ⟨x, hx.mem_disk2MkdOp⟩,
      ⟨hlifts.1, hlifts.2.1, hlifts.2.2.1, hlifts.2.2.2.1, hlifts.2.2.2.2, γ, hγ, hx⟩, hact,
      hM, hloop⟩, ?_, ⟨θ, hdisk Std hStd hsub⟩, hFH.2.1⟩
  · refine (FamPseudoOn.ι_toMkd2Map_markedExtension hV) ▸ ?_
    have := CatTransfer.areNaturallyEquivalentOver_comp_left (Disk2MkdOp.{w + 1}).ι
      (CellMap.areNaturallyEquivalentOver_gauged hStd)
    rwa [CellMap.toHom_ofHom] at this
  · exact sendsMulBesideMarkedToTensor_gauged hV hStd hA mulBeside_member_eq
      (piecesValue_tripleColour A M).symm (piecesValue_pairColour A M).symm
      (piecesValue_twoUnmarked A M).symm rfl
      ((actTensor_memberTarget A M hA).trans (congrArg (_ ≫ ·) (mulTarget_eq_readHom A M hA)))
      (mulBeside_member_read hA V) (p h₂) (p h₅) (p h₆) (p (hsub hc)) (p h₇)
      isMulBesideLifts_pieces

end Published2.Links.FactorizationHomology
