import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EvaluationExtension
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.Stable.IndOfRightExact
import Canon.Lemmas.InfinityCat.Stable.RightExactSuspension
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectraDiagrams
import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.Quasicategory.LeftExactCone

/-!
# Spectrum diagrams in stable categories

In a stable ∞-category the loop squares are the suspension squares, so they are determined by
their first corner, and spectrum diagrams by one value.  Read backwards: in a stable `D` the
diagrams on the opposite of the cylinder of the band whose reversals are spectrum diagrams of
`Dᵒᵖ` are the objects of `D`.

## Main results

* `InfinityFoundations.hasLiftingProperty_spectrumDiagrams_of_stable`
* `InfinityFoundations.isEquivalence_evalAt_cospectrum`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityFoundations

open InfinityCat (Band)

attribute [local instance] SSet.opFunctor_isEquivalence SSet.opFunctor_monoidalClosedFunctor

variable {Y D : SSet.{u}}

/-- In a stable ∞-category a terminal vertex is a zero vertex. -/
theorem isZeroVertex_of_isHomTerminal (hY : IsStableCategory Y) {y : Y _⦋0⦌}
    (hy : IsHomTerminal Y y) : IsZeroVertex Y y := by
  have := hY.quasicategory
  have : Quasicategory Y.op := JoyalHorn.quasicategory_op
  obtain ⟨z, hz⟩ := hY.exists_zero
  exact (InfinityCat.isZeroVertex_op_iff y).1
    (InfinityCat.isZeroVertex_of_isStronglyInitial ⟨_, (InfinityCat.isZeroVertex_op_iff z).2 hz⟩
      (InfinityCat.isStronglyInitial_of_isHomInitial
        ((isHomTerminal_iff_isHomInitial_op Y y).1 hy)))

/-- **In a stable ∞-category spectrum diagrams are determined by one value.** -/
theorem hasLiftingProperty_spectrumDiagrams_of_stable (hY : IsStableCategory Y) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((spectrumDiagrams Y).ι ≫ evalAt Y
        ((ι₁ : nerve Band.{u} ⟶ nerve Band.{u} ⊗ Δ[1]).app _
          (staircaseToBand.app _ (staircaseVertex 0)))) := by
  have := hY.quasicategory
  obtain ⟨z, hz⟩ := hY.exists_zero
  refine hasLiftingProperty_spectrumDiagrams (fun y => isZeroVertex_of_isHomTerminal hY) ⟨z, hz.2⟩
    (fun m => ?_) n
  have e : loopDiagrams Y = suspensionDiagrams Y := by
    refine Subfunctor.ext (funext fun d => Set.ext fun σ => ?_)
    exact ⟨fun h f => ⟨⟨(h f).1.1, (hY.pullback_iff_pushout _ _ (h f).1.1).1 (h f).1.2⟩, (h f).2⟩,
      fun h f => ⟨⟨(h f).1.1, (hY.pullback_iff_pushout _ _ (h f).1.1).2 (h f).1.2⟩, (h f).2⟩⟩
  obtain ⟨s, hs⟩ := InfinityCat.exists_suspensionSection hY
  have := InfinityCat.hasLiftingProperty_boundary_of_isInitialOver
    InfinityCat.isInitialOver_suspensionFirstCorner
    (fun c => ⟨s.app _ c, by rw [← NatTrans.comp_app_apply, hs]; rfl⟩) m
  rwa [e]

/-- **The diagrams in a stable `D` whose reversals are spectrum diagrams of `Dᵒᵖ` are the objects
of `D`.** -/
theorem isEquivalence_evalAt_cospectrum (hD : IsStableCategory D) :
    InfinityCat.IsEquivalence
      ((InfinityCat.fullSubcomplex ((ihom (nerve Band.{u} ⊗ Δ[1]).op).obj D) {g |
          diagramVertex (LeftExactCone.opMap (homOfVertex g)) ∈
            (spectrumDiagrams D.op).obj (op ⦋0⦌)}).ι ≫
        evalAt D (opObjEquiv.symm ((ι₁ : nerve Band.{u} ⟶ nerve Band.{u} ⊗ Δ[1]).app _
          (staircaseToBand.app _ (staircaseVertex 0))))) := by
  have := hD.quasicategory
  have : Quasicategory D.op := JoyalHorn.quasicategory_op
  let B := nerve Band.{u} ⊗ Δ[1]
  let b₀ := (ι₁ : nerve Band.{u} ⟶ B).app _ (staircaseToBand.app _ (staircaseVertex 0))
  let Ψ : ((ihom B).obj D.op).op ≅ (ihom B.op).obj D :=
    InfinityCat.ihomOpIso B D.op ≪≫ (ihom B.op).mapIso (eqToIso (LeftExactCone.op_op D))
  have hval : InfinityCat.IsEquivalence ((spectrumDiagrams D.op).ι ≫ evalAt D.op b₀) := by
    have : Quasicategory (spectrumDiagrams D.op : SSet.{u}) :=
      InfinityCat.quasicategory_fullSubcomplex _
    exact InfinityCat.isEquivalence_of_trivialFibration _
      (hasLiftingProperty_spectrumDiagrams_of_stable (InfinityCat.isStableCategory_op hD))
  have hΨ : ∀ a : ((ihom B).obj D.op) _⦋0⦌,
      LeftExactCone.opMap (homOfVertex (Ψ.hom.app _ (opObjEquiv.symm a))) = homOfVertex a :=
    fun a => by
      have e : homOfVertex (Ψ.hom.app _ (opObjEquiv.symm a)) =
          opFunctor.map (homOfVertex a) ≫ eqToHom (LeftExactCone.op_op D) := by
        rw [← InfinityCat.homOfVertex_ihomOpIso]
        exact InfinityCat.homOfVertex_map _ _
      rw [e, ← LeftExactCone.unopMap, LeftExactCone.opMap, LeftExactCone.opFunctor_map_unopMap,
        ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  -- the reversal of the spectrum diagrams
  let Q : Set (((ihom B.op).obj D) _⦋0⦌) := {g |
    diagramVertex (LeftExactCone.opMap (homOfVertex g)) ∈ (spectrumDiagrams D.op).obj (op ⦋0⦌)}
  let i := opFunctor.map (spectrumDiagrams D.op).ι ≫ Ψ.hom
  have hi : Subcomplex.range i ≤ InfinityCat.fullSubcomplex _ Q :=
    InfinityCat.range_le_fullSubcomplex _ fun y => by
      change Ψ.hom.app _ (opObjEquiv.symm (opObjEquiv y).1) ∈ Q
      rw [Set.mem_ofPred_eq, hΨ, diagramVertex_homOfVertex_eq]
      exact (opObjEquiv y).2
  let φ := Subcomplex.lift i hi
  have : IsIso φ := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    have hinj : Function.Injective (Ψ.hom.app n) := fun a b hab => by
      have := congrArg (Ψ.inv.app n) hab
      rwa [Iso.hom_inv_id_app_apply, Iso.hom_inv_id_app_apply] at this
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · exact opObjEquiv.injective (Subtype.ext
        (congrArg opObjEquiv (hinj (congrArg Subtype.val hxy))))
    · obtain ⟨x, hx⟩ : ∃ x, Ψ.hom.app n (opObjEquiv.symm x) = y.1 :=
        ⟨opObjEquiv (Ψ.inv.app n y.1), by rw [Equiv.symm_apply_apply, Iso.inv_hom_id_app_apply]⟩
      refine ⟨opObjEquiv.symm ⟨x, fun v => ?_⟩, Subtype.ext hx⟩
      have h := y.2 (SimplexCategory.rev.map v)
      rw [← hx, ← NatTrans.naturality_apply] at h
      have e : ((ihom B).obj D.op).op.map (SimplexCategory.rev.map v).op (opObjEquiv.symm x) =
          opObjEquiv.symm (((ihom B).obj D.op).map v.op x) := by
        rw [op_map]
        refine congrArg (fun w => opObjEquiv.symm (((ihom B).obj D.op).map (Quiver.Hom.op w) x)) ?_
        exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by simp))
      erw [e] at h
      rw [Set.mem_ofPred_eq, hΨ, diagramVertex_homOfVertex_eq] at h
      exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 h
  have hev : Ψ.hom ≫ evalAt D (opObjEquiv.symm b₀) =
      opFunctor.map (evalAt D.op b₀) ≫ eqToHom (LeftExactCone.op_op D) := by
    rw [← InfinityCat.ihomOpIso_hom_evalAt, Category.assoc]
    simp only [Ψ, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc,
      map_comp_evalAt]
    rfl
  have hcomp : φ ≫ (InfinityCat.fullSubcomplex _ Q).ι ≫ evalAt D (opObjEquiv.symm b₀) =
      opFunctor.map ((spectrumDiagrams D.op).ι ≫ evalAt D.op b₀) ≫
        eqToHom (LeftExactCone.op_op D) := by
    rw [Subcomplex.lift_ι_assoc, Category.assoc, hev, Functor.map_comp, Category.assoc]
  have : Quasicategory D.op.op := JoyalHorn.quasicategory_op
  have : Quasicategory (spectrumDiagrams D.op : SSet.{u}).op :=
    have : Quasicategory (spectrumDiagrams D.op : SSet.{u}) :=
      InfinityCat.quasicategory_fullSubcomplex _
    JoyalHorn.quasicategory_op
  refine (InfinityCat.isEquivalence_of_isIso φ).of_comp_left ?_
  rw [hcomp]
  exact hval.op.comp (InfinityCat.isEquivalence_of_isIso _)

end InfinityFoundations
