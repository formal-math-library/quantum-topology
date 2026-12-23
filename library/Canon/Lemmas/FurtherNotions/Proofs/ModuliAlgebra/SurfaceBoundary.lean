import Canon.Lemmas.FurtherNotions.ModuliAlgebra.RepPresentable
import Canon.Lemmas.FurtherNotions.Proofs.ModuliAlgebra.BoundaryDisc
import Canon.Lemmas.FurtherNotions.Proofs.ModuliAlgebra.BoundaryHolonomy
import Canon.Lemmas.FurtherNotions.Proofs.ModuliAlgebra.BoundaryTwist

/-!
# Discs that go round the boundary act by the quantum moment map

The modules over the moduli algebra are the factorization homology of the surface of genus `g` with
one disk removed, with coefficients in `Rep_q(G)`, and the value of a disc is the free module on its
label.  A disc that goes once round the boundary acts on its value by the map of the coend algebra
whose values are the entries of the boundary matrices, the quantum moment map.

## Main definitions

* `FurtherNotions.ModuliAlgebra.surfaceCocone`: the values of discs.
* `FurtherNotions.ModuliAlgebra.IsBoundaryMap`: the map that the boundary gives.

## Main results

* `FurtherNotions.ModuliAlgebra.isFactorizationHomology_surfaceCocone`: they are universal.
* `FurtherNotions.ModuliAlgebra.isBoundaryMap_iff`: the map that the boundary gives.
-/

open CategoryTheory MonoidalCategory MonObj TensorProduct QuantumGroup ChainFactorization
open Canon Canon.GluingPattern FactorizationHomology.Bridge Limits

noncomputable section

namespace FurtherNotions.ModuliAlgebra

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

instance : IsLocallyFinitelyPresentable.{0} (LocallyFiniteLusztigRep G ℂ q) :=
  isLocallyFinitelyPresentable G ℂ q

instance : IsLocallyPresentable.{0} (LocallyFiniteLusztigRep G ℂ q) :=
  ⟨⟨_, Cardinal.fact_isRegular_aleph0, isLocallyFinitelyPresentable G ℂ q⟩⟩

instance (X : LocallyFiniteLusztigRep G ℂ q) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  preservesColimits_tensorLeft X

/-- The compact objects of `Rep_q(G)` have duals. -/
theorem nonempty_hasLeftDual (x : LocallyFiniteLusztigRep G ℂ q)
    (hx : IsFinitelyPresentable.{0} x) : Nonempty (HasLeftDual x) :=
  let ⟨_, Y, ⟨_⟩⟩ := isRigid_repCat G ℂ q x hx
  ⟨⟨Y⟩⟩

variable {D : RibbonDatum G ℂ q} [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)]
  [BalancedBraided (LocallyFiniteLusztigRep G ℂ q)] (hβ : IsRBraiding D) (g : ℕ)
  (F : BraidedCategory.CoendAlgebra (LocallyFiniteLusztigRep G ℂ q))

/-- The values of discs on the surface of genus `g` with one disk removed, in the modules over the
moduli algebra: a disc has the free module on its label, and jumps by the loop of a handle when it
goes round the handle. -/
abbrev surfaceCocone : DiscCocone ℂ (LocallyFiniteLusztigRep G ℂ q)
    (modPresentable (Mon.mk (moduliObject D g)) ℂ) (ofPattern (AGS.graphPattern g 0)).orientation :=
  jumpCocone ℂ nonempty_hasLeftDual (isPatternAlgebra_moduliObject hβ F)

/-- The modules over the moduli algebra are the factorization homology of the surface. -/
theorem isFactorizationHomology_surfaceCocone : (surfaceCocone hβ g F).IsFactorizationHomology :=
  (isUniversal_jumpCocone ℂ nonempty_hasLeftDual
    (isPatternAlgebra_moduliObject hβ F)).isFactorizationHomology

/-- The value of a disc is the free module on its label. -/
abbrev surfaceDiscIso (e : DiscEmbeddings (ofPattern (AGS.graphPattern g 0)).orientation 1) :
    ((surfaceCocone hβ g F).value 1).obj ⟨e⟩ ≅ Pi.eval (fun _ : Fin 1 =>
      LocallyFiniteLusztigRep G ℂ q) 0 ⋙ freeModule (Mon.mk (moduliObject D g)) :=
  oneDiscValueIso (jumpsExchange_loopHom g hβ F nonempty_hasLeftDual) e

variable {g}

/-- `m` is the map that the boundary of the surface gives: a disc with the label `Vᘁ` that goes once
round the boundary, followed by the evaluation on `V`, is `m` on `Vᘁ ⊗ V`. -/
def IsBoundaryMap (m : F.X ⟶ moduliObject D g) : Prop :=
  ∀ (e : DiscEmbeddings (ofPattern (AGS.graphPattern g 0)).orientation 1) (l : Path e e),
    GoesRound (l.map ((ofPattern (AGS.graphPattern g 0)).shadow 1).continuous) (-2 * g) →
      ∃ B : freeModule (Mon.mk (moduliObject D g)) ≅ freeModule (Mon.mk (moduliObject D g)),
        ((surfaceCocone hβ g F).value 1).map (Path.Homotopic.Quotient.mk l) ≫
            (surfaceDiscIso hβ g F e).hom = (surfaceDiscIso hβ g F e).hom ≫ (onLabel B).hom ∧
          ∀ (V : LocallyFiniteLusztigRep G ℂ q) [HasRightDual V],
            entryMap V (B.hom.app (Vᘁ)) = F.ι V ≫ m

/-- The map with the entries of the boundary matrices is that of the boundary. -/
theorem isBoundaryMap_of_entries (hθ : IsTwistOf D) {m : F.X ⟶ moduliObject D g}
    (hm : ∀ (V : LocallyFiniteLusztigRep G ℂ q) [HasRightDual V]
      (f : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V) (v : V.obj.V), lin (F.ι V ≫ m) (f ⊗ₜ[ℂ] v) =
        toRep D g (coef (momentMatrix D g (freeObj V)) v (toForm V f))) :
    IsBoundaryMap hβ F m := fun e l hl => by
  obtain ⟨B, h, hB⟩ := exists_boundary_isMatrixOf hβ F nonempty_hasLeftDual hθ hl
  refine ⟨B, h, fun V _ => lin_ext (TensorProduct.ext' fun f v => (hB V f v).trans ?_)⟩
  exact (entriesOf_map (carrierEquiv D g).toAlgHom _ _).trans (hm V f v).symm

/-- **The boundary of the surface gives the boundary matrices**: a map of the coend algebra to the
moduli algebra is the one that a disc going once round the boundary gives exactly when its values
are the entries of the boundary matrices. -/
theorem isBoundaryMap_iff (hg : 0 < g) (hθ : IsTwistOf D) {m : F.X ⟶ moduliObject D g} :
    IsBoundaryMap hβ F m ↔ ∀ (V : LocallyFiniteLusztigRep G ℂ q) [HasRightDual V]
      (f : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V) (v : V.obj.V), lin (F.ι V ≫ m) (f ⊗ₜ[ℂ] v) =
        toRep D g (coef (momentMatrix D g (freeObj V)) v (toForm V f)) := by
  refine ⟨fun h V _ f v => ?_, isBoundaryMap_of_entries hβ F hθ⟩
  obtain ⟨m', -, hm'⟩ := exists_isQuantumMomentMap g hβ F
  obtain ⟨e, l, hl⟩ := exists_disc_goesRound hg (-2 * g)
  obtain ⟨B, hB, hV⟩ := h e l hl
  obtain ⟨B', hB', hV'⟩ := isBoundaryMap_of_entries hβ F hθ hm' e l hl
  have hBB : B.hom.app (Vᘁ) = B'.hom.app (Vᘁ) := congr_app
    ((cancel_epi (surfaceDiscIso hβ g F e).hom).1 (hB.symm.trans hB')) fun _ => Vᘁ
  rw [← hV, hBB, hV', hm']

end FurtherNotions.ModuliAlgebra

end
