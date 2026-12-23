import Canon.Bridge.Proofs.InfinityCat.Presheaves.Naturality
import Canon.Bridge.Proofs.InfinityCat.Presheaves.UniversalInitial

/-!
# A criterion for the mapping-space functor

Let `F : Cᵒᵖ × C ⟶ Spaces` be a functor on a quasicategory, and let every twisted arrow of `C` have
a point of the value of `F` at its ends, naturally: a homotopy from the constant functor at the
point to the composite of `F` with the ends.  If for every object `c` the point of its identity is
universal for `F(c, -)`, then `F` classifies the left fibration of twisted arrows.

See more: Lurie, *Higher algebra*, Proposition 5.2.1.11.

## Main results

* `FurtherNotions.YonedaRigid.isClassifiedBySpaces_twistedDiagonal`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open InfinityCat InfinityFoundations

noncomputable section

namespace FurtherNotions.YonedaRigid

variable {C : SSet.{w + 1}} [Quasicategory C] (F : C.op ⊗ C ⟶ kanComplexNerve.{w})
  (H : edgewiseSubdivision.obj C ⊗ Δ[1] ⟶ kanComplexNerve.{w})

/-- **Criterion for the mapping-space functor**: a natural family of points of the values of `F` at
the ends of the twisted arrows whose members at the identities are universal. -/
theorem isClassifiedBySpaces_twistedDiagonal
    (h₀ : ι₀ ≫ H = SSet.const kanComplexNerve.point) (h₁ : ι₁ ≫ H = C.twistedDiagonal ≫ F)
    (hu : ∀ (c : C.op _⦋0⦌) (η : SSet.Edge kanComplexNerve.point.{w}
        ((lift (SSet.const c) (𝟙 C) ≫ F).app _ (opObjEquiv c))),
      η.edge = SSet.yonedaEquiv
        (lift (SSet.const (TwistedArrow.idArrow (opObjEquiv c))) (𝟙 Δ[1]) ≫ H) →
      IsUniversalArrow (lift (SSet.const c) (𝟙 C) ≫ F) η) :
    IsClassifiedBySpaces C.twistedDiagonal F := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  let π : altSliceUnder kanComplexNerve.point.{w} ⟶ kanComplexNerve.{w} := pointedSpacesProjection
  have hπ : leftFibrations π := altSlice.leftFibrations_forget _
  let V : edgewiseSubdivision.obj C ⟶ altSliceUnder kanComplexNerve.point.{w} :=
    altSliceUnder.mk H h₀
  have hV : C.twistedDiagonal ≫ F = V ≫ π := h₁.symm.trans (altSliceUnder.mk_forget H h₀).symm
  let q : classifiedFibration F ⟶ C.op ⊗ C := classifiedFibration.proj F
  let χ : edgewiseSubdivision.obj C ⟶ classifiedFibration F := pullback.lift C.twistedDiagonal V hV
  have hχ : χ ≫ q = C.twistedDiagonal := pullback.lift_fst _ _ _
  have hp : leftFibrations C.twistedDiagonal := leftFibrations_twistedDiagonal C
  have hq : leftFibrations q := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback F π).flip hπ
  refine ⟨hp, χ, hp.isEquivalenceOver_of_fibrewise hq χ hχ fun b => ?_⟩
  -- the arrows with the given source
  let c : C.op _⦋0⦌ := b.1
  let G : C ⟶ C.op ⊗ C := lift (SSet.const c) (𝟙 C)
  let k : (edgewiseSubdivision.obj C) _⦋0⦌ := TwistedArrow.idArrow (opObjEquiv c)
  have hG : ∀ {Z : SSet.{w + 1}} (d : C _⦋0⦌), (SSet.const d : Z ⟶ C) ≫ G =
      SSet.const ((c, d) : (C.op ⊗ C) _⦋0⦌) := fun {Z} d =>
    (const_comp d G).trans (congrArg SSet.const (Prod.ext (SSet.const_app_vertex c d) rfl))
  have hk : ∀ {Z : SSet.{w + 1}}, (SSet.const k : Z ⟶ _) ≫ C.twistedDiagonal =
      SSet.const (opObjEquiv c) ≫ G := fun {Z} => by
    rw [hG, const_comp]
    exact congrArg SSet.const (TwistedArrow.twistedDiagonal_idArrow (opObjEquiv c))
  let x₀ : (Δ[0] : SSet.{w + 1}) ⟶ pullback C.twistedDiagonal G :=
    pullback.lift (SSet.const k) (SSet.const (opObjEquiv c)) hk
  have ha : IsPullback G (stdSimplex.isTerminalObj₀.from C) (fst C.op C) (SSet.const c) :=
    IsPullback.mk' (by rw [lift_fst, SSet.comp_const])
      (fun Z φ φ' h _ ↦ by simpa [G] using congrArg (· ≫ snd _ _) h)
      fun Z b t h ↦ ⟨b ≫ snd _ _, CartesianMonoidalCategory.hom_ext _ _
        (by simp [G, h, SSet.comp_const]) (by simp [G]),
        stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hx : IsStronglyInitial (SSet.yonedaEquiv x₀) :=
    TwistedArrow.isStronglyInitial_of_isPullback_source (c := c)
      (t := stdSimplex.isTerminalObj₀.from _)
      (by simpa [stdSimplex.isTerminalObj₀.comp_from] using
        (IsPullback.of_hasPullback C.twistedDiagonal G).paste_vert ha) (by
        rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const])
  -- the points of the values with the given source
  let χG : pullback C.twistedDiagonal G ⟶ pullback q G := pullback.map _ _ _ _ χ (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans hχ.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
  let r : classifiedFibration F ⟶ altSliceUnder kanComplexNerve.point.{w} := pullback.snd F π
  let t : pullback q G ⟶ altSliceUnder kanComplexNerve.point.{w} := pullback.fst q G ≫ r
  have hχG : χG ≫ pullback.fst q G = pullback.fst _ _ ≫ χ := pullback.lift_fst _ _ _
  have hχV : χ ≫ r = V := pullback.lift_snd _ _ _
  have ht : χG ≫ t = pullback.fst _ _ ≫ V := by
    rw [← hχV, ← Category.assoc, hχG, Category.assoc]
  have sqF : IsPullback r q π F := (IsPullback.of_hasPullback F π).flip
  have sq : IsPullback t (pullback.snd q G) π (G ≫ F) :=
    (IsPullback.of_hasPullback q G).paste_horiz sqF
  let y : (pullback q G) _⦋0⦌ := χG.app _ (SSet.yonedaEquiv x₀)
  have hxy : (SSet.const y : Δ[1] ⟶ _) = SSet.const (SSet.yonedaEquiv x₀) ≫ χG :=
    (const_comp _ _).symm
  have hy : (pullback.snd q G).app _ y = opObjEquiv c := by
    have h : x₀ ≫ χG ≫ pullback.snd q G = SSet.const (opObjEquiv c) := by
      rw [show χG ≫ pullback.snd q G = pullback.snd _ _ from
        (pullback.lift_snd _ _ _).trans (Category.comp_id _), pullback.lift_snd]
    rw [← SSet.yonedaEquiv_const (opObjEquiv c), ← h, SSet.yonedaEquiv_comp,
      NatTrans.comp_app_apply]
  have hk₀ : (pullback.fst C.twistedDiagonal G).app _ (SSet.yonedaEquiv x₀) = k := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  have hfam : lift (SSet.const y) (𝟙 Δ[1]) ≫ altSlice.family t =
      lift (SSet.const k) (𝟙 Δ[1]) ≫ H := by
    have e : χG ▷ Δ[1] ≫ altSlice.family t = pullback.fst _ _ ▷ Δ[1] ≫ H := by
      rw [← altSlice.family_comp, ht, altSlice.family_comp, altSliceUnder.family_mk]
    rw [hxy, ← Category.id_comp (𝟙 (Δ[1] : SSet.{w + 1})), ← lift_whiskerRight_assoc, e,
      lift_whiskerRight_assoc, const_comp, hk₀, Category.id_comp]
  have hi : IsStronglyInitial y := by
    have hu' : ∀ (z : C _⦋0⦌) (_ : z = opObjEquiv c)
        (η : SSet.Edge kanComplexNerve.point.{w} ((G ≫ F).app _ z)),
        η.edge = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H) →
          IsUniversalArrow (G ≫ F) η := by
      rintro _ rfl η hη
      exact hu c η hη
    have hkV : lift (SSet.const k) (𝟙 Δ[1]) ≫ H = altSliceUnder.edge (V.app _ k) :=
      (altSliceUnder.edge_mk H h₀ k).symm
    have htgt : (altSlice.forget _).app _ (V.app _ k) = (G ≫ F).app _ (opObjEquiv c) := by
      refine (congrArg (fun φ : edgewiseSubdivision.obj C ⟶ kanComplexNerve.{w} => φ.app _ k)
        hV).symm.trans ?_
      exact congrArg (F.app (op ⦋0⦌)) ((TwistedArrow.twistedDiagonal_idArrow (opObjEquiv c)).trans
        (Prod.ext (SSet.const_app_vertex c _).symm rfl))
    refine isStronglyInitial_of_isUniversalArrow sq
      (η := SSet.Edge.mk (SSet.yonedaEquiv (altSliceUnder.edge (V.app _ k)))
        ((δ_yonedaEquiv_eq_app _ 1).trans (altSliceUnder.edge_app_zero _))
        (((δ_yonedaEquiv_eq_app _ 0).trans (altSliceUnder.forget_app _).symm).trans
          (htgt.trans (congrArg _ hy.symm)))) ?_ (hu' _ hy _ (congrArg SSet.yonedaEquiv hkV.symm))
    rw [hfam, hkV]
    rfl
  have key : ∀ s : (Δ[0] : SSet.{w + 1}) ⟶ C.op ⊗ C, s = SSet.const b.2 ≫ G →
      HigherCat.IsWeakEquivalence (pullback.map C.twistedDiagonal s q s χ (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hχ.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
    rintro _ rfl
    exact hp.isWeakEquivalence_fibre_of_isStronglyInitial hq χ hχ G hx hi _
  exact key _ (hG b.2).symm

end FurtherNotions.YonedaRigid
