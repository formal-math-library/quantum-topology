import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothBaseChanges
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RestrictionBaseChange
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SectionPaths

/-!
# Paths of a mapping object over a point

Affineness of the paths of a mapping object over a pair at a point may be computed after base
change to a left fibration with a strongly initial vertex over that point, where the mapping
object is that of the base changed families.  There it holds when sections over the family of
affine left fibrations are affine and the target has affine diagonal.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `LanglandsSpectral.exists_isStronglyInitial_underObjects_ends_mappingFibration`: the criterion.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration DerivedGeometry
open SSet (leftFibrations leftHornInclusions Quasicategory VerticalPath)

noncomputable section

namespace LanglandsSpectral

variable {T K : SSet.{u}} {N W : Over T}

/-- **Paths of a mapping object over a point.**  They are affine at a pair over the image of a
strongly initial vertex `x` of a left fibration `l` when sections over the base change of the
family to `l` are affine and the target has affine diagonal. -/
theorem exists_isStronglyInitial_underObjects_ends_mappingFibration [Quasicategory T]
    (hN : leftFibrations N.hom) (hW : leftFibrations W.hom)
    (hdiag : IsAffineMorphism (pullback.diagonal W.hom)) {l : K ⟶ T} (hl : leftFibrations l)
    {x : K _⦋0⦌} (hx : IsStronglyInitial x)
    (hsec : ∀ {P : SSet.{u}} (p : P ⟶ pullback N.hom l), leftFibrations p → IsAffineMorphism p →
      IsAffineMorphism (endsPushforward (pullback.snd N.hom l) p).hom)
    (y : (pullback (mappingFibration N W).hom (mappingFibration N W).hom) _⦋0⦌)
    (hy : (pullback.fst _ _ ≫ (mappingFibration N W).hom).app _ y = l.app _ x) :
    ∃ c : (underObjects (VerticalPath.ends (mappingFibration N W).hom) y) _⦋0⦌,
      IsStronglyInitial c := by
  let q := (mappingFibration N W).hom
  have hq : leftFibrations q := leftFibrations_hom hW
  have : Quasicategory K := quasicategory_of_leftFibrations hl
  let N₁ : Over K := (Over.pullback l).obj N
  let W₁ : Over K := (Over.pullback l).obj W
  let g : (Over.map l).obj N₁ ⟶ N := Over.homMk (pullback.fst _ _) pullback.condition
  have hN₁ : leftFibrations N₁.hom :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (isPullback_left l N) hN
  have hW₁ : leftFibrations W₁.hom :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (isPullback_left l W) hW
  let M₁ := (Over.pullback l).obj (mappingFibration N W)
  let ζ : M₁.left ⟶ (mappingFibration N W).left := pullback.fst _ _
  have sq : IsPullback ζ M₁.hom q l := IsPullback.of_hasPullback _ _
  have hM₁ : leftFibrations M₁.hom := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    sq hq
  let q' := (mappingFibration N₁ W₁).hom
  have hq' : leftFibrations q' := leftFibrations_hom hW₁
  -- the pair over `x`
  have hsnd : q.app _ ((pullback.snd q q).app _ y) = l.app _ x := by
    rw [← hy, NatTrans.comp_app_apply, ← NatTrans.comp_app_apply (pullback.fst q q),
      pullback.condition, NatTrans.comp_app_apply]
  obtain ⟨z₁, h₁, h₁'⟩ : ∃ z : M₁.left _⦋0⦌, M₁.hom.app _ z = x ∧
      ζ.app _ z = (pullback.fst q q).app _ y := by
    refine ⟨SSet.yonedaEquiv (pullback.lift (SSet.const ((pullback.fst q q).app _ y))
      (SSet.const x) (by rw [SSet.const_comp, SSet.const_comp]; exact congrArg SSet.const hy) :
        Δ[0] ⟶ M₁.left), ?_, ?_⟩
    · rw [← SSet.yonedaEquiv_comp]
      exact (congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ _)).trans (SSet.yonedaEquiv_const _)
    · rw [← SSet.yonedaEquiv_comp]
      exact (congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans (SSet.yonedaEquiv_const _)
  obtain ⟨z₂, h₂, h₂'⟩ : ∃ z : M₁.left _⦋0⦌, M₁.hom.app _ z = x ∧
      ζ.app _ z = (pullback.snd q q).app _ y := by
    refine ⟨SSet.yonedaEquiv (pullback.lift (SSet.const ((pullback.snd q q).app _ y))
      (SSet.const x) (by rw [SSet.const_comp, SSet.const_comp]; exact congrArg SSet.const hsnd) :
        Δ[0] ⟶ M₁.left), ?_, ?_⟩
    · rw [← SSet.yonedaEquiv_comp]
      exact (congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ _)).trans (SSet.yonedaEquiv_const _)
    · rw [← SSet.yonedaEquiv_comp]
      exact (congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans (SSet.yonedaEquiv_const _)
  let v : (pullback M₁.hom M₁.hom : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (pullback.lift
    (SSet.const z₁) (SSet.const z₂) (by rw [SSet.const_comp, SSet.const_comp, h₁, h₂]) :
      Δ[0] ⟶ pullback M₁.hom M₁.hom)
  let m := pullback.map M₁.hom M₁.hom q q ζ ζ l sq.w.symm sq.w.symm
  have hmv : m.app _ v = y := by
    rw [← SSet.yonedaEquiv_comp]
    refine (congrArg SSet.yonedaEquiv (pullback.hom_ext ?_ ?_)).trans (SSet.yonedaEquiv_const y)
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, SSet.const_comp,
        SSet.const_comp, h₁']
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, SSet.const_comp,
        SSet.const_comp, h₂']
  have hm : leftFibrations m := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (isPullback_fst_map sq)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq.flip hl)
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hM₁)
  -- to the diagonal of the base change
  rw [exists_isStronglyInitial_underObjects_ends_iff hq, ← hmv,
    ← exists_isStronglyInitial_underObjects_iff_of_isPullback (isPullback_diagonal sq) hm v]
  -- to the mapping object of the base changes
  have hEo := isEquivalenceOver_comap_of_leftFibrations (s := l) (g := g) hl hN hW
    (IsPullback.of_hasPullback N.hom l)
  have : Quasicategory M₁.left := quasicategory_of_leftFibrations hM₁
  have : Quasicategory (mappingFibration N₁ W₁).left := quasicategory_of_leftFibrations hq'
  let E := (comap l g W).left
  have hE : InfinityCat.IsEquivalence E := hEo.isEquivalence
  have hEq : E ≫ q' = M₁.hom := Over.w (comap l g W)
  let EE := pullback.map M₁.hom M₁.hom q' q' E E (𝟙 K) (by rw [Category.comp_id, hEq])
    (by rw [Category.comp_id, hEq])
  have hEE₁ : EE ≫ pullback.fst q' q' = pullback.fst M₁.hom M₁.hom ≫ E := pullback.lift_fst _ _ _
  have hEE₂ : EE ≫ pullback.snd q' q' = pullback.snd M₁.hom M₁.hom ≫ E := pullback.lift_snd _ _ _
  have hEE : InfinityCat.IsEquivalence EE := isEquivalence_pullback_map hq' hM₁ hEq hE hEq hE
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hq')
  refine exists_isStronglyInitial_underObjects_of_comp_isEquivalence hEE ?_
  have hd : pullback.diagonal M₁.hom ≫ EE = E ≫ pullback.diagonal q' := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hEE₁, pullback.diagonal_fst_assoc, pullback.diagonal_fst,
        Category.comp_id]
    · rw [Category.assoc, Category.assoc, hEE₂, pullback.diagonal_snd_assoc, pullback.diagonal_snd,
        Category.comp_id]
  rw [hd, exists_isStronglyInitial_underObjects_comp_iff hE,
    ← exists_isStronglyInitial_underObjects_ends_iff hq']
  -- where paths are sections
  have hW₁d : IsAffineMorphism (VerticalPath.ends W₁.hom) :=
    ((hasAffineDiagonal_iff hW₁).2 (isAffineMorphism_diagonal_of_isPullback hW hl
      (isPullback_left l W) hdiag)).isAffineMorphism_ends hW₁
  refine exists_isStronglyInitial_underObjects_ends_of_sections hx hN₁ hW₁ hW₁d
    (fun p hp hpa => hsec p hp hpa) _ ?_
  rw [← NatTrans.comp_app_apply]
  have e : EE ≫ pullback.fst q' q' ≫ q' = pullback.fst M₁.hom M₁.hom ≫ M₁.hom :=
    (reassoc_of% hEE₁) q' |>.trans (congrArg (_ ≫ ·) hEq)
  rw [e, NatTrans.comp_app_apply, ← SSet.yonedaEquiv_comp, pullback.lift_fst,
    SSet.yonedaEquiv_const, h₁]

end LanglandsSpectral

end
