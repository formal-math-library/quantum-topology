import Canon.Lemmas.InfinityCat.LeftClasses.RestrictedCone
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.EdgePushout
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PushoutCommas
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.StableSquares
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder

/-!
# Initial arrows to left fibrations from pushout squares

Let `v : K ⟶ S` and `z ≫ v : T ⟶ S` be left fibrations with strongly initial vertices `x` and `t`,
and let `β` and `γ` be arrows out of `x` to the image of `t` and to `y`.  A pushout square in `S`
on the images of `β` and `γ` lifts to a square of `K` whose top comes from `T`, and its right
side, with the end of the top, is the initial vertex of the comma of `z` under `y`: the comma is
corepresented by the pushout.

## Main results

* `InfinityCat.MarkedPair.leftFibrations_outArrows`: the arrows out of a vertex over their ends.
* `InfinityCat.MarkedPair.exists_square_lift`: the lift of the square.
* `InfinityCat.MarkedPair.isStronglyInitial_of_pushoutSquare`: the initial vertex of the comma.
* `InfinityCat.MarkedPair.exists_initialArrow_of_pushoutSquare`: the theorem.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.MarkedPair

variable {S K T : SSet.{u}}

/-- The arrows out of a vertex form a left fibration over their ends. -/
theorem leftFibrations_outArrows [Quasicategory K] (y : K _⦋0⦌) :
    leftFibrations (outArrows (SSet.const y : Δ[0] ⟶ K)).hom := by
  let O := outArrows (SSet.const y : Δ[0] ⟶ K)
  let P := DerivedGeometry.pointFibreProduct (𝟙 K) y
  have hP : leftFibrations (P.ι ≫ fst _ _) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
      (DerivedGeometry.isPullback_fibreProduct (𝟙 K) _).flip
      (altSlice.leftFibrations_forget (SSet.const y : Δ[0] ⟶ K))
  have he : (DerivedGeometry.pointFibreProduct.pairsIso (𝟙 K) y).inv ≫ P.ι ≫ fst _ _ =
      pullback.snd O.hom (𝟙 K) := rfl
  have hi : ∀ {A B : SSet.{u}} (f : A ⟶ B) [IsIso f], leftFibrations f := fun f _ _ _ j _ =>
    inferInstance
  have hsnd : leftFibrations (pullback.snd O.hom (𝟙 K)) :=
    he ▸ MorphismProperty.comp_mem (W := leftHornInclusions.{u}.rlp) _ _ (hi _) hP
  have h := MorphismProperty.comp_mem (W := leftHornInclusions.{u}.rlp) _ _
    (hi (inv (pullback.fst O.hom (𝟙 K)))) hsnd
  rwa [← Category.comp_id (pullback.snd O.hom (𝟙 K)), ← pullback.condition,
    IsIso.inv_hom_id_assoc] at h

/-- A square in the base with lifts of two sides out of its first corner lifts with its top coming
from `T`. -/
theorem exists_square_lift {v : K ⟶ S} (hv : leftFibrations v) {z : T ⟶ K}
    (hz : leftFibrations (z ≫ v)) (t : T _⦋0⦌) (β γ : (Δ[1] : SSet.{u}) ⟶ K)
    (hβγ : edgeStart ≫ γ = edgeStart ≫ β) (hβ₁ : edgeEnd ≫ β = SSet.const t ≫ z)
    (u : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S) (hu₀ : ι₀ ≫ u = β ≫ v)
    (hu₁ : endIncl 0 (Δ[1] : SSet.{u}) ≫ u = γ ≫ v) :
    ∃ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K) (τ : (Δ[1] : SSet.{u}) ⟶ T),
      σ ≫ v = u ∧ ι₀ ≫ σ = β ∧ endIncl 0 (Δ[1] : SSet.{u}) ≫ σ = γ ∧
      endIncl 1 (Δ[1] : SSet.{u}) ≫ σ = τ ≫ z ∧ edgeStart ≫ τ = SSet.const t := by
  have := leftAnodyne_start _ hz
  have sq : CommSq (SSet.const t) edgeStart (z ≫ v) (endIncl 1 (Δ[1] : SSet.{u}) ≫ u) := ⟨by
    rw [← Category.assoc edgeStart, edgeStart_endIncl_one, Category.assoc, hu₀,
      reassoc_of% hβ₁]⟩
  let τ := sq.lift
  have hτ₀ : edgeStart ≫ τ = SSet.const t := sq.fac_left
  have hτ : τ ≫ z ≫ v = endIncl 1 (Δ[1] : SSet.{u}) ≫ u := sq.fac_right
  let B : (Δ[1] : SSet.{u}).Subcomplex := ∂Δ[1]
  obtain ⟨σ, hσ, hσu, hσv⟩ := hv.exists_lift_pushoutProduct B.ι
    (edgeStart : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (leftAnodyne_pushoutObjObjι _ leftAnodyne_start) u
    (HigherCat.boundaryOneTensorDesc γ (τ ≫ z)) (fst _ _ ≫ β)
    (by
      rw [HigherCat.boundary_ι_whiskerRight_comp]
      ext n s
      change v.app n (ite _ _ _) = ite _ _ _
      split_ifs
      · exact (congrArg (fun φ => φ.app n s.2) hu₁).symm
      · exact congrArg (fun φ => φ.app n s.2) hτ)
    (by
      rw [Category.assoc, ← hu₀, ← Category.assoc]
      congr 1)
    (by
      rw [HigherCat.boundary_ι_whiskerRight_comp, HigherCat.whiskerLeft_boundaryOneTensorDesc]
      congr 1
      · rw [hβγ, ← Category.assoc]
        rfl
      · rw [reassoc_of% hτ₀, ← hβ₁, ← Category.assoc]
        rfl)
  obtain ⟨hσ₀, hσ₁⟩ := HigherCat.incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq hσu
  refine ⟨σ, τ, hσ, ?_, hσ₀, hσ₁, hτ₀⟩
  have h := congrArg (lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from _) ≫ ·) hσv
  simp only [← Category.assoc] at h
  refine (congrArg (· ≫ σ) ?_).trans h
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [comp_const]

/-- The start of the left side is the start of the bottom. -/
theorem edgeStart_endIncl_zero :
    edgeStart ≫ endIncl 0 (Δ[1] : SSet.{u}) = edgeStart ≫ ι₀ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [edgeStart, endIncl, ι₀, comp_const]

/-- The start of the right side is the end of the bottom. -/
theorem edgeStart_ι₁ : (edgeStart : (Δ[0] : SSet.{u}) ⟶ _) ≫ ι₁ = edgeEnd ≫ endIncl 0 Δ[1] := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    simp [edgeStart, edgeEnd, endIncl, ι₁, comp_const]

/-- The start of the interval times a cylinder collapses to the diagonal. -/
theorem intervalZero_whiskerRight_squareMax :
    intervalZero.{u} ▷ Δ[1] ≫ squareMax = snd _ _ :=
  hom_ext_interval fun _ => SSet.stdSimplex.ext _ _ fun _ => max_eq_right (Fin.zero_le _)

/-- The end of the interval times a cylinder collapses to the end. -/
theorem intervalOne_whiskerRight_squareMax :
    intervalOne.{u} ▷ Δ[1] ≫ squareMax = SSet.const (stdSimplex.obj₀Equiv.symm 1) :=
  hom_ext_interval fun _ => SSet.stdSimplex.ext _ _ fun _ => max_eq_left (Fin.le_last _)

/-- **Lifted pushout squares end at the initial vertices of commas.** -/
theorem isStronglyInitial_of_pushoutSquare [Quasicategory S] {v : K ⟶ S} (hv : leftFibrations v)
    {x : K _⦋0⦌} (hx : IsStronglyInitial x) {z : T ⟶ K} (hz : leftFibrations (z ≫ v))
    {t : T _⦋0⦌} (ht : IsStronglyInitial t) {y : K _⦋0⦌}
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K) (τ : (Δ[1] : SSet.{u}) ⟶ T)
    (hx₀ : edgeStart ≫ ι₀ ≫ σ = SSet.const x)
    (hβ₁ : edgeEnd ≫ ι₀ ≫ σ = SSet.const t ≫ z)
    (hγ₁ : edgeEnd ≫ endIncl 0 (Δ[1] : SSet.{u}) ≫ σ = SSet.const y)
    (hτ : endIncl 1 (Δ[1] : SSet.{u}) ≫ σ = τ ≫ z) (hτ₀ : edgeStart ≫ τ = SSet.const t)
    (hu : IsColimitCocone (spanCollapse ≫ σ ≫ v)
      ((σ ≫ v).app _ (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)))
    (g : Δ[0] ⟶ (ihom Δ[1]).obj K) (hgσ : toHomotopy g = snd _ _ ≫ ι₁ ≫ σ)
    (hg : SSet.const y = g ≫ source K) (hw : g ≫ target K = (edgeEnd ≫ τ) ≫ z) :
    IsStronglyInitial (SSet.yonedaEquiv (pullback.lift
      (pullback.lift (𝟙 _) g ((Category.id_comp _).trans hg)) (edgeEnd ≫ τ)
      ((pullback.lift_snd_assoc _ _ _ _).trans hw) :
        Δ[0] ⟶ pullback (outArrows (SSet.const y : Δ[0] ⟶ K)).hom z)) := by
  have := DerivedGeometry.quasicategory_of_leftFibrations hv
  have : Quasicategory T := DerivedGeometry.quasicategory_of_leftFibrations hz
  let O := outArrows (SSet.const y : Δ[0] ⟶ K)
  have hO : leftFibrations O.hom := leftFibrations_outArrows y
  have : Quasicategory O.left := DerivedGeometry.quasicategory_of_leftFibrations hO
  let d : O.left _⦋0⦌ := SSet.yonedaEquiv (constPair (SSet.const y : Δ[0] ⟶ K))
  have hd : IsStronglyInitial d := isStronglyInitial_of_leftAnodyne (by
    simpa only [d, Equiv.symm_apply_apply] using
      leftAnodyne_constPair (SSet.const y : Δ[0] ⟶ K))
  have hd' : (SSet.const d : Δ[0] ⟶ O.left) = constPair _ :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const d)
  -- the two edges out of `x`, and their collapsed cones in the square
  let β := ι₀ ≫ σ
  let γ := endIncl 0 (Δ[1] : SSet.{u}) ≫ σ
  have hf₀ : intervalZero ≫ β = SSet.const x := hx₀
  have hf₁ : intervalOne ≫ β = SSet.const t ≫ z := hβ₁
  have hg₀ : intervalZero ≫ γ = SSet.const x := by
    rw [← hx₀, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ σ) edgeStart_endIncl_zero
  have hg₁ : intervalOne ≫ γ = SSet.const d ≫ O.hom := by
    rw [hd', constPair_hom]
    exact hγ₁
  let o : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌ :=
    (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)
  let k := σ.app _ o
  let c₁ := lift squareMax (snd (Δ[1] : SSet.{u}) Δ[1]) ≫ σ
  let c₂ := lift (snd (Δ[1] : SSet.{u}) Δ[1]) squareMax ≫ σ
  have hι₀ : ι₀ ≫ squareMax.{u} = 𝟙 _ :=
    hom_ext_interval fun _ => SSet.stdSimplex.ext _ _ fun _ => max_eq_left (Fin.zero_le _)
  have hι₁ : ι₁ ≫ squareMax.{u} = SSet.const (stdSimplex.obj₀Equiv.symm 1) :=
    hom_ext_interval fun _ => SSet.stdSimplex.ext _ _ fun _ => max_eq_right (Fin.le_last _)
  have hc₁₀ : ι₀ ≫ c₁ = β := by
    rw [← Category.assoc, comp_lift, hι₀, ι₀_snd]
    rfl
  have hc₂₀ : ι₀ ≫ c₂ = γ := by
    rw [← Category.assoc, comp_lift, hι₀, ι₀_snd]
  have hcorner : (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1))
      (SSet.const (stdSimplex.obj₀Equiv.symm 1)) : Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) =
      SSet.const o := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp <;> rfl
  have hc₁₁ : ι₁ ≫ c₁ = SSet.const k := by
    rw [← Category.assoc, comp_lift, hι₁, ι₁_snd, hcorner, const_comp]
  have hc₂₁ : ι₁ ≫ c₂ = SSet.const k := by
    rw [← Category.assoc, comp_lift, hι₁, ι₁_snd, hcorner, const_comp]
  -- the object under `t` and the object under the constant arrow
  let w := τ.app _ (stdSimplex.obj₀Equiv.symm 1)
  let ht' : Δ[0] ⊗ Δ[1] ⟶ T := snd _ _ ≫ τ
  have ht₀ : ι₀ ≫ ht' = SSet.const t := by
    rw [ι₀_snd_assoc]
    exact hτ₀
  have ht₁ : ι₁ ≫ ht' = SSet.const w := by
    rw [ι₁_snd_assoc, const_comp]
  let aA := altSlice.coconeVertexOf ht' w ht₀ ht₁
  let jd : Δ[0] ⊗ Δ[1] ⟶ O.left :=
    pullback.lift (fst _ _) (grow g) (by rw [grow_source, ← hg])
  let e : O.left _⦋0⦌ := SSet.yonedaEquiv (pullback.lift (𝟙 _) g ((Category.id_comp _).trans hg))
  have hjd₀ : ι₀ ≫ jd = SSet.const d := by
    rw [hd']
    refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    simp only [jd, constPair, Category.assoc, pullback.lift_snd, ι₀_grow, ← hg]
  have hjd₁ : ι₁ ≫ jd = SSet.const e := by
    refine SSet.yonedaEquiv.injective ((congrArg SSet.yonedaEquiv ?_).trans
      (SSet.yonedaEquiv_const e).symm)
    refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    simp only [jd, Category.assoc, pullback.lift_snd, ι₁_grow]
  have hjd : jd ≫ O.hom = toHomotopy g :=
    (pullback.lift_snd_assoc _ _ _ _).trans (grow_target g)
  let aD := altSlice.coconeVertexOf jd e hjd₀ hjd₁
  let aβ := altSlice.coconeVertexOf c₁ k hc₁₀ hc₁₁
  let aγ := altSlice.coconeVertexOf c₂ k hc₂₀ hc₂₁
  -- the legs agree on the ends and on the starts of their edges
  have hA : (altSlice.postcomp z (rfl : (SSet.const t : Δ[0] ⟶ T) ≫ z = _)).app _ aA =
      (altSlice.restrictTo intervalOne hf₁).app _ aβ := by
    rw [altSlice.postcomp_app_coconeVertexOf, LeftClass.restrictTo_coconeVertexOf]
    have he : ht' ≫ z = intervalOne ▷ Δ[1] ≫ c₁ := by
      rw [Category.assoc, ← hτ, ← Category.assoc, ← Category.assoc]
      congr 1
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp [comp_const, intervalOne_whiskerRight_squareMax]
    refine altSlice.obj_ext (congrArg (_ ≫ ·) he) ?_
    change SSet.const (z.app _ w) = SSet.const k
    congr 1
    refine (congrArg (fun φ => φ.app _ (stdSimplex.obj₀Equiv.symm 1)) hτ).symm.trans ?_
    rfl
  have hD : (altSlice.postcomp O.hom (rfl : (SSet.const d : Δ[0] ⟶ O.left) ≫ O.hom = _)).app _ aD =
      (altSlice.restrictTo intervalOne hg₁).app _ aγ := by
    rw [altSlice.postcomp_app_coconeVertexOf, LeftClass.restrictTo_coconeVertexOf]
    have he : jd ≫ O.hom = intervalOne ▷ Δ[1] ≫ c₂ := by
      rw [hjd, hgσ, ← Category.assoc, ← Category.assoc]
      congr 1
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp [comp_const, intervalOne_whiskerRight_squareMax]
    refine altSlice.obj_ext (congrArg (_ ≫ ·) he) ?_
    change SSet.const (O.hom.app _ e) = SSet.const k
    congr 1
    refine (SSet.yonedaEquiv_comp _ O.hom).symm.trans ?_
    refine (congrArg SSet.yonedaEquiv (show _ = edgeEnd ≫ ι₁ ≫ σ from ?_)).trans
      ((SSet.yonedaEquiv_comp _ _).trans ?_)
    · refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
      rw [comp_target, hgσ, ι₁_snd_assoc]
    · rw [SSet.yonedaEquiv_const]
      rfl
  have hsrc : (altSlice.restrictTo intervalZero hf₀).app _ aβ =
      (altSlice.restrictTo intervalZero hg₀).app _ aγ := by
    rw [LeftClass.restrictTo_coconeVertexOf, LeftClass.restrictTo_coconeVertexOf]
    have he : intervalZero ▷ Δ[1] ≫ c₁ = intervalZero ▷ Δ[1] ≫ c₂ := by
      simp only [c₁, c₂, ← Category.assoc, comp_lift, intervalZero_whiskerRight_squareMax,
        whiskerRight_snd]
    exact altSlice.obj_ext (congrArg (_ ≫ ·) he) rfl
  let lA : Δ[0] ⟶ gluing.legObjects z hf₁ := pullback.lift (SSet.const aA) (SSet.const aβ)
    ((const_comp _ _).trans ((congrArg SSet.const hA).trans (const_comp _ _).symm))
  let lD : Δ[0] ⟶ gluing.legObjects O.hom hg₁ := pullback.lift (SSet.const aD) (SSet.const aγ)
    ((const_comp _ _).trans ((congrArg SSet.const hD).trans (const_comp _ _).symm))
  let p : Δ[0] ⟶ gluing.pairs hf₀ hf₁ hg₀ hg₁ := pullback.lift lA lD (by
    simp only [lA, lD, gluing.legSource, pullback.lift_snd_assoc]
    exact (const_comp _ _).trans ((congrArg SSet.const hsrc).trans (const_comp _ _).symm))
  -- the pair is read as the pushout cocone in the base
  let hP : IsPushout intervalZero.{u} intervalZero.{u} horn₂₀.ι₀₁ horn₂₀.ι₀₂ := by
    simpa only [stdSimplex.δ_one_eq_const] using horn₂₀.isPushout.{u}
  let φ := hP.isoPushout.inv
  let hS : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ S := spanCollapse ≫ σ ≫ v
  obtain ⟨hS₁, hS₂⟩ := hu
  have hl₁ : horn₂₀.ι₀₁.{u} ▷ Δ[1] ≫ hS = c₁ ≫ v := by
    rw [← Category.assoc, ι₀₁_spanCollapse, Category.assoc]
  have hl₂ : horn₂₀.ι₀₂.{u} ▷ Δ[1] ≫ hS = c₂ ≫ v := by
    rw [← Category.assoc, ι₀₂_spanCollapse, Category.assoc]
  have hφ : φ ≫ ι₀ ≫ hS = gluing.span v hf₀ hg₀ := by
    refine pushout.hom_ext ?_ ?_
    · rw [hP.inl_isoPushout_inv_assoc, pushout.inl_desc, ← ι₀_comp_assoc, hl₁, reassoc_of% hc₁₀]
    · rw [hP.inr_isoPushout_inv_assoc, pushout.inr_desc, ← ι₀_comp_assoc, hl₂, reassoc_of% hc₂₀]
  let C := altSlice.coconeVertexOf hS ((σ ≫ v).app _ o) rfl hS₁
  have hC : IsStronglyInitial ((altSlice.restrictTo φ hφ).app _ C) := by
    have := altSlice.isIso_restrictTo φ hφ
    exact (isStronglyInitial_app_iff_of_isIso _ _).2 hS₂
  have hpc : p ≫ gluing.pairCylinder v hf₀ hf₁ hg₀ hg₁ =
      SSet.const ((altSlice.restrictTo φ hφ).app _ C) := by
    refine (gluing.isPullback_span v hf₀ hg₀).hom_ext ?_ ?_
    · simp only [Category.assoc, IsPullback.lift_fst, p, lA, gluing.legCylinder,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc]
      refine (const_comp _ _).trans ((congrArg SSet.const ?_).trans (const_comp _ _).symm)
      rw [altSlice.postcomp_app_coconeVertexOf, LeftClass.restrictTo_coconeVertexOf,
        LeftClass.restrictTo_coconeVertexOf]
      have he : c₁ ≫ v = pushout.inl _ _ ▷ Δ[1] ≫ φ ▷ Δ[1] ≫ hS := by
        rw [← comp_whiskerRight_assoc, hP.inl_isoPushout_inv, hl₁]
      exact altSlice.obj_ext (congrArg (_ ≫ ·) he) rfl
    · simp only [Category.assoc, IsPullback.lift_snd, p, lD, gluing.legCylinder,
        pullback.lift_snd_assoc]
      refine (const_comp _ _).trans ((congrArg SSet.const ?_).trans (const_comp _ _).symm)
      rw [altSlice.postcomp_app_coconeVertexOf, LeftClass.restrictTo_coconeVertexOf,
        LeftClass.restrictTo_coconeVertexOf]
      have he : c₂ ≫ v = pushout.inr _ _ ▷ Δ[1] ≫ φ ▷ Δ[1] ≫ hS := by
        rw [← comp_whiskerRight_assoc, hP.inr_isoPushout_inv, hl₂]
      exact altSlice.obj_ext (congrArg (_ ≫ ·) he) rfl
  have hp : IsStronglyInitial (SSet.yonedaEquiv p) := by
    refine (isStronglyInitial_app_iff_of_trivialFibration
      (gluing.trivialFibrations_pairCylinder v hf₀ hf₁ hg₀ hg₁ hz hv
        (MorphismProperty.comp_mem (W := leftHornInclusions.{u}.rlp) _ _ hO hv) hO) _).1 ?_
    rwa [← SSet.yonedaEquiv_comp, hpc, SSet.yonedaEquiv_const]
  have hE := (isStronglyInitial_app_iff_of_trivialFibration
    (gluing.trivialFibrations_pairVertex hf₀ hf₁ hg₀ hg₁ hO ht hx hd
      (IsPullback.of_hasPullback O.hom z).flip) _).2 hp
  rw [← SSet.yonedaEquiv_comp] at hE
  convert hE using 2
  refine pullback.hom_ext ?_ ?_
  · rw [pullback.lift_fst, Category.assoc]
    refine Eq.trans ?_ (congrArg (p ≫ ·) (IsPullback.lift_snd _ _ _ _)).symm
    simp only [p, lD, gluing.legVertex, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    rw [const_comp]
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_const]
    exact (SSet.yonedaEquiv_const e).symm
  · rw [pullback.lift_snd, Category.assoc]
    refine Eq.trans ?_ (congrArg (p ≫ ·) (IsPullback.lift_fst _ _ _ _)).symm
    simp only [p, lA, gluing.legVertex, pullback.lift_fst_assoc]
    rw [const_comp, const_comp]
    exact congrArg SSet.const (SSet.yonedaEquiv_const w).symm

/-- **Initial arrows from pushout squares.**  The square lifts, and its right side with the end of
its top is initial in the comma of `z` under `y`. -/
theorem exists_initialArrow_of_pushoutSquare [Quasicategory S] {v : K ⟶ S}
    (hv : SSet.leftFibrations v)
    {x : K _⦋0⦌} (hx : IsStronglyInitial x) {z : T ⟶ K} (hz : SSet.leftFibrations (z ≫ v))
    {t : T _⦋0⦌} (ht : IsStronglyInitial t) (β : (Δ[1] : SSet.{u}) ⟶ K)
    (hβ₀ : edgeStart ≫ β = SSet.const x) (hβ₁ : edgeEnd ≫ β = SSet.const t ≫ z) (y : K _⦋0⦌)
    (γ : (Δ[1] : SSet.{u}) ⟶ K) (hγ₀ : edgeStart ≫ γ = SSet.const x)
    (hγ₁ : edgeEnd ≫ γ = SSet.const y) (u : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S)
    (hu₀ : ι₀ ≫ u = β ≫ v) (hu₁ : endIncl 0 (Δ[1] : SSet.{u}) ≫ u = γ ≫ v)
    (hu : IsColimitCocone (spanCollapse ≫ u)
      (u.app _ (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1))) :
    ∃ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K) (τ : (Δ[1] : SSet.{u}) ⟶ T),
      σ ≫ v = u ∧ ι₀ ≫ σ = β ∧ endIncl 1 (Δ[1] : SSet.{u}) ≫ σ = τ ≫ z ∧
      edgeStart ≫ τ = SSet.const t ∧
      ∃ (g : Δ[0] ⟶ (ihom Δ[1]).obj K) (hg : SSet.const y = g ≫ source K)
        (hw : g ≫ target K = (edgeEnd ≫ τ) ≫ z),
        lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ toHomotopy g = ι₁ ≫ σ ∧
        SSet.leftAnodyne (pullback.lift (pullback.lift (𝟙 _) g ((Category.id_comp _).trans hg))
          (edgeEnd ≫ τ) ((pullback.lift_snd_assoc _ _ _ _).trans hw) :
            Δ[0] ⟶ pullback (outArrows (SSet.const y : Δ[0] ⟶ K)).hom z) := by
  obtain ⟨σ, τ, rfl, rfl, rfl, hσ₁, hτ₀⟩ :=
    exists_square_lift hv hz t β γ (hγ₀.trans hβ₀.symm) hβ₁ u hu₀ hu₁
  let g : Δ[0] ⟶ (ihom Δ[1]).obj K := toArrows (snd _ _ ≫ ι₁ ≫ σ)
  have hg : SSet.const y = g ≫ source K := by
    rw [comp_source, toHomotopy_toArrows, ι₀_snd_assoc, ← hγ₁, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ σ) edgeStart_ι₁.symm
  have hw : g ≫ target K = (edgeEnd ≫ τ) ≫ z := by
    rw [comp_target, toHomotopy_toArrows, ι₁_snd_assoc, Category.assoc, ← hσ₁, ← Category.assoc,
      ← Category.assoc]
    exact congrArg (· ≫ σ) edgeEnd_endIncl_one.symm
  refine ⟨σ, τ, rfl, rfl, hσ₁, hτ₀, g, hg, hw, by rw [toHomotopy_toArrows, lift_snd_assoc,
    Category.id_comp], ?_⟩
  simpa only [Equiv.symm_apply_apply] using (isStronglyInitial_of_pushoutSquare hv hx hz ht σ τ
    hβ₀ hβ₁ hγ₁ hσ₁ hτ₀ hu g (toHomotopy_toArrows _) hg hw).leftAnodyne

end InfinityCat.MarkedPair
