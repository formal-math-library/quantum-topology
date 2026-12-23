/-
Maps of left fibrations whose diagonal is an equivalence.
-/
import Canon.InfinityCat.EquivalenceOver
import Canon.InfinityCat.FibrewisePaths
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.Filtered.ColimitComparison
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.LeftStraighten.ContractibleFibres
import Canon.Lemmas.InfinityCat.UniversalMapFactor
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.TangleGeneral.Fibration.Trivial

/-!
# Maps of left fibrations whose diagonal is an equivalence

If the diagonal of `z : U ⟶ V` into its fibre product by paths with itself is an equivalence over
the base, `z` is a monomorphism of functors to spaces: its homotopy fibres over the points that it
reaches are contractible. So a map to `V` all of whose vertices are reached by `z` factors
through `z` up to homotopy.

## Main results

* `InfinityCat.pathFibreProduct.leftFibrations_snd`
* `InfinityCat.pathFibreProduct.exists_extension_snd_of_diagonal`
* `InfinityCat.pathFibreProduct.exists_comp_areNaturallyEquivalentOver_of_diagonal`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.modelCategoryQuillen HomotopicalAlgebra

noncomputable section

namespace InfinityCat.pathFibreProduct

open SSet

variable {B : SSet.{u}} {U V : Over B}

@[reassoc]
private theorem imagesOfPair_fst {X W : Over B} (f : X ⟶ V) (g : W ⟶ V) :
    imagesOfPair f g ≫ pullback.fst V.hom V.hom = pullback.fst X.hom W.hom ≫ f.left :=
  pullback.lift_fst _ _ _

@[reassoc]
private theorem imagesOfPair_snd {X W : Over B} (f : X ⟶ V) (g : W ⟶ V) :
    imagesOfPair f g ≫ pullback.snd V.hom V.hom = pullback.snd X.hom W.hom ≫ g.left :=
  pullback.lift_snd _ _ _

/-- The second projection of a fibre product by paths is a left fibration. -/
theorem leftFibrations_snd {T : Over B} (z : U ⟶ V) (g : T ⟶ V) (hU : leftFibrations U.hom)
    (hV : leftFibrations V.hom) : leftFibrations (snd z g).left :=
  MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _
    (MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) _ _ hV.leftFibrations_ends)
    (MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) _ _ hU)

/-- If the diagonal of `z` is an equivalence over the base, maps into a fibre of the second
projection of the fibre product by paths of `z` with itself extend along monomorphisms. -/
theorem exists_extension_snd_of_diagonal {z : U ⟶ V} (hU : leftFibrations U.hom)
    (hV : leftFibrations V.hom)
    (hd : IsEquivalenceOver U.hom (pathFibreProduct z z).hom (lift (𝟙 U) (𝟙 U) rfl).left)
    (x : U.left _⦋0⦌) {M N : SSet.{u}} (i : M ⟶ N) [Mono i]
    (u : M ⟶ (pathFibreProduct z z).left) (hu : u ≫ (snd z z).left = SSet.const x) :
    ∃ w : N ⟶ (pathFibreProduct z z).left, i ≫ w = u ∧ w ≫ (snd z z).left = SSet.const x := by
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  have := hU.innerFibration
  have hP : leftFibrations (pathFibreProduct z z).hom := leftFibrations_hom z z hU hU hV
  have := hP.innerFibration
  let c : (Δ[0] : SSet.{u}) ⟶ B := SSet.const (U.hom.app _ x)
  let d := SSet.pullbackFibreMap (p' := (pathFibreProduct z z).hom) (lift (𝟙 U) (𝟙 U) rfl).left hd.1 c
  let s := SSet.pullbackFibreMap (p' := U.hom) (snd z z).left (Over.w (snd z z)) c
  have hds : d ≫ s = 𝟙 _ := by
    apply pullback.hom_ext
    · refine ((Category.assoc _ _ _).trans (congrArg (d ≫ ·) (pullbackFibreMap_fst _ _ _))).trans
        ((pullbackFibreMap_fst_assoc _ _ _ _).trans ?_)
      refine (congrArg (pullback.fst U.hom c ≫ ·) ?_).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)
    · rw [Category.assoc, pullbackFibreMap_snd, pullbackFibreMap_snd, Category.id_comp]
  have hsP : IsPullback (pullback.fst (pathFibreProduct z z).hom c) s (snd z z).left
      (pullback.fst U.hom c) := by
    refine IsPullback.of_bot ?_ (pullbackFibreMap_fst _ _ _).symm (IsPullback.of_hasPullback U.hom c)
    convert IsPullback.of_hasPullback (pathFibreProduct z z).hom c using 1
    · exact pullbackFibreMap_snd _ _ _
    · exact Over.w (snd z z)
  have hs : leftFibrations s := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hsP
    (leftFibrations_snd z z hU hV)
  have hX : leftFibrations (pullback.snd U.hom c) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) _ _ hU
  have hY : leftFibrations (pullback.snd (pathFibreProduct z z).hom c) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) _ _ hP
  have : KanComplex (pullback U.hom c) :=
    have := hX.fibration_of_kanComplex
    isFibrant_of_fibration (pullback.snd U.hom c)
  have : KanComplex (pullback (pathFibreProduct z z).hom c) :=
    have := hY.fibration_of_kanComplex
    isFibrant_of_fibration (pullback.snd (pathFibreProduct z z).hom c)
  have hd' : HigherCat.IsWeakEquivalence d := (isEquivalence_iff_isWeakEquivalence d).1
    (hd.isEquivalence_baseChange (IsPullback.of_hasPullback U.hom c)
      (IsPullback.of_hasPullback (pathFibreProduct z z).hom c) (pullbackFibreMap_fst _ _ _)
      (pullbackFibreMap_snd _ _ _))
  have hs' : HigherCat.IsWeakEquivalence s :=
    hd'.of_comp_left (hds ▸ HigherCat.isWeakEquivalence_of_isIso (𝟙 _))
  have := hs.fibration_of_kanComplex
  have hlift := TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence hs' i
    (MorphismProperty.monomorphisms.infer_property _)
  let pt (Z : SSet.{u}) : Z ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from Z
  have hu' : u ≫ (pathFibreProduct z z).hom = pt _ ≫ c := by
    rw [← Over.w (snd z z), reassoc_of% hu, comp_const, const_comp]
  have hxn : ∀ Z : SSet.{u}, (SSet.const x : Z ⟶ U.left) ≫ U.hom = pt Z ≫ c := fun Z => by
    rw [comp_const, const_comp]
  have sq : CommSq (pullback.lift u (pt _) hu') i s
      (pullback.lift (SSet.const x) (pt _) (hxn _)) := ⟨by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullbackFibreMap_fst, pullback.lift_fst_assoc,
        pullback.lift_fst, hu, comp_const]
    · rw [Category.assoc, Category.assoc, pullbackFibreMap_snd, pullback.lift_snd, pullback.lift_snd]
      exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨sq.lift ≫ pullback.fst _ _, ?_, ?_⟩
  · rw [sq.fac_left_assoc, pullback.lift_fst]
  · rw [Category.assoc, ← pullbackFibreMap_fst (hφ := Over.w (snd z z)), sq.fac_right_assoc,
      pullback.lift_fst]

/-- If the diagonal of `z` is an equivalence over the base, maps into a fibre of the projection of
the fibre product by paths of `z` and `φ` over a point whose image `z` reaches extend along
monomorphisms. -/
theorem exists_extension_snd_of_mem_range [Quasicategory B] {z : U ⟶ V}
    (hU : leftFibrations U.hom) (hV : leftFibrations V.hom)
    (hd : IsEquivalenceOver U.hom (pathFibreProduct z z).hom (lift (𝟙 U) (𝟙 U) rfl).left)
    {T : Over B} {φ : T ⟶ V} {t : T.left _⦋0⦌}
    (hφ : ∃ x, z.left.app _ x = φ.left.app _ t)
    {M N : SSet.{u}} (i : M ⟶ N) [Mono i] (u : M ⟶ (pathFibreProduct z φ).left)
    (hu : u ≫ (snd z φ).left = SSet.const t) :
    ∃ w : N ⟶ (pathFibreProduct z φ).left, i ≫ w = u ∧ w ≫ (snd z φ).left = SSet.const t := by
  change M ⟶ pullback (imagesOfPair z φ) (VerticalPath.ends V.hom) at u
  change u ≫ pullback.fst _ _ ≫ pullback.snd U.hom T.hom = SSet.const t at hu
  change ∃ w : N ⟶ pullback (imagesOfPair z φ) (VerticalPath.ends V.hom),
    i ≫ w = u ∧ w ≫ pullback.fst _ _ ≫ pullback.snd U.hom T.hom = SSet.const t
  obtain ⟨x, hx⟩ := hφ
  have hb : U.hom.app _ x = T.hom.app _ t := by
    rw [← Over.w z, ← Over.w φ]
    exact congrArg (V.hom.app _) hx
  let a := u ≫ pullback.fst (imagesOfPair z φ) (VerticalPath.ends V.hom)
  have ha : a ≫ pullback.snd U.hom T.hom = SSet.const t := (Category.assoc _ _ _).trans hu
  let a' : M ⟶ pullback U.hom U.hom :=
    pullback.lift (a ≫ pullback.fst _ _) (SSet.const x) (by
      rw [Category.assoc, pullback.condition, reassoc_of% ha, const_comp, const_comp, hb])
  have ha'b : a' ≫ imagesOfPair z z =
      (u ≫ pullback.snd _ _) ≫ VerticalPath.ends V.hom := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    apply pullback.hom_ext
    · simp [a', a, imagesOfPair_fst, pullback.lift_fst_assoc]
    · simp [a', imagesOfPair_snd, pullback.lift_snd_assoc, reassoc_of% hu,
        const_comp, hx]
  obtain ⟨w, hw, hwx⟩ : ∃ w : N ⟶ pullback (imagesOfPair z z) (VerticalPath.ends V.hom),
      i ≫ w = pullback.lift a' _ ha'b ∧
        w ≫ pullback.fst _ _ ≫ pullback.snd U.hom U.hom = SSet.const x :=
    exists_extension_snd_of_diagonal hU hV hd x i (pullback.lift a' _ ha'b)
      ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _))
  let a₂ : N ⟶ pullback U.hom T.hom :=
    pullback.lift (w ≫ pullback.fst _ _ ≫ pullback.fst _ _) (SSet.const t) (by
      rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hwx, const_comp,
        const_comp, hb])
  have ha₂ : a₂ ≫ imagesOfPair z φ =
      (w ≫ pullback.snd _ _) ≫ VerticalPath.ends V.hom := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    apply pullback.hom_ext
    · simp [a₂, imagesOfPair_fst, pullback.lift_fst_assoc]
    · simp [a₂, imagesOfPair_snd, pullback.lift_snd_assoc, reassoc_of% hwx,
        const_comp, hx]
  refine ⟨pullback.lift a₂ _ ha₂, pullback.hom_ext ?_ ?_, ?_⟩
  · rw [Category.assoc, pullback.lift_fst]
    apply pullback.hom_ext
    · simp [a₂, pullback.lift_fst, pullback.lift_fst_assoc, reassoc_of% hw, a', a]
    · simp [a₂, pullback.lift_snd, comp_const, hu]
  · rw [Category.assoc, pullback.lift_snd, reassoc_of% hw, pullback.lift_snd]
  · rw [pullback.lift_fst_assoc, pullback.lift_snd]

/-- If the diagonal of `z` is an equivalence over the base, every map to its target whose
vertices are images of points of `z` factors through `z` up to natural equivalence over the
base. -/
theorem exists_comp_areNaturallyEquivalentOver_of_diagonal [Quasicategory B] {z : U ⟶ V}
    (hU : leftFibrations U.hom) (hV : leftFibrations V.hom)
    (hd : IsEquivalenceOver U.hom (pathFibreProduct z z).hom (lift (𝟙 U) (𝟙 U) rfl).left)
    {T : Over B} (φ : T ⟶ V)
    (hφ : ∀ t : T.left _⦋0⦌, ∃ x, z.left.app _ x = φ.left.app _ t) :
    ∃ ψ : T ⟶ U, AreNaturallyEquivalentOver V.hom (ψ ≫ z).left φ.left := by
  have hr := leftFibrations_snd z φ hU hV
  have htriv : (MorphismProperty.monomorphisms SSet.{u}).rlp (snd z φ).left :=
    hr.rlp_monomorphisms_of_fibres fun t n u hu =>
      exists_extension_snd_of_mem_range hU hV hd (hφ t) ∂Δ[n].ι u hu
  let i : (⊥ : T.left.Subcomplex).toSSet ⟶ T.left := (⊥ : T.left.Subcomplex).ι
  have := htriv i (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to (pathFibreProduct z φ).left) i (snd z φ).left
      (𝟙 T.left) := ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  let σ : T ⟶ pathFibreProduct z φ := Over.homMk sq.lift (by
    rw [← Over.w (snd z φ), sq.fac_right_assoc, Category.id_comp])
  have hσ : σ ≫ snd z φ = 𝟙 T := Over.OverMorphism.ext sq.fac_right
  have h₀ : ι₀ ≫ homotopy z φ = (fst z φ ≫ z).left := by
    refine (VerticalPath.comp_source V.hom _).symm.trans ?_
    have e : pullback.snd (imagesOfPair z φ) (VerticalPath.ends V.hom) ≫
        VerticalPath.source V.hom = pullback.fst _ _ ≫ pullback.fst U.hom T.hom ≫ z.left := by
      rw [← VerticalPath.ends_fst, ← pullback.condition_assoc, imagesOfPair_fst]
    exact e.trans (Category.assoc _ _ _).symm
  have h₁ : ι₁ ≫ homotopy z φ = (snd z φ ≫ φ).left := by
    refine (VerticalPath.comp_target V.hom _).symm.trans ?_
    have e : pullback.snd (imagesOfPair z φ) (VerticalPath.ends V.hom) ≫
        VerticalPath.target V.hom = pullback.fst _ _ ≫ pullback.snd U.hom T.hom ≫ φ.left := by
      rw [← VerticalPath.ends_snd, ← pullback.condition_assoc, imagesOfPair_snd]
    exact e.trans (Category.assoc _ _ _).symm
  have hh : homotopy z φ ≫ V.hom =
      CartesianMonoidalCategory.fst _ _ ≫ (fst z φ ≫ z).left ≫ V.hom := by
    have e : homotopy z φ ≫ V.hom = CartesianMonoidalCategory.fst _ _ ≫
        pullback.snd (imagesOfPair z φ) (VerticalPath.ends V.hom) ≫ VerticalPath.proj V.hom :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (VerticalPath.ev_comp V.hom)).trans
        (whiskerRight_fst_assoc _ _ _))
    refine e.trans (congrArg (_ ≫ ·) ?_)
    rw [← VerticalPath.source_comp, ← Category.assoc, VerticalPath.comp_source]
    exact congrArg (· ≫ V.hom) h₀
  refine ⟨σ ≫ fst z φ, areNaturallyEquivalentOver_of_overHomotopy hV
    (σ.left ▷ Δ[1] ≫ homotopy z φ) ?_ ?_ ?_⟩
  · exact ((ι₀_comp_assoc σ.left _).symm.trans (congrArg (σ.left ≫ ·) h₀)).trans
      (Category.assoc _ _ _).symm
  · exact ((ι₁_comp_assoc σ.left _).symm.trans (congrArg (σ.left ≫ ·) h₁)).trans
      (congrArg CommaMorphism.left
        ((Category.assoc σ _ φ).symm.trans (by rw [hσ, Category.id_comp]) : σ ≫ snd z φ ≫ φ = φ))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hh).trans ?_)
    refine (whiskerRight_fst_assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact (congrArg (σ.left ≫ ·) (Over.w _)).trans
      (Over.w σ)

end InfinityCat.pathFibreProduct

end
