import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedFamilies
import Canon.Bridge.Proofs.InfinityCat.Presheaves.UniversalInitial
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.PullbackNaturalEquivalence
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.FurtherNotions.MappingSpectrum.RelativeInnerHom
import Canon.Lemmas.SatakeTheory.IndCompletion.ClassifiedFibration

/-!
# The underlying spaces of a relative inner Hom

Let `a : U × C ⟶ C` be an action with a unit `S`, so that `a (S, -)` is naturally equivalent to the
identity, and let `S` corepresent a functor `G : U ⟶ Spaces`.  If `m` is the relative inner Hom of
`a`, then the maps from `S` to `m (c, d)` are the maps from `c` to `d`, so the spaces `G (m (c, d))`
form a mapping space functor of `C`.  For spectra and the sphere, `G` is `Ω^∞`.

See more: Gaitsgory–Rozenblyum, Chapter 1, Section 3.6.1.

## Main results

* `FurtherNotions.isClassifiedBySpaces_of_isUniversalArrow`: the maps out of a corepresenting object.
* `FurtherNotions.isClassifiedBySpaces_of_isRelativeInnerHom`: the theorem.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet

noncomputable section

namespace FurtherNotions

open InfinityFoundations InfinityCat

variable {U C : SSet.{w + 1}} [Quasicategory U]

/-- The maps out of `x` are classified by a functor to spaces with a universal arrow from the
point to its value at `x`. -/
theorem isClassifiedBySpaces_of_isUniversalArrow {G : U ⟶ kanComplexNerve.{w}} {x : U _⦋0⦌}
    {e : SSet.Edge kanComplexNerve.point.{w} (G.app _ x)} (he : IsUniversalArrow G e) :
    IsClassifiedBySpaces
      (pullback.snd U.twistedDiagonal (lift (SSet.const (opObjEquiv.symm x)) (𝟙 U))) G := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  let g : U ⟶ U.op ⊗ U := lift (SSet.const (opObjEquiv.symm x)) (𝟙 U)
  have hp : leftFibrations (pullback.snd U.twistedDiagonal g) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _)
      (TwistedArrow.leftFibrations_twistedDiagonal U)
  have hg : (SSet.const x : (Δ[0] : SSet.{w + 1}) ⟶ U) ≫ g =
      SSet.const ((opObjEquiv.symm x, x) : (U.op ⊗ U) _⦋0⦌) :=
    (const_comp x g).trans (congrArg SSet.const (Prod.ext (SSet.const_app_vertex _ _) rfl))
  let u : (Δ[0] : SSet.{w + 1}) ⟶ pullback U.twistedDiagonal g :=
    pullback.lift (SSet.const (TwistedArrow.idArrow x)) (SSet.const x) (by
      rw [hg, const_comp]
      exact congrArg SSet.const (TwistedArrow.twistedDiagonal_idArrow x))
  have ha : IsPullback g (stdSimplex.isTerminalObj₀.from U) (fst U.op U)
      (SSet.const (opObjEquiv.symm x)) :=
    IsPullback.mk' (by rw [lift_fst, SSet.comp_const])
      (fun Z φ φ' h _ ↦ by simpa [g] using congrArg (· ≫ snd _ _) h)
      fun Z b t h ↦ ⟨b ≫ snd _ _, CartesianMonoidalCategory.hom_ext _ _
        (by simp [g, h, SSet.comp_const]) (by simp [g]), stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hu : IsStronglyInitial (SSet.yonedaEquiv u) :=
    TwistedArrow.isStronglyInitial_of_isPullback_source (c := opObjEquiv.symm x)
      (t := stdSimplex.isTerminalObj₀.from _)
      (by simpa [stdSimplex.isTerminalObj₀.comp_from] using
        (IsPullback.of_hasPullback U.twistedDiagonal g).paste_vert ha)
      (by rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]; rfl)
  -- the point of the value at `x`
  let H : (Δ[0] : SSet.{w + 1}) ⊗ Δ[1] ⟶ kanComplexNerve.{w} :=
    snd _ _ ≫ SSet.yonedaEquiv.symm e.edge
  have hH₀ : ι₀ ≫ H = SSet.const kanComplexNerve.point.{w} := ι₀_snd_edge e _
  let v : (Δ[0] : SSet.{w + 1}) ⟶ altSliceUnder kanComplexNerve.point.{w} := altSliceUnder.mk H hH₀
  let y : (Δ[0] : SSet.{w + 1}) ⟶ classifiedFibration G := pullback.lift (SSet.const x) v (by
    rw [const_comp, ← ι₁_snd_edge e]
    exact (altSliceUnder.mk_forget H hH₀).symm)
  let t : classifiedFibration G ⟶ altSliceUnder kanComplexNerve.point.{w} := pullback.snd _ _
  have hyG : y ≫ classifiedFibration.proj G = SSet.const x := pullback.lift_fst _ _ _
  have hyt : y ≫ t = v := pullback.lift_snd _ _ _
  have hy : (classifiedFibration.proj G).app _ (SSet.yonedaEquiv y) = x := by
    rw [← SSet.yonedaEquiv_comp, hyG, SSet.yonedaEquiv_const]
  refine ⟨hp, (SatakeTheory.ClassifiedFibration.exists_isEquivalenceOver_iff hp
    (leftFibrations_classifiedFibration_proj G) hu).2 ⟨SSet.yonedaEquiv y, ?_, ?_⟩⟩
  · rw [hy, ← SSet.yonedaEquiv_comp, pullback.lift_snd, SSet.yonedaEquiv_const]
  · have key : ∀ (z : U _⦋0⦌) (hz : z = x),
        IsUniversalArrow G (e.ofEq rfl (congrArg (G.app _) hz.symm)) := by
      rintro _ rfl
      exact he
    refine InfinityCat.isStronglyInitial_of_isUniversalArrow
      (IsPullback.of_hasPullback G pointedSpacesProjection).flip ?_ (key _ hy)
    change e.edge = SSet.yonedaEquiv (lift (SSet.const (SSet.yonedaEquiv y)) (𝟙 Δ[1]) ≫
      altSlice.family t)
    have hc : lift (SSet.const (SSet.yonedaEquiv y)) (𝟙 (Δ[1] : SSet.{w + 1})) =
        lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ y ▷ Δ[1] := by
      rw [lift_whiskerRight]
      refine congrArg (lift · (𝟙 _)) ((comp_const _ _).symm.trans
        (congrArg (stdSimplex.isTerminalObj₀.from _ ≫ ·) ?_))
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    rw [hc, Category.assoc, ← altSlice.family_comp, hyt, altSliceUnder.family_mk, lift_snd_assoc,
      Category.id_comp, Equiv.apply_symm_apply]

/-- **The underlying spaces of the relative inner Hom of an action with unit.**  If the unit
corepresents `G : U ⟶ Spaces`, the values of `G` on the relative inner Hom form a mapping space
functor. -/
theorem isClassifiedBySpaces_of_isRelativeInnerHom [Quasicategory C] {a : U ⊗ C ⟶ C}
    {m : C.op ⊗ C ⟶ U} (hm : IsRelativeInnerHom a m) {S : U _⦋0⦌}
    (hS : AreNaturallyEquivalent (lift (SSet.const S) (𝟙 C) ≫ a) (𝟙 C))
    {G : U ⟶ kanComplexNerve.{w}} {e : SSet.Edge kanComplexNerve.point.{w} (G.app _ S)}
    (he : IsUniversalArrow G e) : IsClassifiedBySpaces C.twistedDiagonal (m ≫ G) := by
  obtain ⟨χ, hχ⟩ := hm
  let i : C ⟶ U ⊗ C := lift (SSet.const S) (𝟙 C)
  let κ : C.op ⊗ C ⟶ (U ⊗ C).op ⊗ C := opFunctor.map i ▷ C
  have hl : ∀ {B X : SSet.{w + 1}} [Quasicategory X] (n : B ⟶ X.op ⊗ X),
      leftFibrations (pullback.snd X.twistedDiagonal n) := fun n =>
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _)
      (TwistedArrow.leftFibrations_twistedDiagonal _)
  have hC : leftFibrations C.twistedDiagonal := TwistedArrow.leftFibrations_twistedDiagonal C
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory (C.op ⊗ C) := quasicategory_tensor
  -- the maps out of the values of the action of the unit
  obtain ⟨e₁, he₁, -⟩ :=
    hC.isCoCartesianFibration.exists_isEquivalenceOver_of_areNaturallyEquivalent
      (c₀ := 𝟙 _) (c₁ := opFunctor.map (i ≫ a) ▷ C)
      (by simpa using hS.op.whiskerRight C)
      (IsPullback.of_horiz_isIso (fst := 𝟙 _) (snd := C.twistedDiagonal) ⟨by simp⟩)
      (IsPullback.of_hasPullback _ _)
  -- the maps out of the unit
  obtain ⟨e₂, he₂⟩ := hχ.exists_of_isPullback (hl _) (hl _)
    (isPullback_map_snd C.twistedDiagonal κ (m' := opFunctor.map (i ≫ a) ▷ C)
      (by rw [Functor.map_comp, comp_whiskerRight]))
    (isPullback_map_snd U.twistedDiagonal κ (m' := lift (SSet.const (opObjEquiv.symm S)) m) (by
      rw [relativeHomEnds, comp_lift, whiskerRight_fst_assoc, ← Functor.map_comp, lift_fst,
        opFunctor_map_const, comp_const, ← comp_whiskerRight_assoc, ← Functor.map_comp, lift_snd,
        opFunctor.map_id, id_whiskerRight, Category.id_comp]))
  obtain ⟨-, e₃, he₃⟩ := (isClassifiedBySpaces_of_isUniversalArrow he).comp
    (isPullback_map_snd U.twistedDiagonal m (m' := lift (SSet.const (opObjEquiv.symm S)) m) (by
      rw [comp_lift, comp_const, Category.comp_id]))
  exact ⟨hC, _, (he₁.trans_of_leftFibrations hC (hl _) he₂).trans_of_leftFibrations hC
    (leftFibrations_classifiedFibration_proj _) he₃⟩

end FurtherNotions
