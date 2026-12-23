import Canon.Lemmas.InfinityCat.PointwiseAdjoint.AffineBase
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.CartesianPoint
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.UniversalPairs
import Canon.Lemmas.LanglandsSpectral.SL.StructureArrows

/-!
# Arrows into a pushforward of a unit

Let `p : E ⟶ D` be an inner fibration with a section `s`, let `h : T ⟶ K` be a map over `D` and
`C` a family of `p` over `K` with a structure map of `h`, a family of arrows
`C (h t) ⟶ s (v (h t))`.
If a point of a comma of `h` is initial and the composite `C y ⟶ C (h t) ⟶ s (v (h t))` at it is
Cartesian, composition with it identifies the arrows `B ⟶ C` at `y` with the arrows into `s` out
of the comma, for every coCartesian family `B`.

## Main definitions and results

* `LanglandsSpectral.StructureArrows.HasCartesianComposites`: the condition at a point.
* `LanglandsSpectral.StructureArrows.isWeakEquivalence_pairsPush_outArrows_of_hasCartesianComposites`:
  the identification at a point.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral.StructureArrows

variable {E D K T : SSet.{u}} {p : E ⟶ D} {s : D ⟶ E} {v : K ⟶ D} {B C : K ⟶ E} {h : T ⟶ K}

/-- A structure map read on the points under `y`: an arrow from `y` to `h t`, with the arrow of
the structure map at `t`. -/
def structureUnder (mC : T ⟶ sectionArrows p C (v ≫ s))
    (hmC : mC ≫ sectionArrows.proj p C (v ≫ s) = h) (y : K _⦋0⦌) :
    underObjects h y ⟶ arrowsUnder p s v C y :=
  pullback.lift (underObjects.base h y ≫ mC) (underObjects.toArrowsUnder h y) (by
    rw [Category.assoc, hmC]
    exact (underObjects.isPullback_toArrowsUnder h y).w.symm)

/-- Every composite at a point is Cartesian. -/
def HasCartesianComposites {y : K _⦋0⦌} (c : (Δ[0] : SSet.{u}) ⟶ arrowsUnder p s v C y) : Prop :=
  ∀ π : (Δ[0] : SSet.{u}) ⊗ Δ[2] ⟶ E, IsComposite c π → SSet.IsCartesianEdge p
    (SSet.yonedaEquiv
      (lift (stdSimplex.isTerminalObj₀.from _) (stdSimplex.δ (1 : Fin 3)) ≫ π))

/-- The two sides of a composite read on the interval. -/
theorem lift_δ_comp {X : SSet.{u}} (i : Fin 3) (π : (Δ[0] : SSet.{u}) ⊗ Δ[2] ⟶ X) :
    stdSimplex.δ i ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ π =
      lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ Δ[0] ◁ stdSimplex.δ i ≫ π := by
  rw [← Category.assoc, lift_whiskerLeft_assoc, Category.id_comp, comp_lift, Category.comp_id,
    stdSimplex.isTerminalObj₀.comp_from]

/-- **The criterion at a point with Cartesian composites.**  A map out of pairs that composes
with the structure map is an equivalence on the arrows out of `y`. -/
theorem isWeakEquivalence_pairsPush_outArrows_of_hasCartesianComposites [InnerFibration p]
    (hs : s ≫ p = 𝟙 D) (hB : B ≫ p = v) (hC : C ≫ p = v)
    (hBc : ∀ e : K _⦋1⦌, IsCoCartesianEdge p (B.app _ e))
    (mC : T ⟶ sectionArrows p C (v ≫ s)) (hmC : mC ≫ sectionArrows.proj p C (v ≫ s) = h)
    {a' N : T ⟶ E} (ha' : h ≫ B = a') (hN : h ≫ v ≫ s = N)
    (c : pullback (sectionArrows.proj p B C) h ⟶ sectionArrows p a' N)
    (hc : c ≫ sectionArrows.proj p a' N = pullback.snd _ h)
    {P : pullback (sectionArrows.proj p B C) h ⊗ Δ[2] ⟶ E}
    (hPq : P ≫ p = fst _ _ ≫ pullback.snd _ h ≫ h ≫ v)
    (hP₂ : _ ◁ stdSimplex.δ 2 ≫ P =
      (β_ _ Δ[1]).hom ≫ sectionArrows.arrow (pullback.fst (sectionArrows.proj p B C) h))
    (hP₀ : _ ◁ stdSimplex.δ 0 ≫ P =
      pullback.snd (sectionArrows.proj p B C) h ▷ Δ[1] ≫ (β_ T Δ[1]).hom ≫
        sectionArrows.arrow mC)
    (hP₁ : _ ◁ stdSimplex.δ 1 ≫ P = (β_ _ Δ[1]).hom ≫ sectionArrows.arrow c) (y : K _⦋0⦌)
    (u : (Δ[0] : SSet.{u}) ⟶ underObjects h y) (hu : IsStronglyInitial (SSet.yonedaEquiv u))
    (huc : HasCartesianComposites (u ≫ structureUnder mC hmC y)) :
    HigherCat.IsWeakEquivalence (pairsPush c hc (outArrows (SSet.const y : Δ[0] ⟶ K))) := by
  subst ha' hN
  let ε : T ⊗ Δ[1] ⟶ E := (β_ T Δ[1]).hom ≫ sectionArrows.arrow mC
  have hN : ι₁ ≫ ε = h ≫ v ≫ s := by
    change endIncl 1 T ≫ sectionArrows.arrow mC = _
    rw [sectionArrows.endIncl_one_arrow, reassoc_of% hmC]
  have hm : SSet.leftFibrations (sectionArrows.proj p B C) :=
    sectionArrows.leftFibrations_proj_of_source (by rw [hB, hC]) hBc
  have hp : SSet.leftFibrations (sectionArrows.proj p (h ≫ B) (h ≫ v ≫ s)) :=
    sectionArrows.leftFibrations_proj_of_source
      (by simp only [Category.assoc, hB, hs, Category.comp_id]) fun e => by
        rw [NatTrans.comp_app_apply]
        exact hBc _
  let g : (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj K := u ≫ pullback.fst _ _
  have hg : toHomotopy g = underObjects.homotopy u := rfl
  obtain ⟨π, hπ, -, -⟩ := exists_isComposite (p := p) hC (u ≫ structureUnder mC hmC y)
  have hu₁ : (u ≫ structureUnder mC hmC y) ≫ pullback.fst _ _ =
      (u ≫ underObjects.base h y) ≫ mC := by
    rw [structureUnder, Category.assoc, pullback.lift_fst, Category.assoc]
  have hu₂ : underObjects.homotopy ((u ≫ structureUnder mC hmC y) ≫ pullback.snd _ _) =
      underObjects.homotopy u := by
    rw [structureUnder, Category.assoc, pullback.lift_snd, underObjects.homotopy_comp,
      underObjects.toArrowsUnder, underObjects.homotopy_mk, ← underObjects.homotopy_comp,
      Category.comp_id]
  have hgs : SSet.const y = g ≫ source K := by
    rw [comp_source, hg, (underObjects.homotopy_ends u).1]
  have hgt : g ≫ target K = (u ≫ underObjects.base h y) ≫ h := by
    rw [comp_target, hg, (underObjects.homotopy_ends u).2]
  refine isWeakEquivalence_pairsPush_outArrows_of_isCartesianEdge (q := p) hm hp hBc rfl hN c
    hc (by rw [hPq, hB]) hP₂ hP₀ hP₁ y g (u ≫ underObjects.base h y) hgs hgt ?_
    (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ π) ?_ ?_ ?_ ?_
  · have := isIso_underPairs h y
    convert ((isStronglyInitial_app_iff_of_isIso (underPairs h y) _).2 hu).leftAnodyne using 1
    rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
    refine pullback.hom_ext (pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_) ?_
    · simp only [underPairs, g, Category.assoc, pullback.lift_fst, pullback.lift_snd]
    · simp only [underPairs, Category.assoc, pullback.lift_snd]
  · rw [lift_δ_comp, hπ.d₂, first, hu₂, hg]
  · rw [lift_δ_comp, hπ.d₀, second, hu₁, sectionArrows.arrow_comp]
    simp only [ε, BraidedCategory.braiding_naturality_left_assoc]
  · rw [Category.assoc, hπ.comp, hu₂, hg, hB, lift_whiskerLeft_assoc, Category.id_comp]
  · rw [← Category.assoc, comp_lift, Category.comp_id, stdSimplex.isTerminalObj₀.comp_from]
    exact huc π hπ

end LanglandsSpectral.StructureArrows

end
