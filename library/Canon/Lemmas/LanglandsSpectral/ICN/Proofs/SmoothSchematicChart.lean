import Canon.DerivedGeometry.IntegralTransform
import Canon.DerivedGeometry.SchematicMap
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.GenericAtlas
import Canon.Lemmas.FurtherNotions.DerivedSchemes.AffineSchematic

/-!
# Smooth separated schematic maps from one chart of the target

Let `f : V ⟶ X` be a map of derived stacks and `x` a chart of `X` such that every point of `X` has,
after an étale covering, a map from it.  If the base change of the path replacement of `f` to the
chart is the affine of a discrete algebra smooth over the chart, then `f` is affine with smooth
base changes, so smooth, schematic and separated.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 3.3.

## Main results

* `LanglandsSpectral.isAffineMorphismWith_incl`: the constant paths are affine and smooth.
* `LanglandsSpectral.isSmoothSchematic_of_isAffineMorphismWith`: affine smooth maps are smooth
  schematic and separated.
* `LanglandsSpectral.isAffineMorphismWith_of_chart`: affine smooth maps from a chart.
* `LanglandsSpectral.isSmoothSchematic_isSeparatedMap_of_chart`: the criterion.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat
open MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {V X : DerivedGeometry.Prestack k}

attribute [local instance] DivisionRing.toRatAlgebra

/-- A section of a trivial fibration is affine with smooth base changes. -/
theorem isAffineMorphismWith_section {B Y Z : SSet.{u + 1}} {q : Z ⟶ B}
    {S : Set (B _⦋1⦌)}
    (hcomp : ∀ σ : B _⦋2⦌, B.δ 2 σ ∈ S → B.δ 0 σ ∈ S → B.δ 1 σ ∈ S)
    (hinv : ∀ {a b : B _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → e.edge ∈ S)
    [Quasicategory B] [Quasicategory Y] (hq : leftFibrations q) {t : Z ⟶ Y}
    (ht : trivialFibrations t) {σ : Y ⟶ Z} (hσ : σ ≫ t = 𝟙 Y) (hσq : leftFibrations (σ ≫ q)) :
    IsAffineMorphismWith q S σ := by
  have : Quasicategory Z := quasicategory_of_leftFibrations hq
  refine isAffineMorphismWith_of_forall hcomp hinv hq hσq fun z => ?_
  let τ := altSlice.forget (SSet.const z : Δ[0] ⟶ Z)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have hE := DerivedGeometry.isEquivalence_pullback_fst_of_section ht hσ hτ
  have hs := HomInitial.isStronglyInitial_identity z
  obtain ⟨v, hv⟩ := (exists_isStronglyInitial_iff_of_isEquivalence hE).2 ⟨_, hs⟩
  obtain ⟨e⟩ := hs.nonempty_edge ((pullback.fst τ σ).app _ v)
  exact ⟨_, τ, _, v, e, hτ, hs, SSet.yonedaEquiv_const z, hv,
    hinv ((e.map τ).map q)
      (((hs.isInvertibleEdge (hE.isStronglyInitial_app hv) e).map τ).map q)⟩

omit [CharZero k] in
/-- The constant paths of a map are affine with smooth base changes. -/
theorem isAffineMorphismWith_incl (f : V ⟶ X) :
    IsAffineMorphismWith (pathReplacement f).proj {e | animatedAlgebras.IsSmooth e}
      (Hom.points (pathReplacement.incl f)) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory V.points := quasicategory_of_leftFibrations V.property
  refine isAffineMorphismWith_section (t := Hom.points (fibreProduct.snd (𝟙 X) f))
    isSmooth_δ_one animatedAlgebras.isSmooth_of_isInvertibleEdge (pathReplacement f).property
    (InfinityCat.pathFibreProduct.trivialFibrations_snd_id f.hom X.property)
    (congrArg Hom.points (pathReplacement.incl_snd f)) ?_
  rw [Hom.points_proj]
  exact V.property

/-- **Affine maps with smooth base changes are smooth, schematic and separated.** -/
theorem isSmoothSchematic_of_isAffineMorphismWith (f : V ⟶ X)
    (hf : IsAffineMorphismWith X.proj {e | animatedAlgebras.IsSmooth e} (Hom.points f)) :
    IsSmoothSchematic f ∧ IsSeparatedMap f :=
  have h := FurtherNotions.isSmoothSchematic_of_isAffineMorphismWith hf
  ⟨h, h.1⟩

/-- **Affineness on one chart.** -/
theorem isAffineMorphismWith_of_chart (f : V ⟶ X) (hV : IsDerivedStack V.obj)
    (hX : IsDerivedStack X.obj) (x : DiscretePoint X.proj)
    (q : DiscretePoint
      (pullback.fst (chartMap X x.pt) (Hom.points (pathReplacement.proj f)) ≫
        chartMap X x.pt ≫ X.proj))
    (hq : IsStronglyInitial q.pt)
    (e : SSet.Edge (DiscretePoint.identity x).pt
      ((pullback.fst (chartMap X x.pt) (Hom.points (pathReplacement.proj f))).app _ q.pt))
    (he : (DiscretePoint.hom (x := DiscretePoint.identity x)
      (y := q.map (pullback.fst (chartMap X x.pt) (Hom.points (pathReplacement.proj f))) rfl)
      e).hom.toRingHom.Smooth)
    (hcov : ∀ y : X.points _⦋0⦌, ∃ (y' : X.points _⦋0⦌) (c : SSet.Edge y y'),
      X.proj.app _ c.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge x.pt y')) :
    IsAffineMorphismWith X.proj {e | animatedAlgebras.IsSmooth e} (Hom.points f) := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have : Quasicategory X.points := quasicategory_of_leftFibrations X.property
  have : Quasicategory V.points := quasicategory_of_leftFibrations V.property
  let π := Hom.points (pathReplacement.proj f)
  have hπ : leftFibrations π := pathReplacement.leftFibrations_points f
  let σ := altSlice.forget (SSet.const x.pt : Δ[0] ⟶ X.points)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hσX : leftFibrations (σ ≫ X.proj) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ X.property
  have : Quasicategory (altSlice (SSet.const x.pt : Δ[0] ⟶ X.points)) :=
    quasicategory_of_leftFibrations hσ
  obtain ⟨e', he', -⟩ := DiscretePoint.exists_edge_over (x := DiscretePoint.identity x)
    (y := q.map (pullback.fst σ π) rfl) hσX e
  have hsm : animatedAlgebras.IsSmooth ((σ ≫ X.proj).app _ e'.edge) := by
    rw [he']
    exact isSmooth_discreteEdge he
  have hsq : IsAffineMorphismWith (σ ≫ X.proj) {e | animatedAlgebras.IsSmooth e}
      (pullback.fst σ π) :=
    isAffineMorphismWith_of_isSmooth hT hσX
      (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) σ π hπ)
      (HomInitial.isStronglyInitial_identity x.pt) hq e' hsm
  have hP : IsDerivedStack (pathReplacement f).obj :=
    isDerivedStack_of_rlp (fibreProduct.snd (𝟙 X) f).hom
      (InfinityCat.pathFibreProduct.trivialFibrations_snd_id f.hom X.property) hV
  have hproj := isAffineMorphismWith_isSmooth_of_covering (pathReplacement.proj f).hom hπ hP hX
    fun y => by
      obtain ⟨y', c, hc, ⟨d⟩⟩ := hcov y
      obtain ⟨a, ha, -⟩ := exists_slicePointEdge_eq d
      exact ⟨y', c, hc, _, σ, hσ, ⟨a, ha⟩, hsq⟩
  have hall := IsAffineMorphismWith.comp isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge X.property (pathReplacement f).property
    (Hom.points_proj (pathReplacement.proj f))
    (isAffineMorphismWith_incl f) hproj
  rwa [show Hom.points (pathReplacement.incl f) ≫ Hom.points (pathReplacement.proj f) = Hom.points f
    from congrArg Hom.points (pathReplacement.incl_proj f)] at hall

/-- **The criterion on one chart.** -/
theorem isSmoothSchematic_isSeparatedMap_of_chart (f : V ⟶ X) (hV : IsDerivedStack V.obj)
    (hX : IsDerivedStack X.obj) (x : DiscretePoint X.proj)
    (q : DiscretePoint
      (pullback.fst (chartMap X x.pt) (Hom.points (pathReplacement.proj f)) ≫
        chartMap X x.pt ≫ X.proj))
    (hq : IsStronglyInitial q.pt)
    (e : SSet.Edge (DiscretePoint.identity x).pt
      ((pullback.fst (chartMap X x.pt) (Hom.points (pathReplacement.proj f))).app _ q.pt))
    (he : (DiscretePoint.hom (x := DiscretePoint.identity x)
      (y := q.map (pullback.fst (chartMap X x.pt) (Hom.points (pathReplacement.proj f))) rfl)
      e).hom.toRingHom.Smooth)
    (hcov : ∀ y : X.points _⦋0⦌, ∃ (y' : X.points _⦋0⦌) (c : SSet.Edge y y'),
      X.proj.app _ c.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge x.pt y')) :
    IsSmoothSchematic f ∧ IsSeparatedMap f :=
  isSmoothSchematic_of_isAffineMorphismWith f
    (isAffineMorphismWith_of_chart f hV hX x q hq e he hcov)

end LanglandsSpectral

end
