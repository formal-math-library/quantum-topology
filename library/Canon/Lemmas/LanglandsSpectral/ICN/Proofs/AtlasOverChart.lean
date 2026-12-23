import Canon.Lemmas.DerivedGeometry.ArtinStack.SmoothAtlas
import Canon.Lemmas.DerivedGeometry.SmoothPoints.CommonRefinement
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.SmoothSchematicChart

/-!
# Atlases pulled back from one chart

Let `x` be a smooth chart of `X` reaching every point after an étale covering and let `f : V ⟶ X`
be a map of derived stacks whose base change to the chart is the affine of an algebra smooth over
the chart. That affine is a chart of `V` of the same kind, so `V` is a smooth Artin stack, and it
maps to every point of `V` whose image the chart `x` maps to.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 4.1.

## Main results

* `LanglandsSpectral.isArtinStack_over_chart`
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {V X : DerivedGeometry.Prestack k}

attribute [local instance] DivisionRing.toRatAlgebra

/-- **The chart pulled back along an affine smooth map.** -/
theorem isArtinStack_over_chart (f : V ⟶ X) (hV : IsDerivedStack V.obj) (x : DiscretePoint X.proj)
    [Algebra.Smooth k x.R] (hx : IsSmoothPoint X x.pt)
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
    IsArtinStack V ∧ IsSmoothStack V ∧ ∃ y : DiscretePoint V.proj, Algebra.Smooth k y.R ∧
      IsSmoothAtlas V (fun _ : PUnit.{u + 2} => y.pt) ∧
      (∀ z : V.points _⦋0⦌, ∃ (z' : V.points _⦋0⦌) (c : SSet.Edge z z'),
        V.proj.app _ c.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge y.pt z')) ∧
      ∀ z : V.points _⦋0⦌, Nonempty (SSet.Edge x.pt ((Hom.points f).app _ z)) →
        Nonempty (SSet.Edge y.pt z) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory X.points := quasicategory_of_leftFibrations X.property
  have : Quasicategory V.points := quasicategory_of_leftFibrations V.property
  let σ := chartMap X x.pt
  let π := Hom.points (pathReplacement.proj f)
  have hπ : leftFibrations π := pathReplacement.leftFibrations_points f
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  let t := fibreProduct.snd (𝟙 X) f
  have htr : trivialFibrations (Hom.points t) :=
    InfinityCat.pathFibreProduct.trivialFibrations_snd_id f.hom X.property
  have hπX : π ≫ X.proj = (pathReplacement f).proj := Hom.points_proj (pathReplacement.proj f)
  have htV : Hom.points t ≫ V.proj = (pathReplacement f).proj := Hom.points_proj t
  have : Quasicategory (pathReplacement f).points :=
    quasicategory_of_leftFibrations (pathReplacement f).property
  have : Quasicategory (altSlice (SSet.const x.pt : Δ[0] ⟶ X.points)) :=
    quasicategory_of_leftFibrations hσ
  have hsnd : leftFibrations (pullback.snd σ π) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) σ π hσ
  have : Quasicategory (pullback σ π : SSet.{u + 1}) := quasicategory_of_leftFibrations hsnd
  let v : (pathReplacement f).points _⦋0⦌ := (pullback.snd σ π).app _ q.pt
  have hv : IsSmoothPoint (pathReplacement f) v :=
    IsAffineMorphismWith.of_isStronglyInitial isSmooth_δ_one
      animatedAlgebras.isSmooth_of_isInvertibleEdge (pathReplacement f).property
      (IsAffineMorphismWith.of_isPullback isSmooth_δ_one
        animatedAlgebras.isSmooth_of_isInvertibleEdge X.property hπX hx
        (IsPullback.of_hasPullback σ π) hπ)
      hsnd (altSlice.leftFibrations_forget _) hq (HomInitial.isStronglyInitial_identity v)
      (SSet.yonedaEquiv_const v)
  let y : DiscretePoint V.proj := ⟨(Hom.points t).app _ v, q.R, by
    refine (congrArg (fun m => m.app (op ⦋0⦌) v) (htV.trans hπX.symm)).trans ?_
    refine Eq.trans ?_ q.over
    exact (congrArg (fun m => m.app (op ⦋0⦌) q.pt)
      ((reassoc_of% (pullback.condition (f := σ) (g := π))) X.proj)).symm⟩
  have key : ∀ {A B : CommAlgCat.{u} k} (φ : A ⟶ B), Algebra.Smooth k A →
      φ.hom.toRingHom.Smooth → Algebra.Smooth k B := fun {A B} φ hA hφ => by
    algebraize [φ.hom.toRingHom]
    have : IsScalarTower k A B := .of_algebraMap_eq fun r => (φ.hom.commutes r).symm
    exact Algebra.Smooth.comp k A B
  have hyR : Algebra.Smooth k y.R := key _ ‹Algebra.Smooth k x.R› he
  have hedge : ∀ z : (pathReplacement f).points _⦋0⦌, SSet.Edge x.pt (π.app _ z) →
      Nonempty (SSet.Edge y.pt ((Hom.points t).app _ z)) := fun z d => by
    obtain ⟨a, ha, -⟩ := exists_slicePointEdge_eq d
    obtain ⟨p, -, hp⟩ := SSet.exists_pullback_vertex σ π a z ha
    obtain ⟨g⟩ := hq.nonempty_edge p
    exact ⟨((g.map (pullback.snd σ π)).map (Hom.points t)).ofEq rfl
      (congrArg ((Hom.points t).app _) hp)⟩
  have hcovV : ∀ z : V.points _⦋0⦌, ∃ (z' : V.points _⦋0⦌) (c : SSet.Edge z z'),
      V.proj.app _ c.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge y.pt z') := by
    intro z
    let z₁ := (Hom.points (pathReplacement.incl f)).app _ z
    obtain ⟨w, c, hc, ⟨d⟩⟩ := hcov (π.app _ z₁)
    obtain ⟨z₂, c', hz₂, hc'⟩ := hπ.exists_edge_lift z₁ c
    have hz : (Hom.points t).app _ z₁ = z :=
      congrArg (fun m => (Hom.points m).app (op ⦋0⦌) z) (pathReplacement.incl_snd f)
    refine ⟨_, (c'.map (Hom.points t)).ofEq hz rfl, ?_, hedge z₂ (d.ofEq rfl hz₂.symm)⟩
    have hcV : V.proj.app _ ((Hom.points t).app _ c'.edge) = X.proj.app _ (π.app _ c'.edge) :=
      congrArg (fun m => m.app (op ⦋1⦌) c'.edge) (htV.trans hπX.symm)
    change V.proj.app _ ((Hom.points t).app _ c'.edge) ∈ _
    rw [hcV, hc']
    exact hc
  have hatlas : IsSmoothAtlas V fun _ : PUnit.{u + 2} => y.pt := by
    refine ⟨fun _ => IsSmoothPoint.app_of_isEquivalence t.hom
      (InfinityCat.isEquivalence_of_trivialFibration (Hom.points t) fun n =>
        htr _ (inferInstanceAs (Mono _))) hv,
      fun z P => ?_⟩
    obtain ⟨z', c, hc, ⟨d⟩⟩ := hcovV z
    have h := (animatedAlgebras.homEquiv_map_piZero_iff (P := fun g => g.FaithfullyFlat)
      RingHom.FaithfullyFlat.respectsIso (c.map V.proj)).2 hc.2.2
    exact ⟨⟨⟩, z', c, d, ((RingHom.FaithfullyFlat.iff_flat_and_comap_surjective).1 h).2 P⟩
  have hA : IsArtinStack V := ⟨hV, hasAffineDiagonal_of_covering_chart hV
    (fun z => ((hatlas.1 ⟨⟩).exists_initial z).imp fun _ h => h.1) hcovV, _, inferInstance, _, hatlas⟩
  exact ⟨hA, hA.isSmoothStack_of_discretePoint y hatlas, y, hyR, hatlas, hcovV, fun z ⟨d⟩ => (hedge ((Hom.points (pathReplacement.incl f)).app _ z)
      (d.ofEq rfl (congrArg (fun m => (Hom.points m).app (op ⦋0⦌) z)
        (pathReplacement.incl_proj f)).symm)).map
      (·.ofEq rfl (congrArg (fun m => (Hom.points m).app (op ⦋0⦌) z)
        (pathReplacement.incl_snd f)))⟩

end LanglandsSpectral

end
