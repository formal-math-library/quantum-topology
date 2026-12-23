import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.DerivedGeometry.ArtinStack
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Proofs.PathsAffine
import Canon.Lemmas.DerivedGeometry.ArtinStack.SmoothAtlas
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.QuotientDiagonal
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SmoothEdgeBaseChange
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SliceDiscretePoints
import Canon.Lemmas.InfinityCat.LocalPoints
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.AffineSmoothLocal

/-!
# An atlas from one chart of a derived stack

A point over a discrete algebra of a derived stack is a smooth atlas when every point has, after
an étale covering, a map from it and the fibre product of the chart with itself is the affine of a
discrete algebra smooth over the chart.  Then the stack is an Artin stack, and a smooth one if the
algebra of the chart is smooth over the field.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 4.1.

## Main results

* `LanglandsSpectral.isAffineMorphismWith_chartSlice`: the chart is affine and smooth.
* `LanglandsSpectral.hasAffineDiagonal_of_covering_chart`: the diagonal is affine.
* `LanglandsSpectral.isArtinStack_of_chart`: the atlas.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {W : DerivedGeometry.Prestack k}

attribute [local instance] DivisionRing.toRatAlgebra

/-- The map to a prestack from the affine of one of its points. -/
abbrev chartMap (W : DerivedGeometry.Prestack k) (y : W.points _⦋0⦌) :
    altSlice (SSet.const y : Δ[0] ⟶ W.points) ⟶ W.points :=
  altSlice.forget _

/-- The slice under a point of a derived stack is a derived stack. -/
theorem isDerivedStack_pointSlice (hW : IsDerivedStack W.obj) (y : W.points _⦋0⦌) :
    IsDerivedStack (Over.mk (altSlice.forget (SSet.const y : Δ[0] ⟶ W.points) ≫ W.proj)) := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have : Quasicategory W.obj.left := quasicategory_of_leftFibrations hW.1
  have hy : (SSet.const y : Δ[0] ⟶ W.points) ≫ W.proj = SSet.const (W.proj.app _ y) :=
    SSet.const_comp _ _
  let r : Over.mk (altSlice.forget (SSet.const y : Δ[0] ⟶ W.points) ≫ W.proj) ⟶
      (Prestack.Spec (W.proj.app _ y)).obj :=
    Over.homMk (altSlice.postcomp W.proj hy) (altSlice.postcomp_forget W.proj hy)
  exact isDerivedStack_of_rlp r (altSlice.trivialFibrations_postcomp_vertex hW.1 y hy)
    (isDerivedStack_spec hT _)

/-- **A covering chart whose self-intersection is smooth over it is affine and smooth.** -/
theorem isAffineMorphismWith_chartSlice (hW : IsDerivedStack W.obj) (x : DiscretePoint W.proj)
    (q : DiscretePoint (pullback.fst (chartMap W x.pt) (chartMap W x.pt) ≫
      chartMap W x.pt ≫ W.proj))
    (hq : IsStronglyInitial q.pt)
    (e : SSet.Edge (DiscretePoint.identity x).pt
      ((pullback.fst (chartMap W x.pt) (chartMap W x.pt)).app _ q.pt))
    (he : (DiscretePoint.hom (x := DiscretePoint.identity x)
      (y := q.map (pullback.fst (chartMap W x.pt) (chartMap W x.pt)) rfl)
      e).hom.toRingHom.Smooth)
    (hcov : ∀ y : W.points _⦋0⦌, ∃ (y' : W.points _⦋0⦌) (c : SSet.Edge y y'),
      W.proj.app _ c.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge x.pt y')) :
    IsSmoothPoint W x.pt := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have : Quasicategory W.points := quasicategory_of_leftFibrations W.property
  let σ := altSlice.forget (SSet.const x.pt : Δ[0] ⟶ W.points)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hσW : leftFibrations (σ ≫ W.proj) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ W.property
  have : Quasicategory (altSlice (SSet.const x.pt : Δ[0] ⟶ W.points)) :=
    quasicategory_of_leftFibrations hσ
  have hfst : leftFibrations (pullback.fst σ σ) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) σ σ hσ
  obtain ⟨e', he', -⟩ := DiscretePoint.exists_edge_over (x := DiscretePoint.identity x)
    (y := q.map (pullback.fst σ σ) rfl) hσW e
  have hsm : animatedAlgebras.IsSmooth ((σ ≫ W.proj).app _ e'.edge) := by
    rw [he']
    exact isSmooth_discreteEdge he
  have hsq : IsAffineMorphismWith (σ ≫ W.proj) {e | animatedAlgebras.IsSmooth e}
      (pullback.fst σ σ) :=
    isAffineMorphismWith_of_isSmooth hT hσW hfst
      (HomInitial.isStronglyInitial_identity x.pt) hq e' hsm
  exact isAffineMorphismWith_isSmooth_of_covering
    (Over.homMk σ : Over.mk (σ ≫ W.proj) ⟶ W.obj) hσ (isDerivedStack_pointSlice hW x.pt) hW
    fun y => by
      obtain ⟨y', c, hc, ⟨d⟩⟩ := hcov y
      obtain ⟨a, ha, -⟩ := exists_slicePointEdge_eq d
      exact ⟨y', c, hc, _, σ, hσ, ⟨a, ha⟩, hsq⟩

/-- **A derived stack covered by the image of one affine over it has affine diagonal.** -/
theorem hasAffineDiagonal_of_covering_chart (hW : IsDerivedStack W.obj) {x : W.points _⦋0⦌}
    (hx : IsAffineMorphism (altSlice.forget (SSet.const x : Δ[0] ⟶ W.points)))
    (hcov : ∀ y : W.points _⦋0⦌, ∃ (y' : W.points _⦋0⦌) (c : SSet.Edge y y'),
      W.proj.app _ c.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge x y')) :
    HasAffineDiagonal W.proj := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  let p := W.proj
  have hp : leftFibrations p := W.property
  have : Quasicategory W.obj.left := quasicategory_of_leftFibrations hp
  have : Quasicategory W.points := quasicategory_of_leftFibrations hp
  have : Quasicategory (pullback p p) :=
    quasicategory_of_leftFibrations (leftFibrations_diagonalObj hp)
  let σ := altSlice.forget (SSet.const x : Δ[0] ⟶ W.points)
  have hσp : leftFibrations (σ ≫ p) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (altSlice.leftFibrations_forget _) hp
  have : Quasicategory (altSlice (SSet.const x : Δ[0] ⟶ W.points)) :=
    quasicategory_of_leftFibrations (altSlice.leftFibrations_forget _)
  have : Quasicategory (Over.mk (σ ≫ p)).left :=
    quasicategory_of_leftFibrations (altSlice.leftFibrations_forget _)
  -- the points with affine slices contain those under the chart
  let P : Set (W.points _⦋0⦌) :=
    {y | IsAffineMorphism (altSlice.forget (SSet.const y : Δ[0] ⟶ W.points))}
  have hpush := animatedAlgebras.hasPushouts k
  have himage : ∀ {v y : W.points _⦋0⦌}, SSet.Edge v y → v ∈ P → y ∈ P := by
    intro v y d hv
    let τ := altSlice.forget (SSet.const v : Δ[0] ⟶ W.points)
    have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
    have hτp : leftFibrations (τ ≫ p) :=
      MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hτ hp
    have : Quasicategory (Over.mk (τ ≫ p)).left := quasicategory_of_leftFibrations hτ
    have : Quasicategory (altSlice (SSet.const v : Δ[0] ⟶ W.points)) :=
      quasicategory_of_leftFibrations hτ
    obtain ⟨a, rfl, -⟩ := exists_slicePointEdge_eq d
    obtain ⟨s, hs, -⟩ := exists_slice_vertex a
    obtain ⟨l, hl, -⟩ := exists_slice_vertex v
    exact isAffineMorphism_forget_app (X := Over.mk (τ ≫ p)) (Z := Over.mk p) hτp hp
      (Over.homMk τ) hv a (isAffineMorphism_of_isStronglyInitial hpush _ hτp
        (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
          (altSlice.leftFibrations_forget _) hτp) ⟨s, hs⟩ ⟨l, hl⟩)
  let D : Over (animatedAlgebras k : SSet.{u + 1}) := Over.mk (pullback.snd p p ≫ p)
  have hD : IsDerivedStack D := isDerivedStack_pairs hW
  refine hasAffineDiagonal_of_isAffineMorphism_ends hp (isAffineMorphism_of_locally hT
    (fun p r => AffineDescent.exists_isStronglyInitial_of_etale hT p r) hD (VerticalPath.ends p)
    hp.leftFibrations_ends (isDerivedStack_paths hW) fun z => ?_)
  obtain ⟨y', c, hc, ⟨d⟩⟩ := hcov ((pullback.snd p p).app _ z)
  obtain ⟨z', E, -, hE⟩ := SSet.leftFibrations.exists_edge_lift (q := D.hom) hD.1 z (c.map p)
  let c' := E.map (pullback.snd p p)
  have hbase : p.app _ c'.edge = p.app _ c.edge := hE
  have hz' : (pullback.snd p p).app _ z' ∈ P :=
    mem_of_cover (W := W.obj) hp (fun _ _ g => himage g) c c'
      ((animatedAlgebras k : SSet.{u + 1}).σ 1 (p.app _ c.edge))
      (SSet.δ_comp_σ_succ'_apply (i := (1 : Fin 2)) (by rfl) _)
      ((SSet.δ_comp_σ_self'_apply (i := (1 : Fin 2)) (by rfl) _).trans hbase.symm)
      (himage d hx)
  refine ⟨z', E, ?_, exists_isStronglyInitial_underObjects_ends hpush
    (exists_isStronglyInitial_slices_animatedAlgebras hT) hp z' hz'⟩
  rw [hE]
  exact hc

/-- **One chart is an atlas.** If every point has a map from the chart after an étale covering and
the self-intersection of the chart is the affine of a discrete algebra smooth over it, the stack
is an Artin stack with that chart as atlas, and it is smooth if the chart is. -/
theorem isArtinStack_of_chart (hW : IsDerivedStack W.obj) (x : DiscretePoint W.proj)
    (q : DiscretePoint (pullback.fst (chartMap W x.pt) (chartMap W x.pt) ≫
      chartMap W x.pt ≫ W.proj))
    (hq : IsStronglyInitial q.pt)
    (e : SSet.Edge (DiscretePoint.identity x).pt
      ((pullback.fst (chartMap W x.pt) (chartMap W x.pt)).app _ q.pt))
    (he : (DiscretePoint.hom (x := DiscretePoint.identity x)
      (y := q.map (pullback.fst (chartMap W x.pt) (chartMap W x.pt)) rfl)
      e).hom.toRingHom.Smooth)
    (hcov : ∀ y : W.points _⦋0⦌, ∃ (y' : W.points _⦋0⦌) (c : SSet.Edge y y'),
      W.proj.app _ c.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge x.pt y')) :
    IsArtinStack W ∧ IsSmoothAtlas W (fun _ : PUnit.{u + 2} => x.pt) ∧
      (Algebra.Smooth k x.R → IsSmoothStack W) := by
  have hx := isAffineMorphismWith_chartSlice hW x q hq e he hcov
  have hatlas : IsSmoothAtlas W fun _ : PUnit.{u + 2} => x.pt := by
    refine ⟨fun _ => hx, fun y P => ?_⟩
    obtain ⟨y', c, hc, ⟨d⟩⟩ := hcov y
    have h := (animatedAlgebras.homEquiv_map_piZero_iff (P := fun f => f.FaithfullyFlat)
      RingHom.FaithfullyFlat.respectsIso (c.map W.proj)).2 hc.2.2
    exact ⟨⟨⟩, y', c, d, ((RingHom.FaithfullyFlat.iff_flat_and_comap_surjective).1 h).2 P⟩
  have h : IsArtinStack W := ⟨hW, hasAffineDiagonal_of_covering_chart hW
    (fun y => (hx.exists_initial y).imp fun _ h => h.1) hcov, _, inferInstance, _, hatlas⟩
  exact ⟨h, hatlas, fun _ => h.isSmoothStack_of_discretePoint x hatlas⟩

end LanglandsSpectral

end
