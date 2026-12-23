import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.DerivedGeometry.QuasiSmoothStack
import Canon.DerivedGeometry.SchematicMap
import Canon.Lemmas.DerivedGeometry.Laft.FibreProduct
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Invariance.AnimatedIso
import Canon.Lemmas.LanglandsTheory.IndCohNilp.Proofs.SmoothPointQuasiSmooth
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.Assembly
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ChartCover
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ChartCoverEmpty
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.Proofs.ChartQuasiSmooth

/-!
# Stacks of sections are quasi-smooth, kernel-light

Points of charts by regular retractions form a smooth atlas of the fibre product by quasi-smooth
affines.
These are kernel-light forms of the lemmas of
`Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.QuasiSmoothFibreProduct`:
the same statements, reached through imports whose proofs the kernel replays quickly.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 9.2.

## Main results

* `LanglandsTheory.KoszulCharts.isQuasiSmoothStack_fibreProduct_of_section`: quasi-smoothness.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat

noncomputable section

namespace LanglandsTheory.KoszulCharts

open DerivedGeometry DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- **Global complete intersection stacks are quasi-smooth.** -/
theorem isQuasiSmoothStack_fibreProduct_of_section {X U V : Prestack k} (hXa : IsArtinStack X)
    (hUa : IsArtinStack U) (hVa : IsArtinStack V) (hXl : IsLocallyAlmostOfFiniteType X)
    (hUl : IsLocallyAlmostOfFiniteType U) (hVl : IsLocallyAlmostOfFiniteType V)
    {uX : PUnit.{u + 2} → X.points _⦋0⦌} (huX : IsSmoothAtlas X uX)
    {uU : PUnit.{u + 2} → U.points _⦋0⦌} (huU : IsSmoothAtlas U uU)
    (hX : IsSmoothStack X) (hU : IsSmoothStack U) {f : V ⟶ X} (hf : IsSmoothSchematic f)
    (hfsep : IsSeparatedMap f) {s : X ⟶ V}
    (hs : AreNaturallyEquivalentOver X.proj (Hom.points (s ≫ f)) (𝟙 X.points)) (g : U ⟶ V) :
    IsQuasiSmoothStack (fibreProduct s g) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have := quasicategory_of_leftFibrations U.2
  have := quasicategory_of_leftFibrations V.2
  have := quasicategory_of_leftFibrations (fibreProduct s g).2
  let Y := fibreProduct s g
  have hT := isEquivalence_toAnimated k
  obtain ⟨m, K, r, w, -, hwe, hatlas⟩ := exists_chartAtlas hT hX hU huX huU hf hfsep hs g
  let G := Hom.points (fibreProduct.snd s g)
  have hG : G ≫ U.proj = Y.proj := Hom.points_proj _
  choose c R hc hft hqs hR using fun i : ULift.{u + 1} (Fin m) =>
    SupportConditions.exists_chart_quasiSmooth (K i.down)
  have hv : IsSmoothAtlas Y fun i => (c i).1.1 := by
    refine ⟨fun i => isSmoothPoint_chartPoint G hG (K i.down).smooth_w (hc i),
      isJointlySurjective_chartPoints G hG hatlas.2 hc ?_⟩
    rintro ⟨j | j⟩
    · exact Or.inl ⟨⟨j⟩, rfl⟩
    · exact Or.inr fun d => subsingleton_pointRing_fibreProduct s g (hwe j) d
  refine isQuasiSmoothStack_of_atlas hT (isArtinStack_fibreProduct s g hXa hUa hVa)
    (isLocallyAlmostOfFiniteType_fibreProduct s g hXl hUl hVl) hv fun i => ?_
  obtain ⟨x, j, hj⟩ := (isEquivalence_dgPoints_fst hT Y).exists_invertible_edge_to (c i).1.1
  refine ⟨x, j, hj, (finiteType_isQuasiSmooth_of_iso hT ?_ ⟨hft i, hqs i⟩).2⟩
  have hx : Y.proj.app _ ((dgPoints.point Y).app _ x) =
      (toAnimated k).app _ (algebraVertex (algebraOf ((dgPoints.algebra Y).app _ x))) :=
    x.2.trans (congrArg ((toAnimated k).app _) (algebraVertex_algebraOf _).symm)
  have := (isInvertibleEdge_iff_isIso_class (j.map Y.proj)).1 (hj.map Y.proj)
  exact eqToIso (congrArg SSet.hoObj (hR i)) ≪≫
    (asIso (edgeClass (j.map Y.proj))).symm ≪≫ eqToIso (congrArg SSet.hoObj hx)

end LanglandsTheory.KoszulCharts

end
