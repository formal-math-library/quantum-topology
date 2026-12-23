import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.DerivedGeometry.SchematicMap
import Canon.Lemmas.DerivedGeometry.Laft.FibreProduct
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.Assembly
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ChartCover
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ChartCoverEmpty
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.Proofs.ChartQuasiSmooth
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.QuasiSmoothAtlas
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.StackInvariance

/-!
# Presentations of stacks as zero loci

A prestack is presented as a zero locus when it is equivalent to the fibre product `X ×_V U` of a
section `s` of a smooth separated schematic map and a map `g`, of quasi-compact smooth Artin
stacks.  Such a prestack is quasi-smooth.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.2.

## Main definitions

* `LanglandsSpectral.IsZeroLocusStack`

## Main results

* `LanglandsSpectral.IsZeroLocusStack.of_isEquivalence`: from an equivalence to the fibre product.
* `LanglandsSpectral.IsZeroLocusStack.isArtinStack`: the diagonal is affine.
* `LanglandsSpectral.IsZeroLocusStack.isQuasiSmoothStack`: quasi-smoothness.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry InfinityCat
open Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open DerivedGeometry.Prestack

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

/-- The prestack is equivalent to the fibre product of a section of a smooth separated schematic
map and a map of quasi-compact smooth Artin stacks. -/
def IsZeroLocusStack (Y : Prestack k) : Prop :=
  ∃ (X U V : Prestack k) (f : V ⟶ X) (s : X ⟶ V) (g : U ⟶ V),
    (∀ Z : Prestack k, Z = X ∨ Z = U ∨ Z = V → IsArtinStack Z ∧
      IsLocallyAlmostOfFiniteType Z ∧
        ∃ u : PUnit.{u + 2} → Z.points _⦋0⦌, IsSmoothAtlas Z u) ∧
    IsSmoothStack X ∧ IsSmoothStack U ∧ IsSmoothSchematic f ∧ IsSeparatedMap f ∧
    AreNaturallyEquivalentOver X.proj (Hom.points (s ≫ f)) (𝟙 X.points) ∧
    ∃ G : fibreProduct s g ⟶ Y, InfinityCat.IsEquivalence (Hom.points G)

omit [CharZero k] in
/-- An equivalence to such a fibre product presents the source as a zero locus. -/
theorem IsZeroLocusStack.of_isEquivalence {Y X U V : Prestack k}
    (hstacks : ∀ Z : Prestack k, Z = X ∨ Z = U ∨ Z = V → IsArtinStack Z ∧
      IsLocallyAlmostOfFiniteType Z ∧
        ∃ u : PUnit.{u + 2} → Z.points _⦋0⦌, IsSmoothAtlas Z u)
    (hX : IsSmoothStack X) (hU : IsSmoothStack U) (f : V ⟶ X) (hf : IsSmoothSchematic f)
    (hfsep : IsSeparatedMap f) (s : X ⟶ V)
    (hs : AreNaturallyEquivalentOver X.proj (Hom.points (s ≫ f)) (𝟙 X.points))
    (g : U ⟶ V) (G : Y ⟶ fibreProduct s g) (hG : InfinityCat.IsEquivalence (Hom.points G)) :
    IsZeroLocusStack Y := by
  obtain ⟨G', hG'⟩ := exists_inverse_of_isEquivalence G hG
  exact ⟨X, U, V, f, s, g, hstacks, hX, hU, hf, hfsep, hs, G', hG'⟩

omit [CharZero k] in
/-- Zero loci are Artin stacks with affine diagonal. -/
theorem IsZeroLocusStack.isArtinStack {Y : Prestack k} (hY : IsZeroLocusStack Y) :
    IsArtinStack Y := by
  obtain ⟨X, U, V, -, s, g, h, -, -, -, -, -, G, hG⟩ := hY
  exact isArtinStack_of_equivalence G hG (isArtinStack_fibreProduct s g (h X (Or.inl rfl)).1
    (h U (Or.inr (Or.inl rfl))).1 (h V (Or.inr (Or.inr rfl))).1)

/-- **Zero loci are quasi-smooth.**  The points of the charts by regular retractions are smooth,
have quasi-smooth algebras and cover the fibre product. -/
theorem IsZeroLocusStack.isQuasiSmoothStack {Y : Prestack k} (hY : IsZeroLocusStack Y) :
    IsQuasiSmoothStack Y := by
  obtain ⟨X, U, V, f, s, g, hstacks, hX, hU, hf, hfsep, hs, G, hG⟩ := hY
  obtain ⟨hXa, hXl, _, huX⟩ := hstacks X (Or.inl rfl)
  obtain ⟨hUa, hUl, _, huU⟩ := hstacks U (Or.inr (Or.inl rfl))
  obtain ⟨hVa, hVl, -⟩ := hstacks V (Or.inr (Or.inr rfl))
  have hA := isArtinStack_fibreProduct s g hXa hUa hVa
  refine isQuasiSmoothStack_of_isEquivalence G hG hA ?_
  have := quasicategory_of_leftFibrations U.2
  have := quasicategory_of_leftFibrations V.2
  have := quasicategory_of_leftFibrations (fibreProduct s g).2
  have hT := isEquivalence_toAnimated k
  obtain ⟨m, K, r, w, -, hwe, hatlas⟩ := exists_chartAtlas hT hX hU huX huU hf hfsep hs g
  let π := Hom.points (fibreProduct.snd s g)
  have hπ : π ≫ U.proj = (fibreProduct s g).proj := Hom.points_proj _
  choose c R hc hft hqs hR using fun i : ULift.{u + 1} (Fin m) =>
    SupportConditions.exists_chart_quasiSmooth (K i.down)
  refine isQuasiSmoothStack_of_smoothPoints hT hA
    (isLocallyAlmostOfFiniteType_fibreProduct s g hXl hUl hVl)
    (fun i => ⟨⟨((c i).1.1, algebraVertex (R i)), (hR i).symm⟩,
      mem_smoothPoints_of_isSmoothPoint
        (isSmoothPoint_chartPoint π hπ (K i.down).smooth_w (hc i))⟩)
    (isJointlySurjective_chartPoints π hπ hatlas.2 hc ?_) fun i => hqs i
  rintro ⟨j | j⟩
  · exact Or.inl ⟨⟨j⟩, rfl⟩
  · exact Or.inr fun d => subsingleton_pointRing_fibreProduct s g (hwe j) d

end LanglandsSpectral

end
