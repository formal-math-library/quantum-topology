import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.Sieves.ProductPush
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ChartCoverAtlas
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ChartCoverEmpty
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ProductDatum

/-!
# The chart atlas over a product datum, kernel-light

From charts of `U` by regular retractions and a datum of their product, the dg points of the fibre
product under the charts give a smooth atlas by affines with smooth edges to the datum.
These are kernel-light forms of the lemmas of
`Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.ChartAtlasPackage`:
the same statements, reached through imports whose proofs the kernel replays quickly.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.

## Main results

* `LanglandsTheory.KoszulCharts.exists_chartAtlasPackage`: the atlas, its cover and the edges.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace LanglandsTheory.KoszulCharts

open DerivedGeometry DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {X V U : Prestack k} {f : V ⟶ X} {s : X ⟶ V}
  {g : U ⟶ V} {h : X.points ⊗ Δ[1] ⟶ X.points} {h₀ : ι₀ ≫ h = Hom.points (s ≫ f)}
  {h₁ : ι₁ ≫ h = 𝟙 X.points} {m : ℕ} {K : Fin m → KoszulChart f s g}

/-- Over points with discrete algebras, an edge to a point of a field factors through one of
finitely many edges over maps whose product is bijective. -/
private theorem exists_factor_of_edges {k : Type u} [Field k] {U : Prestack k}
    [Quasicategory U.points] {m : ℕ} {x₀ : DiscretePoint U.proj}
    {x : Fin m → DiscretePoint U.proj} (r : ∀ i, Edge x₀.pt (x i).pt)
    (φ : ∀ i, x₀.R ⟶ (x i).R)
    (hφ : ∀ i, U.proj.app _ (r i).edge = (discreteEdge (φ i)).edge)
    (hb : Function.Bijective fun (a : x₀.R) i ↦ (φ i).hom a)
    {z : DiscretePoint U.proj} (hz : IsField z.R) (e : Edge x₀.pt z.pt) :
    ∃ (i : Fin m) (d : Edge (x i).pt z.pt),
      homMk (V := (truncation 2).obj U.points) (r i).toTruncated ≫ homMk d.toTruncated =
        homMk e.toTruncated := by
  have hhom : ∀ i, DiscretePoint.hom (r i) = φ i := fun i ↦ DiscretePoint.hom_eq_of_edge (hφ i)
  obtain ⟨i, d, ht⟩ := DiscretePoint.exists_factor_of_bijective (P := U.points) (p := U.proj) U.2
    r (by simpa only [hhom] using hb) hz e
  exact ⟨i, d, (TwoCells.nonempty_compStruct_iff _ _ _).1 ht⟩

omit [CharZero k] in
/-- Edges to points of fields factor through the edge to some chart. -/
private theorem exists_factor_edgeW [Quasicategory U.points] (D : ProductDatum h₀ h₁ K)
    (z : DiscretePoint U.proj) (hz : IsField z.R) (d : Edge D.w z.pt) :
    ∃ (i : Fin m) (d' : Edge (K i).w z.pt),
      homMk (V := (truncation 2).obj U.points) (D.edgeW i).toTruncated ≫ homMk d'.toTruncated =
        homMk d.toTruncated :=
  exists_factor_of_edges (x₀ := (⟨D.w, D.C, D.w_proj⟩ : DiscretePoint U.proj))
    (x := fun i ↦ (⟨(K i).w, (K i).C, (K i).w_proj⟩ : DiscretePoint U.proj)) D.edgeW D.projC
    D.edgeW_over D.bijective_C hz d

/-- **The chart atlas of `X ×_V U`.**  For arrows that are strongly initial along the projection
to `U`, from the point of the datum and from points invertibly under those of the charts, and
edges of dg points over the edges of the datum, the dg points are smooth points, the first is a
smooth atlas, the others cover, and the edges see every prime of the first. -/
theorem exists_chartAtlasPackage (D : ProductDatum h₀ h₁ K) {r : ℕ}
    (wr : Fin r → DiscretePoint U.proj)
    (hrest : ∀ j (d : (pointFibreProduct (Hom.points s) ((Hom.points g).app _ (wr j).pt) :
      SSet.{u + 1}) _⦋0⦌), Subsingleton (pointRing (animatedAlgebras.piZero k) X.proj d.1.1))
    (hatlas : IsJointlySurjective (animatedAlgebras.piZero k) U.proj
      fun i : ULift.{u + 1} (Fin m ⊕ Fin r) ↦
        Sum.elim (fun i ↦ (K i).w) (fun j ↦ (wr j).pt) i.down)
    {w : Fin m → U.points _⦋0⦌} (mw : ∀ i, Edge (K i).w (w i))
    (hmw : ∀ i, InfinityCat.IsInvertibleEdge (mw i))
    {x₀ : (dgPoints (fibreProduct s g) : SSet.{u + 1}) _⦋0⦌}
    {x : Fin m → (dgPoints (fibreProduct s g) : SSet.{u + 1}) _⦋0⦌}
    {b₀ : Edge D.w ((Hom.points (fibreProduct.snd s g)).app _
      ((dgPoints.point (fibreProduct s g)).app _ x₀))}
    (hb₀ : IsStronglyInitial
      (underObjects.ofEdge (G := Hom.points (fibreProduct.snd s g)) b₀))
    {b : ∀ i, Edge (w i) ((Hom.points (fibreProduct.snd s g)).app _
      ((dgPoints.point (fibreProduct s g)).app _ (x i)))}
    (hb : ∀ i, IsStronglyInitial
      (underObjects.ofEdge (G := Hom.points (fibreProduct.snd s g)) (b i)))
    (e : ∀ i, Edge x₀ (x i))
    (he : ∀ i, homMk (V := (truncation 2).obj U.points) b₀.toTruncated ≫
        homMk (((e i).map (dgPoints.point (fibreProduct s g))).map
          (Hom.points (fibreProduct.snd s g))).toTruncated =
      homMk (D.edgeW i).toTruncated ≫ homMk (mw i).toTruncated ≫ homMk (b i).toTruncated) :
    ∃ (hx₀ : x₀ ∈ (smoothPoints (fibreProduct s g)).obj (op ⦋0⦌))
      (hx : ∀ i, x i ∈ (smoothPoints (fibreProduct s g)).obj (op ⦋0⦌))
      (E : ∀ i : ULift.{u + 1} (Fin m), Edge (X := (smoothPoints (fibreProduct s g) : SSet.{u + 1}))
        ⟨x₀, hx₀⟩ ⟨x i.down, hx i.down⟩)
      (φ : ∀ i : ULift.{u + 1} (Fin m),
        (algebraOf ((smoothPoints.algebra (fibreProduct s g)).app _ ⟨x₀, hx₀⟩)).1 ⟶
          (algebraOf ((smoothPoints.algebra (fibreProduct s g)).app _ ⟨x i.down, hx i.down⟩)).1),
      (∀ i, (E i).edge.1 = (e i.down).edge) ∧
      (∀ i, (algebraEdge (φ i)).edge =
        (smoothPoints.algebra (fibreProduct s g)).app _ (E i).edge) ∧
      (∀ p, ∃ i,
        p ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.zeroHomologyMap (φ i)).toRingHom)) ∧
      (IsJointlySurjective (animatedAlgebras.piZero k) (fibreProduct s g).proj
        fun i : ULift.{u + 1} (Fin m) ↦ (dgPoints.point (fibreProduct s g)).app _ (x i.down)) ∧
      IsSmoothAtlas (fibreProduct s g)
        (fun _ : PUnit.{u + 2} ↦ (dgPoints.point (fibreProduct s g)).app _ x₀) := by
  have hT := isEquivalence_toAnimated k
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations (U.2 : leftFibrations U.proj)
  have := quasicategory_of_leftFibrations (V.2 : leftFibrations V.proj)
  have := quasicategory_of_leftFibrations ((fibreProduct s g).2 :
    leftFibrations (fibreProduct s g).proj)
  choose t ht using fun i ↦ TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj U.points) (D.edgeW i).toTruncated ≫
      homMk (mw i).toTruncated)
  have hts : ∀ i : ULift.{u + 1} (Fin m), animatedAlgebras.IsSmooth
      (U.proj.app _ (t i.down).edge) := fun i ↦ by
    obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff (D.edgeW i.down) (mw i.down) (t i.down)).2
      (ht i.down).symm
    have h₁ : animatedAlgebras.IsSmooth (U.proj.app _ (D.edgeW i.down).edge) := by
      rw [D.edgeW_over]
      exact isSmooth_discreteEdge (RingHom.smooth_of_bijective_pi
        (S := fun i ↦ ((K i).C : Type u)) (fun i ↦ (D.projC i).hom.toRingHom) D.bijective_C
        i.down)
    exact animatedAlgebras.IsSmooth.comp (e₀₁ := (D.edgeW i.down).map U.proj)
      (e₁₂ := (mw i.down).map U.proj) (e₀₂ := (t i.down).map U.proj) (c.map U.proj) h₁
      (animatedAlgebras.isSmooth_of_isInvertibleEdge _ ((hmw i.down).map U.proj))
  have hr : ∀ z : DiscretePoint U.proj, IsField z.R → ∀ d : Edge D.w z.pt,
      ∃ (i : ULift.{u + 1} (Fin m)) (d' : Edge (w i.down) z.pt),
        Nonempty (Edge.CompStruct (t i.down) d' d) := fun z hz d ↦ by
    obtain ⟨i, d', hd'⟩ := exists_factor_edgeW D z hz d
    have := (CoreKan.isInvertibleEdge_iff_isIso (mw i)).1 (hmw i)
    obtain ⟨d'', hd''⟩ := TwoCells.exists_homMk_eq
      (inv (homMk (V := (truncation 2).obj U.points) (mw i).toTruncated) ≫
        homMk d'.toTruncated)
    refine ⟨⟨i⟩, d'', (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_⟩
    rw [ht, hd'', Category.assoc, IsIso.hom_inv_id_assoc, hd']
  have hv : IsJointlySurjective (animatedAlgebras.piZero k) U.proj
      fun i : ULift.{u + 1} (Fin m ⊕ Fin r) ↦ Sum.elim w (fun j ↦ (wr j).pt) i.down :=
    isJointlySurjective_of_edges_to hatlas fun j ↦ ⟨j, by
      obtain ⟨i | i⟩ := j
      · obtain ⟨a, -, -, -⟩ := id (hmw i)
        exact ⟨a⟩
      · exact ⟨Edge.id _⟩⟩
  obtain ⟨hx₀, hx, E, φ, hE, hφ, hcov, hsurj, hat⟩ := exists_chartCover
    (Y := fibreProduct s g) (U := U) (Hom.points (fibreProduct.snd s g)) hT (Hom.points_proj _)
    hv (w := fun i : ULift.{u + 1} (Fin m) ↦ w i.down)
    (by
      rintro ⟨i | i⟩
      · exact .inl ⟨⟨i⟩, rfl⟩
      · exact .inr fun d ↦ subsingleton_pointRing_fibreProduct s g (hrest i) d)
    (w₀ := D.w) D.smooth_w (fun i ↦ t i.down) hts hr (x := fun i ↦ x i.down) hb₀
    (b := fun i ↦ b i.down) (fun i ↦ hb i.down) (fun i ↦ e i.down)
    (fun i ↦ by rw [ht, Category.assoc]; exact he i.down)
  exact ⟨hx₀, fun i ↦ hx ⟨i⟩, E, φ, hE, hφ, hcov, hsurj, hat⟩

end LanglandsTheory.KoszulCharts

end
