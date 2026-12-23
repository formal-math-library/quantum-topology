/-
Small boxes of a solid torus that lift into the patches of a cover.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.Intertwiner
import Canon.Lemmas.GaugeAnalysis.WebAtlas.LocalDiffeo
import Canon.Lemmas.GaugeAnalysis.WebTorusPushPairing

/-!
# Boxes of a solid torus in patches

Where a smooth map of `ℝ × ℝ²` to a three-manifold is an immersion it is locally a diffeomorphism
into a patch.  A compact set of such points is covered by finitely many balls, as small as wished,
each of which goes diffeomorphically into the half cube of one of the patches of a cover.  On these
boxes the pushed forward weights of cylinder functions are computed and bounded.

## Main definitions

* `GaugeAnalysis.TorusBox`: a box with its lift to a patch and the inverse of the lift.

## Main results

* `GaugeAnalysis.exists_torusBoxes`: finitely many small boxes cover a compact set.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : BifoldAtlas 3 I M (∅ : Set M)}

/-- An open set of `ℝ × ℝ²` that a map lifts diffeomorphically into the half cube of a patch. -/
structure TorusBox (A : BifoldAtlas 3 I M (∅ : Set M)) (q : ℝ × Coord 2 → M) where
  /-- The patch. -/
  patch : Patch A
  /-- The set. -/
  set : Set (ℝ × Coord 2)
  /-- The lift. -/
  lift : ℝ × Coord 2 → Coord 3
  /-- The inverse of the lift. -/
  inv : Coord 3 → ℝ × Coord 2
  /-- The set is open. -/
  isOpen_set : IsOpen set
  /-- The lift is smooth. -/
  contDiffOn_lift : ContDiffOn ℝ ∞ lift set
  /-- The values lie in the half cube. -/
  mapsTo : MapsTo lift set (cube 3 (1 / 2))
  /-- It lies over the map. -/
  point_eq : ∀ p ∈ set, patch.point (lift p) = q p
  /-- The image is open. -/
  isOpen_image : IsOpen (lift '' set)
  /-- The inverse is smooth. -/
  contDiffOn_inv : ContDiffOn ℝ ∞ inv (lift '' set)
  /-- It is an inverse of the lift. -/
  inv_lift : ∀ p ∈ set, inv (lift p) = p

namespace TorusBox

variable {q : ℝ × Coord 2 → M} (b : TorusBox A q)

/-- The image lies in the half cube. -/
theorem image_subset_cube : b.lift '' b.set ⊆ cube 3 (1 / 2) :=
  image_subset_iff.2 b.mapsTo

/-- The image lies in the source of the patch. -/
theorem image_subset_source : b.lift '' b.set ⊆ b.patch.source :=
  b.image_subset_cube.trans (b.patch.cube_subset (by norm_num))

/-- The inverse maps the image back into the box. -/
theorem mapsTo_inv : MapsTo b.inv (b.lift '' b.set) b.set := by
  rintro _ ⟨p, hp, rfl⟩
  rwa [b.inv_lift p hp]

/-- The points of the box form an open set of the manifold. -/
theorem isOpen_image_point : IsOpen (b.patch.point '' (b.lift '' b.set)) :=
  b.patch.isOpen_image b.isOpen_image b.image_subset_source

/-- The points over a set in the box. -/
theorem image_point {C : Set (ℝ × Coord 2)} (hC : C ⊆ b.set) :
    b.patch.point '' (b.lift '' C) = q '' C := by
  rw [image_image]
  exact image_congr fun p hp => b.point_eq p (hC hp)

/-- A compact part of the box has compact image in the cube. -/
theorem isCompact_image {C : Set (ℝ × Coord 2)} (hC : IsCompact C) (hCb : C ⊆ b.set) :
    IsCompact (b.lift '' C) :=
  hC.image_of_continuousOn (b.contDiffOn_lift.continuousOn.mono hCb)

end TorusBox

variable [IsManifold I ∞ M]

/-- **Boxes about the points of immersion.** -/
theorem exists_torusBox {q : ℝ × Coord 2 → M} (hq : ContMDiff 𝓘(ℝ, ℝ × Coord 2) I ∞ q)
    (a : Patch A) {p : ℝ × Coord 2} (hp : q p ∈ a.point '' cube 3 (1 / 2))
    (himm : Function.Injective (mfderiv 𝓘(ℝ, ℝ × Coord 2) I q p)) {N : Set (ℝ × Coord 2)}
    (hN : N ∈ 𝓝 p) :
    ∃ (b : TorusBox A q) (ε : ℝ), b.patch = a ∧ 0 < ε ∧ b.set = Metric.ball p ε ∧ b.set ⊆ N := by
  obtain ⟨e, -⟩ := exists_coordProd
  have hsub : a.point '' cube 3 (1 / 2) ⊆ a.point '' a.source :=
    image_mono (a.cube_subset (by norm_num))
  set U : Set (ℝ × Coord 2) := q ⁻¹' (a.point '' cube 3 (1 / 2))
  have hU : IsOpen U :=
    (a.isOpen_image (isOpen_cube _) (a.cube_subset (by norm_num))).preimage hq.continuous
  set δ : ℝ × Coord 2 → Coord 3 := fun r => a.pointInv (q r) with hδ
  have hδs : ContDiffOn ℝ ∞ δ U := fun r hr =>
    (contMDiffAt_iff_contDiffAt.1 ((a.contMDiffOn_pointInv.contMDiffAt
      ((a.isOpen_image a.isOpen_source subset_rfl).mem_nhds (hsub hr))).comp r
        (hq r))).contDiffWithinAt
  set f : Coord 3 → Coord 3 := fun r => δ (e r) with hf
  have hfU : ContDiffOn ℝ ∞ f (e ⁻¹' U) :=
    hδs.comp e.contDiff.contDiffOn fun r hr => hr
  set r₀ := e.symm p
  have hr₀ : r₀ ∈ e ⁻¹' U := show q (e (e.symm p)) ∈ a.point '' cube 3 (1 / 2) by
    rwa [e.apply_symm_apply]
  have hfd : WebAtlas.IsDiffeoAt f r₀ := by
    refine ⟨WebAtlas.SmoothNear.of_contDiffOn (hU.preimage e.continuous) hfU hr₀,
      WebAtlas.bijective_of_injective ?_⟩
    have hd : DifferentiableAt ℝ f r₀ :=
      (hfU.contDiffAt ((hU.preimage e.continuous).mem_nhds hr₀)).differentiableAt (by simp)
    have hx : f r₀ ∈ a.source := (a.point_pointInv (hsub (by simpa [r₀] using hp))).1
    have hev : (q ∘ e) =ᶠ[𝓝 r₀] a.point ∘ f :=
      eventually_of_mem ((hU.preimage e.continuous).mem_nhds hr₀) fun r hr =>
        (a.point_pointInv (hsub hr)).2.symm
    have h1 : mfderiv 𝓘(ℝ, Coord 3) I (q ∘ e) r₀ =
        (mfderiv 𝓘(ℝ, ℝ × Coord 2) I q p).comp (e : Coord 3 →L[ℝ] ℝ × Coord 2) := by
      rw [mfderiv_comp r₀ ((hq (e r₀)).mdifferentiableAt (by simp))
        e.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, e.fderiv]
      rw [show e r₀ = p from e.apply_symm_apply p]
      rfl
    have h2 : mfderiv 𝓘(ℝ, Coord 3) I (q ∘ e) r₀ =
        (mfderiv 𝓘(ℝ, Coord 3) I a.point (f r₀)).comp (fderiv ℝ f r₀) := by
      rw [hev.mfderiv_eq, mfderiv_comp r₀ ((a.contMDiffAt_point hx).mdifferentiableAt (by simp))
        hd.mdifferentiableAt, mfderiv_eq_fderiv]
      rfl
    intro v w hvw
    refine e.injective (himm ?_)
    have h := congrArg (mfderiv 𝓘(ℝ, Coord 3) I a.point (f r₀)) hvw
    rw [show (mfderiv 𝓘(ℝ, Coord 3) I a.point (f r₀)) (fderiv ℝ f r₀ v) = _ from
      (DFunLike.congr_fun h2 v).symm.trans (DFunLike.congr_fun h1 v),
      show (mfderiv 𝓘(ℝ, Coord 3) I a.point (f r₀)) (fderiv ℝ f r₀ w) = _ from
      (DFunLike.congr_fun h2 w).symm.trans (DFunLike.congr_fun h1 w)] at h
    exact h
  obtain ⟨ee, hee, hr₀s, -, hsymm⟩ := hfd.exists_chart
  set W : Set (ℝ × Coord 2) := (e.symm ⁻¹' (ee.source ∩ e ⁻¹' U)) ∩ N
  have hW : W ∈ 𝓝 p := inter_mem
    (e.symm.continuous.continuousAt.preimage_mem_nhds
      ((ee.open_source.inter (hU.preimage e.continuous)).mem_nhds ⟨hr₀s, hr₀⟩)) hN
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hW
  have hsrc : ∀ r ∈ Metric.ball p ε, e.symm r ∈ ee.source ∧ r ∈ U := fun r hr =>
    ⟨(hball hr).1.1, by simpa using (hball hr).1.2⟩
  have heq : ∀ r, δ r = ee (e.symm r) := fun r => by simp [hee, hf]
  have himage : IsOpen (δ '' Metric.ball p ε) := by
    rw [show δ '' Metric.ball p ε = ee '' (e.symm '' Metric.ball p ε) by
      rw [image_image]; exact image_congr fun r _ => heq r]
    exact ee.isOpen_image_of_subset_source (e.symm.toHomeomorph.isOpenMap _ Metric.isOpen_ball)
      (image_subset_iff.2 fun r hr => (hsrc r hr).1)
  refine ⟨{ patch := a
            set := Metric.ball p ε
            lift := δ
            inv := fun y => e (ee.symm y)
            isOpen_set := Metric.isOpen_ball
            contDiffOn_lift := hδs.mono fun r hr => (hsrc r hr).2
            mapsTo := fun r hr => a.pointInv_mem (by norm_num) (hsrc r hr).2
            point_eq := fun r hr => (a.point_pointInv (hsub (hsrc r hr).2)).2
            isOpen_image := himage
            contDiffOn_inv := fun y hy => ?_
            inv_lift := fun r hr => ?_ }, ε, rfl, hε, rfl, fun r hr => (hball hr).2⟩
  · obtain ⟨r, hr, rfl⟩ := hy
    exact (e.contDiff.contDiffAt.comp _ (hsymm (δ r)
      (heq r ▸ ee.map_source (hsrc r hr).1)).smooth.contDiffAt).contDiffWithinAt
  · rw [heq r, ee.left_inv (hsrc r hr).1]
    exact e.apply_symm_apply r

/-- **Finitely many boxes.**  A compact set of points of immersion is covered by finitely many
balls about its points that lift into the patches of a cover, each inside a given neighbourhood of
its centre. -/
theorem exists_torusBoxes {q : ℝ × Coord 2 → M} (hq : ContMDiff 𝓘(ℝ, ℝ × Coord 2) I ∞ q)
    {s : Set (Patch A)} (hs : ∀ m : M, ∃ a ∈ s, m ∈ a.point '' cube 3 (1 / 2))
    {C : Set (ℝ × Coord 2)} (hC : IsCompact C)
    (himm : ∀ p ∈ C, Function.Injective (mfderiv 𝓘(ℝ, ℝ × Coord 2) I q p))
    {N : ℝ × Coord 2 → Set (ℝ × Coord 2)} (hN : ∀ p ∈ C, N p ∈ 𝓝 p) :
    ∃ (n : ℕ) (b : Fin n → TorusBox A q), C ⊆ ⋃ i, (b i).set ∧
      ∀ i, (b i).patch ∈ s ∧
        ∃ p ∈ C, ∃ ε, 0 < ε ∧ (b i).set = Metric.ball p ε ∧ (b i).set ⊆ N p := by
  choose a has hap using fun m => hs m
  choose b ε hb hε hball hbN using fun p : C =>
    exists_torusBox hq (a (q p)) (hap (q p)) (himm p p.2) (hN p p.2)
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun p : C => (b p).set) (fun p => (b p).isOpen_set)
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, by rw [hball]; exact Metric.mem_ball_self (hε _)⟩
  refine ⟨t.card, fun i => b (t.equivFin.symm i).1, fun p hp => ?_,
    fun i => ⟨(hb _).symm ▸ has _, _, (t.equivFin.symm i).1.2, _, hε _, hball _, hbN _⟩⟩
  obtain ⟨c, hc, hpc⟩ := mem_iUnion₂.1 (ht hp)
  exact mem_iUnion.2 ⟨t.equivFin ⟨c, hc⟩, by simpa using hpc⟩

end GaugeAnalysis

end
