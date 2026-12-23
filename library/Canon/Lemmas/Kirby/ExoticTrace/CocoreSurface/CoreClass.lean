/-
The sphere of a slice knot counts once against the cocore of its trace.
-/
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Kirby.ZeroTrace.CollarMap
import Canon.Lemmas.Kirby.ExoticTrace.SliceSphere.Sphere
import Canon.Lemmas.Lasagna.Decomposition.Handlebody
import Canon.Lemmas.SingularHomology.DetectionTransport
import Canon.Lemmas.SingularHomology.EuclideanLocal
import Canon.Lemmas.SingularHomology.SphereTopology
import Canon.Lemmas.SingularHomology.ZeroSetLocalDegree
import Mathlib.RingTheory.OrzechProperty
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# The intersection number with the cocore

The cocore of a trace, with the first coordinate of the handle on the open handle, gives a map of
the second homology onto the local homology of the plane.  The second homology is infinite
cyclic, so this map is bijective.  It follows that the sphere of a slice knot, which meets the
cocore once, generates the second homology of the trace.

## Main results

* `Kirby.ExoticTrace.localClass_cocoreChart_eq`: all cocores give one class.
* `Kirby.ExoticTrace.exists_sphere_surjective_homologyMap`: the sphere of a slice knot generates
  the second homology.
-/

open Set Metric Function Filter CategoryTheory AlgebraicTopology
open scoped Topology ContDiff Manifold

noncomputable section

namespace Kirby.ExoticTrace

/-- The real and the imaginary part. -/
def cplx : ℂ ≃L[ℝ] (Fin 2 → ℝ) :=
  Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm

/-- The parametrisation of the plane in the Riemann sphere with a given centre. -/
def planeParam (w : ℂ) : C(Fin 2 → ℝ, OnePoint ℂ) :=
  ⟨fun y => ((cplx.symm y + w : ℂ) : OnePoint ℂ),
    OnePoint.continuous_coe.comp (cplx.symm.continuous.add continuous_const)⟩

/-- The parametrisation is an open embedding. -/
theorem isOpenEmbedding_planeParam (w : ℂ) : Topology.IsOpenEmbedding (planeParam w) :=
  OnePoint.isOpenEmbedding_coe.comp
    ((Homeomorph.addRight w).isOpenEmbedding.comp cplx.symm.toHomeomorph.isOpenEmbedding)

/-- The chart of the plane in the Riemann sphere with a given centre. -/
def planeChart (w : ℂ) : ZeroSetChart (OnePoint ℂ) (Fin 2 → ℝ) :=
  ZeroSetChart.coordChart (planeParam w) (isOpenEmbedding_planeParam w)

/-- The points of the plane form the neighbourhood of the chart. -/
theorem nhd_planeChart (w : ℂ) : (planeChart w).nhd = range ((↑) : ℂ → OnePoint ℂ) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    exact mem_range_self _
  · rintro _ ⟨z, rfl⟩
    exact ⟨cplx (z - w), by simp [planeParam]⟩

/-- The value of the chart of the plane. -/
theorem toMap_planeChart (w z : ℂ) (h : (z : OnePoint ℂ) ∈ (planeChart w).nhd) :
    (planeChart w).toMap ⟨z, h⟩ = cplx (z - w) := by
  have e : (z : OnePoint ℂ) = planeParam w (cplx (z - w)) := by simp [planeParam]
  have h' : planeParam w (cplx (z - w)) ∈ range (planeParam w) := mem_range_self _
  rw [show (⟨(z : OnePoint ℂ), h⟩ : (planeChart w).nhd) = ⟨_, h'⟩ from Subtype.ext e]
  exact ZeroSetChart.coordChart_toMap_apply _ _ _ _

/-- The chart of the plane vanishes at its centre alone. -/
theorem zeroSet_planeChart (w : ℂ) : (planeChart w).zeroSet = {(w : OnePoint ℂ)} := by
  rw [planeChart, ZeroSetChart.zeroSet_coordChart]
  simp [planeParam]

/-- All charts of the plane have one class. -/
theorem localClass_planeChart_eq (w : ℂ) (k : ℕ) :
    (planeChart w).localClass ℤ k = (planeChart 0).localClass ℤ k := by
  refine ZeroSetChart.localClass_eq_of_segment ℤ _ _
    (by rw [nhd_planeChart, nhd_planeChart])
    (((isCompact_closedBall (0 : ℂ) ‖w‖).image OnePoint.continuous_coe).isClosed)
    (by
      rw [nhd_planeChart]
      exact image_subset_range _ _) ?_ k
  intro x hx hxK s hs h
  obtain ⟨z, rfl⟩ := (nhd_planeChart w).le hx
  rw [toMap_planeChart, toMap_planeChart, sub_zero, ← map_smul, ← map_smul, ← map_add,
    EmbeddingLike.map_eq_zero_iff] at h
  refine hxK ⟨z, mem_closedBall_zero_iff.2 ?_, rfl⟩
  have e : z = (1 - s) • w := by
    have h' := h
    rw [smul_sub, sub_add_eq_add_sub, ← add_smul, sub_add_cancel, one_smul, sub_eq_zero] at h'
    exact h'
  rw [e, norm_smul, Real.norm_of_nonneg (by linarith [hs.2])]
  exact mul_le_of_le_one_left (norm_nonneg w) (by linarith [hs.1])

/-- If the complement of a point is contractible then the second homology maps onto the local
homology at the point. -/
theorem surjective_toRelative_compl_singleton {X : Type} [TopologicalSpace X] (x : X)
    [ContractibleSpace ↥({x}ᶜ : Set X)] :
    Surjective (ZeroSetChart.toRelative ℤ ({x}ᶜ : Set X) 2).hom := by
  intro z
  have : Subsingleton ((singularChainComplexB ℤ ↥({x}ᶜ : Set X)).homology 1) :=
    ModuleCat.isZero_iff_subsingleton.1 (isZero_singularHomologyFunctor_of_contractibleSpace
      (ModuleCat.of ℤ (ULift.{0} ℤ)) one_ne_zero _)
  obtain ⟨y, hy⟩ := (relativeHomology.boundary_eq_zero_iff ℤ (univ : Set X) ({x}ᶜ : Set X)
    (subset_univ _) 1 z).1 (Subsingleton.elim _ _)
  let p : C((univ : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hp : singularChainMap ℤ p ≫ singularChainMap ℤ (ZeroSetChart.toUniv X) = 𝟙 _ := by
    rw [← singularChainMap_comp]
    exact singularChainMap_id ℤ
  refine ⟨(HomologicalComplex.homologyMap (singularChainMap ℤ p) 2).hom y, ?_⟩
  rw [ZeroSetChart.toRelative, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Category.assoc,
    ← HomologicalComplex.homologyMap_comp, hp, HomologicalComplex.homologyMap_id,
    Category.id_comp]
  exact hy

/-- The complement of a point of the Riemann sphere is contractible. -/
theorem contractibleSpace_compl_singleton (x : OnePoint ℂ) :
    ContractibleSpace ↥({x}ᶜ : Set (OnePoint ℂ)) := by
  let e : OnePoint ℂ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])
  have := contractibleSpace_sphere_compl_singleton (e x)
  exact (e.subtype (q := fun y => y ∈ ({e x}ᶜ : Set _)) fun y =>
    not_congr e.injective.eq_iff.symm).contractibleSpace

/-- The class of the chart of the plane is onto. -/
theorem surjective_localClass_planeChart :
    Surjective ((planeChart 0).localClass ℤ 2).hom := by
  set c := planeChart 0
  have hi := c.isIso_map_incl ℤ 2
  have hj : IsIso (relativeHomology.map ℤ c.toMap (subset_univ c.puncturedNhd)
      (subset_univ ({0}ᶜ : Set (Fin 2 → ℝ))) (mapsTo_univ c.toMap univ) c.mapsTo_toMap 2) := by
    refine relativeHomology.isIso_map_of_isOpenEmbedding ℤ c.toMap
      (isOpenEmbedding_planeParam 0).isEmbedding.toHomeomorph.symm.isOpenEmbedding
      isClosed_singleton (fun y _ => ⟨⟨planeParam 0 y, mem_range_self y⟩,
        ZeroSetChart.coordChart_toMap_apply _ (isOpenEmbedding_planeParam 0) y _⟩) ?_
      c.mapsTo_toMap 2
    ext y
    simp only [ZeroSetChart.puncturedNhd, mem_compl_iff, mem_preimage, mem_singleton_iff]
    exact not_congr ⟨fun h => (c.mem_zeroSet_iff y.2).1 h, fun h => (c.mem_zeroSet_iff y.2).2 h⟩
  have : ContractibleSpace ↥({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) :=
    contractibleSpace_compl_singleton _
  have h1 : Surjective (ZeroSetChart.toRelative ℤ c.zeroSetᶜ 2).hom := by
    rw [zeroSet_planeChart]
    exact surjective_toRelative_compl_singleton _
  rw [ZeroSetChart.localClass, ModuleCat.hom_comp, LinearMap.coe_comp]
  refine Surjective.comp ?_ h1
  exact (ConcreteCategory.bijective_of_isIso (inv (relativeHomology.map ℤ c.incl
    (subset_univ c.puncturedNhd) (subset_univ c.zeroSetᶜ) (mapsTo_univ c.incl univ)
    c.mapsTo_incl 2) ≫ relativeHomology.map ℤ c.toMap (subset_univ c.puncturedNhd)
    (subset_univ _) (mapsTo_univ c.toMap univ) c.mapsTo_toMap 2)).2

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  (G : TraceGluing T W)

/-- The closed handle. -/
abbrev closedBox : Set (ℂ × ℂ) := closedBall 0 1 ×ˢ closedBall 0 1

/-- The handle without its attaching region. -/
abbrev freeBox : Set (ℂ × ℂ) := ball 0 1 ×ˢ closedBall 0 1

include G in
/-- The handle without its attaching region is open. -/
theorem isOpen_image_freeBox : IsOpen (G.handle '' freeBox) := by
  have := G.t2Space
  have e : G.handle '' freeBox = (G.ball '' closedBall 0 1)ᶜ := by
    refine Set.Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩ ⟨p, hp, e⟩
      exact G.ball_ne_handle (mem_closedBall_zero_iff.1 hp) (mem_ball_zero_iff.1 h1)
        (mem_closedBall_zero_iff.1 h2) e
    · rcases G.exists_ball_or_handle x with ⟨p, hp, rfl⟩ | ⟨q, h1, h2, rfl⟩
      · exact absurd ⟨p, mem_closedBall_zero_iff.2 hp, rfl⟩ hx
      · rcases h1.lt_or_eq with h | h
        · exact ⟨q, ⟨mem_ball_zero_iff.2 h, mem_closedBall_zero_iff.2 h2⟩, rfl⟩
        · refine absurd ⟨_, mem_closedBall_zero_iff.2 (norm_tubePoint T _).le,
            G.ball_tubePoint (a := ⟨q.1, mem_sphere_zero_iff_norm.2 h⟩) (b := q.2) h2⟩ hx
  rw [e]
  exact ((isCompact_closedBall 0 1).image_of_continuousOn G.continuousOn_ball).isClosed.isOpen_compl

/-- The inverse of the map of the closed handle. -/
def handleInv : W → ℂ × ℂ := invFunOn G.handle closedBox

/-- The inverse undoes the map of the closed handle. -/
theorem handleInv_handle {q : ℂ × ℂ} (h1 : ‖q.1‖ ≤ 1) (h2 : ‖q.2‖ ≤ 1) :
    handleInv G (G.handle q) = q :=
  G.injOn_handle.leftInvOn_invFunOn ⟨mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 h2⟩

include G in
/-- The inverse is continuous on the closed handle. -/
theorem continuousOn_handleInv : ContinuousOn (handleInv G) (G.handle '' closedBox) := by
  have := G.t2Space
  exact Jordan.continuousOn_invFunOn ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1))
    G.continuousOn_handle G.injOn_handle

/-- The chart of the cocore at `a₀`. -/
def cocoreChart {a₀ : ℂ} (h : ‖a₀‖ < 1) : ZeroSetChart W (Fin 2 → ℝ) where
  nhd := G.handle '' freeBox
  isOpen_nhd := isOpen_image_freeBox G
  toMap := ⟨fun x => cplx ((handleInv G x).1 - a₀), cplx.continuous.comp
    (((continuous_fst.comp_continuousOn (continuousOn_handleInv G)).mono
      (image_mono (prod_mono ball_subset_closedBall subset_rfl))).domRestrict.sub continuous_const)⟩
  isClosed_zeroSet := by
    have := G.t2Space
    convert (((isCompact_singleton (x := a₀)).prod (isCompact_closedBall (0 : ℂ) 1)
      ).image_of_continuousOn (G.continuousOn_handle.mono (prod_mono
        (singleton_subset_iff.2 (mem_closedBall_zero_iff.2 h.le)) subset_rfl))).isClosed using 1
    ext x
    constructor
    · rintro ⟨⟨_, q, ⟨h1, h2⟩, rfl⟩, hy, rfl⟩
      have e : cplx ((handleInv G (G.handle q)).1 - a₀) = 0 := hy
      rw [handleInv_handle G (mem_ball_zero_iff.1 h1).le (mem_closedBall_zero_iff.1 h2),
        EmbeddingLike.map_eq_zero_iff, sub_eq_zero] at e
      exact ⟨q, ⟨e, h2⟩, rfl⟩
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨G.handle q, q, ⟨by rw [mem_singleton_iff.1 h1]; exact mem_ball_zero_iff.2 h, h2⟩,
        rfl⟩, ?_, rfl⟩
      show cplx ((handleInv G (G.handle q)).1 - a₀) = 0
      rw [handleInv_handle G (by rw [mem_singleton_iff.1 h1]; exact h.le)
        (mem_closedBall_zero_iff.1 h2), mem_singleton_iff.1 h1, sub_self, map_zero]

/-- The zero set of the chart is the cocore. -/
theorem mem_zeroSet_cocoreChart {a₀ : ℂ} (h : ‖a₀‖ < 1) {x : W} :
    x ∈ (cocoreChart G h).zeroSet ↔ ∃ b : ℂ, ‖b‖ ≤ 1 ∧ G.handle (a₀, b) = x := by
  constructor
  · intro hx
    obtain ⟨q, ⟨h1, h2⟩, rfl⟩ := (cocoreChart G h).zeroSet_subset hx
    have e := ((cocoreChart G h).mem_zeroSet_iff ⟨q, ⟨h1, h2⟩, rfl⟩).1 hx
    change cplx ((handleInv G (G.handle q)).1 - a₀) = 0 at e
    rw [handleInv_handle G (mem_ball_zero_iff.1 h1).le (mem_closedBall_zero_iff.1 h2),
      EmbeddingLike.map_eq_zero_iff, sub_eq_zero] at e
    exact ⟨q.2, mem_closedBall_zero_iff.1 h2, by rw [← e]⟩
  · rintro ⟨b, hb, rfl⟩
    refine ((cocoreChart G h).mem_zeroSet_iff
      ⟨(a₀, b), ⟨mem_ball_zero_iff.2 h, mem_closedBall_zero_iff.2 hb⟩, rfl⟩).2 ?_
    show cplx ((handleInv G (G.handle (a₀, b))).1 - a₀) = 0
    rw [handleInv_handle G h.le hb, sub_self, map_zero]

/-- All cocores give one class. -/
theorem localClass_cocoreChart_eq {a₀ : ℂ} (h : ‖a₀‖ < 1) (k : ℕ) :
    (cocoreChart G h).localClass ℤ k =
      (cocoreChart G (a₀ := 0) (by simp)).localClass ℤ k := by
  have := G.t2Space
  refine ZeroSetChart.localClass_eq_of_segment ℤ (cocoreChart G h)
    (cocoreChart G (a₀ := 0) (by simp)) rfl
    (K := G.handle '' (closedBall 0 ‖a₀‖ ×ˢ closedBall 0 1))
    (((isCompact_closedBall 0 ‖a₀‖).prod (isCompact_closedBall (0 : ℂ) 1)).image_of_continuousOn
      (G.continuousOn_handle.mono (prod_mono (closedBall_subset_closedBall h.le) subset_rfl))
      ).isClosed
    (show G.handle '' (closedBall 0 ‖a₀‖ ×ˢ closedBall 0 1) ⊆ G.handle '' freeBox from
      image_mono (prod_mono (closedBall_subset_ball h) subset_rfl)) ?_ k
  rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩ hxK s hs e
  change (1 - s) • cplx ((handleInv G (G.handle q)).1 - a₀) +
    s • cplx ((handleInv G (G.handle q)).1 - 0) = 0 at e
  rw [handleInv_handle G (mem_ball_zero_iff.1 h1).le (mem_closedBall_zero_iff.1 h2), sub_zero,
    ← map_smul, ← map_smul, ← map_add, EmbeddingLike.map_eq_zero_iff, smul_sub,
    sub_add_eq_add_sub, ← add_smul, sub_add_cancel, one_smul, sub_eq_zero] at e
  refine hxK ⟨q, ⟨mem_closedBall_zero_iff.2 ?_, h2⟩, rfl⟩
  rw [e, norm_smul, Real.norm_of_nonneg (by linarith [hs.2])]
  exact mul_le_of_le_one_left (norm_nonneg a₀) (by linarith [hs.1])

/-- A map of the sphere which meets the cocore only once, as the core does, has a class which
goes to a generator. -/
theorem surjective_localClass_of_core (σ : C(OnePoint ℂ, W))
    (hσ : ∀ z : ℂ, ‖z‖ < 1 → σ z = G.handle (z, 0))
    (hone : ∀ x b, ‖b‖ ≤ 1 → σ x = G.handle (0, b) → x = ((0 : ℂ) : OnePoint ℂ)) :
    Surjective (HomologicalComplex.homologyMap (singularChainMap ℤ σ) 2 ≫
      (cocoreChart G (a₀ := 0) (by simp)).localClass ℤ 2).hom := by
  set U : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' ball 0 1
  have hU : IsOpen U := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hUc : U ⊆ (planeChart 0).nhd := by
    rw [nhd_planeChart]
    exact image_subset_range _ _
  have h0U : (planeChart 0).zeroSet ⊆ U := by
    rw [zeroSet_planeChart, singleton_subset_iff]
    exact ⟨0, mem_ball_self one_pos, rfl⟩
  set c' := (planeChart 0).restrict U hU hUc
    (by rw [inter_eq_left.2 h0U]; exact (planeChart 0).isClosed_zeroSet)
  have hm : MapsTo σ c'.nhd (cocoreChart G (a₀ := 0) (by simp)).nhd := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(z, 0), ⟨hz, mem_closedBall_self zero_le_one⟩, (hσ z (mem_ball_zero_iff.1 hz)).symm⟩
  rw [(cocoreChart G (a₀ := 0) (by simp)).localClass_comp_map ℤ c' σ hm ?_ ?_ 2,
    (planeChart 0).localClass_eq_of_subset ℤ c' hUc (fun y => rfl) h0U 2]
  · exact surjective_localClass_planeChart
  · rintro ⟨_, z, hz, rfl⟩
    show (planeChart 0).toMap ⟨(z : OnePoint ℂ), _⟩ = cplx ((handleInv G (σ z)).1 - 0)
    rw [toMap_planeChart, hσ z (mem_ball_zero_iff.1 hz),
      handleInv_handle G (mem_ball_zero_iff.1 hz).le (by simp)]
  · intro x hx
    obtain ⟨b, hb, e⟩ := (mem_zeroSet_cocoreChart G _).1 hx
    exact ⟨0, mem_ball_self one_pos, (hone x b hb e.symm).symm⟩

include G in
/-- The core closed up by the cone on the knot is a sphere which meets the cocore once. -/
theorem surjective_localClass_cocoreChart :
    Surjective ((cocoreChart G (a₀ := 0) (by simp)).localClass ℤ 2).hom := by
  set p : ℂ → EuclideanSpace ℝ (Fin 4) :=
    fun z => ‖z‖⁻¹ • collarMap T 0 (‖z‖⁻¹ • z, 0) with hp
  have hu : ∀ {z : ℂ}, z ≠ 0 → ‖‖z‖⁻¹ • z‖ = 1 := fun hz => norm_smul_inv_norm hz
  have hpn : ∀ {z : ℂ}, z ≠ 0 → ‖p z‖ = ‖z‖⁻¹ := fun {z} hz => by
    rw [hp, norm_smul, norm_collarMap T 0 (by rw [hu hz]; norm_num), hu hz, norm_inv, norm_norm]
    norm_num
  have hpc : ∀ {z : ℂ}, z ≠ 0 → ContinuousAt p z := fun {z} hz => by
    have hi : ContinuousAt (fun z : ℂ => ‖z‖⁻¹) z :=
      continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hz)
    refine hi.smul (ContinuousAt.comp (g := collarMap T 0) (f := fun z : ℂ => (‖z‖⁻¹ • z, (0 : ℂ)))
      (contDiffAt_collarMap T 0 (q := (‖z‖⁻¹ • z, 0)) ?_).continuousAt
      ((hi.smul continuousAt_id).prodMk continuousAt_const))
    rw [← norm_ne_zero_iff, hu hz]
    exact one_ne_zero
  set f : ℂ → W := fun z => if ‖z‖ ≤ 1 then G.handle (z, 0) else G.ball (p z) with hf
  have hfc : Continuous f := by
    refine continuous_if_le continuous_norm continuous_const
      (G.continuousOn_handle.comp (continuous_id.prodMk continuous_const).continuousOn
        fun z hz => ⟨mem_closedBall_zero_iff.2 hz, mem_closedBall_self zero_le_one⟩)
      (G.continuousOn_ball.comp (fun z hz => (hpc ?_).continuousWithinAt) fun z hz => ?_) ?_
    · exact norm_ne_zero_iff.1 (by linarith [show (1 : ℝ) ≤ ‖z‖ from hz])
    · have h1 : (1 : ℝ) ≤ ‖z‖ := hz
      rw [mem_closedBall_zero_iff, hpn (norm_ne_zero_iff.1 (by linarith))]
      exact inv_le_one_of_one_le₀ h1
    · intro z hz
      have hz' : ‖z‖ = 1 := hz
      have h := G.ball_tubePoint (a := ⟨z, mem_sphere_zero_iff_norm.2 hz'⟩) (b := 0) (by simp)
      refine h.symm.trans (congrArg G.ball ?_)
      show tubePoint T (_, 0) = ‖z‖⁻¹ • collarMap T 0 (‖z‖⁻¹ • z, 0)
      simp only [hz', inv_one, one_smul, collarMap, tubePoint]
      norm_num
  set F : OnePoint ℂ → W := fun x => x.elim (G.ball 0) f with hF
  have hFc : Continuous F := by
    refine continuous_of_charts hfc ?_
    set k : ℂ → EuclideanSpace ℝ (Fin 4) := fun w => if w = 0 then 0 else p w⁻¹
    have hkn : ∀ w, ‖k w‖ ≤ ‖w‖ := fun w => by
      by_cases hw : w = 0
      · simp [k, hw]
      · simp [k, hw, hpn (inv_ne_zero hw)]
    have hk : Tendsto k (𝓝 0) (𝓝 0) := squeeze_zero_norm hkn (continuous_norm.tendsto' 0 0 norm_zero)
    have hb : ContinuousAt G.ball 0 := G.continuousOn_ball.continuousAt
      (closedBall_mem_nhds 0 one_pos)
    have h2 : Tendsto (G.ball ∘ k) (𝓝 0) (𝓝 (G.ball 0)) := hb.tendsto.comp hk
    rw [ContinuousAt, Function.comp_apply, infChart_zero]
    refine h2.congr' ?_
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
      (show ‖(0 : ℂ)‖ < 1 by simp)] with w hw
    by_cases hw0 : w = 0
    · subst hw0
      simp [k, infChart_zero, hF]
    · have h1 : ¬ ‖w⁻¹‖ ≤ 1 := by
        rw [norm_inv, not_le]
        exact (one_lt_inv₀ (norm_pos_iff.2 hw0)).2 hw
      rw [Function.comp_apply, Function.comp_apply, infChart_of_ne_zero hw0]
      simp only [hF, hf, OnePoint.elim_some, if_neg h1, k, if_neg hw0]
  refine Surjective.of_comp (g := (HomologicalComplex.homologyMap
    (singularChainMap ℤ (⟨F, hFc⟩ : C(OnePoint ℂ, W))) 2).hom) ?_
  rw [← LinearMap.coe_comp, ← ModuleCat.hom_comp]
  refine surjective_localClass_of_core G ⟨F, hFc⟩ (fun z hz => if_pos hz.le) fun x b hb e => ?_
  induction x using OnePoint.rec with
  | infty => exact absurd e (G.ball_ne_handle (by simp) (by simp) hb)
  | coe z =>
    have e' : f z = G.handle (0, b) := e
    by_cases hz : ‖z‖ ≤ 1
    · rw [hf] at e'
      simp only [hz, if_true] at e'
      have h := G.injOn_handle (show ((z, 0) : ℂ × ℂ) ∈ closedBox from
        ⟨mem_closedBall_zero_iff.2 hz, mem_closedBall_self zero_le_one⟩)
        (show ((0, b) : ℂ × ℂ) ∈ closedBox from
        ⟨mem_closedBall_self zero_le_one, mem_closedBall_zero_iff.2 hb⟩) e'
      rw [show z = 0 from congrArg Prod.fst h]
    · rw [hf] at e'
      simp only [hz, if_false] at e'
      have hz0 : z ≠ 0 := fun h => hz (by simp [h])
      exact absurd e' (G.ball_ne_handle
        (by rw [hpn hz0]; exact inv_le_one_of_one_le₀ (le_of_not_ge hz)) (by simp) hb)

include G in
/-- The second homology of a trace is infinite cyclic. -/
theorem nonempty_homologyTwo :
    Nonempty (((singularHomologyB ℤ 2).obj (TopCat.of W)) ≃ₗ[ℤ] (Fin 1 → ℤ)) := by
  have := G.t2Space
  have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace ↥(G.ball '' closedBall 0 1) := by
    have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).contractibleSpace
      ⟨0, mem_closedBall_self zero_le_one⟩
    have hc : Continuous ((closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).domRestrict G.ball) :=
      continuousOn_iff_continuous_domRestrict.1 G.continuousOn_ball
    have hr : G.ball '' closedBall 0 1 =
        range ((closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).domRestrict G.ball) :=
      (range_domRestrict G.ball _).symm
    rw [hr]
    exact (hc.isClosedEmbedding
      (injOn_iff_injective.1 G.injOn_ball)).isEmbedding.toHomeomorph.symm.contractibleSpace
  refine nonempty_homologyTwo_of_handles (K := closedBall (0 : ℂ) 1)
    ((isCompact_closedBall 0 1).image_of_continuousOn G.continuousOn_ball).isClosed
    (fun (_ : Fin 1) p => G.handle ((p.1 : ℂ), (p.2 : ℂ))) (fun _ =>
      G.continuousOn_handle.comp_continuous (by fun_prop) fun p => show ((p.1 : ℂ), (p.2 : ℂ)) ∈ closedBox from ⟨p.1.property, p.2.property⟩)
    (fun i j p q h => ⟨Subsingleton.elim i j, ?_⟩) (fun x => ?_) fun i p => ⟨?_, ?_⟩
  · have := G.injOn_handle ⟨p.1.2, p.2.2⟩ ⟨q.1.2, q.2.2⟩ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst this :)) (Subtype.ext (congrArg Prod.snd this :))
  · rcases G.exists_ball_or_handle x with ⟨p, hp, rfl⟩ | ⟨q, h1, h2, rfl⟩
    · exact Or.inl ⟨p, mem_closedBall_zero_iff.2 hp, rfl⟩
    · exact Or.inr ⟨0, (⟨q.1, mem_closedBall_zero_iff.2 h1⟩, ⟨q.2, mem_closedBall_zero_iff.2 h2⟩),
        rfl⟩
  · rintro ⟨y, hy, e⟩
    obtain ⟨a, ha, -⟩ := (G.ball_eq_handle_iff (mem_closedBall_zero_iff.1 hy)
      (mem_closedBall_zero_iff.1 p.1.2) (mem_closedBall_zero_iff.1 p.2.2)).1 e
    rw [← (show (a : ℂ) = p.1 from ha)]
    exact a.norm_coe
  · intro h
    exact ⟨_, mem_closedBall_zero_iff.2 (norm_tubePoint T _).le,
      G.ball_tubePoint (a := ⟨p.1, mem_sphere_zero_iff_norm.2 h⟩) (mem_closedBall_zero_iff.1 p.2.2)⟩

/-- A surjection between infinite cyclic groups is injective. -/
theorem injective_of_surjective_cyclic {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module ℤ M]
    [Module ℤ N] (eM : M ≃ₗ[ℤ] (Fin 1 → ℤ)) (eN : ℤ ≃ₗ[ℤ] N) {f : M →ₗ[ℤ] N}
    (hf : Surjective f) : Injective f := by
  let e : N ≃ₗ[ℤ] (Fin 1 → ℤ) := eN.symm.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm
  have h : Injective ((e.toLinearMap ∘ₗ f) ∘ₗ eM.symm.toLinearMap) :=
    OrzechProperty.injective_of_surjective_endomorphism _
      ((e.surjective.comp hf).comp eM.symm.surjective)
  intro a b hab
  refine eM.injective (h ?_)
  simp [hab]

include G in
/-- A map of the sphere whose class generates the second homology has a class which goes to a
generator at every cocore. -/
theorem surjective_localClass_of_surjective {σ : C(OnePoint ℂ, W)}
    (hσ : Surjective (HomologicalComplex.homologyMap (singularChainMap ℤ σ) 2).hom) {a₀ : ℂ}
    (h : ‖a₀‖ < 1) :
    Surjective (HomologicalComplex.homologyMap (singularChainMap ℤ σ) 2 ≫
      (cocoreChart G h).localClass ℤ 2).hom := by
  rw [localClass_cocoreChart_eq G h, ModuleCat.hom_comp, LinearMap.coe_comp]
  exact (surjective_localClass_cocoreChart G).comp hσ

include G in
/-- **The class of the sphere of a slice knot.**  The trace of a slice knot has a sphere in its
interior whose class generates the second homology. -/
theorem exists_sphere_surjective_homologyMap [IsManifold (𝓡∂ 4) ∞ W] (hK : Knot.IsSlice K) :
    ∃ S : InteriorSphere W, Surjective (HomologicalComplex.homologyMap
      (singularChainMap ℤ (⟨S.toFun, S.continuous⟩ : C(OnePoint ℂ, W))) 2).hom := by
  obtain ⟨S, hcore, hmeet⟩ := exists_sliceSphere G hK
  have h1 := surjective_localClass_of_core G ⟨S.toFun, S.continuous⟩
    (fun z hz => hcore z hz.le) fun x b hb e => (hmeet x (0, b) (by simp) hb e).2
  rw [ModuleCat.hom_comp, LinearMap.coe_comp] at h1
  obtain ⟨eM⟩ := nonempty_homologyTwo G
  obtain ⟨eN⟩ := relativeHomology.nonempty_linearEquiv_pi_compl_zero ℤ 2
  have hinj := injective_of_surjective_cyclic eM eN (surjective_localClass_cocoreChart G)
  refine ⟨S, fun y => ?_⟩
  obtain ⟨w, hw⟩ := h1 (((cocoreChart G (a₀ := 0) (by simp)).localClass ℤ 2).hom y)
  exact ⟨w, hinj hw⟩

end Kirby.ExoticTrace

end
