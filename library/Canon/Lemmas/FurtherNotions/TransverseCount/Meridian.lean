/-
The cochain that counts intersections with the middle disc of a bidisc.
-/
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Duality.Oriented.ConvexChartTop
import Canon.Lemmas.Lasagna.HandleClass.Degree
import Canon.Lemmas.Manifold.LocalCycleHomotopy
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.SmoothSign
import Canon.Lemmas.FurtherNotions.TransverseCount.BoxValue
import Canon.Lemmas.FurtherNotions.TransverseCount.DiskCollapse
import Canon.Lemmas.FurtherNotions.TransverseCount.PartialCochain
import Canon.Lemmas.FurtherNotions.TransverseCount.PlaneMaps
import Canon.Lemmas.FurtherNotions.TransverseCount.PointCocycle
import Canon.Lemmas.FurtherNotions.TransverseCount.Triangle

/-!
# The meridian cochain of a bidisc

Let a bidisc `D² × D²` be embedded in a space `Y`.  Off the outer part of the second disc there is a
two-cochain that is a cocycle, vanishes off the disc `0 × D²`, has the value `1` on a triangle round
this disc, and counts the intersections of a closed oriented surface with it.

## Main definitions and results

* `TransverseCount.normalPart e`: the first coordinate of the points of the bidisc.
* `TransverseCount.exists_meridianCochain`: the cochain.
-/

open AlgebraicTopology FloerTheory.NegativeDefinite.TraceSquare Metric Module Set Topology
open SingularSimplex (affineSimplex)
open scoped Manifold

noncomputable section

namespace TransverseCount

variable {Y : Type} [TopologicalSpace Y] {e : C(↥fullHandle, Y)}

open Classical in
/-- The first coordinate of a point of the bidisc, and a vector of length one off the bidisc. -/
def normalPart (e : C(↥fullHandle, Y)) (y : Y) : Plane :=
  if h : ∃ q, e q = y then (h.choose : Plane × Plane).1 else !₂[1, 0]

theorem normalPart_apply (he : Function.Injective e) (q : ↥fullHandle) :
    normalPart e (e q) = (q : Plane × Plane).1 := by
  have h : ∃ p, e p = e q := ⟨q, rfl⟩
  rw [normalPart, dif_pos h, he h.choose_spec]

theorem norm_normalPart_of_notMem {y : Y} (hy : y ∉ range e) : ‖normalPart e y‖ = 1 := by
  have h : ¬∃ q, e q = y := hy
  rw [normalPart, dif_neg h, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp

/-- The first coordinate vanishes on the middle disc alone. -/
theorem normalPart_eq_zero_iff (he : Function.Injective e) {y : Y} :
    normalPart e y = 0 ↔ y ∈ middleDisc e := by
  constructor
  · intro h
    by_cases hy : y ∈ range e
    · obtain ⟨q, rfl⟩ := hy
      exact ⟨q, (normalPart_apply he q).symm.trans h, rfl⟩
    · have := norm_normalPart_of_notMem hy
      rw [h, norm_zero] at this
      exact absurd this zero_ne_one
  · rintro ⟨q, hq, rfl⟩
    exact (normalPart_apply he q).trans hq

/-- The outer part of the second disc of a bidisc. -/
def rim (e : C(↥fullHandle, Y)) : Set Y := e '' {q | 7 / 8 ≤ ‖(q : Plane × Plane).2‖}

variable [T2Space Y]

theorem isClosed_rim (e : C(↥fullHandle, Y)) : IsClosed (rim e) := by
  have : CompactSpace ↥fullHandle := isCompact_iff_compactSpace.1
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  exact ((isClosed_le continuous_const (by fun_prop)).isCompact.image e.continuous).isClosed

/-- Off the outer part the first coordinate, collapsed onto the sphere, is continuous. -/
theorem continuousAt_diskCollapse_normalPart (he : Function.Injective e)
    (hopen : ∀ U : Set (Plane × Plane), IsOpen U → U ⊆ ball 0 1 ×ˢ ball 0 1 →
      IsOpen (e '' (Subtype.val ⁻¹' U))) {y : Y} (hy : y ∉ rim e) :
    ContinuousAt (fun y => diskCollapse (normalPart e y)) y := by
  have : CompactSpace ↥fullHandle := isCompact_iff_compactSpace.1
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  by_cases hV : y ∈ e '' {q | ‖(q : Plane × Plane).1‖ ≤ 3 / 4}
  · -- inside the bidisc
    obtain ⟨q, hq, rfl⟩ := hV
    have hq2 : ‖(q : Plane × Plane).2‖ < 7 / 8 := not_le.1 fun h => hy ⟨q, h, rfl⟩
    have hU : range e ∈ 𝓝 (e q) := Filter.mem_of_superset
      ((hopen _ (isOpen_ball.prod isOpen_ball) subset_rfl).mem_nhds ⟨q,
        ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt hq (by norm_num)),
          mem_ball_zero_iff.2 (hq2.trans (by norm_num))⟩, rfl⟩) (image_subset_range _ _)
    refine ContinuousOn.continuousAt (s := range e) ?_ hU
    rw [← image_univ, (e.continuous.isClosedEmbedding he).isInducing.continuousOn_image_iff]
    have h := diskCollapse.continuous.comp (continuous_fst.comp (continuous_subtype_val (p := (· ∈
      fullHandle))))
    exact h.continuousOn.congr fun p _ => congrArg diskCollapse (normalPart_apply he p)
  · -- where everything goes to the pole
    have hc : IsClosed (e '' {q | ‖(q : Plane × Plane).1‖ ≤ 3 / 4}) :=
      ((isClosed_le (by fun_prop) continuous_const).isCompact.image e.continuous).isClosed
    refine (continuousAt_const (y := Lasagna.northPole)).congr ?_
    filter_upwards [hc.isOpen_compl.mem_nhds hV] with z hz
    refine (diskCollapse_of_le ?_).symm
    by_cases h : z ∈ range e
    · obtain ⟨p, rfl⟩ := h
      rw [normalPart_apply he]
      exact (not_le.1 fun h => hz ⟨p, h, rfl⟩).le
    · rw [norm_normalPart_of_notMem h]
      norm_num

/-- The value of a cochain of the sphere on the triangle round the origin. -/
private theorem isLocalCycleAt_push_lowerTriangle {oS : Manifold.Orientation (𝓡 2) Lasagna.S2}
    (hoS : (Manifold.Orientation.euclidean 2).PreservesAt oS diskCollapse 0)
    {h : C(Plane, Lasagna.S2)}
    (hh : ∀ w, h w = diskCollapse (clip (1 / 2) (frontTriangle w))) :
    Manifold.IsLocalCycleAt oS (singularChainPush 2 h lowerTriangle) (diskCollapse 0) := by
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have hc : frontTriangle (Manifold.FlatTorus.cubeCentre 2) = 0 := by
    refine frontTriangle_eq_zero_iff.2 ?_
    ext i
    fin_cases i <;> simp [Manifold.FlatTorus.cubeCentre_apply] <;> norm_num
  have hD : IsOpen {w : Plane | ‖frontTriangle w‖ < 1 / 4} :=
    isOpen_lt continuous_frontTriangle.norm continuous_const
  have hhD : ∀ w, ‖frontTriangle w‖ < 1 / 4 → h w = diskCollapse (frontTriangle w) := fun w hw => by
    rw [hh, clip_of_le h2 (hw.le.trans (by norm_num))]
  have hcD : ‖frontTriangle (Manifold.FlatTorus.cubeCentre 2)‖ < 1 / 4 := by rw [hc]; simp
  have huniq : ∀ v w, ‖frontTriangle w‖ < 1 / 4 → h v = h w → v = w := fun v w hw e => by
    rw [hh, hhD w hw] at e
    exact frontTriangle_injective (eq_of_clip_eq h2 (eq_of_diskCollapse_eq hw e)
      (hw.trans (by norm_num)))
  have hs : oS.HasLocalSign h (Manifold.FlatTorus.cubeCentre 2) 1 := by
    have h1 := Manifold.Orientation.hasLocalSign_of_preservesAt hoS mdifferentiableAt_diskCollapse
      (Filter.Eventually.of_forall fun _ => diskCollapse.continuous.continuousAt)
    rw [← hc] at h1
    exact h1.comp_frontTriangle.congr (by
      filter_upwards [hD.mem_nhds hcD] with w hw
      exact (hhD w hw).symm)
  have := hs.isLocalCycleAt_push hD hcD (fun v _ w hw => huniq v w hw) (fun v => huniq v _ hcD)
    isLocalCycleAt_lowerTriangle
  rwa [one_smul, hhD _ hcD, hc] at this

/-- **The meridian cochain.**  Off the outer part of the second disc there is a two-cochain that is
a cocycle, vanishes off the middle disc, has the value `1` on a triangle round this disc, and counts
the intersections of a closed oriented surface with it. -/
theorem exists_meridianCochain (he : Function.Injective e)
    (hopen : ∀ U : Set (Plane × Plane), IsOpen U → U ⊆ ball 0 1 ×ˢ ball 0 1 →
      IsOpen (e '' (Subtype.val ⁻¹' U))) :
    ∃ w : singularCochain Y ℤ 2, IsVanishingOn (singularCoboundary ℤ Y ℤ 2 w) (rim e)ᶜ ∧
      IsVanishingOn w ((rim e)ᶜ ∩ (middleDisc e)ᶜ) ∧
      (∀ {r : ℝ} (hr : r ∈ Ioo (3 / 4 : ℝ) 1), r < 7 / 8 →
        w (affineSimplex (e.comp (frontMap hr)) ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) = 1) ∧
      ∀ {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace Plane F] [IsManifold (𝓡 2) 1 F]
        {oF : Manifold.Orientation (𝓡 2) F} {a : singularChain F 2},
        Manifold.IsFundamentalCycle oF a → ∀ f : C(F, Y), (∀ y, f y ∉ rim e) →
        ∀ {ι : Type} [Fintype ι] {x : ι → F}, Function.Injective x →
        (∀ y, f y ∈ middleDisc e ↔ y ∈ range x) →
        (∀ i, MDifferentiableAt (𝓡 2) (𝓡 2) (fun y => normalPart e (f y)) (x i)) →
        ∀ {ε : ι → ℤ}, (∀ i, ε i = 1 ∧ oF.PreservesAt (Manifold.Orientation.euclidean 2)
            (fun y => normalPart e (f y)) (x i) ∨
          ε i = -1 ∧ oF.PreservesAt (-Manifold.Orientation.euclidean 2)
            (fun y => normalPart e (f y)) (x i)) →
        Finsupp.linearCombination ℤ w (singularChainPush 2 f a) = ∑ i, ε i := by
  obtain ⟨oS, hoS⟩ := exists_preservesAt_diskCollapse
  have hO : IsOrientation fun (z : singularChain Lasagna.S2 2) x =>
      Manifold.IsLocalCycleAt oS z x :=
    Manifold.isOrientation_isLocalCycleAt oS finrank_euclideanSpace_fin (by norm_num)
      fun x => BoundarylessManifold.isInteriorPoint
  obtain ⟨θ, hθ, hθ1⟩ := hO.exists_pointCocycle two_ne_zero (diskCollapse 0)
  have hθK : IsVanishingOn θ {diskCollapse 0}ᶜ := mem_relativeCochains_iff_isVanishingOn.1 hθ.1
  have hθd : singularCoboundary ℤ _ ℤ 2 θ = 0 := mem_singularCocycles.1 hθ.2
  let c : C(↥(rim e)ᶜ, Lasagna.S2) := ⟨fun y => diskCollapse (normalPart e y),
    continuous_iff_continuousAt.2 fun y => ContinuousAt.comp (f := Subtype.val)
      (continuousAt_diskCollapse_normalPart he hopen y.2) continuous_subtype_val.continuousAt⟩
  have hpull : ∀ {X : Type} [TopologicalSpace X] (g : C(X, Y)) (hg : ∀ x, g x ∈ (rim e)ᶜ)
      (z : singularChain X 2), Finsupp.linearCombination ℤ (partialPullback c θ)
        (singularChainPush 2 g z) = Finsupp.linearCombination ℤ θ
          (singularChainPush 2 (c.comp ⟨fun x => ⟨g x, hg x⟩, g.continuous.subtype_mk hg⟩) z) :=
    fun {X} _ g hg z => by
      rw [← linearCombination_singularCochainMap_eq (R := ℤ),
        ← linearCombination_singularCochainMap_eq (R := ℤ), ← singularCochainMap_partialPullback]
      rfl
  refine ⟨partialPullback c θ, isVanishingOn_singularCoboundary_partialPullback c hθd,
    hθK.partialPullback fun y hy h => hy ((normalPart_eq_zero_iff he).1
      (eq_zero_of_diskCollapse_eq h)), fun {r} hr hr' => ?_, ?_⟩
  · -- the triangle
    have hr0 : (0 : ℝ) < r := by linarith [hr.1]
    have hN : ∀ v, e (frontMap hr v) ∈ (rim e)ᶜ := fun v ⟨q, hq, hqv⟩ => by
      obtain rfl := he hqv
      exact absurd (lt_of_le_of_lt (norm_clip_le hr0 !₂[-1, -1]) hr') (not_lt.2 hq)
    have h2 := isLocalCycleAt_push_lowerTriangle hoS (h := c.comp
      ⟨fun v => ⟨e (frontMap hr v), hN v⟩, (e.comp (frontMap hr)).continuous.subtype_mk hN⟩)
      fun v => congrArg diskCollapse (normalPart_apply he _)
    have h1 := (hpull (e.comp (frontMap hr)) hN lowerTriangle).trans
      (hθ1 _ h2 (h2.singularChainBoundary_mem finrank_euclideanSpace_fin))
    rw [lowerTriangle, singularChainPush_single, Finsupp.linearCombination_single, one_smul] at h1
    exact h1
  · -- the surface
    intro F _ _ _ _ oF a ha f hf ι _ x hx hpre hd ε hε
    obtain ⟨U, hU, μ, -, hμ⟩ := hO.exists_nhds (diskCollapse 0)
    have hμ0 := hμ _ (mem_of_mem_nhds hU)
    have hfx : ∀ i, normalPart e (f (x i)) = 0 := fun i =>
      (normalPart_eq_zero_iff he).2 ((hpre _).2 ⟨i, rfl⟩)
    rw [hpull f hf]
    have h := Manifold.homologousRel_push_sum_signs (o := oF) (o' := oS)
      finrank_euclideanSpace_fin finrank_euclideanSpace_fin hx
      (fun i => BoundarylessManifold.isInteriorPoint) (z := a) ?_ (fun i => ?_)
      (c.comp ⟨fun x => ⟨f x, hf x⟩, f.continuous.subtype_mk hf⟩) (q := diskCollapse 0)
      BoundarylessManifold.isInteriorPoint (fun i => congrArg diskCollapse (hfx i))
      (fun y hy => (hpre y).1 ((normalPart_eq_zero_iff he).1 (eq_zero_of_diskCollapse_eq hy)))
      (fun i => ?_) (ε := ε) (fun i => ?_) hμ0
    · rw [h.linearCombination_eq hθK hθd, map_zsmul, hθ1 _ hμ0
        (hμ0.singularChainBoundary_mem finrank_euclideanSpace_fin), smul_eq_mul, mul_one]
    · exact singularChainsIn_mono (by rw [ModelWithCorners.Boundaryless.boundary_eq_empty]; simp) _
        ha.2.1
    · exact ha.2.2 _ BoundarylessManifold.isInteriorPoint
    · exact MDifferentiableAt.comp (g := diskCollapse) (f := fun y => normalPart e (f y)) (x i)
        ((hfx i).symm ▸ mdifferentiableAt_diskCollapse) (hd i)
    · have hP : (Manifold.Orientation.euclidean 2).PreservesAt oS diskCollapse
          (normalPart e (f (x i))) := (hfx i).symm ▸ hoS
      have hD : MDifferentiableAt (𝓡 2) (𝓡 2) diskCollapse (normalPart e (f (x i))) :=
        (hfx i).symm ▸ mdifferentiableAt_diskCollapse
      exact (hε i).imp (fun h => ⟨h.1, hP.comp (f := fun y => normalPart e (f y)) h.2 hD (hd i)⟩)
        fun h => ⟨h.1, hP.neg.comp (f := fun y => normalPart e (f y)) h.2 hD (hd i)⟩

end TransverseCount
