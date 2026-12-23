/-
The properties of the path of a long neck.
-/
import Canon.Lemmas.FloerAnalysis.CPT.EnergyStrip
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckGeometry
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.StabPath
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.StabPathSum

/-!
# The properties of the path of a long neck

The path is the complex structure where a point lies in a band off the annulus of the cut-off and
the split path where one point is inside a circle outside that annulus.  With two points inside
the circle of radius one it is the complex structure on the other points, and, near the crossing
tuples, the sum in the torus is holomorphic for it.  Where a point is in the annulus its graphs
have squares at most four times the area.

## Main results

* `FloerAnalysis.Stab.IsNeckZone.exists_frame_stabPath`,
  `FloerAnalysis.Stab.IsNeckZone.stabPath_eq_I_band`,
  `FloerAnalysis.Stab.IsNeckZone.stabPath_eq_split`,
  `FloerAnalysis.Stab.IsNeckZone.mfderiv_map_stabPath`,
  `FloerAnalysis.Stab.IsNeckZone.mfderiv_torusSum_stabPath`,
  `FloerAnalysis.Stab.IsNeckZone.stabPath_energy_le`.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery
open PairBlend

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {m : ℕ} {c c₀ : BoundaryCoordinates X 1} {r B l : ℝ} {β : ℂ → ℝ}
  {χ₃ : SymmetricProductSpace X m → ℝ} {κ : AngleTorus → ℝ}
  {K₃ : Set (SymmetricProductSpace X m)}

namespace IsNeckZone

variable (h : IsNeckZone c c₀ r B l β χ₃ κ K₃)

include h

/-- Four times the factor of the coordinate is at most the radius. -/
theorem four_mul_le : 4 * l ≤ r := by linarith [h.long, h.shrunk.pos]

/-- Four times the factor of the coordinate is at most one. -/
theorem four_mul_le_one : 4 * l ≤ 1 := by linarith [h.four_mul_le, h.radius, h.cutoff.pos]

/-- A point in a band off the closed annulus of the cut-off is off the image of the core. -/
theorem notMem_core_of_band {y : SymmetricProductSpace (ModelSurface c) (m + 1 + 1)} {a b : ℝ}
    (hla : 4 * l ≤ a) (hb : b ≤ 3) (hab : b ≤ r ∨ 2 * r ≤ a)
    (hy : ∃ z ∈ points y, z ∈ neckBand c c₀ a b) :
    y ∉ neckZoneChart c c₀ r '' zoneCore r K₃ := by
  rintro ⟨q, hq, rfl⟩
  obtain ⟨z, hz, hzb⟩ := hy
  obtain ⟨x, ⟨hx, hx₀, hax, hxb⟩, rfl⟩ := hzb
  obtain ⟨a', has, -, hval, hpts, hnew, hold⟩ := h.points_zone (h.zoneCore_subset hq)
  rw [hpts, Multiset.mem_cons, Multiset.mem_cons] at hz
  rcases hz with hz | hz | hz
  · obtain ⟨-, hlt⟩ := h.shrunk.norm_lt_of_mem_newMap_target hx (hz ▸ hnew.1)
    linarith
  · obtain rfl := (oldMap c).injOn hx has hz
    obtain ⟨h1, h2⟩ := hq.2.1
    rw [← hval] at h1 h2
    rcases hab with hab | hab <;> linarith
  · obtain ⟨x', hx', hxx⟩ := Multiset.mem_map.1 hz
    obtain rfl := (oldMap c).injOn (hold x' hx').1 hx hxx
    linarith [norm_coord_of_mem_farSide
      (((h.mem_source_iff).1 (h.zoneCore_subset hq)).1 x' hx') hx₀]

open Classical in
/-- On the zone two points are inside a circle outside the annulus. -/
theorem countP_zone {q : SymmetricProductSpace X m × (ℂ × AngleTorus)}
    (hq : q ∈ (neckZoneChart c c₀ r).source) {ρ : ℝ} (hlρ : 4 * l ≤ ρ) (hρ : ρ ≤ 3)
    (hζ : ‖q.2.1‖ < ρ) :
    (points (neckZoneChart c c₀ r q)).countP (· ∈ innerSide c c₀ ρ) = 2 := by
  obtain ⟨a, has, ha₀, hval, hpts, hnew, hold⟩ := h.points_zone hq
  rw [hpts, Multiset.countP_cons_of_pos _ (show _ ∈ innerSide c c₀ ρ from Or.inl hnew.1),
    Multiset.countP_cons_of_pos _ ((h.shrunk.oldMap_mem_innerSide_iff hlρ has).2
      ⟨ha₀, hval.symm ▸ hζ⟩), Multiset.countP_eq_zero.2]
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  exact (hold x hx).2 ρ hlρ hρ

/-- **The sum in the torus on the zone.** -/
theorem torusSum_zone {q : SymmetricProductSpace X m × (ℂ × AngleTorus)}
    (hq : q ∈ (neckZoneChart c c₀ r).source) :
    torusSum (pinchMap c (neckFunction c₀ β l)) (neckZoneChart c c₀ r q) =
      (torusBlend (l / 4) β q.2).2 := by
  obtain ⟨hfar, -, -⟩ := (h.mem_source_iff).1 hq
  obtain ⟨a, has, ha₀, hval, hpts, -, hold⟩ := h.points_zone hq
  rw [h.shrunk.torusSum_eq_blend h.cutoff h.four_mul_le has ha₀ hpts ?_, hval,
    pinchMap_newMap c _ ((mem_zoneChart_source _ _ _ _ _ _ _).1 hq).2.2.2.1.1]
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  exact h.shrunk.pinchMap_eq_center h.cutoff h.four_mul_le (hold x hx).1 fun hx₀ => by
    linarith [norm_coord_of_mem_farSide (hfar x hx) hx₀, h.radius, h.cutoff.pos]

variable {χ : AngleTorus → ℝ}
  {J : ℝ → ∀ x : SymmetricProductSpace X (m + 1),
    TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x}
  {V : Set (SymmetricProductSpace X (m + 1))}
  (hV : ∀ x : SymmetricProductSpace X (m + 1),
    (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → x ∈ V)
  (hJI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace X (m + 1),
    (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → ∀ v : Fin (m + 1) → ℂ, J s x v = Complex.I • v)
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (neckNearDiagonal c V) g
    (neckBasePath c χ J))

include hV hJI hJ in
/-- **The path is `i` in the bands.** -/
theorem stabPath_eq_I_band {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : SymmetricProductSpace (ModelSurface c) (m + 1 + 1)} {a b : ℝ} (hla : 4 * l ≤ a)
    (hb : b ≤ 3) (hab : b ≤ r ∨ 2 * r ≤ a) (hy : ∃ z ∈ points y, z ∈ neckBand c c₀ a b)
    (v : Fin (m + 1 + 1) → ℂ) :
    stabPath c c₀ r χ χ₃ κ l β J s y v = Complex.I • v :=
  (h.stabPath_eq_base hV hJ hs (h.notMem_core_of_band hla hb hab hy) v).trans
    (neckBasePath_eq_I_of_band hJI h.shrunk hs hla hy v)

include hV hJ in
/-- **The path is `i` at a point off the disc and off the others of the core** on the tuples
through which the old path is `i`. -/
theorem stabPath_eq_I_of_point {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : SymmetricProductSpace (ModelSurface c) (m + 1 + 1)} {a : X}
    (ha₀ : a ∉ (c₀.coord 0).source) (haK : ∀ x ∈ K₃, a ∉ points x) (hay : oldMap c a ∈ points y)
    (hJa : ∀ x : SymmetricProductSpace X (m + 1), a ∈ points x → ∀ v : Fin (m + 1) → ℂ,
      J s x v = Complex.I • v) (v : Fin (m + 1 + 1) → ℂ) :
    stabPath c c₀ r χ χ₃ κ l β J s y v = Complex.I • v := by
  have hac : a ∉ (c.coord 0).source := fun h' => ha₀ ((h.shrunk.mem_source a).1 h').1
  have ha : a ∈ (oldMap c).source := by
    rw [oldMap_source]
    exact notMem_small_disc c hac
  refine (h.stabPath_eq_base hV hJ hs ?_ v).trans
    (neckBasePath_eq_I_of_point ha hay
      (oldMap_notMem_torusBand h.shrunk ha fun h' => absurd h' ha₀) hJa v)
  rintro ⟨q, hq, rfl⟩
  obtain ⟨a', has, ha₀', -, hpts, hnew, hold⟩ := h.points_zone (h.zoneCore_subset hq)
  rw [hpts, Multiset.mem_cons, Multiset.mem_cons] at hay
  rcases hay with hz | hz | hz
  · exact ha₀ (h.shrunk.norm_lt_of_mem_newMap_target ha (hz ▸ hnew.1)).1
  · exact ha₀ ((oldMap c).injOn ha has hz ▸ ha₀')
  · obtain ⟨x', hx', hxx⟩ := Multiset.mem_map.1 hz
    exact haK q.1 hq.1 ((oldMap c).injOn (hold x' hx').1 ha hxx ▸ hx')

include hV hJ in
/-- **The path is the split path where one point is inside a circle outside the annulus.** -/
theorem stabPath_eq_split [CompactSpace X]
    (hχ0 : ∀ e ∈ (torusCoordinates.coord 0).symm '' ball 0 (7 / 2), χ e = 0) {ρ : ℝ}
    (hlρ : 4 * l ≤ ρ) (hρr : 2 * r < ρ) (hρ : ρ ≤ 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : SymmetricProductSpace (ModelSurface c) (m + 1 + 1)}
    (hy : y ∈ (splitChart (d := m + 1) (outerPiece c c₀ ρ) (isOpen_innerSide c c₀ ρ)
      (disjoint_outerPiece_innerSide c c₀ ρ)).target) (v : Fin (m + 1 + 1) → ℂ) :
    stabPath c c₀ r χ χ₃ κ l β J s y v = splitPath (outerPiece c c₀ ρ) (isOpen_innerSide c c₀ ρ)
      (disjoint_outerPiece_innerSide c c₀ ρ) (torusFunction c χ) J s y v := by
  refine (h.stabPath_eq_base hV hJ hs ?_ v).trans
    (neckBasePath_eq_split h.shrunk.target hχ0 s hy v)
  rintro ⟨q, hq, rfl⟩
  classical
  have h1 := ((mem_splitChart_target_iff _ _ _).1 hy).2
  rw [h.countP_zone (h.zoneCore_subset hq) hlρ hρ (hq.2.1.2.trans_lt hρr)] at h1
  omega

include hV hJI hJ in
open Classical in
/-- **With two points inside the circle of radius one the path is `i` on the others.** -/
theorem mfderiv_map_stabPath [CompactSpace X] {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : SymmetricProductSpace (ModelSurface c) (m + 1 + 1)} {a : ModelSurface c}
    (hy : ∀ b ∈ points y, b ∈ innerSide c c₀ 1 ∪ (closure (innerSide c c₀ 1))ᶜ)
    (h2 : (points y).countP (· ∈ innerSide c c₀ 1) = 2) {f : ModelSurface c → ModelSurface c}
    (hfa : ∀ b ∈ innerSide c c₀ 1, f b = a) (hfb : ∀ b ∉ innerSide c c₀ 1, f b = b)
    (v : Fin (m + 1 + 1) → ℂ) :
    mfderiv 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) (SymmetricProductSpace.map f) y
        (stabPath c c₀ r χ χ₃ κ l β J s y v) =
      Complex.I • (show Fin (m + 1 + 1) → ℂ from
        mfderiv 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ)
          (SymmetricProductSpace.map f) y v) := by
  have hd : MDifferentiableAt 𝓘(ℂ, Fin (m + 1 + 1) → ℂ) 𝓘(ℂ, Fin (m + 1 + 1) → ℂ)
      (SymmetricProductSpace.map f) y := by
    refine mdifferentiableAt_map fun b hb => ?_
    rcases hy b hb with hin | hout
    · filter_upwards [(isOpen_innerSide c c₀ 1).mem_nhds hin] with x hx
      refine (mdifferentiableAt_const (c := a)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_innerSide c c₀ 1).mem_nhds hx] with x' hx' using hfa x' hx'
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hout] with x hx
      refine mdifferentiableAt_id.congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with x' hx' using
        hfb x' fun h' => hx' (subset_closure h')
  set D : (Fin (m + 1 + 1) → ℂ) →L[ℝ] (Fin (m + 1 + 1) → ℂ) :=
    mfderiv 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) (SymmetricProductSpace.map f) y
  have hDI : ∀ w : Fin (m + 1 + 1) → ℂ, D (Complex.I • w) = Complex.I • D w :=
    mfderiv_smul_I_of_mdifferentiableAt hd
  show D (stabPath c c₀ r χ χ₃ κ l β J s y v) = Complex.I • D v
  by_cases hcore : y ∈ neckZoneChart c c₀ r '' zoneCore r K₃
  swap
  · rw [h.stabPath_eq_base hV hJ hs hcore,
      neckBasePath_eq_I_of_two hJI h.shrunk hs h.four_mul_le_one h2.ge]
    exact hDI v
  obtain ⟨q, hqc, rfl⟩ := hcore
  have hq := h.zoneCore_subset hqc
  set Z := neckZoneChart (m := m) c c₀ r
  have hZ : ContMDiffOn (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) ∞ Z Z.source :=
    contMDiffOn_zoneChart _ _ _ _ _ _ _ (contMDiffOn_oldPiece c).1 (contMDiffOn_oldPiece c).2
      (contMDiffOn_neckAnnulus c₀ r).2 (contMDiffOn_puncturedPiece c).1
  have hZ' : ContMDiffOn 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) (zoneModel m) ∞ Z.symm Z.target :=
    contMDiffOn_zoneChart_symm _ _ _ _ _ _ _ (contMDiffOn_oldPiece c).1 (contMDiffOn_oldPiece c).2
      (contMDiffOn_neckAnnulus c₀ r).1 (contMDiffOn_puncturedPiece c).2
  obtain ⟨⟨v', u⟩, rfl⟩ : ∃ u, neckZoneDeriv c c₀ r q u = v :=
    ⟨_, (chartDeriv_inverse hZ hZ' hq).2 v⟩
  -- the pair of points is collapsed
  have hzero : ∀ w : ℂ × ℂ, D (neckZoneDeriv c c₀ r q (0, w)) = 0 := by
    have hι : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (zoneModel m)
        (fun p : ℂ × AngleTorus => ((q.1, p) : SymmetricProductSpace X m × (ℂ × AngleTorus))) q.2
        ((0 : ℂ × ℂ →L[ℝ] Fin m → ℂ).prod (ContinuousLinearMap.id ℝ (ℂ × ℂ))) :=
      (hasMFDerivAt_const q.1 q.2).prodMk (hasMFDerivAt_id q.2)
    have hG := HasMFDerivAt.comp q.2
      (MDifferentiableAt.hasMFDerivAt (I := 𝓘(ℝ, Fin (m + 1 + 1) → ℂ))
        (I' := 𝓘(ℝ, Fin (m + 1 + 1) → ℂ)) (f := SymmetricProductSpace.map f) (x := Z q)
        ⟨hd.1, hd.2.restrictScalars ℝ⟩)
      (HasMFDerivAt.comp q.2
        ((hZ.mdifferentiableOn (by simp)).mdifferentiableAt
          (Z.open_source.mem_nhds hq)).hasMFDerivAt hι)
    have hval : ∀ p : ℂ × AngleTorus, (q.1, p) ∈ Z.source →
        points (SymmetricProductSpace.map f (Z (q.1, p))) =
          a ::ₘ a ::ₘ (points q.1).map (oldMap c) := by
      intro p hp
      obtain ⟨a', has, ha₀, hval, hpts, hnew, hold⟩ := h.points_zone hp
      rw [points_map, hpts, Multiset.map_cons, Multiset.map_cons, hfa _ (Or.inl hnew.1), hfa]
      · refine congrArg _ (congrArg _ ?_)
        conv_rhs => rw [← Multiset.map_id ((points q.1).map (oldMap c))]
        refine Multiset.map_congr rfl fun z hz => ?_
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
        exact hfb _ ((hold x hx).2 1 h.four_mul_le_one (by norm_num))
      · refine (h.shrunk.oldMap_mem_innerSide_iff h.four_mul_le_one has).2 ⟨ha₀, ?_⟩
        rw [hval]
        linarith [((h.mem_source_iff).1 hp).2.1.2, h.radius]
    have hc : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ)
        (SymmetricProductSpace.map f ∘ Z ∘ fun p : ℂ × AngleTorus => (q.1, p)) q.2
        (0 : ℂ × ℂ →L[ℝ] Fin (m + 1 + 1) → ℂ) := by
      refine (hasMFDerivAt_const (SymmetricProductSpace.map f (Z q)) q.2).congr_of_eventuallyEq ?_
      filter_upwards [(Z.open_source.preimage (continuous_const.prodMk continuous_id)).mem_nhds
        (show (q.1, q.2) ∈ Z.source from hq)] with p hp
      exact SymmetricProductSpace.ext ((hval p hp).trans (hval q.2 hq).symm)
    intro w
    exact ContinuousLinearMap.ext_iff.1 (hasMFDerivAt_unique hG hc) w
  rw [stabPath_apply]
  swap
  · exact hq
  have hsplit : ∀ (a₁ : Fin m → ℂ) (w : ℂ × ℂ), D (neckZoneDeriv c c₀ r q (a₁, w)) =
      D (neckZoneDeriv c c₀ r q (a₁, 0)) := fun a₁ w => by
    conv_lhs => rw [show (a₁, w) = (a₁, (0 : ℂ × ℂ)) + (0, w) by simp, map_add, map_add, hzero,
      add_zero]
  rw [hsplit, hsplit v' u, ← hDI]
  refine congrArg D ?_
  rw [← zoneDeriv_smul_I _ _ _ _ _ _ _ (contMDiffOn_oldPiece c).1 (contMDiffOn_oldPiece c).2
      (contMDiffOn_neckAnnulus c₀ r).2 (contMDiffOn_puncturedPiece c).1 hq]
  exact congrArg _ (Prod.ext rfl (smul_zero _).symm)

include hV hJI hJ in
open Classical in
/-- **Near the crossing tuples the sum in the torus is holomorphic** for the path. -/
theorem mfderiv_torusSum_stabPath [CompactSpace X]
    (hκ1 : ∀ e ∉ (torusCoordinates.coord 0).symm '' ball 0 (11 / 4), κ e = 1)
    {O : Set (SymmetricProductSpace X (m + 1))}
    (hO : ∀ x ∈ O, ∃ (b : X) (x₃ : SymmetricProductSpace X m), points x = b ::ₘ points x₃ ∧
      χ₃ x₃ = 1 ∧ ∀ a ∈ points x₃, a ∈ farSide c₀)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {y : SymmetricProductSpace (ModelSurface c) (m + 1 + 1)}
    (h2 : (points y).countP (· ∈ innerSide c c₀ 1) = 2)
    (hyO : SymmetricProductSpace.map (oldRetract c c₀ 1) y ∈
      (fun x => appendPoint (x, c₀.point 0)) '' O)
    (hsum : torusSum (pinchMap c (neckFunction c₀ β l)) y ∉
      (torusCoordinates.coord 0).symm '' closedBall 0 3)
    (v : Fin (m + 1 + 1) → ℂ) :
    mfderiv 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) 𝓘(ℝ, ℂ)
        (torusSum (pinchMap c (neckFunction c₀ β l))) y
        (stabPath c c₀ r χ χ₃ κ l β J s y v) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) 𝓘(ℝ, ℂ)
        (torusSum (pinchMap c (neckFunction c₀ β l))) y v) := by
  set π' := pinchMap c (neckFunction c₀ β l) with hπ'
  by_cases hann : ∃ a ∈ (oldMap c).source, a ∈ (c₀.coord 0).source ∧
      (r ≤ ‖c₀.coord 0 a‖ ∧ ‖c₀.coord 0 a‖ ≤ 2 * r) ∧ oldMap c a ∈ points y
  swap
  · -- no point in the annulus of the cut-off
    have hcore : y ∉ neckZoneChart c c₀ r '' zoneCore r K₃ := by
      rintro ⟨q, hq, rfl⟩
      obtain ⟨a, has, ha₀, hval, hpts, -, -⟩ := h.points_zone (h.zoneCore_subset hq)
      exact hann ⟨a, has, ha₀, hval.symm ▸ hq.2.1, hpts ▸
        Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)⟩
    rw [h.stabPath_eq_base hV hJ hs hcore,
      neckBasePath_eq_I_of_two hJI h.shrunk hs h.four_mul_le_one h2.ge]
    refine mfderiv_smul_I_of_mdifferentiableAt (mdifferentiableAt_torusSum fun z hz =>
      h.shrunk.eventually_mdifferentiableAt_pinchMap h.cutoff h.four_mul_le
        fun a ha haz ha₀ => ?_) v
    by_contra hcon
    push Not at hcon
    exact hann ⟨a, ha, ha₀, hcon, haz.symm ▸ hz⟩
  -- a point in the annulus: the tuple is on the zone
  obtain ⟨a, has, ha₀, ⟨hra, har⟩, hay⟩ := hann
  have hr := h.cutoff.pos
  have hain : oldMap c a ∈ innerSide c c₀ 1 :=
    (h.shrunk.oldMap_mem_innerSide_iff h.four_mul_le_one has).2 ⟨ha₀, by linarith [h.radius]⟩
  obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hay
  rw [hrest, Multiset.countP_cons_of_pos _ hain] at h2
  have h2' : rest.countP (· ∈ innerSide c c₀ 1) + 1 = 2 := h2
  obtain ⟨b, hb, hbin⟩ := Multiset.countP_pos.1
    (show 0 < rest.countP (· ∈ innerSide c c₀ 1) by omega)
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hb
  rw [Multiset.countP_cons_of_pos _ hbin] at h2
  have hRout : ∀ z ∈ R, z ∉ innerSide c c₀ 1 := Multiset.countP_eq_zero.1 (by omega)
  obtain ⟨x, hxO, hxy⟩ := hyO
  obtain ⟨b', x₃, hx, hχ₃, hfar⟩ := hO x hxO
  have hcentre : c₀.point 0 ∉ points x₃ := fun hc => by
    have := norm_coord_of_mem_farSide (hfar _ hc) (c₀.point_mem 0)
    rw [c₀.coord_point 0, norm_zero] at this
    linarith
  have hR : R.map (oldMap c).symm = points x₃ := by
    have h1 := congrArg points hxy
    rw [points_appendPoint, points_map, hrest, Multiset.map_cons, Multiset.map_cons,
      show oldRetract c c₀ 1 (oldMap c a) = c₀.point 0 from if_pos hain,
      show oldRetract c c₀ 1 b = c₀.point 0 from if_pos hbin, Multiset.cons_inj_right,
      Multiset.map_congr rfl (g := ⇑(oldMap c).symm) fun z hz =>
        (show oldRetract c c₀ 1 z = (oldMap c).symm z from if_neg (hRout z hz)), hx] at h1
    have hb' : c₀.point 0 = b' := by
      have : c₀.point 0 ∈ b' ::ₘ points x₃ := h1 ▸ Multiset.mem_cons_self _ _
      exact (Multiset.mem_cons.1 this).resolve_right hcentre
    rw [← hb', Multiset.cons_inj_right] at h1
    exact h1.symm
  have hRold : ∀ z ∈ R, (oldMap c).symm z ∈ (oldMap c).source ∧
      oldMap c ((oldMap c).symm z) = z := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := exists_oldMap_of_notMem_innerSide (hRout z hz)
    rw [(oldMap c).left_inv hw]
    exact ⟨hw, rfl⟩
  have hRc : ∀ z ∈ R, π' z = torusCenter := fun z hz => by
    rw [← (hRold z hz).2]
    exact h.shrunk.pinchMap_eq_center h.cutoff h.four_mul_le (hRold z hz).1 fun h₀ => by
      linarith [norm_coord_of_mem_farSide
        (hfar _ (hR ▸ Multiset.mem_map_of_mem _ hz)) h₀, h.radius]
  have hys : points y = b ::ₘ oldMap c a ::ₘ R := hrest.trans (Multiset.cons_swap _ _ _)
  have hblend := h.shrunk.torusSum_eq_blend h.cutoff h.four_mul_le has ha₀ hys hRc
  rw [hblend] at hsum
  have hb2 := notMem_closedBall_of_torusBlend (a := 1 / 16)
    (norm_shift_le h.cutoff h.shrunk.pos.le h.long (ζ := c₀.coord 0 a) (by linarith)) hsum
  have hbT : b ∈ (newMap c).target := by
    by_contra hbT
    exact hb2 (image_mono (closedBall_subset_closedBall (by norm_num))
      (h.shrunk.pinchMap_mem_closedBall h.cutoff h.four_mul_le hbT))
  set e := (newMap c).symm b with hedef
  have hπb : pinchMap c (neckFunction c₀ β l) b = e := by rw [pinchMap, if_pos hbT]
  rw [hπb] at hb2 hsum
  set q : SymmetricProductSpace X m × (ℂ × AngleTorus) := (x₃, (c₀.coord 0 a, e)) with hqdef
  have hq : q ∈ (neckZoneChart c c₀ r).source :=
    (h.mem_source_iff).2 ⟨hfar, ⟨by linarith, by linarith⟩,
      fun he => hb2 (image_mono (closedBall_subset_closedBall (by norm_num)) he)⟩
  obtain rfl : y = neckZoneChart c c₀ r q := by
    refine SymmetricProductSpace.ext ?_
    obtain ⟨a', -, ha'₀, hval, hpts, -, -⟩ := h.points_zone hq
    rw [hpts, (c₀.coord 0).injOn ha'₀ ha₀ hval, hys, (newMap c).right_inv hbT, ← hR,
      Multiset.map_map]
    refine congrArg _ (congrArg _ ?_)
    conv_lhs => rw [← Multiset.map_id R]
    exact Multiset.map_congr rfl fun z hz => (hRold z hz).2.symm
  have hN : neckTwist χ₃ κ l β q = blendTwist (l / 4) β q.2 := by
    rw [neckTwist, show χ₃ q.1 = 1 from hχ₃, hκ1, one_mul, one_smul]
    exact fun he => hsum (image_mono
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))) he)
  set Z := neckZoneChart (m := m) c c₀ r
  have hZ : ContMDiffOn (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) ∞ Z Z.source :=
    contMDiffOn_zoneChart _ _ _ _ _ _ _ (contMDiffOn_oldPiece c).1 (contMDiffOn_oldPiece c).2
      (contMDiffOn_neckAnnulus c₀ r).2 (contMDiffOn_puncturedPiece c).1
  have hZ' : ContMDiffOn 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) (zoneModel m) ∞ Z.symm Z.target :=
    contMDiffOn_zoneChart_symm _ _ _ _ _ _ _ (contMDiffOn_oldPiece c).1 (contMDiffOn_oldPiece c).2
      (contMDiffOn_neckAnnulus c₀ r).1 (contMDiffOn_puncturedPiece c).2
  have hF : HasMFDerivAt (zoneModel m) 𝓘(ℝ, ℂ)
      (fun q' : SymmetricProductSpace X m × (ℂ × AngleTorus) => (torusBlend (l / 4) β q'.2).2)
      (Z.symm (Z q))
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp ((show ℂ × ℂ →L[ℝ] ℂ × ℂ from
        1 + blendTwist (l / 4) β q.2).comp (ContinuousLinearMap.snd ℝ (Fin m → ℂ) (ℂ × ℂ)))) := by
    rw [Z.left_inv hq]
    exact HasMFDerivAt.comp q (hasMFDerivAt_snd _)
      (HasMFDerivAt.comp q (h.twist_of_mem hq).1 (hasMFDerivAt_snd q))
  have hsymm : HasMFDerivAt 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) (zoneModel m) Z.symm (Z q)
      (chartDerivInv (zoneModel m) (Fin (m + 1 + 1) → ℂ) Z.symm (Z q)) :=
    ((hZ'.mdifferentiableOn (by simp)).mdifferentiableAt
      (Z.open_target.mem_nhds (Z.map_source hq))).hasMFDerivAt
  have hD := ((HasMFDerivAt.comp (Z q) hF hsymm).congr_of_eventuallyEq (f₁ := torusSum π') (by
    filter_upwards [Z.open_target.mem_nhds (Z.map_source hq)] with w hw
    conv_lhs => rw [← Z.right_inv hw]
    exact h.torusSum_zone (Z.map_target hw))).mfderiv
  obtain ⟨⟨v', u⟩, rfl⟩ : ∃ u, neckZoneDeriv c c₀ r q u = v :=
    ⟨_, (chartDeriv_inverse hZ hZ' hq).2 v⟩
  rw [stabPath_apply]
  swap
  · exact hq
  rw [hD, hN]
  show ((1 + blendTwist (l / 4) β q.2) ((chartDerivInv (zoneModel m) (Fin (m + 1 + 1) → ℂ) Z.symm
      (Z q) (chartDeriv (zoneModel m) (Fin (m + 1 + 1) → ℂ) Z q
        (Complex.I • v', conjI (blendTwist (l / 4) β q.2) u))).2)).2 =
    Complex.I * ((1 + blendTwist (l / 4) β q.2) ((chartDerivInv (zoneModel m)
      (Fin (m + 1 + 1) → ℂ) Z.symm (Z q)
        (chartDeriv (zoneModel m) (Fin (m + 1 + 1) → ℂ) Z q (v', u))).2)).2
  rw [(chartDeriv_inverse hZ hZ' hq).1, (chartDeriv_inverse hZ hZ' hq).1]
  exact congrArg Prod.snd (ContinuousLinearMap.ext_iff.1
    (one_add_mul_conjI (isUnit_one_add_of_norm_le (h.twist_of_mem hq).2.1)) u)

omit h in
/-- **The vectors of a lift of the path on the zone.**  Along the frame of a value of the chart of
the zone a lift is `i` on the others and the conjugate of `i` by the twist on the pair, so sums
over the points of any expression in a lift are sums over the frame. -/
theorem exists_frame_stabPath {s : ℝ} {ρ : Fin m → X} (hρ : Function.Injective ρ) {ζ : ℂ}
    {e : AngleTorus}
    (hq : (SymmetricProductSpace.mk ρ, (ζ, e)) ∈ (neckZoneChart c c₀ r).source)
    {p : Fin (m + 1 + 1) → ModelSurface c} {v w : Fin (m + 1 + 1) → ℂ} (hp : Function.Injective p)
    (hpq : neckZoneChart c c₀ r (SymmetricProductSpace.mk ρ, (ζ, e)) = SymmetricProductSpace.mk p)
    (hw : stabPath c c₀ r χ χ₃ κ l β J s (SymmetricProductSpace.mk p) (mkDeriv p v) =
      mkDeriv p w) :
    ∃ (v₀ : Fin m → ℂ) (u : ℂ × ℂ), ∀ {E : Type} [AddCommMonoid E]
      (F : ModelSurface c → ℂ → ℂ → E),
      ∑ k, F (p k) (v k) (w k) =
        F (puncturedPiece c e) (Stab.planeDeriv (puncturedPiece c) e u.2)
            (Stab.planeDeriv (puncturedPiece c) e
              (conjI (neckTwist χ₃ κ l β (SymmetricProductSpace.mk ρ, (ζ, e))) u).2) +
          (F (oldPiece c ((neckAnnulus c₀ r).symm ζ))
              (Stab.planeDeriv (oldPiece c) ((neckAnnulus c₀ r).symm ζ)
                (Stab.planeDeriv (neckAnnulus c₀ r).symm ζ u.1))
              (Stab.planeDeriv (oldPiece c) ((neckAnnulus c₀ r).symm ζ)
                (Stab.planeDeriv (neckAnnulus c₀ r).symm ζ
                  (conjI (neckTwist χ₃ κ l β (SymmetricProductSpace.mk ρ, (ζ, e))) u).1)) +
            ∑ k, F (oldPiece c (ρ k)) (Stab.planeDeriv (oldPiece c) (ρ k) (v₀ k))
              (Complex.I * Stab.planeDeriv (oldPiece c) (ρ k) (v₀ k))) := by
  obtain ⟨hUf, -, -, -, -⟩ := (mem_zoneChart_source _ _ _ _ _ _ _).1 hq
  set f := oldPiece c with hfdef
  set φ := neckAnnulus c₀ r with hφdef
  set τ := puncturedPiece c with hτdef
  obtain ⟨hf, hf'⟩ := contMDiffOn_oldPiece c
  obtain ⟨hφ, hφ'⟩ := contMDiffOn_neckAnnulus c₀ r
  obtain ⟨hτ, hτ'⟩ := contMDiffOn_puncturedPiece c
  set r₁ : Fin (m + 1) → X := Fin.cons (φ.symm ζ) ρ with hr₁
  set p' : Fin (m + 1 + 1) → ModelSurface c := Fin.cons (τ e) fun k => f (r₁ k) with hp'
  have hpp : SymmetricProductSpace.mk p' =
      (SymmetricProductSpace.mk p : SymmetricProductSpace (ModelSurface c) (m + 1 + 1)) := by
    rw [← hpq]
    show _ = gluePoint f (gluePoint (OpenPartialHomeomorph.ofSet (farSide c₀) isOpen_interior)
      (SymmetricProductSpace.mk ρ, φ.symm ζ), τ e)
    rw [gluePoint_mk, gluePoint_mk]
    rfl
  obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff p' p).1 hpp
  have hp'inj : Function.Injective p' := fun i j hij =>
    σ.symm.injective (hp (by simpa using hij))
  let L : (Fin m → ℂ) → ℂ × ℂ → (Fin (m + 1 + 1) → ℂ) := fun v₀ u =>
    Fin.cons (Stab.planeDeriv τ e u.2) fun k => Stab.planeDeriv f (r₁ k)
      ((Fin.cons (Stab.planeDeriv φ.symm ζ u.1) v₀ : Fin (m + 1) → ℂ) k)
  have hmk : ∀ v₀ (u : ℂ × ℂ), mkDeriv p' (L v₀ u) =
      neckZoneDeriv c c₀ r (SymmetricProductSpace.mk ρ, (ζ, e)) (mkDeriv ρ v₀, u) :=
    fun v₀ u => mkDeriv_zoneChart _ _ _ _ _ _ _ hf hf' hφ' hτ hq v₀ u.1 u.2
  have hperm : ∀ z : Fin (m + 1 + 1) → ℂ, mkDeriv (p' ∘ σ) z = mkDeriv p' (z ∘ σ.symm) :=
    fun z => by
      conv_lhs => rw [show z = (z ∘ σ.symm) ∘ σ from funext fun k => by simp]
      exact mkDeriv_comp_perm σ p' _
  obtain ⟨⟨v', u⟩, hvu⟩ : ∃ u,
      neckZoneDeriv c c₀ r (SymmetricProductSpace.mk ρ, (ζ, e)) u = mkDeriv p' (v ∘ σ.symm) :=
    ⟨_, (chartDeriv_inverse
      (contMDiffOn_zoneChart _ _ _ _ _ _ _ hf hf' hφ' hτ)
      (contMDiffOn_zoneChart_symm _ _ _ _ _ _ _ hf hf' hφ hτ') hq).2 _⟩
  obtain ⟨v₀, rfl⟩ := (bijective_mkDeriv hρ).2 v'
  rw [hperm, hperm, ← hvu, ← hpq, stabPath_apply] at hw
  swap
  · exact hq
  rw [← mkDeriv_smul_I, ← hmk] at hw
  refine ⟨v₀, u, fun {E} _ F => ?_⟩
  set cu := conjI (neckTwist χ₃ κ l β (SymmetricProductSpace.mk ρ, (ζ, e))) u
  have hv : v ∘ σ.symm = L v₀ u := (bijective_mkDeriv hp'inj).1 (hvu.symm.trans (hmk v₀ u).symm)
  have hw' : w ∘ σ.symm = L (Complex.I • v₀) cu := ((bijective_mkDeriv hp'inj).1 hw).symm
  rw [← Equiv.sum_comp σ.symm fun k => F ((p' ∘ σ) k) (v k) (w k)]
  refine (Finset.sum_congr rfl fun k _ => show F ((p' ∘ σ) (σ.symm k)) (v (σ.symm k))
    (w (σ.symm k)) = F (p' k) (L v₀ u k) (L (Complex.I • v₀) cu k) by
      rw [Function.comp_apply, Equiv.apply_symm_apply, ← hv, ← hw']; rfl).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hI : ∀ k, Stab.planeDeriv f (ρ k) ((Complex.I • v₀) k) =
      Complex.I * Stab.planeDeriv f (ρ k) (v₀ k) := fun k =>
    mfderiv_mul_I f hf (hUf _ (mem_points_mk.2 ⟨k, rfl⟩)).2 _
  simp only [← hI]
  rfl

include hV hJI hJ in
/-- **Where a point is in the annulus of the cut-off the squares are at most four times the
area**, for sizes of the metric against which the twist is small. -/
theorem stabPath_energy_le (hg : IsInvariantI g) {μ M : ℝ} (hμ : 0 < μ)
    (hsize : ∀ q ∈ zoneCore r K₃,
      g.inner (oldPiece c ((neckAnnulus c₀ r).symm q.2.1))
          (Stab.planeDeriv (oldPiece c) ((neckAnnulus c₀ r).symm q.2.1)
            (Stab.planeDeriv (neckAnnulus c₀ r).symm q.2.1 1))
          (Stab.planeDeriv (oldPiece c) ((neckAnnulus c₀ r).symm q.2.1)
            (Stab.planeDeriv (neckAnnulus c₀ r).symm q.2.1 1)) ∈ Icc μ M ∧
        g.inner (puncturedPiece c q.2.2) (Stab.planeDeriv (puncturedPiece c) q.2.2 1)
          (Stab.planeDeriv (puncturedPiece c) q.2.2 1) ∈ Icc μ M ∧
        32 * M * ‖neckTwist χ₃ κ l β q‖ ≤ μ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : Fin (m + 1 + 1) → ModelSurface c}
    {v w : Fin (m + 1 + 1) → ℂ} (hp : Function.Injective p)
    (hband : ∃ k, p k ∈ neckBand c c₀ (r / 2) (3 * r))
    (hw : stabPath c c₀ r χ χ₃ κ l β J s (SymmetricProductSpace.mk p) (mkDeriv p v) =
      mkDeriv p w) :
    ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤ 4 * factorArea g p v w := by
  let G : ModelSurface c → (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := fun x => g.inner x
  have hnn : ∀ x (a : ℂ), 0 ≤ G x a a := fun x a => inner_self_nonneg_of_metric g x a
  by_cases hcore : SymmetricProductSpace.mk p ∈ neckZoneChart c c₀ r '' zoneCore r K₃
  swap
  · obtain ⟨k, hk⟩ := hband
    rw [h.stabPath_eq_base hV hJ hs hcore,
      neckBasePath_eq_I_of_band hJI h.shrunk hs (by linarith [h.long]) ⟨p k,
        mem_points_mk.2 ⟨k, rfl⟩, hk⟩, ← mkDeriv_smul_I] at hw
    obtain rfl := (bijective_mkDeriv hp).1 hw
    rw [factorArea, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    show G (p j) (v j) (v j) + G (p j) (Complex.I * v j) (Complex.I * v j) ≤
      4 * G (p j) (Complex.I * v j) (Complex.I * v j)
    have hI : G (p j) (Complex.I * v j) (Complex.I * v j) = G (p j) (v j) (v j) := hg _ _ _
    rw [hI]
    linarith [hnn (p j) (v j)]
  obtain ⟨⟨x, ζ, e⟩, hqc, hqe⟩ := hcore
  obtain ⟨ρ, rfl⟩ := mk_surjective x
  have hq := h.zoneCore_subset hqc
  obtain ⟨v₀, u, hframe⟩ :=
    exists_frame_stabPath (nodup_points_mk.1 (h.nodup _ hqc.1)) hq hp hqe hw
  obtain ⟨hUf, hζ, hfζ, he, -⟩ := (mem_zoneChart_source _ _ _ _ _ _ _).1 hq
  obtain ⟨hf, -⟩ := contMDiffOn_oldPiece c
  set f := oldPiece c with hfdef
  set φ := neckAnnulus c₀ r with hφdef
  set τ := puncturedPiece c with hτdef
  set cu := conjI (neckTwist χ₃ κ l β (SymmetricProductSpace.mk ρ, (ζ, e))) u
  let D₁ : ℂ →L[ℝ] ℂ := (Stab.planeDeriv f (φ.symm ζ)).comp (Stab.planeDeriv φ.symm ζ)
  let D₂ : ℂ →L[ℝ] ℂ := Stab.planeDeriv τ e
  have hI₁ : ∀ z : ℂ, D₁ (Complex.I * z) = Complex.I * D₁ z := fun z => by
    show Stab.planeDeriv f _ (Stab.planeDeriv φ.symm ζ (Complex.I * z)) = _
    rw [show Stab.planeDeriv φ.symm ζ (Complex.I * z) = Complex.I * Stab.planeDeriv φ.symm ζ z from
      mfderiv_mul_I φ.symm (contMDiffOn_neckAnnulus c₀ r).2 hζ z]
    exact mfderiv_mul_I f hf hfζ _
  have hI₂ : ∀ z : ℂ, D₂ (Complex.I * z) = Complex.I * D₂ z :=
    fun z => mfderiv_mul_I τ (contMDiffOn_puncturedPiece c).1 he z
  obtain ⟨h₁, h₂, hMN⟩ := hsize _ hqc
  have hpair := conjI_energy_le (B₁ := (G (f (φ.symm ζ))).bilinearComp D₁ D₁)
    (B₂ := (G (τ e)).bilinearComp D₂ D₂) (fun a b => g.symm _ _ _) (fun a b => g.symm _ _ _)
    (fun a b => (congrArg₂ (fun x x' => G (f (φ.symm ζ)) x x') (hI₁ a) (hI₁ b)).trans (hg _ _ _))
    (fun a b => (congrArg₂ (fun x x' => G (τ e) x x') (hI₂ a) (hI₂ b)).trans (hg _ _ _))
    h₁ h₂ hμ ((h.norm_neckTwist_le hq).1) hMN u
  simp only [ContinuousLinearMap.bilinearComp_apply, hI₁, hI₂] at hpair
  simp only [D₁, D₂, ContinuousLinearMap.comp_apply] at hpair
  have hold : ∀ k : Fin m,
      G (f (ρ k)) (Stab.planeDeriv f (ρ k) (v₀ k)) (Stab.planeDeriv f (ρ k) (v₀ k)) +
        G (f (ρ k)) (Complex.I * Stab.planeDeriv f (ρ k) (v₀ k))
          (Complex.I * Stab.planeDeriv f (ρ k) (v₀ k)) ≤
      4 * G (f (ρ k)) (Complex.I * Stab.planeDeriv f (ρ k) (v₀ k))
          (Complex.I * Stab.planeDeriv f (ρ k) (v₀ k)) := fun k => by
    rw [show G (f (ρ k)) (Complex.I * Stab.planeDeriv f (ρ k) (v₀ k))
      (Complex.I * Stab.planeDeriv f (ρ k) (v₀ k)) = G (f (ρ k)) (Stab.planeDeriv f (ρ k) (v₀ k))
        (Stab.planeDeriv f (ρ k) (v₀ k)) from hg _ _ _]
    linarith [hnn (f (ρ k)) (Stab.planeDeriv f (ρ k) (v₀ k))]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hold k
  rw [← Finset.mul_sum] at hsum
  show (∑ k, (G (p k) (v k) (v k) + G (p k) (w k) (w k))) ≤
    4 * ∑ k, G (p k) (Complex.I * v k) (w k)
  rw [hframe fun x a b => G x a a + G x b b, hframe fun x a b => G x (Complex.I * a) b]
  linarith

end IsNeckZone

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
