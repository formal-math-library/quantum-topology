/-
Absolute integrability of the configuration density of a propagator.
-/
import Canon.Jacobi.ConfigurationSeries
import Canon.Lemmas.Jacobi.PointClusters.Cover
import Canon.Lemmas.Jacobi.PointClusters.Extension
import Canon.Lemmas.Jacobi.PointClusters.WedgeForm
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Separation.Hausdorff

/-!
# Integrability of the configuration density

Near every configuration, coincident points and points at infinity allowed, the configurations of
distinct points are covered by the sectors of finitely many trees.  In their parameters the
density times the Jacobian is the wedge product of continuous forms on a compact set, so it is
absolutely integrable.

## Main results

* `Jacobi.PointClusters.exists_integrableOn_nhds`: the local integrability.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Jacobi.PointClusters

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {e : E3 → M} {r ε : ℝ} {z : Fin m → M}

/-- The density read in maps `A v` of space, one for each point. -/
def mappedDensity (D : Diagram (Fin m) Empty)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (A : Fin m → (Fin m → E3) → M) (w : Fin m → E3) : ℝ :=
  wedgeForm (slotPair_involutive D) (mem_tailSlots_iff D)
    (fun h => pairPull η (A h.1) (A (D.slotPair h).1) w) (pointBasis m)

/-- The density in a composite is the determinant times the density. -/
theorem mappedDensity_comp (D : Diagram (Fin m) Empty)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    {A B : Fin m → (Fin m → E3) → M} {φ : (Fin m → E3) → Fin m → E3} {w : Fin m → E3}
    (hA : ∀ v, MDifferentiableAt 𝓘(ℝ, Fin m → E3) (𝓡 3) (A v) (φ w))
    (hφ : DifferentiableAt ℝ φ w) (hB : ∀ v, B v =ᶠ[𝓝 w] A v ∘ φ) :
    mappedDensity D η B w = (fderiv ℝ φ w).det * mappedDensity D η A (φ w) := by
  rw [mappedDensity, mappedDensity, ContinuousLinearMap.det, ← wedgeForm_comp]
  congr 2
  funext h
  rw [pairPull_congr (hB _) (hB _), pairPull_comp (hA _) (hA _) hφ]

/-- The sign of a measurable function is a bounded measurable multiplier. -/
theorem integrableOn_abs_smul {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    {d g : X → ℝ} (hd : Measurable d) (h : IntegrableOn (fun x => d x * g x) s μ) :
    IntegrableOn (fun x => |d x| • g x) s μ := by
  have := h.bdd_mul (g := fun x => d x * g x) (f := fun x => if 0 ≤ d x then (1 : ℝ) else -1)
    (c := 1) ((measurable_const.ite (measurableSet_le measurable_const hd)
      measurable_const).aestronglyMeasurable) (Eventually.of_forall fun x => by split <;> simp)
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  split
  · rw [abs_of_nonneg ‹_›, one_mul]
  · rw [abs_of_neg (not_le.1 ‹_›), neg_one_mul, neg_mul]

variable [IsManifold (𝓡 3) ∞ M]

/-- The derivative of the inverse of a chart gives the coordinate frames. -/
theorem mfderiv_chart_symm (c : M) {u : E3} (hu : u ∈ (extChartAt (𝓡 3) c).target) :
    mfderiv 𝓘(ℝ, E3) (𝓡 3) (extChartAt (𝓡 3) c).symm u =
      tangentCoordChange (𝓡 3) c ((extChartAt (𝓡 3) c).symm u) ((extChartAt (𝓡 3) c).symm u) := by
  have hd : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (extChartAt (𝓡 3) c).symm u := by
    simpa [mdifferentiableWithinAt_univ] using mdifferentiableWithinAt_extChartAt_symm hu
  rw [hd.mfderiv, tangentCoordChange_def, (extChartAt (𝓡 3) c).right_inv hu, writtenInExtChartAt]
  simp only [modelWithCornersSelf_coe, range_id]
  congr 1

/-- The density on the coordinate frames is the density in the inverses of the charts. -/
theorem configurationDensity_chart (D : Diagram (Fin m) Empty)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) (c : Fin m → M)
    {y : Fin m → E3} (hy : ∀ v, y v ∈ (extChartAt (𝓡 3) (c v)).target) :
    D.configurationDensity η (fun v => (extChartAt (𝓡 3) (c v)).symm (y v))
        (Diagram.configurationChartFrame c fun v => (extChartAt (𝓡 3) (c v)).symm (y v)) =
      ((2 : ℝ) ^ D.tailSlots.card)⁻¹ *
        mappedDensity D η (fun v w => (extChartAt (𝓡 3) (c v)).symm (w v)) y := by
  have hd : ∀ v, MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (extChartAt (𝓡 3) (c v)).symm (y v) :=
    fun v => by
      simpa [mdifferentiableWithinAt_univ] using mdifferentiableWithinAt_extChartAt_symm (hy v)
  let L : Fin m → E3 →L[ℝ] E3 := fun v => tangentCoordChange (𝓡 3) (c v)
    ((extChartAt (𝓡 3) (c v)).symm (y v)) ((extChartAt (𝓡 3) (c v)).symm (y v))
  have hpull : ∀ h : Fin m × Fin 3,
      pairPull η (fun w => (extChartAt (𝓡 3) (c h.1)).symm (w h.1))
        (fun w => (extChartAt (𝓡 3) (c (D.slotPair h).1)).symm (w (D.slotPair h).1)) y =
      (η ((extChartAt (𝓡 3) (c h.1)).symm (y h.1),
          (extChartAt (𝓡 3) (c (D.slotPair h).1)).symm (y (D.slotPair h).1)) :
        (E3 × E3) [⋀^Fin 2]→L[ℝ] ℝ).compContinuousLinearMap
        (((L h.1).comp (ContinuousLinearMap.proj h.1)).prod
          ((L (D.slotPair h).1).comp (ContinuousLinearMap.proj (D.slotPair h).1))) := by
    intro h
    have key : ∀ v : Fin m, mfderiv 𝓘(ℝ, Fin m → E3) (𝓡 3)
        ((extChartAt (𝓡 3) (c v)).symm ∘ fun w : Fin m → E3 => w v) y =
          (L v).comp (ContinuousLinearMap.proj v) := fun v => by
      rw [mfderiv_comp y (hd v) (differentiableAt_apply v y).mdifferentiableAt, mfderiv_eq_fderiv,
        mfderiv_chart_symm (c v) (hy v),
        show fderiv ℝ (fun w : Fin m → E3 => w v) y = ContinuousLinearMap.proj v from
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => E3) v).fderiv]
      rfl
    unfold pairPull
    congr 1
    exact congrArg₂ ContinuousLinearMap.prod (key _) (key _)
  rw [configurationDensity_eq_wedgeForm, mappedDensity, wedgeForm_apply, wedgeForm_apply]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _
    (Finset.prod_congr rfl fun h _ => ?_))
  rw [hpull]
  have comp : ∀ (a : Fin m × Fin 3) (v : Fin m),
      (Pi.single a.1 (Diagram.configurationChartFrame c
        (fun v => (extChartAt (𝓡 3) (c v)).symm (y v)) a) : Fin m → E3) v =
        L v (pointBasis m a v) := fun a v => by
    rw [pointBasis_apply]
    by_cases hv : v = a.1
    · subst hv
      rw [Pi.single_eq_same, Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne hv, Pi.single_eq_of_ne hv, map_zero]
  refine congrArg (η ((extChartAt (𝓡 3) (c h.1)).symm (y h.1),
      (extChartAt (𝓡 3) (c (D.slotPair h).1)).symm (y (D.slotPair h).1)) :
    (E3 × E3) [⋀^Fin 2]→L[ℝ] ℝ) (funext fun i => ?_)
  fin_cases i <;> exact Prod.ext (comp _ _) (comp _ _)

variable [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}

omit [T2Space M] in
/-- The coordinates about a point are smooth near their centre, take there the value of the point,
and map neighbourhoods to neighbourhoods. -/
theorem placeMap_nhds (he : IsEndParametrisation o e) (x : M) :
    placeMap e x (placeCentre e x) = x ∧ ContinuousAt (placeMap e x) (placeCentre e x) ∧
      ∀ s ∈ 𝓝 (placeCentre e x), placeMap e x '' s ∈ 𝓝 x := by
  by_cases h : x = e 0
  · subst h
    rw [placeMap_infinity, placeCentre_infinity]
    have h0 : (0 : E3) ∈ Metric.ball (0 : E3) 1 := Metric.mem_ball_self one_pos
    refine ⟨rfl, (he.1 ⟨0, h0⟩).contMDiffAt.continuousAt, fun s hs => ?_⟩
    rw [← he.1.isLocalHomeomorphOn.map_nhds_eq h0]
    exact image_mem_map hs
  · rw [placeMap_finite h, placeCentre, if_neg h]
    refine ⟨(extChartAt (𝓡 3) x).left_inv (mem_extChartAt_source x),
      continuousAt_extChartAt_symm x, fun s hs => ?_⟩
    filter_upwards [(isOpen_extChartAt_source (I := 𝓡 3) x).mem_nhds (mem_extChartAt_source x),
      (continuousAt_extChartAt (I := 𝓡 3) x).preimage_mem_nhds hs] with y hy hys
    exact ⟨_, hys, (extChartAt (𝓡 3) x).left_inv hy⟩

/-- Small balls keep the places apart and stay in given neighbourhoods. -/
theorem exists_isRadius (he : IsEndParametrisation o e) (hr : 0 < r) (O : Fin m → Set M)
    (hO : ∀ v, O v ∈ 𝓝 (z v)) :
    ∃ ε, IsRadius e r z ε ∧ ε ≤ 1 / 2 ∧ ∀ v,
      ∀ u ∈ Metric.closedBall (placeCentre e (z v)) ε, placeMap e (z v) u ∈ O v := by
  obtain ⟨U, hU, hdisj⟩ := (finite_range (place e z)).t2_separation
  have small : ∀ (x : M) (V : Set M), V ∈ 𝓝 x → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ u ∈ Metric.closedBall (placeCentre e x) ε, placeMap e x u ∈ V := by
    intro x V hV
    obtain ⟨h1, h2, -⟩ := placeMap_nhds he x
    have hc : placeMap e x ⁻¹' V ∈ 𝓝 (placeCentre e x) := h2.preimage_mem_nhds (by rwa [h1])
    obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hc
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hδ)] with ε hε u hu
    exact hsub (Metric.closedBall_subset_closedBall hε hu)
  have target : ∀ a, place e z a ≠ e 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ u ∈ Metric.closedBall (placeCentre e (place e z a)) ε,
        u ∈ (extChartAt (𝓡 3) (place e z a)).target := by
    intro a ha
    rw [placeCentre, if_neg ha]
    obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (extChartAt_target_mem_nhds (I := 𝓡 3) (place e z a))
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hδ)] with ε hε u hu
    exact hsub (Metric.closedBall_subset_closedBall hε hu)
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a, (place e z a ≠ e 0 →
      ∀ u ∈ Metric.closedBall (placeCentre e (place e z a)) ε,
        u ∈ (extChartAt (𝓡 3) (place e z a)).target) ∧
      ∀ u ∈ Metric.closedBall (placeCentre e (place e z a)) ε,
        placeMap e (place e z a) u ∈ U (place e z a) := by
    refine eventually_all.2 fun a => Eventually.and ?_
      (small _ _ ((hU _).2.mem_nhds (hU _).1))
    by_cases ha : place e z a = e 0
    · exact Eventually.of_forall fun ε h => absurd ha h
    · exact (target a ha).mono fun ε h _ => h
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v, ∀ u ∈ Metric.closedBall (placeCentre e (z v)) ε,
      placeMap e (z v) u ∈ O v := eventually_all.2 fun v => small _ _ (hO v)
  obtain ⟨ε, hε1, hε2, hεr, hεh, hε0⟩ := (h1.and (h2.and
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hr)).and
      ((eventually_nhdsWithin_of_eventually_nhds
        (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and self_mem_nhdsWithin)))).exists
  refine ⟨ε, ⟨hε0, hεr, fun a => (hε1 a).1, fun a b hab u hu w hw heq => ?_⟩, hεh, hε2⟩
  exact Set.disjoint_left.1 (hdisj (mem_range_self a) (mem_range_self b) hab)
    ((hε1 a).2 u hu) (heq ▸ (hε1 b).2 w hw)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The closed parameters are compact. -/
theorem isCompact_closedParameters (S : Tree m) (e : E3 → M) (z : Fin m → M)
    (ε : ℝ) : IsCompact (closedParameters S e z ε) := by
  have hK : IsCompact (Set.univ.pi fun v : Fin m =>
      Metric.closedBall (0 : E3) (max 4 (‖placeCentre e (z v)‖ + ε))) :=
    isCompact_univ_pi fun v => isCompact_closedBall _ _
  refine hK.closure_of_subset fun p ⟨hA, hball⟩ v _ => ?_
  rw [mem_closedBall_zero_iff]
  rcases hp : S.parent v with _ | a
  · have h := hball (some v)
    rw [S.point_free _ hp, Metric.mem_closedBall, dist_eq_norm] at h
    refine le_trans ?_ (le_max_right _ _)
    have := norm_le_insert' (p v) (placeCentre e (z v))
    exact this.trans (by simpa [place] using h)
  · have hv : S.parent v ≠ none := by simp [hp]
    refine le_trans ?_ (le_max_left _ _)
    have hb : ∀ i, |p v i| ≤ 2 := fun i => by
      by_cases hi : i = S.face v
      · rw [hi, abs_of_pos (hA.1 v hv)]
        exact (hA.2.1 v hv).1
      · rw [← S.dir_apply_of_ne p v hi]
        exact ((hA.2.1 v hv).2 i).trans one_le_two
    refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [sq_abs (p v 0), sq_abs (p v 1), sq_abs (p v 2), hb 0, hb 1, hb 2,
      abs_nonneg (p v 0), abs_nonneg (p v 1), abs_nonneg (p v 2)]

/-- The ends of an edge are different vertices. -/
theorem slot_ends_ne {D : Diagram (Fin m) Empty} (hD : D.HasNoLoop) (h : Fin m × Fin 3) :
    h.1 ≠ (D.slotPair h).1 := by
  have := hD (Sum.inl h)
  rcases hq : D.pair (Sum.inl h) with q | q
  · have hs : D.slotPair h = q := by simp [Diagram.slotPair, hq]
    rw [hs]
    exact fun heq => this (by simpa [Diagram.vertexOf, hq] using heq.symm)
  · exact q.elim

/-- The density in the parameters of a tree is integrable on the positive ones. -/
theorem integrableOn_parameters (hη : IsPropagator o e r τ η) (hε : IsRadius e r z ε) {S : Tree m}
    (hS : S.Valid) (hiff : ∀ a b, S.root a = S.root b ↔ place e z a = place e z b)
    {D : Diagram (Fin m) Empty} (hD : D.HasNoLoop) {s : Set (Fin m → E3)} (hs : MeasurableSet s)
    (hsK : s ⊆ closedParameters S e z ε) (hspos : ∀ p ∈ s, S.Pos p) :
    IntegrableOn (mappedDensity D η fun v p => placedPoint S e z (some v) p) s := by
  have hK := isCompact_closedParameters S e z ε
  refine IntegrableOn.mono_set
    (t := closedParameters S e z ε ∩ s) ?_ fun p hp => ⟨hsK hp, hp⟩
  refine hK.induction_on (p := fun t => IntegrableOn
    (mappedDensity D η fun v p => placedPoint S e z (some v) p) (t ∩ s) volume) (by simp)
    (fun t t' htt h => h.mono_set (inter_subset_inter_left s htt))
    (fun t t' h h' => by rw [union_inter_distrib_right]; exact h.union h') fun p₀ hp₀ => ?_
  choose N hN f hf hEq using fun h : Fin m × Fin 3 =>
    exists_extension (p₀ := p₀) hη hε hS hiff (slot_ends_ne hD h) hp₀
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (iInter_mem.2 fun h : Fin m × Fin 3 => hN h)
  refine ⟨Metric.closedBall p₀ δ, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p₀ hδ), ?_⟩
  have hcont : ContinuousOn (fun p => wedgeForm (slotPair_involutive D) (mem_tailSlots_iff D)
      (fun h => f h p) (pointBasis m)) (Metric.closedBall p₀ δ ∩ closedParameters S e z ε) :=
    (continuous_wedgeForm (slotPair_involutive D) (mem_tailSlots_iff D) _).comp_continuousOn
      (continuousOn_pi.2 fun h => (hf h).mono fun p hp => ⟨mem_iInter.1 (hsub hp.1) h, hp.2⟩)
  refine IntegrableOn.congr_fun ?_ (fun p hp => ?_) (measurableSet_closedBall.inter hs)
    (f := fun p => wedgeForm (slotPair_involutive D) (mem_tailSlots_iff D)
      (fun h => f h p) (pointBasis m))
  · exact (hcont.integrableOn_compact ((isCompact_closedBall p₀ δ).inter_right
      isClosed_closure)).mono_set fun p hp => ⟨hp.1, hsK hp.2⟩
  · have hpair : (fun h => f h p) = fun h => pairPull η (placedPoint S e z (some h.1))
        (placedPoint S e z (some (D.slotPair h).1)) p := funext fun h =>
      (hEq h ⟨⟨mem_iInter.1 (hsub hp.1) h, hsK hp.2⟩, hspos p hp.2⟩).symm
    simp only [mappedDensity, hpair]

/-- The density in the coordinates about the places is integrable at the configurations. -/
theorem integrableOn_places (hη : IsPropagator o e r τ η) (hε : IsRadius e r z ε) (hε2 : ε ≤ 1 / 2)
    {D : Diagram (Fin m) Empty} (hD : D.HasNoLoop) {s : Set (Fin m → E3)} (hs : IsOpen s)
    (hball : ∀ w ∈ s, ∀ v, w v ∈ Metric.closedBall (placeCentre e (z v)) ε)
    (hne : ∀ w ∈ s, ∀ a b : Option (Fin m), a ≠ b →
      placeMap e (place e z a) (a.elim 0 w) ≠ placeMap e (place e z b) (b.elim 0 w)) :
    IntegrableOn (mappedDensity D η fun v w => placeMap e (z v) (w v)) s := by
  classical
  obtain ⟨⟨he, -, hr, -⟩, -⟩ := id hη
  let conf : Tree m → (Fin m → E3) → Fin m → E3 := fun S p v => S.point p (some v)
  let good : Set (Tree m) :=
    {S | S.Valid ∧ ∀ a b, S.root a = S.root b ↔ place e z a = place e z b}
  let par : Tree m → Set (Fin m → E3) := fun S =>
    closedParameters S e z ε ∩ {p | S.Pos p} ∩ conf S ⁻¹' s
  have hcover : s ⊆ ⋃ S ∈ good, conf S '' par S := by
    intro w hw
    have hmem : ∀ a, a.elim 0 w ∈ Metric.closedBall (placeCentre e (place e z a)) ε := by
      rintro (_ | v)
      · simpa [place, placeCentre_infinity] using hε.pos.le
      · exact hball w hw v
    obtain ⟨S, hS, hiff, p, hA, hp⟩ := exists_tree w (place e z) fun a b hab hc => by
      refine ⟨fun h => hne w hw a b hab (by rw [h, hc]), ?_⟩
      have ha := hmem a
      have hb := hmem b
      rw [← hc] at hb
      rw [Metric.mem_closedBall] at ha hb
      rw [← dist_eq_norm]
      have := dist_triangle_right (a.elim 0 w) (b.elim 0 w) (placeCentre e (place e z a))
      linarith
    have hconf : conf S p = w := funext fun v => hp (some v)
    refine mem_biUnion (⟨hS, hiff⟩ : S ∈ good) ⟨p, ⟨⟨subset_closure ⟨hA, fun a => ?_⟩, hA.1⟩,
      show conf S p ∈ s by rwa [hconf]⟩, hconf⟩
    rw [hp]
    exact hmem a
  refine IntegrableOn.mono_set ?_ hcover
  rw [integrableOn_finite_biUnion (toFinite _)]
  rintro S ⟨hS, hiff⟩
  have hconf : ContDiff ℝ ∞ (conf S) := contDiff_pi.2 fun v => S.contDiff_point hS (some v)
  have hPos : IsOpen {p : Fin m → E3 | S.Pos p} := by
    simp only [Tree.Pos, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (Tree.contDiff_coord l _).continuous
  have hpar : MeasurableSet (par S) := (isClosed_closure.measurableSet.inter
    hPos.measurableSet).inter (hs.preimage hconf.continuous).measurableSet
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (f' := fderiv ℝ (conf S)) volume
    hpar (fun p _ => ((hconf.differentiable (by simp)) p).hasFDerivAt.hasFDerivWithinAt)]
  · refine integrableOn_abs_smul (ContinuousLinearMap.continuous_det.measurable.comp
      (measurable_fderiv ℝ (conf S))) ?_
    refine (integrableOn_parameters hη hε hS hiff hD hpar (fun p hp => hp.1.1)
      fun p hp => hp.1.2).congr_fun (fun p hp => ?_) hpar
    exact mappedDensity_comp D η
      (fun v => ((contMDiffAt_placeMap he hr hε (a := some v) (hball _ hp.2 v)).comp (conf S p)
        (contDiff_apply ℝ E3 v).contMDiff.contMDiffAt).mdifferentiableAt (by simp))
      ((hconf.differentiable (by simp)) p) fun v => Eventually.of_forall fun q => rfl
  · intro p hp q hq heq
    refine S.eq_of_point_eq hS hq.1.2 fun a => ?_
    rcases a with _ | v
    · rw [S.point_none, S.point_none]
    · exact congrFun heq v

/-- **Local absolute integrability.**  Near every point of a product of charts the density on the
coordinate frames is integrable over the configurations of distinct points. -/
theorem exists_integrableOn_nhds (hη : IsPropagator o e r τ η) {D : Diagram (Fin m) Empty}
    (hD : D.HasNoLoop) (c : Fin m → M) {y₀ : Fin m → E3}
    (hy : ∀ v, y₀ v ∈ (extChartAt (𝓡 3) (c v)).target) :
    ∃ U ∈ 𝓝 y₀, IntegrableOn (fun y => D.configurationDensity η
      (fun v => (extChartAt (𝓡 3) (c v)).symm (y v))
      (Diagram.configurationChartFrame c fun v => (extChartAt (𝓡 3) (c v)).symm (y v)))
      (U ∩ Diagram.configurationChartDomain c) := by
  obtain ⟨⟨he, hr0, hr, -⟩, -⟩ := id hη
  let z : Fin m → M := fun v => (extChartAt (𝓡 3) (c v)).symm (y₀ v)
  obtain ⟨ε, hε, hε2, hsrc⟩ := exists_isRadius (z := z) he hr0
    (fun v => (extChartAt (𝓡 3) (c v)).source)
    (fun v => (isOpen_extChartAt_source (c v)).mem_nhds ((extChartAt (𝓡 3) (c v)).map_target (hy v)))
  let A : Fin m → (Fin m → E3) → M := fun v w => placeMap e (z v) (w v)
  let Φ : (Fin m → E3) → Fin m → E3 := fun w v => extChartAt (𝓡 3) (c v) (A v w)
  let Ω : Set (Fin m → E3) := {w | ∀ v, w v ∈ Metric.ball (placeCentre e (z v)) ε}
  have hΩ : IsOpen Ω := by
    simp only [Ω, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun v => Metric.isOpen_ball.preimage (continuous_apply v)
  have hA : ∀ w ∈ Ω, ∀ v, ContMDiffAt 𝓘(ℝ, Fin m → E3) (𝓡 3) ∞ (A v) w := fun w hw v =>
    (contMDiffAt_placeMap he hr hε (a := some v) (Metric.ball_subset_closedBall (hw v))).comp w
      (contDiff_apply ℝ E3 v).contMDiff.contMDiffAt
  have hAsrc : ∀ w ∈ Ω, ∀ v, A v w ∈ (extChartAt (𝓡 3) (c v)).source := fun w hw v =>
    hsrc v _ (Metric.ball_subset_closedBall (hw v))
  have hΦ : ∀ w ∈ Ω, ContDiffAt ℝ ∞ Φ w := fun w hw =>
    contDiffAt_pi.2 fun v => contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt' (n := ∞) (by simpa using hAsrc w hw v)).comp w (hA w hw v))
  let good : Set (Fin m → E3) := {w ∈ Ω | ∀ a b : Option (Fin m), a ≠ b →
    placeMap e (place e z a) (a.elim 0 w) ≠ placeMap e (place e z b) (b.elim 0 w)}
  have hpt : ∀ (a : Option (Fin m)) w, w ∈ Ω →
      ContinuousAt (fun w => placeMap e (place e z a) (a.elim 0 w)) w := by
    rintro (_ | v) w hw
    · exact continuousAt_const
    · exact (hA w hw v).continuousAt
  have hgood : IsOpen good := by
    refine isOpen_iff_mem_nhds.2 fun w hw => ?_
    refine inter_mem (hΩ.mem_nhds hw.1) ?_
    show ∀ᶠ x in 𝓝 w, ∀ a b : Option (Fin m), a ≠ b →
      placeMap e (place e z a) (a.elim 0 x) ≠ placeMap e (place e z b) (b.elim 0 x)
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun x h => absurd hab h
    · exact (((hpt a w hw.1).prodMk (hpt b w hw.1)).eventually
        (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds (hw.2 a b hab))).mono
        fun x hx _ => hx
  let U : Set (Fin m → E3) := {y | ∀ v, y v ∈ (fun u => extChartAt (𝓡 3) (c v) (placeMap e (z v) u))
    '' Metric.ball (placeCentre e (z v)) ε}
  have hU : U ∈ 𝓝 y₀ := by
    refine eventually_all.2 fun v => (continuous_apply v).continuousAt.eventually ?_
    obtain ⟨-, -, himg⟩ := placeMap_nhds he (z v)
    have h1 := himg _ (Metric.ball_mem_nhds _ hε.pos)
    filter_upwards [(isOpen_extChartAt_target (c v)).mem_nhds (hy v),
      (continuousAt_extChartAt_symm'' (hy v)).preimage_mem_nhds h1] with u hu ⟨q, hq, hqe⟩
    exact ⟨q, hq, by simp only [hqe, (extChartAt (𝓡 3) (c v)).right_inv hu]⟩
  refine ⟨U, hU, ?_⟩
  let bad : Set (Fin m → E3) := ⋃ v, (fun y => y v) ⁻¹' {extChartAt (𝓡 3) (c v) (e 0)}
  have hbad : volume bad = 0 :=
    measure_iUnion_null fun v => Measure.pi_eval_preimage_null _ (measure_singleton _)
  have hsub : U ∩ Diagram.configurationChartDomain c ⊆ Φ '' good ∪ bad := by
    rintro y ⟨hyU, -, hyinj⟩
    by_cases hb : y ∈ bad
    · exact Or.inr hb
    choose w hw hwy using hyU
    have hwΩ : w ∈ Ω := hw
    have hval : ∀ v, A v w = (extChartAt (𝓡 3) (c v)).symm (y v) := fun v => by
      rw [← hwy v, (extChartAt (𝓡 3) (c v)).left_inv (hAsrc w hwΩ v)]
    have hinf : ∀ v, A v w ≠ e 0 := fun v h => hb (mem_iUnion.2 ⟨v, by
      simp only [mem_preimage, mem_singleton_iff, ← hwy v]
      exact congrArg _ h⟩)
    have hnone : placeMap e (place e z none) ((none : Option (Fin m)).elim 0 w) = e 0 := by
      show placeMap e (e 0) 0 = e 0
      rw [placeMap_infinity]
    refine Or.inl ⟨w, ⟨hwΩ, ?_⟩, funext hwy⟩
    rintro (_ | a) (_ | b) hab heq
    · exact hab rfl
    · exact hinf b (heq.symm.trans hnone)
    · exact hinf a (heq.trans hnone)
    · exact hab (congrArg some (hyinj (show (extChartAt (𝓡 3) (c a)).symm (y a) =
        (extChartAt (𝓡 3) (c b)).symm (y b) by rw [← hval a, ← hval b]; exact heq)))
  refine IntegrableOn.mono_set (IntegrableOn.union ?_ ?_) hsub
  swap
  · exact IntegrableOn.of_measure_zero hbad
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (f' := fderiv ℝ Φ) volume
    hgood.measurableSet (fun w hw =>
      ((hΦ w hw.1).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)]
  · refine integrableOn_abs_smul (ContinuousLinearMap.continuous_det.measurable.comp
      (measurable_fderiv ℝ Φ)) ?_
    refine IntegrableOn.congr_fun (Integrable.const_mul (integrableOn_places hη hε hε2 hD hgood
      (fun w hw v => Metric.ball_subset_closedBall (hw.1 v)) fun w hw => hw.2)
      ((2 : ℝ) ^ D.tailSlots.card)⁻¹) (fun w hw => ?_) hgood.measurableSet
    have hmem : ∀ v, Φ w v ∈ (extChartAt (𝓡 3) (c v)).target := fun v =>
      (extChartAt (𝓡 3) (c v)).map_source (hAsrc w hw.1 v)
    show _ * mappedDensity D η A w = (fderiv ℝ Φ w).det * _
    rw [configurationDensity_chart D η c hmem, mappedDensity_comp D η
      (A := fun v x => (extChartAt (𝓡 3) (c v)).symm (x v)) (fun v => ?_)
      ((hΦ w hw.1).differentiableAt (by simp)) fun v => ?_]
    · ring
    · exact (((contMDiffOn_extChartAt_symm (n := ∞) (c v)).contMDiffAt
        ((isOpen_extChartAt_target (c v)).mem_nhds (hmem v))).mdifferentiableAt (by simp)).comp (Φ w)
        (differentiableAt_apply v _).mdifferentiableAt
    · filter_upwards [hΩ.mem_nhds hw.1] with x hx
      exact ((extChartAt (𝓡 3) (c v)).left_inv (hAsrc x hx v)).symm
  · intro w hw w' hw' heq
    funext v
    refine placeMap_injective he hr hε (a := some v) (Metric.ball_subset_closedBall (hw.1 v))
      (Metric.ball_subset_closedBall (hw'.1 v)) ?_
    exact (extChartAt (𝓡 3) (c v)).injOn (hAsrc w hw.1 v) (hAsrc w' hw'.1 v) (congrFun heq v)

end Jacobi.PointClusters

end
