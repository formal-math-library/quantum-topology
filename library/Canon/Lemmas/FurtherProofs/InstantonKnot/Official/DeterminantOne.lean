/-
Automorphisms of determinant one of a bundle with a lift off a curve, as sections of its quaternion
bundle.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.TransverseCurve
import Canon.Lemmas.GaugeAnalysis.WebLiftCalculus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Bundle

/-!
# Automorphisms of determinant one

Let a bundle with structure group `SO(3)` over a closed three-manifold have a lift to `SU(2)` off a
closed curve.  The automorphisms of the bundle which extend to the lift are the conjugations by the
smooth sections of norm one of the quaternion bundle: off the curve such a section is read from the
automorphism of the lift, as signs do not matter for conjugation, and it extends across the curve,
which does not separate the manifold near its points.

## Main results

* `FurtherProofs.InstantonKnot.Official.isCompatible_iff_exists_isSmooth`: the correspondence.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision FarTopology.Excision.ParallelFrame

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

/-- Over a conjugate rotation lies the turned quaternion. -/
theorem liftsRotation_quaternionTurn {h S : End3} {q : ℍ[ℝ]} (hh : IsRotation h)
    (hq : LiftsRotation q S) : LiftsRotation (quaternionTurn h q) (h * S * star h) := by
  obtain ⟨a, ha⟩ := exists_lifts hh
  rw [quaternionTurn_of_lifts hh ha]
  exact lifts_mul (lifts_mul ha hq) (lifts_star ha).1

section Extension

variable {M : Type*} [TopologicalSpace M] {w : Set M} {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A set which is a straight line near each of its points does not separate near them, and these
are limits of points off it. -/
theorem exists_isPreconnected_sdiff (hw : IsLocallyStraight w F) {m : M} (hm : m ∈ w) {V : Set M}
    (hV : V ∈ 𝓝 m) :
    ∃ N ∈ 𝓝 m, N ⊆ V ∧ IsPreconnected (N \ w) ∧ (N \ w).Nonempty := by
  obtain ⟨φ, hmφ, hφ0, hφw⟩ := hw m hm
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (φ.open_target.mem_nhds (hφ0 ▸ φ.map_source hmφ))
    (φ.symm.continuousAt (hφ0 ▸ φ.map_source hmφ) |>.preimage_mem_nhds
      (show V ∈ 𝓝 (φ.symm 0) by rwa [← hφ0, φ.left_inv hmφ])))
  have hN : (φ.symm '' Metric.ball 0 r) \ w = φ.symm '' (Metric.ball 0 r ∩ {p | p.2 ≠ 0}) := by
    ext z
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hz⟩
      refine ⟨p, ⟨hp, fun h0 => hz ?_⟩, rfl⟩
      rwa [hφw _ (φ.map_target (hrt hp).1), φ.right_inv (hrt hp).1]
    · rintro ⟨p, ⟨hp, hp0⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, fun hz => hp0 ?_⟩
      rwa [hφw _ (φ.map_target (hrt hp).1), φ.right_inv (hrt hp).1] at hz
  refine ⟨φ.symm '' Metric.ball 0 r, ?_, image_subset_iff.2 fun p hp => (hrt hp).2, ?_, ?_⟩
  · exact (φ.isOpen_image_symm_of_subset_target Metric.isOpen_ball fun p hp => (hrt hp).1).mem_nhds
      ⟨0, Metric.mem_ball_self hr, by rw [← hφ0, φ.left_inv hmφ]⟩
  · rw [hN]
    exact (isPreconnected_ball_diff hr).image _
      (φ.continuousOn_symm.mono fun p hp => (hrt hp.1).1)
  · rw [hN]
    refine Nonempty.image _ ⟨(0, r / 2, 0), ?_, by simp [hr.ne']⟩
    rw [mem_ball_zero_iff]
    simp [Prod.norm_def, abs_of_pos hr, hr]

/-- Off a set which is locally a straight line lie points near each point. -/
theorem dense_compl (hw : IsLocallyStraight w F) : Dense wᶜ := fun m => by
  by_cases hm : m ∈ w
  · refine mem_closure_iff_nhds.2 fun V hV => ?_
    obtain ⟨N, -, hNV, -, z, hz⟩ := exists_isPreconnected_sdiff hw hm hV
    exact ⟨z, hNV hz.1, hz.2⟩
  · exact subset_closure hm

/-- **Lifts extend across a curve.** -/
theorem exists_tendsto_of_lifts (hw : IsLocallyStraight w) (hwc : IsClosed w) {O : Set M}
    (hO : IsOpen O) {f : M → End3} (hf : ContinuousOn f O) (hr : ∀ x ∈ O, IsRotation (f x))
    {g : M → ℍ[ℝ]} (hg : ContinuousOn g (O \ w)) (hl : ∀ x ∈ O \ w, LiftsRotation (g x) (f x))
    {m : M} (hm : m ∈ O) : ∃ q, LiftsRotation q (f m) ∧ Tendsto g (𝓝[wᶜ] m) (𝓝 q) := by
  by_cases hmw : m ∈ w
  · obtain ⟨N, c, hNo, hmN, hNO, hc, hcl⟩ := exists_continuousOn_lifts hO hf hr hm
    obtain ⟨N', hN', hN'N, hpre, -⟩ := exists_isPreconnected_sdiff hw hmw (hNo.mem_nhds hmN)
    have hct : Tendsto c (𝓝[wᶜ] m) (𝓝 (c m)) :=
      (hc.continuousAt (hNo.mem_nhds hmN)).tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ x in 𝓝[wᶜ] m, x ∈ N' \ w :=
      inter_mem (mem_nhdsWithin_of_mem_nhds hN') self_mem_nhdsWithin
    have hsub : N' \ w ⊆ O \ w := sdiff_subset_sdiff_left (hN'N.trans hNO)
    have hgc : ∀ x ∈ N' \ w, g x = c x * (star (c x) * g x) := fun x hx => by
      rw [← mul_assoc, (unit_mul_star (hcl x (hN'N hx.1)).1).1, one_mul]
    have hcg : ContinuousOn (fun x => star (c x) * g x) (N' \ w) :=
      (hc.mono (sdiff_subset.trans hN'N)).star.mul (hg.mono hsub)
    rcases hpre.eq_one_or_eq_neg_one_of_sq_eq hcg fun x hx => by
      have := (unit_mul_star (hcl x (hN'N hx.1)).1).2
      rcases CircleModel.eq_or_neg_of_lifts (hl x (hsub hx)) (hcl x (hN'N hx.1)) with h | h <;>
        simp [h, this] with h | h
    · refine ⟨c m, hcl m hmN, hct.congr' ?_⟩
      filter_upwards [hev] with x hx
      rw [hgc x hx, show star (c x) * g x = 1 from h hx, mul_one]
    · refine ⟨-c m, ?_, hct.neg.congr' ?_⟩
      · simpa using lifts_mul FlatModel.liftsRotation_neg_one (hcl m hmN)
      · filter_upwards [hev] with x hx
        rw [hgc x hx, show star (c x) * g x = -1 from h hx, mul_neg, mul_one]
  · have hgm : ContinuousAt g m := hg.continuousAt ((hO.sdiff hwc).mem_nhds ⟨hm, hmw⟩)
    exact ⟨g m, hl m ⟨hm, hmw⟩, hgm.tendsto.mono_left nhdsWithin_le_nhds⟩

end Extension

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {A : BifoldAtlas n I M (∅ : Set M)}

/-- Changes of frames turn convergent quaternions into convergent ones. -/
theorem tendsto_quaternionTurn_change (P : BifoldBundle A) (hA : ∀ i, Convex ℝ (A.domain i))
    {i j : A.Index} {x : M} (hi : x ∈ A.chart i '' A.domain i) (hj : x ∈ A.chart j '' A.domain j)
    {q : M → ℍ[ℝ]} {a : ℍ[ℝ]} {l : Filter M} (hl : l ≤ 𝓝 x) (hq : Tendsto q l (𝓝 a)) :
    Tendsto (fun m => quaternionTurn (change (I := I) P hA i j m) (q m)) l
      (𝓝 (quaternionTurn (change (I := I) P hA i j x) a)) := by
  obtain ⟨N, c, hNo, hxN, hN, hc, hcl⟩ := exists_continuousOn_lifts
    ((A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl).inter
      (A.isOpen_image j _ (A.isOpen_domain j) Subset.rfl)) (f := change (I := I) P hA i j)
    (fun m hm => (contMDiffAt_change P hA hm.1 hm.2).continuousAt.continuousWithinAt)
    (fun m hm => isRotation_change P hA hm.1 hm.2) ⟨hi, hj⟩
  have hct : Tendsto c l (𝓝 (c x)) := (hc.continuousAt (hNo.mem_nhds hxN)).tendsto.mono_left hl
  rw [quaternionTurn_of_lifts (isRotation_change P hA hi hj) (hcl x hxN)]
  refine ((hct.mul hq).mul hct.star).congr' ?_
  filter_upwards [hl (hNo.mem_nhds hxN)] with m hm
  rw [quaternionTurn_of_lifts (isRotation_change P hA (hN hm).1 (hN hm).2) (hcl m hm)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A chart with a convex domain is read back. -/
theorem inv_of_chart_eq (hA : ∀ i, Convex ℝ (A.domain i)) {i : A.Index} {x : Coord n} {m : M}
    (hx : x ∈ A.domain i) (h : A.chart i x = m) : inv A i m = x :=
  h ▸ inv_chart (injOn_chart (hA i) fun _ hx => isFree_of_mem_domain hx) hx

/-- The change of frames between two points over one point. -/
theorem change_eq_transition (P : BifoldBundle A) (hA : ∀ i, Convex ℝ (A.domain i)) {i j : A.Index}
    {x y : Coord n} {m : M} (hx : x ∈ A.domain j) (hy : y ∈ A.domain i) (hxm : A.chart j x = m)
    (hym : A.chart i y = m) : change (I := I) P hA i j m = P.transition j i x y := by
  show P.transition j i (inv A j m) (inv A i m) = _
  rw [inv_of_chart_eq hA hx hxm, inv_of_chart_eq hA hy hym]

/-- Changes of frames act one after the other. -/
theorem quaternionTurn_change_change (P : BifoldBundle A) (hA : ∀ i, Convex ℝ (A.domain i))
    {i j k : A.Index} {x : M} (hi : x ∈ A.chart i '' A.domain i) (hj : x ∈ A.chart j '' A.domain j)
    (hk : x ∈ A.chart k '' A.domain k) (p : ℍ[ℝ]) :
    quaternionTurn (change (I := I) P hA i j x) (quaternionTurn (change (I := I) P hA j k x) p) =
      quaternionTurn (change (I := I) P hA i k x) p := by
  rw [← quaternionTurn_mul_apply (isRotation_change P hA hi hj) (isRotation_change P hA hj hk)]
  exact congrArg (fun h => quaternionTurn h p) (cocycle_mul (ρ := wholeSection (hA i))
    (σ := wholeSection (hA j)) (θ := wholeSection (hA k)) hi hj hk)

/-- An automorphism of the bundle in two charts. -/
theorem change_mul_mul_star {P : BifoldBundle A} (hA : ∀ i, Convex ℝ (A.domain i))
    {τ : FrameZeroForm A} (hτ : P.IsBundleIso P τ) {i j : A.Index} {x : M}
    (hi : x ∈ A.chart i '' A.domain i) (hj : x ∈ A.chart j '' A.domain j) :
    change (I := I) P hA i j x * τ j (inv A j x) * star (change (I := I) P hA i j x) =
      τ i (inv A i x) := by
  have h := hτ.2.2 j i _ _ (isRegularPoint_of_mem_domain (inv_spec hj).1)
    (isRegularPoint_of_mem_domain (inv_spec hi).1) ((inv_spec hj).2.trans (inv_spec hi).2.symm)
  obtain ⟨a, ha⟩ := exists_lifts (isRotation_change (I := I) P hA hi hj)
  have h' : change (I := I) P hA i j x * τ j (inv A j x) =
    τ i (inv A i x) * change (I := I) P hA i j x := h
  rw [h', mul_assoc, (lifts_star ha).2, mul_one]

variable [CompactSpace M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}
  (hB : P.IsConnection B) {R w : Set M} {τ : FrameZeroForm A}

/-- **From sections to automorphisms.**  An automorphism which is conjugation by a smooth section
extends to every lift. -/
theorem isCompatible_of_isSmooth (L : SpinLift P R) (T : Set M) (hτ : P.IsBundleIso P τ)
    {u : M → ℍ[ℝ]} (hu : (quaternionBundle (I := I) g ho hA hB).IsSmooth u)
    (hl : ∀ k : charts A, ∀ x ∈ A.chart k.1 '' A.domain k.1,
      LiftsRotation ((quaternionBundle (I := I) g ho hA hB).read k u x) (τ k.1 (inv A k.1 x))) :
    L.IsCompatible L T τ := by
  set C := frameCover (I := I) g ho hA
  set F := quaternionBundle (I := I) g ho hA hB
  let t : A.Index → M → ℍ[ℝ] := fun i m =>
    quaternionTurn (change (I := I) P hA i (C.first m).1 m) (u m)
  have hread : ∀ k : charts A, ∀ m ∈ A.chart k.1 '' A.domain k.1, F.read k u m = t k.1 m :=
    fun k m hm => congrArg (fun e : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => e (u m))
      ((bundleCover g ho hA hB).turn_of_mem hm)
  have ht : ∀ i j m, m ∈ A.chart i '' A.domain i → m ∈ A.chart j '' A.domain j →
      quaternionTurn (change (I := I) P hA i j m) (t j m) = t i m := fun i j m hi hj =>
    quaternionTurn_change_change P hA hi hj (C.mem_source_first m) _
  have hlt : ∀ i, ∀ m ∈ A.chart i '' A.domain i, LiftsRotation (t i m) (τ i (inv A i m)) :=
    fun i m hm => by
      have hk := C.mem_source_first m
      rw [← ht i _ m hm hk, ← hread _ m hk, ← change_mul_mul_star hA hτ hm hk]
      exact liftsRotation_quaternionTurn (isRotation_change P hA hm hk) (hl _ m hk)
  have htc : ∀ i, ∀ m ∈ A.chart i '' A.domain i, ContinuousAt (t i) m := fun i m hm => by
    have hk := C.mem_source_first m
    have h := tendsto_quaternionTurn_change (I := I) P hA hm hk le_rfl
      ((hu (C.first m)).continuousOn.continuousAt ((C.isOpen_source _).mem_nhds hk)).tendsto
    rw [hread _ m hk, ht i _ m hm hk] at h
    refine h.congr' ?_
    filter_upwards [(A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl).mem_nhds hm,
      (C.isOpen_source _).mem_nhds hk] with z hz hzk
    rw [hread _ z hzk, ht i _ z hz hzk]
  refine ⟨fun p q x y => L.lift p q x y * t p.1 (A.chart p.1 x),
    fun p hp q hq x hx y hy e _ => ?_,
    fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e₁ e₂ _ => ?_,
    fun p hp q hq V ψ hψ => ?_⟩
  · have hd := ((L.isOpen_piece p hp).2 x hx).1.1
    have h := hlt p.1 _ (mem_image_of_mem _ hd)
    rw [inv_of_chart_eq (I := I) hA hd rfl] at h
    exact lifts_mul (L.liftsRotation p hp q hq x hx y hy e) h
  · have hd := ((L.isOpen_piece p hp).2 x hx).1.1
    have hd' := ((L.isOpen_piece p' hp').2 x' hx').1.1
    have hlr := L.liftsRotation p hp p' hp' x hx x' hx' e
    have hm' : A.chart p.1 x ∈ A.chart p'.1 '' A.domain p'.1 := e ▸ mem_image_of_mem _ hd'
    have hch := change_eq_transition (I := I) P hA hd hd' rfl e.symm
    have h := ht p'.1 p.1 _ hm' (mem_image_of_mem _ hd)
    rw [hch, quaternionTurn_of_lifts (hch ▸ isRotation_change P hA hm' (mem_image_of_mem _ hd))
      hlr] at h
    beta_reduce
    rw [← e, ← h, mul_assoc (L.lift p' q' x' y'), mul_assoc _ (star _), (unit_mul_star hlr.1).2,
      mul_one, ← mul_assoc, ← mul_assoc,
      L.lift_comp p hp p' hp' q' hq' x hx x' hx' y' hy' e (e.symm.trans e₂),
      L.lift_comp p hp q hq q' hq' x hx y hy y' hy' e₁ (e₁.symm.trans e₂)]
  · refine ((L.continuousOn_lift p hp q hq V ψ hψ).mono fun z hz => ⟨hz.1, hz.2.1⟩).mul
      fun r hr => ?_
    have hd := ((L.isOpen_piece p hp).2 r hr.1.2).1.1
    exact ((htc p.1 _ (mem_image_of_mem _ hd)).comp ((A.continuousOn_chart p.1).continuousAt
      ((A.isOpen_domain p.1).mem_nhds hd))).continuousWithinAt

omit [CompactSpace M] in
/-- An automorphism which extends to a lift is conjugation by quaternions in all charts, where the
lift is given. -/
theorem exists_section_of_isCompatible (L : SpinLift P R) (hτ : P.IsBundleIso P τ)
    (hL : L.IsCompatible L R τ) :
    ∃ s : A.Index → M → ℍ[ℝ], ∀ i, ∀ m ∈ R, m ∈ A.chart i '' A.domain i →
      LiftsRotation (s i m) (τ i (inv A i m)) ∧ ContinuousAt (s i) m ∧
        ∀ j, m ∈ A.chart j '' A.domain j →
          quaternionTurn (change (I := I) P hA i j m) (s j m) = s i m := by
  classical
  obtain ⟨v, hv1, hv2, hv3⟩ := hL
  have hmem : ∀ p ∈ L.pieces, ∀ x ∈ p.2, x ∈ A.domain p.1 ∧ A.chart p.1 x ∈ R := fun p hp x hx =>
    ⟨((L.isOpen_piece p hp).2 x hx).1.1, ((L.isOpen_piece p hp).2 x hx).2⟩
  choose p hp x hx hpx using L.exists_piece
  let s : A.Index → M → ℍ[ℝ] := fun i m => if h : m ∈ R then
    quaternionTurn (change (I := I) P hA i (p m h).1 m) (v (p m h) (p m h) (x m h) (x m h)) else 1
  have hs : ∀ i, ∀ q ∈ L.pieces, ∀ y ∈ q.2, ∀ m, A.chart q.1 y = m → m ∈ A.chart i '' A.domain i →
      s i m = quaternionTurn (change (I := I) P hA i q.1 m) (v q q y y) := by
    rintro i q hq y hy _ rfl hi
    obtain ⟨hyd, hm⟩ := hmem q hq y hy
    have hxd := (hmem _ (hp _ hm) _ (hx _ hm)).1
    have e := hpx _ hm
    have h1 := hv2 q hq _ (hp _ hm) q hq _ (hp _ hm) y hy _ (hx _ hm) y hy _ (hx _ hm) e.symm rfl
      e.symm hm
    have h2 := L.liftsRotation q hq _ (hp _ hm) y hy _ (hx _ hm) e.symm
    have hi1 := mem_image_of_mem (A.chart q.1) hyd
    have hi2 : A.chart q.1 y ∈ A.chart (p _ hm).1 '' A.domain (p _ hm).1 := ⟨_, hxd, e⟩
    have h3 := change_eq_transition (I := I) P hA hyd hxd rfl e
    rw [← quaternionTurn_change_change P hA hi hi2 hi1, h3, quaternionTurn_of_lifts
      (h3 ▸ isRotation_change P hA hi2 hi1) h2, ← eq_mul_star_of_mul_eq h2.1 h1]
    exact dif_pos hm
  refine ⟨s, fun i m hm hi => ?_⟩
  obtain ⟨q, hq, y, hy, hym⟩ := L.exists_piece m hm
  have hyd := (hmem q hq y hy).1
  have hyi : m ∈ A.chart q.1 '' A.domain q.1 := ⟨y, hyd, hym⟩
  have hinv : inv A q.1 m = y := inv_of_chart_eq (I := I) hA hyd hym
  have hq2 := (L.isOpen_piece q hq).1.mem_nhds hy
  rw [hs i q hq y hy m hym hi]
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · have h := hv1 q hq q hq y hy y hy rfl (hym.symm ▸ hm)
    rw [P.transition_self _ _ (isRegularPoint_of_mem_domain hyd), one_mul] at h
    rw [← change_mul_mul_star hA hτ hi hyi, hinv]
    exact liftsRotation_quaternionTurn (isRotation_change P hA hi hyi) h
  · have hc := (wholeSection (I := I) (hA q.1)).continuousAt_toFun hyi
    have hv : ContinuousAt (fun r => v q q r r) y := by
      refine (hv3 q hq q hq (A.domain q.1) id ⟨A.isOpen_domain q.1, Subset.rfl, mapsTo_id _,
        contDiffOn_id, fun r _ => rfl⟩).continuousAt ?_
      filter_upwards [hq2] with r hr
      exact ⟨⟨(hmem q hq r hr).1, hr⟩, hr, (hmem q hq r hr).2⟩
    rw [← hinv] at hv hq2
    have h := tendsto_quaternionTurn_change (I := I) P hA hi hyi le_rfl
      (hv.comp (f := inv A q.1) hc).tendsto
    rw [Function.comp_apply, hinv, ← hs i q hq y hy m hym hi] at h
    refine h.congr' ?_
    filter_upwards [(A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl).mem_nhds hi,
      (A.isOpen_image q.1 _ (A.isOpen_domain q.1) Subset.rfl).mem_nhds hyi,
      hc.preimage_mem_nhds hq2] with z hz hzq hzy
    exact (hs i q hq _ hzy z (inv_spec hzq).2 hz).symm
  · rw [hs j q hq y hy m hym hj]
    exact quaternionTurn_change_change P hA hi hj hyi _

/-- **From automorphisms to sections.**  An automorphism which extends to a lift off a curve is
conjugation by a smooth section. -/
theorem exists_isSmooth_of_isCompatible (hw : IsLocallyStraight w) (hwc : IsClosed w)
    (hR : R = wᶜ) (L : SpinLift P R) (hτ : P.IsBundleIso P τ) (hL : L.IsCompatible L R τ) :
    ∃ u, (quaternionBundle (I := I) g ho hA hB).IsSmooth u ∧
      ∀ k : charts A, ∀ x ∈ A.chart k.1 '' A.domain k.1, LiftsRotation
        ((quaternionBundle (I := I) g ho hA hB).read k u x) (τ k.1 (inv A k.1 x)) := by
  subst hR
  obtain ⟨s, hs⟩ := exists_section_of_isCompatible (I := I) hA L hτ hL
  have hopen : ∀ i, IsOpen (A.chart i '' A.domain i) := fun i =>
    A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl
  have hext : ∀ i, ∀ m ∈ A.chart i '' A.domain i, ∃ q, LiftsRotation q (τ i (inv A i m)) ∧
      Tendsto (s i) (𝓝[wᶜ] m) (𝓝 q) := fun i m hm =>
    exists_tendsto_of_lifts hw hwc (hopen i) (f := fun m => τ i (inv A i m))
      (((hτ.1 i).continuousOn.comp (wholeSection (I := I) (hA i)).contMDiffOn_toFun.continuousOn
        (wholeSection (I := I) (hA i)).mapsTo))
      (fun z hz => hτ.2.1 i _ (inv_spec hz).1)
      (fun z hz => (hs i z hz.2 hz.1).2.1.continuousWithinAt) (fun z hz => (hs i z hz.2 hz.1).1) hm
  have hd := dense_compl hw
  let t : A.Index → M → ℍ[ℝ] := fun i => extendFrom wᶜ (s i)
  have ht : ∀ i, ∀ m ∈ A.chart i '' A.domain i, Tendsto (s i) (𝓝[wᶜ] m) (𝓝 (t i m)) :=
    fun i m hm => tendsto_extendFrom ((hext i m hm).imp fun _ h => h.2)
  have htc : ∀ i, ContinuousOn (t i) (A.chart i '' A.domain i) := fun i =>
    continuousOn_extendFrom (fun m _ => hd m) fun m hm => (hext i m hm).imp fun _ h => h.2
  have htl : ∀ i, ∀ m ∈ A.chart i '' A.domain i, LiftsRotation (t i m) (τ i (inv A i m)) :=
    fun i m hm => by
      obtain ⟨q, hq, hqt⟩ := hext i m hm
      rwa [show t i m = q from extendFrom_eq (hd m) hqt]
  have hts : ∀ i, ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (t i) (A.chart i '' A.domain i) := fun i m hm => by
    have hmd := (A.isOpen_domain i).mem_nhds (inv_spec hm).1
    have h : ContDiffAt ℝ ∞ (fun r => t i (A.chart i r)) (inv A i m) := by
      refine contDiffAt_of_liftsRotation (R := τ i) (ContinuousAt.comp (g := t i) ?_
        ((A.continuousOn_chart i).continuousAt hmd)) ((hτ.1 i).contDiffAt hmd) ?_
      · rw [(inv_spec hm).2]
        exact (htc i).continuousAt ((hopen i).mem_nhds hm)
      · filter_upwards [hmd] with r hr
        have h := htl i _ (mem_image_of_mem _ hr)
        rwa [inv_of_chart_eq (I := I) hA hr rfl] at h
    refine ((h.contMDiffAt.comp m ((wholeSection (I := I) (hA i)).contMDiffOn_toFun.contMDiffAt
      ((hopen i).mem_nhds hm))).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(hopen i).mem_nhds hm] with z hz
    exact congrArg (t i) (inv_spec hz).2.symm
  have hch : ∀ k l : charts A, ∀ m, m ∈ (frameCover (I := I) g ho hA).source k →
      m ∈ (frameCover (I := I) g ho hA).source l →
        (bundleCover g ho hA hB).change k l m (t l.1 m) = t k.1 m := fun k l m hk hl => by
    have := mem_closure_iff_nhdsWithin_neBot.1 (hd m)
    refine tendsto_nhds_unique (tendsto_quaternionTurn_change (I := I) P hA hk hl nhdsWithin_le_nhds
      (ht l.1 m hl)) ((ht k.1 m hk).congr' ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((hopen k.1).mem_nhds hk),
      mem_nhdsWithin_of_mem_nhds ((hopen l.1).mem_nhds hl)] with z hz hzk hzl
    exact ((hs k.1 z hz hzk).2.2 l.1 hzl).symm
  exact ⟨(frameCover (I := I) g ho hA).glue fun k => t k.1,
    (bundleCover g ho hA hB).isSmooth_glue hch fun k => hts k.1, fun k m hm =>
      ((bundleCover g ho hA hB).read_glue hch (k := k) hm).symm ▸ htl k.1 m hm⟩

/-- A transverse curve is closed and locally a straight line. -/
theorem isLocallyStraight_of_isTransverseCurve {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold J ∞ Y] [T2Space Y]
    [BoundarylessManifold J Y] {θ : Y → ℂ} {w : Set Y}
    (hw : InstantonFloer.Admissible.IsTransverseCurve J θ w) :
    IsClosed w ∧ IsLocallyStraight w := by
  obtain ⟨k, c, hemb, hdisj, rfl, hv⟩ := hw
  exact isLocallyStraight_of_circles finrank_euclideanSpace_fin (fun a => c a)
    (fun a => (c a).contMDiff) hemb hdisj fun a t => (hv a t).1

/-- **Automorphisms of determinant one.**  Over a closed manifold the automorphisms of a marked
bundle which extend to the lift off the curve are the conjugations by the smooth sections of norm
one of the quaternion bundle. -/
theorem isCompatible_iff_exists_isSmooth {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold J ∞ Y] [T2Space Y]
    [BoundarylessManifold J Y] [CompactSpace Y] {A : BifoldAtlas 3 J Y (∅ : Set Y)}
    (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {θ : Y → ℂ}
    {w : Set Y} (hw : InstantonFloer.Admissible.IsTransverseCurve J θ w)
    (c : MarkedConnection A univ w) {τ : FrameZeroForm A} (hτ : c.bundle.IsBundleIso c.bundle τ) :
    c.spin.IsCompatible c.spin (univ \ (∅ ∪ w)) τ ↔
      ∃ u, (quaternionBundle (I := J) g ho hA c.isConnection).IsSmooth u ∧
        ∀ k : charts A, ∀ x ∈ A.chart k.1 '' A.domain k.1,
          LiftsRotation ((quaternionBundle (I := J) g ho hA c.isConnection).read k u x)
            (τ k.1 (inv A k.1 x)) := by
  obtain ⟨hwc, hws⟩ := isLocallyStraight_of_isTransverseCurve hw
  refine ⟨fun h => ?_, fun ⟨_, hu, hl⟩ =>
    isCompatible_of_isSmooth g ho hA c.isConnection c.spin _ hτ hu hl⟩
  exact exists_isSmooth_of_isCompatible g ho hA c.isConnection hws hwc
    (by simp [compl_eq_univ_sdiff]) c.spin hτ h

end FurtherProofs.InstantonKnot.Official
