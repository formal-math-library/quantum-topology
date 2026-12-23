/-
The discs at which a further condition reaches its bound are ends of an oriented one-manifold.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Orientation
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SignedEnds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SplicedDiscs

/-!
# Boundary ends

Conditions, one less than the index, cut out a set of discs, and a further function bounds a part of
it from below.  A disc of the set at which this function takes the bound, and at which it is a
coordinate, is an end of the part.  The function falls along the end, so the sign of the end is the
opposite of the sign of the conditions together with the function.

## Main results

* `SeidelSmith.hasBasis_nearDiscs`: the neighbourhoods of a disc.
* `SeidelSmith.IsCutOut.setOf_lt`: the part of the set is cut out by the same conditions.
* `SeidelSmith.IsCutOut.isSignedEnd_boundary`: the end at a boundary disc.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)

noncomputable section

namespace SeidelSmith

/-- A function that is continuous and injective near a point of a line is open at this point. -/
theorem image_mem_nhds_of_injOn {M : Type*} [TopologicalSpace M] (Φ : OpenPartialHomeomorph M ℝ)
    {x : M} (hx : x ∈ Φ.source) {f : M → ℝ} {N : Set M} (hN : N ∈ 𝓝 x) (hc : ContinuousOn f N)
    (hi : InjOn f N) : f '' N ∈ 𝓝 (f x) := by
  have h1 : Φ.target ∩ Φ.symm ⁻¹' N ∈ 𝓝 (Φ x) :=
    inter_mem (Φ.open_target.mem_nhds (Φ.map_source hx))
      ((Φ.continuousAt_symm (Φ.map_source hx)).preimage_mem_nhds (by rwa [Φ.left_inv hx]))
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  rw [Real.closedBall_eq_Icc] at hball
  have hlt : Φ x - r < Φ x + r := by linarith
  have hm : Φ x ∈ Ioo (Φ x - r) (Φ x + r) := ⟨by linarith, by linarith⟩
  have hcont : ContinuousOn (f ∘ Φ.symm) (Icc (Φ x - r) (Φ x + r)) :=
    hc.comp (Φ.continuousOn_symm.mono fun t ht => (hball ht).1) fun t ht => (hball ht).2
  have hinj : InjOn (f ∘ Φ.symm) (Icc (Φ x - r) (Φ x + r)) :=
    hi.comp (Φ.symm.injOn.mono fun t ht => (hball ht).1) fun t ht => (hball ht).2
  have hsub : f ∘ Φ.symm '' Icc (Φ x - r) (Φ x + r) ⊆ f '' N := by
    rintro _ ⟨t, ht, rfl⟩
    exact mem_image_of_mem f (hball ht).2
  have hfx : (f ∘ Φ.symm) (Φ x) = f x := congrArg f (Φ.left_inv hx)
  rw [← hfx]
  rcases hcont.strictMonoOn_of_injOn_Icc' hlt.le hinj with h | h
  · exact mem_of_superset (Ioo_mem_nhds
      (h (left_mem_Icc.2 hlt.le) (Ioo_subset_Icc_self hm) hm.1)
      (h (Ioo_subset_Icc_self hm) (right_mem_Icc.2 hlt.le) hm.2))
      (Ioo_subset_Icc_self.trans ((intermediate_value_Icc hlt.le hcont).trans hsub))
  · exact mem_of_superset (Ioo_mem_nhds
      (h (Ioo_subset_Icc_self hm) (right_mem_Icc.2 hlt.le) hm.2)
      (h (left_mem_Icc.2 hlt.le) (Ioo_subset_Icc_self hm) hm.1))
      (Ioo_subset_Icc_self.trans ((intermediate_value_Icc' hlt.le hcont).trans hsub))

section Near

variable {X E : Type*} [TopologicalSpace X] [MetricSpace E] {e : X → E}
  {S : Set C(closedBall (0 : ℂ) 1, X)}

/-- The discs near a disc are those of a ball for the distance of uniform convergence. -/
theorem nearDiscs_eq_preimage_ball (he : Continuous e) (w : C(closedBall (0 : ℂ) 1, X)) (r : ℝ) :
    nearDiscs e S w r = (fun u : S => (⟨e, he⟩ : C(X, E)).comp u.1) ⁻¹'
      ball ((⟨e, he⟩ : C(X, E)).comp w) r := by
  ext u
  have hc : Continuous fun z => dist (e (u.1 z)) (e (w z)) :=
    (he.comp u.1.continuous).dist (he.comp w.continuous)
  refine ⟨fun ⟨δ, hδ, h⟩ => ContinuousMap.dist_lt_iff_of_nonempty.2 fun z => ?_, fun h =>
    ⟨_, h, fun s t => ContinuousMap.dist_apply_le_dist (f := (⟨e, he⟩ : C(X, E)).comp u.1)
      (g := (⟨e, he⟩ : C(X, E)).comp w) (GLUB.stripPointIn s t)⟩⟩
  exact (StripPath.denseRange_stripPoint.induction_on
    (p := fun z => dist (e (u.1 z)) (e (w z)) ≤ δ) z (isClosed_le hc continuous_const)
      fun a => h a.2 a.1).trans_lt hδ

/-- The discs near a disc are an open set. -/
theorem isOpen_nearDiscs (he : Continuous e) (w : C(closedBall (0 : ℂ) 1, X)) (r : ℝ) :
    IsOpen (nearDiscs e S w r) := by
  rw [nearDiscs_eq_preimage_ball he]
  exact isOpen_ball.preimage ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val)

/-- The sets of discs near a disc are a basis of its neighbourhoods. -/
theorem hasBasis_nearDiscs (he : Topology.IsEmbedding e) (w : S) :
    (𝓝 w).HasBasis (fun r : ℝ => 0 < r) (nearDiscs e S w.1) := by
  have h := (ContinuousMap.isInducing_postcomp (⟨e, he.continuous⟩ : C(X, E)) he.toIsInducing).comp
    (Topology.IsInducing.subtypeVal (t := S))
  rw [h.nhds_eq_comap, funext (nearDiscs_eq_preimage_ball he.continuous w.1)]
  exact Metric.nhds_basis_ball.comap _

end Near

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {a a' : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (a : X) a'} {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {w : C(closedBall (0 : ℂ) 1, X)}
  {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {S S' : Set C(closedBall (0 : ℂ) 1, X)}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The part of a set cut out by conditions where a continuous function is larger than a number is
cut out by the same conditions. -/
theorem IsCutOut.setOf_lt (hG : IsCutOut J φ G S) {f : C(closedBall (0 : ℂ) 1, X) → ℝ} {δ : ℝ}
    (hf : ∀ u ∈ S, δ < f u →
      ContinuousWithinAt f (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) u) :
    IsCutOut J φ G {u ∈ S | δ < f u} where
  subset u hu := hG.subset hu.1
  eventually_mem_iff u hu := by
    filter_upwards [hG.eventually_mem_iff u hu.1, (hf u hu.1 hu.2).eventually_const_lt hu.2]
      with v hv h1 using ⟨fun h => hv.1 h.1, fun h => ⟨hv.2 h, h1⟩⟩
  exists_isGermAt u hu := hG.exists_isGermAt u hu.1

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A positive coordinate of a set of discs is one of each of its subsets. -/
theorem restrict_mem_positiveCoordinates {c : Set S × (S → ℝ)}
    (hc : c ∈ positiveCoordinates o J φ G S) (hS : S' ⊆ S) :
    (inclusion hS ⁻¹' c.1, c.2 ∘ inclusion hS) ∈ positiveCoordinates o J φ G S' := by
  have hi := continuous_inclusion hS
  refine ⟨hc.1.preimage hi, hc.2.1.comp hi.continuousOn (mapsTo_preimage _ _),
    hc.2.2.1.comp (inclusion_injective hS).injOn (mapsTo_preimage _ _), fun u hu => ?_⟩
  obtain ⟨h, g, hh, hg, hev, hs⟩ := hc.2.2.2 _ hu
  exact ⟨h, g, hh, hg, hi.continuousAt.eventually hev, hs⟩

section Boundary

variable (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
  (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
include hp hp' hα hβ hT hJ hF

/-- Conditions that with one more have a sign other than zero are transverse. -/
theorem isRegularAt_of_hasFieldSign {n : ℕ}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
    (hreg : IsRegularOfIndex p Tα Tβ J (a : X) a' w n) {h : MeanCondition d X k}
    {g : MeanCondition d X 1} (hh : h.IsDefinedAt (stripForm w)) (hg : g.IsDefinedAt (stripForm w))
    {ε : ℤ} (hε : ε ≠ 0) (hs : HasFieldSign o J φ w (fun v =>
      Fin.append (h.slope (stripForm w) v) (g.slope (stripForm w) v)) ε) :
    h.IsRegularAt p Tα Tβ J (a : X) a' w := fun Φ Ψ V W ρ R hc ξ hξ z => by
  obtain ⟨v, hv⟩ := (bijective_of_hasFieldSign hp hp' hα hβ hT hJ hF hh hg hw hc hξ
    (hreg Φ Ψ V W ρ R hc ξ hξ).1 hε hs).2 (z.1, z.2, 0)
  have h1 := Prod.ext_iff.1 hv
  exact ⟨v, Prod.ext h1.1 (Prod.ext_iff.1 h1.2).1⟩

variable [T2Space X] (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥) (hG : IsCutOut J φ G S)
include h𝒥 hG

/-- Near a disc at which a function is a mean with a sign, the function times the sign orders the
discs as a positive coordinate does. -/
theorem IsCutOut.exists_positiveCoordinate_order (w : S)
    (hreg : IsRegularOfIndex p Tα Tβ J (a : X) a' w.1 (k + 1)) {h : MeanCondition d X k}
    (hh : h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w.1)
    {f : C(closedBall (0 : ℂ) 1, X) → ℝ} {g : MeanCondition d X 1}
    (hg : g.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) (fun u _ => f u) w.1)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hs : HasFieldSign o J φ w.1 (fun v =>
      Fin.append (h.slope (stripForm w.1) v) (g.slope (stripForm w.1) v)) ε) :
    ∃ c ∈ positiveCoordinates o J φ G S, ∃ N ∈ 𝓝 w, N ⊆ c.1 ∧
      ContinuousOn (fun u : S => f u.1) N ∧
      ∀ u ∈ N, ∀ v ∈ N, ε * f u.1 < ε * f v.1 ↔ c.2 u < c.2 v := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> decide
  obtain ⟨c, hc, hwc⟩ := hG.exists_positiveCoordinate (o := o) hp hp' hα hβ hT hJ hF h𝒥 w hreg hh
    (isRegularAt_of_hasFieldSign hp hp' hα hβ hT hJ hF (hG.subset w.2) hreg hh.1 hg.1 hε0 hs)
  obtain ⟨h', g', hh', hg', hev, hs'⟩ := hc.2.2.2 w hwc
  have hfg : ∀ u : S, g.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
      (fun u _ => f u) u.1 → ∀ᶠ v : S in 𝓝 u, f v.1 = g.value (stripForm v.1) 0 := fun u hu =>
    (hG.tendsto_val u).eventually (hu.2.mono fun v hv => congrFun hv 0)
  have hcont : ∀ᶠ u : S in 𝓝 w, ContinuousAt (fun u : S => f u.1) u := by
    filter_upwards [(hG.tendsto_val w).eventually hg.eventually] with u hu
    exact (((continuous_apply 0).continuousAt.comp (MeanCondition.continuousAt_value hu.1)).comp
      continuous_subtype_val.continuousAt).congr ((hfg u hu).mono fun v hv => hv.symm)
  obtain ⟨N, hN, hord⟩ : ∃ N ∈ 𝓝 w, ∀ u ∈ N, ∀ v ∈ N,
      ε * g.value (stripForm u.1) 0 < ε * g.value (stripForm v.1) 0 ↔
        g'.value (stripForm u.1) 0 < g'.value (stripForm v.1) 0 := by
    rcases hε with rfl | rfl
    · simpa only [Int.cast_one, one_mul] using hG.exists_nhds_order_iff hp hp' hα hβ hT hJ hF w hreg
        hh hh' hg.1 hg' one_ne_zero hs hs'
    · have h1 := hG.exists_nhds_order_iff (g := g.neg) hp hp' hα hβ hT hJ hF w hreg hh hh' hg.1 hg'
        one_ne_zero (by simpa only [g.slope_neg, neg_neg] using hs.neg_last) hs'
      simpa only [g.value_neg, Pi.neg_apply, Int.cast_neg, Int.cast_one, neg_one_mul] using h1
  refine ⟨c, hc, _, inter_mem hN (inter_mem (hc.1.mem_nhds hwc) (hcont.and ((hfg w hg).and hev))),
    fun u hu => hu.2.1, fun u hu => hu.2.2.1.continuousWithinAt, fun u hu v hv => ?_⟩
  rw [hu.2.2.2.1, hv.2.2.2.1, hu.2.2.2.2, hv.2.2.2.2]
  exact hord u hu.1 v hv.1

/-- **The end at a boundary disc.**  At a disc `w` of a set cut out by conditions let a function of
the value `δ` be a mean that has the sign `ε` together with the conditions.  Then the part of the
set where the function is larger than `δ` has an end at `w`, of the sign `-ε`. -/
theorem IsCutOut.isSignedEnd_boundary {E : Type*} [MetricSpace E] {e : X → E}
    (he : Topology.IsEmbedding e) (hw : w ∈ S)
    (hreg : IsRegularOfIndex p Tα Tβ J (a : X) a' w (k + 1)) {h : MeanCondition d X k}
    (hh : h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w)
    {f : C(closedBall (0 : ℂ) 1, X) → ℝ} {δ : ℝ} (hδ : f w = δ) {g : MeanCondition d X 1}
    (hg : g.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) (fun u _ => f u) w)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hs : HasFieldSign o J φ w (fun v =>
      Fin.append (h.slope (stripForm w) v) (g.slope (stripForm w) v)) ε) :
    IsSignedEnd (positiveCoordinates o J φ G {u ∈ S | δ < f u})
      (nearDiscs e {u ∈ S | δ < f u} w) (fun u => (f u.1 - δ)⁻¹) (-ε) := by
  subst hδ
  have hb := hasBasis_nearDiscs he (⟨w, hw⟩ : S)
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> decide
  obtain ⟨c, hc, N, hN, hNc, hcont, hord⟩ := hG.exists_positiveCoordinate_order (o := o) hp hp' hα
    hβ hT hJ hF h𝒥 ⟨w, hw⟩ hreg hh hg hε hs
  have hle : {u ∈ S | f w < f u} ⊆ S := fun u hu => hu.1
  have hinj : InjOn (fun u : S => f u.1) N := fun u hu v hv huv => by
    refine hc.2.2.1 (hNc hu) (hNc hv) (le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_))
    · exact ((hord v hv u hu).2 h).ne (by rw [show f u.1 = f v.1 from huv])
    · exact ((hord u hu v hv).2 h).ne (by rw [show f u.1 = f v.1 from huv])
  obtain ⟨r, hr, hrN⟩ := hb.mem_iff.1 hN
  have hr' : MapsTo (inclusion hle) (nearDiscs e {u ∈ S | f w < f u} w r) N := fun u hu => hrN hu
  refine ⟨isOpen_nearDiscs he.continuous w, fun _ hle u ⟨δ, hδ, h⟩ => ⟨δ, hδ.trans_le hle, h⟩,
    ⟨r, hr, ?_⟩, ⟨r, hr, fun u hu v hv huv => ?_⟩, fun T => ?_, fun r' hr' => ?_, fun u => ?_, ?_,
    r, hr, fun u hu => ⟨_, restrict_mem_positiveCoordinates hc hle, hNc (hr' hu), ?_⟩⟩
  · exact ((hcont.comp (continuous_inclusion hle).continuousOn hr').sub continuousOn_const).inv₀
      fun u _ => (sub_pos.2 u.2.2).ne'
  · exact inclusion_injective hle (hinj (hr' hu) (hr' hv)
      (sub_left_injective (inv_injective huv)))
  · obtain ⟨r', hr', h1⟩ := hb.mem_iff.1 ((hcont.continuousAt hN).eventually_lt
      (continuousAt_const (y := f w + (|T| + 1)⁻¹)) (lt_add_of_pos_right _ (by positivity)))
    refine ⟨r', hr', fun u hu => (lt_add_of_le_of_pos (le_abs_self T) one_pos).trans ?_⟩
    exact (lt_inv_comm₀ (by positivity) (sub_pos.2 u.2.2)).2
      (sub_lt_iff_lt_add'.2 (h1 (show inclusion hle u ∈ _ from hu)))
  · obtain ⟨Φ, hΦ⟩ := hG.exists_lineChart hp hp' hα hβ hT hJ hF ⟨w, hw⟩ hreg hh
      (isRegularAt_of_hasFieldSign hp hp' hα hβ hT hJ hF (hG.subset hw) hreg hh.1 hg.1 hε0 hs)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (image_mem_nhds_of_injOn Φ hΦ
      (inter_mem hN (hb.mem_of_mem hr')) (hcont.mono inter_subset_left)
        (hinj.mono inter_subset_left))
    refine ⟨δ⁻¹, fun l hl => ?_⟩
    have hl0 : 0 < l := (inv_pos.2 hδ).trans hl
    obtain ⟨u, hu, hul⟩ := hball (show f w + l⁻¹ ∈ ball (f w) δ by
      rw [mem_ball, dist_self_add_left, Real.norm_of_nonneg (inv_pos.2 hl0).le]
      exact inv_lt_of_inv_lt₀ hδ hl)
    refine ⟨⟨u.1, u.2, ?_⟩, hu.2, ?_⟩
    · exact (lt_add_of_pos_right _ (inv_pos.2 hl0)).trans_eq hul.symm
    · rw [show f u.1 = _ from hul, add_sub_cancel_left, inv_inv]
  · obtain ⟨U, V, hU, hV, huU, hwV, hUV⟩ := t2_separation (x := inclusion hle u) (y := ⟨w, hw⟩)
      fun h => u.2.2.ne' (congrArg (fun u : S => f u.1) h)
    obtain ⟨r', hr', h1⟩ := hb.mem_iff.1 (hV.mem_nhds hwV)
    exact ⟨r', hr', ((continuous_inclusion hle).continuousAt.eventually_mem (hU.mem_nhds huU)).mono
      fun v hv h2 => hUV.le_bot ⟨hv, h1 h2⟩⟩
  · rcases hε with rfl | rfl <;> simp
  · filter_upwards [(isOpen_nearDiscs he.continuous w r).mem_nhds hu] with v hv hlt
    have h1 : f v.1 < f u.1 := sub_lt_sub_iff_right _ |>.1
      ((inv_lt_inv₀ (sub_pos.2 u.2.2) (sub_pos.2 v.2.2)).1 hlt)
    rcases hε with rfl | rfl
    · simpa using (hord _ (hr' hv) _ (hr' hu)).1 (by simpa using h1)
    · simpa using (hord _ (hr' hu) _ (hr' hv)).1 (by simpa using h1)

end Boundary

end SeidelSmith
