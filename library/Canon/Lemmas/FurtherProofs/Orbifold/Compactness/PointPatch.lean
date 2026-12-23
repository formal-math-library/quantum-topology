/-
Patches of families of connections over an orbifold, near points where the energy does not
concentrate.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.LebesguePatch
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Energy
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Average
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.CurvatureSection

/-!
# Patches at points without concentration over orbifolds

A family of connections whose energy does not concentrate at a point of an orbifold has gauges near
this point in which the connections are as close to each other as one likes, if the self-dual
curvature is bounded in `L^(5/2)` near the point: such gauges exist on the manifold over the
orbifold, and their changes from one connection to another can be averaged over the moves.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isPatch_of_eLpNorm`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- The points of a uniformised set over a small set lie near the centre. -/
theorem OrbifoldSpace.IsUniformized.exists_preimage_subset {W : Set (Cover I X)}
    {s : Finset (Move I X)} (h : IsUniformized W s) {y : Cover I X} (hy : y ∈ W)
    (hs : ∀ m ∈ s, move m y = y) {O : Set (Cover I X)} (hO : O ∈ 𝓝 y) :
    ∃ U : Set X, IsOpen U ∧ proj y ∈ U ∧ W ∩ proj ⁻¹' U ⊆ O := by
  have h1 : ∀ᶠ u in 𝓝 y, ∀ m ∈ s, move m u ∈ O := (eventually_all_finset s).2 fun m hm =>
    ((move m).continuousAt (h.subset_source hm hy)).eventually (by rwa [hs m hm])
  obtain ⟨P, hP, hPo, hyP⟩ := eventually_nhds_iff.1 (h1.and (h.isOpen.mem_nhds hy))
  refine ⟨proj '' P, isOpenMap_proj P hPo, ⟨y, hyP, rfl⟩, ?_⟩
  rintro w ⟨hw, u, hu, huw⟩
  obtain ⟨m, hm, rfl⟩ := h.surjOn (hP u hu).2 ⟨hw, huw.symm⟩
  exact (hP u hu).1 m hm

namespace QuaternionBundle

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] {T : MetricFrame I X 4}
  {F : QuaternionBundle T} {κ : Type*} {A : κ → X → FormSpace}

/-- Moves carry tame families of gauges to tame ones. -/
theorem isTame_along {l : Filter κ} (hA : ∀ n, F.IsConnection (A n)) {v : κ → Cover I X → ℍ[ℝ]}
    {m : Move I X} {u : Cover I X} (hu : u ∈ (move m).source)
    (h : F.onCover.IsTame l (fun n => A n ∘ proj) v (move m u)) :
    F.onCover.IsTame l (fun n => A n ∘ proj) (fun n => F.along m (v n)) u := by
  obtain ⟨U, hU, K, hK, hn⟩ := h
  refine ⟨(move m).source ∩ move m ⁻¹' interior U, inter_mem ((move m).open_source.mem_nhds hu)
    ((move m).continuousAt hu (interior_mem_nhds.2 hU)), K, hK, hn.mono fun n hn =>
      ⟨fun y hy => ⟨F.isSmoothAt_along (hn.1 _ (interior_subset hy.2)).1 hy.1,
        (norm_along m y).trans (hn.1 _ (interior_subset hy.2)).2⟩, ?_⟩⟩
  exact (eLpNorm_gaugeTransform_along_le (hA n) ((move m).isOpen_inter_preimage isOpen_interior)
    isOpen_interior inter_subset_left (fun y hy => hy.2) (fun y hy => hn.1 y (interior_subset hy))
      5).trans ((eLpNorm_mono_measure _ (Measure.restrict_mono interior_subset le_rfl)).trans hn.2)

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] {x : X}

/-- **Patches from one connection**: gauges on a small open set in which the connections of a family
are close to one connection. -/
theorem isPatch_of_eLpNorm_sub_le {l : Filter κ} (hA : ∀ n, F.IsConnection (A n))
    {B : X → FormSpace} (hB : F.IsConnection B) {U L : Set X} (hU : IsOpen U) (hL : IsCompact L)
    (hUL : U ⊆ L) {u : κ → X → ℍ[ℝ]} {C ε : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ᶠ n in l, (∀ x ∈ U, F.IsSmoothAt (u n) x ∧ ‖u n x‖ = 1) ∧
      (∀ p ∈ ({2, 4} : Set ℝ≥0∞),
        eLpNorm (F.gaugeTransform (u n) (A n) - B) p (T.volume.restrict U) ≤ ε / 2) ∧
        eLpNorm (F.gaugeTransform (u n) (A n) - B) 5 (T.volume.restrict U) ≤ C) :
    F.IsPatch l A u U ε := by
  have hc {n : κ} (hn : ∀ x ∈ U, F.IsSmoothAt (u n) x ∧ ‖u n x‖ = 1) {x : X} (hx : x ∈ U) :
      F.forms.IsSmoothAt (F.gaugeTransform (u n) (A n)) x :=
    ((hA n).isSmoothAt_gaugeTransform (eventually_of_mem (hU.mem_nhds hx) hn)).1
  have hm {n : κ} (hn : ∀ x ∈ U, F.IsSmoothAt (u n) x ∧ ‖u n x‖ = 1) :
      AEStronglyMeasurable (fun x => ‖F.gaugeTransform (u n) (A n) x - B x‖)
        (T.volume.restrict U) :=
    ContinuousOn.aestronglyMeasurable (fun x hx => (MetricBundle.continuousAt_norm_sub (hc hn hx)
      (hB.1.isSmoothAt x)).continuousWithinAt) hU.measurableSet
  have hle (m n : κ) (x : X) : ‖F.gaugeTransform (u m) (A m) x - F.gaugeTransform (u n) (A n) x‖ ≤
      ‖F.gaugeTransform (u m) (A m) x - B x‖ + ‖F.gaugeTransform (u n) (A n) x - B x‖ := by
    rw [← sub_sub_sub_cancel_right _ _ (B x)]
    exact norm_sub_le _ _
  refine ⟨hU, h.mono fun n hn => hn.1, fun x hx => ⟨U, hU.mem_nhds hx,
    C + eLpNorm B 5 (T.volume.restrict L), ?_, h.mono fun n hn => ⟨hn.1, ?_⟩⟩,
    ⟨_, h, fun m hm' n hn p hp => ?_⟩, ⟨_, h, fun m hm n hn D hD hDU => ?_⟩, L, hL, _, h,
    fun m hm n hn x hx => absurd (hUL hx.1) hx.2⟩
  · exact ENNReal.add_ne_top.2 ⟨hC, (hB.1.memLp_restrict 5 hL).2.ne⟩
  · refine (eLpNorm_mono_real fun x => norm_le_norm_sub_add _ (B x)).trans ((eLpNorm_add_le
      (hm hn.1) hB.1.stronglyMeasurable.aestronglyMeasurable.norm (by norm_num)).trans
        (add_le_add ?_ ?_))
    · rw [eLpNorm_norm]
      exact hn.2.2
    · rw [eLpNorm_norm]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono hUL le_rfl)
  · refine (eLpNorm_mono_real fun x => hle m n x).trans
      ((eLpNorm_add_le (hm hm'.1) (hm hn.1) ?_).trans ?_)
    · rcases hp with rfl | rfl <;> norm_num
    · rw [eLpNorm_norm, eLpNorm_norm]
      exact (add_le_add (hm'.2.1 p hp) (hn.2.1 p hp)).trans_eq (ENNReal.add_halves ε)
  · obtain ⟨C, hC⟩ := (hL.of_isClosed_subset hD (hDU.trans hUL)).exists_bound_of_continuousOn
      fun x hx => (MetricBundle.continuousAt_norm_sub (hc hm.1 (hDU hx))
        (hc hn.1 (hDU hx))).continuousWithinAt
    exact ⟨C, fun x hx => by simpa using hC x hx⟩

/-- **Patches at points without concentration**, near which the self-dual curvature is bounded in a
Lebesgue space. -/
theorem exists_isPatch_of_eLpNorm {l : Ultrafilter κ} (hA : ∀ n, F.IsConnection (A n))
    (hE : ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε)
    (hF : ∃ Λ : ℝ≥0, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ i,
      eLpNorm (F.selfDualCurvature (A n) i) (5 / 2) (T.volume.restrict V) ≤ Λ)
    {N : Set X} (hN : N ∈ 𝓝 x) : ∃ U : Set X, x ∈ U ∧ U ⊆ N ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ u, F.IsPatch l A u U ε := by
  set y : Cover I X := lift x
  have hyx : proj y = x := proj_lift x
  obtain ⟨W₀, s₀, hyW₀, -, hW₀⟩ := exists_isUniformized_subset (y := y) univ_mem
  have hs₀ : (1 : ℝ≥0) ≤ s₀.card := by
    obtain ⟨m, hm, -⟩ := hW₀.surjOn hyW₀ ⟨hyW₀, rfl⟩
    exact_mod_cast Finset.card_pos.2 ⟨m, hm⟩
  -- small sets of the manifold over small sets of the orbifold
  have hover {V : Set X} (hV : V ∈ 𝓝 x) : ∃ V' ∈ 𝓝 y,
      (T.cover.volume.restrict V').map proj ≤ ((s₀.card : ℝ≥0) : ℝ≥0∞) • T.volume.restrict V := by
    have h1 := hW₀.inter_preimage (isOpen_interior (s := V))
    refine ⟨W₀ ∩ proj ⁻¹' interior V, h1.isOpen.mem_nhds ⟨hyW₀, ?_⟩, ?_⟩
    · rw [mem_preimage, hyx]
      exact mem_interior_iff_mem_nhds.2 hV
    · rw [T.map_restrict_of_isUniformized h1]
      exact Measure.le_iff.2 fun B _ => mul_le_mul' (by simp) (Measure.restrict_mono
        (image_subset_iff.2 fun u hu => (interior_subset hu.2 : proj u ∈ V)) le_rfl B)
  have hE' (ε : ℝ) (hε : 0 < ε) : ∃ V ∈ 𝓝 y, ∀ᶠ n in (l : Filter κ),
      ∫⁻ z in V, ENNReal.ofReal (F.onCover.energyDensity (A n ∘ proj) z) ∂T.cover.volume ≤
        ENNReal.ofReal ε := by
    have hs : (0 : ℝ) < s₀.card := by exact_mod_cast one_pos.trans_le hs₀
    obtain ⟨V, hV, hn⟩ := hE (ε / s₀.card) (div_pos hε hs)
    obtain ⟨V', hV', h1⟩ := hover hV
    refine ⟨V', hV', hn.mono fun n hn => ?_⟩
    simp only [energyDensity_proj ((hA n).1.isDiffAt _)]
    rw [← lintegral_map (f := fun x => ENNReal.ofReal (F.energyDensity (A n) x))
      (continuous_energyDensity (hA n)).measurable.ennreal_ofReal continuous_proj.measurable]
    refine (lintegral_mono' h1 le_rfl).trans ?_
    rw [lintegral_smul_measure]
    refine (mul_le_mul' le_rfl hn).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos hs, ENNReal.ofReal_natCast, ENNReal.coe_natCast]
    exact ENNReal.mul_div_cancel (by exact_mod_cast hs.ne') (by simp)
  have hF' : ∃ Λ : ℝ≥0, ∃ V ∈ 𝓝 y, ∀ᶠ n in (l : Filter κ), ∀ i,
      eLpNorm (F.onCover.selfDualCurvature (A n ∘ proj) i) (5 / 2) (T.cover.volume.restrict V) ≤
        Λ := by
    obtain ⟨Λ, V, hV, hn⟩ := hF
    obtain ⟨V', hV', h1⟩ := hover hV
    refine ⟨s₀.card * Λ, V', hV', hn.mono fun n hn i => ?_⟩
    have h2 : F.onCover.selfDualCurvature (A n ∘ proj) i = F.selfDualCurvature (A n) i ∘ proj :=
      funext fun z => selfDualCurvature_proj ((hA n).1.isDiffAt _) i
    rw [h2]
    exact (MetricFrame.eLpNorm_comp_proj_le hs₀ h1
      (by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num)
      ((PiLp.continuous_apply 2 _ i.succ).comp_aestronglyMeasurable
        (F.isSmooth_selfDualCurvature (hA n).1).stronglyMeasurable.aestronglyMeasurable)).trans
      ((mul_le_mul' le_rfl (hn i)).trans_eq (ENNReal.coe_mul _ _).symm)
  obtain ⟨v, O, hyO, hON, hO⟩ := InstantonKnot.QuaternionBundle.exists_isPatch_of_eLpNorm
    (F := F.onCover) (fun n => isConnection_comp_proj_iff.2 (hA n)) hE' hF'
    (continuous_proj.continuousAt (hyx.symm ▸ hN) : proj ⁻¹' N ∈ 𝓝 y)
  have hA' (n : κ) : F.onCover.IsConnection (A n ∘ proj) := isConnection_comp_proj_iff.2 (hA n)
  -- a small uniformised set near the point
  obtain ⟨V, hV, K, hK, hKn⟩ := (hO 1 one_pos).isTame y ⟨hyO, notMem_empty _⟩
  obtain ⟨W', a, hyW', hW'O, hW', hay⟩ := exists_isUniformized_centred (y := y)
    (inter_mem ((hO 1 one_pos).isOpen.mem_nhds hyO) hV)
  have := Manifold.locallyCompact_of_finiteDimensional I (M := Cover I X)
  obtain ⟨L, hyL, hLW', hL⟩ := local_compact_nhds (hW'.isOpen.mem_nhds hyW')
  obtain ⟨U₀, hU₀, hyU₀, hU₀L⟩ := hW'.exists_preimage_subset hyW' hay hyL
  set W := W' ∩ proj ⁻¹' U₀
  have hW : IsUniformized W a := hW'.inter_preimage hU₀
  have hyW : y ∈ W := ⟨hyW', hyU₀⟩
  -- the moves change the transition functions little
  have htame {z : Cover I X} (hz : z ∈ W') : F.onCover.IsTame l (fun n => A n ∘ proj) v z :=
    (hO 1 one_pos).isTame z ⟨(hW'O hz).1, notMem_empty _⟩
  have htrans (m : Move I X) : ∃ s ∈ l, m ∈ a → ∀ i ∈ s, ∀ j ∈ s, ∀ z ∈ L,
      ‖(v i z)⁻¹ * F.along m (v i) z - (v j z)⁻¹ * F.along m (v j) z‖ ≤ 1 / 4 := by
    by_cases hm : m ∈ a
    · obtain ⟨s, hs, h1⟩ := InstantonKnot.QuaternionBundle.exists_forall_norm_transition_sub_le
        (F := F.onCover) hL (fun z hz => htame (hLW' hz)) (fun z hz =>
          isTame_along hA (hW'.subset_source hm (hLW' hz)) (htame (hW'.mapsTo hm (hLW' hz)))) hA'
            (by norm_num : (0 : ℝ) < 1 / 4)
      exact ⟨s, hs, fun _ => h1⟩
    · exact ⟨univ, univ_mem, fun h => absurd h hm⟩
  choose s hs hs' using htrans
  refine ⟨proj '' W, ⟨y, hyW, hyx⟩, image_subset_iff.2 fun z hz => hON (hW'O hz.1).1,
    fun ε hε => ?_⟩
  -- the averages of the changes of gauge from one connection to the others
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 2 * a.card) (by finiteness)
    (ENNReal.half_pos hε.ne').ne'
  obtain ⟨t, ht, htδ⟩ := (hO δ (ENNReal.coe_pos.2 hδ)).exists_eLpNorm_le
  obtain ⟨S, hS, hSn⟩ := ((eventually_of_mem ht fun _ h => h).and
    (((eventually_all_finset a).2 fun m _ => hs m).and hKn)).exists_mem
  obtain ⟨b, hb⟩ := l.nonempty_of_mem hS
  have hsm {n : κ} (hn : n ∈ S) {z : Cover I X} (hz : z ∈ W) :
      F.onCover.IsSmoothAt (v n) z ∧ ‖v n z‖ = 1 := (hSn n hn).2.2.1 z (hW'O hz.1).2
  have hex (n : κ) : ∃ w : X → ℍ[ℝ], n ∈ S → (∀ x ∈ proj '' W, F.IsSmoothAt w x ∧ ‖w x‖ = 1) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → eLpNorm (F.gaugeTransform w (A n) - A b) p
        (T.volume.restrict (proj '' W)) ≤ a.card * (2 *
          eLpNorm (F.onCover.gaugeTransform (v n) (A n ∘ proj) -
            F.onCover.gaugeTransform (v b) (A b ∘ proj)) p (T.cover.volume.restrict W)) := by
    by_cases hn : n ∈ S
    · exact (exists_gauge_of_transition hW (hA n) (hA b) (fun z hz => hsm hn hz)
        (fun z hz => hsm hb hz) fun m hm z hz => hs' m hm n ((hSn n hn).2.1 m hm) b
          ((hSn b hb).2.1 m hm) z (hU₀L hz)).imp fun w hw _ => hw
    · exact ⟨1, fun h => absurd h hn⟩
  choose u hu using hex
  refine ⟨u, isPatch_of_eLpNorm_sub_le hA (hA b) (isOpenMap_proj _ hW.isOpen)
    (hL.image continuous_proj) (image_mono hU₀L) (C := a.card * (2 * (K + K))) (by finiteness)
      (eventually_of_mem hS fun n hn => ⟨(hu n hn).1, fun p hp => ?_, ?_⟩)⟩
  · refine ((hu n hn).2 p (by rcases hp with rfl | rfl <;> norm_num)).trans (le_trans ?_ hδε.le)
    rw [← mul_assoc, mul_comm, mul_comm (a.card : ℝ≥0∞)]
    exact mul_le_mul' ((eLpNorm_mono_measure _ (Measure.restrict_mono (fun z hz => (hW'O hz.1).1)
      le_rfl)).trans (htδ n (hSn n hn).1 b (hSn b hb).1 p hp)) le_rfl
  · refine ((hu n hn).2 5 (by norm_num)).trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_))
    have h1 {n : κ} (hn : n ∈ S) : AEStronglyMeasurable
        (fun z => ‖F.onCover.gaugeTransform (v n) (A n ∘ proj) z‖) (T.cover.volume.restrict W) ∧
          eLpNorm (fun z => ‖F.onCover.gaugeTransform (v n) (A n ∘ proj) z‖) 5
            (T.cover.volume.restrict W) ≤ K := by
      have h2 (z) (hz : z ∈ W) := ((hA' n).isSmoothAt_gaugeTransform
        (eventually_of_mem (hW.isOpen.mem_nhds hz) fun z hz => hsm hn hz)).1.continuousAt_norm
      refine ⟨ContinuousOn.aestronglyMeasurable (fun z hz => (h2 z hz).continuousWithinAt)
        hW.isOpen.measurableSet, ?_⟩
      rw [eLpNorm_norm]
      exact (eLpNorm_mono_measure _ (Measure.restrict_mono (fun z hz => (hW'O hz.1).2)
        le_rfl)).trans (hSn n hn).2.2.2
    exact (eLpNorm_mono_real fun z => norm_sub_le _ _).trans ((eLpNorm_add_le (h1 hn).1 (h1 hb).1
      (by norm_num)).trans (add_le_add (h1 hn).2 (h1 hb).2))

end QuaternionBundle

end FurtherProofs.Orbifold
