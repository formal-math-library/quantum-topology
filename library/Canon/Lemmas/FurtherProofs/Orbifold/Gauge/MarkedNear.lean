/-
Isomorphisms of marked bundles near the points of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.HalfTurn
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.DownLift
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Marked
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OddPoint
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PeriodicSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedFrame

/-!
# Marked bundles near a point

Two bundles with the same marking are isomorphic near each point, and the isomorphism fits to their
lifts to the unit quaternions.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsMarked.exists_isConjugation_near`
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Topology

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X X'} {x : X}

/-- Lifts carry the order of the local groups. -/
private theorem OrbifoldSpace.IsLift.isDoubleAt
    {e : OpenPartialHomeomorph (Cover I X) (Cover I' X')} (he : OrbifoldSpace.IsLift j x e)
    (hd : IsDoubleAt I (lift x : Cover I X)) : IsDoubleAt I' (lift (j x) : Cover I' X') := by
  obtain ⟨W, hW, h1⟩ := hd
  have h2 : Tendsto e.symm (𝓝 (lift (j x))) (𝓝 (lift x)) := by
    simpa only [j.left_inv he.mem_source] using he.symm.tendsto_lift
  refine ⟨e.target ∩ e.symm ⁻¹' W, inter_mem (e.open_target.mem_nhds he.symm.lift_mem_source)
    (h2 hW), fun u hu => le_trans ?_ (h1 _ hu.2)⟩
  refine encard_le_encard_of_injOn (f := e.symm) (fun v hv => ⟨hv.1.2, ?_⟩)
    fun v hv v' hv' => e.symm.injOn hv.1.1 hv'.1.1
  exact (he.symm.proj_apply hv.1.1).trans ((congrArg j.symm hv.2).trans
    (he.symm.proj_apply hu.1).symm)

/-- **Isomorphisms near a point with twisted fibres.**  In frames in which the moves are constant,
the isomorphism is a constant conjugation. -/
private theorem QuaternionBundle.IsTwistedFrame.exists_isCovered {m : Move I X}
    {P : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F.IsTwistedFrame x m P C)
    {m' : Move I' X'} {P' : Cover I' X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C' : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h' : F'.IsTwistedFrame (j x) m' P' C') (hd : IsDoubleAt I (lift x : Cover I X))
    {e : OpenPartialHomeomorph (Cover I X) (Cover I' X')} (he : OrbifoldSpace.IsLift j x e)
    {c : ℍ[ℝ]} (hc : ‖c‖ = 1) (hC : ∀ q, C' (c * q * c⁻¹) = c * C q * c⁻¹) :
    ∃ (A : Set X) (hA : IsOpen A) (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), x ∈ A ∧
      F.IsCovered F'.toMetricBundle (j.restrOpen A hA) U ∧ (∀ y p q, U y (p * q) = U y p * U y q) ∧
        ∀ᶠ y in 𝓝 (lift x), y ∈ regular → ∀ q, P' (e y) (U (proj y) q) = c * P y q * c⁻¹ := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by simp [hc])
  obtain ⟨L, hL⟩ := exists_forall_eq_mul_mul_inv hc
  let W (y : Cover I X) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (P y).trans (L.trans (P' (e y)).symm)
  have hW (y : Cover I X) (q : ℍ[ℝ]) : P' (e y) (W y q) = c * P y q * c⁻¹ := by simp [W, hL]
  obtain ⟨D, hD, hDe⟩ := h.exists_fibre hd
  obtain ⟨S, hS, hSo, hxS⟩ := eventually_nhds_iff.1 ((eventually_mem_set.2 hD).and
    ((e.open_source.eventually_mem he.lift_mem_source).and (h.isSmoothAt_iff.and
      ((he.tendsto_lift.eventually h'.isSmoothAt_iff).and (h.apply_move.and
        ((he.tendsto_lift.eventually h'.apply_move).and (h.lift_move hd h' he)))))))
  obtain ⟨U, hU, hUW, hUS⟩ := MetricBundle.exists_isCovered_of_isLift (F := F.toMetricBundle)
    (F' := F'.toMetricBundle) he hSo hxS (fun y hy => (hS y hy).2.1) (W := W)
    (InstantonKnot.MetricBundle.isCovered_of_forall fun f y hy hf => by
      obtain ⟨-, -, h3, h4, -⟩ := hS y hy.2
      refine (h3 _).2 (((L.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt).comp y
        (((h4 f).1 hf).comp y (he.contMDiffAt hy.1))).congr_of_eventuallyEq
          (.of_forall fun w => ?_))
      simp [W])
    fun y hy hyr z hz hzy => by
      obtain ⟨hyD, hye, -, -, h3, h4, h5⟩ := hS y hy
      rcases hDe y hyD hyr z (hS z hz).1 hzy with rfl | rfl
      · rfl
      · refine LinearIsometryEquiv.ext fun q => (P' (e (move m y))).injective ?_
        rw [hW, h3 hyr, h5 hyr, h4 ((he.mem_regular_iff hye).2 hyr), hW, hC]
  refine ⟨_, isOpenMap_proj S hSo, U, ⟨_, hxS, proj_lift x⟩, hU, fun y p q => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hUW y
    refine (P' (e z)).injective ?_
    rw [hz, h'.map_mul, hW, hW, hW, h.map_mul]
    simp [mul_assoc, hc0]
  · filter_upwards [hSo.mem_nhds hxS] with y hy hyr q
    rw [hUS y hy hyr, hW]

theorem IsMarking.dense_compl {w : Set X} (hw : IsMarking I w) : Dense (singularSet I X ∪ w)ᶜ := by
  have hs : Function.Surjective (proj : Cover I X → X) := fun y => ⟨lift y, proj_lift y⟩
  exact (hs.denseRange.dense_image continuous_proj hw.isNonseparating.dense_compl).mono
    (by rintro _ ⟨y, hy, rfl⟩; exact hy)

/-- Small open sets which the singular set and `w` do not separate. -/
theorem IsMarking.exists_isPreconnected [I.Boundaryless] {w : Set X} (hw : IsMarking I w)
    (y : X) {N : Set X} (hN : N ∈ 𝓝 y) :
    ∃ N' ⊆ N, IsOpen N' ∧ y ∈ N' ∧ IsPreconnected (N' \ (singularSet I X ∪ w)) := by
  have : LocallyConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyConnectedSpace
  have : LocallyConnectedSpace (Cover I X) := ChartedSpace.locallyConnectedSpace H _
  have h1 : proj ⁻¹' N ∈ 𝓝 (lift y : Cover I X) :=
    continuous_proj.continuousAt (by rwa [proj_lift])
  obtain ⟨O, ⟨hO, hy, hOc⟩, hON⟩ := (LocallyConnectedSpace.open_connected_basis _).mem_iff.1 h1
  refine ⟨proj '' O, image_subset_iff.2 hON, isOpenMap_proj O hO, ⟨_, hy, proj_lift y⟩, ?_⟩
  rw [← image_sdiff_preimage]
  exact (hw.isNonseparating.isPreconnected_diff hO hOc.isPreconnected).image _
    continuous_proj.continuousOn

/-- The isotropy changes the sign of the quaternion `d`.  Then there are no continuous quaternions
off the singular set and `w` which are `d` up to the sign in the frame `P`. -/
private theorem QuaternionBundle.IsTwistedFrame.false_of_continuousAt [I.Boundaryless] {w : Set X}
    (hw : IsMarking I w) (hX : IsSharp I X) {m : Move I X} {P : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {C : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F.IsTwistedFrame x m P C)
    (hF : ∀ y ∉ singularSet I X ∪ w, ∀ q, F.IsSmoothAt (fun _ => q) y) {d : ℍ[ℝ]} (hd : d ≠ 0)
    (hC : C d = -d) {K : X → ℍ[ℝ]}
    (hK : ∀ᶠ y in 𝓝 x, y ∉ singularSet I X ∪ w → ContinuousAt K y)
    (hKP : ∀ᶠ y in 𝓝 (lift x), proj y ∉ singularSet I X ∪ w →
      P y (K (proj y)) = d ∨ P y (K (proj y)) = -d) : False := by
  have : LocallyConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyConnectedSpace
  have : LocallyConnectedSpace (Cover I X) := ChartedSpace.locallyConnectedSpace H _
  have h1 : Tendsto proj (𝓝 (lift x : Cover I X)) (𝓝 x) :=
    (continuous_proj.tendsto _).trans (by rw [proj_lift])
  obtain ⟨O, ⟨hO, hy, hOc⟩, hO'⟩ := (LocallyConnectedSpace.open_connected_basis _).mem_iff.1
    ((h1.eventually hK).and (hKP.and (h.isSmoothAt_iff.and (h.apply_move.and
      ((move m).open_source.eventually_mem h.lift_mem_source)))))
  have h2 : ContinuousOn (fun y => P y (K (proj y))) (O \ proj ⁻¹' (singularSet I X ∪ w)) := by
    intro z hz
    obtain ⟨h3, -, h4, -⟩ := hO' hz.1
    have h5 : ContinuousAt (fun y => ((P y).toContinuousLinearEquiv : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) z :=
      continuousAt_clm_apply.2 fun q =>
        ((h4 _).1 (MetricBundle.isSmoothAt_proj.1 (hF _ hz.2 q))).continuousAt
    exact (h5.clm_apply
      ((h3 hz.2).comp (f := proj) continuous_proj.continuousAt)).continuousWithinAt
  have h3 := (hw.isNonseparating.isPreconnected_diff hO
    hOc.isPreconnected).eq_one_or_eq_neg_one_of_sq_eq (f := fun y => P y (K (proj y)) * d⁻¹)
    (h2.mul continuousOn_const) fun z hz => by
      rcases (hO' hz.1).2.1 hz.2 with h | h <;> simp [h, hd]
  obtain ⟨z, hz, hzO, hmz⟩ := hw.isNonseparating.dense_compl.inter_nhds_nonempty
    (inter_mem (hO.mem_nhds hy) ((tendsto_move h.lift_mem_source h.move_lift) (hO.mem_nhds hy)))
  obtain ⟨-, h4, -, h5, h6⟩ := hO' hzO
  obtain ⟨W, hW, hi⟩ := not_forall₂.1 (mt proj_mem_singularSet.2 fun h => hz (.inl h))
  have h7 : P (move m z) (K (proj (move m z))) = -P z (K (proj z)) := by
    rw [proj_move m h6, h5 (hX z ⟨W, hW, not_not.1 hi⟩)]
    rcases h4 hz with h | h <;> simp [h, hC]
  have hz' : move m z ∈ O \ proj ⁻¹' (singularSet I X ∪ w) :=
    ⟨hmz, by rw [mem_preimage, proj_move m h6]; exact hz⟩
  have h8 : P (move m z) (K (proj (move m z))) * d⁻¹ = P z (K (proj z)) * d⁻¹ := by
    rcases h3 with h | h <;> exact (h hz').trans (h ⟨hzO, hz⟩).symm
  have : IsAddTorsionFree ℍ[ℝ] := .of_isTorsionFree ℝ ℍ[ℝ]
  have h9 := self_eq_neg.1 ((mul_right_cancel₀ (inv_ne_zero hd) h8).symm.trans h7)
  rcases h4 hz with h | h <;> simp [h, hd] at h9

/-- The points with a lift to the unit quaternions. -/
private theorem QuaternionBundle.IsMarked.exists_mem_iff {w : Set X} {w' : Set X'} {κ : Type*}
    {O : κ → Set X'} {p : κ → X' → ℍ[ℝ]} (hF' : F'.IsMarked w' O p)
    (hj : ∃ e, OrbifoldSpace.IsLift (I := I') (I' := I) j x e) (hjw : j x ∈ w' ↔ x ∈ w) :
    (∃ k, j x ∈ O k) ↔ x ∉ singularSet I X ∪ w := by
  obtain ⟨e, he⟩ := hj
  rw [← mem_iUnion, hF'.isUnitLift.iUnion_eq]
  simp [he.mem_singularSet_iff, hjw]

section Marked

open Complex (exp)

variable {A : Set X} {hA : IsOpen A} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  (hU : F.IsCovered F'.toMetricBundle (j.restrOpen A hA) U) {r : X → ℍ[ℝ]} (hr : ∀ y, ‖r y‖ = 1)
  (hUr : ∀ y q, U y q = r y * q * (r y)⁻¹)
include hU hr hUr

/-- The signs may be changed. -/
private theorem isConjugation_of_signs (hm : ∀ y p q, U y (p * q) = U y p * U y q) {V N : Set X}
    {hN : IsOpen N} (hNA : ∀ y ∈ j.source ∩ N, y ∈ A) {g : X → ℍ[ℝ]}
    (hg : ∀ y, g y = r y ∨ g y = -r y) : F.IsConjugation F' (j.restrOpen N hN) V g := by
  refine ⟨fun y => ?_, U, .of_forall fun y hy => ⟨U, .rfl, j.restrOpen A hA, ⟨hy.1, hNA y hy⟩, .rfl,
    hU⟩, hm, fun y hy q => ?_⟩
  · rcases hg y with h | h <;> simp [h, hr]
  · rcases hg y with h | h <;> simp [h, hUr, inv_neg]

variable {w : Set X} {w' : Set X'} {κ : Type*} {O : κ → Set X'} {p : κ → X' → ℍ[ℝ]}
  (hF : F.IsMarked w (fun _ : Unit => (singularSet I X ∪ w)ᶜ) fun _ _ => 1)
  (hF' : F'.IsMarked w' O p)
  (hj : ∀ x ∈ j.source, ∃ e, OrbifoldSpace.IsLift (I := I') (I' := I) j x e)
  (hjw : ∀ x ∈ j.source, j x ∈ w' ↔ x ∈ w)
include hF hF' hj hjw

/-- Near a point which is not singular the signs of the unit quaternions of an isomorphism can be
chosen such that it fits to the lifts. -/
private theorem exists_isSignedNear [I.Boundaryless] [I'.Boundaryless] (hw : IsMarking I w)
    (hx : x ∈ j.source ∩ A) (hxS : x ∉ singularSet I X) :
    ∃ u, IsSignedNear ((singularSet I X ∪ w)ᶜ ∩ j.source) (fun k => j.source ∩ j ⁻¹' O k)
      (fun k y => p k (j y)) r u x := by
  have hr0 (y : X) : r y ≠ 0 := norm_ne_zero_iff.1 (by simp [hr])
  have hj' {y : X} (hy : y ∈ j.source) : j y ∈ singularSet I' X' ↔ y ∈ singularSet I X :=
    (hj y hy).elim fun _ h => h.mem_singularSet_iff
  have hO {O₂ : Set X'} (h : IsOpen O₂) : IsOpen (j.source ∩ A ∩ j ⁻¹' O₂) :=
    (j.restrOpen A hA).isOpen_inter_preimage h
  -- frames are carried back
  have hback {O₂ : Set X'} {e' : X' → ℍ[ℝ]} (h : F'.IsUnitFrame O₂ e') :
      F.IsUnitFrame (j.source ∩ A ∩ j ⁻¹' O₂) fun y => (r y)⁻¹ * e' (j y) := by
    refine ⟨fun y => by simp [hr, h.1], fun y hy q =>
      (hU.isFibreMap.isSmoothAt hy.1 (h.2 _ hy.2 q)).congr_of_eventuallyEq (.of_forall fun z => ?_)⟩
    refine (U z).injective ((hUr z _).trans (Eq.trans ?_ ((U z).apply_symm_apply _).symm))
    simp [mul_assoc, hr0]
  by_cases hxw : x ∈ w
  · obtain ⟨O₂, e', hO₂, hxO₂, he'⟩ := F'.exists_isUnitFrame (mt (hj' hx.1).1 hxS)
    have h1 : ∀ᶠ y in 𝓝 x, y ∉ singularSet I X := isClosed_singularSet.isOpen_compl.mem_nhds hxS
    obtain ⟨N, g, hN, hxN, hg, hgc⟩ := QuaternionBundle.exists_signs_of_isOddAt hx.1 hxw
      (hw.isFlatAt hxw hxS) (by
        filter_upwards [h1] with y hy hyw q
        simpa using (hF.isUnitLift.isUnitFrame ()).2 y (by simp [hy, hyw]) q)
      (fun A hA hxA g hg => by
        obtain ⟨k, hk⟩ := hF.isOddAt hxw hxS _ (hA.inter isClosed_singularSet.isOpen_compl)
          ⟨hxA, hxS⟩ g ⟨hg.1, fun y hy => hg.2 y hy.1⟩
        exact ⟨k, mt (fun h => h.mono fun y hy => ⟨fun hyw => hy.1 (.inr hyw), hy.2.1⟩) hk⟩)
      hF'.isUnitLift (by
        filter_upwards [h1, j.open_source.mem_nhds hx.1] with y hy hyj
        simp [hj' hyj, hjw y hyj, hy])
      (hF'.isOddAt ((hjw x hx.1).2 hxw) (mt (hj' hx.1).1 hxS)) (hback he') he'
      ((hO hO₂).mem_nhds ⟨hx, hxO₂⟩) (hO₂.mem_nhds hxO₂)
    refine ⟨g, ?_⟩
    filter_upwards [hN.mem_nhds hxN, hA.mem_nhds hx.2] with y hyN hyA hyV
    refine ⟨?_, fun k hk => (hgc k).continuousAt ?_⟩
    · have h2 : e' (j y) ≠ 0 := norm_ne_zero_iff.1 (by simp [he'.1])
      simpa [mul_inv_rev, h2] using hg y
    · filter_upwards [hN.mem_nhds hyN, (hO (hF'.isUnitLift.isOpen k)).mem_nhds ⟨⟨hk.1, hyA⟩, hk.2⟩,
        hF.isUnitLift.isOpen () |>.mem_nhds hyV.1] with z hz hzk hzV
      exact ⟨hz, fun h => hzV (.inr h), hzk.2⟩
  · obtain ⟨k, hk⟩ := (hF'.exists_mem_iff (hj x hx.1) (hjw x hx.1)).2 (by simp [hxS, hxw])
    have h1 := hback (hF'.isUnitLift.isUnitFrame k)
    have h2 := (hO (hF'.isUnitLift.isOpen k)).inter (hF.isUnitLift.isOpen ())
    have hxV : x ∈ (singularSet I X ∪ w)ᶜ := by simp [hxS, hxw]
    obtain ⟨u, hu⟩ := exists_continuousAt_of_conj h1.1 (x := x) (by
      filter_upwards [h2.mem_nhds ⟨⟨hx, hk⟩, hxV⟩] with y hy q
      simpa using (hF.isUnitLift.isUnitFrame ()).continuousAt_conj h1 ⟨hy.2, hy.1⟩ q)
    refine ⟨fun y => p k (j y) * (u y)⁻¹, ?_⟩
    filter_upwards [hu, (hO (hF'.isUnitLift.isOpen k)).mem_nhds ⟨hx, hk⟩] with y hy hyk hyV
    have h3 : p k (j y) ≠ 0 := norm_ne_zero_iff.1 (by simp [(hF'.isUnitLift.isUnitFrame k).1])
    have h4 : u y ≠ 0 := fun h => by simpa [h, h3, hr0] using hy.2
    refine ⟨?_, fun l hl => ?_⟩
    · rcases hy.2 with h | h
      · simp [← h, mul_inv_rev, h3]
      · simp [← neg_eq_iff_eq_neg.2 h, mul_inv_rev, h3, inv_neg]
    · refine ((((hF'.isUnitLift.continuousOn l k).continuousAt (((hF'.isUnitLift.isOpen l).inter
        (hF'.isUnitLift.isOpen k)).mem_nhds ⟨hl.2, hyk.2⟩)).comp (j.continuousAt hl.1)).mul
          (hy.1.inv₀ h4)).congr (.of_forall fun z => mul_assoc _ _ _)

variable {m : ℕ} {b : ℂ × EuclideanSpace ℝ (Fin m) → X} (hb : IsOpenEmbedding b)
  (hbA : range b ⊆ j.source ∩ A) (hbS : ∀ z, b z ∈ singularSet I X ↔ z.1 = 0)
include hb hbA hbS

/-- **Signs in polar coordinates** about the singular set: there are continuous ones.  After a turn
all of them are changed, or none. -/
private theorem exists_signs_polar [I.Boundaryless] [I'.Boundaryless] (hw : IsMarking I w) :
    ∃ (s : ℂ × EuclideanSpace ℝ (Fin m) → ℍ[ℝ]) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      (∀ z, s z = r (b (exp z.1, z.2)) ∨ s z = -r (b (exp z.1, z.2))) ∧
      (∀ k z, j (b (exp z.1, z.2)) ∈ O k →
        ContinuousAt (fun z => (p k (j (b (exp z.1, z.2))))⁻¹ * s z) z) ∧
      ∀ z, b (exp z.1, z.2) ∉ singularSet I X ∪ w →
        s (z.1 + 2 * Real.pi * Complex.I, z.2) = σ • s z := by
  have hj' {y : X} (hy : y ∈ j.source) : (∃ k, j y ∈ O k) ↔ y ∉ singularSet I X ∪ w :=
    hF'.exists_mem_iff (hj y hy) (hjw y hy)
  have hbj (z) : b z ∈ j.source ∩ A := hbA (mem_range_self z)
  obtain ⟨s, σ, hσ, hs, hsc, hsτ⟩ := exists_signs_of_deck (O := fun k => j.source ∩ j ⁻¹' O k)
    (V := (singularSet I X ∪ w)ᶜ ∩ j.source) (p := fun k y => p k (j y)) (r := r)
    (β := fun z : ℂ × EuclideanSpace ℝ (Fin m) => b (exp z.1, z.2))
    (τ := fun z => (z.1 + 2 * Real.pi * Complex.I, z.2))
    ((hF.isUnitLift.isOpen ()).inter j.open_source) (fun y hy => by
      obtain ⟨k, hk⟩ := (hj' hy.2).2 hy.1
      exact mem_iUnion.2 ⟨k, hy.2, hk⟩)
    (fun k y => norm_ne_zero_iff.1 (by simp [(hF'.isUnitLift.isUnitFrame k).1]))
    (fun y => norm_ne_zero_iff.1 (by simp [hr]))
    (hb.continuous.comp ((Complex.continuous_exp.comp continuous_fst).prodMk continuous_snd))
    ((continuous_fst.add continuous_const).prodMk continuous_snd)
    (fun z => by simp only [Complex.exp_periodic z.1])
    (fun z => inter_comm _ _ ▸ hw.dense_compl.open_subset_closure_inter j.open_source (hbj _).1)
    (fun z N hN => by
      obtain ⟨N', h1, h2, h3, h4⟩ := hw.exists_isPreconnected _
        (inter_mem hN (j.open_source.mem_nhds (hbj _).1))
      refine ⟨N', h1.trans inter_subset_left, h2, h3, ?_⟩
      convert h4 using 1
      exact ext fun y => ⟨fun hy => ⟨hy.1, hy.2.1⟩, fun hy => ⟨hy.1, hy.2, (h1 hy.1).2⟩⟩)
    fun z => exists_isSignedNear hU hr hUr hF hF' hj hjw hw (hbj _)
      (mt (hbS _).1 (Complex.exp_ne_zero _))
  exact ⟨s, σ, hσ, hs, fun k z hz => hsc k z ⟨(hj' (hbj _).1).1 ⟨k, hz⟩, (hbj _).1⟩
    ⟨(hbj _).1, hz⟩, fun z hz => hsτ z ⟨hz, (hbj _).1⟩⟩

/-- If no sign is changed after a turn, then the isomorphism fits to the lifts. -/
private theorem exists_isConjugation_of_polar (hm : ∀ y p q, U y (p * q) = U y p * U y q)
    {s : ℂ × EuclideanSpace ℝ (Fin m) → ℍ[ℝ]}
    (hs : ∀ z, s z = r (b (exp z.1, z.2)) ∨ s z = -r (b (exp z.1, z.2)))
    (hsc : ∀ k z, j (b (exp z.1, z.2)) ∈ O k →
      ContinuousAt (fun z => (p k (j (b (exp z.1, z.2))))⁻¹ * s z) z)
    (hsτ : ∀ z, b (exp z.1, z.2) ∉ singularSet I X ∪ w →
      s (z.1 + 2 * Real.pi * Complex.I, z.2) = s z) :
    ∃ g, F.IsConjugation F' (j.restrOpen (range b) hb.isOpen_range) (singularSet I X ∪ w)ᶜ g ∧
      ∀ k, ContinuousOn (fun y => (p k (j y))⁻¹ * g y) {y ∈ range b ∩ j.source | j y ∈ O k} := by
  classical
  have hbj (z) : b z ∈ j.source ∩ A := hbA (mem_range_self z)
  let s' (z : ℂ × EuclideanSpace ℝ (Fin m)) : ℍ[ℝ] :=
    if b (exp z.1, z.2) ∈ singularSet I X ∪ w then r (b (exp z.1, z.2)) else s z
  have hf := factorsThrough_polar hb (f := s') fun z => by
    simp only [s', Complex.exp_periodic z.1]
    split_ifs with h
    exacts [rfl, hsτ z h]
  let g := Function.extend (fun z => b (exp z.1, z.2)) s' r
  have hg (y : X) : g y = r y ∨ g y = -r y := by
    by_cases hy : ∃ z : ℂ × EuclideanSpace ℝ (Fin m), b (exp z.1, z.2) = y
    · obtain ⟨z, rfl⟩ := hy
      simp only [g, hf.extend_apply r z, s']
      split_ifs
      exacts [.inl rfl, hs z]
    · exact .inl (Function.extend_apply' _ _ _ hy)
  refine ⟨g, isConjugation_of_signs hU hr hUr hm (fun y hy => (hbA hy.2).2) hg, fun k => ?_⟩
  rintro _ ⟨⟨⟨z, rfl⟩, -⟩, hz⟩
  have hzV := (hF'.exists_mem_iff (hj _ (hbj z).1) (hjw _ (hbj z).1)).1 ⟨k, hz⟩
  have hz' : b (exp (Complex.log z.1), z.2) = b z := by
    rw [Complex.exp_log fun h => hzV (.inl ((hbS z).2 h))]
  rw [← hz'] at hz hzV ⊢
  refine (continuousAt_polar hb (z := (Complex.log z.1, z.2)) ?_).continuousWithinAt
  refine (hsc k (Complex.log z.1, z.2) hz).congr ?_
  have h2 : Continuous fun z : ℂ × EuclideanSpace ℝ (Fin m) => b (exp z.1, z.2) :=
    hb.continuous.comp ((Complex.continuous_exp.comp continuous_fst).prodMk continuous_snd)
  filter_upwards [h2.continuousAt.eventually_mem ((hF.isUnitLift.isOpen ()).mem_nhds hzV)] with y hy
  simp only [g, hf.extend_apply r y, s', if_neg hy]

end Marked

/-- **Marked bundles are isomorphic near each point.**  The lift of the first bundle consists of the
constants, and the isomorphism is the conjugation by unit quaternions which are continuous with
respect to the lift of the second one. -/
theorem QuaternionBundle.IsMarked.exists_isConjugation_near [I.Boundaryless] [I'.Boundaryless]
    (hd : IsLocallyDouble I X) (hX : IsSharp I X) {w : Set X} (hw : IsMarking I w)
    {F : QuaternionBundle T}
    (hF : F.IsMarked w (fun _ : Unit => (singularSet I X ∪ w)ᶜ) fun _ _ => 1)
    {F' : QuaternionBundle T'} {w' : Set X'} {κ : Type*} {O : κ → Set X'} {p : κ → X' → ℍ[ℝ]}
    (hF' : F'.IsMarked w' O p) {j : OpenPartialHomeomorph X X'}
    (hj : ∀ x ∈ j.source, ∃ e, OrbifoldSpace.IsLift (I := I') (I' := I) j x e)
    (hjw : ∀ x ∈ j.source, j x ∈ w' ↔ x ∈ w) {x : X} (hx : x ∈ j.source) :
    ∃ (A : Set X) (hA : IsOpen A) (g : X → ℍ[ℝ]), x ∈ A ∧
      F.IsConjugation F' (j.restrOpen A hA) (singularSet I X ∪ w)ᶜ g ∧
        ∀ k, ContinuousOn (fun y => (p k (j y))⁻¹ * g y) {y ∈ A ∩ j.source | j y ∈ O k} := by
  obtain ⟨e, he⟩ := hj x hx
  have hr {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hm : ∀ y p q, U y (p * q) = U y p * U y q) :
      ∃ r : X → ℍ[ℝ], (∀ y, ‖r y‖ = 1) ∧ ∀ y q, U y q = r y * q * (r y)⁻¹ := by
    have h1 (y : X) : ∃ q : ℍ[ℝ], ‖q‖ = 1 ∧ ∀ p, U y p = q * p * q⁻¹ := by
      obtain ⟨u, -, hu⟩ := InstantonKnot.exists_conj_of_map_mul (P := ℝ) isOpen_univ convex_univ
        (τ := fun _ => U y) (fun _ => hm y) fun p => contDiffOn_const
      exact ⟨u 0, hu 0 (mem_univ _)⟩
    choose r hr hr' using h1
    exact ⟨r, hr, hr'⟩
  by_cases hxS : x ∈ singularSet I X
  · have hdx := hd.isDoubleAt (lift x)
    obtain ⟨m, P, C, h⟩ := exists_isTwistedFrame (hF.isTwistedAt hxS)
    obtain ⟨m', P', C', h'⟩ :=
      exists_isTwistedFrame (hF'.isTwistedAt (he.mem_singularSet_iff.2 hxS))
    obtain ⟨d, hd1, hC⟩ := InstantonKnot.exists_isUnitPair_of_involution h.map_mul_const
      (h.apply_apply hdx) h.exists_ne
    obtain ⟨d', hd1', hC'⟩ := InstantonKnot.exists_isUnitPair_of_involution h'.map_mul_const
      (h'.apply_apply (he.isDoubleAt hdx)) h'.exists_ne
    obtain ⟨c, hc, hcd⟩ := hd1'.exists_conj_eq hd1
    have hd0 : ‖d 1‖ = 1 := hd1.norm_eq_one 1
    have hW {c : ℍ[ℝ]} (h1 : d' 0 * c = c * d 0 ∨ d' 0 * c = -(c * d 0)) (q : ℍ[ℝ]) :
        C' (c * q * c⁻¹) = c * C q * c⁻¹ := by
      have h2 : d' 0 * (c * q * c⁻¹) * (d' 0)⁻¹ = d' 0 * c * q * (d' 0 * c)⁻¹ := by
        simp [mul_inv_rev, mul_assoc]
      rw [hC', hC, h2]
      rcases h1 with h1 | h1 <;> simp [h1, mul_assoc, mul_inv_rev, inv_neg]
    -- the isomorphisms which belong to `c` and to `c * d 1`
    obtain ⟨A₀, hA₀, U₀, hxA₀, hU₀, hm₀, hP₀⟩ := h.exists_isCovered h' hdx he hc (hW (.inl (hcd 0)))
    obtain ⟨A₁, hA₁, U₁, hxA₁, hU₁, hm₁, hP₁⟩ := h.exists_isCovered h' hdx he (c := c * d 1)
      (by rw [norm_mul, hc, hd0, one_mul])
      (hW (.inr (by rw [← mul_assoc, hcd, mul_assoc, hd1.anticommute, mul_neg, mul_assoc])))
    obtain ⟨r₀, hr₀, hUr₀⟩ := hr hm₀
    obtain ⟨r₁, hr₁, hUr₁⟩ := hr hm₁
    obtain ⟨k, b, hb, hb0, hbA, hbS⟩ := (hw.isFlatAt_singularSet hxS).exists_isOpenEmbedding hxS
      (inter_mem (j.open_source.mem_nhds hx) (inter_mem (hA₀.mem_nhds hxA₀) (hA₁.mem_nhds hxA₁)))
    have hb₀ : range b ⊆ j.source ∩ A₀ := fun y hy => ⟨(hbA hy).1, (hbA hy).2.1⟩
    have hb₁ : range b ⊆ j.source ∩ A₁ := fun y hy => ⟨(hbA hy).1, (hbA hy).2.2⟩
    obtain ⟨s₀, σ₀, hσ₀, hs₀, hsc₀, hsτ₀⟩ :=
      exists_signs_polar hU₀ hr₀ hUr₀ hF hF' hj hjw hb hb₀ hbS hw
    obtain ⟨s₁, σ₁, hσ₁, hs₁, hsc₁, hsτ₁⟩ :=
      exists_signs_polar hU₁ hr₁ hUr₁ hF hF' hj hjw hb hb₁ hbS hw
    suffices h : σ₀ = 1 ∨ σ₁ = 1 by
      rcases h with rfl | rfl
      · obtain ⟨g, hg, hgc⟩ := exists_isConjugation_of_polar hU₀ hr₀ hUr₀ hF hF' hj hjw hb hb₀ hbS
          hm₀ hs₀ hsc₀ (by simpa using hsτ₀)
        exact ⟨_, hb.isOpen_range, g, ⟨0, hb0⟩, hg, hgc⟩
      · obtain ⟨g, hg, hgc⟩ := exists_isConjugation_of_polar hU₁ hr₁ hUr₁ hF hF' hj hjw hb hb₁ hbS
          hm₁ hs₁ hsc₁ (by simpa using hsτ₁)
        exact ⟨_, hb.isOpen_range, g, ⟨0, hb0⟩, hg, hgc⟩
    by_contra! h0
    obtain rfl := hσ₀.resolve_left h0.1
    obtain rfl := hσ₁.resolve_left h0.2
    -- otherwise the ratio would come from the orbifold
    classical
    let κ (z : ℂ × EuclideanSpace ℝ (Fin k)) : ℍ[ℝ] :=
      if b (Complex.exp z.1, z.2) ∈ singularSet I X ∪ w then 1 else (s₀ z)⁻¹ * s₁ z
    have hκ := factorsThrough_polar hb (f := κ) fun z => by
      simp only [κ, Complex.exp_periodic z.1]
      split_ifs with h1
      · rfl
      · simp [hsτ₀ z h1, hsτ₁ z h1, inv_neg]
    have hz {y : X} (hy : y ∈ range b) (hyV : y ∉ singularSet I X ∪ w) :
        ∃ z : ℂ × EuclideanSpace ℝ (Fin k), b (Complex.exp z.1, z.2) = y := by
      obtain ⟨z, rfl⟩ := hy
      exact ⟨(Complex.log z.1, z.2), by
        rw [Complex.exp_log fun h => hyV (.inl ((hbS z).2 h))]⟩
    refine h.false_of_continuousAt hw hX (fun y hy q => by
      simpa using (hF.isUnitLift.isUnitFrame ()).2 y hy q) (d := d 1) (norm_ne_zero_iff.1 (by
        simp [hd0])) ?_ (K := Function.extend (fun z => b (Complex.exp z.1, z.2)) κ 1) ?_ ?_
    · rw [hC, hd1.anticommute, neg_mul, mul_inv_cancel_right₀ (norm_ne_zero_iff.1 (by
        simp [hd1.norm_eq_one]))]
    · filter_upwards [hb.isOpen_range.mem_nhds ⟨0, hb0⟩] with y hy hyV
      obtain ⟨z, rfl⟩ := hz hy hyV
      obtain ⟨l, hl⟩ := (hF'.exists_mem_iff (hj _ (hb₀ hy).1) (hjw _ (hb₀ hy).1)).2 hyV
      have h1 : (p l (j (b (Complex.exp z.1, z.2))))⁻¹ * s₀ z ≠ 0 := norm_ne_zero_iff.1 (by
        rcases hs₀ z with h | h <;> simp [h, hr₀, (hF'.isUnitLift.isUnitFrame l).1])
      have h2 : Continuous fun z : ℂ × EuclideanSpace ℝ (Fin k) => b (Complex.exp z.1, z.2) :=
        hb.continuous.comp ((Complex.continuous_exp.comp continuous_fst).prodMk continuous_snd)
      refine continuousAt_polar hb ((((hsc₀ l z hl).inv₀ h1).mul (hsc₁ l z hl)).congr ?_)
      filter_upwards [h2.continuousAt.eventually_mem ((hF.isUnitLift.isOpen ()).mem_nhds hyV)]
        with z' hz'
      have h3 : p l (j (b (Complex.exp z'.1, z'.2))) ≠ 0 :=
        norm_ne_zero_iff.1 (by simp [(hF'.isUnitLift.isUnitFrame l).1])
      rw [hκ.extend_apply]
      simp only [κ, if_neg hz']
      simp [mul_inv_rev, mul_assoc, h3]
    · have h1 : Tendsto proj (𝓝 (lift x : Cover I X)) (𝓝 x) :=
        (continuous_proj.tendsto _).trans (by rw [proj_lift])
      filter_upwards [hP₀, hP₁, h1.eventually_mem (hb.isOpen_range.mem_nhds ⟨0, hb0⟩)]
        with y h2 h3 hy hyV
      obtain ⟨W, hW, hi⟩ := not_forall₂.1 (mt proj_mem_singularSet.2 fun h => hyV (.inl h))
      have hyr : y ∈ regular := hX y ⟨W, hW, not_not.1 hi⟩
      have h4 := InstantonKnot.eq_or_eq_neg_of_forall_conj
        (p := P y ((r₀ (proj y))⁻¹ * r₁ (proj y))) (by simp [hr₀, hr₁]) hd0 fun v => by
          obtain ⟨q, rfl⟩ := (P y).surjective v
          set κ₀ := (r₀ (proj y))⁻¹ * r₁ (proj y)
          have h5 : κ₀ ≠ 0 := norm_ne_zero_iff.1 (by simp [κ₀, hr₀, hr₁])
          have h6 : P y (κ₀ * q * κ₀⁻¹) = P y κ₀ * P y q * (P y κ₀)⁻¹ := by
            rw [eq_mul_inv_iff_mul_eq₀ (by simpa using h5), ← h.map_mul, ← h.map_mul,
              inv_mul_cancel_right₀ h5]
          have h7 : U₀ (proj y) (κ₀ * q * κ₀⁻¹) = U₁ (proj y) q := by
            have h8 : r₀ (proj y) ≠ 0 := norm_ne_zero_iff.1 (by simp [hr₀])
            simp [hUr₀, hUr₁, κ₀, mul_assoc, mul_inv_rev, h8]
          have h8 := h2 hyr (κ₀ * q * κ₀⁻¹)
          have h9 : c ≠ 0 := norm_ne_zero_iff.1 (by simp [hc])
          rw [h7, h3 hyr q, h6] at h8
          refine mul_left_cancel₀ h9 (mul_right_cancel₀ (inv_ne_zero h9) (h8.symm.trans ?_))
          simp [mul_inv_rev, mul_assoc]
      obtain ⟨z, hz⟩ := hz hy hyV
      rw [← hz, hκ.extend_apply]
      rw [← hz] at hyV h4
      simp only [κ, if_neg hyV]
      rcases hs₀ z with h | h <;> rcases hs₁ z with h' | h' <;>
        simpa [h, h', inv_neg, neg_eq_iff_eq_neg, or_comm] using h4
  · classical
    obtain ⟨O₁, e₁, hO₁, hx₁, he₁⟩ := F.exists_isUnitFrame hxS
    obtain ⟨O₂, e₂, hO₂, hx₂, he₂⟩ := F'.exists_isUnitFrame (mt he.mem_singularSet_iff.1 hxS)
    obtain ⟨A, hA, hxA, -, U, hU, hm, -⟩ := he₁.exists_isConjugation hx ⟨e, he⟩ he₂
      (hO₁.mem_nhds hx₁) (hO₂.mem_nhds hx₂) univ
    obtain ⟨r, hr, hUr⟩ := hr hm
    obtain ⟨u, hu⟩ := exists_isSignedNear hU hr hUr hF hF' hj hjw hw ⟨hx, hxA⟩ hxS
    obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1 hu
    let g (y : X) : ℍ[ℝ] := if y ∈ N ∩ ((singularSet I X ∪ w)ᶜ ∩ j.source) then u y else r y
    refine ⟨A ∩ N, hA.inter hNo, g, ⟨hxA, hxN⟩, isConjugation_of_signs hU hr hUr hm
      (fun y hy => hy.2.1) fun y => ?_, fun k y hy => ?_⟩
    · by_cases hy : y ∈ N ∩ ((singularSet I X ∪ w)ᶜ ∩ j.source)
      · simpa only [g, if_pos hy] using (hN y hy.1 hy.2).1
      · exact .inl (if_neg hy)
    · have hyV := (hF'.exists_mem_iff (hj y hy.1.2) (hjw y hy.1.2)).1 ⟨k, hy.2⟩
      refine ContinuousAt.continuousWithinAt (((hN y hy.1.1.2 ⟨hyV, hy.1.2⟩).2 k
        ⟨hy.1.2, hy.2⟩).congr ?_)
      filter_upwards [(hNo.inter ((hF.isUnitLift.isOpen ()).inter j.open_source)).mem_nhds
        ⟨hy.1.1.2, hyV, hy.1.2⟩] with z hz
      simp only [g, if_pos hz]

end FurtherProofs.Orbifold
