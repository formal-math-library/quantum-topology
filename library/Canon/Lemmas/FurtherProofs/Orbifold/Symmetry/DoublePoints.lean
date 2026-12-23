/-
Products of automorphisms near points whose local groups have order two.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FixedFibre
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentityLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Inner
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.OfFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerOver
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Involution

/-!
# Products of automorphisms near points of order two

Let the local group at a point of an orbifold have order at most two.  On the manifold over it an
automorphism of a bundle of quaternion algebras is near the point the conjugation with a section.
Under the involution this section keeps its values or changes its sign.  In the first case the
automorphism is a gauge transformation near the point.  So the product of two automorphisms is one
if neither of them is.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_mul_mem_innerOver`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}

/-- A section on the manifold near a point which takes equal values at the regular points over one
point is given there by a section over the orbifold. -/
private theorem exists_isSmoothAt_of_eq {W : Set (Cover I X)} (hW : IsOpen W)
    {w : Cover I X → ℍ[ℝ]} (hw : ∀ u ∈ W, F.cover.IsSmoothAt w u)
    (h : ∀ u ∈ W, u ∈ regular → ∀ u' ∈ W, proj u' = proj u → w u' = w u) :
    ∃ f : X → ℍ[ℝ], ∀ u ∈ W, F.IsSmoothAt f (proj u) ∧ (u ∈ regular → f (proj u) = w u) := by
  classical
  let s (x : X) : ℍ[ℝ] := if hx : ∃ u ∈ W, proj u = x then w hx.choose else 0
  have hs {u : Cover I X} (hu : u ∈ W) (hr : u ∈ regular) : s (proj u) = w u := by
    have hx : ∃ v ∈ W, proj v = proj u := ⟨u, hu, rfl⟩
    exact (dif_pos hx).trans (h u hu hr _ hx.choose_spec.1 hx.choose_spec.2)
  have hD : (proj ⁻¹' {x : X | (lift x : Cover I X) ∈ regular} : Set (Cover I X)) = regular :=
    Set.ext fun u => lift_mem_regular_iff
  obtain ⟨f, hf⟩ := MetricBundle.exists_isSmoothAt_of_dense (F := F.toMetricBundle)
    (D := {x : X | (lift x : Cover I X) ∈ regular}) (hD.symm ▸ dense_regular)
    (isOpenMap_proj W hW) (s := s) (by
      rintro _ ⟨u, hu, rfl⟩
      set y := lift (I := I) (proj u)
      set m := base u
      set k := T.cover.index y
      have hk : y ∈ T.cover.source k := T.cover.mem_source_index y
      have hm : y ∈ (move m).source := lift_mem_source u
      have hmy : move m y = u := move_base u
      refine ⟨fun z => (F.cover.turn k z).symm
        (F.cover.turn (T.carry m k) (move m z) (w (move m z))), ?_, ?_⟩
      · have h1 := (InstantonKnot.MetricBundle.isSmoothAt_iff
          (hmy ▸ T.mem_source_carry hm hk)).1 (hw u hu)
        exact (ContMDiffAt.comp_of_eq h1 ((contMDiffOn_move m).contMDiffAt
          ((move m).open_source.mem_nhds hm)) hmy).congr_of_eventuallyEq
            (.of_forall fun z => (F.cover.turn k z).apply_symm_apply _)
      · filter_upwards [(move m).open_source.mem_nhds hm, (T.cover.isOpen_source k).mem_nhds hk,
          ((move m).continuousAt hm).preimage_mem_nhds (hmy.symm ▸ hW.mem_nhds hu)]
          with z hz hzk hzW hzr
        have hzr : z ∈ regular := lift_mem_regular_iff.1 hzr
        rw [F.turn_carry ⟨hz, .inl hzr⟩ hzk, LinearIsometryEquiv.symm_apply_apply,
          ← proj_move m hz, hs hzW ((move_mem_regular_iff m hz).2 hzr)])
  exact ⟨f, fun u hu => ⟨(hf _ ⟨u, hu, rfl⟩).1, fun hr =>
    ((hf _ ⟨u, hu, rfl⟩).2 (lift_mem_regular_iff.2 hr)).trans (hs hu hr)⟩⟩

omit [I.Boundaryless] in
/-- A section of length one which changes under a move by signs changes by one sign near a point
that the move keeps. -/
private theorem eventually_eq_or_eventually_eq_neg {m : Move I X} {y : Cover I X}
    (hm : y ∈ (move m).source) (hy : move m y = y) {w : Cover I X → ℍ[ℝ]}
    (hw : F.cover.IsSmoothAt w y) (h0 : w y ≠ 0)
    (h : ∀ᶠ u in 𝓝 y, u ∈ regular → w (move m u) = w u ∨ w (move m u) = -w u) :
    (∀ᶠ u in 𝓝 y, u ∈ regular → w (move m u) = w u) ∨
      ∀ᶠ u in 𝓝 y, u ∈ regular → w (move m u) = -w u := by
  set k := T.cover.index y
  -- the values in a gauge
  let a (u : Cover I X) : ℍ[ℝ] := F.fibreMove m y u (F.cover.read k w u)
  have ha : ContinuousAt a y :=
    (F.eventually_contMDiffAt_fibreMove hm hy).self_of_nhds.continuousAt.clm_apply hw.continuousAt
  let b (u : Cover I X) : ℍ[ℝ] := F.cover.read k w (move m u)
  have hb : ContinuousAt b y := ContinuousAt.comp_of_eq (g := F.cover.read k w) hw.continuousAt
    ((move m).continuousAt hm) hy
  have hb0 : b y ≠ 0 := by
    show F.cover.turn k (move m y) (w (move m y)) ≠ 0
    rwa [hy, Ne, LinearIsometryEquiv.map_eq_zero_iff]
  have hab : ∀ᶠ u in 𝓝 y, u ∈ regular → ∀ v, F.cover.turn k (move m u) v =
      F.fibreMove m y u (F.cover.turn k u v) := F.eventually_turn_move hm
  by_cases h1 : ∃ᶠ u in 𝓝 y, u ∈ regular ∧ w (move m u) = w u
  · refine .inl ?_
    have h2 : b y = a y := tendsto_nhds_unique_of_frequently_eq hb ha <| by
      refine (h1.and_eventually hab).mono fun u hu => ?_
      show F.cover.turn k (move m u) (w (move m u)) = _
      rw [hu.1.2, hu.2 hu.1.1]
      rfl
    have h3 : ¬∃ᶠ u in 𝓝 y, u ∈ regular ∧ w (move m u) = -w u := fun h3 => by
      have h4 : b y = -a y := tendsto_nhds_unique_of_frequently_eq hb ha.neg <| by
        refine (h3.and_eventually hab).mono fun u hu => ?_
        show F.cover.turn k (move m u) (w (move m u)) = _
        rw [hu.1.2, map_neg, hu.2 hu.1.1]
        rfl
      have : IsAddTorsionFree ℍ[ℝ] := .of_isTorsionFree ℝ ℍ[ℝ]
      exact hb0 (self_eq_neg.1 (h4.trans (congrArg _ h2.symm)))
    filter_upwards [h, not_frequently.1 h3] with u hu hu' hr
    exact (hu hr).resolve_right fun h => hu' ⟨hr, h⟩
  · refine .inr ?_
    filter_upwards [h, not_frequently.1 h1] with u hu hu' hr
    exact (hu hr).resolve_left fun h => hu' ⟨hr, h⟩

namespace QuaternionBundle

variable {U V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : X}

/-- On the manifold an automorphism is near each point the conjugation with a section. -/
private theorem exists_conj_cover (hU : U ∈ F.automorphisms) (y : Cover I X) :
    ∃ w : Cover I X → ℍ[ℝ], (∀ u, ‖w u‖ = 1) ∧ ∀ᶠ u in 𝓝 y, F.cover.IsSmoothAt w u ∧
      (u ∈ regular → ∀ q, U (proj u) q = w u * q * (w u)⁻¹) := by
  obtain ⟨b, hb⟩ := hU
  obtain ⟨Φ, hΦmul, hΦ, hΦU⟩ := exists_isCovered_onCover (F := F) (F' := F) (hO := isOpen_univ)
    hb.map_mul fun z _ => by
      obtain ⟨s, hs, W, h⟩ := hb.exists_isCoveredLift z
      rw [OpenPartialHomeomorph.ofSet_univ_eq_refl]
      exact ⟨_, W, h⟩
  obtain ⟨w, hw, hwΦ⟩ := F.onCover.exists_isSmoothAt_conj hΦmul hΦ (mem_univ y)
  exact ⟨w, hw, hwΦ.mono fun u hu => ⟨hu.1, fun hr q => by rw [← hΦU u hr (mem_univ _), hu.2]⟩⟩

/-- If this section takes equal values at the regular points over one point, then the automorphism
is inner near the point. -/
private theorem exists_mem_innerOver_of_eq (hU : U ∈ F.automorphisms) {W : Set (Cover I X)}
    (hW : IsOpen W) (hx : lift x ∈ W) {w : Cover I X → ℍ[ℝ]} (hw : ∀ u, ‖w u‖ = 1)
    (hwU : ∀ u ∈ W, F.cover.IsSmoothAt w u ∧
      (u ∈ regular → ∀ q, U (proj u) q = w u * q * (w u)⁻¹))
    (h : ∀ u ∈ W, u ∈ regular → ∀ u' ∈ W, proj u' = proj u → w u' = w u) :
    ∃ O ∈ 𝓝 x, U ∈ F.innerOver O := by
  obtain ⟨f, hf⟩ := exists_isSmoothAt_of_eq hW (fun u hu => (hwU u hu).1) h
  refine ⟨_, (isOpenMap_proj W hW).mem_nhds ⟨_, hx, proj_lift x⟩, hU, f, fun z hz => ?_⟩
  have hfz : F.IsSmoothAt f z := by
    obtain ⟨u, hu, rfl⟩ := hz
    exact (hf u hu).1
  obtain ⟨b, hb⟩ := hU
  obtain ⟨s, hs, R, hR⟩ := hb.exists_isCoveredLift z
  have hzs : lift z ∈ s := hR.lift_mem_source
  set k := T.cover.index (lift z)
  have hk : lift z ∈ T.cover.source k := T.cover.mem_source_index _
  -- the conjugation at regular points
  have h1 : ∀ᶠ u in 𝓝 (lift z : Cover I X), u ∈ regular → ‖f (proj u)‖ = 1 ∧
      ∀ q, U (proj u) q = f (proj u) * q * (f (proj u))⁻¹ := by
    filter_upwards [continuous_proj.continuousAt.preimage_mem_nhds (by
      rw [proj_lift]
      exact (isOpenMap_proj W hW).mem_nhds hz)] with u ⟨v, hv, hvu⟩ hr
    have hvr : v ∈ regular := lift_mem_regular_iff.1 (hvu ▸ lift_mem_regular_iff.2 hr)
    rw [← hvu, (hf v hv).2 hvr]
    exact ⟨hw v, (hwU v hv).2 hvr⟩
  have h2 : ∃ᶠ u in 𝓝 (lift z : Cover I X), u ∈ regular :=
    mem_closure_iff_frequently.1 (dense_regular _)
  have hn : ‖f z‖ = 1 := by
    have h3 : ‖f (proj (lift z : Cover I X))‖ = 1 := tendsto_nhds_unique_of_frequently_eq
      (InstantonKnot.MetricBundle.IsSmoothAt.continuousAt_norm (f := f ∘ proj) hfz)
      tendsto_const_nhds (h2.mp (h1.mono fun u hu hr => (hu hr).1))
    rwa [proj_lift] at h3
  refine ⟨hfz, hn, fun q => (F.cover.turn k (lift z)).injective ?_⟩
  set r := F.cover.read k (f ∘ proj)
  have hr : ContinuousAt r (lift z) := ContMDiffAt.continuousAt hfz
  have hrz : r (lift z) ≠ 0 := norm_ne_zero_iff.1 (by
    show ‖F.cover.turn k (lift z) (f (proj (lift z)))‖ ≠ 0
    rw [LinearIsometryEquiv.norm_map, proj_lift, hn]
    exact one_ne_zero)
  have h3 (u : Cover I X) (q : ℍ[ℝ]) : F.cover.turn k u (f (proj u) * q * (f (proj u))⁻¹) =
      r u * F.cover.turn k u q * (r u)⁻¹ := by
    rw [F.turn_mul, F.turn_mul]
    exact congrArg _ (F.onCover.turn_inv k u _)
  have h4 := tendsto_nhds_unique_of_frequently_eq
    (g := fun u => r u * F.cover.turn k (lift z) q * (r u)⁻¹)
    ((hR.isCovered k k _ hzs hk hk).continuousAt.clm_apply
      (continuousAt_const (y := F.cover.turn k (lift z) q))).tendsto
    ((hr.mul continuousAt_const).mul (hr.inv₀ hrz)).tendsto (h2.mp (by
      filter_upwards [h1, hs.mem_nhds hzs] with u hu hus hur
      show F.cover.turn k u (R u ((F.cover.turn k u).symm _)) = _
      rw [hR.apply_eq hus (.inr hur), (hu hur).2, h3, LinearIsometryEquiv.apply_symm_apply]))
  have h5 : R (lift z) = U z := by rw [hR.apply_eq hzs (mem_insert _ _), proj_lift]
  have h6 : F.cover.turn k (lift z) (R (lift z) ((F.cover.turn k (lift z)).symm
      (F.cover.turn k (lift z) q))) =
        r (lift z) * F.cover.turn k (lift z) q * (r (lift z))⁻¹ := h4
  rw [LinearIsometryEquiv.symm_apply_apply, h5, ← h3, proj_lift] at h6
  exact h6

/-- **The product of two automorphisms** is inner near a point with a local group of order at most
two, if neither of them is. -/
theorem exists_mul_mem_innerOver (h : IsLocallyDouble I X) (hU : U ∈ F.automorphisms)
    (hV : V ∈ F.automorphisms) (hUx : ¬∃ O ∈ 𝓝 x, U ∈ F.innerOver O)
    (hVx : ¬∃ O ∈ 𝓝 x, V ∈ F.innerOver O) : ∃ O ∈ 𝓝 x, U * V ∈ F.innerOver O := by
  set y : Cover I X := lift x
  obtain ⟨W, s, e, m, hy, -, hW, hs, he, hmm, hm⟩ := (h.isDoubleAt y).exists_involution univ_mem
  have hWs : W ⊆ (move m).source := hW.subset_source ((hs m).2 (.inr rfl))
  -- the points of `W` over one point
  have h1 {u v : Cover I X} (hu : u ∈ W) (hv : v ∈ W) (huv : proj v = proj u) :
      v = u ∨ v = move m u := by
    obtain ⟨k, hk, hkv⟩ := hW.surjOn hu (a := v) ⟨hv, huv⟩
    obtain rfl | rfl := (hs k).1 hk
    · exact .inl (hkv.symm.trans (he u hu))
    · exact .inr hkv.symm
  -- automorphisms whose sections do not change under the involution
  have h2 {R : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hR : R ∈ F.automorphisms) {w : Cover I X → ℍ[ℝ]}
      (hw : ∀ u, ‖w u‖ = 1) (hwR : ∀ᶠ u in 𝓝 y, F.cover.IsSmoothAt w u ∧
        (u ∈ regular → ∀ q, R (proj u) q = w u * q * (w u)⁻¹))
      (hwm : ∀ᶠ u in 𝓝 y, u ∈ regular → w (move m u) = w u) : ∃ O ∈ 𝓝 x, R ∈ F.innerOver O := by
    obtain ⟨N, hN, hNo, hyN⟩ := eventually_nhds_iff.1
      (hwR.and (hwm.and (hW.isOpen.mem_nhds hy)))
    refine exists_mem_innerOver_of_eq hR hNo hyN hw (fun u hu => (hN u hu).1)
      fun u hu hr v hv huv => ?_
    obtain rfl | rfl := h1 (hN u hu).2.2 (hN v hv).2.2 huv
    · rfl
    · exact (hN u hu).2.1 hr
  -- the sections of automorphisms which are not inner change their signs
  have h3 {R : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hR : R ∈ F.automorphisms)
      (hRx : ¬∃ O ∈ 𝓝 x, R ∈ F.innerOver O) : ∃ w : Cover I X → ℍ[ℝ], (∀ u, ‖w u‖ = 1) ∧
        (∀ᶠ u in 𝓝 y, F.cover.IsSmoothAt w u ∧
          (u ∈ regular → ∀ q, R (proj u) q = w u * q * (w u)⁻¹)) ∧
        ∀ᶠ u in 𝓝 y, u ∈ regular → w (move m u) = -w u := by
    obtain ⟨w, hw, hwR⟩ := exists_conj_cover hR y
    refine ⟨w, hw, hwR, ?_⟩
    obtain rfl | hmy := hm
    · refine (hRx (h2 hR hw hwR ?_)).elim
      filter_upwards [hW.isOpen.mem_nhds hy] with u hu _ using congrArg w (he u hu)
    refine (eventually_eq_or_eventually_eq_neg (hWs hy) hmy hwR.self_of_nhds.1
      (norm_ne_zero_iff.1 (by simp [hw])) ?_).resolve_left fun h4 => hRx (h2 hR hw hwR h4)
    have h4 : Tendsto (move m) (𝓝 y) (𝓝 y) := tendsto_move (hWs hy) hmy
    filter_upwards [hwR, h4.eventually hwR, hW.isOpen.mem_nhds hy] with u hu hmu huW hr
    refine PropertyP.eq_or_eq_neg_of_forall_conj (hw _) (hw _) fun q => ?_
    rw [← hu.2 hr, ← hmu.2 ((move_mem_regular_iff m (hWs huW)).2 hr), proj_move m (hWs huW)]
  obtain ⟨a, ha, haU, ham⟩ := h3 hU hUx
  obtain ⟨b, hb, hbV, hbm⟩ := h3 hV hVx
  refine h2 (mul_mem hU hV) (w := fun u => a u * b u) (fun u => by simp [ha, hb]) ?_ ?_
  · filter_upwards [haU, hbV] with u hu hv
    refine ⟨InstantonKnot.QuaternionBundle.isSmoothAt_mul (Q := F.onCover) hu.1 hv.1,
      fun hr q => ?_⟩
    show U (proj u) (V (proj u) q) = _
    rw [hu.2 hr, hv.2 hr, mul_inv_rev]
    simp only [mul_assoc]
  · filter_upwards [ham, hbm] with u hu hv hr
    rw [hu hr, hv hr, neg_mul_neg]

end QuaternionBundle

end FurtherProofs.Orbifold
