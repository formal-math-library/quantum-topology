/-
Connections over an open part of an orbifold which are changed on a compact set lose an integral
charge.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Loss
import Canon.Lemmas.FurtherProofs.Orbifold.Order

/-!
# The loss of charge over open parts of orbifolds

Two connections over an orbifold may differ by a gauge transformation which is given on an open set
only, off a compact set.  If the open set is small, the charges over it differ by a multiple of a
quarter of `ν`, where the orders of the local groups divide `8 / ν`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_int_setIntegral_chargeDensity_sub`: the
  difference of the charges over an open set.
* `FurtherProofs.Orbifold.HasIndexStep.exists_nhdsSet_charge_of_pair`: the charge which is lost
  near finitely many points.
-/

open scoped Topology Quaternion
open Set MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- **Connections which differ by a gauge transformation** on an open set with small components, off
a compact set, have charges on the open set which differ by a multiple of `2 / q`, if `q` is a
multiple of all numbers of sheets. -/
theorem QuaternionBundle.exists_int_setIntegral_chargeDensity_sub {ι : Type*} [Finite ι] {q : ℕ}
    (hq : q ≠ 0) {W : ι → Set (Cover I M)} {s : ι → Finset (Move I M)}
    (hW : ∀ i, IsUniformized (W i) (s i)) (hs : ∀ i, (s i).card ∣ q)
    (hWW : Pairwise fun i j => Disjoint (proj '' W i) (proj '' W j)) {A B : M → FormSpace}
    {u : M → ℍ[ℝ]} {O Z : Set M} (hA : F.IsConnection A) (hB : F.IsConnection B) (hO : IsOpen O)
    (hOW : O ⊆ ⋃ i, proj '' W i) (hZ : IsCompact Z) (hZO : Z ⊆ O)
    (hu : ∀ x ∈ O \ Z, (F.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧ B x = F.gaugeTransform u A x) :
    ∃ k : ℤ, ∫ x in O, (F.chargeDensity A x - F.chargeDensity B x) ∂T.volume =
      2 * Real.pi ^ 2 / q * k := by
  have := Fintype.ofFinite ι
  set g : M → ℝ := fun x => F.chargeDensity A x - F.chargeDensity B x
  have hgc : Continuous g := (continuous_chargeDensity hA).sub (continuous_chargeDensity hB)
  -- the densities agree on the open set off the compact set
  have hg0 {x : M} (hx : x ∈ O \ Z) : g x = 0 := by
    have h1 : B =ᶠ[𝓝 x] F.gaugeTransform u A := by
      filter_upwards [(hO.sdiff hZ.isClosed).mem_nhds hx] with y hy using (hu y hy).2
    have h0 : u x ≠ 0 := norm_ne_zero_iff.1 ((hu x hx).1.2.trans_ne one_ne_zero)
    exact sub_eq_zero.2 ((chargeDensity_congr h1).trans
      (chargeDensity_gaugeTransform (hA.1.isDiffAt x) (hu x hx).1.1 h0)).symm
  have hgi : IntegrableOn g O T.volume :=
    (hgc.continuousOn.integrableOn_compact hZ).of_forall_sdiff_eq_zero hO.measurableSet
      fun x hx => hg0 hx
  have hWo (i : ι) : IsOpen (proj '' W i) := isOpenMap_proj _ (hW i).isOpen
  have h1 (i : ι) : ∃ k : ℤ, ∫ x in proj '' W i ∩ O, g x ∂T.volume =
      2 * Real.pi ^ 2 / q * k := by
    -- the part of the compact set in one of the open sets
    have hZi : Z ∩ proj '' W i = Z \ ⋃ j : {j // j ≠ i}, proj '' W j := by
      ext x
      refine and_congr_right fun hx => ⟨fun h h' => ?_, fun h => ?_⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h'
        exact disjoint_left.1 (hWW j.2) hj h
      · obtain ⟨j, hj⟩ := mem_iUnion.1 (hOW (hZO hx))
        by_contra h'
        exact h (mem_iUnion.2 ⟨⟨j, fun hji => h' (hji ▸ hj)⟩, hj⟩)
    have hZc : IsCompact (Z ∩ proj '' W i) := by
      rw [hZi]
      exact hZ.diff (isOpen_iUnion fun j => hWo j)
    obtain ⟨k, hk⟩ := InstantonKnot.QuaternionBundle.exists_int_setIntegral_chargeDensity_sub
      (u := u ∘ proj) (isConnection_comp_proj_iff.2 hA) (isConnection_comp_proj_iff.2 hB)
      ((hW i).isOpen.inter (hO.preimage continuous_proj))
      ((hW i).isCompact_inter_preimage hZc inter_subset_right)
      (inter_subset_inter_right _ fun y hy => hZO hy.1)
      fun y hy => by
        obtain ⟨⟨h1, h2⟩, h3⟩ := hu (proj y) ⟨hy.1.2, fun h => hy.2 ⟨hy.1.1, h, y, hy.1.1, rfl⟩⟩
        exact ⟨⟨MetricBundle.isSmoothAt_proj.1 h1, h2⟩,
          h3.trans (gaugeTransform_proj h1.isDiffAt A)⟩
    have h1 : ∫ y in W i, O.indicator g (proj y) ∂T.cover.volume = 2 * Real.pi ^ 2 * k := by
      rw [← hk, ← setIntegral_indicator (hO.preimage continuous_proj).measurableSet]
      refine integral_congr_ae (ae_of_all _ fun y => (indicator_comp_right _).symm.trans ?_)
      exact congrArg (fun f => indicator (proj ⁻¹' O) f y) (funext fun y => congrArg₂ (· - ·)
        (chargeDensity_proj (hA.1.isDiffAt _)).symm (chargeDensity_proj (hB.1.isDiffAt _)).symm)
    rw [T.setIntegral_comp_proj (hW i) (hgc.stronglyMeasurable.indicator
      hO.measurableSet).aestronglyMeasurable, smul_eq_mul,
        setIntegral_indicator hO.measurableSet] at h1
    obtain ⟨l, rfl⟩ := hs i
    have h2 : ((s i).card : ℝ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hq
    have h3 : (l : ℝ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul hq
    refine ⟨l * k, mul_left_cancel₀ h2 (h1.trans ?_)⟩
    push_cast
    field_simp
  choose k hk using h1
  refine ⟨∑ i, k i, ?_⟩
  rw [← inter_eq_right.2 hOW, iUnion_inter, integral_iUnion_fintype
    (fun i => ((hWo i).inter hO).measurableSet) (fun i j hij => (hWW hij).mono inter_subset_left
      inter_subset_left) fun i => hgi.mono_set inter_subset_right]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hk i

/-- **The charge which is lost on small sets** is a multiple of a quarter of `ν`, for connections
which differ by a gauge transformation there only. -/
theorem HasIndexStep.exists_nhdsSet_charge_of_pair {ν : ℕ} (hM : HasIndexStep ν I M)
    (F : QuaternionBundle T) {S : Set M} (hS : S.Finite) :
    ∃ N ∈ 𝓝ˢ S, ∀ {A A' : M → FormSpace} {v : M → ℍ[ℝ]} {O Z : Set M}, F.IsConnection A →
      F.IsConnection A' → IsOpen O → O ⊆ N → IsCompact Z → Z ⊆ O →
      (∀ x ∈ O \ Z, (F.IsSmoothAt v x ∧ ‖v x‖ = 1) ∧ A' x = F.gaugeTransform v A x) →
        ∃ m : ℤ, (ν : ℤ) ∣ m ∧ ∫ x in O, (F.chargeDensity A x - F.chargeDensity A' x) ∂T.volume =
          Real.pi ^ 2 / 4 * m := by
  obtain ⟨V, hV, hVd⟩ := hS.t2_separation
  have := hS.to_subtype
  have h1 (x : S) : ∃ W s, (lift (x : M) : Cover I M) ∈ W ∧ W ⊆ proj ⁻¹' V x ∧
      IsUniformized W s ∧ ν * s.card ∣ 8 :=
    hM.exists_isUniformized (continuous_proj.continuousAt.preimage_mem_nhds (by
      rw [proj_lift]
      exact (hV x).2.mem_nhds (hV x).1))
  choose W s hxW hWV hW hs using h1
  refine ⟨⋃ x, proj '' W x, mem_nhdsSet_iff_forall.2 fun x hx => Filter.mem_of_superset
    ((isOpenMap_proj _ (hW ⟨x, hx⟩).isOpen).mem_nhds ⟨_, hxW ⟨x, hx⟩, proj_lift x⟩)
      (subset_iUnion (fun x : S => proj '' W x) ⟨x, hx⟩),
    fun {A A' v O Z} hA hA' hO hON hZ hZO hv => ?_⟩
  obtain ⟨q, hq⟩ := hM.dvd
  have hν : ν ≠ 0 := by
    rintro rfl
    omega
  obtain ⟨k, hk⟩ := QuaternionBundle.exists_int_setIntegral_chargeDensity_sub (q := q)
    (by rintro rfl; omega) hW (fun x => Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hν)
      ((hs x).trans (dvd_of_eq hq)))
    (fun x y hxy => (hVd x.2 y.2 (Subtype.coe_injective.ne hxy)).mono (image_subset_iff.2 (hWV x))
      (image_subset_iff.2 (hWV y))) hA hA' hO hON hZ hZO hv
  refine ⟨ν * k, dvd_mul_right _ _, hk.trans ?_⟩
  push_cast
  have h1 : (ν : ℝ) * q = 8 := by exact_mod_cast hq.symm
  have h2 : (q : ℝ) ≠ 0 := by
    rintro h
    norm_num [h] at h1
  rw [div_mul_eq_mul_div, div_eq_iff h2]
  linear_combination (-(Real.pi ^ 2 * k / 4)) * h1

end FurtherProofs.Orbifold
