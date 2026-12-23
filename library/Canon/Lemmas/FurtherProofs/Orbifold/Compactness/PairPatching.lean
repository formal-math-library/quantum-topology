/-
Bundles over an orbifold which are glued from two parts of one bundle, with connections whose energy
does not concentrate.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Calm
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.PointPatch

/-!
# Patching pairs of connections over orbifolds

A bundle is glued from the parts of a bundle `F` over two open sets by a section of unit quaternions
over the intersection.  A connection of it is a pair of connections over the two sets.  Consider a
family of such bundles and pairs of connections along an ultrafilter.  If the energy does not
concentrate, then the bundles are isomorphic to each other.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_gauge_of_pair`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M]

/-- Transforms by two sections and by their product. -/
private theorem gaugeTransform_eq {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
    {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u v w : M → ℍ[ℝ]} {x : M} (hu : F.IsDiffAt u x)
    (hv : F.IsDiffAt v x) (h0 : u x ≠ 0) (h : u * v =ᶠ[𝓝 x] w) (hB : B x = F.gaugeTransform u A x) :
    F.gaugeTransform v B x = F.gaugeTransform w A x := by
  have h1 := gaugeTransform_mul_apply hu hv h0 A
  ext i : 1
  rw [gaugeTransform_apply, hB, ← gaugeTransform_apply, ← h1, gaugeTransform_apply,
    gaugeTransform_apply, MetricBundle.deriv_congr_of_eventuallyEq h, h.eq_of_nhds]

/-- The average of the changes of gauge from `v k` to `u k`. -/
private def average {ν : Type*} [Fintype ν] (w : ν → M → ℝ) (u v : ν → M → ℍ[ℝ]) (x : M) : ℍ[ℝ] :=
  ‖∑ k, w k x • (u k x * (v k x)⁻¹)‖⁻¹ • ∑ k, w k x • (u k x * (v k x)⁻¹)

/-- Changes of gauge with nearly the same transition functions are close to each other. -/
private theorem isSmoothAt_average {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
    {ν : Type*} [Fintype ν] {w : ν → M → ℝ} {u v : ν → M → ℍ[ℝ]} {x : M}
    (hw : ∀ k, IsSmoothFunction I (w k)) (hw0 : ∀ k, 0 ≤ w k x)
    (hw1 : ∀ᶠ y in 𝓝 x, ∑ k, w k y = 1) (hu : ∀ k, x ∈ tsupport (w k) →
      (F.IsSmoothAt (u k) x ∧ ‖u k x‖ = 1) ∧ F.IsSmoothAt (v k) x ∧ ‖v k x‖ = 1)
    (huv : ∀ k m, x ∈ tsupport (w k) ∩ tsupport (w m) →
      ‖(v k x)⁻¹ * v m x - (u k x)⁻¹ * u m x‖ ≤ 1 / 2) :
    F.IsSmoothAt (average w u v) x ∧ ‖average w u v x‖ = 1 := by
  have h0 {z : ℍ[ℝ]} (hz : ‖z‖ = 1) : z ≠ 0 := norm_ne_zero_iff.1 (by simp [hz])
  obtain ⟨h1, h2, -⟩ := norm_defect_average_le (F := F) (A := 0) (B := 0)
    (f := fun k y => u k y * (v k y)⁻¹) le_rfl (fun i => rfl) (fun i => rfl) hw hw0 hw1
    (fun k hk => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hu k hk
      exact ⟨isSmoothAt_mul h1 (isSmoothAt_inv h3 (h0 h4)), by simp [h2, h4]⟩)
    fun k m hk hm => by
      have h1 := (hu k hk).1.2
      have h2 := (hu m hm).2.2
      have h3 : (v k x)⁻¹ * v m x - (u k x)⁻¹ * u m x =
          (u k x)⁻¹ * (u k x * (v k x)⁻¹ - u m x * (v m x)⁻¹) * v m x := by
        rw [mul_sub, inv_mul_cancel_left₀ (h0 h1), sub_mul, ← mul_assoc (u k x)⁻¹,
          inv_mul_cancel_right₀ (h0 h2)]
      have h4 := huv k m ⟨hk, hm⟩
      rwa [h3, norm_mul, norm_mul, norm_inv, h1, h2, inv_one, one_mul, mul_one] at h4
  exact ⟨(isSmoothAt_inv_norm_smul h1 h2).2, by simp [average, norm_smul, h2]⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} (F : QuaternionBundle T) {κ : Type*} (l : Filter κ) (O O' : Set M)
  (A A' : κ → M → FormSpace) (v : κ → M → ℍ[ℝ])

/-- Families of gauges for pairs of connections over a small set. -/
private structure IsPairPatch (u u' : κ → M → ℍ[ℝ]) (U : Set M) : Prop where
  isOpen : IsOpen U
  subset : U ⊆ O ∨ U ⊆ O'
  isTame : ∀ y ∈ U ∩ O, F.IsTame l A u y
  isTame' : ∀ y ∈ U ∩ O', F.IsTame l A' u' y
  isSmoothAt : ∀ᶠ n in l, ∀ y ∈ U ∩ O, F.IsSmoothAt (u n) y ∧ ‖u n y‖ = 1
  isSmoothAt' : ∀ᶠ n in l, ∀ y ∈ U ∩ O', F.IsSmoothAt (u' n) y ∧ ‖u' n y‖ = 1
  apply_eq : ∀ᶠ n in l, ∀ y ∈ U ∩ (O ∩ O'), u n y = v n y * u' n y

variable {F l O O' A A' v}

private theorem IsPairPatch.symm {u u' : κ → M → ℍ[ℝ]} {U : Set M}
    (hv : ∀ᶠ n in l, ∀ x ∈ O ∩ O', ‖v n x‖ = 1)
    (h : F.IsPairPatch l O' O A' A (fun n => (v n)⁻¹) u' u U) :
    F.IsPairPatch l O O' A A' v u u' U := by
  refine ⟨h.isOpen, h.subset.symm, h.isTame', h.isTame, h.isSmoothAt', h.isSmoothAt, ?_⟩
  filter_upwards [hv, h.apply_eq] with n hn h1 y hy
  have h2 : v n y ≠ 0 := norm_ne_zero_iff.1 (by simp [hn y hy.2])
  rw [h1 y ⟨hy.1, hy.2.symm⟩, Pi.inv_apply, mul_inv_cancel_left₀ h2]

variable [I.Boundaryless] [T2Space M]

/-- **Small patches** at points where the energy of `A n` does not concentrate. -/
private theorem exists_isPairPatch {l : Ultrafilter κ} (hO : IsOpen O) (hO' : IsOpen O')
    (hA : ∀ n, F.IsConnection (A n))
    (hv : ∀ᶠ n in l, ∀ x ∈ O ∩ O', (F.IsSmoothAt (v n) x ∧ ‖v n x‖ = 1) ∧
      A' n x = F.gaugeTransform (v n) (A n) x) {x : M} (hx : x ∈ O) (hE : F.IsCalmAt l A x)
    (hF : ∃ Λ : ℝ≥0, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ i,
      eLpNorm (F.selfDualCurvature (A n) i) (5 / 2) (T.volume.restrict V) ≤ Λ) {N : Set M}
    (hN : N ∈ 𝓝 x) :
    ∃ (u u' : κ → M → ℍ[ℝ]) (U : Set M), x ∈ U ∧ U ⊆ N ∧ F.IsPairPatch l O O' A A' v u u' U := by
  obtain ⟨U, hxU, hUN, hU⟩ := exists_isPatch_of_eLpNorm hA hE hF (inter_mem hN (hO.mem_nhds hx))
  obtain ⟨u, hu⟩ := hU 1 one_pos
  have h0 {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : q ≠ 0 := norm_ne_zero_iff.1 (by simp [hq])
  have hv' : ∀ᶠ n in (l : Filter κ), ∀ y ∈ U ∩ O', (F.IsSmoothAt ((v n)⁻¹ * u n) y ∧
      ‖((v n)⁻¹ * u n) y‖ = 1) ∧ v n y * ((v n)⁻¹ * u n) y = u n y ∧
        F.gaugeTransform ((v n)⁻¹ * u n) (A' n) y = F.gaugeTransform (u n) (A n) y := by
    filter_upwards [hv, hu.eventually_isSmoothAt] with n hn h1 y hy
    obtain ⟨⟨h2, h3⟩, h4⟩ := hn y ⟨(hUN hy.1).2, hy.2⟩
    obtain ⟨h5, h6⟩ := h1 y hy.1
    have h7 : F.IsSmoothAt ((v n)⁻¹ * u n) y := isSmoothAt_mul (isSmoothAt_inv h2 (h0 h3)) h5
    refine ⟨⟨h7, by simp [h3, h6]⟩, mul_inv_cancel_left₀ (h0 h3) _,
      gaugeTransform_eq h2.isDiffAt h7.isDiffAt (h0 h3) ?_ h4⟩
    filter_upwards [(hO.inter hO').mem_nhds ⟨(hUN hy.1).2, hy.2⟩] with z hz
      using mul_inv_cancel_left₀ (h0 (hn z hz).1.2) _
  refine ⟨u, fun n => (v n)⁻¹ * u n, U, hxU, fun y hy => (hUN hy).1, hu.isOpen,
    .inl fun y hy => (hUN hy).2, fun y hy => hu.isTame y hy.1, fun y hy => ?_,
    hu.eventually_isSmoothAt.mono fun n hn y hy => hn y hy.1,
    hv'.mono fun n hn y hy => (hn y hy).1, hv'.mono fun n hn y hy => (hn y ⟨hy.1, hy.2.2⟩).2.1.symm⟩
  obtain ⟨V, hV, K, hK, hn⟩ := hu.isTame y hy.1
  have h1 : IsOpen (interior V ∩ (U ∩ O')) := isOpen_interior.inter (hu.isOpen.inter hO')
  refine ⟨_, h1.mem_nhds ⟨mem_interior_iff_mem_nhds.2 hV, hy⟩, K, hK, ?_⟩
  filter_upwards [hn, hv'] with n hn hv'
  refine ⟨fun z hz => (hv' z hz.2).1, ?_⟩
  rw [eLpNorm_congr_ae (ae_restrict_of_forall_mem h1.measurableSet fun z hz => (hv' z hz.2).2.2)]
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono
    (inter_subset_left.trans interior_subset) le_rfl)).trans hn.2

/-- **Families of pairs of connections without concentration**: the bundles which are glued from `F`
over `O` and `F` over `O'` by the sections `v n` are isomorphic to each other.  Unit sections over
the relatively compact set `Y` are supposed to extend. -/
theorem exists_gauge_of_pair {l : Ultrafilter κ} {O O' Y : Set M} (hO : IsOpen O) (hO' : IsOpen O')
    (hOO' : O ∪ O' = univ) (hY : IsOpen Y) (hYc : IsCompact (closure Y)) (hO'Y : O' ⊆ Y)
    (hext : ∀ g : M → ℍ[ℝ], (∀ x ∈ O ∩ Y, F.IsSmoothAt g x ∧ ‖g x‖ = 1) →
      ∃ g' : M → ℍ[ℝ], (∀ x ∈ O, F.IsSmoothAt g' x ∧ ‖g' x‖ = 1) ∧ ∀ x ∈ O ∩ O', g' x = g x)
    {A A' : κ → M → FormSpace} {v : κ → M → ℍ[ℝ]} (hA : ∀ n, F.IsConnection (A n))
    (hA' : ∀ n, F.IsConnection (A' n))
    (hv : ∀ᶠ n in l, ∀ x ∈ O ∩ O', (F.IsSmoothAt (v n) x ∧ ‖v n x‖ = 1) ∧
      A' n x = F.gaugeTransform (v n) (A n) x)
    (hE : ∀ x ∈ O ∩ closure Y, F.IsCalmAt l A x) (hE' : ∀ x ∈ O', F.IsCalmAt l A' x)
    (hF : ∀ x ∈ O ∩ closure Y, ∃ Λ : ℝ≥0, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ i,
      eLpNorm (F.selfDualCurvature (A n) i) (5 / 2) (T.volume.restrict V) ≤ Λ)
    (hF' : ∀ x ∈ O', ∃ Λ : ℝ≥0, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ i,
      eLpNorm (F.selfDualCurvature (A' n) i) (5 / 2) (T.volume.restrict V) ≤ Λ) :
    ∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, ∃ g g' : M → ℍ[ℝ], (∀ x ∈ O, F.IsSmoothAt g x ∧ ‖g x‖ = 1) ∧
      (∀ x ∈ O', F.IsSmoothAt g' x ∧ ‖g' x‖ = 1) ∧ ∀ x ∈ O ∩ O', g x * v n x = v m x * g' x := by
  have : LocallyCompactSpace M := OrbifoldSpace.locallyCompactSpace_quotient I M
  have h0 {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : q ≠ 0 := norm_ne_zero_iff.1 (by simp [hq])
  choose K hK hxK using fun x : M => exists_compact_mem_nhds x
  have hv' : ∀ᶠ n in (l : Filter κ), ∀ x ∈ O' ∩ O, (F.IsSmoothAt (v n)⁻¹ x ∧ ‖(v n)⁻¹ x‖ = 1) ∧
      A n x = F.gaugeTransform (v n)⁻¹ (A' n) x := by
    filter_upwards [hv] with n hn x hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn x hx.symm
    have h4 : F.IsSmoothAt (v n)⁻¹ x := isSmoothAt_inv h1 (h0 h2)
    refine ⟨⟨h4, by simp [h2]⟩, .symm ?_⟩
    rw [gaugeTransform_eq (w := 1) h1.isDiffAt h4.isDiffAt (h0 h2) _ h3, gaugeTransform_one]
    filter_upwards [(hO.inter hO').mem_nhds hx.symm] with y hy
      using mul_inv_cancel₀ (h0 (hn y hy).1.2)
  have hpatch (x : closure Y) : ∃ (u u' : κ → M → ℍ[ℝ]) (U : Set M), x.1 ∈ U ∧ U ⊆ K x ∧
      F.IsPairPatch l O O' A A' v u u' U := by
    rcases hOO'.ge (mem_univ x.1) with hx | hx
    · exact exists_isPairPatch hO hO' hA hv hx (hE x ⟨hx, x.2⟩) (hF x ⟨hx, x.2⟩) (hxK x)
    · obtain ⟨u, u', U, h1, h2, h3⟩ := exists_isPairPatch (v := fun n => (v n)⁻¹) hO' hO hA' hv' hx
        (hE' x hx) (hF' x hx) (hxK x)
      exact ⟨u', u, U, h1, h2, h3.symm (hv.mono fun n hn x hx => (hn x hx).1.2)⟩
  choose u u' U hxU hUK hU using hpatch
  obtain ⟨t, ht⟩ := hYc.elim_finite_subcover U (fun k => (hU k).isOpen) fun x hx =>
    mem_iUnion.2 ⟨⟨x, hx⟩, hxU _⟩
  obtain ⟨f, hfs, hf⟩ := exists_smoothPartition I isClosed_closure (fun k : t => U k)
    (fun k => (hU k).isOpen) (by simpa [iUnion_subtype] using ht)
  have hw1 {x : M} (hx : x ∈ Y) : ∀ᶠ y in 𝓝 x, ∑ k, f k y = 1 := by
    filter_upwards [hY.mem_nhds hx] with y hy
    rw [← finsum_eq_sum_of_fintype]
    exact f.sum_eq_one (subset_closure hy)
  -- the transition functions
  have htrans (k m : t) : ∃ s ∈ l, ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ tsupport (f k) ∩ tsupport (f m),
      (x ∈ O → ‖(u k i x)⁻¹ * u m i x - (u k j x)⁻¹ * u m j x‖ ≤ 1 / 2) ∧
        (x ∈ O' → ‖(u' k i x)⁻¹ * u' m i x - (u' k j x)⁻¹ * u' m j x‖ ≤ 1 / 2) := by
    have hL : IsCompact (tsupport (f k) ∩ tsupport (f m)) := (hK k).of_isClosed_subset
      ((isClosed_tsupport _).inter (isClosed_tsupport _))
        (inter_subset_left.trans ((hf k).trans (hUK k)))
    have h1 : ∀ᶠ n in (l : Filter κ), ∀ x ∈ tsupport (f k) ∩ tsupport (f m), x ∈ O ∩ O' →
        (u k n x)⁻¹ * u m n x = (u' k n x)⁻¹ * u' m n x := by
      filter_upwards [hv, (hU k).apply_eq, (hU m).apply_eq] with n hn h1 h2 x hx hx'
      rw [h1 x ⟨hf k hx.1, hx'⟩, h2 x ⟨hf m hx.2, hx'⟩, mul_inv_rev, mul_assoc,
        inv_mul_cancel_left₀ (h0 (hn x hx').1.2)]
    rcases (hU k).subset with h2 | h2
    · obtain ⟨s, hs, h3⟩ := exists_forall_norm_transition_sub_le hL
        (fun x hx => (hU k).isTame x ⟨hf k hx.1, h2 (hf k hx.1)⟩)
        (fun x hx => (hU m).isTame x ⟨hf m hx.2, h2 (hf k hx.1)⟩) hA one_half_pos
      refine ⟨_, inter_mem hs h1, fun i hi j hj x hx =>
        ⟨fun _ => h3 i hi.1 j hj.1 x hx, fun h4 => ?_⟩⟩
      rw [← hi.2 x hx ⟨h2 (hf k hx.1), h4⟩, ← hj.2 x hx ⟨h2 (hf k hx.1), h4⟩]
      exact h3 i hi.1 j hj.1 x hx
    · obtain ⟨s, hs, h3⟩ := exists_forall_norm_transition_sub_le hL
        (fun x hx => (hU k).isTame' x ⟨hf k hx.1, h2 (hf k hx.1)⟩)
        (fun x hx => (hU m).isTame' x ⟨hf m hx.2, h2 (hf k hx.1)⟩) hA' one_half_pos
      refine ⟨_, inter_mem hs h1, fun i hi j hj x hx =>
        ⟨fun h4 => ?_, fun _ => h3 i hi.1 j hj.1 x hx⟩⟩
      rw [hi.2 x hx ⟨h4, h2 (hf k hx.1)⟩, hj.2 x hx ⟨h4, h2 (hf k hx.1)⟩]
      exact h3 i hi.1 j hj.1 x hx
  choose s hs hs' using htrans
  refine ⟨(⋂ k, ⋂ m, s k m) ∩ ({n | ∀ x ∈ O ∩ O', ‖v n x‖ = 1} ∩
    ⋂ k : t, {n | (∀ y ∈ U k ∩ O, F.IsSmoothAt (u k n) y ∧ ‖u k n y‖ = 1) ∧
      (∀ y ∈ U k ∩ O', F.IsSmoothAt (u' k n) y ∧ ‖u' k n y‖ = 1) ∧
        ∀ y ∈ U k ∩ (O ∩ O'), u k n y = v n y * u' k n y}),
    inter_mem (iInter_mem.2 fun k => iInter_mem.2 fun m => hs k m)
      (inter_mem (hv.mono fun n hn x hx => (hn x hx).1.2) (iInter_mem.2 fun k =>
        (hU k).isSmoothAt.and ((hU k).isSmoothAt'.and (hU k).apply_eq))), fun m hm n hn => ?_⟩
  have hm1 (k j : t) : m ∈ s k j := mem_iInter.1 (mem_iInter.1 hm.1 k) j
  have hn1 (k j : t) : n ∈ s k j := mem_iInter.1 (mem_iInter.1 hn.1 k) j
  have hm2 (k : t) := mem_iInter.1 hm.2.2 k
  have hn2 (k : t) := mem_iInter.1 hn.2.2 k
  obtain ⟨g, hg, hg'⟩ := hext (average (fun k => f k) (fun k => u k m) fun k => u k n)
    fun x hx => isSmoothAt_average hfs (fun k => f.nonneg k x) (hw1 hx.2)
      (fun k hk => ⟨(hm2 k).1 x ⟨hf k hk, hx.1⟩, (hn2 k).1 x ⟨hf k hk, hx.1⟩⟩)
      fun k j hkj => (hs' k j n (hn1 k j) m (hm1 k j) x hkj).1 hx.1
  refine ⟨g, average (fun k => f k) (fun k => u' k m) fun k => u' k n, hg, fun x hx =>
    isSmoothAt_average hfs (fun k => f.nonneg k x) (hw1 (hO'Y hx))
      (fun k hk => ⟨(hm2 k).2.1 x ⟨hf k hk, hx⟩, (hn2 k).2.1 x ⟨hf k hk, hx⟩⟩)
      fun k j hkj => (hs' k j n (hn1 k j) m (hm1 k j) x hkj).2 hx, fun x hx => ?_⟩
  rw [hg' x hx]
  have h1 : (∑ k, f k x • (u k m x * (u k n x)⁻¹)) * v n x =
      v m x * ∑ k, f k x • (u' k m x * (u' k n x)⁻¹) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : x ∈ tsupport (f k)
    · rw [(hm2 k).2.2 x ⟨hf k hk, hx⟩, (hn2 k).2.2 x ⟨hf k hk, hx⟩]
      have h2 := h0 (hn.2.1 x hx)
      rw [smul_mul_assoc, mul_smul_comm, mul_inv_rev, mul_assoc, mul_assoc, mul_assoc,
        inv_mul_cancel₀ h2, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hk, zero_smul, zero_smul, zero_mul, mul_zero]
  have h2 := congrArg norm h1
  rw [norm_mul, norm_mul, hn.2.1 x hx, hm.2.1 x hx, mul_one, one_mul] at h2
  rw [average, average, smul_mul_assoc, h1, h2, mul_smul_comm]

end FurtherProofs.Orbifold.QuaternionBundle
