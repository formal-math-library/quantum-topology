/-
Frames of flat connections along maps, up to sign.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.PureGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.DoubleGauge

/-!
# Double-valued frames along maps

A flat connection on a framed manifold is locally `h⁻¹ dh`.  Given a map to the manifold, we look at
the functions which are locally the composition with such `h`, up to sign, and twisted up to sign.

## Main definition

* `FurtherProofs.PropertyP.IsDoubleFrame I e q A f S w`

## Main results

* `FurtherProofs.PropertyP.IsDoubleFrame.eq_or_eq_neg`: uniqueness.
* `FurtherProofs.PropertyP.IsDoubleFrame.isDoubleGauge`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {A : ι → M → ℍ[ℝ]}
  {G : Type*} [Group G] {q : G → ℍ[ℝ]}
  {Y Z : Type*} [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace Z] [MulAction G Z]
  {f f' : Y → M} {S S' : Set Y} {w w' : Y → unitary ℍ[ℝ]}

variable (I) in
/-- On the set `S` the function `w` is up to sign a frame of the connection `A` along the map `f`,
and twisted up to sign. -/
structure IsDoubleFrame (e : ι → (x : M) → TangentSpace I x) (q : G → ℍ[ℝ]) (A : ι → M → ℍ[ℝ])
    (f : Y → M) (S : Set Y) (w : Y → unitary ℍ[ℝ]) : Prop where
  exists_isPureGauge : ∀ y ∈ S, ∃ V h, IsOpen V ∧ f y ∈ V ∧ IsPureGauge I e A V h ∧
    ∀ᶠ z in 𝓝[S] y, w z = h (f z) ∨ w z = -h (f z)
  smul_eq (g : G) : ∀ y ∈ S, (w (g • y) : ℍ[ℝ]) * q g = q g * w y ∨
    (w (g • y) : ℍ[ℝ]) * q g = -(q g * w y)

namespace IsDoubleFrame

theorem mono (h : IsDoubleFrame I e q A f S w) (hS : S' ⊆ S) : IsDoubleFrame I e q A f S' w where
  exists_isPureGauge y hy := by
    obtain ⟨V, k, hV, hyV, hk, hw⟩ := h.exists_isPureGauge y (hS hy)
    exact ⟨V, k, hV, hyV, hk, hw.filter_mono (nhdsWithin_mono y hS)⟩
  smul_eq g y hy := h.smul_eq g y (hS hy)

theorem congr (h : IsDoubleFrame I e q A f S w) (hf : EqOn f' f S) :
    IsDoubleFrame I e q A f' S w where
  exists_isPureGauge y hy := by
    obtain ⟨V, k, hV, hyV, hk, hw⟩ := h.exists_isPureGauge y hy
    refine ⟨V, k, hV, (hf hy).symm ▸ hyV, hk, ?_⟩
    filter_upwards [hw, self_mem_nhdsWithin] with z hz hzS
    rwa [hf hzS]
  smul_eq := h.smul_eq

/-- The composition with an equivariant map. -/
theorem comp (h : IsDoubleFrame I e q A f S w) {k : Z → Y} {R : Set Z} (hk : ContinuousOn k R)
    (hR : MapsTo k R S) (hg : ∀ (g : G), ∀ z ∈ R, k (g • z) = g • k z) :
    IsDoubleFrame I e q A (f ∘ k) R (w ∘ k) where
  exists_isPureGauge z hz := by
    obtain ⟨V, u, hV, hzV, hu, hw⟩ := h.exists_isPureGauge (k z) (hR hz)
    exact ⟨V, u, hV, hzV, hu, ((hk z hz).tendsto_nhdsWithin hR).eventually hw⟩
  smul_eq g z hz := by
    simp only [Function.comp_apply, hg g z hz]
    exact h.smul_eq g _ (hR hz)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [Fintype ι]

/-- Where two frames agree up to sign, they also do so nearby. -/
theorem eventually_iff (he : IsLocalFrameOn I E ∞ e univ) (hA : ∀ i x, (A i x).re = 0)
    (h : IsDoubleFrame I e q A f S w) (h' : IsDoubleFrame I e q A f S w') (hf : ContinuousOn f S)
    {y : Y} (hy : y ∈ S) :
    ∀ᶠ z in 𝓝[S] y, (w' z = w z ∨ w' z = -w z) ↔ (w' y = w y ∨ w' y = -w y) := by
  obtain ⟨V, u, hV, hyV, hu, hw⟩ := h.exists_isPureGauge y hy
  obtain ⟨V', u', hV', hyV', hu', hw'⟩ := h'.exists_isPureGauge y hy
  have h1 : ∀ᶠ z in 𝓝[S] y, u' (f z) * (u (f z))⁻¹ = u' (f y) * (u (f y))⁻¹ :=
    (hf y hy).eventually (hu.eventually_eq he hA hV hV' hu' ⟨hyV, hyV'⟩)
  have key (z : Y) (hz : w z = u (f z) ∨ w z = -u (f z)) (hz' : w' z = u' (f z) ∨
      w' z = -u' (f z)) : (w' z = w z ∨ w' z = -w z) ↔
        (u' (f z) * (u (f z))⁻¹ = 1 ∨ u' (f z) * (u (f z))⁻¹ = -1) := by
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul, neg_one_mul]
    rcases hz with hz | hz <;> rcases hz' with hz' | hz' <;>
      simp [hz, hz', neg_eq_iff_eq_neg, or_comm]
  filter_upwards [h1, hw, hw'] with z hz hwz hwz'
  rw [key z hwz hwz', key y (hw.self_of_nhdsWithin hy) (hw'.self_of_nhdsWithin hy), hz]

/-- **Uniqueness**: two frames which agree up to sign at one point of a connected set do so
everywhere. -/
theorem eq_or_eq_neg (he : IsLocalFrameOn I E ∞ e univ) (hA : ∀ i x, (A i x).re = 0)
    (h : IsDoubleFrame I e q A f S w) (h' : IsDoubleFrame I e q A f S w') (hf : ContinuousOn f S)
    (hS : IsPreconnected S) {y z : Y} (hy : y ∈ S) (hyw : w' y = w y ∨ w' y = -w y) (hz : z ∈ S) :
    w' z = w z ∨ w' z = -w z := by
  have h1 : IsLocallyConstant fun z : S => w' z = w z ∨ w' z = -w z :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      have h2 := eventually_iff he hA h h' hf x.2
      rw [nhdsWithin_eq_map_subtype_coe x.2] at h2
      exact (eventually_map.1 h2).mono fun z hz => propext hz
  have := isPreconnected_iff_preconnectedSpace.1 hS
  exact (h1.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨z, hz⟩).mp hyw

/-- Frames on two closed sets are glued, if they agree up to sign. -/
theorem union (he : IsLocalFrameOn I E ∞ e univ) (hA : ∀ i x, (A i x).re = 0)
    (h : IsDoubleFrame I e q A f S w) (h' : IsDoubleFrame I e q A f S' w') (hS : IsClosed S)
    (hS' : IsClosed S') (hf : ContinuousOn f S') (hg : ∀ (g : G) y, g • y ∈ S ↔ y ∈ S)
    (hw : ∀ y ∈ S, y ∈ S' → w' y = w y ∨ w' y = -w y) [∀ y, Decidable (y ∈ S)] :
    IsDoubleFrame I e q A f (S ∪ S') fun y => if y ∈ S then w y else w' y where
  exists_isPureGauge y hy := by
    have hout {R : Set Y} (hR : IsClosed R) (hyR : y ∉ R) {p : Y → Prop} : ∀ᶠ z in 𝓝[R] y, p z := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hR.isOpen_compl.mem_nhds hyR),
        self_mem_nhdsWithin] with z hz hzR using (hz hzR).elim
    by_cases h1 : y ∈ S
    · obtain ⟨V, u, hV, hyV, hu, h2⟩ := h.exists_isPureGauge y h1
      refine ⟨V, u, hV, hyV, hu, ?_⟩
      rw [nhdsWithin_union, eventually_sup]
      refine ⟨?_, ?_⟩
      · filter_upwards [h2, self_mem_nhdsWithin] with z hz hzS
        rwa [if_pos hzS]
      by_cases h3 : y ∈ S'
      · obtain ⟨V', u', hV', hyV', hu', h4⟩ := h'.exists_isPureGauge y h3
        have h5 : u' (f y) * (u (f y))⁻¹ = 1 ∨ u' (f y) * (u (f y))⁻¹ = -1 := by
          rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul, neg_one_mul]
          rcases h2.self_of_nhdsWithin h1 with h5 | h5 <;>
            rcases h4.self_of_nhdsWithin h3 with h6 | h6 <;> rcases hw y h1 h3 with h7 | h7 <;>
              simp [h5, h6, neg_eq_iff_eq_neg] at h7 <;> simp [h7]
        filter_upwards [h4, (hf y h3).eventually (hu.eventually_eq he hA hV hV' hu' ⟨hyV, hyV'⟩),
          nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1 h2)] with z hz hz' hzS
        split_ifs with h6
        · exact hzS h6
        · rw [← hz', mul_inv_eq_one, mul_inv_eq_iff_eq_mul, neg_one_mul] at h5
          rcases hz with hz | hz <;> rcases h5 with h5 | h5 <;> simp [hz, h5]
      · exact hout hS' h3
    · obtain ⟨V, u, hV, hyV, hu, h2⟩ := h'.exists_isPureGauge y (hy.resolve_left h1)
      refine ⟨V, u, hV, hyV, hu, ?_⟩
      rw [nhdsWithin_union, eventually_sup]
      refine ⟨hout hS h1, ?_⟩
      filter_upwards [h2, nhdsWithin_le_nhds (hS.isOpen_compl.mem_nhds h1)] with z hz hzS
      rwa [if_neg hzS]
  smul_eq g y hy := by
    by_cases h1 : y ∈ S
    · simp only [if_pos h1, if_pos ((hg g y).2 h1)]
      exact h.smul_eq g y h1
    · simp only [if_neg h1, if_neg ((hg g y).not.2 h1)]
      exact h'.smul_eq g y (hy.resolve_left h1)

end IsDoubleFrame

/-- **Double-valued gauge transformations**: a double-valued frame on the whole manifold carries the
trivial connection to the connection. -/
theorem IsDoubleFrame.isDoubleGauge [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}
    {A : Fin 4 → M → ℍ[ℝ]} {w : M → unitary ℍ[ℝ]} (h : IsDoubleFrame I e q A id univ w)
    (hq : ∀ g, q g ≠ 0) : IsDoubleGauge e q (fun x => (w x : ℍ[ℝ])) 0 A where
  norm_eq_one x := CStarRing.norm_coe_unitary (w x)
  smul g x := by
    simp only [← neg_mul, eq_mul_inv_iff_mul_eq₀ (hq g)]
    exact (h.smul_eq g x trivial).imp_right fun h => h.trans (neg_mul _ _).symm
  exists_contMDiffAt x := by
    obtain ⟨V, u, hV, hxV, hu, hw⟩ := h.exists_isPureGauge x trivial
    refine ⟨fun y => (u y : ℍ[ℝ]), hu.contMDiffOn.contMDiffAt (hV.mem_nhds hxV), ?_, fun i => ?_⟩
    · rw [nhdsWithin_univ] at hw
      exact hw.mono fun y hy => hy.imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rw [gaugeTransform, hu.frameDeriv_eq i x hxV, Pi.zero_apply, Pi.zero_apply, mul_zero,
        zero_mul, zero_add, inv_mul_cancel_left₀]
      exact norm_ne_zero_iff.1 (by simp)

end FurtherProofs.PropertyP
