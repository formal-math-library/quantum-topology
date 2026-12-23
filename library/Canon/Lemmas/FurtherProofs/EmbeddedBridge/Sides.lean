/-
The two sides of an embedded sphere and a curve that crosses it.
-/
import Canon.Lemmas.Schoenflies.Sides
import Canon.Lemmas.FurtherProofs.EmbeddedBridge.Colourings
import Canon.Lemmas.FurtherProofs.EmbeddedBridge.Polar

/-!
# An embedded bridge separates the web

The shell around a sphere that crosses a web once is a collar of the sphere, so the sphere has two
sides.  The web passes from one to the other at the crossing, which therefore separates it.

## Main results

* `FurtherProofs.EmbeddedBridge.exists_sides`: the two sides of the sphere.
* `FurtherProofs.EmbeddedBridge.taitCount_eq_zero_of_isEmbeddedBridge`: a web with an embedded
  bridge has no Tait colouring.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Topology GaugeAnalysis.WebAtlas InstantonWeb

noncomputable section

namespace FurtherProofs.EmbeddedBridge

variable {δ : ℝ} {Φ : E3 → E3}

/-- The collar of the sphere given by coordinates on a shell. -/
def collar (Φ : E3 → E3) (δ : ℝ) (q : sphere (0 : E3) 1 × ℝ) : E3 :=
  Φ (radius δ q.2 • (q.1 : E3))

/-- A point of the collar in the shell and its distance from the origin. -/
theorem radius_smul_mem (hδ : 0 < δ) (hδ' : δ < 1) (s : sphere (0 : E3) 1) (t : ℝ) :
    ‖radius δ t • (s : E3)‖ = radius δ t ∧ radius δ t • (s : E3) ∈ shell δ := by
  have h : ‖radius δ t • (s : E3)‖ = radius δ t := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 s.2, mul_one,
      Real.norm_of_nonneg (radius_spec hδ hδ' t).1.le]
  exact ⟨h, by rw [shell, mem_ofPred_eq, h]; exact (radius_spec hδ hδ' t).2.1⟩

/-- It is an open embedding. -/
theorem isOpenEmbedding_collar (hδ : 0 < δ) (hδ' : δ < 1) (hinj : InjOn Φ (shell δ))
    (hdiff : ∀ y ∈ shell δ, IsDiffeoAt Φ y) : IsOpenEmbedding (collar Φ δ) := by
  have hrad : Continuous (radius δ) :=
    continuous_const.add (continuous_const.mul Real.continuous_arctan)
  have hP : Continuous fun q : sphere (0 : E3) 1 × ℝ => radius δ q.2 • (q.1 : E3) := by fun_prop
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ fun U hU => ?_
  · exact continuous_iff_continuousAt.2 fun q => ContinuousAt.comp (g := Φ)
      (hdiff _ (radius_smul_mem hδ hδ' q.1 q.2).2).differentiableAt.continuousAt hP.continuousAt
  · rintro ⟨s, t⟩ ⟨s', t'⟩ h
    have h1 := hinj (radius_smul_mem hδ hδ' s t).2 (radius_smul_mem hδ hδ' s' t').2 h
    have h2 : radius δ t = radius δ t' := by
      rw [← (radius_smul_mem hδ hδ' s t).1, h1, (radius_smul_mem hδ hδ' s' t').1]
    have h3 : t = t' := Real.arctan_injective (by
      rw [← (radius_spec hδ hδ' t).2.2, h2, (radius_spec hδ hδ' t').2.2])
    subst h3
    exact Prod.ext (Subtype.ext (smul_right_injective E3 (radius_spec hδ hδ' t).1.ne' h1)) rfl
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨⟨s, t⟩, hst, rfl⟩
    obtain ⟨hn, hsh⟩ := radius_smul_mem hδ hδ' s t
    set y := radius δ t • (s : E3)
    have hy0 : y ≠ 0 := fun h => (radius_spec hδ hδ' t).1.ne (by rw [← hn, h, norm_zero])
    let Q : E3 → sphere (0 : E3) 1 × ℝ := fun z =>
      (Schoenflies.sphereRetraction 2 z, Real.tan (Real.pi / (2 * δ) * (‖z‖ - 1)))
    have hQy : Q y = (s, t) := Prod.ext
      ((Schoenflies.sphereRetraction_smul (radius_spec hδ hδ' t).1 _).trans
        (Schoenflies.sphereRetraction_coe s))
      (by simp only [Q]; rw [hn, (radius_spec hδ hδ' t).2.2, Real.tan_arctan])
    have hQ : ContinuousAt Q y := by
      refine (Manifold.contMDiffAt_sphereRetraction hy0).continuousAt.prodMk ?_
      refine ContinuousAt.comp (g := Real.tan) (Real.continuousAt_tan.2 ?_) (by fun_prop)
      rw [hn, (radius_spec hδ hδ' t).2.2]
      exact (Real.cos_arctan_pos t).ne'
    have hsho : IsOpen (shell δ) :=
      isOpen_lt ((continuous_norm.sub continuous_const).abs) continuous_const
    refine mem_of_superset ((hdiff y hsh).image_mem_nhds (inter_mem (hsho.mem_nhds hsh)
      (hQ.preimage_mem_nhds (hU.mem_nhds (hQy ▸ hst))))) ?_
    rintro _ ⟨z, ⟨hz, hzU⟩, rfl⟩
    refine ⟨Q z, hzU, congrArg Φ ?_⟩
    have hz1 : |‖z‖ - 1| < δ := hz
    have hz0 : ‖z‖ ≠ 0 := by linarith [(abs_lt.1 hz1).1]
    simp only [Q]
    rw [radius_tan hδ hz1, Schoenflies.coe_sphereRetraction (norm_ne_zero_iff.1 hz0), smul_smul,
      mul_inv_cancel₀ hz0, one_smul]

/-- **The two sides of the sphere.**  The complement of the image of the unit sphere under
coordinates on a shell has two disjoint open parts, one with the inner and one with the outer half
of the shell. -/
theorem exists_sides (hδ : 0 < δ) (hδ' : δ < 1) (hinj : InjOn Φ (shell δ))
    (hdiff : ∀ y ∈ shell δ, IsDiffeoAt Φ y) :
    ∃ O O' : Set E3, IsOpen O ∧ IsOpen O' ∧ Disjoint O O' ∧ O ∪ O' = (Φ '' sphere 0 1)ᶜ ∧
      ∀ y ∈ shell δ, (‖y‖ < 1 → Φ y ∈ O) ∧ (1 < ‖y‖ → Φ y ∈ O') := by
  have hc := isOpenEmbedding_collar hδ hδ' hinj hdiff
  have hrank : 1 < Module.rank ℝ E3 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : ConnectedSpace (sphere (0 : E3) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)
  obtain ⟨A, B, hA, hB, hAB, hcover, hcA, hcB⟩ := Schoenflies.exists_sides_of_simplyConnected hc
  set c := collar Φ δ
  have hband : ∀ q : sphere (0 : E3) 1 × ℝ, -1 < q.2 → q.2 < 1 → c q ∉ A ∪ B := fun q h h' hq => by
    rw [hcover] at hq
    exact hq ⟨q, ⟨trivial, h, h'⟩, rfl⟩
  have hqA : ∀ q, c q ∈ A → q.2 ≤ -1 := fun q hq => by
    by_contra h
    rcases lt_or_ge q.2 1 with h' | h'
    · exact hband q (not_le.1 h) h' (Or.inl hq)
    · exact disjoint_left.1 hAB hq (hcB ⟨q, ⟨trivial, h'⟩, rfl⟩)
  have hqB : ∀ q, c q ∈ B → 1 ≤ q.2 := fun q hq => by
    by_contra h
    rcases lt_or_ge (-1) q.2 with h' | h'
    · exact hband q h' (not_le.1 h) (Or.inr hq)
    · exact disjoint_left.1 hAB (hcA ⟨q, ⟨trivial, h'⟩, rfl⟩) hq
  have hclosed : ∀ a b : ℝ, IsClosed (c '' (univ ×ˢ Icc a b)) := fun a b =>
    ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
  have h0 : ∀ s : sphere (0 : E3) 1, c (s, 0) = Φ s := fun s => by simp [c, collar, radius]
  refine ⟨(B ∪ c '' (univ ×ˢ Icc 0 1))ᶜ, (A ∪ c '' (univ ×ˢ Icc (-1) 0))ᶜ,
    (hB.union (hclosed _ _)).isOpen_compl, (hA.union (hclosed _ _)).isOpen_compl, ?_, ?_, ?_⟩
  · refine disjoint_left.2 fun z hz hz' => ?_
    have hzAB : z ∉ A ∪ B := fun h => h.elim (fun h => hz' (Or.inl h)) fun h => hz (Or.inl h)
    rw [hcover, notMem_compl_iff] at hzAB
    obtain ⟨q, ⟨-, h1, h2⟩, rfl⟩ := hzAB
    rcases le_total q.2 0 with h | h
    · exact hz' (Or.inr ⟨q, ⟨trivial, h1.le, h⟩, rfl⟩)
    · exact hz (Or.inr ⟨q, ⟨trivial, h, h2.le⟩, rfl⟩)
  · rw [← compl_inter]
    congr 1
    ext z
    constructor
    · rintro ⟨hz | ⟨q, ⟨-, h1, -⟩, rfl⟩, hz' | ⟨q', ⟨-, h2, h3⟩, e⟩⟩
      · exact (disjoint_left.1 hAB hz' hz).elim
      · have := hqB q' (e ▸ hz)
        linarith
      · have := hqA q hz'
        linarith
      · obtain rfl := hc.injective e
        exact ⟨q'.1, q'.1.2, by rw [← h0, ← le_antisymm h3 h1]⟩
    · rintro ⟨y, hy, rfl⟩
      rw [← h0 ⟨y, hy⟩]
      exact ⟨Or.inr ⟨_, ⟨trivial, by simp⟩, rfl⟩, Or.inr ⟨_, ⟨trivial, by simp⟩, rfl⟩⟩
  · intro y hy
    have hy1 : |‖y‖ - 1| < δ := hy
    have hy0 : ‖y‖ ≠ 0 := by linarith [(abs_lt.1 hy1).1]
    obtain ⟨q, hq, hqy⟩ : ∃ q, c q = Φ y ∧ radius δ q.2 = ‖y‖ := by
      refine ⟨(Schoenflies.sphereRetraction 2 y, Real.tan (Real.pi / (2 * δ) * (‖y‖ - 1))),
        congrArg Φ ?_, radius_tan hδ hy1⟩
      beta_reduce
      rw [radius_tan hδ hy1, Schoenflies.coe_sphereRetraction (norm_ne_zero_iff.1 hy0), smul_smul,
        mul_inv_cancel₀ hy0, one_smul]
    have hpos : 0 < 2 * δ / Real.pi := by positivity
    rw [← hq, ← hqy, radius]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : q.2 < 0 := Real.arctan_lt_zero.1 (by
        by_contra h2
        nlinarith [mul_nonneg hpos.le (not_lt.1 h2)])
      rintro (h2 | ⟨q', ⟨-, h3, -⟩, e⟩)
      · linarith [hqB q h2]
      · rw [hc.injective e] at h3
        linarith
    · have h1 : 0 < q.2 := Real.arctan_pos.1 (by
        by_contra h2
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hpos.le (not_lt.1 h2)])
      rintro (h2 | ⟨q', ⟨-, -, h3⟩, e⟩)
      · linarith [hqA q h2]
      · rw [hc.injective e] at h3
        linarith

/-- **A web with an embedded bridge has no Tait colouring.** -/
theorem taitCount_eq_zero_of_isEmbeddedBridge {K : Web} {e : K.Edge} (h : K.IsEmbeddedBridge e) :
    K.taitCount = 0 := by
  obtain ⟨f, x, hf, hfK, hxe, v, hv, hcross⟩ := h
  have hxK := points_subset e hxe
  obtain ⟨δ, Φ, hδ, hδ', hinj, hdiff, hΦ, hΦK, -⟩ :=
    exists_adapted_shell K.isCompact_carrier.isClosed hf hfK (K.smooth_edge _ hxK) hv hcross
  obtain ⟨O, O', hO, hO', hd, hcover, hside⟩ := exists_sides hδ hδ' hinj hdiff
  have himg : Φ '' sphere 0 1 = range f := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, (hΦ ⟨z, hz⟩).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s, s.2, hΦ s⟩
  rw [himg] at hcover
  have hx : ‖(x : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have hxs : (x : E3) ∈ shell δ := by simp [shell, hδ]
  have hlim : Tendsto (fun r : ℝ => Φ (r • (x : E3))) (𝓝 1) (𝓝 (f x)) := by
    rw [← hΦ]
    refine (hdiff _ hxs).differentiableAt.continuousAt.tendsto.comp ?_
    have : Continuous fun r : ℝ => r • (x : E3) := by fun_prop
    simpa using this.tendsto 1
  have hnear : ∀ᶠ r : ℝ in 𝓝 1, r • (x : E3) ∈ shell δ ∧ ‖r • (x : E3)‖ = r := by
    filter_upwards [Ioo_mem_nhds (show 1 - δ < 1 by linarith) (show 1 < 1 + δ by linarith)]
      with r hr
    have hn : ‖r • (x : E3)‖ = r := by
      rw [norm_smul, hx, mul_one, Real.norm_of_nonneg (by linarith [hr.1])]
    refine ⟨?_, hn⟩
    rw [shell, mem_ofPred_eq, hn, abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  refine taitCount_eq_zero hxK hO hO' hd
    (by rw [hcover]; exact not_not.2 (mem_range_self x)) ?_ ?_ ?_
  · rw [hcover]
    exact fun y hy hyf => hy.2 (hfK.le ⟨hyf, hy.1⟩)
  · refine mem_closure_of_tendsto (hlim.mono_left nhdsWithin_le_nhds) (b := 𝓝[<] (1 : ℝ)) ?_
    filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with r ⟨h1, h2⟩ h3
    exact ⟨(hΦK _ h1).2 (by rw [h2]), (hside _ h1).1 (h2.trans_lt h3)⟩
  · refine mem_closure_of_tendsto (hlim.mono_left nhdsWithin_le_nhds) (b := 𝓝[>] (1 : ℝ)) ?_
    filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with r ⟨h1, h2⟩ h3
    exact ⟨(hΦK _ h1).2 (by rw [h2]), (hside _ h1).2 (h3.trans_eq h2.symm)⟩

end FurtherProofs.EmbeddedBridge

end
