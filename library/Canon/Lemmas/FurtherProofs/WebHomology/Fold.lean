/-
Orbifolds which are folded along the edges of a web.
-/
import Canon.Lemmas.FurtherProofs.WebHomology.Bifold

/-!
# Folds

Near an edge of a web its orbifold is folded along a line: in suitable coordinates the projection
is `(s, z) ↦ (s, z ^ 2)`.

## Main definition

* `FurtherProofs.WebHomology.IsFold φ β`: the coordinates.

## Main results

* `IsLocalDiffeomorphAt.exists_inverse`: inverses of local diffeomorphisms.
* `FurtherProofs.WebHomology.IsBifold.exists_isFold`: coordinates of an edge.
* `FurtherProofs.WebHomology.IsFold.exists_root`: functions with smooth square roots.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter

namespace FurtherProofs.WebHomology

/-- The inverse of a local diffeomorphism. -/
theorem _root_.IsLocalDiffeomorphAt.exists_inverse {E E' H H' M M' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M'] {f : M → M'}
    {x : M} (hf : IsLocalDiffeomorphAt I J ∞ f x) : ∃ g : M' → M, g (f x) = x ∧
      (∀ᶠ z in 𝓝 x, ContMDiffAt I J ∞ f z ∧ g (f z) = z) ∧
        ∀ᶠ z in 𝓝 (f x), ContMDiffAt J I ∞ g z ∧ f (g z) = z := by
  obtain ⟨Φ, hx, hΦ⟩ := hf
  have h1 : ∀ z ∈ Φ.source, ContMDiffAt I J ∞ f z ∧ Φ.symm (f z) = z := fun z hz =>
    ⟨(Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hz)).congr_of_eventuallyEq
      (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hz)), by rw [hΦ hz]; exact Φ.left_inv hz⟩
  refine ⟨Φ.symm, (h1 x hx).2, ?_, ?_⟩
  · filter_upwards [Φ.open_source.mem_nhds hx] with z hz using h1 z hz
  · have h2 : f x ∈ Φ.target := by rw [hΦ hx]; exact Φ.map_source hx
    filter_upwards [Φ.open_target.mem_nhds h2] with z hz
    exact ⟨Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hz),
      (hΦ (Φ.map_target hz)).trans (Φ.right_inv hz)⟩

/-- Linear changes of the variable. -/
theorem _root_.IsLocalDiffeomorphAt.comp_equiv {E E' H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace M]
    [ChartedSpace H M] {f : E' → M} (hf : IsLocalDiffeomorphAt 𝓘(ℝ, E') I ∞ f 0) (c : E ≃L[ℝ] E') :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ (f ∘ c) 0 :=
  (c.toDiffeomorph.isLocalDiffeomorph 0).comp I M (by
    rwa [ContinuousLinearEquiv.coe_toDiffeomorph, map_zero])

/-- A smooth square root near a complex number which is not zero. -/
theorem exists_contDiffAt_sq_eq {c : ℂ} (hc : c ≠ 0) :
    ∃ s : ℂ → ℂ, s c ≠ 0 ∧ ∀ᶠ z in 𝓝 c, ContDiffAt ℝ ∞ s z ∧ s z ^ 2 = z := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hc (by simpa using hb.symm)
  refine ⟨fun z => b * Complex.exp (Complex.log (z / c) / 2),
    mul_ne_zero hb0 (Complex.exp_ne_zero _), ?_⟩
  have h1 : ∀ᶠ z in 𝓝 c, z / c ∈ Complex.slitPlane :=
    (continuousAt_id.div_const c).preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds (by simp [hc]))
  filter_upwards [h1, eventually_ne_nhds hc] with z h2 h3
  constructor
  · have h4 : ContDiffAt ℂ ∞ (fun z => b * Complex.exp (Complex.log (z / c) / 2)) z :=
      contDiffAt_const.mul (((Complex.contDiffAt_log h2).comp z
        (contDiffAt_id.div_const c)).div_const 2).cexp
    exact h4.restrict_scalars ℝ
  · rw [mul_pow, hb, ← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
      Complex.exp_log (div_ne_zero h3 hc), mul_div_cancel₀ _ hc]

/-- The differential of a map with a smooth left inverse is injective. -/
theorem injective_mfderiv_of_comp_eq {E E' H H' M M' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M'] {f : M → M'}
    {g : M' → M} {x : M} (hf : MDifferentiableAt I J f x) (hg : MDifferentiableAt J I g (f x))
    (h : ∀ᶠ z in 𝓝 x, g (f z) = z) : Injective (mfderiv I J f x) := by
  have h1 := mfderiv_comp x hg hf
  have h2 : g ∘ f =ᶠ[𝓝 x] id := h
  rw [h2.mfderiv_eq, mfderiv_id] at h1
  refine LeftInverse.injective (g := mfderiv J I g (f x)) fun v => ?_
  exact (DFunLike.congr_fun h1 v).symm

open Orbifold.OrbifoldSpace TightWeb

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N] [Orbifold.OrbifoldSpace (𝓡 3) N]
  {K V : Set N}

/-- In the coordinates `φ` and `β` the orbifold is folded along a line. -/
structure IsFold (φ : ℝ × ℂ → Cover (𝓡 3) N) (β : ℝ × ℂ → N) : Prop where
  left : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ φ 0
  right : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ β 0
  proj_eq : ∀ᶠ p in 𝓝 0, proj (φ p) = β (p.1, p.2 ^ 2)

theorem IsFold.proj_zero {φ : ℝ × ℂ → Cover (𝓡 3) N} {β : ℝ × ℂ → N} (h : IsFold φ β) :
    proj (φ 0) = β 0 := by
  refine h.proj_eq.self_of_nhds.trans (congrArg β ?_)
  simp [Prod.ext_iff]

/-- The coordinates can be reflected. -/
theorem IsFold.conj {φ : ℝ × ℂ → Cover (𝓡 3) N} {β : ℝ × ℂ → N} (h : IsFold φ β) :
    IsFold (fun p => φ (p.1, conj p.2)) fun p => β (p.1, conj p.2) := by
  let c : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.conjCLE
  refine ⟨h.left.comp_equiv c, h.right.comp_equiv c, ?_⟩
  filter_upwards [(c.continuous.tendsto' 0 0 (map_zero c)).eventually h.proj_eq] with p hp
  exact hp.trans (by simp [c])

/-- Coordinates of an edge. -/
theorem IsBifold.exists_isFold (h : IsBifold K V) {y : Cover (𝓡 3) N} (hy : proj y ∈ K \ V) :
    ∃ (φ : ℝ × ℂ → Cover (𝓡 3) N) (β : ℝ × ℂ → N), φ 0 = y ∧ IsFold φ β := by
  obtain ⟨f, b, h0, hf, hb, hfb⟩ := h.exists_edge hy
  let c := GaugeAnalysis.WebAtlas.split.symm
  refine ⟨f ∘ c, b ∘ c, by rw [comp_apply, map_zero, h0], hf.comp_equiv c, hb.comp_equiv c, ?_⟩
  filter_upwards [(c.continuous.tendsto' 0 0 (map_zero c)).eventually hfb] with p hp
  refine hp.trans ?_
  rw [GaugeAnalysis.WebAtlas.sq, ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- The line of the coordinates is in the web. -/
theorem IsFold.eventually_mem {φ : ℝ × ℂ → Cover (𝓡 3) N} {β : ℝ × ℂ → N} (h : IsFold φ β)
    (hK : IsBifold K V) : ∀ᶠ s in 𝓝 (0 : ℝ), β (s, 0) ∈ K := by
  obtain ⟨κ, -, h1, -⟩ := h.left.exists_inverse
  have h2 : Tendsto (fun s : ℝ => ((s, 0) : ℝ × ℂ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun s : ℝ => ((s, 0) : ℝ × ℂ)).tendsto' _ _ rfl
  filter_upwards [h2.eventually (h1.and h.proj_eq).eventually_nhds] with s h3
  have h4 := h3.self_of_nhds
  by_contra h5
  rw [zero_pow two_ne_zero] at h4
  rw [← h4.2] at h5
  obtain ⟨g, -, h6, -⟩ := (hK.isLocalDiffeomorphAt h5).exists_inverse
  have h7 := h3.and (h4.1.1.continuousAt.eventually h6)
  have h8 (σ : ℝ) : Tendsto (fun t : ℝ => ((s, (σ * t : ℝ)) : ℝ × ℂ)) (𝓝[≠] 0) (𝓝 (s, 0)) :=
    ((by fun_prop : Continuous fun t : ℝ => ((s, (σ * t : ℝ)) : ℝ × ℂ)).tendsto' 0 _
      (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨⟨⟨⟨-, a1⟩, a2⟩, -, a3⟩, ⟨⟨-, b1⟩, b2⟩, -, b3⟩, ht⟩ :=
    ((((h8 1).eventually h7).and ((h8 (-1)).eventually h7)).and self_mem_nhdsWithin).exists
  rw [a2] at a3
  rw [b2] at b3
  have h9 : φ (s, (1 * t : ℝ)) = φ (s, (-1 * t : ℝ)) := by
    rw [← a3, ← b3]
    simp
  rw [← h9, a1, Prod.mk_right_inj, Complex.ofReal_inj] at b1
  exact ht (show t = 0 by linarith)

/-- **Roots** of multiples of the transverse coordinate. -/
theorem IsFold.exists_root {φ : ℝ × ℂ → Cover (𝓡 3) N} {β : ℝ × ℂ → N} (hβ : IsFold φ β)
    {g : N → ℂ} {e : ℝ × ℂ → ℂ} (he : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ e p) (he0 : e 0 ≠ 0)
    (hg : ∀ᶠ p in 𝓝 0, g (β p) = e p * p.2) :
    ∃ (D : Set (Cover (𝓡 3) N)) (r : Cover (𝓡 3) N → ℂ), IsOpen D ∧ φ 0 ∈ D ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ r D ∧ (∀ z ∈ D, r z ^ 2 = g (proj z)) ∧
        ∀ z ∈ D, Injective (mfderiv (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, ℂ)) (fun z => (proj z, r z)) z) := by
  obtain ⟨κ, hκ0, hκ1, hκ2⟩ := hβ.left.exists_inverse
  obtain ⟨γ, hγ0, hγ1, hγ2⟩ := hβ.right.exists_inverse
  obtain ⟨s, hs0, hs⟩ := exists_contDiffAt_sq_eq he0
  let q (p : ℝ × ℂ) : ℝ × ℂ := (p.1, p.2 ^ 2)
  have hq : ContDiff ℝ ∞ q := contDiff_fst.prodMk (contDiff_snd.pow 2)
  have hq0 : Tendsto q (𝓝 0) (𝓝 0) := hq.continuous.tendsto' _ _ (by simp [q, Prod.ext_iff])
  have hκc : Tendsto κ (𝓝 (φ 0)) (𝓝 0) := by
    have h1 := hκ2.self_of_nhds.1.continuousAt.tendsto
    rwa [hκ0] at h1
  have hγc : Tendsto γ (𝓝 (β 0)) (𝓝 0) := by
    have h1 := hγ2.self_of_nhds.1.continuousAt.tendsto
    rwa [hγ0] at h1
  have hd : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ (s ∘ e) p ∧ (s ∘ e) p ^ 2 = e p ∧ (s ∘ e) p ≠ 0 := by
    have h1 : ContinuousAt e 0 := he.self_of_nhds.continuousAt
    have h2 : ContinuousAt (s ∘ e) 0 := ContinuousAt.comp (g := s) hs.self_of_nhds.1.continuousAt h1
    filter_upwards [he, h1.eventually hs, h2.eventually_ne hs0] with p h3 h4 h5
    exact ⟨h4.1.comp p h3, h4.2, h5⟩
  let r (z : Cover (𝓡 3) N) : ℂ := (s ∘ e) (q (κ z)) * (κ z).2
  let l (x : N × ℂ) : Cover (𝓡 3) N := φ ((γ x.1).1, x.2 * ((s ∘ e) (γ x.1))⁻¹)
  have hproj : ∀ᶠ z in 𝓝 (φ 0), proj z = β (q (κ z)) := by
    filter_upwards [hκ2, hκc.eventually hβ.proj_eq] with z h1 h2
    rwa [h1.2] at h2
  have hr : ∀ᶠ z in 𝓝 (φ 0), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ r z ∧ ContMDiffAt (𝓡 3) (𝓡 3) ∞ proj z ∧
      r z ^ 2 = g (proj z) ∧ l (proj z, r z) = z := by
    filter_upwards [hκ2, hproj.eventually_nhds, hκc.eventually (hq0.eventually hd),
      hκc.eventually (hq0.eventually hγ1), hκc.eventually (hq0.eventually hg)] with z h1 h2 h3 h4 h5
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h6 : ContDiffAt ℝ ∞ (fun p => (s ∘ e) (q p) * p.2) (κ z) :=
        (h3.1.comp (κ z) hq.contDiffAt).mul contDiffAt_snd
      exact h6.contMDiffAt.comp z h1.1
    · exact (h4.1.comp z (hq.contMDiff.contMDiffAt.comp z h1.1)).congr_of_eventuallyEq h2
    · rw [h2.self_of_nhds, h5, mul_pow, h3.2.1]
    · show φ ((γ (proj z)).1, r z * ((s ∘ e) (γ (proj z)))⁻¹) = z
      rw [h2.self_of_nhds, h4.2, mul_right_comm, mul_inv_cancel₀ h3.2.2, one_mul]
      exact h1.2
  let m (x : (ℝ × ℂ) × ℂ) : ℝ × ℂ := (x.1.1, x.2 * ((s ∘ e) x.1)⁻¹)
  have hm : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ m x ∧ ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ φ (m x) := by
    have h1 : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ m x := by
      filter_upwards [(continuous_fst.tendsto' (0 : (ℝ × ℂ) × ℂ) 0 rfl).eventually hd] with x h2
      exact contDiffAt_fst.fst.prodMk (contDiffAt_snd.mul ((h2.1.comp x contDiffAt_fst).inv h2.2.2))
    have h2 : ContinuousAt m 0 := h1.self_of_nhds.continuousAt
    have h3 : m 0 = 0 := by simp [m, Prod.ext_iff]
    have h4 := hκ1
    rw [← h3] at h4
    exact h1.and ((h2.eventually h4).mono fun x hx => hx.1)
  have hl : ∀ᶠ x in 𝓝 (β 0, (0 : ℂ)), ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ l x := by
    have h1 : Tendsto (fun x : N × ℂ => (γ x.1, x.2)) (𝓝 (β 0, 0)) (𝓝 0) :=
      (hγc.comp (continuous_fst.tendsto' (β 0, (0 : ℂ)) (β 0) rfl)).prodMk_nhds
        (continuous_snd.tendsto' _ _ rfl)
    filter_upwards [continuous_fst.continuousAt.eventually hγ2, h1.eventually hm] with x h2 h3
    exact h3.2.comp x (h3.1.contMDiffAt.comp x
      ((h2.1.comp x contMDiffAt_fst).prodMk_space contMDiffAt_snd))
  have h1 : ContinuousAt (fun z => (proj z, r z)) (φ 0) :=
    hr.self_of_nhds.2.1.continuousAt.prodMk hr.self_of_nhds.1.continuousAt
  have h2 : (proj (φ 0), r (φ 0)) = (β 0, (0 : ℂ)) := by
    rw [hβ.proj_zero]
    simp [r, hκ0]
  rw [← h2] at hl
  obtain ⟨D, hD, hDo, h0⟩ := mem_nhds_iff.1 (inter_mem hr (h1.eventually hl))
  refine ⟨D, r, hDo, h0, fun z hz => (hD hz).1.1.contMDiffWithinAt, fun z hz => (hD hz).1.2.2.1,
    fun z hz => injective_mfderiv_of_comp_eq (((hD hz).1.2.1.mdifferentiableAt (by simp)).prodMk
      ((hD hz).1.1.mdifferentiableAt (by simp))) ((hD hz).2.mdifferentiableAt (by simp)) ?_⟩
  filter_upwards [hDo.mem_nhds hz] with w hw using (hD hw).1.2.2.2

end FurtherProofs.WebHomology
