/-
Fingers of the components of a link through a knot.
-/
import Canon.Lemmas.Analysis.CompactFamilyAdd
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Knot.CrossingValue
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Manifold.ImplantIsotopy
import Canon.Lemmas.Manifold.MovePoints
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Fingers through a knot

Let `K` be a knot with a tube and `φ` a homomorphism of its group to a commutative group which
is not trivial on the meridian.  A component of a link is pushed by a diffeomorphism, supported
off the other components, to meet the knot in one point, not tangent to it; of the two ways off
this point one has a value different from one.  So every link is carried off the knot with no
value equal to one.

## Main results

* `Knot.Tube.exists_diffeomorph_transverse`: one transverse point of meeting.
* `Knot.Tube.exists_diffeomorph_crossing`: one component.
* `Knot.Tube.exists_diffeomorph_segValue_ne_one`: all components.
-/

noncomputable section

open Set Filter Metric FundamentalGroup Function
open scoped Manifold ContDiff Topology

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Link (𝓡 3) M 1} (T : Tube K)

/-- The coordinates of less than one turn of a tube. -/
def turnSet : Set (ℝ × ℂ) :=
  Ioo (-Real.pi) Real.pi ×ˢ univ

theorem isOpen_turnSet : IsOpen turnSet :=
  isOpen_Ioo.prod isOpen_univ

theorem zero_mem_turnSet : (0 : ℝ × ℂ) ∈ turnSet :=
  ⟨⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos⟩, trivial⟩

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
theorem injOn_turnSet : InjOn (T 0) turnSet :=
  T.injOn_Ioo_prod_univ 0 (by linarith [Real.pi_pos])

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- A point of a tube is on the knot exactly on the core. -/
theorem apply_mem_complement_iff [T2Space M] {z : ℝ × ℂ} : T 0 z ∈ K.complement ↔ z.2 ≠ 0 := by
  refine ⟨fun h e => (K.mem_complement _).1 h 0 z.1 ?_, fun h => T.mem_complement 0 z.1 h⟩
  rw [← T.core, show z = (z.1, z.2) from rfl, e]

/-- Small displacements in the coordinates are ambient diffeomorphisms. -/
theorem exists_diffeomorph_add_smul (oM : Manifold.Orientation (𝓡 3) M) {g : ℝ × ℂ → ℝ × ℂ}
    (hg : ContDiff ℝ ∞ g) {C : Set (ℝ × ℂ)} (hC : IsCompact C) (hCW : C ⊆ turnSet)
    (h0 : ∀ z, z ∉ C → g z = 0) :
    ∃ ε > 0, ∀ s : ℝ, |s| ≤ ε → ∃ Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, oM.Preserves oM Ψ ∧
      (∀ x, x ∉ T 0 '' C → Ψ x = x) ∧ ∀ z ∈ turnSet, Ψ (T 0 z) = T 0 (z + s • g z) := by
  obtain ⟨ε, hε, h⟩ := CompactFamily.exists_isIsotopy_add_smul hg hC h0
  refine ⟨ε, hε, fun s hs => ?_⟩
  obtain ⟨φ, hφ, hφ1⟩ := h s hs
  obtain ⟨Ψ, hΨ, hfix, happ⟩ := Manifold.exists_diffeomorph_implantOn oM isOpen_turnSet
    (fun z _ => T.isLocalDiffeomorphAt_self 0 z) T.injOn_turnSet hφ hCW
  exact ⟨Ψ, hΨ, hfix, fun z hz => (happ z hz).trans (by rw [hφ1])⟩

omit [T2Space M] in
/-- The coordinates of a regular curve through the point `T (0, 0)`. -/
theorem exists_coord {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ)
    (hne : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 ≠ 0) (h0 : γ 0 = T 0 0) :
    ∃ (z : ℝ → ℝ × ℂ) (v : ℝ × ℂ), z 0 = 0 ∧ HasDerivAt z v 0 ∧ v ≠ 0 ∧
      ∀ᶠ u in 𝓝 0, z u ∈ turnSet ∧ T 0 (z u) = γ u ∧ ContinuousAt z u := by
  set N := T 0 '' turnSet
  have hN : IsOpen N := T.isOpenMap 0 _ isOpen_turnSet
  set z : ℝ → ℝ × ℂ := fun u => invFunOn (T 0) turnSet (γ u)
  have hz : ∀ u, γ u ∈ N → ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) ∞ z u ∧ z u ∈ turnSet ∧
      T 0 (z u) = γ u := by
    intro u hu
    obtain ⟨y, hy, hyu⟩ := hu
    have hi := (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_turnSet T.injOn_turnSet hy
      (T.isLocalDiffeomorphAt_self 0 y)).contMDiffAt
    rw [hyu] at hi
    exact ⟨hi.comp u hγ.contMDiffAt, invFunOn_mem ⟨y, hy, hyu⟩, invFunOn_eq ⟨y, hy, hyu⟩⟩
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), γ u ∈ N :=
    hγ.continuous.continuousAt.preimage_mem_nhds
      (hN.mem_nhds ⟨0, zero_mem_turnSet, h0.symm⟩)
  have hz0 : z 0 = 0 := by
    obtain ⟨-, h1, h2⟩ := hz 0 hev.self_of_nhds
    exact T.injOn_turnSet h1 zero_mem_turnSet (h2.trans h0)
  obtain ⟨hzs, -, -⟩ := hz 0 hev.self_of_nhds
  have hd : DifferentiableAt ℝ z 0 :=
    (contMDiffAt_iff_contDiffAt.1 hzs).differentiableAt (by simp)
  refine ⟨z, deriv z 0, hz0, hd.hasDerivAt, fun h => hne ?_, ?_⟩
  · have he : γ =ᶠ[𝓝 0] T 0 ∘ z := by
      filter_upwards [hev] with u hu using (hz u hu).2.2.symm
    rw [he.mfderiv_eq, mfderiv_comp 0 ((T.contMDiff_self 0).mdifferentiableAt (by simp))
      (hd.mdifferentiableAt), mfderiv_eq_fderiv]
    have : fderiv ℝ z 0 = 0 := by
      rw [hd.hasDerivAt.hasFDerivAt.fderiv, h]
      simp
    rw [this]
    exact ContinuousLinearMap.comp_zero _
  · filter_upwards [hev] with u hu
    exact ⟨(hz u hu).2.1, (hz u hu).2.2, (hz u hu).1.continuousAt⟩

/-- **One transverse point of meeting.**  A component is moved, with a closed set off the knot
fixed, to pass through one point of the knot and through no other, not tangent to it. -/
theorem exists_diffeomorph_transverse (oM : Manifold.Orientation (𝓡 3) M) (γ : Link (𝓡 3) M 1)
    {X : Set M} (hX : IsClosed X) (hKX : ∀ t, K 0 t ∉ X) (hγX : ∀ t, γ 0 t ∉ X)
    (hXc : IsPreconnected Xᶜ) :
    ∃ (Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (z : ℝ → ℝ × ℂ) (v : ℝ × ℂ), oM.Preserves oM Ψ ∧
      (∀ x ∈ X, Ψ x = x) ∧ z 0 = 0 ∧ HasDerivAt z v 0 ∧ v.2 ≠ 0 ∧
      (∀ᶠ u in 𝓝 0, z u ∈ turnSet ∧ T 0 (z u) = Ψ (γ 0 u) ∧ ContinuousAt z u) ∧
      ∀ u, Ψ (γ 0 u) ∉ K.complement → ∃ k : ℤ, u = k * (2 * Real.pi) := by
  have hπ := Real.pi_pos
  have hpX : T 0 0 ∈ Xᶜ := by
    rw [show (0 : ℝ × ℂ) = (0, 0) from rfl, T.core]
    exact hKX 0
  obtain ⟨Ψ₀, hmove, hfix₀, ho₀, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓡 3) hX.isOpen_compl hXc (fun _ _ => BoundarylessManifold.isInteriorPoint) (hγX 0) hpX
  have hne : ∀ (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M), mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => Φ (γ 0 u)) 0 ≠ 0 :=
    fun Φ => γ.mfderiv_comp_left_ne_zero Φ.contMDiff
      (fun x => (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective) 0 0
  obtain ⟨z₀, v₀, hz₀, hd₀, hv₀, hev₀⟩ :=
    T.exists_coord (Ψ₀.contMDiff.comp (γ.contMDiff 0)) (hne Ψ₀) hmove
  -- a shear makes the velocity leave the direction of the knot
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, closedBall (0 : ℝ × ℂ) r ⊆ turnSet ∩ T 0 ⁻¹' Xᶜ :=
    nhds_basis_closedBall.mem_iff.1 (inter_mem (isOpen_turnSet.mem_nhds zero_mem_turnSet)
      ((T.continuous 0).continuousAt.preimage_mem_nhds (hX.isOpen_compl.mem_nhds hpX)))
  let b : ContDiffBump (0 : ℝ × ℂ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  obtain ⟨ε, hε, hpush⟩ := T.exists_diffeomorph_add_smul oM
    (g := fun z => (0, ((b z * z.1 : ℝ) : ℂ)))
    (contDiff_const.prodMk (Complex.ofRealCLM.contDiff.comp (b.contDiff.mul contDiff_fst)))
    (isCompact_closedBall (0 : ℝ × ℂ) r) (fun z hz => (hball hz).1)
    (fun z hz => by simp [b.zero_of_le_dist (not_le.1 hz).le])
  obtain ⟨s, hs, hsv⟩ : ∃ s : ℝ, |s| ≤ ε ∧ v₀.2 + s • (v₀.1 : ℂ) ≠ 0 := by
    by_cases h : v₀.2 = 0
    · refine ⟨ε, (abs_of_pos hε).le, ?_⟩
      have : v₀.1 ≠ 0 := fun e => hv₀ (Prod.ext e h)
      simp [h, hε.ne', this]
    · exact ⟨0, by simp [hε.le], by simpa using h⟩
  obtain ⟨Ψ₁, ho₁, hfix₁, happ₁⟩ := hpush s hs
  set z₁ : ℝ → ℝ × ℂ := fun u => z₀ u + s • ((0 : ℝ), ((b (z₀ u) * (z₀ u).1 : ℝ) : ℂ))
  have hb1 : ∀ᶠ u in 𝓝 (0 : ℝ), b (z₀ u) = 1 := by
    have : Tendsto z₀ (𝓝 0) (𝓝 0) := by
      simpa [hz₀] using hd₀.continuousAt.tendsto
    exact this.eventually b.eventuallyEq_one
  have hd₁ : HasDerivAt z₁ (v₀.1, v₀.2 + s • (v₀.1 : ℂ)) 0 := by
    have h1 : HasDerivAt (fun u => ((z₀ u).1, (z₀ u).2 + s • ((z₀ u).1 : ℂ)))
        (v₀.1, v₀.2 + s • (v₀.1 : ℂ)) 0 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt 0 hd₀).prodMk
        (((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt 0 hd₀).add
          ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
            ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt 0 hd₀)).const_smul s))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hb1] with u hu
    simp [z₁, hu, Prod.ext_iff]
  have hz₁ : z₁ 0 = 0 := by simp [z₁, hz₀]
  have hmaps : ∀ z ∈ turnSet, z + s • ((0 : ℝ), ((b z * z.1 : ℝ) : ℂ)) ∈ turnSet :=
    fun z hz => ⟨by simpa using hz.1, trivial⟩
  have hev₁ : ∀ᶠ u in 𝓝 0, z₁ u ∈ turnSet ∧ T 0 (z₁ u) = Ψ₁ (Ψ₀ (γ 0 u)) ∧
      ContinuousAt z₁ u := by
    filter_upwards [hev₀] with u ⟨h1, h2, h3⟩
    refine ⟨hmaps _ h1, ?_, h3.add (ContinuousAt.const_smul (continuousAt_const.prodMk
      (Complex.continuous_ofReal.continuousAt.comp
        ((b.continuous.continuousAt.comp h3).mul (continuous_fst.continuousAt.comp h3)))) s)⟩
    rw [show Ψ₀ (γ 0 u) = _ from h2.symm, happ₁ _ h1]
  set γ₁ : ℝ → M := fun u => Ψ₁ (Ψ₀ (γ 0 u))
  have hγ₁s : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ₁ :=
    Ψ₁.contMDiff.comp (Ψ₀.contMDiff.comp (γ.contMDiff 0))
  have hγ₁per : Periodic γ₁ (2 * Real.pi) := fun u => by simp only [γ₁, γ.periodic 0 u]
  have hγ₁inj : ∀ {u u'}, γ₁ u = γ₁ u' → ∃ k : ℤ, u - u' = k * (2 * Real.pi) := fun h =>
    (γ.injective (Ψ₀.injective (Ψ₁.injective h))).2
  have hp₁ : γ₁ 0 = T 0 0 := by
    have := hev₁.self_of_nhds.2.1
    rw [hz₁] at this
    exact this.symm
  have hfix₁X : ∀ x ∈ X, Ψ₁ x = x := fun x hx => hfix₁ x fun ⟨z, hz, e⟩ =>
    (hball hz).2 (e ▸ hx)
  have hγ₁X : ∀ u, γ₁ u ∉ X := fun u hu => by
    have h1 : Ψ₁ (Ψ₁ (Ψ₀ (γ 0 u))) = Ψ₁ (Ψ₀ (γ 0 u)) := hfix₁X _ hu
    have h2 : Ψ₀ (γ 0 u) ∈ X := by rwa [← Ψ₁.injective h1]
    have h3 : Ψ₀ (Ψ₀ (γ 0 u)) = Ψ₀ (γ 0 u) := hfix₀ _ (not_not.2 h2)
    rw [Ψ₀.injective h3] at h2
    exact hγX u h2
  -- near the point there is no other meeting
  obtain ⟨δ, hδ, hδπ, hnear⟩ : ∃ δ > 0, δ < Real.pi ∧ ∀ u, |u| ≤ δ → u ≠ 0 →
      γ₁ u ∈ K.complement := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt 0 hd₁)).eventually
      (isOpen_ne.mem_nhds hsv)
    rw [eventually_nhdsWithin_iff] at h1
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (h1.and hev₁)
    refine ⟨min (δ / 2) (Real.pi / 2), lt_min (half_pos hδ) (half_pos hπ),
      (min_le_right _ _).trans_lt (half_lt_self hπ), fun u hu hu0 => ?_⟩
    obtain ⟨h1, -, h2, -⟩ := h (y := u)
      (by simpa using (hu.trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
    rw [show γ₁ u = _ from h2.symm]
    refine T.apply_mem_complement_iff.2 fun e => h1 hu0 ?_
    simp [slope, e, hz₁]
  set S := γ₁ '' Icc δ (2 * Real.pi - δ)
  have hpS : T 0 0 ∉ S := by
    rintro ⟨u, hu, e⟩
    obtain ⟨k, hk⟩ := hγ₁inj (e.trans hp₁.symm)
    rw [sub_zero] at hk
    have h1 : (0 : ℝ) < k := by nlinarith [hu.1]
    have h2 : (k : ℝ) < 1 := by nlinarith [hu.2]
    norm_cast at h1 h2
    omega
  obtain ⟨η, hη, hηπ, hηS⟩ : ∃ η > 0, η < Real.pi ∧ ∀ t, |t| ≤ η → K 0 t ∉ S := by
    have h1 := (K.contMDiff 0).continuous.continuousAt.preimage_mem_nhds (x := 0)
      ((isCompact_Icc.image hγ₁s.continuous).isClosed.isOpen_compl.mem_nhds
        (by rwa [← T.core] : K 0 0 ∈ Sᶜ))
    obtain ⟨η, hη, h⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨min (η / 2) (Real.pi / 2), lt_min (half_pos hη) (half_pos hπ),
      (min_le_right _ _).trans_lt (half_lt_self hπ), fun t ht => h ?_⟩
    simpa using (ht.trans (min_le_left _ _)).trans_lt (half_lt_self hη)
  have hcentre : ∀ u t, |t| ≤ η → γ₁ u = K 0 t → ∃ k : ℤ, u = k * (2 * Real.pi) := by
    intro u t ht e
    have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
    set u' := toIcoMod h2π (-δ) u
    obtain ⟨ha, hb⟩ := toIcoMod_mem_Ico h2π (-δ) u
    have he : γ₁ u' = K 0 t := by
      rw [← e, show u' = u - toIcoDiv h2π (-δ) u • (2 * Real.pi) from
        (self_sub_toIcoDiv_zsmul _ _ _).symm, zsmul_eq_mul, hγ₁per.sub_int_mul_eq]
    have hu' : u' = 0 := by
      by_contra hu0
      rcases le_or_gt |u'| δ with h | h
      · exact (K.mem_complement _).1 (hnear u' h hu0) 0 t he.symm
      · refine hηS t ht (he ▸ ⟨u', ⟨?_, by linarith⟩, rfl⟩)
        rcases lt_abs.1 h with h | h <;> linarith
    refine ⟨toIcoDiv h2π (-δ) u, ?_⟩
    have := self_sub_toIcoDiv_zsmul h2π (-δ) u
    rw [zsmul_eq_mul] at this
    linarith
  -- push the rest of the knot off the curve
  obtain ⟨ρ, hρ, hρX⟩ : ∃ ρ > 0, ∀ w ∈ ball (0 : ℂ) ρ, ∀ t ∈ Icc 0 (2 * Real.pi),
      T 0 (t, w) ∉ X := by
    have : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ t ∈ Icc 0 (2 * Real.pi), T 0 (t, w) ∈ Xᶜ :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
        ((T.continuous 0).comp continuous_swap).continuousAt.preimage_mem_nhds
          (x := ((0 : ℂ), t)) (hX.isOpen_compl.mem_nhds (by
            show T 0 (t, 0) ∈ Xᶜ
            rw [T.core]
            exact hKX t))
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨ρ, hρ, fun w hw => h hw⟩
  set W : Set (ℝ × ℂ) := Ioo (η / 2) (2 * Real.pi - η / 2) ×ˢ ball (0 : ℂ) ρ
  have hWX : ∀ x ∈ T 0 '' W, x ∉ X := by
    rintro _ ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
    exact hρX w hw t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨Φ, hΦ, hΦ0, hΦfix, hΦoff⟩ := Manifold.exists_push_avoid (I := 𝓡 3) (P := ℝ × ℂ)
    (by rw [Manifold3.finrank_real_prod_complex]; norm_num) (q := T 0) (W := W)
    (isOpen_Ioo.prod isOpen_ball) (fun z _ => T.isLocalDiffeomorphAt_self 0 z)
    ((T.injOn_Ioo_prod_univ 0 (by linarith)).mono (prod_mono_right (subset_univ _)))
    (L := Icc η (2 * Real.pi - η) ×ˢ {0}) (isCompact_Icc.prod isCompact_singleton)
    (by
      rintro ⟨t, w⟩ ⟨⟨h, h'⟩, rfl⟩
      exact ⟨⟨by linarith, by linarith⟩, mem_ball_self hρ⟩)
    (σ := fun t => (t, 0)) (contDiff_id.prodMk contDiff_const)
    (by rintro ⟨t, w⟩ ⟨-, rfl⟩; exact ⟨t, rfl⟩)
    (ι := Unit) (Γ := γ₁ '' Icc 0 (2 * Real.pi))
    (isCompact_Icc.image hγ₁s.continuous).isClosed
    (c := fun _ => γ₁) (D := fun _ => univ) (fun _ => isOpen_univ)
    (fun _ => hγ₁s.contMDiffOn)
    (fun x hx => mem_iUnion.2 ⟨(), image_mono (subset_univ _) hx.1⟩)
    (K := K 0 '' (Icc (-η) (-(η / 2)) ∪ Icc (η / 2) η))
    ((isCompact_Icc.union isCompact_Icc).image (K.contMDiff 0).continuous)
    (disjoint_left.2 fun x ⟨t, ht, e⟩ ⟨u, _, e'⟩ => by
      have ht' : |t| ≤ η ∧ t ≠ 0 := by
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun h => by linarith⟩
      obtain ⟨k, rfl⟩ := hcentre u t ht'.1 (e'.trans e.symm)
      have h0 : γ₁ (k * (2 * Real.pi)) = γ₁ 0 := by simpa using hγ₁per.int_mul k 0
      rw [h0, hp₁, show (0 : ℝ × ℂ) = (0, 0) from rfl, T.core] at e'
      obtain ⟨-, j, hj⟩ := K.injective (e'.trans e.symm)
      have : (j : ℝ) < 1 ∧ -1 < (j : ℝ) := by
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> nlinarith
      obtain ⟨h1, h2⟩ := this
      norm_cast at h1 h2
      obtain rfl : j = 0 := by omega
      exact ht'.2 (by simpa using hj))
  set Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := (Ψ₀.trans Ψ₁).trans (Φ 1).symm
  have hΨ : ∀ x, Ψ x = (Φ 1).symm (Ψ₁ (Ψ₀ x)) := fun _ => rfl
  have hsymm : ∀ x, x ∉ T 0 '' W → (Φ 1).symm x = x := fun x hx => by
    conv_lhs => rw [← hΦfix x hx 1]
    exact (Φ 1).symm_apply_apply x
  refine ⟨Ψ, z₁, _, ?_, fun x hx => ?_, hz₁, hd₁, hsv, ?_, fun u hu => ?_⟩
  · have h2 := (oM.preserves_of_diffeomorph_family Φ hΦ hΦ0 1).of_inverse
      (Φ 1).apply_symm_apply ((Φ 1).contMDiff.mdifferentiable (by simp))
      ((Φ 1).symm.contMDiff.mdifferentiable (by simp))
    exact h2.comp ((ho₁).comp (ho₀ oM) (Ψ₁.contMDiff.mdifferentiable (by simp))
      (Ψ₀.contMDiff.mdifferentiable (by simp))) ((Φ 1).symm.contMDiff.mdifferentiable (by simp))
      ((Ψ₀.trans Ψ₁).contMDiff.mdifferentiable (by simp))
  · rw [hΨ, hfix₀ x (not_not.2 hx), hfix₁X x hx, hsymm x fun h => hWX x h hx]
  · have hout : T 0 '' (Ioo (-(η / 2)) (η / 2) ×ˢ univ) ∈ 𝓝 (γ₁ 0) := by
      rw [hp₁]
      exact (T.isOpenMap 0 _ (isOpen_Ioo.prod isOpen_univ)).mem_nhds
        ⟨0, ⟨⟨by simp [hη], by simp [hη]⟩, trivial⟩, rfl⟩
    filter_upwards [hev₁, hγ₁s.continuous.continuousAt.preimage_mem_nhds hout] with u ⟨h1, h2, h3⟩
      ⟨⟨t, w⟩, ⟨ht, _⟩, e⟩
    refine ⟨h1, ?_, h3⟩
    rw [hΨ, h2, hsymm]
    rintro ⟨⟨t', w'⟩, ⟨ht', -⟩, e'⟩
    obtain ⟨-, -, k, hk⟩ := T.injective (e'.trans e.symm)
    simp only [mem_Ioo] at ht ht'
    have h4 : (0 : ℝ) < k := by nlinarith
    have h5 : (k : ℝ) < 1 := by nlinarith
    norm_cast at h4 h5
    omega
  · obtain ⟨i, t, ht⟩ : ∃ i t, K i t = Ψ (γ 0 u) := by
      by_contra h
      push Not at h
      exact hu ((K.mem_complement _).2 h)
    obtain rfl := Subsingleton.elim i 0
    have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
    obtain ⟨ha, hb⟩ := toIcoMod_mem_Ico h2π (-(η / 2)) t
    set t' := toIcoMod h2π (-(η / 2)) t
    have ht' : K 0 t' = Ψ (γ 0 u) := by
      rw [← ht, show t' = t - toIcoDiv h2π (-(η / 2)) t • (2 * Real.pi) from
        (self_sub_toIcoDiv_zsmul _ _ _).symm, zsmul_eq_mul, (K.periodic 0).sub_int_mul_eq]
    have hγt : γ₁ u = Φ 1 (K 0 t') := by rw [ht', hΨ, (Φ 1).apply_symm_apply]
    have hΓ : γ₁ u ∈ γ₁ '' Icc 0 (2 * Real.pi) := by
      obtain ⟨c, d⟩ := toIcoMod_mem_Ico h2π 0 u
      refine ⟨toIcoMod h2π 0 u, ⟨c, by linarith⟩, ?_⟩
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, hγ₁per.sub_int_mul_eq]
    have hoff : K 0 t' ∉ T 0 '' (Icc η (2 * Real.pi - η) ×ˢ {0}) ∪
        K 0 '' (Icc (-η) (-(η / 2)) ∪ Icc (η / 2) η) := fun h =>
      hΦoff _ h (hγt ▸ hΓ)
    have htiny : |t'| ≤ η / 2 := by
      by_contra h
      rw [abs_le, not_and_or, not_le, not_le] at h
      rcases h with h | h
      · linarith
      rcases le_or_gt t' η with h1 | h1
      · exact hoff (.inr ⟨t', .inr ⟨h.le, h1⟩, rfl⟩)
      rcases le_or_gt t' (2 * Real.pi - η) with h2 | h2
      · exact hoff (.inl ⟨(t', 0), ⟨⟨h1.le, h2⟩, rfl⟩, T.core 0 t'⟩)
      · refine hoff (.inr ⟨t' - (1 : ℤ) * (2 * Real.pi), .inl ⟨?_, ?_⟩,
          (K.periodic 0).sub_int_mul_eq 1⟩)
        · push_cast
          linarith
        · push_cast
          linarith
    have hfixt : Φ 1 (K 0 t') = K 0 t' := hΦfix _ (by
      rintro ⟨⟨t'', w⟩, ⟨h'', -⟩, e⟩
      rw [← T.core] at e
      obtain ⟨-, -, k, hk⟩ := T.injective e
      obtain ⟨h1, h2⟩ := abs_le.1 htiny
      simp only [mem_Ioo] at h''
      have h4 : (0 : ℝ) < k := by nlinarith
      have h5 : (k : ℝ) < 1 := by nlinarith
      norm_cast at h4 h5
      omega) 1
    exact hcentre u t' (htiny.trans (by linarith)) (hγt.trans hfixt)

/-- **One component is given a value different from one.** -/
theorem exists_diffeomorph_crossing (oM : Manifold.Orientation (𝓡 3) M) (γ : Link (𝓡 3) M 1)
    {X : Set M} (hX : IsClosed X) (hKX : ∀ t, K 0 t ∉ X) (hγX : ∀ t, γ 0 t ∉ X)
    (hXc : IsPreconnected Xᶜ) {A : Type*} [CommGroup A]
    (φ : FundamentalGroup K.complement (T.basePoint 0) →* A)
    (η : ∀ y : K.complement, Path (T.basePoint 0) y) (hμ : φ (T.meridianClass 0) ≠ 1) :
    ∃ Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, oM.Preserves oM Ψ ∧ (∀ x ∈ X, Ψ x = x) ∧
      ∃ h : ∀ t, Ψ (γ 0 t) ∈ K.complement,
        segValue φ η (fun t => (⟨Ψ (γ 0 t), h t⟩ : K.complement)) 0 (2 * Real.pi) ≠ 1 := by
  have hπ := Real.pi_pos
  obtain ⟨Ψ₂, z, v, ho₂, hfix₂, hz, hd, hv, hev, honly⟩ :=
    T.exists_diffeomorph_transverse oM γ hX hKX hγX hXc
  set a := v.2
  set γ₂ : ℝ → M := fun u => Ψ₂ (γ 0 u)
  have hc₂ : Continuous γ₂ := Ψ₂.continuous.comp (γ.contMDiff 0).continuous
  have hper : Periodic γ₂ (2 * Real.pi) := fun u => by simp only [γ₂, γ.periodic 0 u]
  obtain ⟨δ, hδ, hδπ, hnear⟩ : ∃ δ > 0, δ < Real.pi ∧ ∀ u ∈ Icc (-δ) δ,
      (z u ∈ turnSet ∧ T 0 (z u) = γ₂ u ∧ ContinuousAt z u) ∧
        (u ≠ 0 → 0 < u * ((z u).2 / a).re) := by
    have hL := ((Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ a⁻¹).comp
      (ContinuousLinearMap.snd ℝ ℝ ℂ))).hasFDerivAt.comp_hasDerivAt 0 hd)
    have hdv : (Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ a⁻¹).comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ))) v = 1 := by
      simp [a, inv_mul_cancel₀ hv]
    rw [hdv] at hL
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hL).eventually (Ioi_mem_nhds one_pos)
    rw [eventually_nhdsWithin_iff] at h1
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (h1.and hev)
    refine ⟨min (δ / 2) (Real.pi / 2), lt_min (half_pos hδ) (half_pos hπ),
      (min_le_right _ _).trans_lt (half_lt_self hπ), fun u hu => ?_⟩
    obtain ⟨h1, h2⟩ := h (y := u)
      (by simpa using ((abs_le.2 hu).trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
    refine ⟨h2, fun hu0 => ?_⟩
    have h3 := h1 hu0
    simp [slope, hz] at h3
    rw [show (z u).2 / a = a⁻¹ * (z u).2 by ring]
    have h4 := mul_pos (mul_self_pos.2 hu0) h3
    calc (0 : ℝ) < _ := h4
      _ = _ := by
        simp
        field_simp
  set S := γ₂ '' Icc δ (2 * Real.pi - δ)
  have hγ₂0 : γ₂ 0 = T 0 0 := by
    have := (hnear 0 ⟨by linarith, hδ.le⟩).1.2.1
    rwa [hz, eq_comm] at this
  have hpS : T 0 0 ∈ Sᶜ := by
    rintro ⟨u, hu, e⟩
    obtain ⟨-, k, hk⟩ := γ.injective (Ψ₂.injective (e.trans hγ₂0.symm))
    rw [sub_zero] at hk
    have h1 : (0 : ℝ) < k := by nlinarith [hu.1]
    have h2 : (k : ℝ) < 1 := by nlinarith [hu.2]
    norm_cast at h1 h2
    omega
  have hpX : T 0 0 ∈ Xᶜ := by
    rw [show (0 : ℝ × ℂ) = (0, 0) from rfl, T.core]
    exact hKX 0
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, closedBall (0 : ℝ × ℂ) r ⊆ turnSet ∩ T 0 ⁻¹' (Xᶜ ∩ Sᶜ) :=
    nhds_basis_closedBall.mem_iff.1 (inter_mem (isOpen_turnSet.mem_nhds zero_mem_turnSet)
      ((T.continuous 0).continuousAt.preimage_mem_nhds ((hX.isOpen_compl.inter
        (isCompact_Icc.image hc₂).isClosed.isOpen_compl).mem_nhds ⟨hpX, hpS⟩)))
  let b : ContDiffBump (0 : ℝ × ℂ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  obtain ⟨ε, hε, hpush⟩ := T.exists_diffeomorph_add_smul oM
    (g := fun z => (0, (b z : ℂ) * (a * Complex.I)))
    (contDiff_const.prodMk ((Complex.ofRealCLM.contDiff.comp b.contDiff).mul contDiff_const))
    (isCompact_closedBall (0 : ℝ × ℂ) r) (fun z hz => (hball hz).1)
    (fun z hz => by simp [b.zero_of_le_dist (not_le.1 hz).le])
  -- the curve after a push by `s`
  classical
  have side : ∀ s : ℝ, |s| ≤ ε → s ≠ 0 → ∃ Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, oM.Preserves oM Ψ ∧
      (∀ x ∈ X, Ψ x = x) ∧ ∃ h : ∀ t, Ψ (γ 0 t) ∈ K.complement,
        segValue φ η (fun t => (⟨Ψ (γ 0 t), h t⟩ : K.complement)) 0 (2 * Real.pi) =
          segValue φ η (T.puncturedMap 0 ∘ fun u =>
            ((z u).1, (z u).2 + ((s * b (z u) : ℝ) : ℂ) * (a * Complex.I))) (-δ) δ *
          segValue φ η (fun u => if h : γ₂ u ∈ K.complement then (⟨γ₂ u, h⟩ : K.complement)
            else T.basePoint 0) δ (2 * Real.pi - δ) := by
    intro s hs hs0
    obtain ⟨Ψ, ho, hfix, happ⟩ := hpush s hs
    have hin : ∀ u ∈ Icc (-δ) δ, Ψ (γ₂ u) =
        T 0 ((z u).1, (z u).2 + ((s * b (z u) : ℝ) : ℂ) * (a * Complex.I)) := fun u hu => by
      obtain ⟨⟨h1, h2, -⟩, -⟩ := hnear u hu
      rw [← h2, happ _ h1]
      congr 1
      refine Prod.ext (by simp) ?_
      simp [mul_assoc]
    have hne : ∀ u ∈ Icc (-δ) δ, (z u).2 + ((s * b (z u) : ℝ) : ℂ) * (a * Complex.I) ≠ 0 := by
      intro u hu h
      have h' := congrArg (fun w => w / a) h
      have hre : ((z u).2 / a).re = 0 := by
        have := congrArg Complex.re h'
        simpa [add_div, ← mul_assoc, mul_div_right_comm, mul_div_cancel_right₀ _ hv,
          show ∀ c : ℂ, c * a * Complex.I / a = c * Complex.I from fun c => by
            field_simp] using this
      by_cases hu0 : u = 0
      · subst hu0
        rw [hz] at h
        simp only [Prod.snd_zero, zero_add, mul_eq_zero, Complex.I_ne_zero, or_false] at h
        rcases h with h | h
        · rw [b.one_of_mem_closedBall (mem_closedBall_self (half_pos hr).le), mul_one] at h
          exact hs0 (Complex.ofReal_eq_zero.1 h)
        · exact hv h
      · have := (hnear u hu).2 hu0
        rw [hre, mul_zero] at this
        exact this.false
    have hout : ∀ u ∈ Icc δ (2 * Real.pi - δ), Ψ (γ₂ u) = γ₂ u := fun u hu =>
      hfix _ fun ⟨w, hw, e⟩ => (hball hw).2.2 ⟨u, hu, e.symm⟩
    have hred : ∀ t, ∃ u ∈ Icc (-δ) (2 * Real.pi - δ), γ₂ t = γ₂ u := fun t => by
      have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
      obtain ⟨c, d⟩ := toIcoMod_mem_Ico h2π (-δ) t
      refine ⟨_, ⟨c, by linarith⟩, ?_⟩
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, hper.sub_int_mul_eq]
    have hoff : ∀ u ∈ Icc δ (2 * Real.pi - δ), γ₂ u ∈ K.complement := fun u hu => by
      by_contra h
      obtain ⟨k, rfl⟩ := honly u h
      have h1 : (0 : ℝ) < k := by nlinarith [hu.1]
      have h2 : (k : ℝ) < 1 := by nlinarith [hu.2]
      norm_cast at h1 h2
      omega
    have hmem : ∀ t, Ψ (γ₂ t) ∈ K.complement := fun t => by
      obtain ⟨u, hu, e⟩ := hred t
      rw [e]
      rcases le_or_gt u δ with h | h
      · rw [hin u ⟨hu.1, h⟩]
        exact T.apply_mem_complement_iff.2 (hne u ⟨hu.1, h⟩)
      · rw [hout u ⟨h.le, hu.2⟩]
        exact hoff u ⟨h.le, hu.2⟩
    refine ⟨Ψ₂.trans Ψ, ho.comp ho₂ (Ψ.contMDiff.mdifferentiable (by simp))
      (Ψ₂.contMDiff.mdifferentiable (by simp)), fun x hx => ?_, hmem, ?_⟩
    · show Ψ (Ψ₂ x) = x
      rw [hfix₂ x hx, hfix x fun ⟨w, hw, e⟩ => (hball hw).2.1 (e ▸ hx)]
    · set F : ℝ → K.complement := fun t => ⟨Ψ (γ₂ t), hmem t⟩
      change segValue φ η F 0 (2 * Real.pi) = _
      have hF : Continuous F := (Ψ.continuous.comp hc₂).subtype_mk _
      rw [← segValue_add_period_eq hF (fun t => Subtype.ext (congrArg Ψ (hper t))) (-δ),
        show -δ + 2 * Real.pi = 2 * Real.pi - δ by ring,
        ← segValue_mul_segValue ordConnected_univ hF.continuousOn (mem_univ (-δ)) (mem_univ δ)
          (mem_univ _)]
      congr 1
      · refine segValue_congr fun u hu => Subtype.ext ?_
        rw [uIcc_of_le (by linarith)] at hu
        exact (hin u hu).trans (T.coe_puncturedMap 0 (hne u hu)).symm
      · refine segValue_congr fun u hu => Subtype.ext ?_
        rw [uIcc_of_le (by linarith)] at hu
        rw [dif_pos (hoff u hu)]
        exact hout u hu
  obtain ⟨P, hPo, hPX, hPh, hP⟩ := side ε (abs_of_pos hε).le hε.ne'
  obtain ⟨N, hNo, hNX, hNh, hN⟩ := side (-ε) (by rw [abs_neg, abs_of_pos hε]) (neg_ne_zero.2 hε.ne')
  by_cases hPone : segValue φ η (fun t => (⟨P (γ 0 t), hPh t⟩ : K.complement)) 0 (2 * Real.pi) = 1
  swap
  · exact ⟨P, hPo, hPX, hPh, hPone⟩
  refine ⟨N, hNo, hNX, hNh, fun hNone => hμ ?_⟩
  have hzc : ContinuousOn z (Icc (-δ) δ) := fun u hu => (hnear u hu).1.2.2.continuousWithinAt
  have hzero : ∀ u, |u| = δ → u ∈ Icc (-δ) δ → b (z u) = 0 := fun u hu hu' => by
    refine b.zero_of_le_dist (not_lt.1 fun hlt => (hball (show z u ∈ closedBall 0 r from
      hlt.le)).2.2 ?_)
    rw [(hnear u hu').1.2.1]
    rcases (abs_eq hδ.le).1 hu with e | e <;> rw [e]
    · exact ⟨δ, ⟨le_rfl, by linarith⟩, rfl⟩
    · exact ⟨-δ + 2 * Real.pi, ⟨by linarith, by linarith⟩, hper _⟩
  have hres := T.segValue_resolution 0 (φ := φ) (η := η) hv hδ
    (τ := fun u => (z u).1) (ρ := fun u => ε * b (z u)) (w := fun u => (z u).2)
    (continuous_fst.comp_continuousOn hzc)
    (continuousOn_const.mul (b.continuous.comp_continuousOn hzc))
    (continuous_snd.comp_continuousOn hzc)
    (by rw [hz, b.one_of_mem_closedBall (mem_closedBall_self (half_pos hr).le)]; linarith)
    (by rw [hzero _ (by rw [abs_neg, abs_of_pos hδ]) ⟨le_rfl, by linarith⟩, mul_zero])
    (by rw [hzero _ (abs_of_pos hδ) ⟨by linarith, le_rfl⟩, mul_zero])
    (by rw [hz]; rfl) fun u hu hu0 => (hnear u hu).2 hu0
  rw [hP] at hPone
  rw [hN] at hNone
  simp only [neg_mul, Complex.ofReal_neg, ← sub_eq_add_neg] at hNone
  rw [← hres, mul_right_comm, hPone, one_mul] at hNone
  exact hNone

/-- **All components are carried off the knot with values different from one.** -/
theorem exists_diffeomorph_segValue_ne_one [PathConnectedSpace M] {n : ℕ}
    {C : Link (𝓡 3) M n} (TC : Tube C) (oM : Manifold.Orientation (𝓡 3) M) {A : Type*}
    [CommGroup A] (φ : FundamentalGroup K.complement (T.basePoint 0) →* A)
    (η : ∀ y : K.complement, Path (T.basePoint 0) y) (hμ : φ (T.meridianClass 0) ≠ 1) :
    ∃ Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, oM.Preserves oM Ψ ∧
      ∃ h : ∀ j t, Ψ (C j t) ∈ K.complement, ∀ j,
        segValue φ η (fun t => (⟨Ψ (C j t), h j t⟩ : K.complement)) 0 (2 * Real.pi) ≠ 1 := by
  classical
  have key : ∀ S : Finset (Fin n), ∃ Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, oM.Preserves oM Ψ ∧
      ∃ h : ∀ j t, Ψ (C j t) ∈ K.complement, ∀ j ∈ S,
        segValue φ η (fun t => (⟨Ψ (C j t), h j t⟩ : K.complement)) 0 (2 * Real.pi) ≠ 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨Ψ, ho, h⟩ := T.exists_diffeomorph_core_mem_complement C oM
      exact ⟨Ψ, ho, h, by simp⟩
    | insert i S hi ih =>
      obtain ⟨Ψ, ho, h, hval⟩ := ih
      set U : TopologicalSpace.Opens M := C.complementOf (Finset.univ.erase i)
      have hU : ∀ {x}, x ∈ U ↔ ∀ j, j ≠ i → ∀ t, C j t ≠ x := fun {x} => by
        rw [C.mem_complementOf]
        exact ⟨fun H j hj => H j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩),
          fun H j hj => H j (Finset.ne_of_mem_erase hj)⟩
      obtain ⟨Φ, hΦo, hΦX, hΦh, hΦv⟩ := T.exists_diffeomorph_crossing oM
        ((C.component i).map Ψ Ψ.contMDiff Ψ.injective
          fun x => (Ψ.mfderivToContinuousLinearEquiv (by simp) x).injective)
        (X := (Ψ '' U)ᶜ) (Ψ.toHomeomorph.isOpenMap _ U.isOpen).isClosed_compl
        (fun t => not_not.2 ⟨Ψ.symm (K 0 t), hU.2 fun j _ s e => (K.mem_complement _).1 (h j s)
          0 t (by rw [e, Ψ.apply_symm_apply]), Ψ.apply_symm_apply _⟩)
        (fun t => not_not.2 ⟨C i t, hU.2 fun j hj s e => hj (C.injective e).1, rfl⟩)
        (by
          rw [compl_compl]
          exact (TC.isPathConnected_complementOf _).isConnected.isPreconnected.image _
            Ψ.continuous.continuousOn)
        φ η hμ
      have hfix : ∀ j, j ≠ i → ∀ t, Φ (Ψ (C j t)) = Ψ (C j t) := fun j hj t =>
        hΦX _ fun ⟨x, hx, e⟩ => hU.1 hx j hj t (Ψ.injective e).symm
      have hmem : ∀ j t, (Ψ.trans Φ) (C j t) ∈ K.complement := fun j t => by
        show Φ (Ψ (C j t)) ∈ K.complement
        by_cases hj : j = i
        · subst hj
          exact hΦh t
        · rw [hfix j hj t]
          exact h j t
      refine ⟨Ψ.trans Φ, hΦo.comp ho (Φ.contMDiff.mdifferentiable (by simp))
        (Ψ.contMDiff.mdifferentiable (by simp)), hmem, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hjS
      · exact hΦv
      · have hji : j ≠ i := fun e => hi (e ▸ hjS)
        convert hval j hjS using 3
        exact Subtype.ext (hfix j hji _)
  obtain ⟨Ψ, ho, h, hval⟩ := key Finset.univ
  exact ⟨Ψ, ho, h, fun j => hval j (Finset.mem_univ j)⟩

end Knot.Tube

end
