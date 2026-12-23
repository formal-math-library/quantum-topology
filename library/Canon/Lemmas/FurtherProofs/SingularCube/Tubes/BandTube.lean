/-
A solid torus round a component of a link which reaches another strand along a band.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.CircleTube
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.StillTubes
import Canon.Lemmas.FurtherProofs.SingularCube.Tubes.BandCoordinates

/-!
# Solid tori along a band

A flat band stands on a component of a link.  There is a thin solid torus round the component which
has the coordinates of the band at its foot.  It is stretched along the band, so that it reaches the
other strand.

## Main results

* `FurtherProofs.SingularCube.exists_thinTube`
* `FurtherProofs.SingularCube.exists_bandTube`
-/

open Function Manifold Metric Set Filter
open scoped ContDiff Manifold Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.SingularCube

section Surjective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {w f : M → ℂ}
  {x : M}

/-- Simple zeros are preserved by factors and conjugation. -/
private theorem surjective_mfderiv_of_isConformalAt (h : IsConformalAt I w f x)
    (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x) (h0 : f x = 0)
    (hs : Surjective (mfderiv I 𝓘(ℝ, ℂ) f x)) : Surjective (mfderiv I 𝓘(ℝ, ℂ) w x) := by
  obtain ⟨a, ha, ha0, h1⟩ := h
  have key {g : M → ℂ} (hg : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g x) (hg0 : g x = 0)
      (hgs : Surjective (mfderiv I 𝓘(ℝ, ℂ) g x)) (h2 : ∀ᶠ y in 𝓝 x, w y = a y * g y) :
      Surjective (mfderiv I 𝓘(ℝ, ℂ) w x) := by
    have h3 := ((ha.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt.mul
      (hg.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [Filter.EventuallyEq.mfderiv_eq (f := a * g) h2, h3]
    intro (q : ℂ)
    obtain ⟨v, hv⟩ := hgs ((a x)⁻¹ * q : ℂ)
    refine ⟨v, ?_⟩
    have h4 (D D' : E →L[ℝ] ℂ) (z : ℂ) (v : E) : (z • D + (0 : ℂ) • D') v = z * D v := by simp
    rw [hg0]
    refine (h4 _ _ _ v).trans ((congrArg (fun z : ℂ => a x * z) hv).trans ?_)
    exact mul_inv_cancel_left₀ ha0 q
  rcases h1 with h1 | h1
  · exact key hf h0 hs h1
  · refine key (contMDiffAt_complex_conj hf) (by simp [h0]) ?_ h1
    have h2 := (Complex.conjCLE.toContinuousLinearMap.hasMFDerivAt.comp x
      (hf.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    intro (q : ℂ)
    obtain ⟨v, hv⟩ := hs (conj q : ℂ)
    exact ⟨v, (congrArg (fun L : E →L[ℝ] ℂ => L v) h2).trans
      ((congrArg (fun z : ℂ => conj z) hv).trans (Complex.conj_conj q))⟩

end Surjective

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {U S O : Set M} {c : Circle → M} {β : ℂ × ℝ → M} {f : M → ℂ}

/-- **A thin solid torus** round the component on which the band stands, with the coordinates of
the band at its foot. -/
theorem exists_thinTube (hc : IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ c) (hβ : IsBand U S β)
    (hcS : range c ⊆ S) (hcβ : ∀ z ∈ bandRegion, β (z, 0) ∈ range c ↔ z.re = 1)
    (hf : IsEquation (𝓡 3) S f)
    (hfβ : ∀ y : ℝ, |y| ≤ 7 / 2 → IsConformalAt 𝓘(ℝ, ℂ × ℝ) (f ∘ β)
      (fun p => (⟨p.1.re - 1, p.2⟩ : ℂ)) (⟨1, y⟩, 0)) (hO : IsOpen O) (hcO : range c ⊆ O) :
    ∃ r > 0, ∀ ε > 0, ∃ (δ : ℝ) (τ : Circle × ℂ → M), 0 < δ ∧ δ ≤ 1 / 8 ∧
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ ∧ Injective τ ∧ range τ ⊆ O ∧
      (range fun a => τ (a, 0)) = range c ∧
      (∀ x, IsConformalAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (f ∘ τ) Prod.snd x) ∧
      (∀ (θ : ℝ) (v : ℂ), |θ| ≤ r → ∃ y : ℝ, |y| < 25 / 8 ∧ τ (Circle.exp θ, v) =
        β (⟨1 + δ / √(1 + ‖v‖ ^ 2) * v.re, y⟩, δ / √(1 + ‖v‖ ^ 2) * v.im)) ∧
      (∀ (x : Circle × ℂ) (p : ℂ × ℝ), τ x = β p → -(1 / 4) ≤ p.1.re → p.1.re ≤ 1 →
        |p.1.im| ≤ 7 / 2 → |p.2| ≤ 1 / 4 → p.1.re = 1 + δ / √(1 + ‖x.2‖ ^ 2) * x.2.re) ∧
      ∀ t y : ℝ, 0 ≤ t → |y| ≤ 3 → ∃ θ : ℝ, |θ| < ε ∧ τ (Circle.exp θ, -t) =
        β (⟨1 - δ / √(1 + t ^ 2) * t, y⟩, 0) := by
  have hcβ' (p : ℂ × ℝ) (h1 : p.1 ∈ bandRegion) (h2 : |p.2| < 1 / 2) :
      β p ∈ range c ↔ p.1.re = 1 ∧ p.2 = 0 := by
    constructor
    · intro h
      have h3 := ((hβ.mem_iff h1 h2).1 (hcS h)).2
      have h4 : p = (p.1, 0) := Prod.ext rfl h3
      rw [h4] at h
      exact ⟨(hcβ _ h1).1 h, h3⟩
    · rintro ⟨h3, h4⟩
      have h5 : p = (p.1, 0) := Prod.ext rfl h4
      rw [h5]
      exact (hcβ _ h1).2 h3
  obtain ⟨r, hr, hcε⟩ := exists_circle_of_band hc hβ.isLocalDiffeomorph hβ.injective hcβ'
  obtain ⟨w, hw, hwf, δ₁, hδ₁, hwβ⟩ := exists_equation_eq_across hβ.isLocalDiffeomorph hβ.injective
    hf.contMDiff hfβ
  refine ⟨r, hr, fun ε hε => ?_⟩
  obtain ⟨c', g, hc', hcc', hg, hgc, hcr, hc3⟩ := hcε ε hε
  -- the coordinates
  let Θ : M → Circle × ℂ := fun y => (PlanarDomain.dir (g y), w y)
  have hc'S (a : Circle) : c' a ∈ S := hcS (hcc' ▸ mem_range_self a)
  have hwc (a : Circle) : w (c' a) = 0 :=
    (hwf _).eq_zero_iff.2 ((hf.eq_zero_iff _).2 (hc'S a))
  have hdir (a : Circle) : PlanarDomain.dir (g (c' a)) = a := by
    have h1 := PlanarDomain.dir_mul_coe one_pos a
    rwa [Complex.ofReal_one, one_mul, ← hgc a] at h1
  have hΘc (a : Circle) : Θ (c' a) = (a, 0) := Prod.ext (hdir a) (hwc a)
  have hΘ (a : Circle) : IsLocalDiffeomorphAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ Θ (c' a) :=
    isLocalDiffeomorphAt_prodMk hc' hw hwc ((hg.continuous.continuousAt.eventually_ne (by
      rw [hgc]
      exact a.coe_ne_zero)).mono fun y hy => (PlanarDomain.contMDiffAt_dir hy).comp y (hg y)) hdir
      (surjective_mfderiv_of_isConformalAt (hwf _) (hf.contMDiff _) ((hf.eq_zero_iff _).2 (hc'S a))
        (hf.surjective _ (hc'S a)))
  have hΘi : InjOn Θ (range c') := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    rw [hΘc, hΘc] at h
    exact congrArg c' (Prod.ext_iff.1 h).1
  -- the neighbourhood
  have hβc := hβ.isLocalDiffeomorph.contMDiff.continuous
  let δ₂ := min δ₁ (1 / 8)
  have hδ₂ : 0 < δ₂ := by positivity
  let N : Set (ℂ × ℝ) := {p | |p.1.re - 1| < δ₂ ∧ |p.1.im| < 25 / 8 ∧ |p.2| < δ₂}
  have hN : IsOpen N := .and (isOpen_lt (by fun_prop) continuous_const)
    (.and (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt (by fun_prop) continuous_const))
  let C : Set (ℂ × ℝ) := (Icc (-(1 / 4)) 1 ×ℂ Icc (-(7 / 2)) (7 / 2)) ×ˢ Icc (-(1 / 4)) (1 / 4) ∩
    ({p | δ₂ ≤ |p.1.re - 1|} ∪ {p | δ₂ ≤ |p.2|})
  have hC : IsCompact C := ((isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const (by fun_prop)).union
      (isClosed_le continuous_const (by fun_prop)))
  let W : Set M := {y | g y ≠ 0 ∧ PlanarDomain.dir (g y) ∉ Circle.exp '' Icc (-r) r}
  have hW : IsOpen W := by
    have h1 : IsOpen ({z : ℂ | z ≠ 0} ∩ PlanarDomain.dir ⁻¹' (Circle.exp '' Icc (-r) r)ᶜ) :=
      ContinuousOn.isOpen_inter_preimage
        (fun z hz => (PlanarDomain.contMDiffAt_dir hz).continuousAt.continuousWithinAt) isOpen_ne
        (isCompact_Icc.image Circle.exp.continuous).isClosed.isOpen_compl
    exact h1.preimage hg.continuous
  obtain ⟨V, hV, hcV, hVO, hVi, δ₀, hδ₀, hτ⟩ := exists_tube_of_coordinates
    (O := O ∩ (β '' C)ᶜ ∩ (β '' N ∪ W)) (isCompact_range hc'.continuous) (forall_mem_range.2 hΘ) hΘi
    (fun a => ⟨c' a, mem_range_self a, hΘc a⟩)
    ((hO.inter (hC.image hβc).isClosed.isOpen_compl).inter
      ((hβ.isLocalDiffeomorph.isOpenMap N hN).union hW)) (by
      rintro _ ⟨a, rfl⟩
      refine ⟨⟨hcO (hcc' ▸ mem_range_self a), ?_⟩, ?_⟩
      · rintro ⟨p, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
        have h6 := (hcβ' p ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1],
          by linarith [h2.2]⟩ ((abs_le.2 h3).trans_lt (by norm_num))).1
            (h5 ▸ hcc' ▸ mem_range_self a)
        rcases h4 with h4 | h4
        · exact hδ₂.not_ge (h4.trans_eq (by rw [h6.1, sub_self, abs_zero]))
        · exact hδ₂.not_ge (h4.trans_eq (by rw [h6.2, abs_zero]))
      · by_cases h : a ∈ Circle.exp '' Icc (-r) r
        · obtain ⟨θ, hθ, rfl⟩ := h
          obtain ⟨y, hy, h1⟩ := hcr θ (abs_le.2 hθ)
          exact .inl ⟨(⟨1, y⟩, 0), ⟨by simpa using hδ₂, hy, by simpa using hδ₂⟩, h1.symm⟩
        · exact .inr ⟨by rw [hgc]; exact a.coe_ne_zero, by rwa [hdir]⟩)
  -- the part of the band which lies in the solid torus
  obtain ⟨δ₃, hδ₃, hδQ⟩ : ∃ δ₃ > 0, ∀ t y : ℝ, |t| ≤ δ₃ → |y| ≤ 3 → β (⟨1 - t, y⟩, 0) ∈ V ∧
      ∃ θ : ℝ, |θ| < ε ∧ PlanarDomain.dir (g (β (⟨1 - t, y⟩, 0))) = Circle.exp θ := by
    have h1 : IsOpen (V ∩ g ⁻¹' ({z : ℂ | z ≠ 0} ∩
        PlanarDomain.dir ⁻¹' (Circle.exp '' Ioo (-ε) ε))) :=
      hV.inter ((ContinuousOn.isOpen_inter_preimage
        (fun z hz => (PlanarDomain.contMDiffAt_dir hz).continuousAt.continuousWithinAt) isOpen_ne
        ((isLocalDiffeomorph_circleExp (n := ∞)).isOpenMap _ isOpen_Ioo)).preimage hg.continuous)
    obtain ⟨δ₃, hδ₃, h2⟩ := ((isCompact_Icc (a := (-3 : ℝ)) (b := 3)).image
      (f := fun y : ℝ => ((⟨1, y⟩, 0) : ℂ × ℝ)) (by
        simp only [Complex.mk_eq_add_mul_I]
        fun_prop)).exists_cthickening_subset_open (h1.preimage hβc) (by
          rintro _ ⟨y, hy, rfl⟩
          obtain ⟨θ, hθ, h2⟩ := hc3 y (abs_le.2 hy)
          rw [mem_preimage, ← h2]
          exact ⟨hcV (mem_range_self _), by rw [hgc]; exact Circle.coe_ne_zero _, θ, abs_lt.1 hθ,
            (hdir _).symm⟩)
    refine ⟨δ₃, hδ₃, fun t y ht hy => ?_⟩
    obtain ⟨h4, -, θ, hθ, h5⟩ := h2 (mem_cthickening_of_dist_le (⟨1 - t, y⟩, 0) (⟨1, y⟩, 0) δ₃ _
      ⟨y, abs_le.1 hy, rfl⟩ (max_le ((Complex.dist_of_im_eq (z := ⟨1 - t, y⟩) (w := ⟨1, y⟩)
        rfl).trans_le (by simpa [Real.dist_eq] using ht)) (by simpa using hδ₃.le)))
    exact ⟨h4, θ, abs_lt.2 hθ, h5.symm⟩
  let δ := min δ₀ (min δ₂ δ₃)
  have hδ : 0 < δ := by positivity
  have hδ8 : δ ≤ 1 / 8 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨τ, hτ, hτi, hτV, hΘτ⟩ := hτ δ hδ (min_le_left _ _)
  have hs (v : ℂ) : 0 < δ / √(1 + ‖v‖ ^ 2) := by positivity
  have hwτ (x : Circle × ℂ) : w (τ x) = ((δ / √(1 + ‖x.2‖ ^ 2) : ℝ) : ℂ) * x.2 := by
    have h1 : w (τ x) = (δ / √(1 + ‖x.2‖ ^ 2)) • x.2 := congrArg Prod.snd (hΘτ x)
    rw [h1, Complex.real_smul]
  have hgτ (x : Circle × ℂ) : PlanarDomain.dir (g (τ x)) = x.1 := congrArg Prod.fst (hΘτ x)
  have h0 (a : Circle) : τ (a, 0) = c' a :=
    hVi (hτV (mem_range_self _)) (hcV (mem_range_self _)) (by rw [hΘτ, hΘc]; simp)
  refine ⟨δ, τ, hδ, hδ8, hτ, hτi, fun y hy => (hVO (hτV hy)).1.1, ?_, fun x => ?_, fun θ v hθ => ?_,
    fun x p hx h1 h2 h3 h4 => ?_, fun t y ht hy => ?_⟩
  · rw [show (fun a => τ (a, 0)) = c' from funext h0, hcc']
  · have h1 : ContDiff ℝ ∞ fun z : ℂ => ((δ / √(1 + ‖z‖ ^ 2) : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.div
        ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun z => by positivity)
        fun z => by positivity)
    exact ((hwf _).symm.comp hτ.contMDiff).trans ⟨fun y => ((δ / √(1 + ‖y.2‖ ^ 2) : ℝ) : ℂ),
      .of_forall fun y => h1.contMDiff.contMDiffAt.comp y contMDiffAt_snd,
      Complex.ofReal_ne_zero.2 (hs _).ne', .inl (.of_forall hwτ)⟩
  · rcases (hVO (hτV (mem_range_self (Circle.exp θ, v)))).2 with ⟨p, ⟨h1, h2, h3⟩, h4⟩ | h1
    · refine ⟨p.1.im, h2, ?_⟩
      have h5 := hwβ p (h1.le.trans (min_le_left _ _)) (h2.le.trans (by norm_num))
        (h3.le.trans (min_le_left _ _))
      rw [h4, hwτ] at h5
      have h6 := congrArg Complex.re h5
      have h7 := congrArg Complex.im h5
      simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h6 h7
      rw [h6, h7, add_sub_cancel, ← h4]
    · exact absurd ⟨θ, abs_le.1 hθ, rfl⟩ (hgτ (Circle.exp θ, v) ▸ h1.2)
  · have h5 : ¬ (δ₂ ≤ |p.1.re - 1| ∨ δ₂ ≤ |p.2|) := fun h =>
      (hVO (hτV (mem_range_self x))).1.2 ⟨p, ⟨⟨⟨⟨h1, h2⟩, abs_le.1 h3⟩, abs_le.1 h4⟩, h⟩, hx.symm⟩
    rw [not_or, not_le, not_le] at h5
    have h6 := congrArg Complex.re (hwβ p (h5.1.le.trans (min_le_left _ _)) h3
      (h5.2.le.trans (min_le_left _ _)))
    rw [← hx, hwτ, Complex.re_ofReal_mul] at h6
    rw [h6, add_sub_cancel]
  · have h3 : |δ / √(1 + t ^ 2) * t| ≤ δ := by
      rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div]
      exact div_le_of_le_mul₀ (by positivity) hδ.le
        (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by linarith)) hδ.le)
    obtain ⟨h1, θ, hθ, h2⟩ := hδQ _ y (h3.trans ((min_le_right _ _).trans (min_le_right _ _))) hy
    refine ⟨θ, hθ, hVi (hτV (mem_range_self _)) h1 (Prod.ext ((hgτ _).trans h2.symm) ?_)⟩
    have h4 := hwβ (⟨1 - δ / √(1 + t ^ 2) * t, y⟩, 0) (by
      rw [sub_sub_cancel_left, abs_neg]
      exact h3.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
      (hy.trans (by norm_num)) (by simpa using hδ₁.le)
    refine (hwτ _).trans (Eq.trans ?_ h4.symm)
    refine Complex.ext ?_ ?_ <;> simp

/-- The lines of a band, across the strands. -/
private def level : (ℝ × ℝ × ℝ) ≃L[ℝ] ℂ × ℝ := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun p => (⟨p.1, p.2.1⟩, p.2.2)
    invFun := fun q => (q.1.re, q.1.im, q.2)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => Prod.ext (Complex.ext (by simp) (by simp)) rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private theorem depth_lt {δ s t : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (hst : s < t) :
    δ / √(1 + s ^ 2) * s < δ / √(1 + t ^ 2) * t := by
  have h1 : 0 < √(1 + s ^ 2) := by positivity
  have h2 : 0 < √(1 + t ^ 2) := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ h1 h2, mul_assoc, mul_assoc]
  refine mul_lt_mul_of_pos_left
    (lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (hs.trans hst.le) h1.le) ?_) hδ
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith [pow_lt_pow_left₀ hst hs two_ne_zero]

private theorem depth_le {δ t : ℝ} (hδ : 0 < δ) : δ / √(1 + t ^ 2) * t ≤ δ := by
  rw [div_mul_eq_mul_div]
  exact div_le_of_le_mul₀ (by positivity) hδ.le
    (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by linarith)) hδ.le)

variable {P : Set M}

/-- **A solid torus which reaches the other strand** along the band. -/
theorem exists_bandTube (hc : IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ c) (hβ : IsBand U S β)
    (hcS : range c ⊆ S) (hcβ : ∀ z ∈ bandRegion, β (z, 0) ∈ range c ↔ z.re = 1)
    (hf : IsEquation (𝓡 3) S f)
    (hfβ : ∀ y : ℝ, |y| ≤ 7 / 2 → IsConformalAt 𝓘(ℝ, ℂ × ℝ) (f ∘ β)
      (fun p => (⟨p.1.re - 1, p.2⟩ : ℂ)) (⟨1, y⟩, 0)) (hP : IsOpen P) (hcP : range c ⊆ P)
    (hβP : β '' (closure bandRegion ×ˢ Icc (-1 / 2) (1 / 2)) ⊆ P) (hO : IsOpen O)
    (hcO : range c ⊆ O) :
    ∃ r > 0, ∀ ε > 0, ∃ Ψ : Circle × ℂ → M,
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ ∧ Injective Ψ ∧ range Ψ ⊆ P ∧
      (range fun a => Ψ (a, 0)) = range c ∧ Ψ '' {x | ‖x.2‖ ≤ 1} ⊆ O ∧
      (∀ a, IsConformalAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (f ∘ Ψ) Prod.snd (a, 0)) ∧
      (∀ x, ‖x.2‖ ≤ 1 → Ψ x ∈ S → x.2 = 0) ∧
      (∀ (θ : ℝ) (v : ℂ), |θ| ≤ r → v.re < 0 → Ψ (Circle.exp θ, v) ∈ range β ∧
        (Ψ (Circle.exp θ, v) ∈ S ↔ v = -Real.exp (1 / 2))) ∧
      ∀ z ∈ bandCore, ∃ θ s : ℝ, |θ| < ε ∧ 0 ≤ s ∧ s ≤ Real.exp (1 / 2) ∧
        Ψ (Circle.exp θ, -s) = β (z, 0) := by
  obtain ⟨r, hr, hT⟩ := exists_thinTube hc hβ hcS hcβ hf hfβ (hO.inter hP) (subset_inter hcO hcP)
  refine ⟨r, hr, fun ε hε => ?_⟩
  obtain ⟨δ, τ, hδ, hδ8, hτ, hτi, hτO, hτc, hτf, hτr, hτβ, hτ3⟩ := hT ε hε
  let ρ : ℝ → ℝ := fun t => δ / √(1 + t ^ 2) * t
  set e := Real.exp (1 / 2)
  have he : 1 < e := Real.one_lt_exp_iff.2 (by norm_num)
  have hρm : StrictMonoOn ρ (Ici 0) := fun s hs t _ hst => depth_lt hδ hs hst
  have hρe : ρ 1 < ρ e := depth_lt hδ zero_le_one he
  have hρδ (t : ℝ) : ρ t ≤ δ := depth_le hδ
  have hρ1 : 0 < ρ 1 := by positivity
  have hρ8 := (hρδ e).trans hδ8
  obtain ⟨L, hL, hL', hLa, hLb, hLe⟩ := SmoothReparam.exists_contDiff_deriv_pos_apply_eq_of_mem
    (a := -(1 / 4)) (b := 1 - ρ 1) (p := 1 - ρ e) (q := 0) (by linarith) (by linarith)
    (by norm_num) (by linarith)
  have hLm := strictMono_of_deriv_pos hL'
  let ψ₁ : ContDiffBump (0 : ℝ) := ⟨25 / 8, 7 / 2, by norm_num, by norm_num⟩
  let ψ₂ : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let q : ℝ × ℝ × ℝ → M := β ∘ level
  obtain ⟨F, hF, hFq⟩ := exists_diffeomorph_stretch (I := 𝓡 3) (q := q) (fun p =>
    IsLocalDiffeomorphAt.comp _ _ (level.toDiffeomorph.isLocalDiffeomorph p)
      (hβ.isLocalDiffeomorph _)) (hβ.injective.comp level.injective) hL hL' (by linarith) hLa hLb
    (χ := fun n => ψ₁ n.1 * ψ₂ n.2) ((ψ₁.contDiff.comp contDiff_fst).mul
      (ψ₂.contDiff.comp contDiff_snd)) (fun n => ⟨mul_nonneg ψ₁.nonneg ψ₂.nonneg,
        mul_le_one₀ ψ₁.le_one ψ₂.nonneg ψ₂.le_one⟩)
    ((isCompact_closedBall 0 (7 / 2)).prod (isCompact_closedBall 0 (1 / 4))) fun n hn => by
      rcases not_and_or.1 hn with h | h
      · exact mul_eq_zero_of_left (ψ₁.zero_of_le_dist (not_le.1 h).le) _
      · exact mul_eq_zero_of_right _ (ψ₂.zero_of_le_dist (not_le.1 h).le)
  have hFβ {t y h : ℝ} (hy : |y| ≤ 25 / 8) (hh : |h| ≤ 1 / 8) :
      F (β (⟨t, y⟩, h)) = β (⟨L t, y⟩, h) := by
    have h1 := hFq t (y, h)
    rwa [ψ₁.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy),
      ψ₂.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hh), one_mul, one_mul,
      add_sub_cancel] at h1
  -- nothing moves near the component
  have hF1 (x : Circle × ℂ) (hx : ‖x.2‖ ≤ 1) : F (τ x) = τ x := by
    by_cases h : τ x ∈ q '' (Icc (-(1 / 4)) (1 - ρ 1) ×ˢ closedBall 0 (7 / 2) ×ˢ
      closedBall 0 (1 / 4))
    · obtain ⟨⟨t, y, h⟩, ⟨ht, hy, hh⟩, h1⟩ := h
      have h2 : t = 1 + δ / √(1 + ‖x.2‖ ^ 2) * x.2.re := hτβ x (⟨t, y⟩, h) h1.symm ht.1
        (ht.2.trans (by linarith)) (mem_closedBall_zero_iff.1 hy) (mem_closedBall_zero_iff.1 hh)
      have h3 : 1 - ρ 1 ≤ t := by
        have h4 : ρ ‖x.2‖ ≤ ρ 1 := hx.eq_or_lt.elim (fun h => h ▸ le_rfl)
          fun h => (depth_lt hδ (norm_nonneg _) h).le
        have h5 : -(δ / √(1 + ‖x.2‖ ^ 2) * x.2.re) ≤ ρ ‖x.2‖ := by
          rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
            (by positivity)
        linarith
      rw [← h1, hFq, hLb t h3, sub_self, mul_zero, add_zero]
    · exact hF _ h
  refine ⟨F ∘ τ, fun x => IsLocalDiffeomorphAt.comp _ _ (hτ x) (F.isLocalDiffeomorph _),
    F.injective.comp hτi, ?_, ?_, ?_, fun a => ?_, fun x hx h => ?_, fun θ v hθ hv => ?_,
    fun z hz => ?_⟩
  · rintro _ ⟨x, rfl⟩
    by_cases h : τ x ∈ q '' (Icc (-(1 / 4)) (1 - ρ 1) ×ˢ closedBall 0 (7 / 2) ×ˢ
      closedBall 0 (1 / 4))
    · obtain ⟨⟨t, y, h⟩, ⟨ht, hy, hh⟩, h1⟩ := h
      have hy : |y| ≤ 7 / 2 := mem_closedBall_zero_iff.1 hy
      have hh : |h| ≤ 1 / 4 := mem_closedBall_zero_iff.1 hh
      obtain ⟨s, hs, h2⟩ : ∃ s ∈ Icc (-(1 / 4)) (1 - ρ 1), F (q (t, y, h)) = q (s, y, h) :=
        ⟨_, (convex_Icc _ _).add_smul_sub_mem ht ⟨(hLa _ le_rfl).symm.trans_le (hLm.monotone ht.1),
          (hLm.monotone ht.2).trans_eq (hLb _ le_rfl)⟩ ⟨mul_nonneg ψ₁.nonneg ψ₂.nonneg,
            mul_le_one₀ ψ₁.le_one ψ₂.nonneg ψ₂.le_one⟩, hFq t (y, h)⟩
      rw [comp_apply, ← h1, h2]
      rw [abs_le] at hy hh
      exact hβP ⟨(⟨s, y⟩, h), ⟨subset_closure ⟨⟨(by linarith [hs.1] : -1 / 2 < s),
        (by linarith [hs.2] : s < 3 / 2)⟩, (by linarith : -4 < y), (by linarith : y < 4)⟩,
        (by linarith : -1 / 2 ≤ h), (by linarith : h ≤ 1 / 2)⟩, rfl⟩
    · rw [comp_apply, hF _ h]
      exact (hτO (mem_range_self x)).2
  · rw [← hτc]
    exact congrArg range (funext fun a => hF1 (a, 0) (by simp))
  · rintro _ ⟨x, hx, rfl⟩
    rw [comp_apply, hF1 x hx]
    exact (hτO (mem_range_self x)).1
  · have h1 : IsOpen {x : Circle × ℂ | ‖x.2‖ < 1} := isOpen_lt (by fun_prop) continuous_const
    refine .trans ⟨fun _ => 1, .of_forall fun _ => contMDiffAt_const, one_ne_zero, .inl ?_⟩
      (hτf (a, 0))
    filter_upwards [h1.mem_nhds (x := (a, 0)) (by simp)] with x hx
    rw [one_mul, comp_apply, comp_apply, comp_apply, hF1 x (le_of_lt hx)]
  · rw [comp_apply, hF1 x hx, ← hf.eq_zero_iff] at h
    exact (hτf x).eq_zero_iff.1 h
  · obtain ⟨y, hy, h1⟩ := hτr θ v hθ
    have h2 : 0 < δ / √(1 + ‖v‖ ^ 2) := by positivity
    have h3 {b : ℝ} (hb : |b| ≤ ‖v‖) : |δ / √(1 + ‖v‖ ^ 2) * b| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos h2]
      exact (mul_le_mul_of_nonneg_left hb h2.le).trans ((hρδ _).trans hδ8)
    have h4 := h3 (Complex.abs_im_le_norm v)
    have h5 := (abs_le.1 (h3 (Complex.abs_re_le_norm v))).1
    have h6 := mul_neg_of_pos_of_neg h2 hv
    have hL0 : L (-(1 / 4)) = -(1 / 4) := hLa _ le_rfl
    have hL1 : L 1 = 1 := hLb _ (by linarith)
    have h7 := hLm (show -(1 / 4) < 1 + δ / √(1 + ‖v‖ ^ 2) * v.re by linarith)
    have h8 := hLm (show 1 + δ / √(1 + ‖v‖ ^ 2) * v.re < 1 by linarith)
    rw [hL0] at h7
    rw [hL1] at h8
    rw [comp_apply, h1, hFβ hy.le h4]
    refine ⟨mem_range_self _, ?_⟩
    rw [hβ.mem_iff ⟨⟨by linarith, by linarith⟩, by linarith [(abs_lt.1 hy).1],
      by linarith [(abs_lt.1 hy).2]⟩ (h4.trans_lt (by norm_num))]
    constructor
    · rintro ⟨h9, h10⟩
      have h11 := hLm.injective ((h9.resolve_right h8.ne).trans hLe.symm)
      have h12 : v.im = 0 := (mul_eq_zero.1 h10).resolve_left h2.ne'
      have h13 : -v.re = ‖v‖ := by rw [← Complex.abs_re_eq_norm.2 h12, abs_of_neg hv]
      have h14 : ρ ‖v‖ = ρ e := by
        have h14 : ρ ‖v‖ = -(δ / √(1 + ‖v‖ ^ 2) * v.re) := by rw [← mul_neg, h13]
        linarith
      have h15 := hρm.injOn (norm_nonneg v) (zero_le_one.trans he.le) h14
      exact Complex.ext (by simp; linarith) (by simpa using h12)
    · rintro rfl
      have h9 : ‖-(e : ℂ)‖ = e := by
        rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans he.le)]
      have h10 : 1 + δ / √(1 + e ^ 2) * (-(e : ℂ)).re = 1 - ρ e := by simp [ρ, sub_eq_add_neg]
      exact ⟨.inl (by rw [h9, h10, hLe]), by simp⟩
  · have hL1 : L 1 = 1 := hLb _ (by linarith)
    obtain ⟨x, hx, hxz⟩ := intermediate_value_Icc (a := 1 - ρ e) (b := 1) (by linarith)
      hL.continuous.continuousOn (by rw [hLe, hL1]; exact hz.1)
    have hρc : Continuous ρ :=
      (continuous_const.div (by fun_prop) fun t => by positivity).mul continuous_id
    obtain ⟨s, hs, hsx⟩ := intermediate_value_Icc (zero_le_one.trans he.le) hρc.continuousOn
      (show 1 - x ∈ Icc (ρ 0) (ρ e) from ⟨by simp [ρ]; linarith [hx.2], by linarith [hx.1]⟩)
    obtain ⟨θ, hθ, h1⟩ := hτ3 s z.im hs.1 (abs_le.2 hz.2)
    refine ⟨θ, s, hθ, hs.1, hs.2, ?_⟩
    have h2 : 1 - δ / √(1 + s ^ 2) * s = x :=
      (congrArg (1 - ·) hsx).trans (sub_sub_cancel 1 x)
    rw [comp_apply, h1, h2, hFβ ((abs_le.2 hz.2).trans (by norm_num)) (by norm_num), hxz]

end FurtherProofs.SingularCube
