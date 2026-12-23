/-
Small motions that bring a foam into natural position.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Families
import Canon.Lemmas.FoamCategories.SpaceFoam.Motion
import Canon.Lemmas.FoamCategories.SpaceFoam.NaturalPosition
import Canon.Lemmas.FoamCategories.SpaceFoam.Seams
import Canon.Lemmas.FoamCategories.SpaceFoam.Shears
import Canon.Lemmas.FoamCategories.SpaceFoam.Transport

/-!
# Small motions into natural position

Every left-directed foam in general position is in natural position when it is seen through a small
motion of the plane.  The motion moves the points up and down, by polynomials in their real parts.

## Main results

* `FoamCat.SpaceFoam.exists_isNatural`: two foams are brought into natural position together.
-/

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace FoamCat.SpaceFoam

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {N : ℕ} {F F' : SpaceFoam ι} {φ : ℂ ≃ₜ ℂ} {w : ℂ → ℝ}
  {c : Fin 4 → ℝ} {r ρ η : ℝ}

/-! ### Motions by polynomials -/

/-- The points move up by the polynomial with the coefficients `c`, with the weight `w`. -/
def raise (w : ℂ → ℝ) (c : Fin 4 → ℝ) (z : ℂ) : ℂ := ⟨z.re, z.im + w z * cubic c z.re⟩

theorem contDiff_raise (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ fun q : (Fin 4 → ℝ) × ℂ => raise w q.1 q.2 :=
  contDiff_mk (Complex.reCLM.contDiff.comp contDiff_snd)
    ((Complex.imCLM.contDiff.comp contDiff_snd).add ((hw.comp contDiff_snd).mul contDiff_cubic))

theorem raise_zero (z : ℂ) : raise w 0 z = z := by
  simp [raise, cubic]

/-- For small polynomials these are motions of the plane. -/
theorem eventually_exists_isPlaneMotion (hw : ContDiff ℝ ∞ w) (hr : 0 < r) (hr1 : r < 1)
    (h0 : ∀ z : ℂ, r ≤ |z.re| ∨ r ≤ |z.im| → w z = 0) (hη : 0 < η) : ∀ᶠ c in 𝓝 0,
      ∃ φ : ℂ ≃ₜ ℂ, IsPlaneMotion φ ∧ ∀ z, φ z = raise w c z ∧ dist (φ z) z < η := by
  have hu : ContDiff ℝ ∞ fun q : (Fin 4 → ℝ) × ℂ => w q.2 * cubic q.1 q.2.re :=
    (hw.comp contDiff_snd).mul contDiff_cubic
  have hc0 : ∀ x, cubic 0 x = 0 := fun x => by simp [cubic]
  filter_upwards [eventually_forall_close (f := fun c z => w z * cubic c z.re) hu 0 hr
    (fun c z hz => by rw [h0 z hz, zero_mul, zero_mul])
    (lt_min hη (half_pos one_pos))] with c hc
  have hu' : ContDiff ℝ ∞ fun z : ℂ => w z * cubic c z.re :=
    hu.comp (contDiff_const.prodMk contDiff_id)
  have hL : LipschitzWith (1 / 2) fun z : ℂ => (w z * cubic c z.re) • Complex.I := by
    have h1 : LipschitzWith (1 / 2) fun z : ℂ => w z * cubic c z.re :=
      lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (hu'.differentiable (by simp)) fun z => by
        have h2 := (hc z).2.trans_le (min_le_right _ _)
        simp only [hc0, mul_zero, fderiv_fun_const, Pi.zero_apply, dist_zero_right] at h2
        exact_mod_cast h2.le
    refine LipschitzWith.of_dist_le_mul fun z z' => ?_
    rw [dist_eq_norm, ← sub_smul, norm_smul, Complex.norm_I, mul_one, ← dist_eq_norm]
    exact h1.dist_le_mul z z'
  have h2 : (1 / 2 : NNReal) < 1 := by norm_num
  have hφ : ∀ z, LipschitzPerturbation.homeomorph _ hL h2 z = raise w c z := fun z => by
    rw [LipschitzPerturbation.homeomorph_apply]
    apply Complex.ext <;> simp [raise]
  refine ⟨LipschitzPerturbation.homeomorph _ hL h2, ⟨PlaneDiffeo.isOrientedDiffeo_perturbation hL h2
    (hu'.smul contDiff_const), r, hr1, fun z hz => ?_⟩, fun z => ⟨hφ z, ?_⟩⟩
  · rw [hφ, raise, h0 z hz, zero_mul, add_zero]
  · have h3 := (hc z).1.trans_le (min_le_left _ _)
    rw [hc0, mul_zero, dist_zero_right] at h3
    rwa [LipschitzPerturbation.homeomorph_apply, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Complex.norm_I, mul_one]

/-! ### The events stay in a square -/

theorem IsLeftDirected.mem_range (hF : F.IsLeftDirected κ N) {k : ℕ} {z : ℂ} (h : F.gap k z = 0) :
    k ∈ Finset.range N := by
  rw [Finset.mem_range]
  by_contra hk
  rw [hF.outer k (.inr (not_lt.1 hk))] at h
  exact one_ne_zero h

/-- Near a point without events there are none. -/
theorem IsLeftDirected.eventually_not_isEvent [Finite ι] (hF : F.IsLeftDirected κ N) {z : ℂ}
    (h : ¬F.IsEvent z) : ∀ᶠ z' in 𝓝 z, ¬F.IsEvent z' := by
  have hc : ∀ k, Continuous (F.gap k) := fun k => (hF.smooth k).continuous
  have h1 : ∀ᶠ z' in 𝓝 z, ∀ k ∈ Finset.range N, ¬(F.gap k z' = 0 ∧ dx (F.gap k) z' = 0) :=
    (Finset.eventually_all _).2 fun k _ => (isClosed_eq (hc k) continuous_const |>.inter
      (isClosed_eq (contDiff_dx (hF.smooth k)).continuous continuous_const)).isOpen_compl.mem_nhds
        fun h1 => h (.inl ⟨k, h1⟩)
  have h2 : ∀ᶠ z' in 𝓝 z, ∀ k ∈ Finset.range N, ∀ l ∈ Finset.range N, k < l →
      ¬(F.gap k z' = 0 ∧ F.gap l z' = 0) :=
    (Finset.eventually_all _).2 fun k _ => (Finset.eventually_all _).2 fun l _ => by
      by_cases hkl : k < l
      · exact ((isClosed_eq (hc k) continuous_const |>.inter
          (isClosed_eq (hc l) continuous_const)).isOpen_compl.eventually_mem
            fun h1 => h (.inr (.inl ⟨k, l, hkl, h1⟩))).mono fun z' hz' _ => hz'
      · exact .of_forall fun _ h => (hkl h).elim
  filter_upwards [h1, h2, F.eventually_dot z] with z' h1 h2 h3
  rintro (⟨k, h4⟩ | ⟨k, l, hkl, h4⟩ | ⟨i, h4⟩)
  · exact h1 k (hF.mem_range h4.1) h4
  · exact h2 k (hF.mem_range h4.1) l (hF.mem_range h4.2) hkl h4
  · exact h (.inr (.inr ⟨i, h4.trans (h3 i h4)⟩))

/-- The events of a foam lie in a smaller square. -/
theorem IsLeftDirected.eventually_isEvent [Finite ι] (hF : F.IsLeftDirected κ N) :
    ∀ᶠ ρ : ℝ in 𝓝 1, ∀ z, F.IsEvent z → |z.re| < ρ ∧ |z.im| < ρ := by
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1) := isCompact_Icc.reProdIm isCompact_Icc
  have h : ∀ᶠ ρ : ℝ in 𝓝 1, ∀ z ∈ Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1, F.IsEvent z →
      |z.re| < ρ ∧ |z.im| < ρ := hK.eventually_forall_of_forall_eventually
    (P := fun ρ z => F.IsEvent z → |z.re| < ρ ∧ |z.im| < ρ) fun z _ => by
      by_cases hz : F.IsEvent z
      · have h1 : IsOpen {q : ℝ × ℂ | |q.2.re| < q.1 ∧ |q.2.im| < q.1} :=
          (isOpen_lt (by fun_prop) continuous_fst).and (isOpen_lt (by fun_prop) continuous_fst)
        exact (h1.eventually_mem (x := (1, z)) (hF.abs_lt_one_of_isEvent hz)).mono
          fun q hq _ => hq
      · exact ((continuous_snd.tendsto ((1 : ℝ), z)).eventually
          (hF.eventually_not_isEvent hz)).mono fun q hq h => (hq h).elim
  filter_upwards [h] with ρ hρ z hz
  obtain ⟨h1, h2⟩ := hF.abs_lt_one_of_isEvent hz
  exact hρ z ⟨abs_le.1 h1.le, abs_le.1 h2.le⟩ hz

/-- The events of nearby foams lie in the same square. -/
theorem IsLeftDirected.exists_forall_isEvent [Finite ι] (hF : F.IsLeftDirected κ N)
    (h : ∀ z, F.IsEvent z → |z.re| < ρ ∧ |z.im| < ρ) : ∃ η > 0, ∀ H : SpaceFoam ι,
      H.IsLeftDirected κ N → IsNear η F H → ∀ z, H.IsEvent z → |z.re| < ρ ∧ |z.im| < ρ := by
  have hK : IsCompact ((Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1) \ {z | |z.re| < ρ ∧ |z.im| < ρ}) :=
    (isCompact_Icc.reProdIm isCompact_Icc).diff (isOpen_square ρ)
  have hc : ∀ k, Continuous (F.gap k) := fun k => (hF.smooth k).continuous
  have h1 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ k ∈ Finset.range N, ∀ z ∈ _, ∀ y,
      dist y (F.gap k z, fderiv ℝ (F.gap k) z) < η →
        y ∈ {y : ℝ × (ℂ →L[ℝ] ℝ) | ¬(y.1 = 0 ∧ y.2 1 = 0)} :=
    (Finset.eventually_all _).2 fun k _ => eventually_forall_mem_of_isCompact hK
      ((hc k).prodMk ((hF.smooth k).continuous_fderiv (by simp)))
      ((isClosed_eq continuous_fst continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const)).isOpen_compl
      fun z hz hz' => hz.2 (h z (.inl ⟨k, hz'⟩))
  have h2 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ k ∈ Finset.range N, ∀ l ∈ Finset.range N, k < l → ∀ z ∈ _, ∀ y,
      dist y (F.gap k z, F.gap l z) < η → y ∈ {y : ℝ × ℝ | ¬(y.1 = 0 ∧ y.2 = 0)} :=
    (Finset.eventually_all _).2 fun k _ => (Finset.eventually_all _).2 fun l _ => by
      by_cases hkl : k < l
      · exact (eventually_forall_mem_of_isCompact hK ((hc k).prodMk (hc l))
          ((isClosed_eq continuous_fst continuous_const).inter
            (isClosed_eq continuous_snd continuous_const)).isOpen_compl
          fun z hz hz' => hz.2 (h z (.inr (.inl ⟨k, l, hkl, hz'⟩)))).mono fun η hη _ => hη
      · exact .of_forall fun _ h => (hkl h).elim
  have h3 := eventually_forall_mem_of_isCompact (finite_range F.dot).isCompact continuous_id
    (isOpen_square ρ) (forall_mem_range.2 fun i => h _ (.inr (.inr ⟨i, rfl⟩)))
  obtain ⟨η, ⟨h1, h2, h3⟩, hη⟩ := ((h1.and (h2.and h3)).and self_mem_nhdsWithin).exists
  refine ⟨η, hη, fun H hH hn z hz => ?_⟩
  by_contra hz'
  obtain ⟨h4, h5⟩ := hH.abs_lt_one_of_isEvent hz
  have hzK : z ∈ (Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1) \ {z | |z.re| < ρ ∧ |z.im| < ρ} :=
    ⟨⟨abs_le.1 h4.le, abs_le.1 h5.le⟩, hz'⟩
  obtain ⟨k, h6⟩ | ⟨k, l, hkl, h6⟩ | ⟨i, rfl⟩ := hz
  · exact h1 k (hH.mem_range h6.1) z hzK (H.gap k z, fderiv ℝ (H.gap k) z)
      (max_lt (hn.gap k z).1 (hn.gap k z).2) h6
  · exact h2 k (hH.mem_range h6.1) l (hH.mem_range h6.2) hkl z hzK (H.gap k z, H.gap l z)
      (max_lt (hn.gap k z).1 (hn.gap l z).1) h6
  · exact hz' (h3 _ (mem_range_self i) _ (hn.dot i))

/-! ### Almost all motions -/

/-- The equations of the events of a foam. -/
def systems (F : SpaceFoam ι) : Set ((Fin 4 → ℝ) × ℂ → ℝ × ℝ) :=
  (range fun k q => (F.gap k q.2, shearDx (F.gap k) q)) ∪
    ((fun (p : ℕ × ℕ) q => (F.gap p.1 q.2, F.gap p.2 q.2)) '' {p | p.1 < p.2} ∪
      range fun i q => (q.2.re - (F.dot i).re, q.2.im - (F.dot i).im))

theorem countable_systems [Finite ι] : F.systems.Countable :=
  (countable_range _).union (((to_countable _).image _).union (countable_range _))

theorem IsLeftDirected.isSystem (hF : F.IsLeftDirected κ N) (hG : F.IsGeneric)
    {S : (Fin 4 → ℝ) × ℂ → ℝ × ℝ} (hS : S ∈ F.systems) : IsSystem S := by
  obtain ⟨k, rfl⟩ | ⟨⟨k, l⟩, hkl, rfl⟩ | ⟨i, rfl⟩ := hS
  · exact isSystem_extremum (hF.smooth k) (hF.seam k)
  · exact isSystem_crossing (hF.smooth k) (hF.smooth l) fun z => hG.vertex k l z hkl
  · refine isSystem_crossing (f := fun z => z.re - (F.dot i).re) (g := fun z => z.im - (F.dot i).im)
      (Complex.reCLM.contDiff.sub contDiff_const) (Complex.imCLM.contDiff.sub contDiff_const)
      fun z _ _ => ?_
    have h1 : HasFDerivAt (fun z : ℂ => z.re - (F.dot i).re) Complex.reCLM z :=
      Complex.reCLM.hasFDerivAt.sub_const _
    have h2 : HasFDerivAt (fun z : ℂ => z.im - (F.dot i).im) Complex.imCLM z :=
      Complex.imCLM.hasFDerivAt.sub_const _
    simp [dx, dt, h1.fderiv, h2.fderiv]

section

variable (hF : F.IsLeftDirected κ N) (hφ : IsPlaneMotion φ) (hb : ∀ z, φ z = raise w c z)
  (hw : ∀ z : ℂ, |z.re| < ρ ∧ |z.im| < ρ → w z = 1)

include hF hφ hb hw

/-- The derivative from left to right of a gap that is seen through a motion. -/
theorem dx_comp_eq_shearDx {z : ℂ} (hz : |z.re| < ρ ∧ |z.im| < ρ) (k : ℕ) :
    dx ((F.comp φ).gap k) z = shearDx (F.gap k) (c, φ z) := by
  have h1 := (hasDerivAt_cubic c z.re).const_add z.im
  have h2 : φ z = ⟨z.re, z.im + cubic c z.re⟩ := by rw [hb, raise, hw z hz, one_mul]
  have h3 := hasDerivAt_curve (f := F.gap k) (a := id) ((hF.smooth k).differentiable (by simp) _)
    (hasDerivAt_id z.re) h1
  refine (hasDerivAt_dx (((hF.comp hφ).smooth k).differentiable (by simp) z)).unique
    ((h3.congr_of_eventuallyEq ?_).congr_deriv ?_)
  · filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hz.1] with x hx
    change F.gap k (φ ⟨x, z.im⟩) = _
    rw [hb, raise, hw ⟨x, z.im⟩ ⟨hx, hz.2⟩, one_mul]
    rfl
  · rw [one_mul, h2]
    rfl

/-- An event that is seen through a motion solves a system of equations. -/
theorem exists_systems {z : ℂ} (h : (F.comp φ).IsEvent z) (hz : |z.re| < ρ ∧ |z.im| < ρ) :
    ∃ S ∈ F.systems, S (c, φ z) = 0 := by
  obtain ⟨k, h0, h1⟩ | ⟨k, l, hkl, h0, h1⟩ | ⟨i, rfl⟩ := h
  · rw [dx_comp_eq_shearDx hF hφ hb hw hz] at h1
    exact ⟨_, .inl ⟨k, rfl⟩, Prod.ext h0 h1⟩
  · exact ⟨_, .inr (.inl ⟨(k, l), hkl, rfl⟩), Prod.ext h0 h1⟩
  · refine ⟨_, .inr (.inr ⟨i, rfl⟩), ?_⟩
    simp [SpaceFoam.comp]

end

/-- Almost all motions by polynomials bring a foam into natural position. -/
theorem IsLeftDirected.ae_isNatural [Finite ι] (hF : F.IsLeftDirected κ N) (hG : F.IsGeneric)
    (hw : ∀ z : ℂ, |z.re| < ρ ∧ |z.im| < ρ → w z = 1) : ∀ᵐ c : Fin 4 → ℝ, ∀ φ : ℂ ≃ₜ ℂ,
      IsPlaneMotion φ → (∀ z, φ z = raise w c z) →
        (∀ z, (F.comp φ).IsEvent z → |z.re| < ρ ∧ |z.im| < ρ) → (F.comp φ).IsNatural := by
  have h1 : ∀ᵐ c : Fin 4 → ℝ, ∀ k z, (F.gap k z, shearDx (F.gap k) (c, z)) = 0 →
      Function.Surjective (fderiv ℝ (fun z => (F.gap k z, shearDx (F.gap k) (c, z))) z) :=
    ae_all_iff.2 fun k => ae_surjective_of_isSystem (isSystem_extremum (hF.smooth k) (hF.seam k))
  have h2 : ∀ᵐ c : Fin 4 → ℝ, ∀ k l, k ≠ l → ∀ z, F.gap k z = 0 → F.gap l z = 0 →
      shearDx (F.gap k) (c, z) ≠ 0 := ae_all_iff.2 fun k => ae_all_iff.2 fun l => ae_all_iff.2
    fun hkl => ae_shearDx_ne_zero (hF.smooth k) (hF.smooth l) fun z h0 h1 =>
      hkl.lt_or_gt.elim (fun hkl => hG.vertex k l z hkl h0 h1) fun hkl h2 =>
        hG.vertex l k z hkl h1 h0 (by rw [mul_comm, ← h2, mul_comm])
  have h3 : ∀ᵐ c : Fin 4 → ℝ, ∀ S ∈ F.systems, ∀ S' ∈ F.systems, ∀ z z', S (c, z) = 0 →
      S' (c, z') = 0 → shearHeight (c, z) = shearHeight (c, z') → z = z' :=
    (ae_ball_iff countable_systems).2 fun S hS => (ae_ball_iff countable_systems).2 fun S' hS' =>
      ae_eq_of_shearHeight_eq (hF.isSystem hG hS) (hF.isSystem hG hS')
  filter_upwards [h1, h2, h3] with c h1 h2 h3 φ hφ hb he
  have hF' := hF.comp hφ
  refine ⟨fun k z h0 h4 h5 => ?_, fun k l z hkl h0 h4 => ?_, fun z z' hz hz' him => ?_⟩
  · have hz := he z (.inl ⟨k, h0, h4⟩)
    have h6 := h1 k (φ z) (Prod.ext h0 (by rwa [dx_comp_eq_shearDx hF hφ hb hw hz] at h4))
    have h7 : HasFDerivAt (fun z => (F.gap k z, shearDx (F.gap k) (c, z)))
        (fderiv ℝ (fun z => (F.gap k z, shearDx (F.gap k) (c, z))) (φ z)) (φ z) :=
      (((hF.smooth k).prodMk ((contDiff_shearDx (hF.smooth k)).comp
        (contDiff_const.prodMk contDiff_id))).differentiable (by simp) _).hasFDerivAt
    have h8 := h7.comp z (hφ.isOrientedDiffeo.contDiff.differentiable (by simp) z).hasFDerivAt
    have h9 := ((hF'.smooth k).differentiable (by simp) z).hasFDerivAt.prodMk
      ((contDiff_dx (hF'.smooth k)).differentiable (by simp) z).hasFDerivAt
    have h10 := h8.unique (h9.congr_of_eventuallyEq (by
      filter_upwards [(isOpen_square ρ).mem_nhds hz] with z' hz'
      exact Prod.ext rfl (dx_comp_eq_shearDx hF hφ hb hw hz' k).symm))
    have h11 : Function.Surjective ((fderiv ℝ ((F.comp φ).gap k) z).prod
        (fderiv ℝ (dx ((F.comp φ).gap k)) z)) := by
      rw [← h10]
      exact h6.comp (hφ.surjective_fderiv z)
    have h12 := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
      (f := ((fderiv ℝ ((F.comp φ).gap k) z).prod
        (fderiv ℝ (dx ((F.comp φ).gap k)) z)).toLinearMap)).2 h11
    exact one_ne_zero ((injective_iff_map_eq_zero _).1 h12 1 (Prod.ext h4 h5))
  · have hz := he z (hkl.lt_or_gt.elim (fun hkl => .inr (.inl ⟨k, l, hkl, h0, h4⟩))
      fun hkl => .inr (.inl ⟨l, k, hkl, h4, h0⟩))
    rw [dx_comp_eq_shearDx hF hφ hb hw hz]
    exact h2 k l hkl (φ z) h0 h4
  · obtain ⟨S, hS, hSz⟩ := exists_systems hF hφ hb hw hz (he z hz)
    obtain ⟨S', hS', hSz'⟩ := exists_systems hF hφ hb hw hz' (he z' hz')
    have h4 : ∀ z : ℂ, |z.re| < ρ ∧ |z.im| < ρ → shearHeight (c, φ z) = z.im := fun z hz => by
      rw [hb, shearHeight, raise, hw z hz, one_mul, add_sub_cancel_right]
    exact φ.injective (h3 S hS S' hS' _ _ hSz hSz' (by rw [h4 z (he z hz), h4 z' (he z' hz'), him]))

/-- For small polynomials the foam hardly changes. -/
theorem IsLeftDirected.eventually_isNear_raise (hF : F.IsLeftDirected κ N) (hw : ContDiff ℝ ∞ w)
    (hr : 0 < r) (h0 : ∀ z : ℂ, r ≤ |z.re| ∨ r ≤ |z.im| → w z = 0) (hη : 0 < η) : ∀ᶠ c in 𝓝 0,
      ∀ φ : ℂ ≃ₜ ℂ, (∀ z, φ z = raise w c z ∧ dist (φ z) z < η) → IsNear η F (F.comp φ) := by
  have h1 : ∀ᶠ c in 𝓝 0, ∀ k ∈ Finset.range N, ∀ z, dist (F.gap k (raise w c z))
      (F.gap k (raise w 0 z)) < η ∧ dist (fderiv ℝ (fun z => F.gap k (raise w c z)) z)
        (fderiv ℝ (fun z => F.gap k (raise w 0 z)) z) < η :=
    (Finset.eventually_all _).2 fun k _ => eventually_forall_close
      (f := fun c z => F.gap k (raise w c z)) ((hF.smooth k).comp (contDiff_raise hw)) 0 hr
      (fun c z hz => by rw [raise, raise, h0 z hz, zero_mul, zero_mul]) hη
  simp only [raise_zero] at h1
  filter_upwards [h1] with c hc φ hφ
  refine ⟨fun k z => ?_, fun i => ?_⟩
  · by_cases hk : k ∈ Finset.range N
    · have h2 : (F.comp φ).gap k = fun z => F.gap k (raise w c z) :=
        funext fun z => congrArg (F.gap k) (hφ z).1
      rw [h2]
      exact hc k hk z
    · have h2 : F.gap k = fun _ => 1 :=
        funext (hF.outer k (.inr (not_lt.1 fun h => hk (Finset.mem_range.2 h))))
      have h3 : (F.comp φ).gap k = fun _ => 1 := funext fun z => congrFun h2 (φ z)
      rw [h2, h3, dist_self, dist_self]
      exact ⟨hη, hη⟩
  · have h2 := (hφ (φ.symm (F.dot i))).2
    rwa [φ.apply_symm_apply, dist_comm] at h2

/-- **Small motions into natural position**: two foams in general position are brought into natural
position by one small motion of the plane. -/
theorem exists_isNatural [Finite ι] (hF : F.IsLeftDirected κ N) (hF' : F'.IsLeftDirected κ N)
    (hG : F.IsGeneric) (hG' : F'.IsGeneric) (hη : 0 < η) : ∃ φ : ℂ ≃ₜ ℂ, IsPlaneMotion φ ∧
      (∀ z, dist (φ z) z < η) ∧ IsNear η F (F.comp φ) ∧ IsNear η F' (F'.comp φ) ∧
        (F.comp φ).IsNatural ∧ (F'.comp φ).IsNatural := by
  obtain ⟨ρ, ⟨h1, h1'⟩, hρ1, hρ0⟩ := (((hF.eventually_isEvent.and
    hF'.eventually_isEvent).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT (one_half_lt_one (α := ℝ)))).exists
  have hr1 : (1 + ρ) / 2 < 1 := by linarith
  have hr0 : 0 < (1 + ρ) / 2 := by linarith
  let b : ContDiffBump (0 : ℝ) := ⟨ρ, (1 + ρ) / 2, by linarith, by linarith⟩
  have hw : ContDiff ℝ ∞ fun z : ℂ => b z.re * b z.im :=
    (b.contDiff.comp Complex.reCLM.contDiff).mul (b.contDiff.comp Complex.imCLM.contDiff)
  have hw1 : ∀ z : ℂ, |z.re| < ρ ∧ |z.im| < ρ → b z.re * b z.im = 1 := fun z hz => by
    rw [b.one_of_mem_closedBall (by simpa using hz.1.le),
      b.one_of_mem_closedBall (by simpa using hz.2.le), one_mul]
  have hw0 : ∀ z : ℂ, (1 + ρ) / 2 ≤ |z.re| ∨ (1 + ρ) / 2 ≤ |z.im| → b z.re * b z.im = 0 :=
    fun z hz => mul_eq_zero.2 (hz.imp (fun h => b.zero_of_le_dist (by simpa using h))
      fun h => b.zero_of_le_dist (by simpa using h))
  obtain ⟨η₁, hη₁, h2⟩ := hF.exists_forall_isEvent h1
  obtain ⟨η₂, hη₂, h2'⟩ := hF'.exists_forall_isEvent h1'
  have hη' : 0 < min η (min η₁ η₂) := lt_min hη (lt_min hη₁ hη₂)
  obtain ⟨c, ⟨h3, h3'⟩, ⟨φ, hφ, hb⟩, h4, h4'⟩ := (Measure.dense_of_ae ((hF.ae_isNatural hG hw1).and
    (hF'.ae_isNatural hG' hw1))).inter_nhds_nonempty
      ((eventually_exists_isPlaneMotion hw hr0 hr1 hw0 hη').and
        ((hF.eventually_isNear_raise hw hr0 hw0 hη').and
          (hF'.eventually_isNear_raise hw hr0 hw0 hη')))
  have hle := min_le_right η (min η₁ η₂)
  exact ⟨φ, hφ, fun z => (hb z).2.trans_le (min_le_left _ _), (h4 φ hb).mono (min_le_left _ _),
    (h4' φ hb).mono (min_le_left _ _), h3 φ hφ (fun z => (hb z).1)
      (h2 _ (hF.comp hφ) ((h4 φ hb).mono (hle.trans (min_le_left _ _)))), h3' φ hφ
        (fun z => (hb z).1) (h2' _ (hF'.comp hφ) ((h4' φ hb).mono (hle.trans (min_le_right _ _))))⟩

end FoamCat.SpaceFoam
