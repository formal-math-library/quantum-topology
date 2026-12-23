/-
Groups of the half-plane carried into discrete groups of Möbius transformations.
-/
import Canon.Lemmas.Kleinian.Deformation.Representation
import Canon.Lemmas.Kleinian.FiniteArea.Cusps

/-!
# Groups read in a map of the half-plane

An injective map of the upper half-plane which intertwines each element of a group of real
matrices with an element of a discrete group of Möbius transformations makes the group discrete.

## Main results

* `Kleinian.FiniteArea.eq_one_or_eq_neg_one_of_forall_smul_eq`: the kernel of the action.
* `Kleinian.FiniteArea.discreteTopology_of_smul`: discreteness.
-/

open Set Filter Topology
open Hyperbolic (moebiusAtInfinity moebiusAtInfinity_mul moebiusAtInfinity_inv_apply
  moebiusAtInfinity_one sphereMoebius sphereMoebius_mk)
open Kleinian.Deformation (exists_moebiusAtInfinity_three eq_or_eq_neg_of_moebiusAtInfinity_eq
  tendsto_one_of_three)
open scoped MatrixGroups OnePoint UpperHalfPlane

noncomputable section

namespace Kleinian.FiniteArea

/-- A matrix which acts trivially on the half-plane is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_forall_smul_eq {g : SL(2, ℝ)} (h : ∀ z : ℍ, g • z = z) :
    g = 1 ∨ g = -1 := by
  have hq : ∀ z : ℍ, UpperHalfPlane.fixQuadratic g z = 0 := fun z =>
    (UpperHalfPlane.smul_eq_self_iff_fixQuadratic g z).1 (h z)
  have h1 := hq ⟨⟨0, 1⟩, by norm_num⟩
  have h2 := hq ⟨⟨0, 2⟩, by norm_num⟩
  simp [UpperHalfPlane.fixQuadratic, Complex.ext_iff] at h1 h2
  have hc : g 1 0 = 0 := by linarith
  have hb : g 0 1 = 0 := by linarith
  have hd : g 0 0 = g 1 1 := by linarith
  rcases sq_eq_one_iff.1 (sq_apply_zero_zero_of_translation hc hd) with e | e
  · exact Or.inl (sl_ext (by simpa using e) (by simpa using hb) (by simpa using hc)
      (by simpa using hd.symm.trans e))
  · exact Or.inr (sl_ext (by simpa using e) (by simpa using hb) (by simpa using hc)
      (by simpa using hd.symm.trans e))

/-- **Discreteness**: a group of the half-plane that a continuous injective map of the half-plane
carries into a discrete group of Möbius transformations is discrete. -/
theorem discreteTopology_of_smul {R : ℂ → ℂ} (hc : ContinuousOn R {z | 0 < z.im})
    (hi : InjOn R {z | 0 < z.im}) {Δ : Subgroup SL(2, ℂ)} [DiscreteTopology Δ] (hneg : (-1 : SL(2, ℂ)) ∈ Δ)
    {Γ : Subgroup SL(2, ℝ)} (hΓ : ∀ x ∈ Γ, ∃ M ∈ Δ, ∀ z : ℍ,
      (R ↑(x • z) : OnePoint ℂ) = moebiusAtInfinity M (R z : OnePoint ℂ)) :
    DiscreteTopology Γ := by
  choose M hMΔ hM using hΓ
  -- three points of the disc
  let p : ℕ → ℍ := fun n => ⟨((n + 1 : ℝ) : ℂ) * Complex.I, by simp; positivity⟩
  have hne : ∀ m n : ℕ, m ≠ n → (R (p m) : OnePoint ℂ) ≠ R (p n) := fun m n hmn e => hmn (by
    have := hi (p m).im_pos (p n).im_pos (OnePoint.coe_injective e)
    simpa [p] using this)
  obtain ⟨N, hN0, hN1, hN2⟩ := exists_moebiusAtInfinity_three (hne 0 1 (by omega))
    (hne 0 2 (by omega)) (hne 1 2 (by omega))
  have hlim : ∀ (n : ℕ) (q : OnePoint ℂ), moebiusAtInfinity N (R (p n) : OnePoint ℂ) = q →
      Tendsto (fun x : Γ => sphereMoebius
        (((N * M x x.2 * N⁻¹ : SL(2, ℂ)) : PSL(2, ℂ))) q) (𝓝 1) (𝓝 q) := by
    rintro n _ rfl
    have h1 : Continuous fun x : Γ => ((R ↑((x : SL(2, ℝ)) • p n) : ℂ) : OnePoint ℂ) :=
      OnePoint.continuous_coe.comp (hc.comp_continuous
        (UpperHalfPlane.continuous_coe.comp (continuous_subtype_val.smul continuous_const))
        fun x => UpperHalfPlane.im_pos _)
    have h2 := ((show Continuous (moebiusAtInfinity N) from OnePoint.continuous_gl_smul _).comp h1).tendsto 1
    simp only [Function.comp_apply, OneMemClass.coe_one, one_smul] at h2
    refine h2.congr fun x => ?_
    rw [Function.comp_apply, sphereMoebius_mk, moebiusAtInfinity_mul, moebiusAtInfinity_mul,
      moebiusAtInfinity_inv_apply, hM]
  have hq : Tendsto (fun x : Γ => ((M x x.2 : SL(2, ℂ)) : PSL(2, ℂ))) (𝓝 1) (𝓝 1) := by
    have h := tendsto_one_of_three (hlim 0 _ hN0) (hlim 1 _ hN1) (hlim 2 _ hN2)
    have h2 := (h.const_mul ((N : PSL(2, ℂ))⁻¹)).mul_const (N : PSL(2, ℂ))
    rw [mul_one, inv_mul_cancel] at h2
    refine h2.congr fun x => ?_
    simp [mul_assoc]
  obtain ⟨O, hO, hOΔ⟩ := isOpen_induced_iff.1 (discreteTopology_iff_isOpen_singleton_one.1
    (inferInstance : DiscreteTopology Δ))
  have h1O : (1 : SL(2, ℂ)) ∈ O := by
    have : (1 : Δ) ∈ Subtype.val ⁻¹' O := hOΔ.symm ▸ mem_singleton 1
    exact this
  have hev : ∀ᶠ x : Γ in 𝓝 1, ((M x x.2 : SL(2, ℂ)) : PSL(2, ℂ)) ∈
      ((↑) : SL(2, ℂ) → PSL(2, ℂ)) '' O :=
    hq.eventually ((QuotientGroup.isOpenMap_coe O hO).mem_nhds ⟨1, h1O, rfl⟩)
  have hc00 : Continuous fun y : SL(2, ℝ) => y 0 0 :=
    (continuous_apply 0).comp ((continuous_apply 0).comp continuous_induced_dom)
  have hev2 : ∀ᶠ x : Γ in 𝓝 1, 0 < (x : SL(2, ℝ)) 0 0 :=
    ((hc00.comp continuous_subtype_val).tendsto (1 : Γ)).eventually
      (eventually_gt_nhds (by simp))
  refine discreteTopology_iff_isOpen_singleton_one.2 (isOpen_iff_mem_nhds.2 ?_)
  rintro _ rfl
  filter_upwards [hev, hev2] with x ⟨u, huO, hu⟩ hx0
  have hact : ∀ q, moebiusAtInfinity u q = moebiusAtInfinity (M x x.2) q := fun q => by
    rw [← sphereMoebius_mk, hu, sphereMoebius_mk]
  have huΔ : u ∈ Δ := by
    rcases eq_or_eq_neg_of_moebiusAtInfinity_eq hact with rfl | rfl
    · exact hMΔ _ _
    · simpa using mul_mem hneg (hMΔ _ x.2)
  have hu1 : (⟨u, huΔ⟩ : Δ) = 1 := by
    have : (⟨u, huΔ⟩ : Δ) ∈ Subtype.val ⁻¹' O := huO
    rwa [hOΔ] at this
  have hfix : ∀ z : ℍ, (x : SL(2, ℝ)) • z = z := fun z => by
    have h := hM x x.2 z
    rw [← hact, show u = 1 from congrArg Subtype.val hu1, moebiusAtInfinity_one] at h
    exact UpperHalfPlane.ext (hi (UpperHalfPlane.im_pos _) z.im_pos (OnePoint.coe_injective h))
  refine Subtype.ext ((eq_one_or_eq_neg_one_of_forall_smul_eq hfix).resolve_right fun e => ?_)
  rw [e] at hx0
  norm_num at hx0

end Kleinian.FiniteArea
