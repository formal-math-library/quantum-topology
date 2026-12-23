/-
A periodic homeomorphism of the upper half-space onto a horoball whose horoballs are tilted.
-/
import Canon.Lemmas.Hyperbolic.HoroballNest
import Canon.Lemmas.Hyperbolic.CuspDeformation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.IsLocalHomeomorph

/-!
# A tilted horoball

The map `(z, t) ↦ (z, 1 + t exp (Im z))` is a homeomorphism of the upper half-space onto the
horoball of height one about `∞` that commutes with the translations by real numbers. The
preimage of every horoball in its image contains points of arbitrarily small height and large
`Im z`, so no such preimage that is invariant under the translation by one lies in a horoball.

* `Hyperbolic.tiltDev`: the map.
* `Hyperbolic.isLocalHomeomorph_tiltDev`, `Hyperbolic.injective_tiltDev`,
  `Hyperbolic.image_tiltDev_univ`, `Hyperbolic.not_subset_horoball_of_image_tiltDev`: its
  properties.
-/

open Complex Topology Matrix

noncomputable section

namespace Hyperbolic

/-- The map `(z, t) ↦ (z, 1 + t exp (Im z))`. -/
def tiltDev (p : UpperHalfSpace) : UpperHalfSpace :=
  UpperHalfSpace.mk p.z (1 + p.t * Real.exp p.z.im)
    (by have := mul_pos p.t_pos (Real.exp_pos p.z.im); linarith)

/-- The coordinate change `(z, t) ↦ (z, 1 + t exp (Im z))` of `ℂ × ℝ`. -/
def tiltHomeomorph : ℂ × ℝ ≃ₜ ℂ × ℝ where
  toFun q := (q.1, 1 + q.2 * Real.exp q.1.im)
  invFun q := (q.1, (q.2 - 1) * (Real.exp q.1.im)⁻¹)
  left_inv q := by simp [Real.exp_ne_zero]
  right_inv q := by simp [Real.exp_ne_zero]
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_fst.prodMk ((continuous_snd.sub continuous_const).mul
    ((by fun_prop : Continuous fun q : ℂ × ℝ => Real.exp q.1.im).inv₀ fun q => (Real.exp_pos _).ne'))

/-- The map `tiltDev` is a local homeomorphism. -/
theorem isLocalHomeomorph_tiltDev : IsLocalHomeomorph tiltDev := by
  have h2 : IsLocalHomeomorph (UpperHalfSpace.coords ∘ tiltDev) :=
    tiltHomeomorph.isLocalHomeomorph.comp UpperHalfSpace.isOpenEmbedding_coords.isLocalHomeomorph
  refine h2.of_comp UpperHalfSpace.isOpenEmbedding_coords.isLocalHomeomorph ?_
  rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
  exact h2.continuous

/-- The map `tiltDev` is injective. -/
theorem injective_tiltDev : Function.Injective tiltDev := by
  intro p q h
  have hz : p.z = q.z := (congrArg UpperHalfSpace.z h :)
  have ht := congrArg UpperHalfSpace.t h
  simp only [tiltDev, UpperHalfSpace.mk_t, hz, add_right_inj] at ht
  exact UpperHalfSpace.ext hz (mul_right_cancel₀ (Real.exp_ne_zero _) ht)

/-- The image of `tiltDev` is the horoball of height one about `∞`. -/
theorem image_tiltDev_univ : tiltDev '' Set.univ = horoball 1 := by
  ext p
  constructor
  · rintro ⟨q, -, rfl⟩
    refine ⟨tiltDev q, ?_, one_smul _ _⟩
    show 1 < 1 + q.t * Real.exp q.z.im
    have := mul_pos q.t_pos (Real.exp_pos q.z.im)
    linarith
  · rintro ⟨q, hq, rfl⟩
    refine ⟨UpperHalfSpace.mk q.z ((q.t - 1) * (Real.exp q.z.im)⁻¹)
      (mul_pos (sub_pos.2 hq) (inv_pos.2 (Real.exp_pos _))), Set.mem_univ _, ?_⟩
    show _ = (1 : SpecialLinearGroup (Fin 2) ℂ) • q
    rw [one_smul]
    refine UpperHalfSpace.ext rfl ?_
    simp [tiltDev, Real.exp_ne_zero]

/-- The horoball with coordinate `g`, when `g` fixes `∞`, consists of the points higher than a
positive height. -/
theorem exists_pos_mem_horoball_iff_lt_t {g : SpecialLinearGroup (Fin 2) ℂ} (h : g⁻¹ 1 0 = 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ p : UpperHalfSpace, p ∈ horoball g ↔ D < p.t := by
  have hd : g⁻¹ 1 1 ≠ 0 := by
    intro h1
    have := g⁻¹.2
    rw [Matrix.det_fin_two, h1, h] at this
    simp at this
  refine ⟨Complex.normSq (g⁻¹ 1 1), Complex.normSq_pos.2 hd, fun p => ?_⟩
  have e : (g⁻¹ • p).t = p.t / Complex.normSq (g⁻¹ 1 1) := by
    rw [Geodesic.smul_t, h]
    simp
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [inv_smul_smul] at e
    have hq' : 1 < q.t := hq
    rw [e, lt_div_iff₀ (Complex.normSq_pos.2 hd), one_mul] at hq'
    exact hq'
  · intro hp
    refine ⟨g⁻¹ • p, ?_, smul_inv_smul g p⟩
    show 1 < (g⁻¹ • p).t
    rwa [e, lt_div_iff₀ (Complex.normSq_pos.2 hd), one_mul]

/-- A set that is mapped onto itself by the translation by one and that `tiltDev` maps onto a
horoball lies in no horoball. -/
theorem not_subset_horoball_of_image_tiltDev {g g₁ : SpecialLinearGroup (Fin 2) ℂ}
    {N : Set UpperHalfSpace} (himage : tiltDev '' N = horoball g)
    (hinv : ∀ p ∈ N, UpperHalfSpace.shift 1 p ∈ N) : ¬ N ⊆ horoball g₁ := by
  intro hN
  have hsub : horoball g ⊆ horoball 1 := by
    rw [← himage, ← image_tiltDev_univ]
    exact Set.image_mono (Set.subset_univ N)
  have hg : g 1 0 = 0 := by
    have := lower_left_eq_zero_of_horoball_subset hsub
    simpa using this
  have hg' : g⁻¹ 1 0 = 0 := by
    rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [hg]
  obtain ⟨H, hH, hmemH⟩ := exists_pos_mem_horoball_iff_lt_t hg'
  have hmemN : ∀ p : UpperHalfSpace, H < 1 + p.t * Real.exp p.z.im → p ∈ N := by
    intro p hp
    have h1 : tiltDev p ∈ horoball g := (hmemH _).2 hp
    rw [← himage] at h1
    obtain ⟨q, hq, hqp⟩ := h1
    exact injective_tiltDev hqp ▸ hq
  have hy₀ : (UpperHalfSpace.mk 0 H hH) ∈ N := hmemN _ (by simp)
  have hshift : ∀ n : ℕ, UpperHalfSpace.shift ((n : ℂ) * 1) (UpperHalfSpace.mk 0 H hH) ∈ N := by
    intro n
    induction n with
    | zero =>
      convert hy₀ using 1
      exact UpperHalfSpace.ext (by simp [UpperHalfSpace.shift]) rfl
    | succ n ih =>
      convert hinv _ ih using 1
      exact UpperHalfSpace.ext (by simp [UpperHalfSpace.shift]) rfl
  have hg₁ : g₁⁻¹ 1 0 = 0 := by
    have := lower_left_eq_zero_of_forall_shift_mem_horoball (g₀ := 1) (g₁ := g₁) one_ne_zero
      (y := UpperHalfSpace.mk 0 H hH) fun n => by
        rw [one_smul]
        exact hN (hshift n)
    simpa using this
  obtain ⟨D, hD, hmemD⟩ := exists_pos_mem_horoball_iff_lt_t hg₁
  have hp : UpperHalfSpace.mk (⟨0, 2 * H / D⟩ : ℂ) (D / 2) (half_pos hD) ∈ N := by
    refine hmemN _ ?_
    simp only [UpperHalfSpace.mk_t, UpperHalfSpace.mk_z]
    have h2 : D / 2 * (2 * H / D + 1) ≤ D / 2 * Real.exp (2 * H / D) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (half_pos hD).le
    have h3 : D / 2 * (2 * H / D + 1) = H + D / 2 := by field_simp
    linarith
  have h4 := (hmemD _).1 (hN hp)
  simp only [UpperHalfSpace.mk_t] at h4
  linarith

end Hyperbolic
