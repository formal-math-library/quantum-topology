/-
The field that turns the pages of an open book with an explicit page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.PageCoord
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.FamilyVelocity
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.TurningField

/-!
# The velocity of the turn of the pages

The velocity of the turn of an open book with an explicit page is a turning field.  Adapted contact
forms are positive on it where the angle and the page are coordinates of a slab.

## Main result

* `FurtherProofs.ContactClass.exists_isTurningField_of_isBookPage`: the field.
-/

open Set Function Filter Topology ContactClass
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {T : Knot.Tube L} {π : M → ℂ} {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type}
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ}
  {P : Type} [TopologicalSpace P] [Nonempty P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {H : ℝ → M → M} {j : P → M} {φ : P → Y}

/-- **The velocity of the turn of the pages** is a turning field, and a one-form is positive on it
in its slab charts. -/
theorem exists_isTurningField_of_isBookPage (h : IsBookPage o π T H j B lam φ) :
    ∃ v, IsTurningField L.carrier π v ∧ (∀ x, IsMIntegralCurve (fun t => H t x) v) ∧
      ∀ (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (C : ℝ) (W : Set M),
        B.IsSlabChart lam α C W (fun x => seamAngle (-1) (π x)) (pageCoord π H j φ (-1)) →
          ∀ x ∈ W, 0 < α x ![v x] := by
  let v : (x : M) → TangentSpace (𝓡 3) x :=
    fun x => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => H t x) 0 (1 : ℝ)
  have hHx : ∀ x, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => H t x := fun x =>
    h.contMDiff_turn.comp (contMDiff_id.prodMk contMDiff_const)
  have hcurve : ∀ x, IsMIntegralCurve (fun t => H t x) v := fun x t => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => H s x) (0 + t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => H s x) t) := by
      rw [zero_add]
      exact ((hHx x).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := h1.comp (0 : ℝ) ((hasDerivAt_id 0).add_const t).hasFDerivAt.hasMFDerivAt
    have h3 : ((fun s => H s x) ∘ fun s => id s + t) = fun s => H s (H t x) :=
      funext fun s => h.turn_add s t x
    rw [h3] at h2
    refine ((hHx x).mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv
      (ContinuousLinearMap.ext_ring ?_)
    have h4 : v (H t x) = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => H s x) t (1 : ℝ) :=
      (DFunLike.congr_fun h2.mfderiv (1 : ℝ)).trans (congrArg _ (one_smul ℝ (1 : ℝ)))
    exact h4.symm.trans (one_smul ℝ _).symm
  -- the angle of a turned point
  have hangle : ∀ x ∉ L.carrier, HasDerivAt (fun t => π (H t x)) (Complex.I * π x) 0 := fun x hx =>
    by
    have h1 : (fun t => π (H t x)) = fun t : ℝ => Complex.exp (t * Complex.I) * π x :=
      funext fun t => h.angle_turn t x hx
    rw [h1]
    exact (((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const Complex.I).cexp.mul_const
      (π x)).congr_deriv (by simp)
  refine ⟨v, ⟨fun x => ?_, fun x hx => ?_, fun x hx => (h.isOpenBook.1 x hx).1, fun x hx => ?_⟩,
    hcurve, fun α C W hW x hx => ?_⟩
  · exact contMDiffAt_velocity h.contMDiff_turn.contMDiffAt (Eventually.of_forall h.turn_zero)
  · have h1 : (fun t => H t x) = fun _ => x := funext fun t => h.turn_binding t x hx
    show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => H t x) 0 (1 : ℝ) = 0
    rw [h1, mfderiv_const]
    rfl
  · have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) π (H 0 x) (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (H 0 x)) := by
      rw [h.turn_zero]
      exact ((h.isOpenBook.1 x hx).1.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := DFunLike.congr_fun (hasMFDerivAt_unique (h1.comp (0 : ℝ) (hcurve x 0))
      (hangle x hx).hasFDerivAt.hasMFDerivAt) (1 : ℝ)
    have h3 : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (H 0 x) ((1 : ℝ) • v (H 0 x)) =
      (1 : ℝ) • (Complex.I * π x) := h2
    rw [one_smul, one_smul, h.turn_zero] at h3
    exact h3
  · have hxL : x ∉ ⋃ i, range (L i) := fun hL => by
      obtain ⟨p, hp⟩ : x ∈ range j := h.range_page ▸ Or.inl hL
      have h1 : pageCoord π H j φ (-1) x = φ p := by
        rw [pageCoord, h.turn_binding _ x hL, ← hp, leftInverse_invFun h.injective_page]
      have h2 := hW.height_pos x hx
      rw [h1, (h.height_eq_zero_iff p).2 (hp ▸ hL)] at h2
      exact lt_irrefl _ h2
    have hγ : Tendsto (fun t => H t x) (𝓝 0) (𝓝 x) := by
      simpa only [h.turn_zero] using (hHx x).continuous.tendsto 0
    -- near `x` the turn shifts the angle and keeps the place in the page
    have hτ : ∀ᶠ t in 𝓝 (0 : ℝ), seamAngle (-1) (π (H t x)) = seamAngle (-1) (π x) + t := by
      have h1 : Tendsto (fun t => seamAngle (-1) (π (H t x)) - (seamAngle (-1) (π x) + t)) (𝓝 0)
          (𝓝 0) := by
        have h2 := (((hW.contMDiffOn_fst.contMDiffAt (hW.isOpen.mem_nhds hx)).continuousAt.tendsto
          ).comp hγ).sub (tendsto_id.const_add (seamAngle (-1) (π x)))
        simpa using h2
      filter_upwards [h1 (Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos)] with t ht
      have h2 : Complex.exp (seamAngle (-1) (π (H t x)) * Complex.I) =
          Complex.exp ((seamAngle (-1) (π x) + t) * Complex.I) := by
        have h3 := neg_exp_seamAngle (c := -1) (by simp) (h.isOpenBook.1 x hxL).2.1
        have h4 := (neg_exp_seamAngle (c := -1) (z := π (H t x)) (by simp) (by
          rw [h.angle_turn t x hxL, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
            (h.isOpenBook.1 x hxL).2.1])).trans (h.angle_turn t x hxL)
        rw [add_mul, Complex.exp_add]
        linear_combination -h4 + Complex.exp (t * Complex.I) * h3
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
      have h3 : seamAngle (-1) (π (H t x)) = seamAngle (-1) (π x) + t + k * (2 * Real.pi) := by
        simpa using congrArg Complex.im hk
      have h4 : k = 0 := by
        rw [mem_preimage, h3, add_sub_cancel_left] at ht
        have h5 : (k : ℝ) < 1 := by nlinarith [ht.2, Real.pi_pos]
        have h6 : (-1 : ℝ) < k := by nlinarith [ht.1, Real.pi_pos]
        have h7 : k < 1 := by exact_mod_cast h5
        have h8 : -1 < k := by exact_mod_cast h6
        omega
      rw [h3, h4, Int.cast_zero, zero_mul, add_zero]
    have hq : ∀ᶠ t in 𝓝 (0 : ℝ),
        pageCoord π H j φ (-1) (H t x) = pageCoord π H j φ (-1) (H 0 x) := by
      filter_upwards [hτ] with t ht
      rw [h.turn_zero, pageCoord, pageCoord, ht, ← h.turn_add]
      ring_nf
    have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun x => seamAngle (-1) (π x)) (H 0 x)
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => seamAngle (-1) (π x)) (H 0 x)) := by
      rw [h.turn_zero]
      exact ((hW.contMDiffOn_fst.contMDiffAt (hW.isOpen.mem_nhds hx)).mdifferentiableAt
        (by simp)).hasMFDerivAt
    have h2 : HasMFDerivAt (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1)) (H 0 x)
        (mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1)) (H 0 x)) := by
      rw [h.turn_zero]
      exact ((hW.contMDiffOn_snd.contMDiffAt (hW.isOpen.mem_nhds hx)).mdifferentiableAt
        (by simp)).hasMFDerivAt
    have h3 := DFunLike.congr_fun (hasMFDerivAt_unique (h1.comp (0 : ℝ) (hcurve x 0))
      (((hasDerivAt_id (0 : ℝ)).const_add (seamAngle (-1) (π x))).hasFDerivAt.hasMFDerivAt
        |>.congr_of_eventuallyEq hτ)) (1 : ℝ)
    have h4 := DFunLike.congr_fun (hasMFDerivAt_unique (h2.comp (0 : ℝ) (hcurve x 0))
      ((hasMFDerivAt_const (pageCoord π H j φ (-1) (H 0 x)) (0 : ℝ)).congr_of_eventuallyEq hq))
      (1 : ℝ)
    have h5 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => seamAngle (-1) (π x)) (H 0 x)
      ((1 : ℝ) • v (H 0 x)) = (1 : ℝ) • (1 : ℝ) := h3
    have h6 : mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1)) (H 0 x) ((1 : ℝ) • v (H 0 x)) = 0 := h4
    rw [one_smul, one_smul, h.turn_zero] at h5
    rw [one_smul, h.turn_zero] at h6
    rw [hW.apply_eq x hx, h6, (lam _).map_coord_zero 0 rfl, add_zero]
    exact mul_pos hW.pos (one_pos.trans_eq h5.symm)

end FurtherProofs.ContactClass
