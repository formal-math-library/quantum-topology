/-
Strips in the polar coordinates of an annulus in a page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.PositiveTwist
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips

/-!
# Strips across an annulus

In polar coordinates of an annulus in a page, a box is mapped to the annulus so that the radius
grows with the first coordinate and the angle with the second one.

## Main definitions

* `FurtherProofs.ContactClass.polarStrip A a b c`: the strip of radius `a + b s` and angle `c u`.

## Main results

* `FurtherProofs.ContactClass.IsTwistAnnulus.contMDiffAt_polarStrip`: it is smooth.
* `FurtherProofs.ContactClass.IsTwistAnnulus.injective_mfderiv_polarStrip`: it is immersed.
* `FurtherProofs.ContactClass.IsTwistAnnulus.eq_of_polarStrip_eq`: it is embedded.
* `FurtherProofs.ContactClass.IsTwistAnnulus.isPreconnected_union`: the annulus joins the sets
  beside its two circles.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- The strip of the annulus `A` at the point `(s, u)` has radius `a + b s` and angle `c u`. -/
def polarStrip {M : Type*} (A : ℂ → M) (a b c : ℝ) (p : ℝ × ℝ) : M :=
  A ((a + b * p.1 : ℝ) * Complex.exp ((c * p.2 : ℝ) * Complex.I))

/-- The strip is determined by the radius and the angle. -/
theorem polarStrip_congr {M : Type*} {A : ℂ → M} {a b c a' b' c' : ℝ} {p q : ℝ × ℝ}
    (h : a + b * p.1 = a' + b' * q.1) (h' : c * p.2 = c' * q.2) :
    polarStrip A a b c p = polarStrip A a' b' c' q := by
  rw [polarStrip, polarStrip, h, h']

/-- The norm of a complex number in polar coordinates. -/
theorem norm_mul_exp {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

namespace IsTwistAnnulus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {π : M → ℂ} {A : ℂ → M}
  (hA : IsTwistAnnulus o L π A) {a b c : ℝ} {p q : ℝ × ℝ}

include hA

/-- The annulus is smooth at its points. -/
theorem contMDiffAt {z : ℂ} (h : ‖z‖ ∈ Ioo (1 / 2) 3) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ A z :=
  hA.contMDiffOn.contMDiffAt (((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).mem_nhds h)

/-- The annulus lies in the open page. -/
theorem mem_openPage {z : ℂ} (h : ‖z‖ ∈ Ioo (1 / 2) 3) : A z ∈ openPage L π := hA.mapsTo h

/-- The strip is smooth. -/
theorem contMDiffAt_polarStrip (h : a + b * p.1 ∈ Ioo (1 / 2) 3) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (polarStrip A a b c) p := by
  refine ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) p (g := A)
    (f := fun p : ℝ × ℝ => ((a + b * p.1 : ℝ) * Complex.exp ((c * p.2 : ℝ) * Complex.I)))
    (hA.contMDiffAt ?_) (ContDiff.contMDiff ?_).contMDiffAt
  · show ‖((a + b * p.1 : ℝ) : ℂ) * _‖ ∈ _
    rwa [norm_mul_exp (le_trans (by norm_num) h.1.le)]
  · exact (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.add (contDiff_const.mul contDiff_fst))).mul (Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul contDiff_const))

/-- The strip is immersed. -/
theorem injective_mfderiv_polarStrip (hb : b ≠ 0) (hc : c ≠ 0) (h : a + b * p.1 ∈ Ioo (1 / 2) 3) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (polarStrip A a b c) p) := by
  have h0 : 0 < a + b * p.1 := lt_of_le_of_lt (by norm_num) h.1
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => ((a + b * p.1 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (b • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp _ ((hasFDerivAt_fst.const_mul b).const_add a)
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => Complex.exp ((c * p.2 : ℝ) * Complex.I)) _ p :=
    ((Complex.ofRealCLM.hasFDerivAt.comp p
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul c)).mul_const Complex.I).cexp
  have h3 := h1.mul h2
  have hz : ‖((a + b * p.1 : ℝ) : ℂ) * Complex.exp ((c * p.2 : ℝ) * Complex.I)‖ ∈
      Ioo (1 / 2) 3 := by rwa [norm_mul_exp h0.le]
  have h4 := (((hA.contMDiffAt hz).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    h3.hasMFDerivAt).mfderiv
  rw [show polarStrip A a b c = A ∘ fun p : ℝ × ℝ => ((a + b * p.1 : ℝ) *
    Complex.exp ((c * p.2 : ℝ) * Complex.I)) from rfl]
  refine (congrArg (fun f : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => Injective f) h4).mpr
    ((hA.injective_mfderiv _ hz.1 hz.2).comp ((injective_iff_map_eq_zero _).2 fun v hv => ?_))
  have h5 : ((a + b * p.1 : ℝ) : ℂ) * (Complex.exp ((c * p.2 : ℝ) * Complex.I) *
      (Complex.I * ((c * v.2 : ℝ) : ℂ))) + Complex.exp ((c * p.2 : ℝ) * Complex.I) *
        ((b * v.1 : ℝ) : ℂ) = 0 := hv
  have h6 : (((b * v.1 : ℝ) : ℂ) + ((a + b * p.1) * (c * v.2) : ℝ) * Complex.I) = 0 :=
    mul_left_cancel₀ (Complex.exp_ne_zero ((c * p.2 : ℝ) * Complex.I)) (by
      rw [mul_zero, ← h5]
      push_cast
      ring)
  obtain ⟨h7, h8⟩ := Complex.ext_iff.1 h6
  have h9 : b = 0 ∨ v.1 = 0 := by simpa using h7
  have h10 : a + b * p.1 = 0 ∨ c = 0 ∨ v.2 = 0 := by simpa using h8
  exact Prod.ext (h9.resolve_left hb) ((h10.resolve_left h0.ne').resolve_left hc)

/-- The strip is embedded. -/
theorem eq_of_polarStrip_eq (hb : b ≠ 0) (hc : c ≠ 0) (hp : a + b * p.1 ∈ Ioo (1 / 2) 3)
    (hq : a + b * q.1 ∈ Ioo (1 / 2) 3) (hpq : |c * (p.2 - q.2)| < 2 * Real.pi)
    (h : polarStrip A a b c p = polarStrip A a b c q) : p = q := by
  have hp0 : 0 < a + b * p.1 := lt_of_le_of_lt (by norm_num) hp.1
  have hq0 : 0 < a + b * q.1 := lt_of_le_of_lt (by norm_num) hq.1
  have h1 := hA.injOn
    (show ‖((a + b * p.1 : ℝ) : ℂ) * _‖ ∈ Ioo (1 / 2) 3 by rwa [norm_mul_exp hp0.le])
    (show ‖((a + b * q.1 : ℝ) : ℂ) * _‖ ∈ Ioo (1 / 2) 3 by rwa [norm_mul_exp hq0.le]) h
  have h2 := congrArg norm h1
  rw [norm_mul_exp hp0.le, norm_mul_exp hq0.le] at h2
  rw [h2] at h1
  have h3 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hq0.ne') h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
  have h4 : c * (p.2 - q.2) = k * (2 * Real.pi) := by
    have h5 : c * p.2 = c * q.2 + k * (2 * Real.pi) := by simpa using congrArg Complex.im hk
    linarith
  have h5 : k = 0 := by
    rw [h4, abs_mul, abs_of_pos Real.two_pi_pos] at hpq
    have h6 : |(k : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
  rw [h5, Int.cast_zero, zero_mul] at h4
  exact Prod.ext (mul_left_cancel₀ hb (add_left_cancel h2))
    (sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hc))

/-- Two connected sets that lie beside the two circles of an annulus are joined by it. -/
theorem isPreconnected_union {U V : Set M} (hU : IsPreconnected U) (hV : IsPreconnected V) {η : ℝ}
    (hη : 0 < η) (hη2 : η < 1 / 2) (hAU : A '' {z | 2 < ‖z‖ ∧ ‖z‖ < 2 + η} ⊆ U)
    (hAV : A '' {z | 1 - η < ‖z‖ ∧ ‖z‖ < 1} ⊆ V) :
    IsPreconnected (U ∪ V ∪ A '' {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}) := by
  have hC : IsPreconnected (polarStrip A 0 1 1 '' (Ioo (1 - η) (2 + η) ×ˢ univ)) :=
    ((convex_Ioo _ _).prod convex_univ).isPreconnected.image _ fun p hp =>
      (hA.contMDiffAt_polarStrip ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩).continuousAt
        |>.continuousWithinAt
  have hmem : ∀ z : ℂ, ‖z‖ ∈ Ioo (1 - η) (2 + η) →
      A z ∈ polarStrip A 0 1 1 '' (Ioo (1 - η) (2 + η) ×ˢ univ) := fun z hz =>
    ⟨(‖z‖, z.arg), ⟨hz, mem_univ _⟩, congrArg A (by
      rw [zero_add, one_mul, one_mul, Complex.norm_mul_exp_arg_mul_I])⟩
  have hn : ∀ r : ℝ, 0 < r → ‖(r : ℂ)‖ = r := fun r hr => by
    rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have h1 := IsPreconnected.union' ⟨A ((2 + η / 2 : ℝ) : ℂ), hAU ⟨_, by
    rw [mem_ofPred_eq, hn _ (add_pos zero_lt_two (div_pos hη zero_lt_two))]
    constructor <;> linarith, rfl⟩, hmem _ (by
      rw [hn _ (add_pos zero_lt_two (div_pos hη zero_lt_two))]
      constructor <;> linarith)⟩ hU hC
  have h2 := IsPreconnected.union' ⟨A ((1 - η / 2 : ℝ) : ℂ), Or.inr (hmem _ (by
      rw [hn _ (sub_pos.2 ((div_lt_iff₀ zero_lt_two).2 (hη2.trans_le (by norm_num))))]
      constructor <;> linarith)), hAV ⟨_, by
    rw [mem_ofPred_eq, hn _ (sub_pos.2 ((div_lt_iff₀ zero_lt_two).2 (hη2.trans_le (by norm_num))))]
    constructor <;> linarith, rfl⟩⟩ h1 hV
  convert h2 using 1
  refine Subset.antisymm ?_ ?_
  · rintro _ ((h | h) | ⟨z, hz, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr (hmem z
        ⟨sub_lt_iff_lt_add.2 (lt_add_of_le_of_pos hz.1 hη), lt_add_of_le_of_pos hz.2 hη⟩))
  · rintro _ ((h | ⟨p, ⟨hp, -⟩, rfl⟩) | h)
    · exact Or.inl (Or.inl h)
    · have h3 : ‖((0 + 1 * p.1 : ℝ) : ℂ) * Complex.exp ((1 * p.2 : ℝ) * Complex.I)‖ = p.1 := by
        rw [norm_mul_exp (by linarith [hp.1]), zero_add, one_mul]
      rcases lt_or_ge p.1 1 with h | h
      · exact Or.inl (Or.inr (hAV ⟨_, by rw [mem_ofPred_eq, h3]; exact ⟨hp.1, h⟩, rfl⟩))
      rcases lt_or_ge 2 p.1 with h' | h'
      · exact Or.inl (Or.inl (hAU ⟨_, by rw [mem_ofPred_eq, h3]; exact ⟨h', hp.2⟩, rfl⟩))
      · exact Or.inr ⟨_, by rw [mem_ofPred_eq, h3]; exact ⟨h, h'⟩, rfl⟩
    · exact Or.inl (Or.inr h)

end IsTwistAnnulus

end FurtherProofs.ContactClass

end
