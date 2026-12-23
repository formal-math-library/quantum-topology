import Canon.Lemmas.Knot.Isotopy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Reparametrisation of links

An orientation-preserving diffeomorphism of the circle `ℝ / 2πℤ` lifts to a smooth map `φ : ℝ → ℝ`
with positive derivative and `φ (t + 2π) = φ t + 2π`.  Reparametrising the components of a link by
such maps gives a link (`Knot.Link.reparam`) which is isotopic to the original one
(`Knot.Link.isotopic_reparam`): the isotopy class of a parametrized link only depends on the
underlying oriented link.  A shift of the parameters is a special case
(`Knot.Link.isotopic_shift`).
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- A map `φ : ℝ → ℝ` with `φ (t + 2π) = φ t + 2π` commutes with every natural multiple of the
translation by `2π`. -/
theorem add_nat_mul_two_pi_of_add_two_pi {φ : ℝ → ℝ}
    (hper : ∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) (t : ℝ) (m : ℕ) :
    φ (t + m * (2 * Real.pi)) = φ t + m * (2 * Real.pi) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := hper (t + m * (2 * Real.pi))
    rw [ih] at h
    push_cast
    rw [show t + ((m : ℝ) + 1) * (2 * Real.pi) = t + m * (2 * Real.pi) + 2 * Real.pi by ring, h]
    ring

/-- A map `φ : ℝ → ℝ` with `φ (t + 2π) = φ t + 2π` commutes with every integer multiple of the
translation by `2π`. -/
theorem add_int_mul_two_pi_of_add_two_pi {φ : ℝ → ℝ}
    (hper : ∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) (t : ℝ) (k : ℤ) :
    φ (t + k * (2 * Real.pi)) = φ t + k * (2 * Real.pi) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact_mod_cast add_nat_mul_two_pi_of_add_two_pi hper t m
  · have h := add_nat_mul_two_pi_of_add_two_pi hper (t + ((-(m : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) m
    push_cast at h ⊢
    rw [show t + -(m : ℝ) * (2 * Real.pi) + (m : ℝ) * (2 * Real.pi) = t by ring] at h
    linarith

/-- The differential of a curve precomposed with a smooth change of parameter of non-zero
derivative does not vanish where the differential of the curve does not vanish. -/
theorem mfderiv_comp_reparam_ne_zero {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {t : ℝ} (hd : deriv φ t ≠ 0)
    (h : mfderiv 𝓘(ℝ, ℝ) I γ (φ t) ≠ 0) : mfderiv 𝓘(ℝ, ℝ) I (fun s => γ (φ s)) t ≠ 0 := by
  intro h0
  apply h
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ t) := hγ.mdifferentiable (by simp) _
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ t := hφ.contMDiff.mdifferentiable (by simp) _
  have h3 : mfderiv 𝓘(ℝ, ℝ) I (γ ∘ φ) t =
      (mfderiv 𝓘(ℝ, ℝ) I γ (φ t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ t) := mfderiv_comp t h1 h2
  have h4 : mfderiv 𝓘(ℝ, ℝ) I (γ ∘ φ) t = 0 := h0
  have h5 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ t = fderiv ℝ φ t := mfderiv_eq_fderiv
  rw [h3] at h4
  have key : ∀ w : ℝ, (mfderiv 𝓘(ℝ, ℝ) I γ (φ t)) w = 0 := by
    intro w
    have h6 : (mfderiv 𝓘(ℝ, ℝ) I γ (φ t))
        ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ t) ((deriv φ t)⁻¹ * w)) = 0 :=
      congrArg (fun A => A ((deriv φ t)⁻¹ * w)) h4
    have h8 : fderiv ℝ φ t ((deriv φ t)⁻¹ * w) = w := by
      have h9 : fderiv ℝ φ t ((deriv φ t)⁻¹ * w) = ((deriv φ t)⁻¹ * w) • deriv φ t := by
        rw [← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
      rw [h9, smul_eq_mul, mul_comm, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
    have h7 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ t) ((deriv φ t)⁻¹ * w) = w :=
      (congrArg (fun A : ℝ →L[ℝ] ℝ => A ((deriv φ t)⁻¹ * w)) h5).trans h8
    rw [h7] at h6
    exact h6
  exact ContinuousLinearMap.ext fun v => key v

/-- The link `L` with its `i`-th component reparametrised by `φ i`, where each `φ i : ℝ → ℝ` is
smooth with positive derivative and satisfies `φ i (t + 2π) = φ i t + 2π`, that is, lifts an
orientation-preserving diffeomorphism of the circle. -/
def reparam (L : Link I M n) (φ : Fin n → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) : Link I M n where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun i t := L i (φ i t)
  contMDiff' i := (L.contMDiff i).comp (hφ i).contMDiff
  periodic' i t := by
    simp only [hper]
    exact L.periodic i _
  mfderiv_ne_zero' i t :=
    mfderiv_comp_reparam_ne_zero (L.contMDiff i) (hφ i) (hpos i t).ne' (L.mfderiv_ne_zero i _)
  injective' i j s t h := by
    obtain ⟨rfl, k, hk⟩ := L.injective h
    refine ⟨rfl, k, ?_⟩
    have hmono : StrictMono (φ i) := strictMono_of_deriv_pos (hpos i)
    have hs : φ i s = φ i (t + k * (2 * Real.pi)) := by
      rw [add_int_mul_two_pi_of_add_two_pi (hper i)]
      linarith
    have := hmono.injective hs
    linarith

/-- The components of a reparametrised link. -/
@[simp] theorem reparam_apply (L : Link I M n) (φ : Fin n → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) (i : Fin n) (t : ℝ) :
    L.reparam φ hφ hpos hper i t = L i (φ i t) := rfl

/-- A reparametrised link has the same image. -/
theorem carrier_reparam (L : Link I M n) (φ : Fin n → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) :
    (L.reparam φ hφ hpos hper).carrier = L.carrier := by
  ext x
  simp only [mem_carrier, reparam_apply]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨i, φ i t, rfl⟩
  · rintro ⟨i, t, rfl⟩
    have hsurj : Function.Surjective (φ i) := by
      have hmono : StrictMono (φ i) := strictMono_of_deriv_pos (hpos i)
      have hcont : Continuous (φ i) := (hφ i).continuous
      refine hcont.surjective ?_ ?_
      · refine Filter.tendsto_atTop_atTop.2 fun b => ?_
        obtain ⟨k, hk⟩ := exists_int_gt ((b - φ i 0) / (2 * Real.pi))
        refine ⟨0 + k * (2 * Real.pi), fun a ha => ?_⟩
        have h1 := add_int_mul_two_pi_of_add_two_pi (hper i) 0 k
        have h2 : b < φ i 0 + k * (2 * Real.pi) := by
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).1 hk
          linarith
        have h3 := hmono.monotone ha
        linarith
      · refine Filter.tendsto_atBot_atBot.2 fun b => ?_
        obtain ⟨k, hk⟩ := exists_int_lt ((b - φ i 0) / (2 * Real.pi))
        refine ⟨0 + k * (2 * Real.pi), fun a ha => ?_⟩
        have h1 := add_int_mul_two_pi_of_add_two_pi (hper i) 0 k
        have h2 : φ i 0 + k * (2 * Real.pi) < b := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).1 hk
          linarith
        have h3 := hmono.monotone ha
        linarith
    obtain ⟨s, hs⟩ := hsurj t
    exact ⟨i, s, by rw [hs]⟩

/-- A link reparametrised by orientation-preserving diffeomorphisms of the circles is isotopic to
the original link: the changes of parameter are joined to the identity by convex combinations,
slowed down by a smooth step function so that every stage is a change of parameter of the same
kind. -/
theorem isotopic_reparam (L : Link I M n) (φ : Fin n → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) :
    L.IsotopicB (L.reparam φ hφ hpos hper) := by
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hψ : ∀ (u : ℝ) (i : Fin n), ContDiff ℝ ∞ fun t : ℝ =>
      (1 - Real.smoothTransition u) * t + Real.smoothTransition u * φ i t := fun u i =>
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul (hφ i))
  have hψpos : ∀ (u : ℝ) (i : Fin n) (t : ℝ), 0 < deriv (fun t : ℝ =>
      (1 - Real.smoothTransition u) * t + Real.smoothTransition u * φ i t) t := by
    intro u i t
    have hd : HasDerivAt (fun t : ℝ =>
        (1 - Real.smoothTransition u) * t + Real.smoothTransition u * φ i t)
        ((1 - Real.smoothTransition u) * 1 + Real.smoothTransition u * deriv (φ i) t) t :=
      ((hasDerivAt_id t).const_mul _).add
        ((((hφ i).differentiable (by simp)).differentiableAt).hasDerivAt.const_mul _)
    rw [hd.deriv]
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    have hp := hpos i t
    rcases h1.lt_or_eq with h | h
    · have : 0 ≤ Real.smoothTransition u * deriv (φ i) t := mul_nonneg h0 hp.le
      linarith
    · rw [h]
      linarith
  have hψper : ∀ (u : ℝ) (i : Fin n) (t : ℝ),
      (1 - Real.smoothTransition u) * (t + 2 * Real.pi) +
        Real.smoothTransition u * φ i (t + 2 * Real.pi) =
      (1 - Real.smoothTransition u) * t + Real.smoothTransition u * φ i t + 2 * Real.pi := by
    intro u i t
    rw [hper]
    ring
  refine ⟨fun u => L.reparam
    (fun i t => (1 - Real.smoothTransition u) * t + Real.smoothTransition u * φ i t)
    (hψ u) (hψpos u) (hψper u), fun i => ?_, ?_, ?_⟩
  · have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        (1 - Real.smoothTransition p.1) * p.2 + Real.smoothTransition p.1 * φ i p.2 :=
      ((contDiff_const.sub (hst.comp contDiff_fst)).mul contDiff_snd).add
        ((hst.comp contDiff_fst).mul ((hφ i).comp contDiff_snd))
    have hc' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ =>
        (1 - Real.smoothTransition p.1) * p.2 + Real.smoothTransition p.1 * φ i p.2 := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hc.contMDiff
    exact (L.contMDiff i).comp hc'
  · ext i t
    simp [Real.smoothTransition.zero]
  · ext i t
    simp [Real.smoothTransition.one]

/-- If the components of `L'` are those of `L` reparametrised by orientation-preserving
diffeomorphisms of the circles, then `L` and `L'` are isotopic. -/
theorem isotopic_of_reparam {L L' : Link I M n} (φ : Fin n → ℝ → ℝ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi)
    (h : ∀ i t, L' i t = L i (φ i t)) : L.IsotopicB L' := by
  have hL' : L' = L.reparam φ hφ hpos hper := by
    ext i t
    simp [h]
  rw [hL']
  exact isotopic_reparam L φ hφ hpos hper

/-- Shifting the parameter of each component of a link by a constant gives an isotopic link. -/
theorem isotopic_shift {L L' : Link I M n} (c : Fin n → ℝ) (h : ∀ i t, L' i t = L i (t + c i)) :
    L.IsotopicB L' := by
  refine isotopic_of_reparam (fun i t => t + c i) (fun i => contDiff_id.add contDiff_const)
    (fun i t => ?_) (fun i t => by ring) h
  have hd : HasDerivAt (fun t : ℝ => t + c i) 1 t := (hasDerivAt_id t).add_const (c i)
  rw [hd.deriv]
  exact one_pos

end Link

end Knot
