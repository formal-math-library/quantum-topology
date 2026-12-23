/-
Even functions on submanifolds of products with planes.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.MorseFunction

/-!
# Even functions over planes

On a submanifold of a product with planes we use Morse functions with even indices and one minimum,
which grow like half the square of the distance.

## Main definitions

* `SymplecticKhovanov.IsEvenMorseOn V f P i`: all indices are even, and there is one minimum.
* `SymplecticKhovanov.IsConical V r`: far out in a plane the set consists of parts of rays.
* `SymplecticKhovanov.HasEvenFunction V`: the submanifold `V` has such a function.

## Main results

* `SymplecticKhovanov.HasEvenFunction.image`: maps that scale the planes carry it along.
-/

open Set Filter Function Module Topology
open scoped ContDiff

noncomputable section

namespace SymplecticKhovanov

/-- The Morse function `f` on the submanifold `V` has only critical points of even index, and one of
them is a minimum. -/
structure IsEvenMorseOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : Set E) (f : E → ℝ)
    (P : Set E) (i : E → ℕ) : Prop extends IsMorseOn V f P i where
  even : ∀ p ∈ P, Even (i p)
  existsUnique : ∃! p, p ∈ P ∧ i p = 0

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {N : ℕ}

/-- Even functions are carried along by smooth maps. -/
theorem IsEvenMorseOn.image {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {V P : Set F} {f : F → ℝ} {i : F → ℕ}
    (hf : IsEvenMorseOn V f P i) {g : F → G} {g' : G → F} (hg : ContDiff ℝ ∞ g)
    (hg' : ContDiff ℝ ∞ g') (h : ∀ y ∈ V, g' (g y) = y) :
    IsEvenMorseOn (g '' V) (f ∘ g') (g '' P) (i ∘ g') := by
  refine ⟨hf.toIsMorseOn.image hg hg' h, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [comp_apply, h q (hf.subset hq)]
    exact hf.even q hq
  · obtain ⟨p, hp, hp'⟩ := hf.existsUnique
    refine ⟨g p, ⟨mem_image_of_mem g hp.1, ?_⟩, ?_⟩
    · rw [comp_apply, h p (hf.subset hp.1), hp.2]
    · rintro _ ⟨⟨q, hq, rfl⟩, hq'⟩
      rw [comp_apply, h q (hf.subset hq)] at hq'
      rw [hp' q ⟨hq, hq'⟩]

/-- The submanifold `V` of the product with `N` planes has an even function that is, far out, half
the square of the distance, up to a bounded function that does not depend on the distance. -/
def HasEvenFunction (V : Set (PlaneSpace E N)) : Prop :=
  ∃ f P i, IsEvenMorseOn V f P i ∧ ∃ r C : ℝ, ∀ p ∈ V, |f p - ‖p.snd‖ ^ 2 / 2| ≤ C ∧
    ∀ k, r ≤ ‖p.snd k‖ → fderiv ℝ f p (planePoint 0 (Pi.single k (p.snd k))) = ‖p.snd k‖ ^ 2

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] {V : Set (PlaneSpace E N)}

theorem contDiff_planePoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : F → E}
    {ζ : F → Fin N → ℂ} (ha : ContDiff ℝ ∞ a) (hζ : ContDiff ℝ ∞ ζ) :
    ContDiff ℝ ∞ fun x => planePoint (a x) (ζ x) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E (EuclideanSpace ℂ (Fin N))).symm.contDiff.comp
    (ha.prodMk ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N => ℂ).symm.contDiff.comp hζ))

theorem contDiff_planeFst : ContDiff ℝ ∞ fun q : PlaneSpace E N => q.fst :=
  (WithLp.fstL 2 ℝ E (EuclideanSpace ℂ (Fin N))).contDiff

theorem contDiff_planeSnd : ContDiff ℝ ∞ fun q : PlaneSpace E N => (q.snd : Fin N → ℂ) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N => ℂ).contDiff.comp
    (WithLp.sndL 2 ℝ E (EuclideanSpace ℂ (Fin N))).contDiff

/-- Far out in a plane, at least at the distance `r`, the set `V` consists of parts of rays. -/
def IsConical (V : Set (PlaneSpace E N)) (r : ℝ) : Prop :=
  ∀ p ∈ V, ∀ k, r ≤ ‖p.snd k‖ → ∀ c : ℝ, r ≤ ‖c * p.snd k‖ →
    planePoint p.fst (Function.update p.snd k (c * p.snd k)) ∈ V

/-- The radial directions in the planes are tangent. -/
theorem planePoint_single_mem_tangentConeAt {r : ℝ} (hV : IsConical V r)
    {p : PlaneSpace E N} (hp : p ∈ V) {k : Fin N} (hk : r < ‖p.snd k‖) :
    planePoint 0 (Pi.single k (p.snd k)) ∈ tangentConeAt ℝ V p := by
  have h1 : ∀ t : ℝ, p + t • planePoint 0 (Pi.single k (p.snd k)) =
      planePoint p.fst (Function.update p.snd k ((1 + t : ℝ) * p.snd k)) := fun t => by
    refine congrArg₂ planePoint (x := p.fst + t • 0) (y := (p.snd : Fin N → ℂ) +
      t • (Pi.single k (p.snd k) : Fin N → ℂ)) (by simp) (funext fun j => ?_)
    by_cases h : j = k
    · subst h
      simp
      ring
    · simp [h]
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), r < ‖((1 + t : ℝ) : ℂ) * p.snd k‖ :=
    Tendsto.eventually_const_lt hk (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  refine mem_tangentConeAt_of_add_smul_mem (c := fun t : ℝ => t) (l := 𝓝[≠] 0) tendsto_id ?_
  filter_upwards [h2.filter_mono nhdsWithin_le_nhds] with t ht
  rw [h1]
  exact hV p hp k hk.le _ ht.le

/-- **Even functions are carried along** by maps that scale the planes. -/
theorem HasEvenFunction.image (h : HasEvenFunction V) {ψ : E → E'} {ψ' : E' → E}
    (hψ : ContDiff ℝ ∞ ψ) (hψ' : ContDiff ℝ ∞ ψ') (hi : ∀ q ∈ V, ψ' (ψ q.fst) = q.fst) {c : ℝ}
    (hc : 0 < c) :
    HasEvenFunction ((fun q => planePoint (ψ q.fst) (c • q.snd)) '' V) := by
  obtain ⟨f, P, i, hf, r, C, hr⟩ := h
  set g : PlaneSpace E N → PlaneSpace E' N := fun q => planePoint (ψ q.fst) (c • q.snd)
  let g' : PlaneSpace E' N → PlaneSpace E N := fun q => planePoint (ψ' q.fst) (c⁻¹ • q.snd)
  have hg : ContDiff ℝ ∞ g :=
    contDiff_planePoint (hψ.comp contDiff_planeFst) (contDiff_planeSnd.const_smul c)
  have hg' : ContDiff ℝ ∞ g' :=
    contDiff_planePoint (hψ'.comp contDiff_planeFst) (contDiff_planeSnd.const_smul c⁻¹)
  have hgg : ∀ q ∈ V, g' (g q) = q := fun q hq => by
    have h1 : c⁻¹ • c • (q.snd : Fin N → ℂ) = q.snd := inv_smul_smul₀ hc.ne' _
    exact congrArg₂ planePoint (hi q hq) h1
  have h1 := hf.image hg hg' hgg
  refine ⟨_, _, _, ⟨h1.const_smul (pow_pos hc 2), h1.even, h1.existsUnique⟩, c * r, c ^ 2 * C, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    have h2 : ‖(g q).snd‖ = c * ‖q.snd‖ :=
      (norm_smul c q.snd).trans (by rw [Real.norm_of_nonneg hc.le])
    refine ⟨?_, fun k hk => ?_⟩
    · rw [h2, Pi.smul_apply, comp_apply, hgg q hq, smul_eq_mul, mul_pow, mul_div_assoc, ← mul_sub,
        abs_mul, abs_of_pos (pow_pos hc 2)]
      exact mul_le_mul_of_nonneg_left (hr q hq).1 (by positivity)
    · have h3 : ‖(g q).snd k‖ = c * ‖q.snd k‖ :=
        (norm_smul c (q.snd k)).trans (by rw [Real.norm_of_nonneg hc.le])
      have h4 : fderiv ℝ g' (g q) (planePoint 0 (Pi.single k ((g q).snd k))) =
          planePoint 0 (Pi.single k (q.snd k)) := by
        have h5 := ((hg'.differentiable (by simp) (g q + (0 : ℝ) • planePoint 0 (Pi.single k
          ((g q).snd k)))).hasFDerivAt).comp_hasDerivAt (0 : ℝ)
            (((hasDerivAt_id (0 : ℝ)).smul_const (planePoint (0 : E') (Pi.single k
              ((g q).snd k)))).const_add (g q))
        have h6 : (g' ∘ fun t : ℝ => g q + t • planePoint 0 (Pi.single k ((g q).snd k))) =
            fun t : ℝ => g' (g q) + t • planePoint 0 (Pi.single k (q.snd k)) := funext fun t => by
          refine congrArg₂ planePoint (x := ψ' (ψ q.fst + t • 0)) (x' := ψ' (ψ q.fst) + t • 0)
            (by simp) (y := c⁻¹ • (c • (q.snd : Fin N → ℂ) +
              t • (Pi.single k (c • q.snd k) : Fin N → ℂ)))
            (y' := c⁻¹ • c • (q.snd : Fin N → ℂ) + t • (Pi.single k (q.snd k) : Fin N → ℂ)) ?_
          rw [smul_add, Pi.single_smul, smul_comm t c, inv_smul_smul₀ hc.ne' (t • _)]
        have h7 := ((hasDerivAt_id (0 : ℝ)).smul_const (planePoint (0 : E) (Pi.single k
          (q.snd k)))).const_add (g' (g q))
        have h8 := h5.unique (h6 ▸ h7)
        rwa [one_smul, one_smul, zero_smul, add_zero] at h8
      rw [h3, fderiv_const_smul ((hf.contDiff.comp hg').differentiable (by simp) _), smul_apply,
        fderiv_comp _ (hf.contDiff.differentiable (by simp) _) (hg'.differentiable (by simp) _),
        ContinuousLinearMap.comp_apply, h4, hgg q hq, (hr q hq).2 k ?_, smul_eq_mul, mul_pow]
      rw [h3] at hk
      exact le_of_mul_le_mul_left hk hc

end SymplecticKhovanov
