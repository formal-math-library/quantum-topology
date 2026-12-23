import Canon.Bridge.Proofs.Knot.Link
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Family
import Canon.Published3.Knot.LinkFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth families of links in space

`Canon.CurveFamily` is a smooth family of links in `ℝ³` whose components have period one and are
split into their projection to the plane and their height. It is an official family of links
(`Published3.LinkFamily`), with components of period `2π`. Outside the time interval `[0, 1]` the
curves of an official family need not be closed; between the times `0` and `1` every official family
is a `Canon.CurveFamily`.

## Main results

* `Published3.Links.LinkFamilies.existsUnique_linkFamily`: every family of the proofs is an official
  one.
* `Published3.Links.LinkFamilies.exists_curveFamily`: every official family is one of the proofs,
  for the times in `[0, 1]`.
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Published3.Links.LinkFamilies

section Periodic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℝ → V}

/-- A moving curve that is closed between the times `0` and `1`, and smooth at all times, agrees at
these times with one that is closed at all times. -/
theorem exists_periodic (hf : ContDiff ℝ ∞ f)
    (hp : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, f (τ, s + 1) = f (τ, s)) :
    ∃ g : ℝ × ℝ → V, ContDiff ℝ ∞ g ∧ (∀ τ s, g (τ, s + 1) = g (τ, s)) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, g (τ, s) = f (τ, s) := by
  let φ := smoothTransition
  let H : ℝ × ℝ → V := fun q => (1 - φ (q.2 + 1)) • f (q.1, q.2 + 1) +
    (φ (q.2 + 1) - φ q.2) • f (q.1, q.2) + φ q.2 • f (q.1, q.2 - 1)
  have hφ : ContDiff ℝ ∞ φ := smoothTransition.contDiff
  have hH : ContDiff ℝ ∞ H := by
    have h1 : ∀ c : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ => f (q.1, q.2 + c) := fun c =>
      hf.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))
    have h2 : ∀ c : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ => φ (q.2 + c) := fun c =>
      hφ.comp (contDiff_snd.add contDiff_const)
    have h3 := (((contDiff_const (c := (1 : ℝ))).sub (h2 1)).smul (h1 1)).add
      ((((h2 1).sub (h2 0)).smul (h1 0)).add ((h2 0).smul (h1 (-1))))
    refine (congrArg (ContDiff ℝ ∞) (funext fun q => ?_)).mpr h3
    simp [H, add_assoc, sub_eq_add_neg]
  have hshift : ∀ τ x, -1 < x → x < 0 → H (τ, x + 1) = H (τ, x) := fun τ x h1 h2 => by
    have e1 : φ (x + 1 + 1) = 1 := smoothTransition.one_of_one_le (by linarith)
    have e2 : φ x = 0 := smoothTransition.zero_of_nonpos h2.le
    simp only [H, e1, e2]
    simp
  refine ⟨fun q => H (q.1, Int.fract q.2), contDiff_iff_contDiffAt.2 fun q => ?_, fun τ s => ?_,
    fun τ hτ s => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun r : ℝ × ℝ => H (r.1, r.2 - ⌊q.2⌋) :=
      hH.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
    refine h1.contDiffAt.congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ r : ℝ × ℝ in nhds q, r.2 ∈ Ioo ((⌊q.2⌋ : ℝ) - 1) (⌊q.2⌋ + 1) :=
      continuous_snd.continuousAt.eventually (Ioo_mem_nhds (by linarith [Int.floor_le q.2])
        (Int.lt_floor_add_one q.2))
    filter_upwards [h2] with r hr
    rcases le_or_gt (⌊q.2⌋ : ℝ) r.2 with h3 | h3
    · rw [Int.fract, (Int.floor_eq_iff (z := ⌊q.2⌋)).2 ⟨h3, hr.2⟩]
    · have h4 : Int.fract r.2 = r.2 - ⌊q.2⌋ + 1 := by
        rw [Int.fract, (Int.floor_eq_iff (z := ⌊q.2⌋ - 1)).2
          ⟨by push_cast; exact hr.1.le, by push_cast; linarith⟩]
        push_cast
        ring
      rw [h4, hshift _ _ (by linarith [hr.1]) (by linarith)]
  · simp only [Int.fract_add_one]
  · have h1 : Function.Periodic (fun s => f (τ, s)) 1 := hp τ hτ
    have h2 : ∀ x, H (τ, x) = f (τ, x) := fun x => by
      have e1 : f (τ, x + 1) = f (τ, x) := h1 x
      have e2 : f (τ, x - 1) = f (τ, x) := h1.sub_eq x
      simp only [H, e1, e2, ← add_smul]
      rw [sub_add_sub_cancel, sub_add_cancel, one_smul]
    have h3 := h1.sub_int_mul_eq (x := s) ⌊s⌋
    rw [mul_one] at h3
    exact (h2 _).trans h3

end Periodic

/-- A family of links of the proofs as an official family. -/
def linkFamily (F : Canon.CurveFamily) :
    LinkFamily (𝓡 3) (EuclideanSpace ℝ (Fin 3)) F.numComponents where
  toFun τ i s := !₂[(F.plane i (τ, (2 * π)⁻¹ * s)).1, (F.plane i (τ, (2 * π)⁻¹ * s)).2,
    F.height i (τ, (2 * π)⁻¹ * s)]
  contMDiff' i := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, (2 * π)⁻¹ * p.2) :=
      contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
    refine (contDiff_euclidean.2 fun j => ?_).contMDiff
    fin_cases j
    · exact ((F.contDiff_plane i).comp h).fst
    · exact ((F.contDiff_plane i).comp h).snd
    · exact (F.contDiff_height i).comp h
  exists_link' τ hτ := ⟨Knot.Link.ofPeriodOne (F.link hτ) (Equiv.refl _), rfl⟩

/-- **Families of links of the proofs are official families**: each one is a `LinkFamily` with the
same positions, for components of period `2π` in place of one, and the `LinkFamily` is unique. -/
theorem existsUnique_linkFamily (F : Canon.CurveFamily) :
    ∃! L : LinkFamily (𝓡 3) (EuclideanSpace ℝ (Fin 3)) F.numComponents, ∀ τ i s,
      L.toFun τ i (2 * π * s) =
        !₂[(F.plane i (τ, s)).1, (F.plane i (τ, s)).2, F.height i (τ, s)] := by
  have hp : 2 * π ≠ 0 := by positivity
  refine ⟨linkFamily F, fun τ i s => ?_, fun L hL => ?_⟩
  · simp only [linkFamily, inv_mul_cancel_left₀ hp]
  · have h : L.toFun = (linkFamily F).toFun := by
      funext τ i s
      have h1 := hL τ i ((2 * π)⁻¹ * s)
      rwa [mul_inv_cancel_left₀ hp] at h1
    cases L
    cases h
    rfl

/-- **Official families of links are families of the proofs** at the times from `0` to `1`, with the
same positions, for components of period one in place of `2π`. -/
theorem exists_curveFamily {n : ℕ} (L : LinkFamily (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (F : Canon.CurveFamily) (e : Fin n ≃ Fin F.numComponents), ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i s,
      L.toFun τ i (2 * π * s) =
        !₂[(F.plane (e i) (τ, s)).1, (F.plane (e i) (τ, s)).2, F.height (e i) (τ, s)] := by
  have hp : 2 * π ≠ 0 := by positivity
  have hL : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => L.toFun p.1 i p.2 := fun i => by
    have h := L.contMDiff' i
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiff
  choose K hK using L.exists_link'
  choose g hg hper hgL using fun i => exists_periodic (f := fun p => L.toFun p.1 i (2 * π * p.2))
    ((hL i).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))) fun τ hτ s => by
      simp only [mul_add, mul_one, ← hK τ hτ]
      exact (K τ hτ).periodic i _
  have hg' : ∀ i (j : Fin 3), ContDiff ℝ ∞ fun p => g i p j := fun i j =>
    contDiff_euclidean.1 (hg i) j
  have hgK : ∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1) i s, g i (τ, s) = K τ hτ i (2 * π * s) :=
    fun τ hτ i s => by rw [hgL i τ hτ, hK]
  have hv : ∀ v w : EuclideanSpace ℝ (Fin 3), (v 0, v 1) = (w 0, w 1) → v 2 = w 2 → v = w :=
    fun v w h h' => by
      ext j
      fin_cases j
      exacts [congrArg Prod.fst h, congrArg Prod.snd h, h']
  refine ⟨⟨n, fun i p => (g i p 0, g i p 1), fun i p => g i p 2,
    fun i => (hg' i 0).prodMk (hg' i 1), fun i => hg' i 2,
    fun i τ t => by rw [hper], fun i τ t => by rw [hper],
    fun τ hτ i j s t h h' => ?_, fun τ hτ i t => ?_⟩, Equiv.refl _, fun τ hτ i s => ?_⟩
  · have h1 := hv _ _ h h'
    rw [hgK τ hτ, hgK τ hτ] at h1
    obtain ⟨hij, k, hk⟩ := (K τ hτ).injective h1
    refine ⟨hij, -k, mul_left_cancel₀ hp ?_⟩
    push_cast
    linear_combination -hk
  · by_contra hne
    push Not at hne
    have hd : DifferentiableAt ℝ (g i) (τ, t) := (hg i).differentiable (by simp) _
    have h0 := Canon.partialParam_clm
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))) hd
    have h2 := Canon.partialParam_clm (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) hd
    have h3 : Canon.partialParam (g i) (τ, t) = 0 :=
      hv _ _ (h0.symm.trans hne.1) (h2.symm.trans hne.2)
    have h4 := (Canon.hasDerivAt_param hd).deriv
    simp only [hgK τ hτ] at h4
    rw [Knot.Link.deriv_curve_comp_const_mul, h3] at h4
    exact smul_ne_zero hp ((K τ hτ).deriv_ne_zero i _) h4
  · exact (hgL i τ hτ s).symm.trans (hv _ _ rfl rfl)

end Published3.Links.LinkFamilies
