/-
Dual lines in a collar.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.DualLine

/-!
# Dual lines in a collar

If a curve consists of straight lines in the collar of a surface, a line which is dual to the curve
gives lines on the slices of the collar.  It may be changed in the collar, as long as the slices
stay dual to the same points.

## Main results

* `FurtherProofs.InstantonKnot.IsLineOf.slice`: the lines on the slices.
* `FurtherProofs.InstantonKnot.IsLineOf.exists_change`: they may be changed.
* `FurtherProofs.InstantonKnot.IsLineOf.exists_constant_along`: the line becomes constant along
  the collar.
* `FurtherProofs.InstantonKnot.IsLineOf.exists_homotopic_along`: and any line which is homotopic
  to it.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function Filter

namespace FurtherProofs.InstantonKnot

variable {E E' H H' S Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] [TopologicalSpace Y]
  [ChartedSpace H Y] {u : S × ℝ → Y} {w : Set Y} {F : Set S} {L : Y → Matrix (Fin 2) (Fin 2) ℂ}

/-- Over the curve the product of the two components is zero. -/
theorem IsLineOf.apply_eq_zero (hL : IsLineOf I w L) {y : Y} (hy : y ∈ w) : L y 0 1 = 0 := by
  obtain ⟨s, hs⟩ := hL.exists_projectsOnto y
  have h := (hL.eq_zero_iff y).2 hy
  rw [hs.apply_eq, Complex.mul_conj, Complex.ofReal_eq_zero, map_eq_zero] at h
  rw [hs.apply_eq, h, zero_mul]

/-- The derivative along a collar in which the curve is straight. -/
theorem IsLineOf.mfderiv_apply_collar (hL : IsLineOf I w L)
    (hu : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ u) {s : S} (hw : ∀ t, u (s, t) ∈ w) (x : ℝ)
    (v : TangentSpace (J.prod 𝓘(ℝ, ℝ)) (s, x)) :
    mfderiv I 𝓘(ℝ, ℂ) (fun y => L y 0 1) (u (s, x)) (mfderiv (J.prod 𝓘(ℝ, ℝ)) I u (s, x) v) =
      mfderiv J 𝓘(ℝ, ℂ) (fun s => L (u (s, x)) 0 1) s v.1 := by
  have h1 : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => L y 0 1) (u (s, x)) :=
    (hL.contMDiff 0 1).mdifferentiableAt (by simp)
  have h2 := (hu (s, x)).mdifferentiableAt (by simp)
  have h4 : (fun t => L (u (s, t)) 0 1) = fun _ => (0 : ℂ) :=
    funext fun t => hL.apply_eq_zero (hw t)
  refine (mfderiv_comp_apply (s, x) h1 h2 v).symm.trans
    ((mfderiv_prod_eq_add_apply (v := v) (h1.comp (s, x) h2)).trans ?_)
  change mfderiv J 𝓘(ℝ, ℂ) (fun s => L (u (s, x)) 0 1) s v.1 +
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t => L (u (s, t)) 0 1) x v.2 = _
  rw [h4, mfderiv_const]
  exact add_zero _

/-- A dual line gives dual lines on the slices of a collar in which the curve is straight. -/
theorem IsLineOf.slice (hL : IsLineOf I w L) (hu : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ u)
    (hw : u ⁻¹' w = F ×ˢ univ) (x : ℝ) : IsLineOf J F fun s => L (u (s, x)) := by
  have hmem (s : S) (t : ℝ) : u (s, t) ∈ w ↔ s ∈ F := by
    rw [← mem_preimage, hw, mem_prod]
    exact and_iff_left trivial
  refine ⟨⟨fun a b => (hL.contMDiff a b).comp (hu.contMDiff.comp
    (contMDiff_id.prodMk contMDiff_const)), fun s => hL.exists_projectsOnto _⟩,
    fun s => (hL.eq_zero_iff _).trans (hmem s x), fun s hs z => ?_⟩
  obtain ⟨v, hv⟩ := hL.surjective_mfderiv _ ((hmem s x).2 hs) z
  obtain ⟨v', rfl⟩ := ((hu (s, x)).mfderivToContinuousLinearEquiv (by simp)).surjective v
  exact ⟨v'.1, (hL.mfderiv_apply_collar hu (fun t => (hmem s t).2 hs) x v').symm.trans hv⟩

/-- A dual line may be changed in a collar, as long as the slices stay dual to the same points. -/
theorem IsLineOf.exists_change [CompactSpace S] [T2Space Y] (hL : IsLineOf I w L)
    (hu : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ u) (hi : Injective u)
    (hw : u ⁻¹' w = F ×ˢ univ) {G : S × ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ a b, ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ fun p => G p a b)
    (hF : ∀ x, IsLineOf J F fun s => G (s, x)) {C : ℝ}
    (hC : ∀ s x, C ≤ |x| → G (s, x) = L (u (s, x))) :
    ∃ L', IsLineOf I w L' ∧ (∀ p, L' (u p) = G p) ∧ ∀ y ∉ range u, L' y = L y := by
  have h1 (p : S × ℝ) : extend u G L (u p) = G p := hi.extend_apply G L p
  have hK : IsClosed (u '' univ ×ˢ Icc (-C) C) :=
    ((isCompact_univ.prod isCompact_Icc).image hu.contMDiff.continuous).isClosed
  have h2 {y : Y} (hy : y ∉ u '' univ ×ˢ Icc (-C) C) : extend u G L =ᶠ[𝓝 y] L := by
    filter_upwards [hK.isOpen_compl.mem_nhds hy] with z hz
    by_cases h : ∃ p, u p = z
    · obtain ⟨⟨s, x⟩, rfl⟩ := h
      refine (h1 _).trans (hC s x (le_of_not_gt fun hx => hz (mem_image_of_mem u ⟨trivial, ?_⟩)))
      exact abs_le.1 hx.le
    · exact extend_apply' G L z h
  have h3 (y : Y) : (∃ p, u p = y) ∨ extend u G L =ᶠ[𝓝 y] L := by
    by_cases hy : y ∈ u '' univ ×ˢ Icc (-C) C
    · exact .inl (image_subset_range _ _ hy)
    · exact .inr (h2 hy)
  have h4 (a b : Fin 2) (p : S × ℝ) :
      ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => extend u G L y a b) (u p) := by
    refine (hu p).contMDiffAt_comp_iff.1 ?_
    have : (fun y => extend u G L y a b) ∘ u = fun p => G p a b := funext fun q => by
      rw [comp_apply, h1]
    rw [this]
    exact hG a b p
  refine ⟨extend u G L, ⟨⟨fun a b y => ?_, fun y => ?_⟩, fun y => ?_, fun y hy => ?_⟩, h1,
    fun y hy => extend_apply' G L y hy⟩
  · rcases h3 y with ⟨p, rfl⟩ | h
    · exact h4 a b p
    · exact (hL.contMDiff a b y).congr_of_eventuallyEq (h.mono fun z hz => congrFun₂ hz a b)
  · rcases h3 y with ⟨p, rfl⟩ | h
    · rw [h1]
      exact (hF p.2).exists_projectsOnto p.1
    · rw [h.eq_of_nhds]
      exact hL.exists_projectsOnto y
  · rcases h3 y with ⟨p, rfl⟩ | h
    · rw [h1, ← mem_preimage, hw, mem_prod]
      exact ((hF p.2).eq_zero_iff p.1).trans (and_iff_left trivial).symm
    · rw [h.eq_of_nhds]
      exact hL.eq_zero_iff y
  · rcases h3 y with ⟨⟨s, x⟩, rfl⟩ | h
    · intro z
      rw [← mem_preimage, hw] at hy
      obtain ⟨v, hv⟩ := (hF x).surjective_mfderiv s hy.1 z
      have h5 : MDifferentiableAt (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ)
          ((fun y => extend u G L y 0 1) ∘ u) (s, x) :=
        ((h4 0 1 _).comp (s, x) (hu (s, x)).contMDiffAt).mdifferentiableAt (by simp)
      refine ⟨mfderiv (J.prod 𝓘(ℝ, ℝ)) I u (s, x) (v, (0 : ℝ)), ?_⟩
      refine (mfderiv_comp_apply (s, x) ((h4 0 1 _).mdifferentiableAt (by simp))
        ((hu (s, x)).mdifferentiableAt (by simp)) _).symm.trans
          ((mfderiv_prod_eq_add_apply h5).trans ?_)
      have h6 : (fun t => ((fun y => extend u G L y 0 1) ∘ u) (t, x)) = fun t => G (t, x) 0 1 :=
        funext fun t => congrFun₂ (h1 (t, x)) 0 1
      rw [h6]
      exact (congrArg _ (map_zero _)).trans ((add_zero _).trans hv)
    · have h5 : (fun y => extend u G L y 0 1) =ᶠ[𝓝 y] fun y => L y 0 1 :=
        h.mono fun z hz => congrFun₂ hz 0 1
      rw [h5.mfderiv_eq]
      exact hL.surjective_mfderiv y hy

/-- A dual line may be made constant along a collar. -/
theorem IsLineOf.exists_constant_along [CompactSpace S] [T2Space Y] (hL : IsLineOf I w L)
    (hu : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ u) (hi : Injective u)
    (hw : u ⁻¹' w = F ×ˢ univ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ L', IsLineOf I w L' ∧ (∀ s x, |x| ≤ c → L' (u (s, x)) = L (u (s, 0))) ∧
      ∀ y ∉ range u, L' y = L y := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ => x * Real.smoothTransition (x ^ 2 - c ^ 2) := by fun_prop
  obtain ⟨L', hL', h, h'⟩ := hL.exists_change hu hi hw
    (G := fun p => L (u (p.1, p.2 * Real.smoothTransition (p.2 ^ 2 - c ^ 2))))
    (fun a b => (hL.contMDiff a b).comp (hu.contMDiff.comp
      (contMDiff_fst.prodMk (h1.contMDiff.comp contMDiff_snd))))
    (fun x => hL.slice hu hw (x * Real.smoothTransition (x ^ 2 - c ^ 2))) (C := c + 1)
    fun s x hx => by
      rw [Real.smoothTransition.one_of_one_le, mul_one]
      nlinarith [sq_abs x]
  refine ⟨L', hL', fun s x hx => (h _).trans ?_, h'⟩
  have h2 : x ^ 2 - c ^ 2 ≤ 0 := by nlinarith [sq_abs x, abs_nonneg x]
  rw [Real.smoothTransition.zero_of_nonpos h2, mul_zero]

/-- In the middle of a collar a dual line may be changed to one that is homotopic to it. -/
theorem IsLineOf.exists_homotopic_along [CompactSpace S] [T2Space Y] (hL : IsLineOf I w L)
    (hu : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ u) (hi : Injective u)
    (hw : u ⁻¹' w = F ×ˢ univ) {c : ℝ} (hc : 0 ≤ c) {p : S → Matrix (Fin 2) (Fin 2) ℂ}
    {G : S × ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ a b, ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ fun p => G p a b)
    (hF : ∀ x, IsLineOf J F fun s => G (s, x)) (h0 : ∀ s, ∀ x ≤ 0, G (s, x) = p s)
    (h1 : ∀ s x, 1 ≤ x → G (s, x) = L (u (s, 0))) :
    ∃ L', IsLineOf I w L' ∧ (∀ s x, |x| ≤ c → L' (u (s, x)) = p s) ∧
      ∀ y ∉ range u, L' y = L y := by
  obtain ⟨L₁, hL₁, h2, h2'⟩ := hL.exists_constant_along hu hi hw (c := c + 2) (by linarith)
  have h3 {s : S} {x : ℝ} (hx : c + 1 ≤ |x|) (hx' : |x| ≤ c + 2) :
      G (s, x ^ 2 - c ^ 2) = L₁ (u (s, x)) := by
    rw [h2 s x hx', h1]
    nlinarith [sq_abs x]
  classical
  have h4 : ∀ s x, |x| < c + 2 → (if |x| ≤ c + 1 then G (s, x ^ 2 - c ^ 2) else L₁ (u (s, x))) =
      G (s, x ^ 2 - c ^ 2) := fun s x hx => by
    split_ifs with h
    · rfl
    · exact (h3 (le_of_not_ge h) hx.le).symm
  have h5 : ∀ s x, c + 1 ≤ |x| → (if |x| ≤ c + 1 then G (s, x ^ 2 - c ^ 2) else L₁ (u (s, x))) =
      L₁ (u (s, x)) := fun s x hx => by
    split_ifs with h
    · exact h3 hx (by linarith)
    · rfl
  have h6 (a b : Fin 2) : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ fun p : S × ℝ =>
      (if |p.2| ≤ c + 1 then G (p.1, p.2 ^ 2 - c ^ 2) else L₁ (u p)) a b := fun p => by
    rcases lt_or_ge |p.2| (c + 2) with hp | hp
    · have h7 : ContDiff ℝ ∞ fun x : ℝ => x ^ 2 - c ^ 2 := by fun_prop
      refine ((hG a b).comp (contMDiff_fst.prodMk
        (h7.contMDiff.comp contMDiff_snd)) p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_snd.abs continuous_const).mem_nhds hp] with q hq
      exact congrFun₂ (h4 q.1 q.2 hq) a b
    · refine ((hL₁.contMDiff a b).comp hu.contMDiff p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_snd.abs).mem_nhds
        (show c + 1 < |p.2| by linarith)] with q hq
      exact congrFun₂ (h5 q.1 q.2 hq.le) a b
  obtain ⟨L', hL', h7, h7'⟩ := hL₁.exists_change hu hi hw h6 (fun x => by
    by_cases hx : |x| ≤ c + 1
    · simpa only [if_pos hx] using hF _
    · simpa only [if_neg hx] using hL₁.slice hu hw x) h5
  refine ⟨L', hL', fun s x hx => (h7 _).trans ?_, fun y hy => (h7' y hy).trans (h2' y hy)⟩
  rw [h4 s x (by linarith), h0]
  nlinarith [sq_abs x, abs_nonneg x]

end FurtherProofs.InstantonKnot
