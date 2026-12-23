/-
Good sides containing a good domain.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Family
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.CutSlide
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Independence
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.IndexShift

/-!
# Good sides of a good domain

A good domain is a regular sublevel `g ≤ 0` of a smooth function all of whose critical points in
it are non-degenerate and low. A good side of it is a splitting set containing it of a Morse
function with the germ of `g` about it. Every good domain has a good side, and its good sides
depend only on the domain and the germ of the function along its boundary.

## Main definitions and results

* `HandleCalculus.IsGoodDomain g N`, `HandleCalculus.IsGoodSide g N U`;
* `HandleCalculus.IsGoodDomain.exists_isGoodSide`: existence;
* `HandleCalculus.IsGoodSide.of_eventuallyEq_frontier`: the germ inside does not matter.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {g g' : M → ℝ} {N U : Set M}

/-- `N` is where the smooth function `g` is not positive, its level zero is regular and its
critical points in `N` are non-degenerate and low. -/
structure IsGoodDomain (g : M → ℝ) (N : Set M) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g
  eq_sublevel : N = {x | g x ≤ 0}
  regular : ∀ x, g x = 0 → ¬IsCriticalPoint (𝓡 3) g x
  nondegenerate : ∀ x ∈ N, IsCriticalPoint (𝓡 3) g x → IsNondegenerateCriticalPoint (𝓡 3) g x
  low : ∀ x ∈ N, IsCriticalPoint (𝓡 3) g x → IsLowCritical g x

/-- `U` contains `N` and is a splitting set of a Morse function which is `g` near `N`. -/
def IsGoodSide (g : M → ℝ) (N U : Set M) : Prop :=
  ∃ f : M → ℝ, IsMorseFunction (𝓡 3) f ∧ (∀ x ∈ N, f =ᶠ[𝓝 x] g) ∧ IsSplittingSet f U ∧ N ⊆ U

omit [IsManifold (𝓡 3) ∞ M] in
/-- An affine change by a non-zero factor keeps the non-degenerate critical points. -/
theorem isNondegenerateCriticalPoint_affine {f : M → ℝ} {x : M}
    (h : IsNondegenerateCriticalPoint (𝓡 3) f x) (a : ℝ) {c : ℝ} (hc : c ≠ 0) :
    IsNondegenerateCriticalPoint (𝓡 3) (fun z => a + c * f z) x := by
  obtain ⟨hi, h2, hcr, hnd⟩ := h
  have hcrit : IsCriticalPoint (𝓡 3) (fun z => a + c * f z) x := by
    have hd : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => a + c * f z) x
        (c • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x) :=
      ((hasMFDerivAt_const a x).add (hcr.1.hasMFDerivAt.const_smul c)).congr_mfderiv (zero_add _)
    exact ⟨hd.mdifferentiableAt, by rw [hd.mfderiv, hcr.2, smul_zero]; rfl⟩
  refine ⟨hi, contMDiffAt_const.add (contMDiffAt_const.mul h2), hcrit,
    fun u hu => hnd u fun v => ?_⟩
  have e : chartHessian (𝓡 3) (fun z => a + c * f z) x = c • chartHessian (𝓡 3) f x := by
    have e' : fderiv ℝ ((fun z => a + c * f z) ∘ (extChartAt (𝓡 3) x).symm) =
        c • fderiv ℝ (f ∘ (extChartAt (𝓡 3) x).symm) := by
      funext y
      rw [show (fun z => a + c * f z) ∘ (extChartAt (𝓡 3) x).symm =
        fun z => a + (c • (f ∘ (extChartAt (𝓡 3) x).symm)) z from rfl, fderiv_const_add]
      exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) c) y
    rw [chartHessian, chartHessian, e']
    exact congrFun (fderiv_const_smul_field (f := fderiv ℝ (f ∘ (extChartAt (𝓡 3) x).symm)) c) _
  have := hu v
  rw [e] at this
  simpa [hc] using this

variable [T2Space M] [CompactSpace M]

/-- A good domain has a Morse function with its germ. -/
theorem IsGoodDomain.exists_isMorseFunction (h : IsGoodDomain g N) :
    ∃ f : M → ℝ, IsMorseFunction (𝓡 3) f ∧ ∀ x ∈ N, f =ᶠ[𝓝 x] g := by
  have hg := h.contMDiff
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuous.continuousOn
  set B := |R| + 1
  set g₁ : M → ℝ := fun x => 1 / 2 + (4 * B)⁻¹ * g x
  have hB : 0 < B := by positivity
  have hg₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g₁ := contMDiff_const.add (contMDiff_const.mul hg)
  have hI : ∀ x, g₁ x ∈ Ioo (0 : ℝ) 1 := fun x => by
    have h1 : |g x| < B := by
      have := hR x trivial
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self R]
    have h2 := abs_lt.1 h1
    have h3 : (4 * B)⁻¹ * B = 1 / 4 := by field_simp
    have h4 : (0 : ℝ) < (4 * B)⁻¹ := by positivity
    constructor <;> simp only [g₁] <;> nlinarith
  have hnear : ∀ x ∈ N, ∀ᶠ y in 𝓝 x,
      IsCriticalPoint (𝓡 3) g₁ y → IsNondegenerateCriticalPoint (𝓡 3) g₁ y := by
    intro x hx
    have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => g q.2 :=
      hg.comp contMDiff_snd
    have hev := ((isOpen_setOf_critical_imp_nondegenerate (K := fun _ : ℝ => g) hF).mem_nhds
      (x := ((0 : ℝ), x)) (h.nondegenerate x hx))
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hev]
      with y hy hc
    refine isNondegenerateCriticalPoint_affine (hy ?_) _ (inv_ne_zero (by positivity))
    exact (isCriticalPoint_affine_iff (hg.mdifferentiableAt (by simp)) _
      (inv_ne_zero (by positivity))).1 hc
  obtain ⟨f₁, hf₁, -, hf₁g⟩ := exists_isMorseFunction_eq_near hg₁
    (h.eq_sublevel ▸ isClosed_le hg.continuous continuous_const : IsClosed N)
    (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]) hnear fun x _ => hI x
  refine ⟨fun x => -(2 * B) + 4 * B * f₁ x, ⟨contMDiff_const.add (contMDiff_const.mul hf₁.1),
    fun x hx => isNondegenerateCriticalPoint_affine (hf₁.2 x
      ((isCriticalPoint_affine_iff (hf₁.1.mdifferentiableAt (by simp)) _ (by positivity)).1 hx))
      _ (by positivity)⟩, fun x hx => ?_⟩
  filter_upwards [hf₁g x hx] with y hy
  simp only [hy, g₁]
  field_simp
  ring

omit [T2Space M] [CompactSpace M] in
/-- A pseudo-gradient of a function with the germ of a good domain is crossed outwards at its
boundary. -/
theorem IsGoodDomain.isFlowCut (h : IsGoodDomain g N) {f : M → ℝ} (hf : ∀ x ∈ N, f =ᶠ[𝓝 x] g)
    {X : M → E3} (hX : IsPseudoGradient f X) : IsFlowCut X g := ⟨h.contMDiff, fun x hx => by
  have hxN : x ∈ N := h.eq_sublevel ▸ hx.le
  have := hX.pos x fun hc =>
    h.regular x hx ((isCriticalPoint_iff_of_eventuallyEq (hf x hxN)).1 hc)
  rwa [show differential (𝓡 3) 𝓘(ℝ, ℝ) f x = differential (𝓡 3) 𝓘(ℝ, ℝ) g x from
    (hf x hxN).mfderiv_eq] at this⟩

omit [T2Space M] [CompactSpace M] in
/-- An orbit which is in a good domain was in it before, and so its backward limit is. -/
theorem IsGoodDomain.mem_of_tendsto_atBot (h : IsGoodDomain g N) {f : M → ℝ}
    (hf : ∀ x ∈ N, f =ᶠ[𝓝 x] g) {X : M → E3} (hX : IsPseudoGradient f X) {φ : ℝ → M → M}
    (hφ : IsFlowOf φ X) {x a : M} (hx : x ∈ N) (hlim : Tendsto (fun t => φ t x) atBot (𝓝 a)) :
    a ∈ N := by
  have hcut := h.isFlowCut hf hX
  refine (h.eq_sublevel ▸ isClosed_le h.contMDiff.continuous continuous_const :
    IsClosed N).mem_of_tendsto hlim ?_
  filter_upwards [eventually_lt_atBot 0] with t ht
  rw [h.eq_sublevel]
  by_contra hpos
  have := hcut.pos_of_lt hφ (s := t) (t := 0) (le_of_lt (not_le.1 hpos)) ht
  rw [hφ.map_zero] at this
  rw [h.eq_sublevel] at hx
  exact (not_le.2 this) hx

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- In a good domain a function with its germ has low critical points only. -/
theorem IsGoodDomain.isLowCritical_of_mem (h : IsGoodDomain g N) {f : M → ℝ}
    (hf : ∀ x ∈ N, f =ᶠ[𝓝 x] g) {x : M} (hx : x ∈ N) (hc : IsCriticalPoint (𝓡 3) f x) :
    IsLowCritical f x := by
  obtain ⟨-, L, hL⟩ := h.low x hx ((isCriticalPoint_iff_of_eventuallyEq (hf x hx)).1 hc)
  exact ⟨hc, L, fun v hv => by
    rw [chartHessian_congr_of_eventuallyEq (hf x hx)]; exact hL v hv⟩

/-- A splitting of a function with the germ of a good domain is moved by its flow to one with the
domain below. -/
theorem IsGoodDomain.exists_subset_low (h : IsGoodDomain g N) {f : M → ℝ}
    (hfm : IsMorseFunction (𝓡 3) f) (hf : ∀ x ∈ N, f =ᶠ[𝓝 x] g) {X : M → E3} {k : M → ℝ}
    (hs : IsSplitting f X k) {φ : ℝ → M → M} (hφ : IsFlowOf φ X) :
    ∃ s : ℝ, IsSplitting f X (fun x => k (φ s x)) ∧ ∀ x ∈ N, k (φ s x) < 0 := by
  have hX := hs.pseudoGradient
  have hψ := hX.isLyapunovFlow hfm hφ
  have hlow : ∀ x ∈ N, ∃ t : ℝ, k (φ t x) < 0 := fun x hx => by
    obtain ⟨a, ha, hal⟩ := hψ.reverse.exists_tendsto x
    have hbot : Tendsto (fun t => φ t x) atBot (𝓝 a) := by
      simpa [comp_def] using hal.comp tendsto_neg_atBot_atTop
    have haN := h.mem_of_tendsto_atBot hf hX hφ hx hbot
    have hac := hX.eq_zero_iff.1 ha
    have hneg := (hs.neg_iff a hac).2 (h.isLowCritical_of_mem hf haN hac)
    exact (((hs.cut.contMDiff.continuous.tendsto a).comp hbot).eventually
      (eventually_lt_nhds hneg)).exists
  have hNc : IsCompact N :=
    (h.eq_sublevel ▸ isClosed_le h.contMDiff.continuous continuous_const : IsClosed N).isCompact
  obtain ⟨S, hS⟩ := hNc.elim_finite_subcover (fun t : ℝ => {x | k (φ t x) < 0})
    (fun t => isOpen_lt (hs.cut.contMDiff.continuous.comp (hφ.continuous.comp
      (continuous_const.prodMk continuous_id))) continuous_const)
    fun x hx => mem_iUnion.2 (hlow x hx)
  obtain ⟨s, hsS⟩ := S.finite_toSet.bddBelow
  refine ⟨s, ⟨hX, hs.cut.comp_flow hφ s, fun p hp => ?_⟩, fun x hx => ?_⟩
  · rw [hφ.eq_self_of_field_eq_zero hX.contMDiff_field (hX.eq_zero p hp)]
    exact hs.neg_iff p hp
  · obtain ⟨t, ht, htx⟩ := mem_iUnion₂.1 (hS hx)
    rcases (hsS ht).eq_or_lt with rfl | hlt
    · exact htx
    by_contra! hp
    exact htx.not_gt (hs.cut.pos_of_lt hφ hp hlt)

/-- Every good domain has a good side. -/
theorem IsGoodDomain.exists_isGoodSide (h : IsGoodDomain g N) : ∃ U, IsGoodSide g N U := by
  obtain ⟨f, hfm, hf⟩ := h.exists_isMorseFunction
  obtain ⟨-, X, k, hs, rfl⟩ := hfm.exists_isSplittingSet
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hs.pseudoGradient.contMDiff_field
  obtain ⟨s, hs', hN⟩ := h.exists_subset_low hfm hf hs hφ
  exact ⟨_, f, hfm, hf, ⟨X, _, hs', rfl⟩, hN⟩

/-- A good side stays one when the function is changed inside the domain to another one of a good
domain with the same germ along the boundary. -/
theorem IsGoodSide.of_eventuallyEq_frontier (h : IsGoodSide g N U) (hg : IsGoodDomain g N)
    (hg' : IsGoodDomain g' N) (heq : ∀ x ∈ frontier N, g' =ᶠ[𝓝 x] g) : IsGoodSide g' N U := by
  classical
  obtain ⟨f, hfm, hf, ⟨X, k, hs, rfl⟩, hNU⟩ := h
  set f' : M → ℝ := fun x => if x ∈ N then g' x else f x
  have hNc : IsClosed N := hg.eq_sublevel ▸ isClosed_le hg.contMDiff.continuous continuous_const
  have hin : ∀ x ∈ N, f' =ᶠ[𝓝 x] g' := fun x hx => by
    by_cases hxi : x ∈ interior N
    · filter_upwards [isOpen_interior.mem_nhds hxi] with y hy using if_pos (interior_subset hy)
    · filter_upwards [heq x ⟨subset_closure hx, hxi⟩, hf x hx] with y h₁ h₂
      by_cases hy : y ∈ N
      · exact if_pos hy
      · rw [show f' y = f y from if_neg hy, h₁, h₂]
  have hout : ∀ x ∉ N, f' =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [hNc.isOpen_compl.mem_nhds hx] with y hy using if_neg hy
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f' := fun x => by
    by_cases hx : x ∈ N
    · exact (hg'.contMDiff x).congr_of_eventuallyEq (hin x hx)
    · exact (hfm.1 x).congr_of_eventuallyEq (hout x hx)
  have hfm' : IsMorseFunction (𝓡 3) f' := ⟨hsm, fun x hx => by
    by_cases hxN : x ∈ N
    · exact (hg'.nondegenerate x hxN ((isCriticalPoint_iff_of_eventuallyEq (hin x hxN)).1
        hx)).congr_of_eventuallyEq (hin x hxN)
    · exact (hfm.2 x ((isCriticalPoint_iff_of_eventuallyEq (hout x hxN)).1
        hx)).congr_of_eventuallyEq (hout x hxN)⟩
  set L : Set M := {x | k x = 0}
  have hLc : IsClosed L := isClosed_eq hs.cut.contMDiff.continuous continuous_const
  have hLN : ∀ x ∈ L, x ∉ N := fun x hx hxN => (hNU hxN : k x < 0).ne hx
  have hLcrit : ∀ p, IsCriticalPoint (𝓡 3) f' p → p ∉ L := fun p hp hpL =>
    hs.cut.ne_zero_of_field_eq_zero (hs.pseudoGradient.eq_zero p
      ((isCriticalPoint_iff_of_eventuallyEq (hout p (hLN p hpL))).1 hp)) hpL
  obtain ⟨i, e, he, hdis, hdisL⟩ := hfm'.exists_normalCharts hLc hLcrit
  have : Finite {p // IsCriticalPoint (𝓡 3) f' p} := hfm'.finite_setOf_isCriticalPoint.to_subtype
  obtain ⟨Z, hZ, hZX, -⟩ := exists_linearField hfm'.1 (fun q => (he q).2.1) (fun q => q.2)
    (fun p hp => ⟨⟨p, hp⟩, rfl⟩) hdis (K := fun q => {q.1}) (fun q => isClosed_singleton)
    (fun q => singleton_subset_iff.2 (he q).2.1.mem_source) (fun q => rfl) hdisL X fun x₀ hx₀ => by
      by_cases hxL : x₀ ∈ L
      · refine ⟨Nᶜ, hNc.isOpen_compl.mem_nhds (hLN x₀ hxL), fun y => X y,
          hs.pseudoGradient.contMDiff_field.contMDiffOn, fun y hy => ⟨fun hyc => ?_, fun _ => rfl⟩⟩
        rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) f' y = differential (𝓡 3) 𝓘(ℝ, ℝ) f y from
          (hout y hy).mfderiv_eq]
        exact hs.pseudoGradient.pos y fun hc => hyc
          ((isCriticalPoint_iff_of_eventuallyEq (hout y hy)).2 hc)
      · obtain ⟨W, hW, V, hV, hVp⟩ := exists_local_field_pos hfm'.1 hx₀
        exact ⟨_, inter_mem hW (hLc.isOpen_compl.mem_nhds hxL), V, hV.mono inter_subset_left,
          fun y hy => ⟨fun _ => hVp y hy.1, fun hyL => absurd hyL hy.2⟩⟩
  refine ⟨f', hfm', hin, ⟨Z, k, ⟨hZ, ⟨hs.cut.contMDiff, fun x hx =>
    (hs.cut.pos x hx).trans_eq (by rw [hZX hx])⟩, fun p hp => ?_⟩, rfl⟩, hNU⟩
  by_cases hpN : p ∈ N
  · exact iff_of_true (hNU hpN) (hg'.isLowCritical_of_mem hin hpN hp)
  · have hc := (isCriticalPoint_iff_of_eventuallyEq (hout p hpN)).1 hp
    rw [hs.neg_iff p hc]
    refine ⟨fun hl => ⟨hp, ?_⟩, fun hl => ⟨hc, ?_⟩⟩ <;> obtain ⟨-, P, hP⟩ := hl <;>
      refine ⟨P, fun v hv => ?_⟩
    · rw [chartHessian_congr_of_eventuallyEq (hout p hpN)]; exact hP v hv
    · rw [← chartHessian_congr_of_eventuallyEq (hout p hpN)]; exact hP v hv

end HandleCalculus

end
