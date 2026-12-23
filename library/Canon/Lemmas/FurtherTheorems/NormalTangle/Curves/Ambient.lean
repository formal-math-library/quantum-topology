/-
Ambient isotopies of smooth families of framed curves.
-/
import Canon.Lemmas.Analysis.LipschitzClamp
import Canon.Lemmas.Bordism.Higher.FamilyIsotopy
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Heights
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Ambient isotopies of families of framed curves

A smooth family of framed tangles is carried along by an isotopy of the space: there are
diffeomorphisms `Θ u` of the space, smooth in `u`, that take the curves at time `0` to the curves
at time `u`.  They keep the heights far below and far above the cube, and they move no point far to
its left or right.

The isotopy is the flow of a field of vectors `(W y, 1)` tangent to the family.  Below and above the
cube the curves are vertical, so there `W` can be made horizontal and independent of the height.

## Main result

* `FurtherTheorems.FramedCurves.IsFamily.exists_ambient`: the isotopy.
-/

open Set Filter Topology HigherBord
open scoped ContDiff NNReal

noncomputable section

namespace FurtherTheorems

section Field

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} {T : Set (E × ℝ)} {f : E × ℝ → ι → E}

/-- There is a smooth field of vectors `(W y, 1)` that are tangent to a family. -/
theorem exists_tangent_field (hT : IsClosed T) (h : ∀ y ∈ T, IsFramedAt T f y) :
    ∃ W : E × ℝ → E, ContDiff ℝ ∞ W ∧ ∀ y ∈ T, IsTangent T y (W y, 1) := by
  obtain ⟨W, hW⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞))
    (modelWithCornersSelf ℝ (E × ℝ)) (t := fun y => {w : E | y ∈ T → IsTangent T y (w, 1)})
    (fun y w₁ h₁ w₂ h₂ a b _ _ hab hy c F hF => by
      have h3 : ((a • w₁ + b • w₂, 1) : E × ℝ) = a • (w₁, 1) + b • (w₂, 1) := by
        simp [hab]
      rw [h3, map_add, map_smul, map_smul, h₁ hy c F hF, h₂ hy c F hF]
      simp) fun y => by
      by_cases hy : y ∈ T
      · obtain ⟨L, U, hU, hyU, hL, hLT⟩ := IsSubmersiveOnAt.exists_tangent_lift (S := ℝ)
          (P := ContinuousLinearMap.snd ℝ E ℝ) (T := ⊤) (h y hy).submersive
          (fun _ _ _ _ => trivial) (W := fun _ => ContinuousLinearMap.id ℝ ℝ)
          (.of_forall fun _ => contDiffAt_const) fun _ _ => trivial
        refine ⟨U, hU.mem_nhds hyU, fun z => (L z 1).1, ?_, fun z hz hzT => ?_⟩
        · exact contMDiffOn_iff_contDiffOn.2 (hL.clm_apply contDiffOn_const).fst
        · obtain ⟨h1, h2⟩ := hLT z hz hzT 1
          rwa [show L z 1 = ((L z 1).1, 1) from Prod.ext rfl h2] at h1
      · exact ⟨Tᶜ, hT.isOpen_compl.mem_nhds hy, fun _ => 0, contMDiffOn_const,
          fun z hz hzT => absurd hzT hz⟩
  exact ⟨W, W.contMDiff.contDiff, hW⟩

end Field

namespace FramedCurves

variable {k : ℕ} {a b : List Bool} {T : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ)}
  {f : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

/-- Standard curves are vertical. -/
theorem IsStandard.add_up_mem_iff {S : Set (EuclideanSpace ℝ (Fin (k + 2)))}
    {g : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
    {s : Set ℝ} (h : IsStandard S g s a) {x : EuclideanSpace ℝ (Fin (k + 2))} {c : ℝ}
    (hx : x height ∈ s) (hc : x height + c ∈ s) : x + c • up k ∈ S ↔ x ∈ S := by
  obtain ⟨l, -, -, hl⟩ := h
  have h1 : (x + c • up k) height = x height + c := by simp [up]
  rw [(hl x hx).1, (hl _ (h1 ▸ hc)).1]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  simpa [FramedCurves.raise] using raise_eq_place (ψ := fun q => q.1 + c) (y := (x, 0)) (r := p.1)

/-- Where the curves are vertical, a field that is tangent at one height gives one at the others,
and its vertical part may be changed. -/
theorem IsFamily.isTangent_sub_up (h : IsFamily a b T f) {s : Set ℝ} (hs : IsOpen s)
    (hv : ∀ (x : EuclideanSpace ℝ (Fin (k + 2))) (u c : ℝ), x height ∈ s → x height + c ∈ s →
      ((x + c • up k, u) ∈ T ↔ (x, u) ∈ T)) {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ} (hy : y ∈ T)
    {c : ℝ} (hys : y.1 height ∈ s) (hcs : y.1 height + c ∈ s) {w : EuclideanSpace ℝ (Fin (k + 2))}
    (hw : IsTangent T (y.1 + c • up k, y.2) (w, 1)) (r : ℝ) : IsTangent T y (w - r • up k, 1) := by
  have hyc : (y.1 + c • up k, y.2) ∈ T := (hv _ _ _ hys hcs).2 hy
  have hadd : ∀ z : EuclideanSpace ℝ (Fin (k + 2)) × ℝ, z + (c • up k, 0) = (z.1 + c • up k, z.2) :=
    fun z => Prod.ext rfl (add_zero _)
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin (k + 2)) × ℝ => z.1 height := by fun_prop
  have hup : IsTangent T (y.1 + c • up k, y.2) (up k, 0) := by
    refine isTangent_of_ray hyc (nhdsWithin_le_nhds ?_)
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), (y.1 + c • up k) height + t ∈ s := by
      refine (continuous_const.add continuous_id).continuousAt.eventually (hs.mem_nhds ?_)
      simpa [up] using hcs
    filter_upwards [h1] with t ht
    exact (hv _ _ _ (by simpa [up] using hcs) ht).2 hyc
  obtain ⟨n, F, -, hF, -⟩ := (h.framed _ hyc).exists_localEquation
  refine isTangent_of_add (d := (c • up k, 0)) ?_ ?_ (by rwa [hadd]) hy
  · have h1 : ∀ᶠ z in 𝓝 y, z.1 height ∈ s := hcont.continuousAt.eventually (hs.mem_nhds hys)
    have h2 : ∀ᶠ z : EuclideanSpace ℝ (Fin (k + 2)) × ℝ in 𝓝 y, z.1 height + c ∈ s :=
      (hcont.add continuous_const).continuousAt.eventually (hs.mem_nhds hcs)
    filter_upwards [h1, h2] with z hz hz'
    rw [hadd]
    exact hv _ _ _ hz hz'
  · rw [hadd]
    intro n F hF
    have h1 : ((w - r • up k, 1) : EuclideanSpace ℝ (Fin (k + 2)) × ℝ) =
        (w, 1) - r • (up k, 0) := by simp
    rw [h1, map_sub, map_smul, hw n F hF, hup n F hF, smul_zero, sub_zero]

/-- **Ambient isotopy.**  The curves of a smooth family are carried along by an isotopy of the space
that keeps the heights far below and far above the cube and moves no point far beside it. -/
theorem IsFamily.exists_ambient (h : IsFamily a b T f) :
    ∃ Θ Ξ : ℝ → EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2)),
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (k + 2)) => Θ p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (k + 2)) => Ξ p.1 p.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ u x, Ξ u (Θ u x) = x) ∧ (∀ u x, Θ u (Ξ u x) = x) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x, (Θ u x, u) ∈ T ↔ (x, 0) ∈ T) ∧
      (∀ u x, x height ∉ Icc (-1 : ℝ) 2 → Θ u x height = x height) ∧
      ∀ u x (i : Fin (k + 1)), x i.castSucc ∉ Icc (-1 : ℝ) 2 → Θ u x = x := by
  obtain ⟨W₀, hW₀, hW₀T⟩ := exists_tangent_field h.isClosed h.framed
  obtain ⟨γ, K, hγ, hγK, hγI, hγid, hγlow, hγhigh⟩ := SmoothReparam.exists_lipschitz_clamp
  -- the function `1` outside the cube and `0` in it
  let ψ : ℝ → ℝ := fun t => Real.smoothTransition (-2 * t) + Real.smoothTransition (2 * t - 2)
  have hψ : ContDiff ℝ ∞ ψ :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).add
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hψ0 : ∀ t ∈ Icc (0 : ℝ) 1, ψ t = 0 := fun t ht => by
    simp only [ψ]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith [ht.1]),
      Real.smoothTransition.zero_of_nonpos (by linarith [ht.2]), add_zero]
  have hψ1 : ∀ t, t ≤ -1 / 2 ∨ 3 / 2 ≤ t → ψ t = 1 := fun t ht => by
    simp only [ψ]
    rcases ht with ht | ht
    · rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), zero_add]
  -- the field near the cube
  have hR : ∃ R : ℝ, 0 < R ∧ ∀ y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ,
      (∀ i, y.1 i ∈ Icc (-1 : ℝ) 2) → y.2 ∈ Icc (-1 : ℝ) 2 → ‖y‖ ≤ R := by
    refine ⟨√(∑ _i : Fin (k + 2), (2 : ℝ) ^ 2) + 2, by positivity, fun y h1 h2 => ?_⟩
    refine max_le ?_ ?_
    · rw [EuclideanSpace.norm_eq]
      refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)).trans
        (le_add_of_nonneg_right (by norm_num))
      exact pow_le_pow_left₀ (norm_nonneg _)
        (abs_le.2 ⟨by linarith [(h1 i).1], (h1 i).2⟩) 2
    · exact le_add_of_nonneg_of_le (Real.sqrt_nonneg _)
        (abs_le.2 ⟨by linarith [h2.1], h2.2⟩)
  obtain ⟨R, hR, hRy⟩ := hR
  let β : ContDiffBump (0 : EuclideanSpace ℝ (Fin (k + 2)) × ℝ) := ⟨R, R + 1, hR, by linarith⟩
  let W₁ : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → EuclideanSpace ℝ (Fin (k + 2)) := fun y =>
    β y • (∏ i : Fin (k + 1), (1 - ψ (y.1 i.castSucc))) •
      (W₀ y - (ψ (y.1 height) * W₀ y height) • up k)
  let π : ∀ i : Fin (k + 2), EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ := fun i =>
    EuclideanSpace.proj i
  have hcoord : ∀ i, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ => y.1 i := fun i =>
    (π i).contDiff.comp contDiff_fst
  have hW₁ : ContDiff ℝ ∞ W₁ := by
    refine β.contDiff.smul ((contDiff_prod fun i _ => contDiff_const.sub (hψ.comp (hcoord _))).smul
      (hW₀.sub (((hψ.comp (hcoord _)).mul ?_).smul contDiff_const)))
    exact (π height).contDiff.comp hW₀
  have hW₁s : HasCompactSupport W₁ := β.hasCompactSupport.smul_right
  obtain ⟨K₁, hK₁⟩ := hW₁.lipschitzWith_of_hasCompactSupport hW₁s (by simp)
  obtain ⟨C, hC⟩ := hW₁s.exists_bound_of_continuous hW₁.continuous
  -- the field
  let ρ : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → EuclideanSpace ℝ (Fin (k + 2)) × ℝ := fun y =>
    (y.1 + (γ (y.1 height) - y.1 height) • up k, y.2)
  have hρ : ContDiff ℝ ∞ ρ := (contDiff_fst.add
    (((hγ.comp (hcoord _)).sub (hcoord _)).smul contDiff_const)).prodMk contDiff_snd
  obtain ⟨K', hρK⟩ : ∃ K', LipschitzWith K' ρ := by
    have h1 := ((π height).comp (ContinuousLinearMap.fst ℝ _ ℝ)).lipschitz
    have h2 := (ContinuousLinearMap.toSpanSingleton ℝ (up k)).lipschitz.comp ((hγK.comp h1).sub h1)
    exact ⟨_, (LipschitzWith.prod_fst.add h2).prodMk LipschitzWith.prod_snd⟩
  have hρh : ∀ y, (ρ y).1 height = γ (y.1 height) := fun y => by simp [ρ, up]
  have hρi : ∀ y (i : Fin (k + 1)), (ρ y).1 i.castSucc = y.1 i.castSucc := fun y i => by
    simp [ρ, up, height, Fin.castSucc_ne_last]
  obtain ⟨Θ, Ξ, hΘ, hΞ, h0, hΞΘ, hΘΞ, hΘT, hΘd⟩ := exists_isotopy_of_tangent h.isClosed
    (fun y hy => by
      obtain ⟨c, F, -, hF, -⟩ := (h.framed y hy).exists_localEquation
      exact ⟨c, F, hF⟩) (hW₁.comp hρ) (hK₁.comp hρK)
    (fun y => (hC (ρ y)).trans (Real.le_coe_toNNReal C)) fun y hy hy2 => by
      have hβ : β (ρ y) = 1 := by
        refine β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (hRy _ (fun i => ?_)
          (Ioo_subset_Icc_self hy2)))
        induction i using Fin.lastCases with
        | last => exact hρh y ▸ hγI _
        | cast i =>
          have h1 := h.mem_Ioo y hy i
          rw [hρi]
          constructor <;> linarith [h1.1, h1.2]
      have hprod : ∏ i : Fin (k + 1), (1 - ψ ((ρ y).1 i.castSucc)) = 1 :=
        Finset.prod_eq_one fun i _ => by
          rw [hρi, hψ0 _ (Ioo_subset_Icc_self (h.mem_Ioo y hy i)), sub_zero]
      have hW : (W₁ ∘ ρ) y = W₀ (ρ y) - (ψ (γ (y.1 height)) * W₀ (ρ y) height) • up k := by
        simp only [Function.comp, W₁]
        rw [hβ, hprod, one_smul, one_smul, hρh]
      rw [hW]
      have hshift : y.1 height + (γ (y.1 height) - y.1 height) = γ (y.1 height) := by ring
      by_cases hin : y.1 height ∈ Icc (0 : ℝ) 1
      · have hγy : γ (y.1 height) = y.1 height := hγid _ ⟨by linarith [hin.1], by linarith [hin.2]⟩
        have hρy : ρ y = y := by simp [ρ, hγy]
        rw [hγy, hψ0 _ hin, zero_mul, zero_smul, sub_zero, hρy]
        exact hW₀T y hy
      have hρT : ρ y ∈ T → IsTangent T (y.1 + (γ (y.1 height) - y.1 height) • up k, y.2)
        (W₀ (ρ y), 1) := fun h => hW₀T _ h
      rcases lt_or_ge (y.1 height) 0 with hneg | hpos
      · have hv : ∀ (x : EuclideanSpace ℝ (Fin (k + 2))) (u c : ℝ), x height ∈ Iio (0 : ℝ) →
            x height + c ∈ Iio (0 : ℝ) → ((x + c • up k, u) ∈ T ↔ (x, u) ∈ T) := fun x u c hx hc =>
          (h.bottom u).add_up_mem_iff (Iio_subset_Iic_self hx) (Iio_subset_Iic_self hc)
        have hγy : γ (y.1 height) < 0 := by
          rcases le_total (y.1 height) (-1 / 2) with h1 | h1
          · linarith [hγlow _ h1]
          · rwa [hγid _ ⟨h1, by linarith⟩]
        have hc : y.1 height + (γ (y.1 height) - y.1 height) ∈ Iio (0 : ℝ) := by rwa [hshift]
        exact h.isTangent_sub_up isOpen_Iio hv hy hneg hc (hρT ((hv _ _ _ hneg hc).2 hy)) _
      · have hone : 1 < y.1 height := by
          by_contra hn
          exact hin ⟨hpos, not_lt.1 hn⟩
        have hv : ∀ (x : EuclideanSpace ℝ (Fin (k + 2))) (u c : ℝ), x height ∈ Ioi (1 : ℝ) →
            x height + c ∈ Ioi (1 : ℝ) → ((x + c • up k, u) ∈ T ↔ (x, u) ∈ T) := fun x u c hx hc =>
          (h.top u).add_up_mem_iff (Ioi_subset_Ici_self hx) (Ioi_subset_Ici_self hc)
        have hγy : 1 < γ (y.1 height) := by
          rcases le_total (3 / 2) (y.1 height) with h1 | h1
          · linarith [hγhigh _ h1]
          · rwa [hγid _ ⟨by linarith, h1⟩]
        have hc : y.1 height + (γ (y.1 height) - y.1 height) ∈ Ioi (1 : ℝ) := by rwa [hshift]
        exact h.isTangent_sub_up isOpen_Ioi hv hy hone hc (hρT ((hv _ _ _ hone hc).2 hy)) _
  refine ⟨Θ, Ξ, hΘ, hΞ, h0, hΞΘ, hΘΞ, hΘT, fun u x hx => ?_, fun u x i hx => ?_⟩
  · have hd : ∀ s, HasDerivAt (fun s => Θ s x height) ((W₁ ∘ ρ) (Θ s x, s) height) s := fun s =>
      (π height).hasFDerivAt.comp_hasDerivAt s (hΘd s x)
    have h1 := eq_of_hasDerivAt_zero (η := fun s => Θ s x height)
      (isClosed_Icc (a := (-1 / 2 : ℝ)) (b := 3 / 2)).isOpen_compl
      (by
        rw [h0]
        exact fun hn => hx ⟨by linarith [hn.1], by linarith [hn.2]⟩)
      (continuous_iff_continuousAt.2 fun s => (hd s).continuousAt) (fun s hs => ?_) u
    · rwa [h0] at h1
    · have h2 : ψ (γ (Θ s x height)) = 1 := by
        rcases le_total (Θ s x height) (-1 / 2) with h3 | h3
        · exact hψ1 _ (.inl (hγlow _ h3))
        · refine hψ1 _ (.inr (hγhigh _ ?_))
          by_contra hn
          exact hs ⟨h3, le_of_not_ge hn⟩
      have h3 := hd s
      rwa [show (W₁ ∘ ρ) (Θ s x, s) height = 0 by simp [W₁, hρh, h2, up]] at h3
  · have h1 := eq_of_hasDerivAt_zero (η := fun s => Θ s x)
      (U := {z | z i.castSucc ∉ Icc (-1 / 2 : ℝ) (3 / 2)})
      ((isClosed_Icc (a := (-1 / 2 : ℝ)) (b := 3 / 2)).preimage (by fun_prop)).isOpen_compl
      (by
        rw [h0]
        exact fun hn => hx ⟨by linarith [hn.1], by linarith [hn.2]⟩)
      (continuous_iff_continuousAt.2 fun s => (hΘd s x).continuousAt) (fun s hs => ?_) u
    · rwa [h0] at h1
    · have h2 : ψ (Θ s x i.castSucc) = 1 := by
        rcases le_total (Θ s x i.castSucc) (-1 / 2) with h3 | h3
        · exact hψ1 _ (.inl h3)
        · refine hψ1 _ (.inr ?_)
          by_contra hn
          exact hs ⟨h3, le_of_not_ge hn⟩
      have h3 : ∏ j : Fin (k + 1), (1 - ψ ((ρ (Θ s x, s)).1 j.castSucc)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hρi, h2, sub_self])
      have h4 := hΘd s x
      rwa [show (W₁ ∘ ρ) (Θ s x, s) = 0 by
        simp only [Function.comp, W₁]
        rw [h3, zero_smul, smul_zero]] at h4

end FramedCurves

end FurtherTheorems
