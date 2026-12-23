/-
Almost every height is a regular level of a family of surfaces.
-/
import Canon.Lemmas.FloerAnalysis.SS.MorseSard
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Union

/-!
# Regular heights

When the levels of a family over `P × ℝ` at one point of `P` form a surface of space-time, the
heights that are not regular there are a null set, by the theorem of Morse and Sard.

## Main definitions and results

* `LevelFamily.IsSurfaceOver`: the levels over a point of `P` form a surface.
* `LevelFamily.volume_irregular_eq_zero`: almost every height is regular.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo.LevelFamily

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {W : LevelFamily (P × ℝ)} {p : P}

/-- Over the point `p` the levels form a surface of space-time. -/
def IsSurfaceOver (W : LevelFamily (P × ℝ)) (p : P) : Prop :=
  ∀ U g, W.IsEquation U g → ∀ z : R3 × ℝ, ((p, z.2), z.1) ∈ U ∩ W.carrier → (p, z.2) ∈ W.dom →
    Function.Surjective fun v : R3 × ℝ => fderiv ℝ g ((p, z.2), z.1) ((0, v.2), v.1)

/-- **Almost every height is regular.** -/
theorem volume_irregular_eq_zero (hW : W.IsSurfaceOver p) :
    volume {t : ℝ | (p, t) ∈ W.dom ∧ ¬ W.IsRegular (p, t)} = 0 := by
  classical
  set C : Set (R3 × ℝ) := {z | ((p, z.2), z.1) ∈ W.carrier ∧ (p, z.2) ∈ W.dom}
  set j : R3 × ℝ → (P × ℝ) × R3 := fun z => ((p, z.2), z.1)
  have hj : ContDiff ℝ ∞ j := (contDiff_const.prodMk contDiff_snd).prodMk contDiff_fst
  have hex : ∀ z ∈ C, ∃ (N : Set (R3 × ℝ)) (h : ℝ × ℝ → ℝ) (V : Set (ℝ × ℝ)),
      N ∈ 𝓝 z ∧ IsOpen V ∧ ContDiffOn ℝ ∞ h V ∧ ∀ y ∈ N, y ∈ C → ¬ W.IsRegular (p, y.2) →
        (∀ U g, W.IsEquation U g → j y ∈ U →
          ¬ Function.Surjective fun v : R3 => fderiv ℝ g (j y) (0, v)) →
            y.2 ∈ h '' {r | r ∈ V ∧ ¬ Function.Surjective (fderiv ℝ h r)} := by
    intro z hz
    obtain ⟨U, g, hg, hU⟩ := W.exists_equation' _ hz.1 hz.2
    obtain ⟨hUo, hgs, hzero, -⟩ := W.isEquation' U g hg
    have hO : IsOpen (j ⁻¹' U) := hUo.preimage hj.continuous
    have hG : ContDiffOn ℝ ∞ (g ∘ j) (j ⁻¹' U) := hgs.comp hj.contDiffOn (mapsTo_preimage _ _)
    have hjd : ∀ y v, fderiv ℝ j y v = ((0, v.2), v.1) := fun y v => by
      have h : HasFDerivAt j (((0 : R3 × ℝ →L[ℝ] P).prod (ContinuousLinearMap.snd ℝ R3 ℝ)).prod
          (ContinuousLinearMap.fst ℝ R3 ℝ)) y :=
        ((hasFDerivAt_const p y).prodMk hasFDerivAt_snd).prodMk hasFDerivAt_fst
      rw [h.fderiv]
      rfl
    have hGd : ∀ y ∈ j ⁻¹' U, ∀ v, fderiv ℝ (g ∘ j) y v = fderiv ℝ g (j y) ((0, v.2), v.1) :=
      fun y hy v => by
        rw [fderiv_comp y ((hgs.contDiffAt (hUo.mem_nhds hy)).differentiableAt (by simp))
          (hj.differentiable (by simp) y), ContinuousLinearMap.comp_apply, hjd]
    obtain ⟨π, hπ⟩ := exists_complement (F := ℝ × ℝ) (fderiv ℝ (g ∘ j) z) (fun y => by
      obtain ⟨v, hv⟩ := hW U g hg z ⟨hU, hz.1⟩ hz.2 y
      exact ⟨v, (hGd z hU v).trans hv⟩) (by simp)
    obtain ⟨Φ, hzΦ, hΦU, hΦ, hΦs, hΦb⟩ := exists_straightening_of_equation hO hG hU π hπ
    set V : Set (ℝ × ℝ) := {r | (r, (0 : ℝ × ℝ)) ∈ Φ.target}
    refine ⟨Φ.source, fun r => (Φ.symm (r, 0)).2, V, Φ.open_source.mem_nhds hzΦ,
      Φ.open_target.preimage (continuous_id.prodMk continuous_const),
      contDiff_snd.comp_contDiffOn (hΦs.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun r hr => hr), fun y hy hyC _ hcrit => ?_⟩
    have hy0 : Φ y = (π y, 0) := by
      rw [hΦ y hy]
      exact Prod.ext rfl ((hzero _ (hΦU hy)).1 hyC.1)
    have hyV : π y ∈ V := show (π y, (0 : ℝ × ℝ)) ∈ Φ.target from hy0 ▸ Φ.map_source hy
    have hyy : Φ.symm (π y, 0) = y := by rw [← hy0]; exact Φ.left_inv hy
    refine ⟨π y, ⟨hyV, fun hs => hcrit U g hg (hΦU hy) fun w => ?_⟩, congrArg Prod.snd hyy⟩
    have hσ : DifferentiableAt ℝ Φ.symm (π y, (0 : ℝ × ℝ)) :=
      (hΦs.contDiffAt (Φ.open_target.mem_nhds hyV)).differentiableAt (by simp)
    have hG' : HasFDerivAt (g ∘ j) (fderiv ℝ (g ∘ j) y) (Φ.symm (π y, 0)) := by
      rw [hyy]
      exact ((hG.contDiffAt (hO.mem_nhds (hΦU hy))).differentiableAt (by simp)).hasFDerivAt
    obtain ⟨e, he⟩ := hs 1
    set u := fderiv ℝ Φ.symm (π y, 0) (e, 0)
    have hu2 : u.2 = 1 := by
      have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := R3) (F := ℝ) (p := Φ.symm (π y, 0))).comp (π y)
        (hσ.hasFDerivAt.comp (π y) (f := fun r : ℝ × ℝ => (r, (0 : ℝ × ℝ)))
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) (π y) (0 : ℝ × ℝ)))
      rw [← he, show (fun r : ℝ × ℝ => (Φ.symm (r, 0)).2) =
        Prod.snd ∘ (⇑Φ.symm ∘ fun r => (r, 0)) from rfl, h.fderiv]
      rfl
    have hu0 : fderiv ℝ (g ∘ j) y u = 0 := by
      have hev : ((g ∘ j) ∘ fun q : (ℝ × ℝ) × (ℝ × ℝ) => Φ.symm q) =ᶠ[𝓝 (π y, 0)] Prod.snd := by
        filter_upwards [Φ.open_target.mem_nhds hyV] with q hq
        have h := Φ.right_inv hq
        rw [hΦ _ (Φ.map_target hq)] at h
        exact congrArg Prod.snd h
      have h := (hG'.comp (π y, (0 : ℝ × ℝ)) hσ.hasFDerivAt).unique
        (hasFDerivAt_snd.congr_of_eventuallyEq hev)
      simpa using DFunLike.congr_fun h (e, 0)
    obtain ⟨v, hv⟩ := (hΦb y hy).2 (0, w)
    simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hv
    have h1 : fderiv ℝ (g ∘ j) y (v - v.2 • u) = w := by
      rw [map_sub, map_smul, hu0, hv.2, smul_zero, sub_zero]
    refine ⟨(v - v.2 • u).1, ?_⟩
    rw [hGd y (hΦU hy)] at h1
    simp only [Prod.snd_sub, Prod.smul_snd, hu2, smul_eq_mul, mul_one, sub_self] at h1
    exact h1
  choose! N h V hN hV hh hcrit using hex
  obtain ⟨T, hTC, hT, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := N) (s := C)
    fun z hz => mem_nhdsWithin_of_mem_nhds (hN z hz)
  refine measure_mono_null (t := ⋃ z ∈ T, h z '' {r | r ∈ V z ∧ ¬ Function.Surjective
    (fderiv ℝ (h z) r)}) ?_ ((measure_biUnion_null_iff hT).2 fun z hz => ?_)
  · rintro t ⟨htd, ht⟩
    simp only [IsRegular, htd, true_and, not_forall] at ht
    obtain ⟨U, g, hg, x, hx, hns⟩ := ht
    obtain ⟨z, hzT, hxz⟩ := mem_iUnion₂.1 (hcov (show (x, t) ∈ C from ⟨hx.2, htd⟩))
    refine mem_iUnion₂.2 ⟨z, hzT, hcrit z (hTC hzT) _ hxz ⟨hx.2, htd⟩
      (fun hr => hns (hr.2 U g hg x hx)) fun U' g' hg' hU' hs => hns fun y => ?_⟩
    obtain ⟨a, ha⟩ := (W.isEquation' U' g' hg').2.2.2 _ ⟨hU', hx.2⟩ (1, 0)
    obtain ⟨v₁, hv₁⟩ := hs (1, 0)
    obtain ⟨v₂, hv₂⟩ := hs (0, 1)
    have hc := W.compatible' U' g' U g hg' hg _ hx.2 hU' hx.1 _ _
      (show fderiv ℝ g' ((p, t), x) (0, v₁) = (1, 0) from hv₁)
      (show fderiv ℝ g' ((p, t), x) (0, v₂) = (0, 1) from hv₂)
    set c := fderiv ℝ g ((p, t), x) (0, v₁)
    set d := fderiv ℝ g ((p, t), x) (0, v₂)
    refine ⟨(pairDet y d / pairDet c d) • v₁ + (pairDet c y / pairDet c d) • v₂, ?_⟩
    have hD := hc.ne'
    have hlin : ∀ r s : ℝ, fderiv ℝ g ((p, t), x) (0, r • v₁ + s • v₂) = r • c + s • d :=
      fun r s => by
        rw [show ((0 : P × ℝ), r • v₁ + s • v₂) =
          r • ((0 : P × ℝ), v₁) + s • ((0 : P × ℝ), v₂) by simp, map_add, map_smul, map_smul]
    show fderiv ℝ g ((p, t), x) (0, _) = y
    rw [hlin]
    exact pairDet_solve hD y
  · exact FloerAnalysis.MorseSard.addHaar_image_not_surjective_fderiv_eq_zero volume (r := 2) (by norm_num)
      (by simp) (hV z (hTC hz)) ((hh z (hTC hz)).of_le (WithTop.coe_le_coe.2 le_top))

end Lasagna.GlTwo.LevelFamily

end
