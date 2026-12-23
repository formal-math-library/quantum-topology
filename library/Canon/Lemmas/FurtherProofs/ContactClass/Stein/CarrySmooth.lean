/-
Smoothness of the transport along a Lefschetz flow.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Carry

/-!
# Smoothness of the transport

The point to which a Lefschetz flow carries a point of the domain depends smoothly on the point and
on the turn.

## Main results

* `FurtherProofs.ContactClass.LefschetzFlow.contMDiffAt_carry`
* `FurtherProofs.ContactClass.LefschetzFlow.contMDiffAt_page`
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Manifold3

noncomputable section

namespace FurtherProofs.ContactClass

namespace LefschetzFlow

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] [IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ V]
  {ρ : V → ℝ} {c : ℝ} {F : V → ℂ} {C : Finset V} {f : LefschetzFlow ρ c F C}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [Nonempty M] {ι : M → V} {y : M} {s t : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {g : N → V}
  {l : N → ℂ} {a : N}

omit [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] [IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ V]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Nonempty M] in
/-- The product of smooth complex functions is smooth. -/
theorem contMDiffAt_mul {l m : N → ℂ} (hl : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ l a)
    (hm : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ m a) : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun b => l b * m b) a :=
  ContMDiffAt.comp (g := fun z : ℂ × ℂ => z.1 * z.2) a
    (contDiff_fst.mul contDiff_snd).contMDiff.contMDiffAt (hl.prodMk_space hm)

omit [IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ V] in
/-- The turned point depends smoothly on the point and the turn. -/
theorem contMDiffAt_turn (hF : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ F)
    (hg : ContMDiffAt J 𝓘(ℝ, ℂ × ℂ) ∞ g a) (hl : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ l a) :
    ContMDiffAt J 𝓘(ℝ, ℂ × ℂ) ∞ (fun b => f.turn (l b) (g b)) a := by
  refine ContMDiffAt.comp (g := f.tube.toFun) a f.tube.contMDiff_toFun.contMDiffAt
    ((f.tube.contMDiff_centre.contMDiffAt.comp a hg).prodMk ?_)
  exact contMDiffAt_mul hl (hF.contMDiffAt.comp a hg)

/-- The carried point depends smoothly on the point and the turn. -/
theorem contMDiffAt_carry (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ)
    (hF : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ F) (hι : IsLevelMap ρ c ι)
    (hg : ContMDiffAt J 𝓘(ℝ, ℂ × ℂ) ∞ g a) (hl : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ l a)
    (hgc : ∀ᶠ b in 𝓝 a, ρ (g b) ≤ c) (hln : ∀ᶠ b in 𝓝 a, ‖l b‖ ≤ 1) (hs : s ≤ 0)
    (h : ‖F (f s (g a))‖ < f.depth) (hy : f t (f.turn (l a) (f s (g a))) = ι y)
    (hFy : F (ι y) ≠ 0) :
    ContMDiffAt J (𝓡 3) ∞ (fun b => f.carry ι (l b) (g b)) a := by
  have hs' : ContMDiffAt J 𝓘(ℝ, ℂ × ℂ) ∞ (fun b => f s (g b)) a :=
    (f.isRadialFlow.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).contMDiffAt.comp a hg
  have hq := contMDiffAt_turn (f := f) hF hs' hl
  have h1 : ContMDiffAt J (𝓡 3) ∞ (fun b => exitPoint f F ι (f.turn (l b) (f s (g b)))) a :=
    ContMDiffAt.comp (g := exitPoint f F ι) a
      (f.isRadialFlow.contMDiffAt_exitPoint hρ hF.continuous hι hy hFy) hq
  refine h1.congr_of_eventuallyEq ?_
  obtain ⟨τ, -, -, hτ⟩ :=
    f.isRadialFlow.eventually_exists_apply_eq_level hρ hF.continuous hι hy hFy
  filter_upwards [hgc, hln, hq.continuousAt.eventually hτ,
    (hF.continuous.norm.continuousAt.comp hs'.continuousAt).eventually (gt_mem_nhds h)]
    with b hb hb' hbτ hbs
  obtain ⟨y', hy', hFy'⟩ := hbτ
  rw [carry_eq hρ.continuous hι hb hs hbs hb' hy' hFy',
    f.isRadialFlow.exitPoint_eq hρ.continuous hι hy' hFy']

/-- The point carried to the page of angle `π` depends smoothly on the point. -/
theorem contMDiffAt_page (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι)
    (hg : ContMDiffAt J 𝓘(ℝ, ℂ × ℂ) ∞ g a) (hgc : ∀ᶠ b in 𝓝 a, ρ (g b) ≤ c)
    (hFa : F (g a) ≠ 0) (hs : s ≤ 0) (h : ‖F (f s (g a))‖ < f.depth) :
    ContMDiffAt J (𝓡 3) ∞ (fun b => f.page ι (g b)) a := by
  obtain ⟨t, ht, -, hFy⟩ := exists_apply_eq_page hρ hF hι hgc.self_of_nhds hFa hs h
  have hFg := hF.contMDiff.contMDiffAt.comp a hg
  refine contMDiffAt_carry (l := fun b => -(‖F (g b)‖ / F (g b))) hρ.1 hF.contMDiff hι hg ?_ hgc
    ?_ hs h ht hFy
  · have h1 : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun b => (‖F (g b)‖ : ℂ)) a :=
      Complex.ofRealCLM.contMDiff.contMDiffAt.comp a
        (ContMDiffAt.comp (g := fun z : ℂ => ‖z‖) a (contDiffAt_norm ℝ hFa).contMDiffAt hFg)
    have h2 : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun b => (F (g b))⁻¹) a :=
      ContMDiffAt.comp (g := fun z : ℂ => z⁻¹) a (contDiffAt_inv ℝ hFa).contMDiffAt hFg
    simpa only [div_eq_mul_inv, Function.comp_def] using ContMDiffAt.comp (g := fun z : ℂ => -z) a
      contDiff_neg.contMDiff.contMDiffAt (contMDiffAt_mul h1 h2)
  · filter_upwards [hFg.continuousAt.eventually_ne hFa] with b hb
    exact (norm_neg_div hb).le

end LefschetzFlow

end FurtherProofs.ContactClass
