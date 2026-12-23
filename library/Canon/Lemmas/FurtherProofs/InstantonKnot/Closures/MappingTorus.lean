/-
Mapping tori of surfaces cut along the fibre and glued again.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.MappingTorus.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SmoothRegluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Stretch
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Regluing mapping tori

The height of a mapping torus is a map to the circle which is dual to the fibre.  The mapping tori
of two diffeomorphisms of a surface differ by cutting along the fibre and gluing again.

## Main results

* `InstantonKnot.exists_height`: the height.
* `InstantonKnot.exists_isSmoothlyReglued_of_isMappingTorusMap`: the regluing.
-/

open scoped Manifold ContDiff
open Set Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S M N : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oS : Manifold.Orientation (𝓡 2) S} {oM : Manifold.Orientation (𝓡 3) M}
  {oN : Manifold.Orientation (𝓡 3) N}

/-- The height of a mapping torus is dual to the fibre. -/
theorem exists_height {f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S} {q : S × ℝ → M}
    (hq : Manifold3.IsMappingTorusMap oS f oM q) :
    ∃ η : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ η ∧
      ∀ p t, η (q (p, t)) = Complex.exp (2 * Real.pi * t * .I) := by
  obtain ⟨e, he⟩ := hq.1
  have h (p : S) (t : ℝ) : (MappingTorusB.proj f.toHomeomorph (e.symm (q (p, t))) : ℂ) =
      Complex.exp (2 * Real.pi * t * .I) := by
    rw [he, Function.comp_apply, e.symm_apply_apply]
    exact (Circle.coe_exp _).trans (by push_cast; rfl)
  refine ⟨fun m => MappingTorusB.proj f.toHomeomorph (e.symm m), ?_, h⟩
  rw [← hq.isLocalDiffeomorph.contMDiff_comp_iff hq.surjective]
  have h1 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      fun a : S × ℝ => Complex.exp (2 * Real.pi * a.2 * .I) := by
    have h2 : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (2 * Real.pi * t * .I) :=
      ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp
    exact h2.contMDiff.comp contMDiff_snd
  exact h1.congr fun a => h a.1 a.2

/-- A map of mapping tori which respects the heights between `-1` and `0` is smooth and keeps the
orientation off the fibre of height `0`. -/
theorem isLocalDiffeomorphAt_of_isMappingTorusMap {f g : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S} {q : S × ℝ → M}
    (hq : Manifold3.IsMappingTorusMap oS f oM q) {r : S × ℝ → N}
    (hr : Manifold3.IsMappingTorusMap oS g oN r) {Ψ : M → N}
    (hΨ : ∀ p, ∀ t ∈ Ioc (-1 : ℝ) 0, Ψ (q (p, t)) = r (p, t)) {y : M}
    (hy : y ∉ range fun p => q (p, 0)) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ y ∧ oM.PreservesAt oN Ψ y := by
  obtain ⟨⟨p, t⟩, ht, rfl⟩ := (hq.isPresentation.image_Ico (-1)).symm ▸ mem_univ y
  have ht : -1 < t ∧ t < 0 := by
    refine ⟨lt_of_le_of_ne ht.1 ?_, by simpa using ht.2⟩
    rintro rfl
    exact hy ⟨f p, by simpa using hq.apply_apply_add_one p (-1)⟩
  have h : ∀ᶠ u : S × ℝ in 𝓝 (p, t), Ψ (q u) = r u := by
    filter_upwards [continuous_snd.continuousAt (Ioo_mem_nhds ht.1 ht.2)] with u hu
    exact hΨ u.1 u.2 ⟨hu.1, hu.2.le⟩
  have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ (q (p, t)) :=
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hq.isLocalDiffeomorph _)
      (hr.isLocalDiffeomorph _) h
  exact ⟨h1, .of_comp_right (hq.preserves _)
    ((hr.preserves _).congr_of_eventuallyEq (h.mono fun _ => Eq.symm))
    (h1.contMDiffAt.mdifferentiableAt (by simp)) (hq.mdifferentiableAt _)⟩

/-- The heights between `-1` and `0` are a fundamental domain. -/
theorem bijective_of_isMappingTorusMap {f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S} {q : S × ℝ → M}
    (hq : Manifold3.IsMappingTorusMap oS f oM q) :
    Function.Bijective fun x : {x : S × ℝ // x.2 ∈ Ioc (-1 : ℝ) 0} => q x := by
  refine ⟨fun x y h => ?_, fun m => ?_⟩
  · have hmem (z : {x : S × ℝ // x.2 ∈ Ioc (-1 : ℝ) 0}) : (z.1.1, -z.1.2).2 ∈ Ico (0 : ℝ) (0 + 1) :=
      ⟨neg_nonneg.2 z.2.2, by linarith [z.2.1]⟩
    have h1 := hq.symm.isPresentation.injOn_Ico 0 (hmem x) (hmem y) (by simpa using h)
    exact Subtype.ext (Prod.ext (Prod.mk.inj h1).1 (neg_injective (Prod.mk.inj h1).2))
  · obtain ⟨x, hx, rfl⟩ := (hq.symm.isPresentation.image_Ico 0).symm ▸ mem_univ m
    exact ⟨⟨(x.1, -x.2), by linarith [hx.2], neg_nonpos.2 hx.1⟩, rfl⟩

/-- The mapping torus of `g` is the mapping torus of `f` cut along the fibre and glued again. -/
theorem exists_isSmoothlyReglued_of_isMappingTorusMap {f g : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S} {q : S × ℝ → M}
    (hq : Manifold3.IsMappingTorusMap oS f oM q) {r : S × ℝ → N}
    (hr : Manifold3.IsMappingTorusMap oS g oN r) :
    ∃ (a : ℝ → ℝ) (Ψ : M ≃ N), ContDiff ℝ ∞ a ∧ (∀ t, 0 < deriv a t) ∧ a 0 = 0 ∧
      (∀ t, |a t| < 1 / 4) ∧ IsSmoothlyReglued oM oN (fun p => q (p.1, a p.2))
        (fun p => r (p.1, a p.2)) (f.symm.trans g) Ψ ∧
          ∀ p, ∀ t ∈ Ioc (-1 : ℝ) 0, Ψ (q (p, t)) = r (p, t) := by
  obtain ⟨a, ha, ha', ha0, has⟩ := exists_short
  have hmono : StrictMono a := strictMono_of_deriv_pos ha'
  have hmem (t : ℝ) : a t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
    have := abs_lt.1 (has t)
    constructor <;> linarith
  have haloc : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ a := fun t => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall ha.contMDiff) ?_
    rw [mfderiv_eq_fderiv, ((ha.differentiable (by simp) t).hasDerivAt.hasFDerivAt).fderiv]
    have h : Function.Bijective fun u : ℝ => u * deriv a t :=
      ⟨fun u v huv => mul_right_cancel₀ (ha' t).ne' huv,
        fun v => ⟨v / deriv a t, div_mul_cancel₀ v (ha' t).ne'⟩⟩
    exact h
  have hcollar {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
      [IsManifold (𝓡 3) ∞ P] {o : Manifold.Orientation (𝓡 3) P} {h : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S}
      {w : S × ℝ → P} (hw : Manifold3.IsMappingTorusMap oS h o w) :
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (fun p : S × ℝ => w (p.1, a p.2)) ∧
        IsOpenEmbedding fun p : S × ℝ => w (p.1, a p.2) := by
    have h1 : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : S × ℝ => w (p.1, a p.2) :=
      fun p => IsLocalDiffeomorphAt.comp (K := 𝓡 3) (P := P)
        (((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph.prodMap haloc) p)
        (hw.isLocalDiffeomorph _)
    refine ⟨h1, .of_continuous_injective_isOpenMap h1.contMDiff.continuous (fun p p' hp => ?_)
      h1.isLocalHomeomorph.isOpenMap⟩
    have h2 := hw.isPresentation.injOn_Ico (-1 / 2) (x₁ := (p.1, a p.2)) (x₂ := (p'.1, a p'.2))
      ⟨(hmem _).1.le, (hmem _).2.trans_eq (by norm_num)⟩
      ⟨(hmem _).1.le, (hmem _).2.trans_eq (by norm_num)⟩ hp
    exact Prod.ext (Prod.mk.inj h2).1 (hmono.injective (Prod.mk.inj h2).2)
  let Ψ : M ≃ N := (Equiv.ofBijective _ (bijective_of_isMappingTorusMap hq)).symm.trans
    (Equiv.ofBijective _ (bijective_of_isMappingTorusMap hr))
  have hΨ : ∀ p, ∀ t ∈ Ioc (-1 : ℝ) 0, Ψ (q (p, t)) = r (p, t) := fun p t ht =>
    congrArg (fun x : {x : S × ℝ // x.2 ∈ Ioc (-1 : ℝ) 0} => r x) <|
      Equiv.ofBijective_symm_apply_apply _ (bijective_of_isMappingTorusMap hq) ⟨(p, t), ht⟩
  have hΨ' : ∀ p, ∀ t ∈ Ioc (-1 : ℝ) 0, Ψ.symm (r (p, t)) = q (p, t) := fun p t ht => by
    rw [← hΨ p t ht, Equiv.symm_apply_apply]
  have hoff {y : M} (hy : y ∉ range fun p => q (p, a 0)) :=
    isLocalDiffeomorphAt_of_isMappingTorusMap hq hr hΨ (by simpa only [ha0] using hy)
  exact ⟨a, Ψ, ha, ha', ha0, has,
    { isOpenEmbedding_source := (hcollar hq).2
      isOpenEmbedding_target := (hcollar hr).2
      apply_of_nonpos := fun p t ht => hΨ _ _ ⟨by linarith [(hmem t).1], ha0 ▸ hmono.monotone ht⟩
      apply_of_pos := fun p t ht => by
        have h1 : 0 < a t := ha0 ▸ hmono ht
        have h2 := hq.apply_apply_add_one (f.symm p) (a t - 1)
        have h3 := hr.apply_apply_add_one (f.symm p) (a t - 1)
        rw [sub_add_cancel] at h2 h3
        rw [f.apply_symm_apply] at h2
        exact (congrArg Ψ h2).trans
          ((hΨ _ _ ⟨by linarith, by linarith [(hmem t).2]⟩).trans h3.symm)
      continuousAt := fun y hy => (hoff hy).1.contMDiffAt.continuousAt
      continuousAt_symm := fun y hy => (isLocalDiffeomorphAt_of_isMappingTorusMap hr hq hΨ'
        (by simpa only [ha0] using hy)).1.contMDiffAt.continuousAt
      isLocalDiffeomorph_source := (hcollar hq).1
      isLocalDiffeomorph_target := (hcollar hr).1
      isLocalDiffeomorphAt := fun y hy => (hoff hy).1
      preservesAt := fun y hy => (hoff hy).2 }, hΨ⟩

end FurtherProofs.InstantonKnot
