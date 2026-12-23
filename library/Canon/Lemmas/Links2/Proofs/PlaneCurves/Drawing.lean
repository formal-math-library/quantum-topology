/-
Arcs in a region of the plane and the official links with arcs.
-/
import Canon.Clasper.Link
import Canon.Lemmas.Manifold.IccCurve
import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension
import Mathlib.Analysis.Complex.Basic

/-!
# Systems of arcs in a region of the plane

A surface with boundary that is drawn in the plane as the region where a function `ρ` is not
negative has, as official links `Clasper.Link` without circles, the systems of disjoint embedded
arcs of the region which meet its edge in their ends only, at an angle.

## Main definitions and results

* `Published2.Links.PlaneCurves.IsDrawing J φ ρ`: the map `φ` draws a manifold in the plane.
* `Published2.Links.PlaneCurves.IsDrawing.exists_link_iff`: the curves of the plane that are the
  arcs of a link.
* `Published2.Links.PlaneCurves.IsDrawing.exists_contDiff`: the arcs of a link are restrictions of
  smooth curves of the plane.
-/

open Set Function Clasper
open scoped Manifold ContDiff

namespace Published2.Links.PlaneCurves

/-- A curve on the line has differential zero on the interval `[0, 1]`, ends included, exactly where
its velocity is zero. -/
theorem mfderiv_comp_subtypeVal_eq_zero_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {t : Icc (0 : ℝ) 1} (hg : DifferentiableAt ℝ g t) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, F) (fun s : Icc (0 : ℝ) 1 => g s) t = 0 ↔ deriv g t = 0 := by
  constructor
  · intro h
    by_contra h0
    have hinj := Manifold.injective_mfderiv_comp_subtypeVal_Icc t hg h0
    rw [h] at hinj
    exact zero_ne_one (α := ℝ) (congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0)
      (hinj (a₁ := (0 : EuclideanSpace ℝ (Fin 1))) (a₂ := EuclideanSpace.single 0 1) rfl))
  · intro h
    have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t :=
      (contMDiff_subtypeVal_Icc (n := 1) t).mdifferentiableAt one_ne_zero
    have hcomp := mfderiv_comp t hg.mdifferentiableAt hval
    refine hcomp.trans ?_
    rw [mfderiv_eq_fderiv, show fderiv ℝ g (t : ℝ) = 0 from
      ContinuousLinearMap.ext_ring ((fderiv_apply_one_eq_deriv).trans h)]
    exact ContinuousLinearMap.zero_comp _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (J) in
/-- The map `φ` draws the manifold `M` with boundary in the plane, as the region where the smooth
function `ρ` is not negative: it is an embedding, and the boundary goes to the curve where `ρ`
vanishes, which has a curve inside in each of its directions. -/
structure IsDrawing (φ : M → ℂ) (ρ : ℂ → ℝ) : Prop where
  contMDiff : ContMDiff J 𝓘(ℝ, ℂ) ∞ φ
  injective : Injective φ
  injective_mfderiv : ∀ x, Injective (mfderiv J 𝓘(ℝ, ℂ) φ x)
  contMDiff_of_comp : ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X : Type} [TopologicalSpace X]
    [ChartedSpace H' X] {f : X → M}, ContMDiff I' 𝓘(ℝ, ℂ) ∞ (φ ∘ f) → ContMDiff I' J ∞ f
  range_eq : range φ = {z | 0 ≤ ρ z}
  mem_boundary_iff : ∀ x, x ∈ J.boundary M ↔ ρ (φ x) = 0
  contDiff : ContDiff ℝ ∞ ρ
  exists_curve : ∀ z w, ρ z = 0 → fderiv ℝ ρ z w = 0 →
    ∃ k : ℝ → ℂ, ContDiff ℝ ∞ k ∧ k 0 = z ∧ deriv k 0 = w ∧ ∀ s, ρ (k s) = 0

namespace IsDrawing

variable {φ : M → ℂ} {ρ : ℂ → ℝ} {a : ℕ} {u : Fin a → ℝ → ℂ}

/-- A smooth function that vanishes on the boundary does not change in the directions of the
boundary. -/
theorem mfderiv_apply_eq_zero (h : IsDrawing J φ ρ) {f : M → ℝ} (hf : ContMDiff J 𝓘(ℝ) ∞ f)
    (hf0 : ∀ x ∈ J.boundary M, f x = 0) {x : M} (hx : x ∈ J.boundary M) {v : TangentSpace J x}
    (hv : fderiv ℝ ρ (φ x) (mfderiv J 𝓘(ℝ, ℂ) φ x v) = 0) : mfderiv J 𝓘(ℝ) f x v = 0 := by
  obtain ⟨k, hk, hk0, hk1, hkρ⟩ := h.exists_curve _ _ ((h.mem_boundary_iff x).1 hx) hv
  have hex : ∀ s, ∃ y, φ y = k s := fun s => by
    rw [← mem_range, h.range_eq]
    exact (hkρ s).ge
  choose c hc using hex
  have hφc : φ ∘ c = k := funext hc
  have hcs : ContMDiff 𝓘(ℝ) J ∞ c := h.contMDiff_of_comp (by rw [hφc]; exact hk.contMDiff)
  obtain rfl : c 0 = x := h.injective ((hc 0).trans hk0)
  have hcd : MDifferentiableAt 𝓘(ℝ) J c 0 := (hcs 0).mdifferentiableAt (by simp)
  have hv1 : mfderiv 𝓘(ℝ) J c 0 (1 : ℝ) = v := by
    refine h.injective_mfderiv _ ?_
    have e := mfderiv_comp (0 : ℝ) ((h.contMDiff (c 0)).mdifferentiableAt (by simp)) hcd
    rw [hφc, mfderiv_eq_fderiv] at e
    have e1 := congrArg (fun A : ℝ →L[ℝ] ℂ => A 1) e
    exact e1.symm.trans ((fderiv_apply_one_eq_deriv).trans hk1)
  have e := mfderiv_comp (0 : ℝ) ((hf (c 0)).mdifferentiableAt (by simp)) hcd
  have hfc : f ∘ c = fun _ => 0 := funext fun s => hf0 _ ((h.mem_boundary_iff _).2 (by
    rw [hc]; exact hkρ s))
  rw [hfc, mfderiv_const] at e
  rw [← hv1]
  exact (congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) e).symm

/-- **The arcs of a link in the plane**: curves that are smooth beyond the ends of `[0, 1]` are the
arcs of an official link exactly when they are regular, without double points and disjoint, run
through the interior of the region and end on its edge, at an angle. -/
theorem exists_link_iff [IsManifold J ∞ M] (h : IsDrawing J φ ρ)
    (hu : ∀ i, ∃ U, IsOpen U ∧ Icc (0 : ℝ) 1 ⊆ U ∧ ContDiffOn ℝ ∞ (u i) U) :
    (∃ (P : Fin a × Bool → M) (γ : Link J M P 0), ∀ i t, φ (γ.arc i t) = u i t) ↔
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (u i) t ≠ 0) ∧
      (∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, u i s = u j t → i = j ∧ s = t) ∧
      (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ρ (u i t)) ∧
      ∀ i t, t = 0 ∨ t = 1 → ρ (u i t) = 0 ∧ deriv (fun s => ρ (u i s)) t ≠ 0 := by
  have hud : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (u i) t := fun i t ht => by
    obtain ⟨U, hU, hsub, hs⟩ := hu i
    exact (hs.contDiffAt (hU.mem_nhds (hsub ht))).differentiableAt (by simp)
  have hρd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun s => ρ (u i s)) t := fun i t ht =>
    ((h.contDiff.differentiable (by simp)) (u i t)).comp t (hud i t ht)
  constructor
  · rintro ⟨P, γ, hγ⟩
    have hγd : ∀ i t, MDifferentiableAt (𝓡∂ 1) J (γ.arc i) t := fun i t =>
      (γ.arc_contMDiff i t).mdifferentiableAt (by simp)
    have hφd : ∀ x, MDifferentiableAt J 𝓘(ℝ, ℂ) φ x := fun x =>
      (h.contMDiff x).mdifferentiableAt (by simp)
    have hφγ : ∀ i, φ ∘ γ.arc i = fun t : Icc (0 : ℝ) 1 => u i t := fun i => funext (hγ i)
    have hmem : ∀ i t (ht : t ∈ Icc (0 : ℝ) 1), ρ (u i t) = 0 ↔ t = 0 ∨ t = 1 := fun i t ht => by
      rw [← γ.arc_mem_boundary_iff i ⟨t, ht⟩, h.mem_boundary_iff, hγ]
    refine ⟨fun i t ht h0 => ?_, fun i j s hs t ht e => ?_, fun i t ht => ?_, fun i t ht => ?_⟩
    · refine γ.arc_mfderiv_ne_zero i ⟨t, ht⟩ (ContinuousLinearMap.ext fun v => ?_)
      refine h.injective_mfderiv _ ?_
      have e := mfderiv_comp (⟨t, ht⟩ : Icc (0 : ℝ) 1) (hφd _) (hγd i _)
      rw [hφγ, (mfderiv_comp_subtypeVal_eq_zero_iff (t := ⟨t, ht⟩) (hud i t ht)).2 h0] at e
      exact (congrArg (fun A : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ => A v) e).symm.trans
        (map_zero _).symm
    · obtain ⟨hij, hst⟩ := γ.arc_injective (i := i) (i' := j) (t := ⟨s, hs⟩) (t' := ⟨t, ht⟩)
        (h.injective (by rw [hγ, hγ]; exact e))
      exact ⟨hij, congrArg Subtype.val hst⟩
    · have hn : ρ (u i t) ≠ 0 := fun e => by
        rcases (hmem i t (Ioo_subset_Icc_self ht)).1 e with rfl | rfl
        exacts [ht.1.false, ht.2.false]
      have hle : 0 ≤ ρ (u i t) := by
        have : u i t ∈ range φ := ⟨_, hγ i ⟨t, Ioo_subset_Icc_self ht⟩⟩
        rwa [h.range_eq] at this
      exact hle.lt_of_ne' hn
    · have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
      refine ⟨(hmem i t htI).2 ht, fun h0 => ?_⟩
      obtain ⟨f, hf, hf0, hne⟩ := γ.arc_transverse' i ⟨t, htI⟩ ht
      refine hne (ContinuousLinearMap.ext fun v => ?_)
      have e := mfderiv_comp (⟨t, htI⟩ : Icc (0 : ℝ) 1) (hφd _) (hγd i _)
      have e' := mfderiv_comp (⟨t, htI⟩ : Icc (0 : ℝ) 1)
        (h.contDiff.contMDiff.mdifferentiable (by simp) _)
        ((hφd _).comp (⟨t, htI⟩ : Icc (0 : ℝ) 1) (hγd i _))
      rw [show ρ ∘ φ ∘ γ.arc i = fun t : Icc (0 : ℝ) 1 => ρ (u i t) by rw [hφγ]; rfl,
        (mfderiv_comp_subtypeVal_eq_zero_iff (t := ⟨t, htI⟩) (hρd i t htI)).2 h0, e,
        mfderiv_eq_fderiv] at e'
      exact (congrArg (fun A : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ => A v) (mfderiv_comp
        (⟨t, htI⟩ : Icc (0 : ℝ) 1) ((hf _).mdifferentiableAt (by simp)) (hγd i _))).trans
        (h.mfderiv_apply_eq_zero hf hf0 ((γ.arc_mem_boundary_iff i _).2 ht)
          (congrArg (fun A : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ => A v) e').symm)
  · rintro ⟨hd, hinj, hpos, hend⟩
    have hex : ∀ i (t : Icc (0 : ℝ) 1), ∃ x, φ x = u i t := fun i t => by
      rw [← mem_range, h.range_eq]
      rcases t.2.1.eq_or_lt with h0 | h0
      · exact (hend i t (Or.inl h0.symm)).1.ge
      rcases t.2.2.eq_or_lt with h1 | h1
      · exact (hend i t (Or.inr h1)).1.ge
      exact (hpos i t ⟨h0, h1⟩).le
    choose A hA using hex
    have hφA : ∀ i, φ ∘ A i = fun t : Icc (0 : ℝ) 1 => u i t := fun i => funext (hA i)
    have hAs : ∀ i, ContMDiff (𝓡∂ 1) J ∞ (A i) := fun i => h.contMDiff_of_comp (by
      obtain ⟨U, hU, hsub, hs⟩ := hu i
      rw [hφA]
      exact hs.contMDiffOn.comp_contMDiff contMDiff_subtypeVal_Icc fun t => hsub t.2)
    refine ⟨fun e => A e.1 (if e.2 then 1 else 0),
      { t2Space := T2Space.of_injective_continuous h.injective h.contMDiff.continuous
        toFun := fun j => j.elim0
        contMDiff' := fun j => j.elim0
        periodic' := fun j => j.elim0
        mfderiv_ne_zero' := fun j => j.elim0
        injective' := fun j => j.elim0
        arc := A
        arc_zero' := fun i => rfl
        arc_one' := fun i => rfl
        arc_contMDiff' := hAs
        arc_mfderiv_ne_zero' := fun i t h0 => hd i t t.2 ?_
        arc_injective' := fun i j s t e => ?_
        arc_ne_circle' := fun _ _ j => j.elim0
        arc_mem_boundary_iff' := fun i t => ?_
        arc_transverse' := fun i t ht => ⟨ρ ∘ φ, h.contDiff.contMDiff.comp h.contMDiff,
          fun x => (h.mem_boundary_iff x).1, fun h0 => (hend i t ht).2 ?_⟩
        circle_mem_interior' := fun j => j.elim0 }, hA⟩
    · have e := mfderiv_comp t ((h.contMDiff (A i t)).mdifferentiableAt (by simp))
        ((hAs i t).mdifferentiableAt (by simp))
      rw [hφA, h0] at e
      exact (mfderiv_comp_subtypeVal_eq_zero_iff (hud i t t.2)).1
        (e.trans (ContinuousLinearMap.comp_zero _))
    · obtain ⟨hij, hst⟩ := hinj i j s s.2 t t.2 (by rw [← hA, ← hA, e])
      exact ⟨hij, Subtype.ext hst⟩
    · rw [h.mem_boundary_iff, hA]
      refine ⟨fun h0 => ?_, fun ht => (hend i t ht).1⟩
      by_contra hn
      push Not at hn
      exact (hpos i t ⟨t.2.1.lt_of_ne' hn.1, t.2.2.lt_of_ne hn.2⟩).ne' h0
    · refine (mfderiv_comp_subtypeVal_eq_zero_iff (hρd i t t.2)).1 ?_
      rw [show (fun s : Icc (0 : ℝ) 1 => ρ (u i s)) = ρ ∘ φ ∘ A i by rw [hφA]; rfl]
      exact h0

/-- The arcs of a link in a manifold drawn in the plane are restrictions of smooth curves. -/
theorem exists_contDiff (h : IsDrawing J φ ρ) {P : Fin a × Bool → M} (γ : Link J M P 0)
    (i : Fin a) : ∃ u : ℝ → ℂ, ContDiff ℝ ∞ u ∧ ∀ t, φ (γ.arc i t) = u t := by
  obtain ⟨u, hu, he⟩ := Canon.exists_contDiff_eqOn_Icc zero_lt_one
    (u := fun t => φ (γ.arc i (projIcc (0 : ℝ) 1 zero_le_one t)))
    ((h.contMDiff.comp (γ.arc_contMDiff i)).comp_contMDiffOn contMDiffOn_projIcc).contDiffOn
  exact ⟨u, hu, fun t => by simp [he t.2]⟩

end IsDrawing

end Published2.Links.PlaneCurves
