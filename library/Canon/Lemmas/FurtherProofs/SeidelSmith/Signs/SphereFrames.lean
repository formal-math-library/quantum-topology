/-
Products of two-spheres are stably framed.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Frames
import Canon.SymplecticKhovanov.Invariant.SpherePower

/-!
# Frames of products of spheres

The tangent spaces of a two-sphere are framed after one direction is added, the normal one.  If the
same is true of another submanifold, it is true of the product: its added direction is used for the
sphere, and the normal direction of the sphere for the product.

## Main results

* `SeidelSmith.isStablyFramed_of_isSpherePower`
-/

open Set Metric EmbeddedKahler
open scoped ContDiff InnerProductSpace

namespace SeidelSmith

/-- The tangent spaces of products of two-spheres have frames after two directions are added. -/
theorem exists_frame_spheres (n : ℕ) :
    ∃ h : (Fin n → EuclideanSpace ℝ (Fin 3)) → ℝ × (Fin (2 * n + 1) → ℝ) →L[ℝ]
        (Fin n → EuclideanSpace ℝ (Fin 3)) × (Fin 2 → ℝ), ContDiff ℝ ∞ h ∧
      ∀ x ∈ univ.pi fun _ => sphere 0 1, BijOn (h x) univ {v | ∀ i, ⟪x i, v.1 i⟫_ℝ = 0} := by
  induction n with
  | zero =>
    let e : (ℝ × (Fin 1 → ℝ)) ≃L[ℝ] (Fin 0 → EuclideanSpace ℝ (Fin 3)) × (Fin 2 → ℝ) :=
      .ofFinrankEq (by simp [Module.finrank_zero_of_subsingleton])
    exact ⟨fun _ => e, contDiff_const, fun x _ => by simpa [bijOn_univ] using e.bijective⟩
  | succ n hn =>
    obtain ⟨h, hh, hb⟩ := hn
    let e : (ℝ × (Fin (2 * (n + 1) + 1) → ℝ)) ≃L[ℝ]
        EuclideanSpace ℝ (Fin 3) × (Fin (2 * n + 1) → ℝ) := .ofFinrankEq (by simp; ring)
    let u := (ContinuousLinearMap.fst ℝ _ _).comp e.toContinuousLinearMap
    let a := (ContinuousLinearMap.snd ℝ _ _).comp e.toContinuousLinearMap
    let k (x : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) :=
      (h (Fin.tail x)).comp (((innerSL ℝ (x 0)).comp u).prod a)
    have hk : ContDiff ℝ ∞ k := by
      have h1 : ContDiff ℝ ∞ fun x : Fin (n + 1) → EuclideanSpace ℝ (Fin 3) => Fin.tail x :=
        contDiff_pi.2 fun i => contDiff_apply ℝ (EuclideanSpace ℝ (Fin 3)) i.succ
      refine (hh.comp h1).clm_comp (contDiff_clm_apply_iff.2 fun w => ?_)
      exact ((contDiff_apply ℝ _ 0).inner ℝ contDiff_const).prodMk contDiff_const
    refine ⟨fun x => (ContinuousLinearMap.finCons (u - ((innerSL ℝ (x 0)).comp u).smulRight (x 0))
      ((ContinuousLinearMap.fst ℝ _ _).comp (k x))).prod
        ((ContinuousLinearMap.snd ℝ _ _).comp (k x)), contDiff_clm_apply_iff.2 fun w => ?_,
      fun x hx => ?_⟩
    · have h1 := hk.clm_apply (contDiff_const (c := w))
      refine ContDiff.prodMk (contDiff_pi.2 (Fin.cases ?_ fun i => ?_)) (contDiff_snd.comp h1)
      · have h2 := contDiff_apply (n := ∞) ℝ (EuclideanSpace ℝ (Fin 3)) (0 : Fin (n + 1))
        exact contDiff_const.sub ((h2.inner ℝ contDiff_const).smul h2)
      · exact (contDiff_apply ℝ (EuclideanSpace ℝ (Fin 3)) i).comp (contDiff_fst.comp h1)
    · have h0 : ‖x 0‖ = 1 := by simpa using hx 0 trivial
      have hb' := hb (Fin.tail x) fun i _ => hx i.succ trivial
      refine ⟨fun w _ => ?_, fun w _ w' _ hw => ?_, fun v hv => ?_⟩
      · refine Fin.cases ?_ fun i => hb'.mapsTo trivial i
        simp [inner_sub_right, inner_smul_right, h0]
      · have h1 : k x w = k x w' := Prod.ext
          (funext fun i => congrFun (congrArg Prod.fst hw) i.succ) (congrArg Prod.snd hw :)
        have h2 := hb'.injOn (mem_univ _) (mem_univ _) h1
        have h3 : u w - ⟪x 0, u w⟫_ℝ • x 0 = u w' - ⟪x 0, u w'⟫_ℝ • x 0 :=
          congrFun (congrArg Prod.fst hw) 0
        have h4 : ⟪x 0, u w⟫_ℝ = ⟪x 0, u w'⟫_ℝ := congrArg Prod.fst h2
        rw [h4] at h3
        exact e.injective (Prod.ext (sub_left_injective h3) (congrArg Prod.snd h2 :))
      · obtain ⟨⟨t, b⟩, -, htb⟩ := hb'.surjOn (a := (Fin.tail v.1, v.2)) fun i => hv i.succ
        have h1 : ⟪x 0, v.1 0 + t • x 0⟫_ℝ = t := by
          simp [inner_add_right, inner_smul_right, h0, hv 0]
        have h2 : k x (e.symm (v.1 0 + t • x 0, b)) = (Fin.tail v.1, v.2) := by
          simpa [k, u, a, h1] using htb
        exact ⟨e.symm (v.1 0 + t • x 0, b), trivial, Prod.ext (funext (Fin.cases (by simp [u, h1])
          fun i => congrFun (congrArg Prod.fst h2) i)) (congrArg Prod.snd h2 :)⟩

/-- The tangent vectors of a product of spheres. -/
theorem mem_tangentConeAt_spheres_iff {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {x v : ι → F} (hx : x ∈ univ.pi fun _ => sphere 0 1) :
    v ∈ tangentConeAt ℝ (univ.pi fun _ => sphere 0 1) x ↔ ∀ i, ⟪x i, v i⟫_ℝ = 0 := by
  have hn : ∀ y : ι → F, y ∈ univ.pi (fun _ => sphere 0 1) ↔ ∀ i, ‖y i‖ = 1 := fun y => by
    simp [mem_pi]
  refine ⟨fun hv i => ?_, fun hv => ?_⟩
  · have h1 := ((hasStrictFDerivAt_norm_sq (x i)).hasFDerivAt.comp x
      (hasFDerivAt_apply i x)).hasFDerivWithinAt.unique_on
        ((hasFDerivWithinAt_const (1 : ℝ) x _).congr (fun y hy => by simp [(hn y).1 hy i])
          (by simp [(hn x).1 hx i])) hv
    simpa using h1
  · let γ (t : ℝ) (i : ι) : F := (√(1 + t ^ 2 * ‖v i‖ ^ 2))⁻¹ • (x i + t • v i)
    have hγ : HasDerivAt γ v 0 := hasDerivAt_pi.2 fun i => by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * ‖v i‖ ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v i‖ ^ 2)).const_add 1
      exact (((h1.sqrt (by simp)).inv (by simp)).smul
        (((hasDerivAt_id (0 : ℝ)).smul_const (v i)).const_add (x i))).congr_deriv (by simp)
    have hγS : ∀ t, γ t ∈ univ.pi fun _ => sphere 0 1 := fun t => (hn _).2 fun i => by
      have h1 : ‖x i + t • v i‖ ^ 2 = 1 + t ^ 2 * ‖v i‖ ^ 2 := by
        rw [norm_add_sq_real, (hn x).1 hx, inner_smul_right, hv, norm_smul, mul_pow]
        simp
      rw [norm_smul, ← h1, Real.sqrt_sq (norm_nonneg _), norm_inv, norm_norm]
      refine inv_mul_cancel₀ fun h => ?_
      rw [h] at h1
      nlinarith [sq_nonneg (t * ‖v i‖)]
    have h1 := hγ.hasFDerivAt.hasFDerivWithinAt (s := univ).mapsTo_tangent_cone
      (show (1 : ℝ) ∈ tangentConeAt ℝ univ 0 by rw [tangentConeAt_univ]; trivial)
    have h2 : γ 0 = x := by simp [γ]
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul, h2] at h1
    exact tangentConeAt_mono (s := γ '' univ) (by rintro _ ⟨t, -, rfl⟩; exact hγS t) h1

/-- Products of two-spheres are stably framed. -/
theorem isStablyFramed_of_isSpherePower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} {L : Set E} (hL : SymplecticKhovanov.IsSpherePower n L) :
    IsStablyFramed (2 * n) L := by
  obtain ⟨h, hh, hb⟩ := exists_frame_spheres n
  obtain ⟨f, g, hf, hg, hfL, hgf, hfg⟩ := hL
  have hfd := hf.differentiable (by simp)
  have hgd := hg.differentiable (by simp)
  have hT : ∀ x ∈ univ.pi fun _ => sphere 0 1, BijOn (fderiv ℝ f x)
      {v | ∀ i, ⟪x i, v i⟫_ℝ = 0} (tangent L (f x)) := fun x hx => by
    have hgf' : ∀ v, (∀ i, ⟪x i, v i⟫_ℝ = 0) → fderiv ℝ g (f x) (fderiv ℝ f x v) = v := fun v hv =>
      ((hgd _).hasFDerivAt.comp x (hfd x).hasFDerivAt).hasFDerivWithinAt.unique_on
        ((hasFDerivWithinAt_id x _).congr hgf (hgf hx)) ((mem_tangentConeAt_spheres_iff hx).2 hv)
    refine ⟨fun v hv => Submodule.subset_span ?_, fun v hv v' hv' h => ?_, fun w hw => ?_⟩
    · exact tangentConeAt_mono hfL.mapsTo.image_subset
        ((hfd x).hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone
          ((mem_tangentConeAt_spheres_iff hx).2 hv))
    · rw [← hgf' v hv, ← hgf' v' hv', h]
    · induction hw using Submodule.span_induction with
      | mem w hw =>
        have h1 := (hgd _).hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hw
        rw [hgf hx] at h1
        refine ⟨fderiv ℝ g (f x) w, (mem_tangentConeAt_spheres_iff hx).1
          (tangentConeAt_mono (hgf.mapsTo hfL.surjOn).image_subset h1), ?_⟩
        have h2 := (hfd (g (f x))).hasFDerivAt.comp _ (hgd (f x)).hasFDerivAt
        rw [hgf hx] at h2
        exact h2.hasFDerivWithinAt.unique_on
          ((hasFDerivWithinAt_id _ _).congr hfg (hfg (hfL.mapsTo hx))) hw
      | zero => exact ⟨0, fun i => by simp, map_zero _⟩
      | add _ _ _ _ h h' =>
        obtain ⟨v, hv, rfl⟩ := h
        obtain ⟨v', hv', rfl⟩ := h'
        exact ⟨v + v', fun i => by simp [inner_add_right, hv i, hv' i], map_add _ _ _⟩
      | smul c _ _ h =>
        obtain ⟨v, hv, rfl⟩ := h
        exact ⟨c • v, fun i => by simp [inner_smul_right, hv i], map_smul _ _ _⟩
  let e : (Fin (2 * n + 2) → ℝ) ≃L[ℝ] ℝ × (Fin (2 * n + 1) → ℝ) := .ofFinrankEq (by simp; ring)
  refine ⟨fun y => (((fderiv ℝ f (g y)).prodMap (.id ℝ _)).comp (h (g y))).comp
    e.toContinuousLinearMap, contDiff_clm_apply_iff.2 fun w => ?_, fun y hy => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun y => h (g y) (e w) := (hh.comp hg).clm_apply contDiff_const
    exact (((hf.fderiv_right (by simp)).comp hg).clm_apply (contDiff_fst.comp h1)).prodMk
      (contDiff_snd.comp h1)
  · obtain ⟨x, hx, rfl⟩ := hfL.surjOn hy
    have h1 := (hT x hx).prodMap (bijOn_id (univ : Set (Fin 2 → ℝ)))
    rw [prod_univ, prod_univ] at h1
    beta_reduce
    rw [hgf hx]
    exact (h1.comp (hb x hx)).comp (bijOn_univ.2 e.bijective)

end SeidelSmith
