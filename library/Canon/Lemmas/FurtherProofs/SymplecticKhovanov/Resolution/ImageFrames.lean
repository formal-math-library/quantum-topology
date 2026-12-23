import Canon.Lemmas.Bordism.Higher.UnitSphereTangent
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Frames
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Linked

/-!
# Images of submanifolds, and products with a sphere

An embedding that has a smooth left inverse carries stable frames and primitives of the forms of
potentials from a submanifold to its image.  A product with a two-sphere has a stable frame if the
other factor has one.

## Main results

* `SymplecticKhovanov.isStablyFramed_image`, `SymplecticKhovanov.isExactFor_image`
* `SymplecticKhovanov.isSubmanifold_prod_sphere`, `SymplecticKhovanov.exists_frame_prod_sphere`
-/

open EmbeddedKahler HigherBord Metric Module SeidelSmith Set
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SymplecticKhovanov

section Image

variable {F E V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Set F}

/-- Maps that agree on a set have the same derivatives along it. -/
theorem fderiv_apply_eq_of_eqOn_span {x w : F} (hx : x ∈ X)
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ X x)) {f g : F → V} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (h : EqOn f g X) : fderiv ℝ f x w = fderiv ℝ g x w :=
  LinearMap.eqOn_span (f := (fderiv ℝ f x : F →ₗ[ℝ] V)) (g := fderiv ℝ g x)
    (hf.hasFDerivAt.hasFDerivWithinAt.unique_on
      (hg.hasFDerivAt.hasFDerivWithinAt.congr h (h hx))) hw

variable {g : F → E} {g' : E → F} (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g')
  (hgg : ∀ x ∈ X, g' (g x) = x)
include hg hg' hgg

/-- Along a set, functions of a left inverse have the derivatives of the functions. -/
theorem fderiv_comp_leftInverse_apply {k : F → V} (hk : Differentiable ℝ k) {x w : F} (hx : x ∈ X)
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ X x)) :
    fderiv ℝ (fun y => k (g' y)) (g x) (fderiv ℝ g x w) = fderiv ℝ k x w := by
  have h1 := (hk.comp (hg'.differentiable (by simp))).differentiableAt (x := g x)
  have h2 := h1.hasFDerivAt.comp x (hg.differentiable (by simp) x).hasFDerivAt
  have h3 := fderiv_apply_eq_of_eqOn_span hx hw h2.differentiableAt (hk x) fun y hy =>
    congrArg k (hgg y hy)
  rw [← h3, h2.fderiv]
  rfl

variable (ht : ∀ x ∈ X, tangent (g '' X) (g x) =
  (Submodule.span ℝ (tangentConeAt ℝ X x)).map (fderiv ℝ g x : F →ₗ[ℝ] E))
include ht

/-- **Images of submanifolds with a stable frame.** -/
theorem isStablyFramed_image {m : ℕ} {f : F → (Fin (m + 2) → ℝ) →L[ℝ] F × (Fin 2 → ℝ)}
    (hf : ContDiff ℝ ∞ f) (hf' : ∀ x ∈ X, BijOn (f x) univ
      {w | w.1 ∈ Submodule.span ℝ (tangentConeAt ℝ X x)}) : IsStablyFramed m (g '' X) := by
  refine ⟨fun y => ((fderiv ℝ g (g' y)).prodMap (.id ℝ _)).comp (f (g' y)),
    contDiff_clm_apply_iff.2 fun z => ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun y => f (g' y) z := (hf.comp hg').clm_apply contDiff_const
    exact (((hg.fderiv_right (by simp)).comp hg').clm_apply h1.fst).prodMk h1.snd
  rintro _ ⟨x, hx, rfl⟩
  beta_reduce
  rw [hgg x hx, ht x hx]
  have h1 : BijOn (fderiv ℝ g x) (Submodule.span ℝ (tangentConeAt ℝ X x) : Set F)
      ((Submodule.span ℝ (tangentConeAt ℝ X x)).map (fderiv ℝ g x : F →ₗ[ℝ] E) : Set E) := by
    refine ⟨fun w hw => ⟨w, hw, rfl⟩, fun v hv w hw hvw => ?_, fun _ hw => hw⟩
    have h2 : ∀ w ∈ Submodule.span ℝ (tangentConeAt ℝ X x),
        fderiv ℝ g' (g x) (fderiv ℝ g x w) = w := fun w hw => by
      simpa using fderiv_comp_leftInverse_apply hg hg' hgg differentiable_id hx hw
    rw [← h2 v hv, ← h2 w hw, hvw]
  have h2 := h1.prodMap (bijOn_id (univ : Set (Fin 2 → ℝ)))
  rw [prod_univ, prod_univ] at h2
  exact h2.comp (hf' x hx)

/-- **Images of submanifolds that are exact for a potential.** -/
theorem isExactFor_image {Φ : E → ℝ} {k : F → ℝ} (hk : ContDiff ℝ ∞ k)
    (h : ∀ x ∈ X, ∀ w ∈ Submodule.span ℝ (tangentConeAt ℝ X x),
      potentialForm Φ (g x) (fderiv ℝ g x w) = fderiv ℝ k x w) : IsExactFor Φ (g '' X) := by
  refine ⟨fun y => k (g' y), hk.comp hg', ?_⟩
  rintro _ ⟨x, hx, rfl⟩ v hv
  rw [ht x hx] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  exact (h x hx w hw).trans
    (fderiv_comp_leftInverse_apply hg hg' hgg (hk.differentiable (by simp)) hx hw).symm

end Image

section Sphere

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {V : Set F}
  {m : ℕ} (hV : HigherBord.IsSubmanifold m V)
include hV

/-- **The product of a submanifold with a two-sphere**, with its tangent vectors. -/
theorem isSubmanifold_prod_sphere :
    HigherBord.IsSubmanifold (m + 2) (V ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ∀ x ∈ V ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ w,
        w ∈ Submodule.span ℝ (tangentConeAt ℝ (V ×ˢ sphere 0 1) x) ↔
          w.1 ∈ Submodule.span ℝ (tangentConeAt ℝ V x.1) ∧ ⟪x.2, w.2⟫_ℝ = 0 := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have key : ∀ x ∈ V ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∃ (c : ℕ) (G : _ → Fin c → ℝ),
      c + (m + 2) = finrank ℝ (F × EuclideanSpace ℝ (Fin 3)) ∧
        IsLocalEquation (V ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x G ∧ ∀ w,
          fderiv ℝ G x w = 0 ↔
            w.1 ∈ Submodule.span ℝ (tangentConeAt ℝ V x.1) ∧ ⟪x.2, w.2⟫_ℝ = 0 := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨c, f, hc, hf⟩ := hV _ hx
    have ht : ∀ w, w ∈ Submodule.span ℝ (tangentConeAt ℝ V x.1) ↔
        fderiv ℝ f x.1 w = 0 := fun w => by
      rw [hf.tangentConeAt_eq hx, Submodule.span_eq]
      rfl
    obtain ⟨hf, hs, U, hU, hxU, hVU⟩ := hf
    obtain ⟨hf', hs', U', hU', hxU', hVU'⟩ := isLocalEquation_unitSphere hx'
    let L := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := (Fin c → ℝ) × (Fin 1 → ℝ))
      (F := Fin (c + 1) → ℝ) (by simp)
    have h1 : HasFDerivAt (fun z : F × EuclideanSpace ℝ (Fin 3) =>
        L (f z.1, unitSphereEquation z.2))
        (L.toContinuousLinearMap.comp (((fderiv ℝ f x.1).comp (.fst ℝ _ _)).prod
          ((fderiv ℝ unitSphereEquation x.2).comp (.snd ℝ _ _)))) x :=
      L.toContinuousLinearMap.hasFDerivAt.comp x
        (((hf.differentiable (by simp) _).hasFDerivAt.comp x hasFDerivAt_fst).prodMk
          ((hf'.differentiable (by simp) _).hasFDerivAt.comp x hasFDerivAt_snd))
    refine ⟨c + 1, fun z => L (f z.1, unitSphereEquation z.2), ?_,
      ⟨L.contDiff.comp ((hf.comp contDiff_fst).prodMk (hf'.comp contDiff_snd)), ?_, U ×ˢ U',
        hU.prod hU', ⟨hxU, hxU'⟩, ?_⟩, fun w => ?_⟩
    · rw [finrank_prod, finrank_euclideanSpace_fin]
      omega
    · rw [h1.fderiv]
      refine L.surjective.comp fun y => ?_
      obtain ⟨v, hv⟩ := hs y.1
      obtain ⟨w, hw⟩ := hs' y.2
      exact ⟨(v, w), Prod.ext hv hw⟩
    · ext z
      have h2 := Set.ext_iff.1 hVU z.1
      have h3 := Set.ext_iff.1 hVU' z.2
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, map_eq_zero_iff _ L.injective,
        Prod.mk_eq_zero, mem_prod] at h2 h3 ⊢
      tauto
    · rw [h1.fderiv, ht]
      have h2 : fderiv ℝ unitSphereEquation x.2 w.2 = 0 ↔ ⟪x.2, w.2⟫_ℝ = 0 := by
        rw [fderiv_unitSphereEquation_apply, funext_iff]
        simp
      rw [← h2]
      exact (map_eq_zero_iff L L.injective).trans Prod.mk_eq_zero
  refine ⟨fun x hx => ?_, fun x hx w => ?_⟩
  · obtain ⟨c, G, hc, hG, -⟩ := key x hx
    exact ⟨c, G, hc, hG⟩
  · obtain ⟨c, G, -, hG, hk⟩ := key x hx
    rw [hG.tangentConeAt_eq hx, Submodule.span_eq]
    exact hk w

/-- **The product with a two-sphere has a stable frame** if the submanifold has one. -/
theorem exists_frame_prod_sphere {f : F → (Fin (m + 2) → ℝ) →L[ℝ] F × (Fin 2 → ℝ)}
    (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ y ∈ V, BijOn (f y) univ {v | v.1 ∈ Submodule.span ℝ (tangentConeAt ℝ V y)}) :
    ∃ f' : F × EuclideanSpace ℝ (Fin 3) → (Fin (m + 2 + 2) → ℝ) →L[ℝ]
        (F × EuclideanSpace ℝ (Fin 3)) × (Fin 2 → ℝ), ContDiff ℝ ∞ f' ∧
      ∀ x ∈ V ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, BijOn (f' x) univ
        {w | w.1 ∈ Submodule.span ℝ (tangentConeAt ℝ (V ×ˢ sphere 0 1) x)} := by
  obtain ⟨e⟩ : Nonempty ((Fin (m + 2 + 2) → ℝ) ≃L[ℝ] (Fin (m + 2) → ℝ) × ℝ × ℝ) :=
    ⟨.ofFinrankEq (by simp)⟩
  obtain ⟨L⟩ : Nonempty (((Fin 2 → ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    ⟨.ofFinrankEq (by simp)⟩
  let J : (F × (Fin 2 → ℝ)) × ℝ × ℝ →L[ℝ] F × EuclideanSpace ℝ (Fin 3) × ℝ :=
    ((ContinuousLinearMap.fst ℝ _ _).comp (.fst ℝ _ _)).prod ((L.toContinuousLinearMap.comp
      (((ContinuousLinearMap.snd ℝ _ _).comp (.fst ℝ _ _)).prod
        ((ContinuousLinearMap.fst ℝ _ _).comp (.snd ℝ _ _)))).prod
          ((ContinuousLinearMap.snd ℝ _ _).comp (.snd ℝ _ _)))
  let B (v : EuclideanSpace ℝ (Fin 3)) : F × EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ]
      (F × EuclideanSpace ℝ (Fin 3)) × (Fin 2 → ℝ) :=
    let y := (ContinuousLinearMap.fst ℝ _ _).comp (.snd ℝ F (EuclideanSpace ℝ (Fin 3) × ℝ))
    ((ContinuousLinearMap.fst ℝ _ _).prod (y - ((innerSL ℝ v).comp y).smulRight v)).prod
      (ContinuousLinearMap.pi ![(innerSL ℝ v).comp y,
        (ContinuousLinearMap.snd ℝ _ _).comp (.snd ℝ _ _)])
  have hB : ∀ v u, B v u = ((u.1, u.2.1 - ⟪v, u.2.1⟫_ℝ • v), ![⟪v, u.2.1⟫_ℝ, u.2.2]) := fun v u =>
    Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  let A (x : F × EuclideanSpace ℝ (Fin 3)) : (Fin (m + 2 + 2) → ℝ) →L[ℝ]
      F × EuclideanSpace ℝ (Fin 3) × ℝ :=
    J.comp (((f x.1).prodMap (.id ℝ (ℝ × ℝ))).comp e.toContinuousLinearMap)
  have hA : ∀ x z, A x z = J (f x.1 (e z).1, (e z).2) := fun x z => rfl
  refine ⟨fun x => (B x.2).comp (A x), contDiff_clm_apply_iff.2 fun z => ?_, fun x hx => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun x : F × EuclideanSpace ℝ (Fin 3) => J (f x.1 (e z).1, (e z).2) :=
      J.contDiff.comp (((hf.comp contDiff_fst).clm_apply contDiff_const).prodMk contDiff_const)
    have h2 : ContDiff ℝ ∞ fun x : F × EuclideanSpace ℝ (Fin 3) =>
        ⟪x.2, (J (f x.1 (e z).1, (e z).2)).2.1⟫_ℝ := contDiff_snd.inner ℝ h1.snd.fst
    simp only [ContinuousLinearMap.comp_apply, hB, hA]
    exact (h1.fst.prodMk (h1.snd.fst.sub (h2.smul contDiff_snd))).prodMk
      (contDiff_pi.2 (Fin.forall_fin_two.2 ⟨h2, h1.snd.snd⟩))
  · have hv : ‖x.2‖ = 1 := mem_sphere_zero_iff_norm.1 hx.2
    have ht := (isSubmanifold_prod_sphere hV).2 x hx
    have h1 : BijOn (A x) univ
        {u | u.1 ∈ Submodule.span ℝ (tangentConeAt ℝ V x.1)} := by
      refine ⟨fun z _ => (hf' x.1 hx.1).mapsTo (mem_univ (e z).1), fun z _ z' _ h => ?_,
        fun u hu => ?_⟩
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
        obtain ⟨h5, h6⟩ := Prod.ext_iff.1 (L.injective h3)
        exact e.injective (Prod.ext ((hf' x.1 hx.1).injOn (mem_univ _) (mem_univ _)
          (Prod.ext h1 h5)) (Prod.ext h6 h4))
      · obtain ⟨ζ, -, hζ⟩ := (hf' x.1 hx.1).surjOn (show (u.1, (L.symm u.2.1).1) ∈ _ from hu)
        refine ⟨e.symm (ζ, (L.symm u.2.1).2, u.2.2), mem_univ _, ?_⟩
        change J (f x.1 (e (e.symm _)).1, (e (e.symm _)).2) = u
        rw [e.apply_symm_apply, hζ]
        exact Prod.ext rfl (Prod.ext (L.apply_symm_apply u.2.1) rfl)
    refine BijOn.comp (g := B x.2)
      ⟨fun u hu => (ht _).2 ?_, fun u _ u' _ h => ?_, fun w hw => ?_⟩ h1
    · rw [hB]
      exact ⟨hu, by simp [inner_sub_right, inner_smul_right, hv]⟩
    · rw [hB, hB] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h1
      have h5 : ⟪x.2, u.2.1⟫_ℝ = ⟪x.2, u'.2.1⟫_ℝ := congrFun h2 0
      have h6 : u.2.2 = u'.2.2 := congrFun h2 1
      simp only at h3 h4
      rw [h5] at h4
      exact Prod.ext h3 (Prod.ext (sub_left_injective h4) h6)
    · obtain ⟨h1, h2⟩ := (ht _).1 hw
      refine ⟨(w.1.1, w.1.2 + w.2 0 • x.2, w.2 1), h1, ?_⟩
      have h3 : ⟪x.2, w.1.2 + w.2 0 • x.2⟫_ℝ = w.2 0 := by
        simp [inner_add_right, inner_smul_right, hv, h2]
      rw [hB, h3, add_sub_cancel_right]
      exact Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

end Sphere

end SymplecticKhovanov
