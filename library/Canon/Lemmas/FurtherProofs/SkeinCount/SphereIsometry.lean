/-
Isometries of the three-sphere and Lagrangian solid tori in its cotangent bundle.
-/
import Canon.Geometry.Conifold.SolidTorus
import Canon.Lemmas.Geometry.Conifold.Basic

/-!
# Isometries of the three-sphere

An isometry of `ℝ⁴` acts on the cotangent bundle of the three-sphere and preserves its structures.

## Main definition

* `SkeinCount.covectorMap r`: the action of `r` on covectors.
-/

open ConifoldTransition
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SkeinCount

variable (r : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
  (x v w : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))

/-- The action of an isometry of `ℝ⁴` on covectors of the three-sphere. -/
def covectorMap : (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) where
  __ := r.toLinearEquiv.prodCongr r.toLinearEquiv
  norm_map' x := by simp [Prod.norm_def]

/-- The action of an isometry on covectors in coordinates. -/
theorem covectorMap_apply : covectorMap r x = (r x.1, r x.2) := rfl

/-- An isometry preserves the cotangent bundle of the sphere. -/
theorem covectorMap_mem : covectorMap r x ∈ cotangentSphere ↔ x ∈ cotangentSphere := by
  simp [cotangentSphere, covectorMap_apply]

/-- An isometry preserves the tangent spaces of the cotangent bundle. -/
theorem covectorMap_mem_tangent :
    covectorMap r v ∈ cotangentSphereTangent (covectorMap r x) ↔ v ∈ cotangentSphereTangent x := by
  simp [cotangentSphereTangent, covectorMap_apply]

/-- An isometry preserves the canonical symplectic form. -/
theorem canonicalForm_covectorMap :
    canonicalForm (covectorMap r x) ![covectorMap r v, covectorMap r w] =
      canonicalForm x ![v, w] := by
  simp [canonicalForm_apply, covectorMap_apply]

/-- An isometry commutes with the Liouville flow. -/
theorem liouvilleFlow_covectorMap (s : ℝ) :
    liouvilleFlow s (covectorMap r x) = covectorMap r (liouvilleFlow s x) := by
  simp [liouvilleFlow, covectorMap_apply]

/-- An isometry commutes with the retraction to the cotangent bundle. -/
theorem cotangentRetraction_covectorMap :
    cotangentRetraction (covectorMap r x) = covectorMap r (cotangentRetraction x) := by
  simp [cotangentRetraction, covectorMap_apply]

/-- An equivariance of the conifold transition preserves the discrepancy of invariant forms. -/
theorem conifoldDiscrepancy_covectorMap {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
    {ρ : ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ≃L[ℝ] (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hρ : ∀ a, conifoldMap (covectorMap r a) = ρ (conifoldMap a))
    (hη : ∀ x v w, η (ρ x) ![ρ v, ρ w] = η x ![v, w])
    (a v w : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    conifoldDiscrepancy η (covectorMap r a) ![covectorMap r v, covectorMap r w] =
      conifoldDiscrepancy η a ![v, w] := by
  let e := (covectorMap r).toContinuousLinearEquiv
  let g := fun b => conifoldMap (cotangentRetraction b)
  have h1 (v) : fderiv ℝ g (e a) (e v) = ρ (fderiv ℝ g a v) := by
    have h : g ∘ e = ρ ∘ g := funext fun b => by
      show conifoldMap (cotangentRetraction (covectorMap r b)) = _
      rw [cotangentRetraction_covectorMap, hρ]
      rfl
    have h2 : fderiv ℝ (g ∘ e) a = (fderiv ℝ g (e a)).comp (e : _ →L[ℝ] _) :=
      e.comp_right_fderiv
    have h3 : fderiv ℝ (ρ ∘ g) a = (ρ : _ →L[ℝ] _).comp (fderiv ℝ g a) := ρ.comp_fderiv
    exact DFunLike.congr_fun (h2.symm.trans ((congrArg (fderiv ℝ · a) h).trans h3)) v
  have h4 (v) : fderiv ℝ cotangentRetraction (e a) (e v) =
      e (fderiv ℝ cotangentRetraction a v) := by
    have h : cotangentRetraction ∘ e = e ∘ cotangentRetraction :=
      funext fun b => cotangentRetraction_covectorMap r b
    have h2 : fderiv ℝ (cotangentRetraction ∘ e) a =
        (fderiv ℝ cotangentRetraction (e a)).comp (e : _ →L[ℝ] _) := e.comp_right_fderiv
    have h3 : fderiv ℝ (e ∘ cotangentRetraction) a =
        (e : _ →L[ℝ] _).comp (fderiv ℝ cotangentRetraction a) := e.comp_fderiv
    exact DFunLike.congr_fun (h2.symm.trans ((congrArg (fderiv ℝ · a) h).trans h3)) v
  have h5 : g (e a) = ρ (g a) := by
    show conifoldMap (cotangentRetraction (covectorMap r a)) = _
    rw [cotangentRetraction_covectorMap, hρ]
  have h6 : cotangentRetraction (e a) = e (cotangentRetraction a) :=
    cotangentRetraction_covectorMap r a
  have key (b v w) : conifoldDiscrepancy η b ![v, w] = η (g b) ![fderiv ℝ g b v, fderiv ℝ g b w] -
      canonicalForm (cotangentRetraction b)
        ![fderiv ℝ cotangentRetraction b v, fderiv ℝ cotangentRetraction b w] := by
    rw [conifoldDiscrepancy, ContinuousAlternatingMap.sub_apply, pullbackTwoForm_apply,
      pullbackTwoForm_apply]
  refine (key (e a) (e v) (e w)).trans ?_
  rw [key a, h1, h1, h4, h4, h5, h6, hη]
  exact congrArg _ (canonicalForm_covectorMap r _ _ _)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Isometries take solid tori to solid tori. -/
theorem _root_.ConifoldTransition.IsProperSolidTorus.isometry {i : ℝ × ℂ → V}
    (h : IsProperSolidTorus i) (e : V ≃ₗᵢ[ℝ] V) : IsProperSolidTorus fun x => e (i x) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨e.contDiff.comp h1, fun t v => congrArg e (h2 t v), fun x => ?_,
    fun x y hxy => h4 x y (e.injective hxy), fun R => by simpa using h5 R⟩
  have h : fderiv ℝ (fun x => e (i x)) x =
      (e.toContinuousLinearEquiv : V →L[ℝ] V).comp (fderiv ℝ i x) :=
    e.toContinuousLinearEquiv.comp_fderiv
  rw [h]
  exact e.injective.comp (h3 x)

/-- Symplectic isometries take Lagrangian immersions to Lagrangian immersions. -/
theorem _root_.ConifoldTransition.IsLagrangianImmersion.isometry {T : V → Set V}
    {η : V → V [⋀^Fin 2]→L[ℝ] ℝ} {i : ℝ × ℂ → V} (h : IsLagrangianImmersion T η i) (e : V ≃ₗᵢ[ℝ] V)
    (hT : ∀ x v, e v ∈ T (e (i x)) ↔ v ∈ T (i x))
    (hη : ∀ x v w, η (e (i x)) ![e v, e w] = η (i x) ![v, w]) :
    IsLagrangianImmersion T η fun x => e (i x) := by
  refine ⟨e.contDiff.comp h.1, fun x => ?_⟩
  have hd : fderiv ℝ (fun x => e (i x)) x =
      (e.toContinuousLinearEquiv : V →L[ℝ] V).comp (fderiv ℝ i x) :=
    e.toContinuousLinearEquiv.comp_fderiv
  rw [hd]
  refine ⟨e.injective.comp (h.2 x).1, fun w => ?_⟩
  obtain ⟨w, rfl⟩ := e.surjective w
  have h1 := (h.2 x).2 w
  have h2 (u : ℝ × ℂ) : ((e.toContinuousLinearEquiv : V →L[ℝ] V).comp (fderiv ℝ i x)) u =
    e (fderiv ℝ i x u) := rfl
  simp only [h2, hη, hT, h1, Set.mem_range, e.injective.eq_iff]

end SkeinCount
