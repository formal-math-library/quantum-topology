/-
The ghost vacua of images of pointed curves.
-/
import Canon.TopologicalTheories.ConformalBlocks.FlatSections.GhostVacua
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.ImageExpansions
import Canon.Lemmas.FurtherNotions.Ghost.Reindex

/-!
# Naturality of the ghost vacua

A diffeomorphism of marked surfaces which carries one pointed curve to another identifies the Fock
spaces of the ghosts at their points.  It carries ghost vacua to ghost vacua, and the preferred
frame of a subgroup to that of its image.

## Main definitions and results

* `FurtherNotions.Ghost.pushVacuum`: the action of a diffeomorphism on linear forms.
* `FurtherNotions.Ghost.pushVacuum_mem_vacua_iff`: ghost vacua.
* `FurtherNotions.Ghost.IsPreferredFrame.image`: preferred frames.
-/

open Set AlgebraicTopology BordismB BordismB.MarkedSurface FarTopology.ConformalBlocks

noncomputable section

namespace FurtherNotions.Ghost

variable {S T : MarkedSurface} {m : ℕ}

/-- **The action of a diffeomorphism on the linear forms** on the Fock spaces of the ghosts. -/
def pushVacuum (φ : Morphism.MarkedDiffeo S T) (m : ℕ) :
    Module.Dual ℂ (Fock (PointIndex S m)) ≃ₗ[ℂ] Module.Dual ℂ (Fock (PointIndex T m)) :=
  (reindex (indexEquiv φ m)).symm.dualMap

variable {φ : Morphism.MarkedDiffeo S T} {c : PointedCurve S m} {c' : PointedCurve T m}

/-- The value of a carried form at a carried vector. -/
theorem pushVacuum_reindex (e : Module.Dual ℂ (Fock (PointIndex S m))) (v : Fock (PointIndex S m)) :
    pushVacuum φ m e (reindex (indexEquiv φ m) v) = e v :=
  congrArg e ((reindex (indexEquiv φ m)).symm_apply_apply v)

/-- A linear form which is carried to a ghost vacuum of an image is a ghost vacuum. -/
theorem mem_vacua_of_pushVacuum_mem (h : PointedCurve.IsImage φ c c')
    {e : Module.Dual ℂ (Fock (PointIndex S m))} (he : pushVacuum φ m e ∈ vacua c') :
    e ∈ vacua c := by
  refine ⟨fun f hf v => ?_, fun η w hη hw v => ?_⟩
  · rw [← pushVacuum_reindex (φ := φ), reindex_functionMode]
    exact he.1 _ (h.symm.comp_mem_expansions hf) _
  · rw [← pushVacuum_reindex (φ := φ), reindex_formMode]
    refine he.2 (pushCovector φ η) _ ?_ (fun i => ?_) _
    · have hset : φ.1.symm ⁻¹' (range c.point)ᶜ = (range c'.point)ᶜ := by
        ext y
        refine not_congr ⟨fun ⟨i, hi⟩ => ⟨indexEquiv φ m i, ?_⟩, fun ⟨j, hj⟩ => ?_⟩
        · exact (h.point_eq i).trans ((congrArg φ.1 hi).trans (φ.1.apply_symm_apply y))
        · obtain ⟨i, rfl⟩ := (indexEquiv φ m).surjective j
          exact ⟨i, φ.1.injective ((h.point_eq i).symm.trans
            (hj.trans (φ.1.apply_symm_apply y).symm))⟩
      exact hset ▸ h.isHolomorphicFormOn hη
    · obtain ⟨i, rfl⟩ := (indexEquiv φ m).surjective i
      rw [Function.comp_apply, Equiv.symm_apply_apply]
      exact h.isFormExpansion (hw i)

/-- **The ghost vacua of a curve are carried to those of an image.** -/
theorem pushVacuum_mem_vacua_iff (h : PointedCurve.IsImage φ c c')
    {e : Module.Dual ℂ (Fock (PointIndex S m))} : pushVacuum φ m e ∈ vacua c' ↔ e ∈ vacua c :=
  ⟨mem_vacua_of_pushVacuum_mem h, fun he => mem_vacua_of_pushVacuum_mem h.symm
    (show (pushVacuum φ m).symm (pushVacuum φ m e) ∈ vacua c by
      rwa [LinearEquiv.symm_apply_apply])⟩

variable {L : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}

/-- **One-forms with unit periods are carried to such forms**, for the carried subgroup. -/
theorem HasUnitPeriods.image (h : PointedCurve.IsImage φ c c') {g : ℕ}
    {θ : Fin g → CovectorField S.surface.carrier} (hθ : HasUnitPeriods c L θ) :
    HasUnitPeriods c' (Morphism.push (Quot.mk _ φ) L) fun j => pushCovector φ (θ j) := by
  obtain ⟨hol, a, γ, hai, has, hdual, hper⟩ := hθ
  set ψ : Morphism.MarkedDiffeo T S := ⟨φ.1.symm, φ.2.symm⟩
  let e : singularCohomologyB ℤ S.surface.carrier ℤ 1 ≃ₗ[ℤ]
      singularCohomologyB ℤ T.surface.carrier ℤ 1 :=
    .ofLinearMap (pullClass ψ) (pullClass φ)
      (LinearMap.ext fun x => pullClass_pullClass_symm ψ x)
      (LinearMap.ext fun x => pullClass_pullClass_symm φ x)
  refine ⟨fun j => h.mem_holomorphicForms (hol j), fun k => e (a k), fun k => φ.1 ∘ γ k,
    hai.map' _ e.ker, ?_, fun k => (hdual k).image (pullClass_pullClass_symm φ _),
    fun i j => (pathIntegral_pushCovector _ (hdual i).1).trans (hper i j)⟩
  rw [show Set.range (fun k => e (a k)) = e '' Set.range a from Set.range_comp e a,
    ← LinearEquiv.coe_coe, ← Submodule.map_span, has]
  exact Submodule.map_equiv_eq_comap_symm e L

/-- **The preferred frame of a subgroup is carried to that of its image.** -/
theorem IsPreferredFrame.image (h : PointedCurve.IsImage φ c c')
    {e : Module.Dual ℂ (Fock (PointIndex S m))} (he : IsPreferredFrame c L e) :
    IsPreferredFrame c' (Morphism.push (Quot.mk _ φ) L) (pushVacuum φ m e) := by
  obtain ⟨hv, g, n, θ, w, q, hθ, hw, hq, hdet⟩ := he
  refine ⟨(pushVacuum_mem_vacua_iff h).2 hv, g, n, fun j => pushCovector φ (θ j),
    fun j => w j ∘ (indexEquiv φ m).symm, fun k => indexEquiv φ m (q k), hθ.image h,
    fun j i => ?_, fun y => ?_, fun f => ?_⟩
  · obtain ⟨i, rfl⟩ := (indexEquiv φ m).surjective i
    simpa using h.isFormExpansion (hw j i)
  · refine (existsUnique_congr fun k => ?_).2 (hq (φ.1.symm y))
    rw [h.point_eq]
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · have := φ.1.symm.continuous.image_connectedComponent_subset y (mem_image_of_mem _ hk)
      rwa [φ.1.symm_apply_apply] at this
    · have := φ.1.continuous.image_connectedComponent_subset _ (mem_image_of_mem _ hk)
      rwa [φ.1.apply_symm_apply] at this
  · obtain ⟨f, rfl⟩ : ∃ f' : Fin g → PointIndex S m → LaurentSeries ℂ,
        f = fun i => f' i ∘ (indexEquiv φ m).symm :=
      ⟨fun i => f i ∘ indexEquiv φ m, funext fun i => funext fun k =>
        (congrArg (f i) ((indexEquiv φ m).apply_symm_apply k)).symm⟩
    rw [← reindex_vacuum (indexEquiv φ m),
      ← reindex_prod_ofFn _ (fun k v => reindex_cMode (indexEquiv φ m) (q k) 0 v),
      ← reindex_prod_ofFn _ (fun i v => reindex_functionMode (indexEquiv φ m) (f i) v),
      pushVacuum_reindex, hdet]
    congr 1
    ext i j
    exact ((indexEquiv φ m).symm.sum_comp fun k => (f i k * w j k).coeff (-1)).symm

end FurtherNotions.Ghost
