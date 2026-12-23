/-
Flat sections of the vacua and of the Verlinde bundle move alike under mapping classes.
-/
import Canon.Lemmas.FurtherProofs.LaszloTransport.Images
import Canon.Lemmas.FurtherProofs.LaszloTransport.Proofs.HorizontalValues
import Canon.Lemmas.FurtherProofs.LaszloTransport.Proofs.MarkingCurve
import Canon.Lemmas.FurtherProofs.LaszloTransport.Proofs.ThetaNaturality
import Canon.QuantumRep.SUn.Laszlo

/-!
# Mapping classes on flat sections of the vacua and of the Verlinde bundle

On a surface without marked points the value of a flat section of the vacua at one pointed curve is
the image of the value of a flat section of the Verlinde bundle, under an identification which
carries Hitchin's connection to that of the vacua.  A diffeomorphism moves both sections, and their
values correspond again.

## Main results

* `LaszloTransport.exists_transported_value`: the values over two points of Teichmüller space.
* `LaszloTransport.exists_translate_eq_smul`: the moved sections correspond.
-/

noncomputable section

open BordismB CFT FarTopology.ConformalBlocks FurtherTheory.Faithful FlatConnection LaszloRoute
  QuantisationTheory QuantumRep.SUn UpperHalfPlane
open scoped Manifold MatrixGroups

namespace LaszloTransport

variable {g N : ℕ} {hN : 2 ≤ N} {k : ℕ+}

/-- A vacuum is known from its linear form. -/
theorem injective_vacuaForm (hN : 2 ≤ N) (K : ℕ) (h : SurfaceGroupExtension g →* SL(2, ℝ)) :
    Function.Injective (vacuaForm hN K h) :=
  (vacuaFibre hN K h).injective_subtype

variable {M : MarkedSurface} [IsEmpty M.points]

/-- Every uniformisation has a pointed curve. -/
theorem exists_pointedCurve {Γ : Subgroup SL(2, ℝ)} {P : ℂ → M.surface.carrier}
    (hP : IsSmoothUniformisation M.surface Γ P) : ∃ c : PointedCurve M 1, IsUniformisedBy c P := by
  obtain ⟨V, σ, hσ, hV, hI⟩ := hP.exists_isBranch UpperHalfPlane.I
  obtain ⟨c, hc, -⟩ := exists_isUniformisedBy hP hσ hV hI
  exact ⟨c, hc⟩

variable {Q : QuantumModuli g N 0}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}
  {θ : ∀ h hh, Q.verlindeFibre k h hh ≃ₗ[ℂ] QuantumRep.SUn.vacua hN k (mirrorMarking h)}
  {l : M.points → Weight N k}

/-- **The values of a flat section over two points** joined by a path are the images of the values
of one flat section of the Verlinde bundle. -/
theorem exists_transported_value (hg : 2 ≤ g) (hM : Surface.IsOfType M.surface.carrier g 0 0)
    (hu : Q.IsProjectiveHitchinConnection k u) (hθ : CarriesHitchinToWZW Q hN k u hu θ)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c)
    {P₀ : ℂ → M.surface.carrier}
    (hP₀ : IsSmoothUniformisation M.surface (mirrorMarking (c 0)).range P₀)
    {C₀ : PointedCurve M 1} (hC₀ : IsUniformisedBy C₀ P₀) :
    ∃ (P₁ : ℂ → M.surface.carrier) (C₁ : PointedCurve M 1),
      IsSmoothUniformisation M.surface (mirrorMarking (c 1)).range P₁ ∧ IsUniformisedBy C₁ P₁ ∧
      SameMarking (mirrorMarking (c 0)) P₀ (mirrorMarking (c 1)) P₁ ∧
      ∀ Φ : flatSections hN l, Φ ≠ 0 →
        ∃ S, ∃ hS : Q.IsCovariantConstant k u hu.toIsHitchinOperator S,
          (∃ a : ℂ, a ≠ 0 ∧ formValue hN l C₀ Φ =
            a • vacuaForm hN k _ (θ (c 0) (hc.1 0) ⟨S (c 0), (hS.1 _ (hc.1 0)).1⟩)) ∧
          ∃ a : ℂ, a ≠ 0 ∧ formValue hN l C₁ Φ =
            a • vacuaForm hN k _ (θ (c 1) (hc.1 1) ⟨S (c 1), (hS.1 _ (hc.1 1)).1⟩) := by
  classical
  have hex : ∀ t, ∃ (P : ℂ → M.surface.carrier) (C : PointedCurve M 1),
      IsSmoothUniformisation M.surface (mirrorMarking (c t)).range P ∧ IsUniformisedBy C P ∧
        SameMarking (mirrorMarking (c 0)) P₀ (mirrorMarking (c t)) P ∧
        (t = 0 → P = P₀ ∧ C = C₀) := fun t => by
    by_cases ht : t = 0
    · subst ht
      exact ⟨P₀, C₀, hP₀, hC₀, .refl _ _, fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨P, hP, hPP⟩ := exists_sameMarking hg hc hP₀ t
      obtain ⟨C, hC⟩ := exists_pointedCurve hP
      exact ⟨P, C, hP, hC, hPP, fun h => absurd h ht⟩
  choose P C hP hC hPP h0 using hex
  obtain ⟨hP0, hC0⟩ := h0 0 rfl
  refine ⟨P 1, C 1, hP 1, hC 1, hPP 1, fun Φ hΦ => ?_⟩
  obtain ⟨_, ⟨S, s, hs, hS, rfl⟩, hb⟩ := (hθ c hc _).1
    (exists_isWZWHorizontal_formValue hg hM hc hP (fun t => hP0 ▸ hPP t) hC hΦ)
  have hsS : ∀ h hh, s h hh = ⟨S h, (hS.1 h hh).1⟩ := fun h hh => Subtype.ext (hs h hh)
  refine ⟨S, hS, ?_, ?_⟩
  · obtain ⟨b, hb0, hb⟩ := hb 0
    exact hC0 ▸ ⟨b, hb0, hb.trans
      (congrArg (fun x => b • vacuaForm hN k _ (θ (c 0) (hc.1 0) x)) (hsS _ _))⟩
  · obtain ⟨b, hb0, hb⟩ := hb 1
    exact ⟨b, hb0, hb.trans
      (congrArg (fun x => b • vacuaForm hN k _ (θ (c 1) (hc.1 1) x)) (hsS _ _))⟩

/-- **A diffeomorphism moves corresponding flat sections to corresponding ones.**  Let the value of
`Φ` at the pointed curve `C₀` over `h₀` be the image of the value at `h₀` of the flat section `S` of
the Verlinde bundle.  If `Φ'` has at the image of every pointed curve under `f` the value of `Φ`, up
to a scalar, then the value of `Φ'` at `C₀` is the image of the section `S` moved by the mapping
class `α` of `f`. -/
theorem exists_translate_eq_smul (hg : 2 ≤ g) (hM : Surface.IsOfType M.surface.carrier g 0 0)
    (hu : Q.IsProjectiveHitchinConnection k u) (hθ : CarriesHitchinToWZW Q hN k u hu θ)
    (hid : ∀ h hh, Q.IsThetaIdentification hN k h hh (θ h hh))
    (huniq : ∀ h hh e, Q.IsThetaIdentification hN k h hh e →
      ∃ a : ℂ, a ≠ 0 ∧ ∀ s, e s = a • θ h hh s)
    {h₀ : SurfaceGroupExtension g →* SL(2, ℝ)} (hh₀ : IsTeichmullerPoint h₀)
    (hpar : ∀ S S', Q.IsCovariantConstant k u hu.toIsHitchinOperator S →
      Q.IsCovariantConstant k u hu.toIsHitchinOperator S' → (∃ a : ℂ, S' h₀ = a • S h₀) →
        ∀ h, IsTeichmullerPoint h → ∃ a : ℂ, S' h = a • S h)
    {P₀ : ℂ → M.surface.carrier}
    (hP₀ : IsSmoothUniformisation M.surface (mirrorMarking h₀).range P₀)
    {C₀ : PointedCurve M 1} (hC₀ : IsUniformisedBy C₀ P₀)
    {α : SurfaceGroupExtension.centreAut g} (Ψ : Q.BundleLift fun m m' => m' = α • m)
    (f : MarkedSurface.Morphism.MarkedDiffeo M M) {F : ℍ → ℍ} (hF : Continuous F)
    (hPF : ∀ z, P₀ (F z) = f.1.symm (P₀ z))
    (hFα : ∀ y z, F (mirrorMarking h₀ ((α : MulAut (SurfaceGroupExtension g)) y) • z) =
      mirrorMarking h₀ y • F z)
    {Φ Φ' : flatSections hN l} (hΦ : Φ ≠ 0)
    (hΦΦ' : ∀ c c' : PointedCurve M 1, PointedCurve.IsImage f c c' →
      ∃ a : ℂ, a ≠ 0 ∧ Φ'.1 1 c' = a • Φ.1 1 c)
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrTotal Q → ℂ}
    (hS : Q.IsCovariantConstant k u hu.toIsHitchinOperator S)
    (hΨ : Q.IsCovariantConstant k u hu.toIsHitchinOperator (Q.translate α Ψ S)) {a : ℂ}
    (hSΦ : formValue hN l C₀ Φ = a • vacuaForm hN k _ (θ h₀ hh₀ ⟨S h₀, (hS.1 _ hh₀).1⟩)) :
    ∃ b : ℂ, vacuaForm hN k _ (θ h₀ hh₀ ⟨_, (hΨ.1 _ hh₀).1⟩) = b • formValue hN l C₀ Φ' := by
  have hh₁ := Marking.isTeichmullerPoint_comp hh₀ α
  obtain ⟨c, hc, rfl, hc1⟩ := exists_isSmoothMarkingCurve hg hh₀ hh₁
  have hα : projectiveHom (c 1) = (projectiveHom (c 0)).comp α.1.toMonoidHom := hc1
  obtain ⟨P₁, C₁, hP₁, hC₁, ⟨w, hw, hPw, hwy⟩, H⟩ :=
    exists_transported_value hg hM hu hθ hc hP₀ hC₀
  obtain ⟨S', hS', ⟨a₀, ha₀, e₀⟩, a₁, ha₁, e₁⟩ := H Φ hΦ
  -- the curve that `f` carries to `C₀`
  let fi : MarkedSurface.Morphism.MarkedDiffeo M M := ⟨f.1.symm, f.2.symm⟩
  have hC₂ : PointedCurve.IsImage f (C₀.image fi) C₀ := (C₀.isImage_image fi).symm
  obtain ⟨b₂, hb₂, e₂⟩ := hΦΦ' _ _ hC₂
  have key : Φ.1 1 C₁ = Φ.1 1 (C₀.image fi) :=
    flatSection_eq_of_lift hg hM ((hP₀.comp_diffeomorph f.1.symm fi.2.1).congr_marking hg (hc.1 1)
      hα) hP₁ (hw.comp hF) (fun z => (hPw _).trans (hPF z)) (by
        rintro _ ⟨y, rfl⟩ z
        refine (congrArg (w ∘ F) (mirrorMarking_smul_eq_smul hα y z)).trans ?_
        exact (congrArg w (hFα y z)).trans (hwy y _)) (hC₀.of_isImage hP₀ hC₂) hC₁ Φ
  have h3 : formValue hN l C₀ Φ' = b₂ • formValue hN l C₁ Φ := LinearMap.ext fun v => by
    rw [LinearMap.smul_apply, formValue_apply, formValue_apply, e₂, key, LinearMap.smul_apply]
  -- the values of `S` and `S'` over the second point
  have h1 : a₀ • (⟨S' (c 0), (hS'.1 _ hh₀).1⟩ : Q.verlindeFibre k (c 0) hh₀) =
      a • ⟨S (c 0), (hS.1 _ hh₀).1⟩ := (θ (c 0) hh₀).injective (injective_vacuaForm hN k _ (by
    rw [map_smul, map_smul, map_smul, map_smul, ← hSΦ, e₀]))
  obtain ⟨b, hb⟩ := hpar S S' hS hS' ⟨a₀⁻¹ * a, by
    rw [mul_smul, eq_inv_smul_iff₀ ha₀]
    exact congrArg Subtype.val h1⟩ _ (hc.1 1)
  have hb0 : b ≠ 0 := fun h0 => (hS'.1 _ (hc.1 1)).2 (by rw [hb, h0, zero_smul])
  obtain ⟨d, hd⟩ := hS.2.1 _ _ (hc.1 1) hh₁ ⟨hc.1 1, hh₁, 1, fun x => by
    rw [one_mul, inv_one, mul_one, hc1]⟩
  obtain ⟨a', ha', e'⟩ := exists_vacuaForm_translate_eq_smul Ψ hα (huniq _ hh₀) (hid _ (hc.1 1))
  have h2 := e' ((d * b⁻¹) • ⟨S' (c 1), (hS'.1 _ (hc.1 1)).1⟩) ⟨_, (hΨ.1 _ hh₀).1⟩ (by
    refine congrArg (· ∘ Ψ.restrict.symm) (hd.trans ?_)
    change d • S (c 1) = (d * b⁻¹) • S' (c 1)
    rw [hb, smul_smul, inv_mul_cancel_right₀ hb0])
  refine ⟨a'⁻¹ * (d * b⁻¹) * a₁⁻¹ * b₂⁻¹, ?_⟩
  rw [h3, e₁, smul_smul, smul_smul, inv_mul_cancel_right₀ hb₂, inv_mul_cancel_right₀ ha₁, mul_smul,
    eq_inv_smul_iff₀ ha', ← h2, map_smul, map_smul]

end LaszloTransport

end
