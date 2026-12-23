/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Sections
import Canon.Lemmas.FurtherProofs.BundleProducts.Pairs

/-!
# Sections of external products over a point of one factor

Let a stack be the product of two stacks. Over a point of one factor it is the other factor. So a
section of the external product of two line bundles gives sections on the first factor, one for each
point of the second with a generator there, and conversely.

## Main results

* `AlgebraicGeometry.IsProductStack.existsUnique_mem_sections`: sections over a point of a factor.
* `AlgebraicGeometry.IsProductStack.existsUnique_slice`, `existsUnique_slice_left`: sections of an
  external product over a point of the second and of the first factor.
-/

noncomputable section

universe u v w

open CategoryTheory Limits StatementNotions
open AlgebraicGeometry.Scheme.Modules hiding pullback

namespace AlgebraicGeometry

/-- The products with a generator on the left are all sections, each once. -/
theorem Scheme.Modules.bijective_tmul_of_isGenerator {X : Scheme.{u}} {M N : X.Modules}
    {v : Γ(M, ⊤)} (hv : IsGenerator M v) : Function.Bijective fun t : Γ(N, ⊤) => tmul v t := by
  obtain ⟨e, he⟩ := hv.exists_iso_unit
  let φ := tensorMap e.hom (𝟙 N) ≫ (tensorUnitIso N).hom
  have : IsIso (tensorMap e.hom (𝟙 N)) :=
    (tensorMapIso_hom e (Iso.refl N)).symm ▸ (tensorMapIso e (Iso.refl N)).isIso_hom
  have : IsIso (φ.app ⊤) := Scheme.Modules.Hom.isIso_iff_isIso_app.1
    (IsIso.comp_isIso' ‹_› inferInstance) ⊤
  refine (Function.Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso (φ.app ⊤)) _).1 ?_
  convert Function.bijective_id using 1
  funext t
  refine (congrArg ((tensorUnitHom N).app ⊤) ((ClassicalLanglands.CurveBridge.tensorMap_app_tmul
    e.hom (𝟙 N) v t).trans (congrArg (tmul · t) he))).trans ?_
  exact (tensorUnitHom_tmul _ _).trans (one_smul _ t)

/-- The products with a generator on the right are all sections, each once. -/
theorem Scheme.Modules.bijective_tmul_right_of_isGenerator {X : Scheme.{u}} {M N : X.Modules}
    {v : Γ(M, ⊤)} (hv : IsGenerator M v) : Function.Bijective fun t : Γ(N, ⊤) => tmul t v := by
  have : IsIso ((tensorSwap M N).hom.app ⊤) :=
    Scheme.Modules.Hom.isIso_iff_isIso_app.1 inferInstance ⊤
  convert (ConcreteCategory.bijective_of_isIso ((tensorSwap M N).hom.app ⊤)).comp
    (bijective_tmul_of_isGenerator hv (N := N)) using 1
  funext t
  exact (tensorSwapHom_tmul v t).symm

variable {B : Scheme.{u}} {Y Y₁ Y₂ : Type w} [Category.{v} Y] [Category.{v} Y₁] [Category.{v} Y₂]
  {p : Y ⥤ Over B} {p₁ : Y₁ ⥤ Over B} {p₂ : Y₂ ⥤ Over B} {F₁ : Y ⥤ Y₁} {F₂ : Y ⥤ Y₂}
  {h₁ : F₁ ⋙ p₁ = p} {h₂ : F₂ ⋙ p₂ = p}

/-- The pair of an object and a point is the object. -/
theorem IsPair.isIso [p₁.IsFiberedInGroupoids] {b : Y₁} {a : Y₂} {x : Y} {q₁ : F₁.obj x ⟶ b}
    {q₂ : F₂.obj x ⟶ a} (h : IsPair h₁ h₂ q₁ q₂) (ha : IsIso (p₂.obj a).hom) : IsIso q₁ := by
  have ht : IsTerminal (p₂.obj a) :=
    IsTerminal.ofIso Over.mkIdTerminal (Over.isoMk (asIso (p₂.obj a).hom)).symm
  have : IsIso (eqToHom (Functor.congr_obj h₁ x).symm ≫ p₁.map q₁) :=
    (BinaryFan.isLimit_iff_isIso_fst ht _).1 h.nonempty_isLimit
  have : IsIso (p₁.map q₁) := IsIso.of_isIso_comp_left (eqToHom (Functor.congr_obj h₁ x).symm) _
  exact Functor.IsStronglyCartesian.isIso_of_base_isIso p₁ (p₁.map q₁) q₁

section One

variable {L : StackModule p₁} (hL : L.IsLineBundle)

include hL

/-- Inverse images along an isomorphism are bijective. -/
theorem StackModule.bijective_alongSection {z : Y} {b : Y₁} (q : F₁.obj z ⟶ b) [IsIso q] :
    Function.Bijective (L.alongSection h₁ q) := by
  subst h₁
  refine Function.bijective_iff_has_inverse.2 ⟨restrictSection L (inv q), fun s => ?_, fun s => ?_⟩
  · exact (restrictSection_comp (inv q) hL q s).symm.trans (by
      rw [IsIso.inv_hom_id, restrictSection_id hL])
  · refine (restrictSection_comp q hL (inv q) s).symm.trans ?_
    rw [IsIso.hom_inv_id]
    exact restrictSection_id hL s

/-- The inverse image of a global section along a map of objects is that of its value. -/
theorem StackModule.alongSection_apply_eq {σ : ∀ y, Γ(L.obj y, ⊤)} (hσ : σ ∈ L.sections) {z : Y}
    {a : Y₁} (f : F₁.obj z ⟶ a) :
    L.alongSection h₁ (𝟙 _) (σ (F₁.obj z)) = L.alongSection h₁ f (σ a) := by
  rw [← mem_sections_iff.1 hσ f, ← alongSection_comp h₁ hL, Category.id_comp]

/-- **Sections over a point of a factor.** Let the sections of a module on the product be matched
with those of the inverse image of a line bundle on the first factor, at the objects with a map to a
point of the second. Then each global section comes from one of the line bundle. -/
theorem IsProductStack.existsUnique_mem_sections (h : IsProductStack h₁ h₂)
    [p₁.IsFiberedInGroupoids] {a : Y₂} (ha : IsIso (p₂.obj a).hom) {T : StackModule p}
    {σ : ∀ y, Γ(T.obj y, ⊤)} (hσ : σ ∈ T.sections)
    (β : ∀ {y}, (F₂.obj y ⟶ a) → Γ((L.pullbackAlong F₁ h₁).obj y, ⊤) → Γ(T.obj y, ⊤))
    (hβ : ∀ {y} (f : F₂.obj y ⟶ a), Function.Bijective (β f))
    (hβ' : ∀ {y' y : Y} (m : y' ⟶ y) (f : F₂.obj y ⟶ a) s, restrictSection T m (β f s) =
      β (F₂.map m ≫ f) (restrictSection (L.pullbackAlong F₁ h₁) m s)) :
    ∃! τ : ∀ y, Γ(L.obj y, ⊤), τ ∈ L.sections ∧ ∀ (y : Y) (f : F₂.obj y ⟶ a),
      σ y = β f (L.alongSection h₁ (𝟙 _) (τ (F₁.obj y))) := by
  choose x q₁ q₂ hx using fun b => h b a
  have hq (b : Y₁) : Function.Bijective fun s => β (q₂ b) (L.alongSection h₁ (q₁ b) s) :=
    have := (hx b).isIso ha
    (hβ _).comp (StackModule.bijective_alongSection hL (q₁ b))
  choose τ hτ using fun b => (hq b).2 (σ (x b))
  have key {y : Y} {b : Y₁} (g : F₁.obj y ⟶ b) (f : F₂.obj y ⟶ a) :
      β f (L.alongSection h₁ g (τ b)) = σ y := by
    obtain ⟨m, ⟨rfl, rfl⟩, -⟩ := (hx b).existsUnique_hom g f
    rw [← StackModule.mem_sections_iff.1 hσ m, ← hτ, hβ',
      StackModule.restrictSection_alongSection h₁ hL]
  refine ⟨τ, ⟨StackModule.mem_sections_iff.2 fun {b' b} k => (hq b').1 ?_,
    fun y f => (key _ f).symm⟩, fun τ' ⟨h', h''⟩ => funext fun b => (hq b).1 ?_⟩
  · dsimp only
    rw [← StackModule.alongSection_comp h₁ hL, key, key]
  · dsimp only
    rw [key, h'' _ (q₂ b), StackModule.alongSection_apply_eq hL h' (q₁ b)]

end One

variable (h : IsProductStack h₁ h₂) {L₁ : StackModule p₁} {L₂ : StackModule p₂}
  (hL₁ : L₁.IsLineBundle) (hL₂ : L₂.IsLineBundle)
  {σ : ∀ y, Γ(((L₁.pullbackAlong F₁ h₁).tensor (L₂.pullbackAlong F₂ h₂)).obj y, ⊤)}
  (hσ : σ ∈ ((L₁.pullbackAlong F₁ h₁).tensor (L₂.pullbackAlong F₂ h₂)).sections)

include h hL₁ hL₂ hσ

/-- **Slices**: over a point of the second factor with a generator there, a section of an external
product is the product of that generator with one section on the first factor. -/
theorem IsProductStack.existsUnique_slice [p₁.IsFiberedInGroupoids] {a : Y₂}
    (ha : IsIso (p₂.obj a).hom) {u : Γ(L₂.obj a, ⊤)} (hu : IsGenerator (L₂.obj a) u) :
    ∃! τ : ∀ y, Γ(L₁.obj y, ⊤), τ ∈ L₁.sections ∧ ∀ (y : Y) (f : F₂.obj y ⟶ a),
      σ y = tmul (L₁.alongSection h₁ (𝟙 _) (τ (F₁.obj y))) (L₂.alongSection h₂ f u) :=
  h.existsUnique_mem_sections hL₁ ha hσ (fun f s => tmul s (L₂.alongSection h₂ f u))
    (fun f => bijective_tmul_right_of_isGenerator
      (StackModule.isGenerator_alongSection h₂ hL₂ f hu))
    fun m f s => by rw [restrictSection_tmul, StackModule.restrictSection_alongSection h₂ hL₂]

/-- The same over a point of the first factor. -/
theorem IsProductStack.existsUnique_slice_left [p₂.IsFiberedInGroupoids] {b : Y₁}
    (hb : IsIso (p₁.obj b).hom) {v : Γ(L₁.obj b, ⊤)} (hv : IsGenerator (L₁.obj b) v) :
    ∃! τ : ∀ y, Γ(L₂.obj y, ⊤), τ ∈ L₂.sections ∧ ∀ (y : Y) (g : F₁.obj y ⟶ b),
      σ y = tmul (L₁.alongSection h₁ g v) (L₂.alongSection h₂ (𝟙 _) (τ (F₂.obj y))) :=
  h.symm.existsUnique_mem_sections hL₂ hb hσ (fun f s => tmul (L₁.alongSection h₁ f v) s)
    (fun f => bijective_tmul_of_isGenerator (StackModule.isGenerator_alongSection h₁ hL₁ f hv))
    fun m f s => by rw [restrictSection_tmul, StackModule.restrictSection_alongSection h₁ hL₁]

end AlgebraicGeometry

end
