/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Pieces
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Powers
import Canon.Lemmas.FurtherProofs.BasicBundle.WordValueUnit

/-!
# The sections of the powers of the basic line bundle are the vacua

On an atlas of words every vacuum of level `ℓ` has a value, a function on the atlas. Let a cocycle
of units be given by whose `ℓ`-th powers these values change. If every function which changes so is
the value of a vacuum, then the vacua are the sections of the `ℓ`-th power of its line bundle.

## Main results

* `HopfAlgebra.CellDatum.exists_sections_addEquiv`: the bijection.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum ℂ H ι X Y}
  {Z : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve Z.hom] {C : TwoChartCover Z.hom}
  {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm}

/-- The value at a word is additive in the linear form. -/
theorem WordBundle.function_add (W : D.WordBundle C) (E : C.toTwoChartCurve.Disc) {ℓ : ℕ}
    (N : D.VacuumModule hκ hκs ℓ) (χ χ' : Module.Dual ℂ N.V) :
    W.function E N (χ + χ') = W.function E N χ + W.function E N χ' := by
  have h : LieAlgebra.AffineLaurent.evalForm W.R (χ + χ') =
      LieAlgebra.AffineLaurent.evalForm W.R χ + LieAlgebra.AffineLaurent.evalForm W.R χ' := by
    ext v
    simp [LieAlgebra.AffineLaurent.evalForm]
  exact (congrArg W.M.function (LinearMap.congr_fun h _)).trans (map_add W.M.function _ _)

/-- The value at a word is linear in the linear form. -/
theorem WordBundle.function_smul (W : D.WordBundle C) (E : C.toTwoChartCurve.Disc) {ℓ : ℕ}
    (N : D.VacuumModule hκ hκs ℓ) (r : ℂ) (χ : Module.Dual ℂ N.V) :
    W.function E N (r • χ) = W.M.obj.base.hom.appTop
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom r) * W.function E N χ := by
  have h : LieAlgebra.AffineLaurent.evalForm W.R (r • χ) =
      algebraMap ℂ W.R r • LieAlgebra.AffineLaurent.evalForm W.R χ := by
    ext v
    simp [LieAlgebra.AffineLaurent.evalForm, Algebra.smul_def]
  refine (congrArg W.M.function (LinearMap.congr_fun h _)).trans ((map_mul W.M.function _ _).trans
    (congrArg (· * W.function E N χ) ?_))
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap ℂ W.R))) r

/-- **The sections of the powers of the line bundle of the cocycle are the vacua.** -/
theorem exists_sections_addEquiv {E : C.toTwoChartCurve.Disc}
    {a : Bun Z ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of ℂ)))} {I : Type}
    {W : I → D.WordBundle C} {m : ∀ i, (W i).M.obj ⟶ a}
    {v : ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), Module.Dual ℂ N.V → Γ(a.base.left, ⊤)}
    (ha : Functor.IsSchematicAt Bun.toBase (@Smooth ⊓ @Surjective) a) [Nonempty a.base.left]
    (hm : Functor.IsDisjointCover fun i => (m i).base.left)
    {c : FrameCocycle (Bun.toBase : Bun Z _ ⥤ _) a} {ℓ : ℕ} (N : D.VacuumModule hκ hκs ℓ)
    (hvW : ∀ i χ, (m i).base.left.appTop (v ℓ N χ) = (W i).function E N χ)
    (hreg : ∀ χ ∈ N.vacua E, χ ≠ 0 → Scheme.IsRegularFunction (v ℓ N χ))
    (hc : ∀ (z) (g g' : z ⟶ a), ∀ χ ∈ N.vacua E, g.base.left.appTop (v ℓ N χ) =
      (show Γ(z.base.left, ⊤) from (c.unit g g').val) ^ ℓ * g'.base.left.appTop (v ℓ N χ))
    (hS : ∀ F ∈ (c ^ ℓ).functions, ∃ χ ∈ N.vacua E, F = v ℓ N χ) :
    ∃ e : ((c.line ha).tensorPow ℓ).sections ≃+ N.vacua E,
      (∀ (r : ℂ) s, e ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom r • s) = r • e s) ∧
      ∀ {z} (g : z ⟶ a) s, s.1 z = 0 ↔ g.base.left.appTop (v ℓ N (e s)) = 0 := by
  have key {F G : Γ(a.base.left, ⊤)}
      (h : ∀ i, (m i).base.left.appTop F = (m i).base.left.appTop G) : F = G :=
    Scheme.eq_of_appTop_eq fun x =>
      let ⟨i, t, ht⟩ := hm.exists_mem x
      ⟨_, (m i).base.left, hm.isOpenImmersion i, ⟨t, ht⟩, h i⟩
  have hadd (χ χ' : Module.Dual ℂ N.V) : v ℓ N (χ + χ') = v ℓ N χ + v ℓ N χ' :=
    key fun i => by rw [map_add, hvW, hvW, hvW, WordBundle.function_add]
  have hsmul (r : ℂ) (χ : Module.Dual ℂ N.V) : v ℓ N (r • χ) = a.base.hom.appTop
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom r) * v ℓ N χ := key fun i => by
    rw [map_mul, hvW, hvW, WordBundle.function_smul, ← Over.w (m i).base]
    rfl
  let f : N.vacua E →+ (c ^ ℓ).functions := AddMonoidHom.mk'
    (fun χ => ⟨v ℓ N χ, (c.mem_functions_pow_iff).2 fun g g' => hc _ g g' χ χ.2⟩)
    fun χ χ' => Subtype.ext (hadd χ χ')
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun χ hχ => ?_, fun F => ?_⟩
    · by_contra h0
      have h1 := hreg χ χ.2 fun h => h0 (Subtype.ext h)
      have h2 : v ℓ N χ = 0 := congrArg Subtype.val hχ
      obtain ⟨x⟩ := ‹Nonempty a.base.left›
      have h3 := h1 x
      rw [h2, map_zero] at h3
      exact zero_notMem_nonZeroDivisors h3
    · obtain ⟨χ, hχ, h⟩ := hS F F.2
      exact ⟨⟨χ, hχ⟩, Subtype.ext h.symm⟩
  let g := AddEquiv.ofBijective f hf
  have h (s : ((c.line ha).tensorPow ℓ).sections) :
      (c.sectionsEquiv ha ℓ s).1 = v ℓ N (g.symm (c.sectionsEquiv ha ℓ s)).1 :=
    congrArg Subtype.val (g.apply_symm_apply (c.sectionsEquiv ha ℓ s)).symm
  refine ⟨(c.sectionsEquiv ha ℓ).trans g.symm, fun r s => ?_, fun b s => ?_⟩
  · exact (AddEquiv.symm_apply_eq g).2 (Subtype.ext ((c.sectionsEquiv_smul ha ℓ _ s).trans
      ((congrArg (a.base.hom.appTop _ * ·) (h s)).trans (hsmul r _).symm)))
  · exact (c.apply_eq_zero_iff ha ℓ b s).trans (by rw [h s]; rfl)

end HopfAlgebra.CellDatum
