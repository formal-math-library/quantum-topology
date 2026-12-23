/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.ObjectFunctions
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Pieces
import Canon.Lemmas.FurtherProofs.BasicBundle.GluedFamily
import Canon.Lemmas.FurtherProofs.BasicBundle.WordValueUnit

/-!
# Functions on an atlas as functions of words

Let `a` be an atlas of the stack of bundles whose values of words change by a frame cocycle. A
function on `a` that changes by a power of the cocycle gives a function of the words over smooth
algebras. If this is the value of a vacuum, then the function on the atlas is.

## Main definitions

* `HopfAlgebra.CellDatum.wordBundle`: the bundle glued by a word.

## Main results

* `HopfAlgebra.CellDatum.exists_wordFunction`: **functions on an atlas as functions of words.**
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)
open scoped nonZeroDivisors

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum ℂ H ι X Y}
  {Z : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve Z.hom] {C : TwoChartCover Z.hom}
  {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm}

/-- The values at the word of a bundle are values of words. -/
theorem WordBundle.isWordValue (W : D.WordBundle C) (E : C.toTwoChartCurve.Disc) :
    IsWordValue E W.M.obj fun (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ) χ => W.function E N χ :=
  fun s => ⟨W, 𝟙 _, inferInstanceAs (IsOpenImmersion (𝟙 W.M.obj.base.left)), ⟨s, rfl⟩, fun _ _ _ =>
    ConcreteCategory.congr_hom (Scheme.Hom.id_appTop (X := W.M.obj.base.left)) _⟩

variable (D C) in
/-- Every word glues a bundle. -/
theorem exists_wordBundle (R : Type) [CommRing R] [Algebra ℂ R]
    (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)) :
    ∃ (T : TwoChartTorsor H C.toTwoChartCurve R) (_ : Model T), T.IsGluedBy (D.word w) :=
  let ⟨T, hT⟩ := TwoChartTorsor.exists_isGluedBy (D.word w)
  ⟨T, (nonempty_model T).some, hT⟩

variable (D C) in
/-- The bundle glued by a word. -/
def wordBundle (R : Type) [CommRing R] [Algebra ℂ R]
    (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)) : D.WordBundle C where
  R := R
  w := w
  T := (exists_wordBundle D C R w).choose
  isGluedBy := (exists_wordBundle D C R w).choose_spec.choose_spec
  M := (exists_wordBundle D C R w).choose_spec.choose

/-- Words that glue isomorphic bundles after a change of parameters give a map of bundles. -/
theorem WordBundle.exists_hom (W W' : D.WordBundle C) {f : W.R →ₐ[ℂ] W'.R}
    (h : C.toTwoChartCurve.GluesSame
      (pointsMap ℂ H (Algebra.TensorProduct.map f (AlgHom.id ℂ C.toTwoChartCurve.A)) (D.word W.w))
      (D.word W'.w)) :
    ∃ g : W'.M.obj ⟶ W.M.obj,
      ∀ r : W.R, g.base.left.appTop (W.M.function r) = W'.M.function (f r) :=
  let ⟨q⟩ := (W.isGluedBy.nonempty_hom_iff W'.isGluedBy).2 h
  ⟨W.M.map W'.M q, W.M.appTop_function W'.M q⟩

/-- A parameter as a function is regular if and only if it is no zero divisor. -/
theorem WordBundle.isRegularFunction_iff (W : D.WordBundle C) {r : W.R} :
    Scheme.IsRegularFunction (X := W.M.obj.base.left) (W.M.function r) ↔ r ∈ W.R⁰ := by
  have hbij : Function.Bijective W.M.function :=
    ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of W.R)).inv
  have : IsAffine W.M.obj.base.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of W.R)))
  refine ⟨fun h => mem_nonZeroDivisors_of_injective hbij.1 h.mem_nonZeroDivisors, fun h =>
    Scheme.isRegularFunction_of_isAffine ?_⟩
  refine mem_nonZeroDivisors_of_injective (f := (RingEquiv.ofBijective _ hbij).symm)
    (RingEquiv.injective _) ?_
  exact ((RingEquiv.ofBijective _ hbij).symm_apply_apply r).symm ▸ h

section

variable {E : C.toTwoChartCurve.Disc} {a : Bun Z ((Spec (.of H)).asOver (Spec (.of ℂ)))}
  {v : ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), Module.Dual ℂ N.V → Γ(a.base.left, ⊤)}
  (hfac : ∀ w w' : List (ι × ℂ ⊗[ℂ] C.toTwoChartCurve.A),
    C.toTwoChartCurve.GluesSame (D.word w) (D.word w') →
    ∃ c : ℂˣ, ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), ∀ χ ∈ N.vacua E,
      N.value E χ w = c ^ ℓ * N.value E χ w')
  (ha : Functor.IsSchematicAt Bun.toBase (@Smooth ⊓ @Surjective) a) (hv : IsWordValue E a v)
  (N₁ : D.VacuumModule hκ hκs 1) {φ : Module.Dual ℂ N₁.V} (hφ : φ ∈ N₁.vacua E)
  {m : ℕ} (hm : m ≠ 0) (N : D.VacuumModule hκ hκs m) {ψ : Module.Dual ℂ N.V} (hψ : N.IsTheta E ψ)
  {c : FrameCocycle (Bun.toBase : Bun Z _ ⥤ _) a}
  (hc : ∀ (z) (g g' : z ⟶ a) (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), ∀ χ ∈ N.vacua E,
    g.base.left.appTop (v ℓ N χ) =
      (show Γ(z.base.left, ⊤) from (c.unit g g').val) ^ ℓ * g'.base.left.appTop (v ℓ N χ))
  {ℓ : ℕ} {F : Γ(a.base.left, ⊤)} (hF : F ∈ (c ^ ℓ).functions)

include hfac hv hφ hm hψ hc hF

open FrameCocycle in
/-- A function on the atlas has a corresponding function on the base of a bundle glued by a word. -/
theorem WordBundle.exists_isFunctionAt (W : D.WordBundle C) [Algebra.Smooth ℂ W.R]
    (hWφ : N₁.value E φ W.w ∈ W.R⁰) (hWψ : N.value E ψ W.w ∈ W.R⁰) :
    ∃ r : W.R, IsFunctionAt (y := W.M.obj) ha (v 1 N₁ φ) F ℓ (W.function E N₁ φ)
      (W.M.function r) := by
  have hW : Smooth W.M.obj.base.hom := (HasRingHomProperty.Spec_iff (P := @Smooth.{0})
    (φ := CommRingCat.ofHom (algebraMap ℂ W.R))).2 (RingHom.smooth_algebraMap.2 inferInstance)
  have hproj : Smooth (proj ha W.M.obj).base.left := smooth_proj ha W.M.obj
  have hsm : Smooth (cover ha W.M.obj).base.hom := by
    rw [← Over.w (proj ha W.M.obj).base]
    infer_instance
  have hregφ : Scheme.IsRegularFunction (W.function E N₁ φ) := W.isRegularFunction_iff.2 hWφ
  have hregψ : Scheme.IsRegularFunction (W.function E N ψ) := W.isRegularFunction_iff.2 hWψ
  obtain ⟨b, hb⟩ := IsWordValue.exists_unit hfac (hv.appTop (frame ha W.M.obj))
    ((W.isWordValue E).appTop (proj ha W.M.obj)) N₁ hφ (hregφ.appTop _) hm N hψ (hregψ.appTop _)
  have hφc : v 1 N₁ φ ∈ c.functions := fun {z} g g' => by
    have h1 := hc z g g' 1 N₁ φ hφ
    rw [pow_one] at h1
    exact h1
  obtain ⟨F', hF'⟩ := FrameCocycle.exists_isFunctionAt (ha := ha) hφc hF (y := W.M.obj) hregφ
    (b := b⁻¹) (by
      have h1 := hb 1 N₁ φ hφ
      rw [pow_one] at h1
      refine (Units.eq_inv_mul_iff_mul_eq b).2 h1.symm)
  obtain ⟨r, rfl⟩ : ∃ r, W.M.function r = F' :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of W.R)).inv).2 F'
  exact ⟨r, hF'⟩

include ha in
/-- **Functions on an atlas as functions of words.** A function `F` on the atlas that changes by the
power `ℓ` of the cocycle gives a function `G` of the words over smooth algebras that changes like
the power `ℓ` of `φ`, and if `G` is the value of a vacuum, then `F` is. -/
theorem exists_wordFunction [Smooth a.base.hom] (hφ₀ : Scheme.IsRegularFunction (v 1 N₁ φ))
    (hψ₀ : Scheme.IsRegularFunction (v m N ψ)) (N' : D.VacuumModule hκ hκs ℓ) :
    ∃ G : ∀ (R : Type) [CommRing R] [Algebra ℂ R], List (ι × R ⊗[ℂ] C.toTwoChartCurve.A) → R,
      (∀ (R R' S : Type) [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R'] [CommRing S]
        [Algebra ℂ S] [Algebra.Smooth ℂ R] [Algebra.Smooth ℂ R'] (f : R →ₐ[ℂ] S) (f' : R' →ₐ[ℂ] S)
        (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)) (w' : List (ι × R' ⊗[ℂ] C.toTwoChartCurve.A)),
        N₁.value E φ w ∈ R⁰ → N.value E ψ w ∈ R⁰ → N₁.value E φ w' ∈ R'⁰ →
        N.value E ψ w' ∈ R'⁰ →
        C.toTwoChartCurve.GluesSame
          (pointsMap ℂ H (Algebra.TensorProduct.map f (AlgHom.id ℂ _)) (D.word w))
          (pointsMap ℂ H (Algebra.TensorProduct.map f' (AlgHom.id ℂ _)) (D.word w')) →
        f (G R w) * f' (N₁.value E φ w') ^ ℓ = f' (G R' w') * f (N₁.value E φ w) ^ ℓ) ∧
      ∀ χ : Module.Dual ℂ N'.V, (∀ (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R]
        (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)), N₁.value E φ w ∈ R⁰ → N.value E ψ w ∈ R⁰ →
        G R w = N'.value E χ w) → F = v ℓ N' χ := by
  classical
  let P (R : Type) [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A))
    (r : R) : Prop := FrameCocycle.IsFunctionAt (y := (wordBundle D C R w).M.obj) ha (v 1 N₁ φ) F ℓ
      ((wordBundle D C R w).function E N₁ φ) ((wordBundle D C R w).M.function r)
  let G (R : Type) [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)) : R :=
    if h : ∃ r, P R w r then h.choose else 0
  have hG (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R]
      (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)) (h1 : N₁.value E φ w ∈ R⁰)
      (h2 : N.value E ψ w ∈ R⁰) : P R w (G R w) := by
    have : Algebra.Smooth ℂ (wordBundle D C R w).R := ‹Algebra.Smooth ℂ R›
    have h : ∃ r, P R w r := WordBundle.exists_isFunctionAt hfac ha hv N₁ hφ hm N hψ hc hF
      (wordBundle D C R w) h1 h2
    exact (congrArg (P R w) (dif_pos h : G R w = h.choose)).mpr h.choose_spec
  refine ⟨fun R _ _ => G R, fun R R' S _ _ _ _ _ _ _ _ f f' w w' h1 h2 h3 h4 hglue => ?_,
    fun χ hGχ => Scheme.eq_of_appTop_eq fun s => ?_⟩
  · let W'' := wordBundle D C S
      (w'.map (Prod.map id (Algebra.TensorProduct.map f' (AlgHom.id ℂ C.toTwoChartCurve.A))))
    have hW'' : pointsMap ℂ H (Algebra.TensorProduct.map f' (AlgHom.id ℂ C.toTwoChartCurve.A))
        (D.word w') = D.word W''.w := D.map_word _ w'
    obtain ⟨g₁, hg₁⟩ := (wordBundle D C R w).exists_hom W'' (f := f) (hW'' ▸ hglue)
    obtain ⟨g₂, hg₂⟩ := (wordBundle D C R' w').exists_hom W'' (f := f')
      ⟨1, 1, by rw [map_one, map_one, one_mul, mul_one]; exact hW''⟩
    have h5 := (hG R w h1 h2).mul_pow_eq (hG R' w' h3 h4) g₁ g₂
    refine (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of S)).inv).1 ?_
    rw [map_mul, map_mul, map_pow, map_pow]
    let q (s t : Γ(Spec (CommRingCat.of S), ⊤)) : Γ(Spec (CommRingCat.of S), ⊤) := s * t ^ ℓ
    exact (congrArg₂ q (hg₁ _) (hg₂ _)).symm.trans (h5.trans (congrArg₂ q (hg₂ _) (hg₁ _)))
  · obtain ⟨W, u, hu, hs, hWu⟩ := hv s
    refine ⟨_, u.base.left, hu, hs, ?_⟩
    have hsm : Algebra.Smooth ℂ W.R := Model.smooth u
    have hWφ : N₁.value E φ W.w ∈ W.R⁰ := W.isRegularFunction_iff.1
      ((hWu 1 N₁ φ ▸ hφ₀.appTop _ : Scheme.IsRegularFunction (W.function E N₁ φ)))
    have hWψ : N.value E ψ W.w ∈ W.R⁰ := W.isRegularFunction_iff.1
      ((hWu m N ψ ▸ hψ₀.appTop _ : Scheme.IsRegularFunction (W.function E N ψ)))
    obtain ⟨g, hg⟩ := (wordBundle D C W.R W.w).exists_hom W (f := AlgHom.id ℂ W.R)
      ⟨1, 1, by
        rw [map_one, map_one, one_mul, mul_one]
        exact paramMap_id _⟩
    have hφc : v 1 N₁ φ ∈ c.functions := fun {z} g g' => by
      have h1 := hc z g g' 1 N₁ φ hφ
      rw [pow_one] at h1
      exact h1
    have h1 := (hG W.R W.w hWφ hWψ).mul_pow_eq
      (FrameCocycle.isFunctionAt_self (ha := ha) hφc hF) g u
    have h2 : g.base.left.appTop ((wordBundle D C W.R W.w).function E N₁ φ) =
        u.base.left.appTop (v 1 N₁ φ) := (hg _).trans (hWu 1 N₁ φ).symm
    have h3 : g.base.left.appTop ((wordBundle D C W.R W.w).M.function (G W.R W.w)) =
        u.base.left.appTop F :=
      (mul_cancel_right_mem_nonZeroDivisors
        (pow_mem (hφ₀.appTop u.base.left).mem_nonZeroDivisors ℓ)).1
        (h1.trans (congrArg (u.base.left.appTop F * · ^ ℓ) h2))
    rw [← h3, hWu]
    exact (hg _).trans (congrArg _ (hGχ W.R W.w hWφ hWψ))

end

end HopfAlgebra.CellDatum
