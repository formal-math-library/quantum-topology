/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BundleProducts.Points
import Canon.Lemmas.FurtherProofs.BundleProducts.Slices
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Sections of external products

On a product of two stacks over an algebraically closed field, the sections of the external product
of two line bundles are the sums of products of sections, if those of the factors form spaces of
finite dimension. So the dimensions multiply.

## Main definitions

* `AlgebraicGeometry.StackModule.sectionsMul`: the products of global sections on two factors.

## Main results

* `AlgebraicGeometry.StackModule.exists_basis_of_points`: the values at finitely many points are the
  coordinates of the global sections for a basis.
* `AlgebraicGeometry.IsProductStack.finrank_sections`: **sections of an external product.**
-/

noncomputable section

universe u v v' w w'

open CategoryTheory Limits StatementNotions Module
open AlgebraicGeometry.Scheme.Modules hiding pullback map_smul

/-! ### Linear algebra -/

namespace Module

/-- Functionals that separate the vectors of a finite-dimensional space contain the coordinates for
a basis. -/
theorem exists_basis_repr_eq {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (e : ι → V →ₗ[K] K) (he : ∀ v, (∀ i, e i v = 0) → v = 0) :
    ∃ (j : Fin (finrank K V) → ι) (b : Basis (Fin (finrank K V)) K V),
      ∀ v a, b.repr v a = e (j a) v := by
  have hs : Submodule.span K (Set.range e) = ⊤ := by
    have h0 : (Submodule.span K (Set.range e)).dualCoannihilator = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun v hv => he v fun i =>
        (Submodule.mem_dualCoannihilator v).1 hv _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span K (Set.range e)), h0,
      Submodule.dualAnnihilator_bot]
  let B := Basis.ofSpan hs.ge
  have := FiniteDimensional.fintypeBasisIndex B
  let B' := B.reindex (Fintype.equivFinOfCardEq
    ((finrank_eq_card_basis B).symm.trans Subspace.dual_finrank_eq))
  choose j hj using fun a =>
    Basis.ofSpan_subset hs.ge ((B.range_reindex _).subset ⟨a, rfl⟩ : B' a ∈ _)
  refine ⟨j, B'.dualBasis.map (evalEquiv K V).symm, fun v a => ?_⟩
  rw [hj]
  simp

variable {R V W U : Type*} [CommRing R] (hR : IsField R) [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U] [Module.Finite R V]

include hR

/-- The same over a ring that is a field. -/
theorem exists_basis_repr_eq_of_isField {ι : Type*} (e : ι → V →ₗ[R] R)
    (he : ∀ v, (∀ i, e i v = 0) → v = 0) : ∃ (j : Fin (finrank R V) → ι)
      (b : Basis (Fin (finrank R V)) R V), ∀ v a, b.repr v a = e (j a) v := by
  let _ : Field R := hR.toField
  exact exists_basis_repr_eq e he

/-- The dimension of a space that is a power of another one. -/
theorem finite_and_finrank_eq_mul {n : ℕ} (b : Basis (Fin n) R U) {Φ : (Fin n → V) →ₗ[R] W}
    (h : Function.Bijective Φ) :
    Module.Finite R W ∧ finrank R W = finrank R V * finrank R U := by
  let _ : Field R := hR.toField
  let E := LinearEquiv.ofBijective Φ h
  refine ⟨.equiv E, ?_⟩
  rw [← E.finrank_eq, finrank_pi_fintype, finrank_eq_card_basis b]
  simp [mul_comm]

end Module

namespace AlgebraicGeometry

/-! ### Linear maps of sections -/

namespace StackModule

section Linear

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {p : Y ⥤ Over B} (L L' : StackModule p)
  {Z : Type w'} [Category.{v'} Z] {q : Z ⥤ Over B} {F : Z ⥤ Y} (h : F ⋙ p = q)

/-- The inverse image of a section is linear over the functions on the base of the stack. -/
def alongSectionLinear {z : Z} {a : Y} (f : F.obj z ⟶ a) :
    Γ(L.obj a, ⊤) →ₗ[Γ(B, ⊤)] Γ((L.pullbackAlong F h).obj z, ⊤) where
  toFun := L.alongSection h f
  map_add' s t := by
    subst h
    exact map_add (((L.map f).app ⊤).hom.comp
      (pullbackSectionHom (p.map f).left _ (V := ⊤) le_rfl)) s t
  map_smul' r s := by
    subst h
    refine (restrictSection_smul f ((p.obj a).hom.appTop r) s).trans
      (congrArg (· • restrictSection L f s) ?_)
    exact (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop _ _) r).symm.trans
      (congrArg (fun g : (p.obj (F.obj z)).left ⟶ B => g.appTop r) (Over.w (p.map f)))

/-- The product of sections is bilinear over the functions on the base of the stack. -/
def tmulLinear (y : Y) :
    Γ(L.obj y, ⊤) →ₗ[Γ(B, ⊤)] Γ(L'.obj y, ⊤) →ₗ[Γ(B, ⊤)] Γ((L.tensor L').obj y, ⊤) :=
  LinearMap.mk₂ _ (fun s t => tmul s t) add_tmul_left
    (fun r => smul_tmul_left ((p.obj y).hom.appTop r)) tmul_add_right
    fun r => tmul_smul_right ((p.obj y).hom.appTop r)

end Linear

/-! ### Coordinates at points -/

section Coordinates

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {p : Y ⥤ Over B} {L : StackModule p}

/-- The multiples of a generator at a point are all sections there, each once. -/
theorem bijective_smul_of_isGenerator {a : Y} (ha : IsIso (p.obj a).hom) {u : Γ(L.obj a, ⊤)}
    (hu : IsGenerator (L.obj a) u) :
    Function.Bijective (LinearMap.toSpanSingleton Γ(B, ⊤) Γ(L.obj a, ⊤) u) := by
  have : IsIso (p.obj a).hom.appTop := inferInstanceAs (IsIso (Scheme.Γ.map (p.obj a).hom.op))
  have : Function.Bijective (p.obj a).hom.appTop := ConcreteCategory.bijective_of_isIso _
  convert (hu ⊤ le_rfl).comp this using 1
  funext r
  exact (congrArg ((p.obj a).hom.appTop r • ·) (res_self u)).symm

variable [Subsingleton B] [Nonempty B] (hL : L.IsLineBundle)

include hL

/-- A line bundle has a generator at each point. -/
theorem exists_isGenerator_of_isIso {a : Y} (ha : IsIso (p.obj a).hom) :
    ∃ u : Γ(L.obj a, ⊤), IsGenerator (L.obj a) u := by
  let e := (asIso (p.obj a).hom).schemeIsoToHomeo
  have : Subsingleton (p.obj a).left := e.toEquiv.subsingleton
  obtain ⟨U, hx, g, hg⟩ := (StatementNotions.isInvertible_of_rank_one
    (hL.isLocallyFree a)).exists_isGenerator (e.symm (Classical.arbitrary B))
  obtain rfl : U = ⊤ := top_le_iff.1 fun y _ => Subsingleton.elim (e.symm _) y ▸ hx
  exact ⟨g, hg⟩

/-- **The values at finitely many points are the coordinates of the global sections for a basis**,
if the points detect the sections. -/
theorem exists_basis_of_points (hB : IsField Γ(B, ⊤)) [Module.Finite Γ(B, ⊤) L.sections]
    (h0 : ∀ σ ∈ L.sections, (∀ a, IsIso (p.obj a).hom → σ a = 0) → σ = 0) :
    ∃ (n : ℕ) (a : Fin n → Y) (u : ∀ j, Γ(L.obj (a j), ⊤)) (b : Basis (Fin n) Γ(B, ⊤) L.sections),
      (∀ j, IsIso (p.obj (a j)).hom) ∧ (∀ j, IsGenerator (L.obj (a j)) (u j)) ∧
        ∀ (σ : L.sections) j, σ.1 (a j) = b.repr σ j • u j := by
  have hcoord (a : {a : Y // IsIso (p.obj a).hom}) : ∃ (u : Γ(L.obj a.1, ⊤))
      (e : L.sections →ₗ[Γ(B, ⊤)] Γ(B, ⊤)),
      IsGenerator (L.obj a.1) u ∧ ∀ σ : L.sections, σ.1 a.1 = e σ • u := by
    obtain ⟨u, hu⟩ := exists_isGenerator_of_isIso hL a.2
    let E := LinearEquiv.ofBijective _ (bijective_smul_of_isGenerator a.2 hu)
    exact ⟨u, E.symm.toLinearMap ∘ₗ LinearMap.proj a.1 ∘ₗ L.sections.subtype, hu,
      fun σ => (E.apply_symm_apply _).symm⟩
  choose u e hu he using hcoord
  obtain ⟨j, b, hb⟩ := exists_basis_repr_eq_of_isField hB e fun σ h => Subtype.ext
    (h0 _ σ.2 fun a ha => by rw [he ⟨a, ha⟩ σ, h, zero_smul])
  exact ⟨_, fun i => (j i).1, fun i => u (j i), b, fun i => (j i).2, fun i => hu _, fun σ i =>
    (he (j i) σ).trans (congrArg (· • u (j i)) (hb σ i).symm)⟩

end Coordinates

end StackModule

/-! ### Products of sections -/

section Products

variable {B : Scheme.{u}} {Y Y₁ Y₂ : Type w} [Category.{v} Y] [Category.{v} Y₁] [Category.{v} Y₂]
  {p : Y ⥤ Over B} {p₁ : Y₁ ⥤ Over B} {p₂ : Y₂ ⥤ Over B} {F₁ : Y ⥤ Y₁} {F₂ : Y ⥤ Y₂}
  (h₁ : F₁ ⋙ p₁ = p) (h₂ : F₂ ⋙ p₂ = p) {L₁ : StackModule p₁} {L₂ : StackModule p₂}
  (hL₁ : L₁.IsLineBundle) (hL₂ : L₂.IsLineBundle)

/-- The products of global sections on two factors. -/
def StackModule.sectionsMul : L₁.sections →ₗ[Γ(B, ⊤)] L₂.sections →ₗ[Γ(B, ⊤)]
    ((L₁.pullbackAlong F₁ h₁).tensor (L₂.pullbackAlong F₂ h₂)).sections :=
  LinearMap.mk₂ _ (fun s t => ⟨fun y => tmulLinear _ _ y
      (L₁.alongSectionLinear h₁ (𝟙 _) (s.1 (F₁.obj y)))
      (L₂.alongSectionLinear h₂ (𝟙 _) (t.1 (F₂.obj y))), mem_sections_iff.2 fun f => by
        refine (restrictSection_tmul f _ _).trans (congrArg₂ tmul ?_ ?_)
        · refine (restrictSection_alongSection h₁ hL₁ f _ _).trans ?_
          rw [Category.comp_id, ← alongSection_apply_eq hL₁ s.2]
          rfl
        · refine (restrictSection_alongSection h₂ hL₂ f _ _).trans ?_
          rw [Category.comp_id, ← alongSection_apply_eq hL₂ t.2]
          rfl⟩)
    (fun s s' t => Subtype.ext <| funext fun y => by simp)
    (fun r s t => Subtype.ext <| funext fun y => by simp)
    (fun s t t' => Subtype.ext <| funext fun y => by simp)
    fun r s t => Subtype.ext <| funext fun y => by simp

variable {h₁ h₂}

include hL₁ hL₂

/-- **Sections of an external product over a field**: if the points detect the sections, they are
the sums of products in one way. -/
theorem IsProductStack.finrank_sections_of_points [Subsingleton B] [Nonempty B]
    (hB : IsField Γ(B, ⊤)) (h : IsProductStack h₁ h₂) [p₁.IsFiberedInGroupoids]
    [p₂.IsFiberedInGroupoids] [Module.Finite Γ(B, ⊤) L₁.sections]
    [Module.Finite Γ(B, ⊤) L₂.sections]
    (h0 : ∀ σ ∈ L₂.sections, (∀ a, IsIso (p₂.obj a).hom → σ a = 0) → σ = 0)
    (h0' : ∀ σ ∈ ((L₁.pullbackAlong F₁ h₁).tensor (L₂.pullbackAlong F₂ h₂)).sections,
      (∀ a, IsIso (p.obj a).hom → σ a = 0) → σ = 0) :
    Module.Finite Γ(B, ⊤) ((L₁.pullbackAlong F₁ h₁).tensor (L₂.pullbackAlong F₂ h₂)).sections ∧
      finrank Γ(B, ⊤) ((L₁.pullbackAlong F₁ h₁).tensor (L₂.pullbackAlong F₂ h₂)).sections =
        finrank Γ(B, ⊤) L₁.sections * finrank Γ(B, ⊤) L₂.sections := by
  obtain ⟨n, a, u, b, ha, hu, hb⟩ := StackModule.exists_basis_of_points hL₂ hB h0
  let Φ : (Fin n → L₁.sections) →ₗ[Γ(B, ⊤)]
      ((L₁.pullbackAlong F₁ h₁).tensor (L₂.pullbackAlong F₂ h₂)).sections :=
    ∑ i, ((StackModule.sectionsMul h₁ h₂ hL₁ hL₂).flip (b i)) ∘ₗ LinearMap.proj i
  have hΦ (τ : Fin n → L₁.sections) (y : Y) : (Φ τ).1 y = ∑ i, tmul (L₁.alongSection h₁ (𝟙 _)
      ((τ i).1 (F₁.obj y))) (L₂.alongSection h₂ (𝟙 _) ((b i).1 (F₂.obj y))) := by
    simp only [Φ, LinearMap.sum_apply]
    rw [Submodule.coe_sum, Finset.sum_apply]
    rfl
  have hslice (τ : Fin n → L₁.sections) (j : Fin n) (y : Y) (f : F₂.obj y ⟶ a j) : (Φ τ).1 y =
      tmul (L₁.alongSection h₁ (𝟙 _) ((τ j).1 (F₁.obj y))) (L₂.alongSection h₂ f (u j)) := by
    have hbj (i : Fin n) : L₂.alongSection h₂ (𝟙 _) ((b i).1 (F₂.obj y)) =
        (if i = j then (1 : Γ(B, ⊤)) else 0) • L₂.alongSection h₂ f (u j) := by
      rw [StackModule.alongSection_apply_eq hL₂ (b i).2 f, hb, b.repr_self_apply]
      exact (L₂.alongSectionLinear h₂ f).map_smul _ _
    rw [hΦ, Finset.sum_eq_single j]
    · rw [hbj, if_pos rfl, one_smul]
    · intro i _ hi
      rw [hbj, if_neg hi, zero_smul]
      exact map_zero (StackModule.tmulLinear _ _ y _)
    · simp
  refine finite_and_finrank_eq_mul hB b (Φ := Φ) ⟨fun τ τ' e => funext fun j => ?_, fun σ => ?_⟩
  · refine Subtype.ext ((h.existsUnique_slice hL₁ hL₂ (Φ τ).2 (ha j) (hu j)).unique
      ⟨(τ j).2, hslice τ j⟩ ⟨(τ' j).2, ?_⟩)
    rw [e]
    exact hslice τ' j
  choose τ hτ hτ' using fun j => (h.existsUnique_slice hL₁ hL₂ σ.2 (ha j) (hu j)).exists
  refine ⟨fun j => ⟨τ j, hτ j⟩, sub_eq_zero.1 (Subtype.ext
    (h0' _ (Subtype.property _) fun y hy => ?_))⟩
  have hy₁ : IsIso (p₁.obj (F₁.obj y)).hom := by
    rw [← Functor.comp_obj, h₁]
    exact hy
  obtain ⟨v, hv⟩ := StackModule.exists_isGenerator_of_isIso hL₁ hy₁
  obtain ⟨μ, hμ, hμ'⟩ := (h.existsUnique_slice_left hL₁ hL₂ σ.2 hy₁ hv).exists
  have key (j : Fin n) : τ j (F₁.obj y) = b.repr ⟨μ, hμ⟩ j • v := by
    obtain ⟨x, q₁, q₂, hx⟩ := h (F₁.obj y) (a j)
    have := hx.isIso (ha j)
    apply (StackModule.bijective_alongSection hL₁ (h₁ := h₁) q₁).1
    apply (bijective_tmul_right_of_isGenerator
      (StackModule.isGenerator_alongSection h₂ hL₂ q₂ (hu j))).1
    have h1 := hτ' j x q₂
    rw [StackModule.alongSection_apply_eq hL₁ (hτ j) q₁] at h1
    have h2 := hμ' x q₁
    have hμj : μ (a j) = b.repr ⟨μ, hμ⟩ j • u j := hb ⟨μ, hμ⟩ j
    rw [StackModule.alongSection_apply_eq hL₂ hμ q₂, hμj] at h2
    refine h1.symm.trans (h2.trans ?_)
    let β := StackModule.tmulLinear (L₁.pullbackAlong F₁ h₁) (L₂.pullbackAlong F₂ h₂) x
    change β (L₁.alongSectionLinear h₁ q₁ v)
        (L₂.alongSectionLinear h₂ q₂ (b.repr ⟨μ, hμ⟩ j • u j)) =
      β (L₁.alongSectionLinear h₁ q₁ (b.repr ⟨μ, hμ⟩ j • v)) (L₂.alongSectionLinear h₂ q₂ (u j))
    simp only [map_smul, LinearMap.smul_apply]
  let β := StackModule.tmulLinear (L₁.pullbackAlong F₁ h₁) (L₂.pullbackAlong F₂ h₂) y
  let T := β (L₁.alongSectionLinear h₁ (𝟙 _) v) ∘ₗ L₂.alongSectionLinear h₂ (𝟙 _) ∘ₗ
    LinearMap.proj (F₂.obj y) ∘ₗ L₂.sections.subtype
  have hT : T ⟨μ, hμ⟩ = ∑ j, b.repr ⟨μ, hμ⟩ j • T (b j) := by
    conv_lhs => rw [← b.sum_repr ⟨μ, hμ⟩]
    simp only [map_sum, map_smul]
  refine sub_eq_zero.2 ((hΦ _ y).trans (Eq.trans ?_ (hT.symm.trans (hμ' y (𝟙 _)).symm)))
  refine Finset.sum_congr rfl fun j _ => ?_
  change β (L₁.alongSectionLinear h₁ (𝟙 _) (τ j (F₁.obj y)))
    (L₂.alongSectionLinear h₂ (𝟙 _) ((b j).1 (F₂.obj y))) = _
  rw [key, map_smul, map_smul]
  rfl

end Products

variable {k : Type u} [Field k] [IsAlgClosed k] {Y Y₁ Y₂ : Type w} [Category.{u} Y]
  [Category.{u} Y₁] [Category.{u} Y₂] {p : Y ⥤ Over (Spec (CommRingCat.of k))}
  {p₁ : Y₁ ⥤ Over (Spec (CommRingCat.of k))} {p₂ : Y₂ ⥤ Over (Spec (CommRingCat.of k))}
  {F₁ : Y ⥤ Y₁} {F₂ : Y ⥤ Y₂} {h₁ : F₁ ⋙ p₁ = p} {h₂ : F₂ ⋙ p₂ = p}
  {L₁ : StackModule p₁} {L₂ : StackModule p₂}

/-- **The dimension of the space of sections of an external product** is the product of the
dimensions. -/
theorem IsProductStack.finrank_sections (h : IsProductStack h₁ h₂)
    [p.IsStackInGroupoids (Scheme.etaleTopology.over _)]
    [p₁.IsStackInGroupoids (Scheme.etaleTopology.over _)]
    [p₂.IsStackInGroupoids (Scheme.etaleTopology.over _)] {I₁ I₂ : Type u} {x₁ : I₁ → Y₁}
    {x₂ : I₂ → Y₂} (hx₁ : IsSmoothCover p₁ x₁) (hx₂ : IsSmoothCover p₂ x₂)
    (hL₁ : L₁.IsLineBundle) (hL₂ : L₂.IsLineBundle)
    [Module.Finite Γ(Spec (CommRingCat.of k), ⊤) L₁.sections]
    [Module.Finite Γ(Spec (CommRingCat.of k), ⊤) L₂.sections] :
    let R := Γ(Spec (CommRingCat.of k), ⊤)
    let M := (L₁.pullbackAlong F₁ h₁).tensor (L₂.pullbackAlong F₂ h₂)
    Module.Finite R M.sections ∧
      finrank R M.sections = finrank R L₁.sections * finrank R L₂.sections := by
  refine h.finrank_sections_of_points hL₁ hL₂ ?_
    (fun σ hσ => StackModule.eq_zero_of_points hx₂ hL₂ hσ) fun σ hσ => ?_
  · exact (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isField (Field.toIsField k)
  · choose x q₁ q₂ hx using fun i : I₁ × I₂ => h (x₁ i.1) (x₂ i.2)
    exact StackModule.eq_zero_of_points (hx₁.pair hx₂ hx)
      ((hL₁.pullbackAlong F₁ h₁).tensor (hL₂.pullbackAlong F₂ h₂)) hσ

end AlgebraicGeometry

end
