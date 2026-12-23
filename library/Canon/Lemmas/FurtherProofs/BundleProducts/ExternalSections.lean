/-
Sections of external products of several line bundles.
-/
import Canon.Lemmas.FurtherProofs.BundleProducts.External
import Canon.Lemmas.FurtherProofs.BundleProducts.Factors
import Canon.Lemmas.FurtherProofs.BundleProducts.Kuenneth
import Canon.Lemmas.FurtherProofs.BundleQuotient.SectionMaps

/-!
# Sections of external products

The dimension of the space of sections of an external product of line bundles on the stacks of
bundles of several groups is the product of the dimensions.

## Main results

* `ClassicalLanglands.Bun.finrank_sections_externalProduct`
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry
open StatementNotions
open AlgebraicGeometry.Scheme.Modules hiding pullback

namespace AlgebraicGeometry

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {p : Y ⥤ Over B}

/-- Dimensions of spaces of sections of isomorphic modules. -/
theorem StackModule.finite_and_finrank_of_iso {L M : StackModule p} (e : L ≅ M) {n : ℕ}
    (h : Module.Finite Γ(B, ⊤) M.sections ∧ Module.finrank Γ(B, ⊤) M.sections = n) :
    Module.Finite Γ(B, ⊤) L.sections ∧ Module.finrank Γ(B, ⊤) L.sections = n := by
  obtain ⟨e⟩ := nonempty_sections_equiv e
  obtain ⟨h, rfl⟩ := h
  exact ⟨.equiv e.symm, e.finrank_eq⟩

/-- The sections of a line bundle on a stack with a terminal object are the multiples of one. -/
theorem StackModule.nonempty_equiv_sections_of_isTerminal [Subsingleton B] [Nonempty B]
    {L : StackModule p} (hL : L.IsLineBundle) {t : Y} (ht : IsTerminal t)
    (h : IsIso (p.obj t).hom) : Nonempty (Γ(B, ⊤) ≃ₗ[Γ(B, ⊤)] L.sections) := by
  obtain ⟨u, hu⟩ := exists_isGenerator_of_isIso hL h
  let σ : L.sections := ⟨fun y ↦ restrictSection L (ht.from y) u, mem_sections_iff.2 fun f ↦ by
    rw [← restrictSection_comp f hL, ht.hom_ext (f ≫ _)]⟩
  have hσ : σ.1 t = u := by
    show restrictSection L (ht.from t) u = u
    rw [ht.hom_ext (ht.from t) (𝟙 t), restrictSection_id hL]
  have hb := bijective_smul_of_isGenerator h hu
  refine ⟨LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(B, ⊤) L.sections σ)
    ⟨fun r r' hr ↦ hb.1 ?_, fun τ ↦ ?_⟩⟩
  · have h' := congrArg (fun τ : L.sections ↦ τ.1 t) hr
    change r • σ.1 t = r' • σ.1 t at h'
    rwa [hσ] at h'
  · obtain ⟨r, hr⟩ := hb.2 (τ.1 t)
    refine ⟨r, Subtype.ext (funext fun y ↦ ?_)⟩
    rw [← mem_sections_iff.1 τ.2 (ht.from y), ← hr, ← hσ]
    exact (mem_sections_iff.1 (r • σ).2 (ht.from y)).symm

/-- Products of stacks with smooth charts have smooth charts. -/
theorem IsProductStack.exists_isSmoothCover {k : Type u} [Field k] {Y Y₁ Y₂ : Type w}
    [Category.{u} Y] [Category.{u} Y₁] [Category.{u} Y₂] {p : Y ⥤ Over (Spec (CommRingCat.of k))}
    {p₁ : Y₁ ⥤ Over (Spec (CommRingCat.of k))} {p₂ : Y₂ ⥤ Over (Spec (CommRingCat.of k))}
    {F₁ : Y ⥤ Y₁} {F₂ : Y ⥤ Y₂} {h₁ : F₁ ⋙ p₁ = p} {h₂ : F₂ ⋙ p₂ = p}
    [p.IsFiberedInGroupoids] [p₁.IsFiberedInGroupoids] [p₂.IsFiberedInGroupoids]
    (h : IsProductStack h₁ h₂) (hp₁ : ∃ (I : Type u) (x : I → Y₁), IsSmoothCover p₁ x)
    (hp₂ : ∃ (I : Type u) (x : I → Y₂), IsSmoothCover p₂ x) :
    ∃ (I : Type u) (x : I → Y), IsSmoothCover p x := by
  obtain ⟨I₁, x₁, hx₁⟩ := hp₁
  obtain ⟨I₂, x₂, hx₂⟩ := hp₂
  choose x q₁ q₂ hx using fun i : I₁ × I₂ ↦ h (x₁ i.1) (x₂ i.2)
  exact ⟨I₁ × I₂, x, hx₁.pair hx₂ hx⟩

end AlgebraicGeometry

namespace ClassicalLanglands.Bun

variable {k : Type u} [Field k] {C : Over (Spec (CommRingCat.of k))}

/-- The stack of bundles of a product of groups has smooth charts if those of the factors do. -/
theorem exists_isSmoothCover_of_factors {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] {r : ℕ}
    {H : Fin r → Over (Spec (CommRingCat.of k))} [∀ j, GrpObj (H j)] [∀ j, IsAffineHom (H j).hom]
    [∀ j, Flat (H j).hom] [∀ j, LocallyOfFinitePresentation (H j).hom] {p : ∀ j, G ⟶ H j}
    [∀ j, IsMonHom (p j)] (hp : IsLimit (Fan.mk G p))
    (hc : ∀ j, ∃ (I : Type u) (x : I → Bun C (H j)), IsSmoothCover toBase x) :
    ∃ (I : Type u) (x : I → Bun C G), IsSmoothCover toBase x := by
  induction r generalizing G with
  | zero =>
    obtain ⟨h⟩ := nonempty_isTerminal_trivialPoint (C := C) (G := G)
      fun f g ↦ Fan.IsLimit.hom_ext hp f g fun i ↦ i.elim0
    obtain ⟨-, I, x, hx, -⟩ := isCoveredByAffineSpaces_of_isTerminal h
      (isIso_hom_trivialPoint C G)
    exact ⟨I, x, hx⟩
  | succ r ih =>
    obtain ⟨G', _, q, _, p', _, ⟨hp'⟩, -, _⟩ := exists_tail p hp
    obtain ⟨_, _, _⟩ := isAffineHom_of_isLimit hp'
    exact (isProductStack C (p 0) q).exists_isSmoothCover (hc 0) (ih hp' fun j ↦ hc j.succ)

attribute [local instance] isAffineHom_asOver flat_asOver locallyOfFinitePresentation_asOver

/-- **The dimension of the space of sections of an external product** of line bundles is the product
of the dimensions. -/
theorem finrank_sections_externalProduct [IsAlgClosed k] {G : Over (Spec (CommRingCat.of k))}
    [GrpObj G] {r : ℕ} {A : Fin r → Type u} [∀ j, CommRing (A j)] [∀ j, HopfAlgebra k (A j)]
    [∀ j, Algebra.FiniteType k (A j)]
    {p : ∀ j, G ⟶ (Spec (CommRingCat.of (A j))).asOver (Spec (CommRingCat.of k))}
    [∀ j, IsMonHom (p j)] (hp : IsLimit (Fan.mk G p)) {N : ∀ j, StackModule (toBase (C := C)
      (G := (Spec (CommRingCat.of (A j))).asOver (Spec (CommRingCat.of k))))}
    (hN : ∀ j, (N j).IsLineBundle)
    (hc : ∀ j, ∃ (I : Type u) (x : I → Bun C _), IsSmoothCover (toBase (C := C)
      (G := (Spec (CommRingCat.of (A j))).asOver (Spec (CommRingCat.of k)))) x)
    [∀ j, Module.Finite Γ(Spec (CommRingCat.of k), ⊤) (N j).sections] :
    let R := Γ(Spec (CommRingCat.of k), ⊤)
    Module.Finite R (externalProduct p N).sections ∧
      Module.finrank R (externalProduct p N).sections = ∏ j, Module.finrank R (N j).sections := by
  intro R
  induction r generalizing G with
  | zero =>
    obtain ⟨_, _, _⟩ := isAffineHom_of_isLimit hp
    obtain ⟨t⟩ := nonempty_isTerminal_trivialPoint (C := C) (G := G)
      fun f g ↦ Fan.IsLimit.hom_ext hp f g fun i ↦ i.elim0
    obtain ⟨e⟩ := StackModule.nonempty_equiv_sections_of_isTerminal
      (isLineBundle_externalProduct (p := p) hN) t (isIso_hom_trivialPoint C G)
    refine ⟨.equiv e, ?_⟩
    rw [← e.finrank_eq, Fin.prod_univ_zero]
    exact Module.finrank_self R
  | succ r ih =>
    obtain ⟨_, _, _⟩ := isAffineHom_of_isLimit hp
    obtain ⟨G', _, q, _, p', _, ⟨hp'⟩, hq, _⟩ := exists_tail p hp
    obtain ⟨_, _, _⟩ := isAffineHom_of_isLimit hp'
    obtain ⟨e⟩ := nonempty_externalProduct_succ_iso (C := C) hN hq
    obtain ⟨h₁, h₂⟩ := ih hp' (fun j ↦ hN j.succ) fun j ↦ hc j.succ
    obtain ⟨I₁, x₁, hx₁⟩ := hc 0
    obtain ⟨I₂, x₂, hx₂⟩ := exists_isSmoothCover_of_factors hp' fun j ↦ hc j.succ
    have := isStackInGroupoids (C := C) (G := G)
    have := isStackInGroupoids (C := C) (G := G')
    have := isStackInGroupoids (C := C)
      (G := (Spec (CommRingCat.of (A 0))).asOver (Spec (CommRingCat.of k)))
    rw [Fin.prod_univ_succ, ← h₂]
    exact StackModule.finite_and_finrank_of_iso e
      ((isProductStack C (p 0) q).finrank_sections hx₁ hx₂ (hN 0)
        (isLineBundle_externalProduct (p := p') fun j ↦ hN j.succ))

end ClassicalLanglands.Bun
