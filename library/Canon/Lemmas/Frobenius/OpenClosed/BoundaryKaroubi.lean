/-
Splitting idempotents in categories of boundary conditions.
-/
import Canon.Frobenius.OpenClosed.BoundaryTheory
import Canon.Lemmas.OpenClosedTFT.SemisimpleBoundary
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Trace

/-!
# Splitting idempotents in categories of boundary conditions

A boundary theory extends to the category with one object more, the image of an idempotent
(Moore–Segal, §2.5). So a boundary category without proper enlargement has split idempotents.

## Main statements

* `OpenClosed.BoundaryTheory.boundaryHyp`: the axioms in the form of the lemmas on semisimple
  closed algebras.
* `OpenClosed.BoundaryTheory.exists_dual_bases`: dual bases of open state spaces exist.
* `OpenClosed.BoundaryTheory.isIdempotentComplete_of_extension`: no proper enlargement implies
  that idempotents split.
-/

open CategoryTheory Limits Module CategoryTheory.Idempotents

universe u v u₁ w

noncomputable section

namespace OpenClosed.BoundaryTheory

variable {k : Type u₁} [Field k] {C : CommFrobeniusAlgebra.{u₁, w} k} {B : Type u}
  [Category.{v} B] [Preadditive B] [Linear k B] (T : BoundaryTheory C B)

/-- The bulk form of a commutative Frobenius algebra is nondegenerate as a pairing. -/
theorem form_nondegenerate (c : C) (h : ∀ c', C.form (c * c') = 0) : c = 0 := by
  have := C.isFrobeniusForm.eq_bot_of_le_ker (Ideal.span {c}) fun y hy => by
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    rw [mul_comm]; exact h d
  exact Ideal.span_singleton_eq_bot.1 this

include T

/-- The two spaces of open states between two boundary conditions have the same dimension. -/
theorem finrank_hom_eq (a b : B) : finrank k (a ⟶ b) = finrank k (b ⟶ a) := by
  have hle : ∀ x y : B, finrank k (y ⟶ x) ≤ finrank k (x ⟶ y) := fun x y => by
    have := T.finite x y
    have := T.finite y x
    let P : (y ⟶ x) →ₗ[k] Dual k (x ⟶ y) :=
      (Linear.comp (S := k) y x y).compr₂ (T.boundaryTrace y)
    have hP : Function.Injective P := (injective_iff_map_eq_zero _).2 fun φ hφ =>
      T.nondegenerate y x φ fun ψ => by simpa [P] using LinearMap.congr_fun hφ ψ
    simpa [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hP
  exact le_antisymm (hle b a) (hle a b)

/-- A family dual to a basis of one space of open states is a basis of the opposite one. -/
theorem exists_basis_of_dual {a b : B} {n : ℕ} (e : Basis (Fin n) k (a ⟶ b))
    (f : Fin n → (b ⟶ a))
    (hf : ∀ μ ν, T.boundaryTrace b (f ν ≫ e μ) = if μ = ν then 1 else 0) :
    ∃ e' : Basis (Fin n) k (b ⟶ a), ⇑e' = f := by
  have := T.finite b a
  have hli : LinearIndependent k f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg μ
    have h := congrArg (fun x => T.boundaryTrace b (x ≫ e μ)) hg
    simpa [Preadditive.sum_comp, hf] using h
  have hn : Fintype.card (Fin n) = finrank k (b ⟶ a) := by
    rw [← T.finrank_hom_eq a b, finrank_eq_card_basis e]
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' f hli hn,
    coe_basisOfLinearIndependentOfCardEqFinrank' f hli hn⟩

/-- A boundary theory satisfies the hypotheses of the lemmas on semisimple closed algebras. -/
theorem boundaryHyp : OpenClosedTFT.BoundaryHyp k C B C.form T.boundaryTrace
    (fun a => (T.toEnd a).toLinearMap) T.adjoint where
  bulk_nondegenerate := form_nondegenerate
  finite := T.finite
  cyclic := T.boundaryTrace_comm
  nondegenerate := T.nondegenerate
  map_one a := map_one (T.toEnd a)
  map_mul a c d := by simp only [AlgHom.toLinearMap_apply, mul_comm c d, map_mul, End.mul_def]
  central := T.central
  adjoint := T.adjoint_spec
  cardy a b n e f hf ψ := by
    obtain ⟨e', rfl⟩ := T.exists_basis_of_dual e f fun μ ν => hf ν μ
    exact T.cardy a b n e e' (fun μ ν => hf ν μ) ψ

/-- Every space of open states has a basis with a dual basis of the opposite space. -/
theorem exists_dual_bases (a b : B) : ∃ (n : ℕ) (e : Basis (Fin n) k (a ⟶ b))
    (e' : Basis (Fin n) k (b ⟶ a)),
    ∀ μ ν, T.boundaryTrace b (e' ν ≫ e μ) = if μ = ν then 1 else 0 := by
  obtain ⟨n, e, f, hf, -⟩ := T.boundaryHyp.exists_dual_basis a b
  obtain ⟨e', rfl⟩ := T.exists_basis_of_dual e f fun μ ν => hf ν μ
  exact ⟨n, e, e', fun μ ν => hf ν μ⟩

section Extension

variable {a : B} (p : a ⟶ a) (hp : p ≫ p = p)

/-- The objects of `B` and the image of the idempotent `p`, as objects of the idempotent
completion. -/
def enlargementObj : Option B → Karoubi B
  | none => ⟨a, p, hp⟩
  | some b => ⟨b, 𝟙 b, by simp⟩

/-- `B` with the image of an idempotent adjoined. -/
abbrev Enlargement : Type u := InducedCategory (Karoubi B) (enlargementObj p hp)

variable {p hp}

/-- The morphism of `B` underlying a morphism of the enlargement. -/
abbrev raw {X Y : Enlargement p hp} (f : X ⟶ Y) :
    (enlargementObj p hp X).X ⟶ (enlargementObj p hp Y).X := f.hom.f

variable (k) in
/-- Scalars act on the enlargement through `B`. -/
local instance enlargementModule (X Y : Enlargement p hp) : Module k (X ⟶ Y) :=
  letI : SMul k (X ⟶ Y) := ⟨fun r f => ⟨⟨r • raw f, by
    rw [Linear.smul_comp, Linear.comp_smul, f.hom.comm]⟩⟩⟩
  Function.Injective.module k
    ({ toFun := fun f => raw f, map_zero' := rfl, map_add' := fun _ _ => rfl } :
      (X ⟶ Y) →+ ((enlargementObj p hp X).X ⟶ (enlargementObj p hp Y).X))
    (fun _ _ h => InducedCategory.hom_ext (Karoubi.hom_ext _ _ h)) fun _ _ => rfl

/-- The enlargement is linear. -/
local instance enlargementLinear : Linear k (Enlargement p hp) where
  smul_comp _ _ _ r f g :=
    InducedCategory.hom_ext (Karoubi.hom_ext _ _ (Linear.smul_comp _ _ _ r (raw f) (raw g)))
  comp_smul _ _ _ f r g :=
    InducedCategory.hom_ext (Karoubi.hom_ext _ _ (Linear.comp_smul _ _ _ (raw f) r (raw g)))

/-- The underlying morphism, linearly. -/
def rawₗ (X Y : Enlargement p hp) :
    (X ⟶ Y) →ₗ[k] ((enlargementObj p hp X).X ⟶ (enlargementObj p hp Y).X) where
  toFun := raw
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Cutting a morphism of `B` down to the corner of the enlargement. -/
def cut (X Y : Enlargement p hp) :
    ((enlargementObj p hp X).X ⟶ (enlargementObj p hp Y).X) →ₗ[k] (X ⟶ Y) where
  toFun η := ⟨⟨(enlargementObj p hp X).p ≫ η ≫ (enlargementObj p hp Y).p, by simp⟩⟩
  map_add' η η' := InducedCategory.hom_ext (Karoubi.hom_ext _ _ (by simp; rfl))
  map_smul' r η := InducedCategory.hom_ext (Karoubi.hom_ext _ _ (by
    show _ = r • _
    simp))

omit T in
/-- The underlying morphism of a cut-down morphism. -/
theorem raw_cut {X Y : Enlargement p hp}
    (η : (enlargementObj p hp X).X ⟶ (enlargementObj p hp Y).X) :
    raw (cut (k := k) X Y η) = (enlargementObj p hp X).p ≫ η ≫ (enlargementObj p hp Y).p := rfl

omit T in
/-- `rawₗ` is the underlying morphism. -/
theorem rawₗ_apply {X Y : Enlargement p hp} (f : X ⟶ Y) : rawₗ (k := k) X Y f = raw f := rfl

/-- The theory on the enlargement. -/
def enlarge : BoundaryTheory C (Enlargement p hp) where
  finite X Y :=
    haveI := T.finite (enlargementObj p hp X).X (enlargementObj p hp Y).X
    Module.Finite.of_injective (rawₗ (k := k) X Y) fun _ _ h =>
      InducedCategory.hom_ext (Karoubi.hom_ext _ _ h)
  boundaryTrace X := T.boundaryTrace _ ∘ₗ rawₗ X X
  boundaryTrace_comm X Y ψ φ := T.boundaryTrace_comm _ _ (raw ψ) (raw φ)
  nondegenerate X Y ψ h := InducedCategory.hom_ext <| Karoubi.hom_ext _ _ <|
    T.nondegenerate _ _ _ fun φ => by
      have h' : T.boundaryTrace _ (raw ψ ≫ (enlargementObj p hp Y).p ≫ φ ≫
          (enlargementObj p hp X).p) = 0 := h (cut (k := k) Y X φ)
      rw [← Category.assoc, ← Category.assoc, T.boundaryTrace_comm] at h'
      simpa using h'
  toEnd X := AlgHom.ofLinearMap (cut (k := k) X X ∘ₗ (T.toEnd _).toLinearMap)
    (InducedCategory.hom_ext <| Karoubi.hom_ext _ _ <| by
      show (enlargementObj p hp X).p ≫ T.toEnd _ 1 ≫ (enlargementObj p hp X).p =
        (enlargementObj p hp X).p
      rw [map_one, End.one_def, Category.id_comp, (enlargementObj p hp X).idem])
    fun c d => InducedCategory.hom_ext <| Karoubi.hom_ext _ _ <| by
      show (enlargementObj p hp X).p ≫ T.toEnd _ (c * d) ≫ (enlargementObj p hp X).p =
        ((enlargementObj p hp X).p ≫ T.toEnd _ d ≫ (enlargementObj p hp X).p) ≫
          ((enlargementObj p hp X).p ≫ T.toEnd _ c ≫ (enlargementObj p hp X).p)
      have h2 := (enlargementObj p hp X).idem
      rw [map_mul, End.mul_def]
      simp only [Category.assoc]
      rw [T.central _ _ c (enlargementObj p hp X).p]
      simp only [reassoc_of% h2]
  central X Y c ψ := InducedCategory.hom_ext <| Karoubi.hom_ext _ _ <| by
    show ((enlargementObj p hp X).p ≫ T.toEnd _ c ≫ (enlargementObj p hp X).p) ≫ raw ψ =
      raw ψ ≫ (enlargementObj p hp Y).p ≫ T.toEnd _ c ≫ (enlargementObj p hp Y).p
    have hl : (enlargementObj p hp X).p ≫ raw ψ = raw ψ := Karoubi.p_comp _
    have hr : raw ψ ≫ (enlargementObj p hp Y).p = raw ψ := Karoubi.comp_p _
    rw [Category.assoc, Category.assoc, hl, T.central, reassoc_of% hl, reassoc_of% hr,
      T.central, reassoc_of% hr]
  adjoint X := T.adjoint _ ∘ₗ rawₗ X X
  adjoint_spec X ψ c := by
    show C.form (T.adjoint _ (raw ψ) * c) = T.boundaryTrace _
      (raw ψ ≫ (enlargementObj p hp X).p ≫ T.toEnd _ c ≫ (enlargementObj p hp X).p)
    have hr : raw ψ ≫ (enlargementObj p hp X).p = raw ψ := Karoubi.comp_p _
    rw [T.adjoint_spec, T.central, reassoc_of% hr, reassoc_of% hr]
  cardy X Y n e e' h ψ := InducedCategory.hom_ext <| Karoubi.hom_ext _ _ <| sub_eq_zero.1 <|
    T.nondegenerate _ _ _ fun χ => by
      have := T.finite (enlargementObj p hp X).X (enlargementObj p hp Y).X
      have : FiniteDimensional k (X ⟶ Y) := Module.Finite.of_injective (rawₗ (k := k) X Y)
        fun _ _ h => InducedCategory.hom_ext (Karoubi.hom_ext _ _ h)
      let q := (enlargementObj p hp Y).p
      let Φ := Linear.leftComp k _ (raw ψ) ∘ₗ Linear.rightComp k (enlargementObj p hp X).X
        (q ≫ χ ≫ q)
      have hrepr : ∀ η μ, e.repr η μ = T.boundaryTrace _ (raw (e' μ) ≫ raw η) := fun η μ => by
        show _ = (T.boundaryTrace _ ∘ₗ rawₗ Y Y) (e' μ ≫ η)
        conv_rhs => rw [← e.sum_repr η, Preadditive.comp_sum, map_sum]
        simp only [Linear.comp_smul, map_smul, smul_eq_mul, h, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hΦ : LinearMap.trace k _ Φ =
          LinearMap.trace k (X ⟶ Y) (cut X Y ∘ₗ Φ ∘ₗ rawₗ X Y) := by
        have hΦ' : (Φ ∘ₗ rawₗ X Y) ∘ₗ cut X Y = Φ := by
          ext η
          have hψ : raw ψ ≫ (enlargementObj p hp X).p = raw ψ := Karoubi.comp_p _
          simp only [Φ, q, LinearMap.comp_apply, rawₗ_apply, raw_cut, Linear.leftComp_apply,
            Linear.rightComp_apply, Category.assoc]
          rw [reassoc_of% hψ, reassoc_of% (enlargementObj p hp Y).idem]
        rw [← LinearMap.comp_assoc, LinearMap.comp_assoc (h := cut X Y),
          LinearMap.trace_comp_comm' (Φ ∘ₗ rawₗ X Y) (cut X Y), hΦ']
      have hT := hΦ.symm.trans
        (T.boundaryHyp.trace_comp_comp _ _ (raw ψ) (q ≫ χ ≫ q))
      rw [LinearMap.trace_eq_matrix_trace k e, Matrix.trace] at hT
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, hrepr] at hT
      rw [T.adjoint_spec] at hT
      have hsum : raw (∑ μ, e' μ ≫ ψ ≫ e μ) = ∑ μ, raw (e' μ) ≫ raw ψ ≫ raw (e μ) :=
        map_sum (rawₗ (k := k) Y Y) _ _
      change T.boundaryTrace _ ((raw (∑ μ, e' μ ≫ ψ ≫ e μ) -
        q ≫ T.toEnd _ (T.adjoint _ (raw ψ)) ≫ q) ≫ χ) = 0
      rw [hsum, Preadditive.sub_comp, map_sub, sub_eq_zero, Preadditive.sum_comp, map_sum]
      have hY : q ≫ q = q := (enlargementObj p hp Y).idem
      convert hT using 1
      · refine Finset.sum_congr rfl fun μ _ => ?_
        have hl : q ≫ raw (e' μ) = raw (e' μ) := Karoubi.p_comp _
        have hr : raw (e μ) ≫ q = raw (e μ) := Karoubi.comp_p _
        have hX : raw (e' μ) ≫ (enlargementObj p hp X).p = raw (e' μ) := Karoubi.comp_p _
        simp only [Φ, LinearMap.comp_apply, rawₗ_apply, raw_cut, Linear.leftComp_apply,
          Linear.rightComp_apply, Category.assoc]
        rw [reassoc_of% hX, reassoc_of% hr, show (enlargementObj p hp Y).p = q from rfl, hY]
        have hc := T.boundaryTrace_comm _ _ (raw (e' μ) ≫ raw ψ ≫ raw (e μ) ≫ χ) q
        simp only [Category.assoc, reassoc_of% hl] at hc
        exact hc.symm
      · have hc := T.boundaryTrace_comm _ _ q
          (T.toEnd _ (T.adjoint _ (raw ψ)) ≫ q ≫ χ)
        simp only [Category.assoc] at hc ⊢
        rw [hc, T.boundaryTrace_comm _ _ _ (q ≫ χ ≫ q)]
        simp only [Category.assoc]

/-- If `T` has no proper enlargement, every idempotent of `B` splits. -/
theorem isIdempotentComplete_of_extension
    (hext : ∀ (B' : Type u) [Category.{v} B'] [Preadditive B'] [Linear k B']
      (T' : BoundaryTheory C B') (F : B ⥤ B') [F.Additive] [F.Linear k] [F.Full] [F.Faithful],
      T.IsRestriction T' F → F.EssSurj) : IsIdempotentComplete B := by
  refine ⟨fun a p hp => ?_⟩
  let F : B ⥤ Enlargement p hp :=
    { obj := some
      map := fun {b b'} f => ⟨⟨f, (Category.id_comp _).trans (Category.comp_id f) |>.symm ▸ rfl⟩⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  have : F.Additive := ⟨rfl⟩
  have : F.Linear k := ⟨fun _ _ => rfl⟩
  have : F.Faithful := ⟨fun h => congrArg raw h⟩
  have : F.Full := ⟨fun f => ⟨raw f, rfl⟩⟩
  have := hext _ T.enlarge F ⟨fun _ _ => rfl, fun b c => by
    refine InducedCategory.hom_ext (Karoubi.hom_ext _ _ ?_)
    show 𝟙 b ≫ T.toEnd b c ≫ 𝟙 b = T.toEnd b c
    simp⟩
  obtain ⟨Y, ⟨i⟩⟩ := this.mem_essImage (none : Option B)
  refine ⟨Y, raw i.hom, raw i.inv, ?_, ?_⟩
  · exact congrArg raw i.hom_inv_id
  · exact congrArg raw i.inv_hom_id

end Extension

end OpenClosed.BoundaryTheory
