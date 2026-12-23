/-
Finitely generated graded modules over a graded algebra with finite-dimensional pieces:
homomorphism spaces, splitting of idempotents, local endomorphism rings.
-/
import Canon.Lemmas.GradedModule.Basic
import Canon.Lemmas.GradedModule.Linear
import Canon.Lemmas.GradedModule.IdemModule
import Canon.Lemmas.RingTheory.PrimitiveIdempotents
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Local endomorphism rings of graded modules

Let `A` be an algebra over a field `k` with a `ℤ`-grading `𝒜` whose pieces are
finite-dimensional.  For finitely generated graded `A`-modules the degree-preserving
homomorphisms form finite-dimensional spaces, so the endomorphism ring of such a module is a
finite-dimensional algebra; idempotent endomorphisms split.  Hence every finitely generated
graded projective module is a finite direct sum of modules with local endomorphism rings: the
existence half of the graded Krull–Schmidt theorem.

## Main declarations

* `CategoryTheory.Linear.isLocalRing_end_of_forall_idempotent`: in a linear category over a
  field, a nonzero object with a finite-dimensional endomorphism ring and no idempotent
  endomorphisms but `0` and `𝟙` has a local endomorphism ring.
* `GradedModuleCatB.finite_hom`: the homomorphisms between finitely generated graded modules
  form a finite-dimensional space.
* `GradedModuleCatB.exists_split_idempotent`: idempotents of graded modules split.
* `GradedModuleCatB.exists_iso_biproduct_isLocalRing_end`: a finitely generated graded
  projective module is a finite direct sum of such modules with local endomorphism rings.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

universe u v

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Linear

/-- In a linear category over a field `k`, let `X` be a nonzero object whose endomorphisms form
a finite-dimensional space and whose only idempotent endomorphisms are `0` and `𝟙 X`.  Then the
endomorphism ring of `X` is local. -/
theorem isLocalRing_end_of_forall_idempotent (k : Type*) [Field k] {D : Type*} [Category D]
    [Preadditive D] [Linear k D] (X : D) [Module.Finite k (X ⟶ X)] (hX : ¬IsZero X)
    (h : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) : IsLocalRing (End X) := by
  have : FiniteDimensional k (End X) := ‹Module.Finite k (X ⟶ X)›
  have : Nontrivial (End X) := ⟨⟨1, 0, fun h1 => hX ((IsZero.iff_id_eq_zero X).2 h1)⟩⟩
  exact FiniteDimensional.isLocalRing_of_forall_idempotent k fun e he => h e he

end CategoryTheory.Linear

namespace GradedModuleCatB

section Decompose

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] (ℳ : ℤ → AddSubgroup M)
  (𝒩 : ℤ → AddSubgroup N) [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]

/-- An additive map that preserves the degrees commutes with taking homogeneous components. -/
theorem decompose_map_apply (f : M →+ N) (hf : ∀ n x, x ∈ ℳ n → f x ∈ 𝒩 n) (x : M) (m : ℤ) :
    (DirectSum.decompose 𝒩 (f x) m : N) = f (DirectSum.decompose ℳ x m : M) := by
  induction x using DirectSum.Decomposition.inductionOn ℳ with
  | zero => simp
  | @homogeneous l a =>
    by_cases hml : l = m
    · subst hml
      rw [DirectSum.decompose_of_mem_same 𝒩 (hf l a a.2), DirectSum.decompose_of_mem_same ℳ a.2]
    · rw [DirectSum.decompose_of_mem_ne 𝒩 (hf l a a.2) hml,
        DirectSum.decompose_of_mem_ne ℳ a.2 hml, map_zero]
  | add a b ha hb =>
    rw [map_add, DirectSum.decompose_add, DirectSum.decompose_add, DirectSum.add_apply,
      DirectSum.add_apply, AddMemClass.coe_add, AddMemClass.coe_add, ha, hb, map_add]

end Decompose

variable {k : Type v} {A : Type u} [Field k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

/-- The degree-preserving homomorphisms between two finitely generated graded modules over a
graded algebra with finite-dimensional pieces form a finite-dimensional space. -/
theorem finite_hom (h𝒜 : ∀ n, Module.Finite k (𝒜 n)) (M N : GradedModuleCatB 𝒜)
    [Module.Finite A M] [Module.Finite A N] : Module.Finite k (M ⟶ N) := by
  classical
  let : Module k N := Module.compHom N (algebraMap k A)
  have : IsScalarTower k A N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : DirectSum.Decomposition M.deg := M.isInternal.chooseDecomposition
  let : DirectSum.Decomposition N.deg := N.isInternal.chooseDecomposition
  have : SetLike.GradedSMul 𝒜 M.deg := ⟨fun _ _ _ _ ha hm => M.smul_mem ha hm⟩
  have : SetLike.GradedSMul 𝒜 N.deg := ⟨fun _ _ _ _ ha hm => N.smul_mem ha hm⟩
  obtain ⟨r, g, d, hg, hgs⟩ := IdemModule.exists_homogeneous_generators (A := A) M.deg
  obtain ⟨s, n, e, hn, hns⟩ := IdemModule.exists_homogeneous_generators (A := A) N.deg
  -- the homogeneous components of `N` as subspaces over `k`
  let Nc : ℤ → Submodule k N := fun c =>
    { carrier := N.deg c
      add_mem' := fun hx hy => (N.deg c).add_mem hx hy
      zero_mem' := (N.deg c).zero_mem
      smul_mem' := fun t x hx => by
        have h := N.smul_mem (SetLike.algebraMap_mem_graded 𝒜 t) hx
        rwa [zero_add] at h }
  have hfin : ∀ c, Module.Finite k (Nc c) := by
    intro c
    let Φ : (∀ j : Fin s, 𝒜 (c - e j)) →ₗ[k] N :=
      { toFun := fun a => ∑ j, (a j : A) • n j
        map_add' := fun a b => by
          simp only [Pi.add_apply, Submodule.coe_add, add_smul, Finset.sum_add_distrib]
        map_smul' := fun t a => by
          simp only [Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply, Finset.smul_sum,
            smul_assoc] }
    have hle : Nc c ≤ LinearMap.range Φ := by
      intro x hx
      have hx' : x ∈ N.deg c := hx
      obtain ⟨v, hv⟩ : ∃ v : Fin s → A, Fintype.linearCombination A n v = x := by
        have hmem : x ∈ Submodule.span A (Set.range n) := by rw [hns]; exact Submodule.mem_top
        rw [← Fintype.range_linearCombination] at hmem
        exact hmem
      have hcomp := IdemModule.linearCombination_comp 𝒜 N.deg hn c v
      rw [hv, DirectSum.decompose_of_mem_same N.deg hx'] at hcomp
      refine ⟨fun j => ⟨IdemModule.comp 𝒜 e c v j, IdemModule.comp_mem 𝒜 e c v j⟩, ?_⟩
      rw [← hcomp, Fintype.linearCombination_apply]
      rfl
    have : Module.Finite k (LinearMap.range Φ) := Module.Finite.range Φ
    exact Submodule.finiteDimensional_of_le hle
  let Ψ : (M ⟶ N) →ₗ[k] (∀ i : Fin r, Nc (d i)) :=
    { toFun := fun f i => ⟨f.1 (g i), f.2 _ _ (hg i)⟩
      map_add' := fun f f' => by
        funext i
        refine Subtype.ext ?_
        change (f + f').1 (g i) = f.1 (g i) + f'.1 (g i)
        rw [add_val, LinearMap.add_apply]
      map_smul' := fun t f => by
        funext i
        exact Subtype.ext rfl }
  have hΨ : Function.Injective Ψ := by
    intro f f' hff
    refine hom_ext (LinearMap.ext_on_range hgs fun i => ?_)
    exact congrArg (fun w : ∀ i : Fin r, Nc (d i) => ((w i : Nc (d i)) : N)) hff
  exact Module.Finite.of_injective Ψ hΨ

/-- Idempotents split in the category of graded modules: an idempotent endomorphism `e` of a
graded module `M` is the composite of a projection of `M` onto a graded module `N`, the image
of `e`, and an inclusion of `N` in `M` of which the projection is a retraction. -/
theorem exists_split_idempotent (M : GradedModuleCatB 𝒜) (e : M ⟶ M) (he : e ≫ e = e) :
    ∃ (N : GradedModuleCatB 𝒜) (i : N ⟶ M) (p : M ⟶ N), i ≫ p = 𝟙 N ∧ p ≫ i = e := by
  classical
  let : DirectSum.Decomposition M.deg := M.isInternal.chooseDecomposition
  have hee : ∀ x : M, e.1 (e.1 x) = e.1 x := fun x => by
    have h := congrArg (fun f : M ⟶ M => f.1 x) he
    simpa only [comp_apply] using h
  let R : Submodule A M := LinearMap.range e.1
  let degN : ℤ → AddSubgroup R := fun n => (M.deg n).comap R.subtype.toAddMonoidHom
  have hcomp : ∀ (y : R) (m : ℤ), (DirectSum.decompose M.deg (y : M) m : M) ∈ R := by
    rintro ⟨_, x, rfl⟩ m
    exact ⟨(DirectSum.decompose M.deg x m : M), (decompose_map_apply M.deg M.deg
      e.1.toAddMonoidHom (fun n x hx => e.2 n x hx) x m).symm⟩
  let π : ℤ → R →+ R := fun m =>
    { toFun := fun y => ⟨(DirectSum.decompose M.deg (y : M) m : M), hcomp y m⟩
      map_zero' := by
        apply Subtype.ext
        simp
      map_add' := fun y z => by
        apply Subtype.ext
        simp }
  have hint : DirectSum.IsInternal degN := by
    refine IdemModule.isInternal_of_proj degN π ?_ ?_ ?_ ?_
    · intro m y
      exact (DirectSum.decompose M.deg (y : M) m).2
    · intro m y hy
      exact Subtype.ext (DirectSum.decompose_of_mem_same M.deg hy)
    · intro m m' hne y hy
      exact Subtype.ext (DirectSum.decompose_of_mem_ne M.deg hy hne)
    · intro y
      refine ⟨(DirectSum.decompose M.deg (y : M)).support, Subtype.ext ?_⟩
      rw [AddSubmonoidClass.coe_finsetSum]
      exact DirectSum.sum_support_decompose M.deg (y : M)
  let N : GradedModuleCatB 𝒜 :=
    { carrier := R
      deg := degN
      isInternal := hint
      smul_mem := fun ha hm => M.smul_mem ha hm }
  refine ⟨N, ⟨R.subtype, fun _ _ hx => hx⟩, ⟨e.1.rangeRestrict, fun n x hx => e.2 n x hx⟩, ?_, ?_⟩
  · refine hom_ext_apply fun y => ?_
    obtain ⟨_, x, rfl⟩ := y
    exact Subtype.ext (hee x)
  · exact hom_ext_apply fun x => rfl

/-- A retract of a finitely generated projective graded module is finitely generated
projective. -/
theorem isFGProjective_of_retract {M N : GradedModuleCatB 𝒜} (i : N ⟶ M) (p : M ⟶ N)
    (h : i ≫ p = 𝟙 N) (hM : isFGProjective 𝒜 M) : isFGProjective 𝒜 N := by
  have := hM.1
  have := hM.2
  have hpi : p.1.comp i.1 = LinearMap.id := by
    have h1 := congrArg (fun f : N ⟶ N => f.1) h
    simpa only [comp_val, id_val] using h1
  have hsurj : Function.Surjective p.1 := fun y => ⟨i.1 y, LinearMap.congr_fun hpi y⟩
  exact ⟨Module.Finite.of_surjective p.1 hsurj, Module.Projective.of_split i.1 p.1 hpi⟩

section FullSubcategory

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- The homomorphisms between two finitely generated projective graded modules, taken in their
category, form a finite-dimensional space. -/
theorem finite_hom_fullSubcategory (h𝒜 : ∀ n, Module.Finite k (𝒜 n))
    (P Q : (isFGProjective 𝒜).FullSubcategory) : Module.Finite k (P ⟶ Q) := by
  have := P.property.1
  have := Q.property.1
  have := finite_hom h𝒜 P.obj Q.obj
  exact Module.Finite.equiv
    (InducedCategory.homLinearEquiv (R := k) (F := ObjectProperty.FullSubcategory.obj)
      (X := P) (Y := Q)).symm

/-- The existence half of the graded Krull–Schmidt theorem: a finitely generated graded
projective module over a graded algebra with finite-dimensional pieces is isomorphic to a
finite direct sum of finitely generated graded projective modules whose endomorphism rings are
local. -/
theorem exists_iso_biproduct_isLocalRing_end (h𝒜 : ∀ n, Module.Finite k (𝒜 n))
    (P : (isFGProjective 𝒜).FullSubcategory) :
    ∃ (n : ℕ) (Y : Fin n → (isFGProjective 𝒜).FullSubcategory),
      (∀ i, IsLocalRing (End (Y i))) ∧ Nonempty (P ≅ ⨁ Y) := by
  classical
  have := finite_hom_fullSubcategory h𝒜 P P
  have hfd : FiniteDimensional k (End P) := ‹Module.Finite k (P ⟶ P)›
  obtain ⟨n, e, he, hprim⟩ :=
    FiniteDimensional.exists_completeOrthogonalIdempotents_primitive k (E := End P)
  have hidem : ∀ j, (e j : P ⟶ P) ≫ e j = e j := fun j => he.idem j
  have hortho : ∀ a b, a ≠ b → (e a : P ⟶ P) ≫ e b = 0 := fun a b hab => he.ortho (Ne.symm hab)
  have hsplit : ∀ j, ∃ (Y : (isFGProjective 𝒜).FullSubcategory) (i : Y ⟶ P) (p : P ⟶ Y),
      i ≫ p = 𝟙 Y ∧ p ≫ i = e j := by
    intro j
    have hj : (e j : P ⟶ P).hom ≫ (e j : P ⟶ P).hom = (e j : P ⟶ P).hom :=
      congrArg (fun f : P ⟶ P => f.hom) (hidem j)
    obtain ⟨N, i, p, hip, hpi⟩ := exists_split_idempotent P.obj (e j : P ⟶ P).hom hj
    exact ⟨⟨N, isFGProjective_of_retract i p hip P.property⟩, ObjectProperty.homMk i,
      ObjectProperty.homMk p, ObjectProperty.hom_ext _ hip, ObjectProperty.hom_ext _ hpi⟩
  choose Y i p hip hpi using hsplit
  refine ⟨n, Y, fun j => ?_, ⟨?_⟩⟩
  · have := finite_hom_fullSubcategory h𝒜 (Y j) (Y j)
    refine Linear.isLocalRing_end_of_forall_idempotent k (Y j) (fun hz => (hprim j).1 ?_)
      fun g hg => ?_
    · have h0 : p j ≫ i j = 0 := by rw [hz.eq_of_tgt (p j) 0, zero_comp]
      rw [← h0]
      exact (hpi j).symm
    · let g' : End P := p j ≫ g ≫ i j
      have hg' : IsIdempotentElem g' := by
        change (p j ≫ g ≫ i j) ≫ (p j ≫ g ≫ i j) = p j ≫ g ≫ i j
        simp only [Category.assoc]
        rw [← Category.assoc (i j) (p j), hip j, Category.id_comp, ← Category.assoc g g, hg]
      have hl : e j * g' = g' := by
        change (p j ≫ g ≫ i j) ≫ e j = p j ≫ g ≫ i j
        rw [← hpi j]
        simp only [Category.assoc]
        rw [← Category.assoc (i j) (p j), hip j, Category.id_comp]
      have hr : g' * e j = g' := by
        change e j ≫ (p j ≫ g ≫ i j) = p j ≫ g ≫ i j
        rw [← hpi j]
        simp only [Category.assoc]
        rw [← Category.assoc (i j) (p j), hip j, Category.id_comp]
      have hback : g = i j ≫ (p j ≫ g ≫ i j) ≫ p j := by
        simp only [Category.assoc]
        rw [hip j, Category.comp_id, ← Category.assoc (i j) (p j), hip j, Category.id_comp]
      rcases (hprim j).2 g' hg' hl hr with h0 | h1
      · left
        have h0' : p j ≫ g ≫ i j = 0 := h0
        rw [hback, h0', zero_comp, comp_zero]
      · right
        have h1' : p j ≫ g ≫ i j = e j := h1
        rw [hback, h1', ← hpi j]
        simp only [Category.assoc]
        rw [hip j, Category.comp_id, hip j]
  · have hne : ∀ a b, a ≠ b → i a ≫ p b = 0 := by
      intro a b hab
      have h : i a ≫ p b = i a ≫ (p a ≫ i a) ≫ (p b ≫ i b) ≫ p b := by
        rw [Category.assoc, Category.assoc, hip b, Category.comp_id, ← Category.assoc, hip a,
          Category.id_comp]
      rw [h, hpi a, hpi b, ← Category.assoc (e a : P ⟶ P), hortho a b hab, zero_comp, comp_zero]
    exact
      { hom := biproduct.lift p
        inv := biproduct.desc i
        hom_inv_id := by
          rw [biproduct.lift_desc]
          simp only [hpi]
          exact he.complete
        inv_hom_id := by
          refine biproduct.hom_ext' _ _ fun a => biproduct.hom_ext _ _ fun b => ?_
          simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.comp_id]
          by_cases hab : a = b
          · subst hab
            rw [hip a, biproduct.ι_π_self]
          · rw [hne a b hab, biproduct.ι_π_ne _ hab] }

end FullSubcategory

end GradedModuleCatB
