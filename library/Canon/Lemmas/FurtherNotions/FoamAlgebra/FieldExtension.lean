/-
Foam homology over a field of characteristic zero vanishes where it does over the rationals.
-/
import Canon.LinkPoly.FoamEvaluation.Homology
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Foam homology and extensions of the field of coefficients

A vector space over a larger field is flat, so the bigraded homology of a complex of abelian groups
with coefficients extended to a field of characteristic zero vanishes in a bidegree in which it
vanishes rationally.

## Main result

* `FurtherNotions.FoamAlgebra.subsingleton_specialHomology_of_rat`.
-/

open TensorProduct GlFoam

noncomputable section

namespace FurtherNotions.FoamAlgebra

variable {R F k : Type} [CommRing R] [Field F] [Algebra R F] [Field k] [Algebra R k] [Algebra F k]
  [IsScalarTower R F k]

/-- Extending coefficients in two steps is natural. -/
private theorem cancelBaseChange_lTensor {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) (y : k ⊗[F] (F ⊗[R] M)) :
    AlgebraTensorModule.cancelBaseChange R F k k N ((φ.baseChange F).lTensor k y) =
      φ.baseChange k (AlgebraTensorModule.cancelBaseChange R F k k M y) := by
  induction y with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a z =>
    induction z with
    | zero => simp
    | add b c hb hc => simp only [tmul_add, map_add, hb, hc]
    | tmul b m => simp

/-- Linear conditions on a vector space that are solvable remain so over a larger field. -/
private theorem exists_lTensor_eq {V W Y Z : Type} [AddCommGroup V] [Module F V] [AddCommGroup W]
    [Module F W] [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z] (g : V →ₗ[F] Z)
    (p : V →ₗ[F] W) (f : Y →ₗ[F] W) (h : ∀ v, g v = 0 → p v ∈ LinearMap.range f) {t : k ⊗[F] V}
    (ht : g.lTensor k t = 0) : ∃ y, f.lTensor k y = p.lTensor k t := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict
    (LinearMap.codRestrict _ (p ∘ₗ (LinearMap.ker g).subtype) fun v => h v.1 v.2)
    f.surjective_rangeRestrict
  replace hs : f ∘ₗ s = p ∘ₗ (LinearMap.ker g).subtype :=
    LinearMap.ext fun z => congrArg Subtype.val (LinearMap.congr_fun hs z)
  obtain ⟨z, rfl⟩ := (Module.Flat.lTensor_exact k g.exact_subtype_ker_map t).1 ht
  exact ⟨s.lTensor k z, by rw [← LinearMap.lTensor_comp_apply, hs, LinearMap.lTensor_comp_apply]⟩

/-- Let `f` and `g` be maps of modules and let, with coefficients in the field `F`, every element of
the part `P` that `g` kills be the image under `f` of one of the part `Q`.  Then this holds with
coefficients in every field over `F`. -/
theorem mem_map_baseChange_of_field {A B C : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (Q : Submodule R A) (P : Submodule R B)
    (h : ∀ x ∈ P.baseChange F, g.baseChange F x = 0 → x ∈ (Q.baseChange F).map (f.baseChange F))
    {x : k ⊗[R] B} (hx : x ∈ P.baseChange k) (hgx : g.baseChange k x = 0) :
    x ∈ (Q.baseChange k).map (f.baseChange k) := by
  obtain ⟨t, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := (AlgebraTensorModule.cancelBaseChange R F k k P).surjective t
  obtain ⟨y, hy⟩ := exists_lTensor_eq (k := k) ((g.comp P.subtype).baseChange F)
    (P.subtype.baseChange F) ((f.comp Q.subtype).baseChange F) (t := t) (fun v hv => by
      rw [LinearMap.baseChange_comp] at hv
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := h (P.subtype.baseChange F v) ⟨_, rfl⟩ hv
      exact ⟨y, by rw [LinearMap.baseChange_comp]; exact hy⟩) (by
      refine (AlgebraTensorModule.cancelBaseChange R F k k C).injective ?_
      rw [cancelBaseChange_lTensor, map_zero, LinearMap.baseChange_comp]
      exact hgx)
  have h' := congrArg (AlgebraTensorModule.cancelBaseChange R F k k B) hy
  rw [cancelBaseChange_lTensor, cancelBaseChange_lTensor, LinearMap.baseChange_comp] at h'
  exact ⟨Q.subtype.baseChange k (AlgebraTensorModule.cancelBaseChange R F k k Q y), ⟨_, rfl⟩, h'⟩

/-- The homology of a bigraded complex vanishes where the cycles are boundaries. -/
private theorem subsingleton_bigradedHomology_iff {C : ℤ → Type} [∀ i, AddCommGroup (C i)]
    [∀ i, Module F (C i)] {d : ∀ i i', C i →ₗ[F] C i'} {P : ∀ i, ℤ → Submodule F (C i)} {i j : ℤ} :
    Subsingleton (BigradedHomology d P i j) ↔
      ∀ x ∈ P i j, d i (i + 1) x = 0 → x ∈ (P (i - 1) j).map (d (i - 1) i) := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  exact ⟨fun h x hx hd => h ⟨x, hx, hd⟩, fun h x => h x.1 x.2.1 x.2.2⟩

/-- **Foam homology over a field of characteristic zero vanishes where it does rationally.** -/
theorem subsingleton_specialHomology_of_rat [CharZero k] (D : DrawnDiagram) (N : ℕ) {i j : ℤ}
    (h : Subsingleton (D.specialHomology N ℤ ℚ i j)) :
    Subsingleton (D.specialHomology N ℤ k i j) := by
  have h' := subsingleton_bigradedHomology_iff.1 h
  exact subsingleton_bigradedHomology_iff.2 fun x hx hd =>
    mem_map_baseChange_of_field (F := ℚ) _ _ _ _ h' hx hd

end FurtherNotions.FoamAlgebra

end
