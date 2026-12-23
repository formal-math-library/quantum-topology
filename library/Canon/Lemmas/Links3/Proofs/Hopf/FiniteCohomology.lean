/-
Finite generation of the cohomology of a Hopf algebra, over polynomials and over classes.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.FiniteOver
import Canon.Published3.Hopf.FiniteCohomology

/-!
# Finite generation of the cohomology of a Hopf algebra

The cohomology of a module over a Hopf algebra is a module over the polynomial ring in a family of
classes of even degree.  Its submodules are the subspaces that are stable under composition with the
classes, so that it is a finite module exactly when the cohomology is finitely generated over the
classes.

## Main results

* `Published3.Links.FiniteCohomology.totalExt_eq`: the total cohomology.
* `Published3.Links.FiniteCohomology.isFiniteOver_iff`: finiteness over classes of even degree.
* `Published3.Links.FiniteCohomology.hasFiniteCohomology_iff`: the finite generation property.
-/

namespace Published3.Links.FiniteCohomology

open CategoryTheory Abelian GarsideBaxter.FiniteGeneration

universe u v

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

/-- The direct sum of all `Ext^n(k, V)` is the total cohomology with coefficients in `V`. -/
theorem totalExt_eq (V : ModuleCat.{u} H) : TotalExt (k := k) V = TotalCohomology k V :=
  rfl

/-- A variable acts on the cohomology by composition with its class. -/
theorem X_smul_eq {ι : Type v} (χ : ι → EvenClass k H) (V : ModuleCat.{u} H) (i : ι)
    (x : ExtModule χ V) :
    (MvPolynomial.X i : MvPolynomial ι k) • x = composeClass (χ i).cls V x := by
  change polynomialAction χ V (MvPolynomial.X i) x = precomp (χ i).cls V x
  simp [polynomialAction]

/-- For classes of even degree over a Hopf algebra, the cohomology of a module is a finite module
over the polynomial ring exactly when it is finitely generated over the classes. -/
theorem isFiniteOver_iff {ι : Type v} (χ : ι → EvenClass k H) (V : ModuleCat.{u} H) :
    IsFiniteOver χ V ↔ IsFiniteOverClasses (fun i => (χ i).cls) V := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨(s : Set (ExtModule χ V)), s.finite_toSet, fun N hsN hN => eq_top_iff.2 fun x _ => ?_⟩
    have h : ∀ y : ExtModule χ V, y ∈ Submodule.span (MvPolynomial ι k) (s : Set (ExtModule χ V)) →
        (y : TotalCohomology k V) ∈ N := fun y hy => by
      induction hy using ExtModule.span_induction with
      | mem z hz => exact hsN hz
      | zero => exact N.zero_mem
      | add a b _ _ ha hb => exact N.add_mem ha hb
      | smul r z _ hz => exact N.smul_mem r hz
      | variable_smul i z _ hz =>
        rw [X_smul_eq]
        exact hN i z hz
    exact h x (hs ▸ Submodule.mem_top)
  · rintro ⟨s, hs, hN⟩
    let S : Submodule (MvPolynomial ι k) (ExtModule χ V) :=
      Submodule.span (MvPolynomial ι k) (s : Set (ExtModule χ V))
    have hS (i : ι) (x : ExtModule χ V) (hx : x ∈ S) :
        (composeClass (χ i).cls V x : ExtModule χ V) ∈ S :=
      X_smul_eq χ V i x ▸ S.smul_mem (MvPolynomial.X i : MvPolynomial ι k) hx
    have hs' (x : ExtModule χ V) (hx : x ∈ s) : x ∈ S := Submodule.subset_span hx
    have h : S.restrictScalars k = ⊤ := hN (S.restrictScalars k) hs' hS
    exact Module.finite_def.2 ((Submodule.fg_def).2
      ⟨s, hs, (Submodule.restrictScalars_eq_top_iff k _ _).1 h⟩)

/-- For a Hopf algebra the two versions of the finite generation property agree. -/
theorem hasFiniteCohomology_iff :
    GarsideBaxter.FiniteGeneration.HasFiniteCohomology k H ↔
      Published3.HasFiniteCohomology k H := by
  constructor
  · rintro ⟨n, χ, h⟩
    exact ⟨n, fun i => (χ i).degree, fun i => (χ i).cls, fun i => (χ i).even,
      fun V hV => (isFiniteOver_iff χ V).1 (h V hV)⟩
  · rintro ⟨n, d, χ, hd, h⟩
    exact ⟨n, fun i => ⟨d i, hd i, χ i⟩, fun V hV => (isFiniteOver_iff _ V).2 (h V hV)⟩

end Published3.Links.FiniteCohomology
