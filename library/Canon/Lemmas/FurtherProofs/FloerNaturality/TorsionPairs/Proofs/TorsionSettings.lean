/-
Triangles and rectangles with torsion corners on admissible multi-diagrams.
-/
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Models
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.GuardedSetting
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.Proofs.TorsionGuards
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.ChangedPaths
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Proofs.ProductDegree

/-!
# Torsion generators of admissible multi-diagrams

On an admissible multi-diagram comparable domains of polygons with the same corners and the same
multiplicity at the basepoint are equal.  When every relation among the classes of the circles of
three families is rationally a sum of relations between two of them, the absolute degrees of three
torsion generators determine the index of a triangle less twice its multiplicity.  So triangles
between torsion generators have all the antichains that a product needs.  This is so for a
two-handle between manifolds whose first Betti numbers differ by one.

## Main definitions

* `FurtherProofs.FloerNaturality.HaveFamilyRelations`: the condition on three families.

## Main results

* `FurtherProofs.FloerNaturality.hasRectangleAntichain_of_isAdmissible`: rectangles.
* `FurtherProofs.FloerNaturality.isProductSetting_of_pairRelations`: the setting of a product.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (HasRectangleAntichain)
open FurtherProofs.InvolutiveCobordism
open FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
open FloerAnalysis.FlavourLevels (IsClassClosed)

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l o : Fin N}

/-- On an admissible multi-diagram comparable domains of rectangles are equal. -/
theorem hasRectangleAntichain_of_isAdmissible (h : D.IsAdmissible) (hij : i ≠ j) (hjl : j ≠ l)
    (hlo : l ≠ o) (hio : i ≠ o) (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
    (v : D.Generator i o) : HasRectangleAntichain x y z v := by
  intro R R' μ _ _ hw hle q hq k hk
  obtain ⟨f, hf, ha, hfm⟩ := D.exists_rectangleDomain_of_class hij hjl hlo hio R
  obtain ⟨f', hf', ha', hfm'⟩ := D.exists_rectangleDomain_of_class hij hjl hlo hio R'
  have hwoff := D.w_notMem_familySet
  have hφ : D.IsMultiPeriodicDomain fun x => f' x - f x :=
    D.isMultiPeriodicDomain_of_alternating (hf'.sub hf) (fun m => sub_eq_zero.2
      ((hfm' _ (hwoff m) _).1 (hw m _ ((hfm _ (hwoff m) _).2 rfl))).symm)
      fun a b p κ δ Ψ hab hd => by
        have := ha a b p κ δ Ψ hab hd
        have := ha' a b p κ δ Ψ hab hd
        linarith
  have h0 := h.eq_zero_of_nonneg hφ (fun p hp => sub_nonneg.2
    (hle p hp _ _ ((hfm p hp _).2 rfl) ((hfm' p hp _).2 rfl))) hq
  exact (hfm' q hq k).2 (((hfm q hq k).1 hk).trans (sub_eq_zero.1 h0).symm)

/-- Every relation among the classes of the circles of three families is rationally a sum of
relations between two of them. -/
abbrev HaveFamilyRelations (hk : D.k = 1) (m : Fin D.k) (i j l : Fin N) : Prop :=
  HasPairRelations (InvolutiveCobordism.familySpan hk m i) (InvolutiveCobordism.familySpan hk m j)
    (InvolutiveCobordism.familySpan hk m l)

variable (hk : D.k = 1) (m : Fin D.k) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hrel : HaveFamilyRelations hk m i j l)
include hrel

/-- **The degrees of the corners of a triangle** between torsion generators. -/
theorem modelDegree_of_triClass {Ms : GradingModels} (h : IsGradingFamily Ms) {x : D.Generator i j}
    {y : D.Generator j l} {v : D.Generator i l} (hx : x ∈ torsionGenerators D m i j)
    (hy : y ∈ torsionGenerators D m j l) (hv : v ∈ torsionGenerators D m i l)
    {ψ : D.TriClass x y v} {μ n : ℤ}
    (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ)
    (hn : IsTriangleMultiplicity (D.w m) ψ n) :
    modelDegree Ms (D.pair i l hil) v = modelDegree Ms (D.pair i j hij) x +
      (modelDegree Ms (D.pair j l hjl) y - D.d / 2) + 2 * n - μ := by
  have := modelDegree_triangle_of_pairRelations h (D.pair i j hij) hk
    (InvolutiveCobordism.isDiagramFamily_curve hij i)
    (InvolutiveCobordism.isDiagramFamily_curve hij j)
    (InvolutiveCobordism.isDiagramFamily_curve hij l)
    (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil) m
    (isPointedTriple_curve hk m hij hjl hil) hrel
    ((isTorsionAt_iff_isTorsionGenerator (E := D.pair i j hij) hk m x).2 hx)
    ((isTorsionAt_iff_isTorsionGenerator (E := D.pair j l hjl) hk m y).2 hy)
    ((isTorsionAt_iff_isTorsionGenerator (E := D.pair i l hil) hk m v).2 hv) (ψ := ψ)
    (F := μ - 2 * n) ⟨μ, n, hμ, hn, rfl⟩
  push_cast at this
  linarith

/-- **The setting of a product** between sets of torsion generators. -/
theorem isProductSetting_of_pairRelations (hD : D.IsAdmissible) {S₁ : Set (D.Generator i j)}
    {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}
    (h₁ : IsClassClosed (D.pair i j hij) S₁) (h₂ : IsClassClosed (D.pair j l hjl) S₂)
    (h₃ : IsClassClosed (D.pair i l hil) S₃) (hS₁ : S₁ ⊆ torsionGenerators D m i j)
    (hS₂ : S₂ ⊆ torsionGenerators D m j l) (hS₃ : S₃ ⊆ torsionGenerators D m i l)
    (f₁ f₂ f : Flavour) : IsProductSetting D m f₁ f₂ f S₁ S₂ S₃ where
  ne := ⟨hij, hjl, hil⟩
  one := hk
  fst := isDiscSetting_of_hasDomainGuard hij h₁
    (hasDomainGuard_of_isAdmissible hk m hij hD le_rfl _ hS₁)
    fun _ => hasDomainGuard_of_isAdmissible hk m hij hD le_rfl _ hS₁
  snd := isDiscSetting_of_hasDomainGuard hjl h₂
    (hasDomainGuard_of_isAdmissible hk m hjl hD le_rfl _ hS₂)
    fun _ => hasDomainGuard_of_isAdmissible hk m hjl hD le_rfl _ hS₂
  top := isDiscSetting_of_hasDomainGuard hil h₃
    (hasDomainGuard_of_isAdmissible hk m hil hD le_rfl _ hS₃)
    fun _ => hasDomainGuard_of_isAdmissible hk m hil hD le_rfl _ hS₃
  triangles x _ y _ v _ := hasTriangleAntichain_of_isAdmissible hD hij hjl hil x y v
  finite _ μ x hx y hy v hv := by
    obtain ⟨Ms, h⟩ := exists_isGradingFamily
    refine Set.Subsingleton.finite fun n ⟨ψ, hμ, hn, _⟩ n' ⟨ψ', hμ', hn', _⟩ => ?_
    have e := modelDegree_of_triClass hk m hij hjl hil hrel h (hS₁ hx) (hS₂ hy) (hS₃ hv) hμ hn
    rw [modelDegree_of_triClass hk m hij hjl hil hrel h (hS₁ hx) (hS₂ hy) (hS₃ hv) hμ' hn'] at e
    have : (n' : ℚ) = n := by linarith
    exact_mod_cast this.symm

end FurtherProofs.FloerNaturality
