/-
The degree of stacked decorated foams and of the maps they induce.
-/
import Canon.LinkPoly.FoamEvaluation.FoamMap
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackDegree

/-!
# The degree of stacked decorated foams

A stack of foams with homogeneous decorations has homogeneous decorations, and if none of them is
zero its degree is the sum of the two degrees.  A foam with a zero decoration has the class zero,
so the map of a foam with homogeneous decorations shifts the grading of the state spaces by the
degree of the foam.

* `GlFoam.FoamBetween.stack_isHomogeneous`: homogeneous decorations stay homogeneous.
* `GlFoam.FoamBetween.stack_decoratedDegree`: the degree with decorations is additive.
* `GlFoam.StateSpace.foamMap_mem_part`: the map of a foam shifts the grading by its degree.
-/

namespace GlFoam

open MvPolynomial

/-- A decoration read at an equal thickness is homogeneous of the same degree. -/
theorem isHomogeneous_castDecoration {l l' d : ℕ} (h : l = l')
    {p : symmetricSubalgebra (Fin l) ℤ} (hp : p.1.IsHomogeneous d) :
    (castDecoration h p).1.IsHomogeneous d := by
  subst h
  exact hp

/-- A decoration read at an equal thickness has the same total degree, and is zero only if the
decoration is. -/
theorem totalDegree_castDecoration {l l' : ℕ} (h : l = l')
    (p : symmetricSubalgebra (Fin l) ℤ) :
    ((castDecoration h p).1 = 0 ↔ p.1 = 0) ∧
      (castDecoration h p).1.totalDegree = p.1.totalDegree := by
  subst h
  exact ⟨Iff.rfl, rfl⟩

/-- The total degree of a product of non-zero symmetric polynomials is the sum of the degrees. -/
theorem totalDegree_symmetric_prod {ι : Type*} {l : ℕ} (s : Finset ι)
    (q : ι → symmetricSubalgebra (Fin l) ℤ) (h : ∀ i ∈ s, (q i).1 ≠ 0) :
    (∏ i ∈ s, q i).1 ≠ 0 ∧ (∏ i ∈ s, q i).1.totalDegree = ∑ i ∈ s, (q i).1.totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h₁, h₂⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h₀ := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, MulMemClass.coe_mul]
    exact ⟨mul_ne_zero h₀ h₁, by rw [totalDegree_mul_of_isDomain h₀ h₁, h₂]⟩

open Classical in
/-- The product of the decorations over a fibre of a map of facets: it is non-zero, of the sum of
their degrees. -/
theorem totalDegree_fibre_prod {A B : Type*} [Fintype A] (π : A → B) (l : A → ℕ) (L : B → ℕ)
    (dec : ∀ a, symmetricSubalgebra (Fin (l a)) ℤ) (e : ∀ a b, π a = b → l a = L b)
    (h : ∀ a, (dec a).1 ≠ 0) (b : B) :
    (∏ᶠ (a : A) (hb : π a = b), castDecoration (e a b hb) (dec a)).1 ≠ 0 ∧
      (∏ᶠ (a : A) (hb : π a = b), castDecoration (e a b hb) (dec a)).1.totalDegree =
        ∑ a, if π a = b then (dec a).1.totalDegree else 0 := by
  rw [finprod_eq_prod_of_fintype]
  obtain ⟨h₁, h₂⟩ := totalDegree_symmetric_prod Finset.univ
    (fun a => ∏ᶠ hb : π a = b, castDecoration (e a b hb) (dec a)) fun a _ => by
      rw [finprod_eq_dif]
      split_ifs with hb
      · exact (not_congr (totalDegree_castDecoration _ _).1).2 (h a)
      · simp
  refine ⟨h₁, h₂.trans (Finset.sum_congr rfl fun a _ => ?_)⟩
  rw [finprod_eq_dif]
  split_ifs with hb
  · exact (totalDegree_castDecoration _ _).2
  · simp

/-- A decoration that is zero makes the numerator zero on every colouring. -/
theorem DecoratedFoam.numerator_eq_zero {α : Type} [DecidableEq α] {N : ℕ}
    (F : DecoratedFoam α) {f : Triangulation.Facet F.vertex} (hf : (F.decoration f).1 = 0)
    (c : Colouring N F.toFoam) : F.numerator c = 0 := by
  classical
  let _ : Fintype (Triangulation.Facet F.vertex) := Fintype.ofFinite _
  exact Finset.prod_eq_zero (Finset.mem_univ f) (by rw [hf]; exact map_zero _)

namespace FoamBetween

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} (F : FoamBetween Γ₀ Γ₁) (G : FoamBetween Γ₁ Γ₂)

/-- A stack of foams with homogeneous decorations has homogeneous decorations. -/
theorem stack_isHomogeneous (hF : F.toDecoratedFoam.IsHomogeneous)
    (hG : G.toDecoratedFoam.IsHomogeneous) : (F.stack G).toDecoratedFoam.IsHomogeneous := by
  intro f
  obtain ⟨a, ha⟩ : ∃ a, (∏ᶠ (g : Triangulation.Facet F.vertex) (h : F.lowerPart G g = f),
      castDecoration ((F.stackThickness_lowerPart G g).trans (congrArg _ h))
        (F.decoration g)).1.IsHomogeneous a :=
    finprod_induction
      (fun x : symmetricSubalgebra (Fin (F.stackThickness G f)) ℤ => ∃ a, x.1.IsHomogeneous a)
      ⟨0, isHomogeneous_one _ _⟩
      (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, ha.mul hb⟩) fun g =>
      finprod_induction
      (fun x : symmetricSubalgebra (Fin (F.stackThickness G f)) ℤ => ∃ a, x.1.IsHomogeneous a)
      ⟨0, isHomogeneous_one _ _⟩
        (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, ha.mul hb⟩) fun h =>
        (hF g).imp fun _ hd => isHomogeneous_castDecoration _ hd
  obtain ⟨b, hb⟩ : ∃ b, (∏ᶠ (g : Triangulation.Facet G.vertex) (h : F.upperPart G g = f),
      castDecoration ((F.stackThickness_upperPart G g).trans (congrArg _ h))
        (G.decoration g)).1.IsHomogeneous b :=
    finprod_induction
      (fun x : symmetricSubalgebra (Fin (F.stackThickness G f)) ℤ => ∃ a, x.1.IsHomogeneous a)
      ⟨0, isHomogeneous_one _ _⟩
      (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, ha.mul hb⟩) fun g =>
      finprod_induction
      (fun x : symmetricSubalgebra (Fin (F.stackThickness G f)) ℤ => ∃ a, x.1.IsHomogeneous a)
      ⟨0, isHomogeneous_one _ _⟩
        (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, ha.mul hb⟩) fun h =>
        (hG g).imp fun _ hd => isHomogeneous_castDecoration _ hd
  exact ⟨a + b, ha.mul hb⟩

/-- If no decoration is zero, the degree of a stack of decorated foams is the sum of theirs. -/
theorem stack_decoratedDegree (N : ℕ) (hF : ∀ f, (F.decoration f).1 ≠ 0)
    (hG : ∀ f, (G.decoration f).1 ≠ 0) :
    (F.stack G).toDecoratedFoam.degree N =
      F.toDecoratedFoam.degree N + G.toDecoratedFoam.degree N := by
  classical
  have _ : Fintype (Triangulation.Facet (F.stackVertex G)) := Fintype.ofFinite _
  have _ : Fintype (Triangulation.Facet F.vertex) := Fintype.ofFinite _
  have _ : Fintype (Triangulation.Facet G.vertex) := Fintype.ofFinite _
  have key : ∀ f, (F.stackDecoration G f).1.totalDegree =
      (∑ g, if F.lowerPart G g = f then (F.decoration g).1.totalDegree else 0) +
        ∑ g, if F.upperPart G g = f then (G.decoration g).1.totalDegree else 0 := fun f => by
    obtain ⟨l₁, l₂⟩ := totalDegree_fibre_prod (F.lowerPart G) _ (F.stackThickness G) F.decoration
      (fun g f h => (F.stackThickness_lowerPart G g).trans (congrArg _ h)) hF f
    obtain ⟨u₁, u₂⟩ := totalDegree_fibre_prod (F.upperPart G) _ (F.stackThickness G) G.decoration
      (fun g f h => (F.stackThickness_upperPart G g).trans (congrArg _ h)) hG f
    rw [stackDecoration, MulMemClass.coe_mul, totalDegree_mul_of_isDomain l₁ u₁, l₂, u₂]
  show (F.stack G).toFoam.degree N +
      ∑ᶠ f : Triangulation.Facet (F.stackVertex G),
        2 * ((F.stackDecoration G f).1.totalDegree : ℤ) =
    (F.toFoam.degree N + ∑ᶠ g, 2 * ((F.decoration g).1.totalDegree : ℤ)) +
      (G.toFoam.degree N + ∑ᶠ g, 2 * ((G.decoration g).1.totalDegree : ℤ))
  have hsum : (∑ f, (F.stackDecoration G f).1.totalDegree) =
      (∑ g, (F.decoration g).1.totalDegree) + ∑ g, (G.decoration g).1.totalDegree := by
    simp only [key, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun f g => if F.lowerPart G g = f then _ else 0),
      Finset.sum_comm (f := fun f g => if F.upperPart G g = f then _ else 0)]
    simp
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum, hsum, stack_degree]
  push_cast
  ring

end FoamBetween

namespace StateSpace

variable (N : ℕ) (k : Type) [CommRing k] {Γ Γ' : PlaneWeb}

/-- A foam whose numerators all vanish has the class zero. -/
theorem foamClass_eq_zero (F : FoamBetween PlaneWeb.empty Γ)
    (h : ∀ c : Colouring N F.toFoam, F.numerator c = 0) : foamClass N k F = 0 := by
  rw [foamClass, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
  refine Finsupp.lhom_ext fun G b => ?_
  have e : (F.stack G).toDecoratedFoam.integralValue N = 0 := by
    refine DecoratedFoam.integralValue_eq _ N (FoamBetween.isClosed_stack F G) 0 ?_
    rw [ZeroMemClass.coe_zero, map_zero]
    refine (Finset.sum_eq_zero fun c _ => ?_).symm
    rw [DecoratedFoam.colourValue, FoamBetween.numerator_stack, h]
    simp
  have e' : (F.stack G).toDecoratedFoam.polynomialValue N k = 0 := by
    refine Subtype.ext ?_
    show MvPolynomial.map (Int.castRingHom k) _ = 0
    rw [e, ZeroMemClass.coe_zero, map_zero]
  simp [foamPairing, e']

/-- The map of a foam with homogeneous decorations sends the part of degree `j` into that of
degree `j` plus the degree of the foam. -/
theorem foamMap_mem_part (W : FoamBetween Γ Γ') (hW : W.toDecoratedFoam.IsHomogeneous) {j : ℤ}
    {x : StateSpace N k Γ} (hx : x ∈ part N k Γ j) :
    foamMap N k W x ∈ part N k Γ' (j + W.toDecoratedFoam.degree N) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, d, F, hp, hF, rfl, rfl⟩ := hx
    rw [map_smul, foamMap_foamClass]
    by_cases h : (∀ f, (F.decoration f).1 ≠ 0) ∧ ∀ f, (W.decoration f).1 ≠ 0
    · exact Submodule.subset_span ⟨p, d, F.stack W, hp, F.stack_isHomogeneous W hF hW,
        by rw [FoamBetween.stack_decoratedDegree F W N h.1 h.2]; ring, rfl⟩
    · have h0 : foamClass N k (F.stack W) = 0 := by
        refine foamClass_eq_zero N k _ fun c => ?_
        rw [FoamBetween.numerator_stack]
        simp only [not_and_or, not_forall, not_not] at h
        rcases h with ⟨f, hf⟩ | ⟨f, hf⟩
        · rw [DecoratedFoam.numerator_eq_zero _ hf, zero_mul]
        · rw [DecoratedFoam.numerator_eq_zero _ hf, mul_zero]
      rw [h0, smul_zero]
      exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ a hx

end StateSpace

end GlFoam
