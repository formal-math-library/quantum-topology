/-
The evaluation of a stack as a sum over colourings of the middle web.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamExchange
import Canon.LinkPoly.FoamEvaluation.StateSpace

/-!
# Gluing over colourings

The evaluation of a foam into a web followed by a foam out of it is a sum over the colourings of
the web of a product of a factor of the first foam and a factor of the second.  So the pairing of
state spaces factors through the functions on the colourings of the web.

* `GlFoam.FoamBetween.IsFillable`: a colouring of a web that some closed stack induces.
* `GlFoam.FoamBetween.lowerWeight`, `GlFoam.FoamBetween.upperWeight`: the two factors of a weight.
* `GlFoam.FoamBetween.colourVector`, `GlFoam.FoamBetween.colourCovector`: their sums with the
  numerators over the colourings of one foam.
* `GlFoam.FoamBetween.evaluation_stack_eq_sum`: the gluing formula.
-/

namespace GlFoam

open Triangulation

namespace FoamBetween

variable {Γ : PlaneWeb} {N : ℕ}

/-- A colouring of a web is fillable when some colouring of a closed stack induces it. -/
def IsFillable (γ : Fin Γ.numEdges → Finset (Fin N)) : Prop :=
  ∃ (F : FoamBetween PlaneWeb.empty Γ) (G : FoamBetween Γ PlaneWeb.empty)
    (c : Colouring N (F.stack G).toFoam), F.topPigments (F.lowerColouring G c) = γ

/-- The parts of a glued colouring are the colourings that were glued. -/
theorem restrict_glueColouring {Γ₀ Γ₂ : PlaneWeb} (F : FoamBetween Γ₀ Γ) (G : FoamBetween Γ Γ₂)
    (x : Colouring N F.toFoam) (y : Colouring N G.toFoam)
    (e : F.topPigments x = G.bottomPigments y) :
    F.lowerColouring G (F.glueColouring G x y e) = x ∧
      F.upperColouring G (F.glueColouring G x y e) = y :=
  Prod.ext_iff.1 (Subtype.ext_iff.1 ((F.stackColouringEquiv G).apply_symm_apply ⟨(x, y), e⟩))

open Classical in
/-- A closed coloured stack that fills a fillable colouring of a web, as its lower and upper
parts. -/
noncomputable def filling (γ : Fin Γ.numEdges → Finset (Fin N)) (hγ : IsFillable γ) :
    Σ' (F : FoamBetween PlaneWeb.empty Γ) (G : FoamBetween Γ PlaneWeb.empty),
      {c : Colouring N (F.stack G).toFoam // F.topPigments (F.lowerColouring G c) = γ} :=
  ⟨hγ.choose, hγ.choose_spec.choose, hγ.choose_spec.choose_spec.choose,
    hγ.choose_spec.choose_spec.choose_spec⟩

open Classical in
/-- The factor of a colouring of a foam into a web in the weights of closed stacks: its weight
with a fixed filling above, over that of the filling, and `0` where there is no filling. -/
noncomputable def lowerWeight (F : FoamBetween PlaneWeb.empty Γ)
    (c₁ : Colouring N F.toFoam) : FractionRing (MvPolynomial (Fin N) ℤ) :=
  if hγ : IsFillable (F.topPigments c₁) then
    (F.glueColouring (filling _ hγ).2.1 c₁ ((filling _ hγ).1.upperColouring _ (filling _ hγ).2.2.1)
        ((filling _ hγ).2.2.2.symm.trans (topPigments_lowerColouring _ _ _))).colourWeight /
      (filling _ hγ).2.2.1.colourWeight
  else 0

open Classical in
/-- The factor of a colouring of a foam out of a web in the weights of closed stacks: its weight
with a fixed filling below, and `0` where there is no filling. -/
noncomputable def upperWeight (G : FoamBetween Γ PlaneWeb.empty)
    (c₂ : Colouring N G.toFoam) : FractionRing (MvPolynomial (Fin N) ℤ) :=
  if hγ : IsFillable (G.bottomPigments c₂) then
    ((filling _ hγ).1.glueColouring G ((filling _ hγ).1.lowerColouring _ (filling _ hγ).2.2.1) c₂
      (filling _ hγ).2.2.2).colourWeight
  else 0

/-- A lower factor vanishes only without a filling. -/
theorem lowerWeight_ne_zero_iff (F : FoamBetween PlaneWeb.empty Γ)
    (c₁ : Colouring N F.toFoam) :
    lowerWeight F c₁ ≠ 0 ↔ IsFillable (F.topPigments c₁) := by
  unfold lowerWeight
  split_ifs with hγ
  · simp [hγ, Colouring.colourWeight_ne_zero]
  · simp [hγ]

/-- An upper factor vanishes only without a filling. -/
theorem upperWeight_ne_zero_iff (G : FoamBetween Γ PlaneWeb.empty)
    (c₂ : Colouring N G.toFoam) :
    upperWeight G c₂ ≠ 0 ↔ IsFillable (G.bottomPigments c₂) := by
  unfold upperWeight
  split_ifs with hγ
  · simp [hγ, Colouring.colourWeight_ne_zero]
  · simp [hγ]

/-- **Factorisation.**  The weight of a colouring of a stack is the product of the factors of its
two parts. -/
theorem colourWeight_stack (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween Γ PlaneWeb.empty) (c : Colouring N (F.stack G).toFoam) :
    c.colourWeight =
      lowerWeight F (F.lowerColouring G c) * upperWeight G (F.upperColouring G c) := by
  have hfill : IsFillable (F.topPigments (F.lowerColouring G c)) := ⟨F, G, c, rfl⟩
  have hfill' : IsFillable (G.bottomPigments (F.upperColouring G c)) :=
    F.topPigments_lowerColouring G c ▸ hfill
  have key : ∀ (γ : Fin Γ.numEdges → Finset (Fin N)) (hγ : IsFillable γ)
      (γ' : Fin Γ.numEdges → Finset (Fin N)) (hγ' : IsFillable γ') (_ : γ = γ')
      (e₁ : F.topPigments (F.lowerColouring G c) = (filling γ hγ).2.1.bottomPigments
        ((filling γ hγ).1.upperColouring _ (filling γ hγ).2.2.1))
      (e₂ : (filling γ' hγ').1.topPigments ((filling γ' hγ').1.lowerColouring _
        (filling γ' hγ').2.2.1) = G.bottomPigments (F.upperColouring G c)),
      c.colourWeight = (F.glueColouring _ _ _ e₁).colourWeight /
        (filling γ hγ).2.2.1.colourWeight *
          ((filling γ' hγ').1.glueColouring G _ _ e₂).colourWeight := by
    intro γ hγ γ' hγ' hγγ' e₁ e₂
    subst hγγ'
    rw [div_mul_eq_mul_div, eq_div_iff ((filling γ hγ).2.2.1.colourWeight_ne_zero)]
    exact SlabFoam.colourWeight_exchange (F := F.toSlab) (F' := (filling γ hγ).1.toSlab)
      (G := G.toSlab) (G' := (filling γ hγ).2.1.toSlab) (isClosed_stack F G) (isClosed_stack F _)
      (isClosed_stack _ G) (isClosed_stack _ _) (restrict_glueColouring _ _ _ _ e₁).1
      (restrict_glueColouring _ _ _ _ e₁).2 (restrict_glueColouring _ _ _ _ e₂).1
      (restrict_glueColouring _ _ _ _ e₂).2
  rw [lowerWeight, upperWeight, dif_pos hfill, dif_pos hfill']
  exact key _ hfill _ hfill' (F.topPigments_lowerColouring G c) _ _

open Classical in
/-- The colour vector of a foam into a web: over each colouring of the web, the sum of numerator
times lower factor. -/
noncomputable def colourVector (N : ℕ) (F : FoamBetween PlaneWeb.empty Γ)
    (γ : Fin Γ.numEdges → Finset (Fin N)) : FractionRing (MvPolynomial (Fin N) ℤ) :=
  ∑ c₁ ∈ Finset.univ.filter (fun c₁ : Colouring N F.toFoam => F.topPigments c₁ = γ),
    algebraMap (MvPolynomial (Fin N) ℤ) _ (F.numerator c₁) * lowerWeight F c₁

open Classical in
/-- The colour covector of a foam out of a web: over each colouring of the web, the sum of
numerator times upper factor. -/
noncomputable def colourCovector (N : ℕ) (G : FoamBetween Γ PlaneWeb.empty)
    (γ : Fin Γ.numEdges → Finset (Fin N)) : FractionRing (MvPolynomial (Fin N) ℤ) :=
  ∑ c₂ ∈ Finset.univ.filter (fun c₂ : Colouring N G.toFoam => G.bottomPigments c₂ = γ),
    algebraMap (MvPolynomial (Fin N) ℤ) _ (G.numerator c₂) * upperWeight G c₂

/-- A colour vector lives on the fillable colourings. -/
theorem colourVector_eq_zero (F : FoamBetween PlaneWeb.empty Γ)
    {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : ¬ IsFillable γ) :
    colourVector N F γ = 0 := by
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [not_not.1 fun hne => hγ ((Finset.mem_filter.1 hc).2 ▸ (lowerWeight_ne_zero_iff F c).1 hne),
    mul_zero]

/-- **Gluing.**  The evaluation of a stack is the sum over the colourings of the middle web of the
products of the colour vector below and the colour covector above. -/
theorem evaluation_stack_eq_sum (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween Γ PlaneWeb.empty) :
    (F.stack G).evaluation N = ∑ γ, colourVector N F γ * colourCovector N G γ := by
  classical
  set ι := algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
  let term : Colouring N F.toFoam × Colouring N G.toFoam →
      FractionRing (MvPolynomial (Fin N) ℤ) := fun p =>
    ι (F.numerator p.1) * lowerWeight F p.1 * (ι (G.numerator p.2) * upperWeight G p.2)
  have hval : ∀ c, (F.stack G).colourValue c =
      term (F.lowerColouring G c, F.upperColouring G c) := fun c => by
    show _ = ι _ * _ * (ι _ * _)
    rw [DecoratedFoam.colourValue_eq, numerator_stack, map_mul, colourWeight_stack F G c]
    ring
  have hsum : (F.stack G).evaluation N =
      ∑ p ∈ Finset.univ.filter (fun p : Colouring N F.toFoam × Colouring N G.toFoam =>
        F.topPigments p.1 = G.bottomPigments p.2), term p := by
    unfold DecoratedFoam.evaluation
    rw [Finset.sum_congr rfl fun c _ => hval c,
      Finset.sum_subtype (p := fun p : Colouring N F.toFoam × Colouring N G.toFoam =>
        F.topPigments p.1 = G.bottomPigments p.2) _ (by simp) term,
      ← (F.stackColouringEquiv G).sum_comp]
    rfl
  rw [hsum, ← Finset.sum_fiberwise _ (fun p => F.topPigments p.1)]
  refine Finset.sum_congr rfl fun γ _ => ?_
  unfold colourVector colourCovector
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr ?_ fun p _ => rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  exact ⟨fun hp => ⟨hp.2, hp.1.symm.trans hp.2⟩, fun hp => ⟨hp.1.trans hp.2.symm, hp.1⟩⟩

end FoamBetween

end GlFoam
