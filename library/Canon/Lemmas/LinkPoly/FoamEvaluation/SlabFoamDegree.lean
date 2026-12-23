/-
The degree of the colour matrix of a slab foam.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamMatrix
import Canon.Lemmas.LinkPoly.FoamEvaluation.DegreeHomogeneous
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralLattice

/-!
# The degree of a slab foam

The weight of a colouring of a closed stack is a rational function of degree minus half the sum of
the Euler characteristics of its bichrome surfaces, and these add up over the parts.  So if twice
the degree of the numerator less that sum is the same number `d` on every colouring of a slab
foam, its colour matrix takes homogeneous vectors and covectors to symmetric polynomials of their
degree plus `d`.

* `GlFoam.SlabFoam.HasWeightDegree`: the condition, closed under stacking.
* `GlFoam.SlabFoam.exists_isSymDegree`: the degree of vector times matrix times covector.
* `GlFoam.StateSpace.matrixMap_slab_mem_part`: the map of the matrix shifts the degree by `d`.
-/

namespace GlFoam

open Triangulation MvPolynomial

namespace DecoratedFoam

variable {α : Type} [DecidableEq α] {N : ℕ} (F : DecoratedFoam α)

/-- With homogeneous decorations every numerator is homogeneous of the sum of their degrees. -/
theorem numerator_isHomogeneous (hh : F.IsHomogeneous) (c : Colouring N F.toFoam) :
    (F.numerator c).IsHomogeneous (∑ᶠ f, (F.decoration f).1.totalDegree) := by
  let : Fintype (Facet F.vertex) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  unfold numerator
  refine MvPolynomial.IsHomogeneous.prod _ _ _ fun f _ => ?_
  obtain ⟨d, hd⟩ := hh f
  by_cases h0 : (F.decoration f).1 = 0
  · rw [h0, map_zero]; exact isHomogeneous_zero _ _ _
  · rw [hd.totalDegree h0]
    exact hd.rename_isHomogeneous

end DecoratedFoam

/-- The weight of a colouring of a closed foam has degree minus half the sum of the Euler
characteristics of its bichrome surfaces. -/
theorem Colouring.hasDegree_colourWeight {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α}
    (hF : F.IsClosed) (c : Colouring N F) :
    ∃ m, 2 * m = -∑ p ∈ pigmentPairs N, eulerChar F.vertex (c.bichrome p.1 p.2) ∧
      HasDegree (c.colourWeight) m := by
  refine ⟨-∑ p ∈ pigmentPairs N, eulerChar F.vertex (c.bichrome p.1 p.2) / 2, ?_, ?_⟩
  · rw [mul_neg, Finset.mul_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun p _ => ?_)
    exact Int.two_mul_ediv_two_of_even (c.even_eulerChar_bichrome hF _ _)
  have hsign : HasDegree ((-1 : FractionRing (MvPolynomial (Fin N) ℤ)) ^ c.sign) 0 := by
    have h1 : (1 : MvPolynomial (Fin N) ℤ).IsHomogeneous 0 := isHomogeneous_one _ _
    rcases Int.even_or_odd (c.sign) with e | e
    · rw [e.neg_one_zpow]
      simpa using hasDegree_algebraMap h1
    · rw [e.neg_one_zpow]
      simpa using hasDegree_algebraMap h1.neg
  unfold Colouring.colourWeight
  rw [div_eq_mul_inv,
    ← zero_add (-∑ p ∈ pigmentPairs N, eulerChar F.vertex (c.bichrome p.1 p.2) / 2)]
  refine hsign.mul ?_
  rw [Colouring.denominator, ← Finset.prod_inv_distrib, ← Finset.sum_neg_distrib]
  refine HasDegree.prod _ fun p hp => ?_
  rw [← zpow_neg]
  exact hasDegree_zpow_diagonal (Finset.mem_filter.1 hp).2.ne _

namespace FoamBetween

variable {Γ : PlaneWeb} {N : ℕ}

/-- The bichrome surfaces of a foam into a web, on a colouring that can be filled. -/
theorem sum_eulerChar_bichrome_of_top (F : FoamBetween PlaneWeb.empty Γ)
    (x : Colouring N F.toFoam) (hx : IsFillable (F.topPigments x)) :
    ∑ p ∈ pigmentPairs N, eulerChar F.vertex (x.bichrome p.1 p.2) = -F.toFoam.degree N := by
  obtain ⟨F₁, G, c₁, e₁⟩ := hx
  have e : F.topPigments x = G.bottomPigments (F₁.upperColouring G c₁) := by
    rw [← e₁, topPigments_lowerColouring]
  have k := sum_eulerChar_bichrome_lower F G (F.glueColouring G x _ e)
  rwa [(restrict_glueColouring F G x _ e).1] at k

/-- The bichrome surfaces of a foam out of a web, on a colouring that can be filled. -/
theorem sum_eulerChar_bichrome_of_bottom (G : FoamBetween Γ PlaneWeb.empty)
    (z : Colouring N G.toFoam) (hz : IsFillable (G.bottomPigments z)) :
    ∑ p ∈ pigmentPairs N, eulerChar G.vertex (z.bichrome p.1 p.2) = -G.toFoam.degree N := by
  obtain ⟨F, G₀, c₀, e⟩ := id hz
  have k₀ := sum_eulerChar_bichrome_lower F G₀ c₀
  set c := F.glueColouring G (F.lowerColouring G₀ c₀) z e
  have k := c.sum_eulerChar_bichrome (isClosed_stack F G)
  rw [stack_degree] at k
  obtain ⟨hl, hr⟩ := restrict_glueColouring F G (F.lowerColouring G₀ c₀) z e
  have hadd : ∀ p : Fin N × Fin N, eulerChar (F.stack G).vertex (c.bichrome p.1 p.2) =
      eulerChar F.vertex ((F.lowerColouring G₀ c₀).bichrome p.1 p.2) +
        eulerChar G.vertex (z.bichrome p.1 p.2) := fun p => by
    rw [F.eulerChar_bichrome_stack G, hl, hr,
      PlaneWeb.eulerOf_bichrome (F.isColouring_topPigments _), sub_zero]
  rw [Finset.sum_congr rfl fun p _ => hadd p, Finset.sum_add_distrib, k₀] at k
  linarith

end FoamBetween

namespace SlabFoam

variable {Γ Γ' Γ'' : PlaneWeb} {N : ℕ}

/-- On every colouring twice the degree of the numerator less the Euler characteristics of the
bichrome surfaces is `d`. -/
def HasWeightDegree (N : ℕ) (W : SlabFoam Γ Γ') (d : ℤ) : Prop :=
  ∀ y : Colouring N W.toFoam, ∃ a : ℕ, (W.numerator y).IsHomogeneous a ∧
    2 * (a : ℤ) - ∑ p ∈ pigmentPairs N, eulerChar W.vertex (y.bichrome p.1 p.2) = d

/-- The Euler characteristics of the bichrome surfaces of a stack add up. -/
theorem sum_eulerChar_bichrome_stack {Γ₀ Γ₁ Γ₂ : PlaneWeb} (F : SlabFoam Γ₀ Γ₁)
    (G : SlabFoam Γ₁ Γ₂) (c : Colouring N (F.stack G).toFoam) :
    ∑ p ∈ pigmentPairs N, eulerChar (F.stack G).vertex (c.bichrome p.1 p.2) =
      ∑ p ∈ pigmentPairs N, eulerChar F.vertex ((F.lowerColouring G c).bichrome p.1 p.2) +
        ∑ p ∈ pigmentPairs N, eulerChar G.vertex ((F.upperColouring G c).bichrome p.1 p.2) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [F.eulerChar_bichrome_stack G,
    PlaneWeb.eulerOf_bichrome (F.isColouring_topPigments _), sub_zero]

/-- Degrees add up under stacking. -/
theorem HasWeightDegree.stack {W : SlabFoam Γ Γ'} {W' : SlabFoam Γ' Γ''} {d d' : ℤ}
    (hW : HasWeightDegree N W d) (hW' : HasWeightDegree N W' d') :
    HasWeightDegree N (W.stack W') (d + d') := fun c => by
  obtain ⟨a, ha, e⟩ := hW (W.lowerColouring W' c)
  obtain ⟨a', ha', e'⟩ := hW' (W.upperColouring W' c)
  refine ⟨a + a', ?_, ?_⟩
  · rw [numerator_stack]
    exact ha.mul ha'
  · rw [sum_eulerChar_bichrome_stack]
    push_cast
    linarith

/-- **Degree.**  Between homogeneous foams the colour matrix of a slab foam of weight degree `d`
gives a symmetric polynomial of their degrees plus `d`. -/
theorem exists_isSymDegree {W : SlabFoam Γ Γ'} {d : ℤ} (hW : HasWeightDegree N W d)
    (F : FoamBetween PlaneWeb.empty Γ) (G : FoamBetween Γ' PlaneWeb.empty)
    (hF : F.toDecoratedFoam.IsHomogeneous) (hG : G.toDecoratedFoam.IsHomogeneous)
    (hΓ : ∀ γ : Fin Γ.numEdges → Finset (Fin N), Γ.IsColouring γ → FoamBetween.IsFillable γ)
    (hΓ' : ∀ γ : Fin Γ'.numEdges → Finset (Fin N), Γ'.IsColouring γ → FoamBetween.IsFillable γ) :
    ∃ p : SymPoly N ℤ,
      algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) p =
          Matrix.vecMul (FoamBetween.colourVector N F) (colourMatrix N W) ⬝ᵥ
            FoamBetween.colourCovector N G ∧
        IsSymDegree p (F.toDecoratedFoam.degree N + d + G.toDecoratedFoam.degree N) := by
  set K := (F.toSlab.stack W).stack G.toSlab
  refine ⟨K.toDecoratedFoam.integralValue N, algebraMap_integralValue_stack_stack F W G hΓ hΓ',
    fun s hs => ?_⟩
  have hcl : K.toFoam.IsClosed := isClosed_of_empty _
  have hdeg : ∀ c : Colouring N K.toFoam, ∃ m,
      2 * m = F.toDecoratedFoam.degree N + d + G.toDecoratedFoam.degree N ∧
        HasDegree (K.toDecoratedFoam.colourValue c) m := by
    intro c
    set p := (F.toSlab.stack W).lowerColouring G.toSlab c
    set x := F.toSlab.lowerColouring W p
    set y := F.toSlab.upperColouring W p
    set z := (F.toSlab.stack W).upperColouring G.toSlab c
    have hx : FoamBetween.IsFillable (F.topPigments x) :=
      hΓ _ (F.isColouring_topPigments x)
    have hz : FoamBetween.IsFillable (G.bottomPigments z) :=
      hΓ' _ (G.isColouring_bottomPigments z)
    have kx := FoamBetween.sum_eulerChar_bichrome_of_top F x hx
    have kz := FoamBetween.sum_eulerChar_bichrome_of_bottom G z hz
    obtain ⟨a, ha, ea⟩ := hW y
    obtain ⟨m, hm, hmw⟩ := c.hasDegree_colourWeight hcl
    have hn : (K.numerator c).IsHomogeneous
        ((∑ᶠ f, (F.decoration f).1.totalDegree) + a + ∑ᶠ f, (G.decoration f).1.totalDegree) := by
      erw [numerator_stack, numerator_stack]
      exact ((F.toDecoratedFoam.numerator_isHomogeneous hF x).mul ha).mul
        (G.toDecoratedFoam.numerator_isHomogeneous hG z)
    refine ⟨_, ?_, by
      rw [DecoratedFoam.colourValue_eq]
      exact (hasDegree_algebraMap hn).mul hmw⟩
    rw [sum_eulerChar_bichrome_stack, sum_eulerChar_bichrome_stack] at hm
    change 2 * m = -(_ + _ + _) at hm
    let : Fintype (Facet F.vertex) := Fintype.ofFinite _
    let : Fintype (Facet G.vertex) := Fintype.ofFinite _
    simp only [DecoratedFoam.degree, finsum_eq_sum_of_fintype, Nat.cast_add, Nat.cast_sum,
      ← Finset.mul_sum]
    linarith
  have hp := algebraMap_integralValue_stack_stack F W G hΓ hΓ'
  rw [← evaluation_stack_stack F W G hΓ hΓ'] at hp
  rcases isEmpty_or_nonempty (Colouring N K.toFoam) with hC | ⟨⟨c₀⟩⟩
  · rw [show K.evaluation N = 0 by
      unfold DecoratedFoam.evaluation; rw [Finset.univ_eq_empty, Finset.sum_empty]] at hp
    rw [IsFractionRing.injective (MvPolynomial (Fin N) ℤ)
      (FractionRing (MvPolynomial (Fin N) ℤ)) (hp.trans (map_zero _).symm), support_zero] at hs
    exact absurd hs (Finset.notMem_empty s)
  obtain ⟨m, hm, -⟩ := hdeg c₀
  have key : HasDegree (K.evaluation N) m := HasDegree.sum _ fun c _ => by
    obtain ⟨m', hm', hc⟩ := hdeg c
    rwa [show m = m' by omega]
  rw [← hp] at key
  rw [key.degree_eq_of_mem_support hs, hm]

end SlabFoam

namespace StateSpace

variable {Γ Γ' : PlaneWeb} {N : ℕ}

/-- The map of the colour matrix of a slab foam of weight degree `d` shifts the degree by `d`. -/
theorem matrixMap_slab_mem_part (h : CovectorsSeparate N Γ) {W : SlabFoam Γ Γ'} {d : ℤ}
    (hW : SlabFoam.HasWeightDegree N W d)
    (hΓ : ∀ γ : Fin Γ.numEdges → Finset (Fin N), Γ.IsColouring γ → FoamBetween.IsFillable γ)
    (hΓ' : ∀ γ : Fin Γ'.numEdges → Finset (Fin N), Γ'.IsColouring γ → FoamBetween.IsFillable γ)
    (hM : CarriesLattice (SlabFoam.colourMatrix N W)) {j : ℤ} {x : StateSpace N ℤ Γ}
    (hx : x ∈ part N ℤ Γ j) :
    matrixMap h (SlabFoam.colourMatrix N W) hM x ∈ part N ℤ Γ' (j + d) :=
  matrixMap_mem_part h hM (fun F G hF hG => SlabFoam.exists_isSymDegree hW F G hF hG hΓ hΓ') hx

end StateSpace

end GlFoam
