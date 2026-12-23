/-
The braided matrix model realises its R-symbols, and the symbols of a unital realisation in a
braided category are coherent fusion data with hexagons: every such system of symbols is the
system of symbols of a braided matrix model.
-/
import Canon.Lemmas.FSymbol.Braided
import Canon.Lemmas.FusionMat.Braiding
import Canon.Lemmas.FusionMat.Monoidal
import Canon.Lemmas.FusionMat.Realization

/-!
# The symbols of the braided matrix model

* `FusionMat.realization_rSymbol`: the R-symbols of the canonical realisation of the braided
  matrix model are, on the admissible labels, the R-symbols that the braiding was built from.
* `FusionMat.exists_braided_realization`: coherent fusion data `(N, F, G, e)` with symmetric
  rules and R-symbols `R`, `R'` that are inverse to each other, satisfy the hexagon equation
  and vanish outside the admissible labels are the symbols of a generating unital realisation
  in a braided linear monoidal category with finite direct sums.
* `FSymbol.Realization.IsUnital.coherent`: the F-symbols of a unital realisation, their
  inverses and the unit label are coherent fusion data.
-/

universe u v w u₁

open CategoryTheory MonoidalCategory Limits

namespace FusionMat

open scoped Classical

attribute [local instance] Obj.fintype

variable {k : Type v} [CommRing k] {S : Type u} [Fintype S] [DecidableEq S]
  {N : S → S → S → Prop} [∀ s t u, Decidable (N s t u)] {F G : S → S → S → S → S → S → k} {e : S}
  (h : Coherent N F G e) (hN : SymmFusion N) {R R' : S → S → S → k}
  (hR : FSymbol.IsInverseBraiding N R R') (hH : FSymbol.HexagonForward F R)
  (hH' : FSymbol.HexagonForward F R')

/-- The R-symbols of the braided matrix model, read off its braiding in the bases of the fusion
channels, are the R-symbols it was built from on the admissible labels, and zero elsewhere. -/
theorem realization_rSymbol (s t u : S) :
    letI := monoidalCategory N F G e h
    letI := braidedCategory h hN hR hH hH'
    (realization h).rSymbol s t u = if N s t u then R s t u else 0 := by
  let _ := monoidalCategory N F G e h
  let _ := braidedCategory h hN hR hH hH'
  have h1 : (realization h).v s t u ≫ (β_ ((realization h).X s) ((realization h).X t)).hom =
      R s t u • (realization h).v t s u := vec_braidHom hN R s t u
  rw [FSymbol.Realization.rSymbol, ← Category.assoc, h1, Linear.smul_comp,
    FSymbol.Realization.coeff_smul]
  by_cases hc : N s t u
  · rw [if_pos hc, (realization h).v_w t s u (hN s t u hc), FSymbol.Realization.coeff_id,
      mul_one]
  · rw [if_neg hc, (realization h).v_eq_zero t s u (fun h' => hc (hN t s u h')), zero_comp,
      FSymbol.Realization.coeff_zero, mul_zero]

include h hN hR hH hH' in
/-- **Fusion data with hexagons are the symbols of a braided category.**  Coherent fusion data
`(N, F, G, e)` with symmetric fusion rules, together with R-symbols `R` and `R'` that are
inverse to each other, satisfy the hexagon equation and vanish outside the admissible labels,
are realised: there is a braided linear monoidal category with finite direct sums, generated
by a unital realisation of `N` with unit label `e` whose F-symbols are `F` and whose R-symbols
are `R`. -/
theorem exists_braided_realization (hR0 : ∀ s t u, ¬N s t u → R s t u = 0) :
    ∃ (P : Type (u + 1)) (_ : Category.{max u v} P) (_ : Preadditive P) (_ : Linear k P)
      (_ : MonoidalCategory P) (_ : MonoidalPreadditive P) (_ : MonoidalLinear k P)
      (_ : BraidedCategory P) (_ : HasFiniteBiproducts P) (Q : FSymbol.Realization k P N)
      (ε : 𝟙_ P ≅ Q.X e), Q.IsUnital e ε ∧ Q.Generates ∧ Q.fSymbol = F ∧ Q.rSymbol = R := by
  let _ := monoidalCategory N F G e h
  let _ := monoidalPreadditiveB N F G e h
  let _ := monoidalLinear N F G e h
  let _ := braidedCategory h hN hR hH hH'
  refine ⟨Obj k S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hasFiniteBiproducts, realization h, Iso.refl _,
    realization_isUnital h, realization_generates h, realization_fSymbol h, ?_⟩
  funext s t u
  rw [realization_rSymbol h hN hR hH hH']
  split_ifs with hc
  · rfl
  · exact (hR0 s t u hc).symm

end FusionMat

namespace FSymbol.Realization

variable {k : Type w} [CommRing k] {C : Type u₁} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {S : Type u} [Fintype S] [DecidableEq S] {N : S → S → S → Prop}
  [∀ s t u, Decidable (N s t u)] {R : Realization k C N} {e : S} {ε : 𝟙_ C ≅ R.X e}

/-- The F-symbols of a unital realisation, their inverses and the unit label are coherent
fusion data: they define a matrix model. -/
theorem IsUnital.coherent (hu : R.IsUnital e ε) :
    FusionMat.Coherent N R.fSymbol R.fSymbolInv e :=
  ⟨R.fSymbol_supported, R.fSymbol_pentagon, R.fSymbol_isInverse, R.fSymbol_normalized hu,
    hu.fusion_left, hu.fusion_right⟩

end FSymbol.Realization
