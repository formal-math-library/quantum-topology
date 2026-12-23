import Canon.Lemmas.ClassicalLanglands.Convolution.Order.Fields
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BigCell

/-!
# Double cosets of loops by cocharacters

Every loop of a connected reductive group is `a t^l b` for arcs `a`, `b` and exactly one dominant
cocharacter `l`; the value of `l` at another uniformiser differs from `t^l` by an arc.

## Main results

* `LanglandsTheory.existsUnique_isDominant_doubleCoset`: the Cartan decomposition.
* `LanglandsTheory.torusPoint_uniformiser`: a change of uniformiser.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ)

/-- The value of a cocharacter at the variable times a unit is `t^l` times an arc. -/
theorem torusPoint_uniformiser (l : Λ →+ ℤ) (u : (PowerSeries k)ˣ) {v : (LaurentSeries k)ˣ}
    (hv : (v : LaurentSeries k) =
      LaurentSeries.ofPowerSeriesAlgHom k k (PowerSeries.X * (u : PowerSeries k))) :
    torusPoint (P.cocharacterHom l : H →ₐ[k] LaurentPolynomial k)
        ((Units.coeHom _).comp (zpowersHom (LaurentSeries k)ˣ v)) =
      P.loopPoint l * ArcGroup.toLoopGroup k H k
        (torusPoint (P.cocharacterHom l : H →ₐ[k] LaurentPolynomial k)
          ((Units.coeHom _).comp (zpowersHom (PowerSeries k)ˣ u))) := by
  let φ := LaurentSeries.ofPowerSeriesAlgHom k k
  let t : Multiplicative ℤ →* LaurentSeries k :=
    { toFun := fun n => HahnSeries.single n.toAdd 1
      map_one' := by simp
      map_mul' := fun a b => by simp }
  have ht : P.loopPoint l =
      torusPoint (P.cocharacterHom l : H →ₐ[k] LaurentPolynomial k) t := rfl
  have he : (Units.coeHom _).comp (zpowersHom (LaurentSeries k)ˣ v) =
      t * (φ : PowerSeries k →* LaurentSeries k).comp
        ((Units.coeHom _).comp (zpowersHom (PowerSeries k)ˣ u)) := by
    refine MonoidHom.ext_mint ?_
    simp [hv, t, φ, LaurentSeries.ofPowerSeriesAlgHom, HahnSeries.ofPowerSeries_X]
  rw [ht, ArcGroup.toLoopGroup, pointsMap_torusPoint, ← torusPoint_mul, he]

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)]

/-- **The Cartan decomposition**: every loop lies in the double coset of exactly one dominant
cocharacter. -/
theorem existsUnique_isDominant_doubleCoset (hH : IsReductive k H) (g : LoopGroup k H k) :
    ∃! l : Λ →+ ℤ, P.IsDominant l ∧ ∃ a b : ArcGroup k H k,
      g = ArcGroup.toLoopGroup k H k a * P.loopPoint l * ArcGroup.toLoopGroup k H k b := by
  have := hH.1
  refine (existsUnique_congr fun l => and_congr_right fun _ => ?_).1
    (P.existsUnique_mem_arcOrbit hH (loopQuotientPoint k H (CommAlgCat.of k k) g))
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb⟩ := loopQuotientPoint_ground_eq_iff.1 ha
    exact ⟨a, b, by rw [hb]; group⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, loopQuotientPoint_ground_eq_iff.2 ⟨b, by group⟩⟩

end LanglandsTheory
