import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.DG.ZeroHomologyMap
import Canon.Lemmas.DerivedGeometry.RanContractible.Resolution
import Canon.Lemmas.DerivedGeometry.ReducedPoints.StageSemifree

/-!
# The semifree algebra of two elements with nilpotent difference

The Koszul algebra of `k[t, e]` on the `m`th power of `e` is semifree, maps to every algebra with
a cycle `a` and a cycle `n` whose class has vanishing `m`th power, and has as classes of degree
zero those of polynomials in `t` and `e`, modulo `e ^ m`.

## Main definitions and results

* `LanglandsStatement.displacementAlgebra k m`, with `displacementCycle k m` from `k[t, e]`;
* `LanglandsStatement.exists_displacementHom`: the maps out of it;
* `LanglandsStatement.injective_zeroHomologyMap_of_displacement`: detection of classes.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry CommDGAlgCat

namespace LanglandsStatement

variable (k : Type u) [CommRing k] (m : ℕ)

/-- The polynomial ring in an element and a displacement. -/
abbrev displacementPolynomials : Type u := MvPolynomial (Fin 2) k

/-- The cycle `e ^ m`. -/
abbrev displacementPower : zeroCycles (ofAlgebra k (displacementPolynomials k)) :=
  toZeroCyclesOfAlgebra k (AlgHom.id k _) ((MvPolynomial.X 1 : displacementPolynomials k) ^ m)

/-- The Koszul algebra of `e ^ m` on `k[t, e]`. -/
abbrev displacementAlgebra : CommDGAlgCat.{u} k :=
  adjoinOdd (displacementPower k m)

/-- It is semifree. -/
theorem isSemifree_displacementAlgebra [Algebra ℚ k] :
    IsSemifree (displacementAlgebra k m) :=
  (isSemifree_ofAlgebra_mvPolynomial k 2).adjoinOdd _

/-- The polynomials as cycles. -/
def displacementCycle : displacementPolynomials k →ₐ[k] zeroCycles (displacementAlgebra k m) :=
  (zeroCyclesMap (toAdjoinOdd (displacementPower k m))).comp
    (toZeroCyclesOfAlgebra k (AlgHom.id k _))

variable {k m}

/-- Cycles `a` and `n`, the class of `n` killed by the `m`th power, receive a map from it. -/
theorem exists_displacementHom [Algebra ℚ k] {R : CommDGAlgCat.{u} k} (a n : zeroCycles R)
    (hn : toZeroHomology R n ^ m = 0) :
    ∃ f : displacementAlgebra k m ⟶ R, (zeroCyclesMap f).comp (displacementCycle k m) =
      MvPolynomial.aeval ![a, n] := by
  obtain ⟨b, hb, hd⟩ : n ^ m ∈ zeroBoundaries R := by
    refine (Ideal.Quotient.eq_zero_iff_mem (I := zeroBoundaries R)).1 ?_
    exact (map_pow (toZeroHomology R) n m).trans hn
  let g : ofAlgebra k (displacementPolynomials k) ⟶ R :=
    ofZeroCyclesHom (MvPolynomial.aeval ![a, n])
  obtain ⟨f, hf, -⟩ := exists_desc_adjoinOdd (displacementPower k m) g ⟨b, hb⟩ (hd.trans (by
    show ((n ^ m : zeroCycles R) : R.obj.carrier) = ((MvPolynomial.aeval ![a, n]
      ((MvPolynomial.X 1 : displacementPolynomials k) ^ m) : zeroCycles R) : R.obj.carrier)
    rw [map_pow, MvPolynomial.aeval_X]
    rfl))
  refine ⟨f, AlgHom.ext fun p => Subtype.ext ?_⟩
  exact congrArg (fun h : ofAlgebra k (displacementPolynomials k) ⟶ R => h.hom.toAlgHom p) hf

/-- Its classes of degree zero are those of polynomials. -/
theorem surjective_displacementClass :
    Function.Surjective fun p =>
      toZeroHomology (displacementAlgebra k m) (displacementCycle k m p) := by
  intro c
  obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.Quotient.mk_surjective (I := zeroBoundaries _) c
  obtain ⟨a, a'⟩ : OddExtension (ofAlgebra k (displacementPolynomials k)) := x
  obtain ⟨h₁, h₂⟩ := OddExtension.mem_deg.1 hx.1
  obtain rfl : a' = 0 := eq_zero_of_mem_degreeZeroDeg (k := k) (by norm_num) h₂
  exact ⟨a, rfl⟩

/-- A map that kills only the multiples of `e ^ m` among the polynomials is injective on classes
of degree zero. -/
theorem injective_zeroHomologyMap_of_displacement {R : CommDGAlgCat.{u} k}
    (f : displacementAlgebra k m ⟶ R)
    (hf : ∀ p, toZeroHomology R (zeroCyclesMap f (displacementCycle k m p)) = 0 →
      (MvPolynomial.X 1 : displacementPolynomials k) ^ m ∣ p) :
    Function.Injective (zeroHomologyMap f) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  obtain ⟨p, rfl⟩ := surjective_displacementClass c
  obtain ⟨q, rfl⟩ := hf p hc
  show toZeroHomology _ (displacementCycle k m (_ * q)) = 0
  rw [map_mul, map_mul]
  refine (congrArg (· * _) ?_).trans (zero_mul _)
  refine (Ideal.Quotient.eq_zero_iff_mem (I := zeroBoundaries _)).2 ?_
  exact ⟨oddGenerator _, oddGenerator_mem _, d_oddGenerator _⟩

end LanglandsStatement

end
