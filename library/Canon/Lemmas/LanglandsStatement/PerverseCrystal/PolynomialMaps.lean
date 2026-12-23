import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Charts
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Polynomial maps of affine spaces as points of de Rham prestacks

`n` polynomials in `m` variables give a map from affine `m`-space to affine `n`-space, and with it a
point of the de Rham prestack of affine `n`-space over the polynomial algebra in `m` variables.  Its
rational points over a rational point of affine `n`-space are the solutions of the equations.

## Main definitions and results

* `DerivedGeometry.polynomialPoint`, `DerivedGeometry.polynomialChart`: the map and its point;
* `DerivedGeometry.finite_fibres_iff`: its fibres on rational points.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k]

variable (k) in
/-- The polynomial algebra in `n` variables is discrete, smooth and integral of dimension `n`. -/
theorem polynomialAlgebra_variety (n : ℕ) :
    let A := CommDGAlgCat.ofAlgebra k (MvPolynomial (Fin n) k)
    (∀ m : ℤ, m ≠ 0 → Subsingleton (A.homologyModule m)) ∧ Algebra.Smooth k A.zeroHomology ∧
      IsDomain A.zeroHomology ∧ ringKrullDim A.zeroHomology = n := by
  let e := CommDGAlgCat.zeroHomologyOfAlgebraEquiv k (MvPolynomial (Fin n) k)
  have : Algebra.Smooth k (MvPolynomial (Fin n) k) := {}
  refine ⟨fun m hm => CommDGAlgCat.subsingleton_homologyModule_ofAlgebra k _ hm, .of_equiv e.symm,
    e.toMulEquiv.isDomain, ?_⟩
  rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv, MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]

variable [CharZero k] {m n : ℕ} (F : Fin n → MvPolynomial (Fin m) k)

/-- The map of affine spaces given by polynomials, as a point of affine space. -/
def polynomialPoint : (affineSpacePrestack k n).obj :=
  ⟨affineSpaceRing k m, CommAlgCat.ofHom ((affineSpaceRingEquiv k m).symm.toAlgHom.comp
    ((MvPolynomial.aeval F).comp (affineSpaceRingEquiv k n).toAlgHom))⟩

/-- The map of affine spaces given by polynomials, as a point of the de Rham prestack. -/
def polynomialChart :
    (Prestack.dgPoints (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(⟨(ComposableArrows.mk₀ (polynomialPoint F),
        (toAnimated k).app _ (affineSpaceAlgebra k m)), ComposableArrows.ext₀ rfl⟩,
      affineSpaceAlgebra k m), rfl⟩

/-- The solutions of the equations `F = v`. -/
abbrev solutions (v : Fin n → k) : Set (Fin m → k) :=
  {w | ∀ i, MvPolynomial.eval w (F i) = v i}

/-- Maps out of the algebra of affine space are given by the values of the coordinates. -/
theorem affineSpaceRing_hom_ext {R : CommAlgCat.{u} k} {f g : affineSpaceRing k n ⟶ R}
    (h : ∀ i, f.hom ((affineSpaceRingEquiv k n).symm (MvPolynomial.X i)) =
      g.hom ((affineSpaceRingEquiv k n).symm (MvPolynomial.X i))) : f = g := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  have := MvPolynomial.algHom_ext (f := f.hom.comp (affineSpaceRingEquiv k n).symm.toAlgHom)
    (g := g.hom.comp (affineSpaceRingEquiv k n).symm.toAlgHom) h
  have hx := AlgHom.congr_fun this (affineSpaceRingEquiv k n x)
  change f.hom ((affineSpaceRingEquiv k n).symm _) = g.hom ((affineSpaceRingEquiv k n).symm _) at hx
  rwa [AlgEquiv.symm_apply_apply] at hx

/-- A coordinate of the map. -/
theorem polynomialPoint_coordinate (i : Fin n) :
    (polynomialPoint F).2.hom ((affineSpaceRingEquiv k n).symm (MvPolynomial.X i)) =
      (affineSpaceRingEquiv k m).symm (F i) := by
  change (affineSpaceRingEquiv k m).symm (MvPolynomial.aeval F
    (affineSpaceRingEquiv k n ((affineSpaceRingEquiv k n).symm _))) = _
  rw [AlgEquiv.apply_symm_apply, MvPolynomial.aeval_X]

/-- A solution is a rational point over the right-hand side. -/
def solutionHom {v : Fin n → k} {s : Fin m → k} (hs : s ∈ solutions F v) :
    polynomialPoint F ⟶ affineSpaceRationalPoint k n v :=
  CategoryOfElements.homMk _ _ (CommAlgCat.ofHom
    ((MvPolynomial.aeval s).comp (affineSpaceRingEquiv k m).toAlgHom)) <|
    affineSpaceRing_hom_ext fun i => by
      change MvPolynomial.aeval s (affineSpaceRingEquiv k m
        ((polynomialPoint F).2.hom ((affineSpaceRingEquiv k n).symm (MvPolynomial.X i)))) =
        MvPolynomial.aeval v (affineSpaceRingEquiv k n ((affineSpaceRingEquiv k n).symm _))
      rw [polynomialPoint_coordinate, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
        MvPolynomial.aeval_X]
      exact hs i

/-- Different solutions are different points. -/
theorem solutionHom_injective {v : Fin n → k} {s s' : Fin m → k} (hs : s ∈ solutions F v)
    (hs' : s' ∈ solutions F v) (h : (solutionHom F hs).1 = (solutionHom F hs').1) : s = s' :=
  funext fun i => by
    have h1 := congrArg (fun f : affineSpaceRing k m ⟶ CommAlgCat.of k k =>
      f.hom ((affineSpaceRingEquiv k m).symm (MvPolynomial.X i))) h
    have h2 (w : Fin m → k) : MvPolynomial.aeval w (affineSpaceRingEquiv k m
        ((affineSpaceRingEquiv k m).symm (MvPolynomial.X i))) = w i := by
      rw [AlgEquiv.apply_symm_apply, MvPolynomial.aeval_X]
    exact (h2 s).symm.trans (h1.trans (h2 s'))

/-- **The fibres of a polynomial map on rational points are the sets of solutions.** -/
theorem finite_fibres_iff :
    (∀ b : (affineSpacePrestack k n).obj,
      Nonempty ((affineSpacePrestack k n).p.obj b ≅ CommAlgCat.of k k) →
      Finite {f : (affineSpacePrestack k n).p.obj (polynomialPoint F) ⟶
        (affineSpacePrestack k n).p.obj b //
          ∃ φ : polynomialPoint F ⟶ b, (affineSpacePrestack k n).p.map φ = f}) ↔
      ∀ v, (solutions F v).Finite := by
  refine ⟨fun h v => ?_, fun h b ⟨j⟩ => ?_⟩
  · have := h (affineSpaceRationalPoint k n v) ⟨Iso.refl _⟩
    suffices Finite (solutions F v) from Set.toFinite _
    exact Finite.of_injective (fun s : solutions F v => (⟨_, solutionHom F s.2, rfl⟩ :
        {f : (affineSpacePrestack k n).p.obj (polynomialPoint F) ⟶
          (affineSpacePrestack k n).p.obj (affineSpaceRationalPoint k n v) //
            ∃ φ, (affineSpacePrestack k n).p.map φ = f}))
      fun s s' hs => by
        have h1 := congrArg Subtype.val hs
        exact Subtype.ext (solutionHom_injective F s.2 s'.2 h1)
  · let v : Fin n → k := fun i =>
      j.hom.hom (b.2.hom ((affineSpaceRingEquiv k n).symm (MvPolynomial.X i)))
    have := (h v).to_subtype
    refine Finite.of_injective (β := solutions F v) (fun f => ⟨fun i =>
      j.hom.hom (f.1.hom ((affineSpaceRingEquiv k m).symm (MvPolynomial.X i))), fun i => ?_⟩)
      fun f g hfg => Subtype.ext (affineSpaceRing_hom_ext fun i => ?_)
    · obtain ⟨φ, hφ⟩ := f.2
      have hb : b.2.hom ((affineSpaceRingEquiv k n).symm (MvPolynomial.X i)) =
          f.1.hom ((affineSpaceRingEquiv k m).symm (F i)) := by
        rw [← φ.2, ← hφ]
        exact congrArg φ.1.hom (polynomialPoint_coordinate F i)
      have he := MvPolynomial.algHom_ext
        (f := (MvPolynomial.aeval fun i => j.hom.hom (f.1.hom
          ((affineSpaceRingEquiv k m).symm (MvPolynomial.X i))) : MvPolynomial (Fin m) k →ₐ[k] k))
        (g := (j.hom.hom.comp f.1.hom).comp (affineSpaceRingEquiv k m).symm.toAlgHom)
        fun i => MvPolynomial.aeval_X _ _
      exact (AlgHom.congr_fun he (F i)).trans (congrArg j.hom.hom hb.symm)
    · exact (CommAlgCat.algEquivOfIso j).injective (congrFun (congrArg Subtype.val hfg) i)

end DerivedGeometry

end
