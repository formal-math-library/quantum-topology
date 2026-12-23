import Canon.Lemmas.DerivedGeometry.DGModule.SurjectiveBaseChange
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.AffinePoints
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.DeltaCrystal
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.PointHeart
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.QuasiFiniteBounds

/-!
# Charts of affine space

Smooth charts of affine space are quasi-finite over it, so a bound on the homology of the module of
a crystal there gives bounds at all charts: a crystal on affine `n`-space is coconnective for the
perverse t-structure exactly when its module has no homology in degrees above `-n`.

## Main results

* `DerivedGeometry.homologyVanishes_of_toHomologyAlgebra`: modules over resolutions.
* `LanglandsStatement.mem_perverseCoconnective_affineSpace_iff`: coconnective crystals.
-/

universe u

open CategoryTheory CommDGAlgCat Opposite Simplicial

noncomputable section

/-- Maps out of polynomials have finite fibres when finitely many points have given coordinates. -/
theorem MvPolynomial.finite_fibre {k A B σ : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (e : B ≃ₐ[k] A) {f : MvPolynomial σ k →ₐ[k] B} {c : σ → A}
    (hc : ∀ i, c i = e (f (X i))) {g : MvPolynomial σ k →ₐ[k] k}
    (_ : Finite {x : A →ₐ[k] k // ∀ i, x (c i) = g (X i)}) :
    Finite {x : B →ₐ[k] k // x.comp f = g} :=
  Finite.of_injective (β := {x : A →ₐ[k] k // ∀ i, x (c i) = g (X i)})
    (fun x => ⟨x.1.comp e.symm.toAlgHom, fun i => by simp [hc, ← x.2]⟩)
    fun x y h => Subtype.ext ((AlgHom.cancel_right e.symm.surjective).1 (congrArg Subtype.val h))

namespace DerivedGeometry

open DGModule

/-- Over a connective algebra without higher homology a module has no homology in a degree where
its base change to the homology in degree zero has none. -/
theorem homologyVanishes_of_toHomologyAlgebra {k : Type u} [CommRing k] {S : CommDGAlgCat.{u} k}
    (hS : ∀ i : ℤ, i < 0 → ∀ a ∈ S.obj.deg i, a = 0)
    (hd : ∀ q ≠ 0, Subsingleton (S.homologyModule q)) (M : SemifreeModule S.obj) {n : ℤ}
    (h : (M.baseChange (toHomologyAlgebra hS).hom).toDGModule.HomologyVanishes n) :
    M.toDGModule.HomologyVanishes n := by
  refine .of_injOn (toBaseChangeHom (toHomologyAlgebra hS).hom M)
    ((isAcyclicSurjection_toBaseChangeHom_of_kernel (toHomologyAlgebra hS).hom
      (exists_toHomologyAlgebra_eq hS) (fun m a ha h₀ hda => ?_) M).quasiIsomorphisms n).2 h
  rcases lt_trichotomy (m - 1) 0 with hm | hm | hm
  · exact ⟨0, zero_mem _, map_zero _, by rw [map_zero, hS _ hm a ha]⟩
  · obtain rfl : m = 1 := by omega
    obtain ⟨c, hc, e⟩ := exists_primitive_of_toHomologyAlgebra_eq_zero hS (by simpa using ha) h₀
    exact ⟨c, hc, toHomologyAlgebra_of_pos hS one_pos hc, e⟩
  · have := hd _ hm.ne'
    obtain ⟨c, hc, e⟩ := (toHomologyModule_eq_zero_iff ⟨a, ha, hda⟩).1 (Subsingleton.elim _ _)
    rw [sub_add_cancel] at hc
    exact ⟨c, hc, toHomologyAlgebra_of_pos hS (by omega) hc, e⟩

/-- The algebra of the point of a map is the reduced homology. -/
theorem pointAlgebraEquiv_pointOfMap {k : Type u} [Field k] [CharZero k] {n : ℕ}
    {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (p : (polynomialDGAlgebra k n).1 ⟶ S.1)
    [IsReduced (algebraOf ((Prestack.dgPoints.algebra (affineSpacePrestack k n).deRham).app _
      (pointOfMap p))).1.zeroHomology] (a : zeroCycles S.1) :
    pointAlgebraEquiv _ (pointOfMap p) (CommDGAlgCat.toZeroHomology S.1 a) =
      toReducedComponents S a := by
  unfold pointAlgebraEquiv
  rfl

end DerivedGeometry

namespace LanglandsStatement

open DerivedGeometry Prestack ClassicalPrestack

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {n : ℕ}
  {F : (QCoh (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌}

/-- **A crystal on affine `n`-space is coconnective exactly when its module there has no homology
in degrees above `-n`.** -/
theorem mem_perverseCoconnective_affineSpace_iff :
    F ∈ perverseCoconnective (affineSpacePrestack k n) ↔
      ∀ m > -(n : ℤ), ValueVanishes (affineSpacePrestack k n) F (affineSpaceChart k n) m := by
  refine ⟨fun h m hm => h n _ (LanglandsTheory.isChart_affineSpaceChart n) m hm,
    fun h d y hy m hm => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, (dgPoints.algebra (affineSpacePrestack k n).deRham).app _ y =
    algebraVertex S := ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨p, rfl⟩ := exists_eq_pointOfMap y hS
  obtain ⟨e, he⟩ := exists_edge_pointOfMap p
  obtain ⟨M, hM⟩ := exists_valueTuple_eq F (y := affineSpaceChart k n)
    (R := polynomialDGAlgebra k n) rfl
  have : IsDomain S.1.zeroHomology := hy.1.isDomain
  have : Algebra.Smooth k S.1.zeroHomology := hy.1.smooth
  have : Algebra.Smooth k (MvPolynomial (Fin n) k) := {}
  have key := forall_homologyVanishes_valueTuple_iff F p he (M := M) (by rw [e.src_eq]; exact hM) m
  rw [e.tgt_eq] at key
  unfold ValueVanishes
  rw [tupleOf_sectionValue_eq]
  have hneg : ∀ i : ℤ, i < 0 → ∀ a ∈ S.1.obj.deg i, a = 0 := fun i hi a ha => by
    rwa [S.2.deg_eq_bot i hi, Submodule.mem_bot] at ha
  let f : MvPolynomial (Fin n) k →ₐ[k] S.1.zeroHomology := (p ≫ toHomologyAlgebra hneg).hom.toAlgHom
  have := hy.1.isDomain
  have hf (j : Fin n) : affineSpaceCoordinate j (classicalPointAt (pointOfMap p)) =
      pointAlgebraEquiv _ (pointOfMap p) (f (.X j)) :=
    ((affineSpaceCoordinate_pointOfMap p j).trans (pointAlgebraEquiv_pointOfMap p _).symm).trans
      (congrArg (fun z => pointAlgebraEquiv _ (pointOfMap p) (CommDGAlgCat.toZeroHomology S.1 z))
        (zeroPartHom_cycle hneg _).symm)
  have hM' (m : ℤ) (hm : 0 - (n : ℤ) < m) : M.toDGModule.HomologyVanishes m := by
    have := h m (by omega)
    unfold ValueVanishes at this
    rw [tupleOf_sectionValue_eq, hM] at this
    exact this (⟨0, Nat.one_pos⟩ : Fin 1)
  refine key.2 (homologyVanishes_of_toHomologyAlgebra hneg hy.1.discrete _ ?_)
  rw [SemifreeModule.baseChange_baseChange]
  exact homologyVanishes_baseChange_of_quasiFinite f (fun g => MvPolynomial.finite_fibre
    (pointAlgebraEquiv _ (pointOfMap p)) hf (finite_points_of_coordinates hy _)) (a := n) (b := d)
    (by simp [MvPolynomial.ringKrullDim_of_isNoetherianRing]) hy.1.dimension M hM'
    (by simpa [excludedDegrees] using hm)

end LanglandsStatement
