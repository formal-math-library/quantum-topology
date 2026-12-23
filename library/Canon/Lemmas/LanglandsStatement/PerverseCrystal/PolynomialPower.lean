import Canon.Lemmas.DerivedGeometry.DGExamples.PolynomialTensor
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.KoszulFlat

/-!
# Families of points of affine space

The maps from the polynomials in `(m + 1) n` variables are the families of `m + 1` maps from the
polynomials in `n` variables.  The larger algebra is one of polynomials over the first copy of the
smaller one, in the differences of the coordinates.

## Main definitions and results

* `DerivedGeometry.polynomialCopy`, `DerivedGeometry.bijective_polynomialCopy_comp`: the copies.
* `DerivedGeometry.coordinateDifference`: the differences of the coordinates.
* `DerivedGeometry.isFlatMap_of_coordinates`: the Koszul algebras of their powers are flat by all
  maps that agree with the first copy up to nilpotents.
-/

universe u

open CategoryTheory CommDGAlgCat MvPolynomial Opposite

noncomputable section

namespace DerivedGeometry

open DGExamples

variable (k : Type u) [CommRing k] (n m : ℕ)

/-- The coordinates of affine space, as cycles. -/
def polynomialCoordinate (i : Fin n) : zeroCycles (polynomialDGAlgebra k n).1 :=
  ⟨(X i : MvPolynomial _ k), mem_zeroCycles_of_hom (𝟙 _) _⟩

/-- The polynomials in the coordinates of one of `m + 1` points. -/
def polynomialCopy (j : Fin (m + 1)) :
    (polynomialDGAlgebra k n).1 ⟶ (polynomialDGAlgebra k ((m + 1) * n)).1 :=
  polynomialDesc fun i => polynomialCoordinate k _ (finProdFinEquiv (j, i))

theorem zeroCyclesMap_polynomialCopy (j : Fin (m + 1)) (i : Fin n) :
    zeroCyclesMap (polynomialCopy k n m j) (polynomialCoordinate k n i) =
      polynomialCoordinate k _ (finProdFinEquiv (j, i)) :=
  Subtype.ext (polynomialDesc_X _ i)

/-- **Maps from the polynomials in the coordinates of `m + 1` points** are families of maps from the
polynomials in those of one. -/
theorem bijective_polynomialCopy_comp (T : CommDGAlgCat.{u} k) :
    Function.Bijective fun (g : (polynomialDGAlgebra k ((m + 1) * n)).1 ⟶ T) (j : Fin (m + 1)) =>
      polynomialCopy k n m j ≫ g := by
  have key (g : (polynomialDGAlgebra k ((m + 1) * n)).1 ⟶ T) (j : Fin (m + 1)) (i : Fin n) :
      (polynomialCopy k n m j ≫ g).hom.toAlgHom (X i : MvPolynomial (Fin n) k) =
        g.hom.toAlgHom (X (finProdFinEquiv (j, i)) : MvPolynomial _ k) :=
    congrArg g.hom.toAlgHom (polynomialDesc_X _ i)
  refine ⟨fun g h e => polynomial_hom_ext fun s => ?_, fun g => ?_⟩
  · obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective s
    rw [← key, ← key]
    exact congrArg (fun f => f.hom.toAlgHom (X i : MvPolynomial (Fin n) k)) (congrFun e j)
  · refine ⟨polynomialDesc fun s => zeroCyclesMap (g (finProdFinEquiv.symm s).1)
      (polynomialCoordinate k n (finProdFinEquiv.symm s).2), funext fun j => ?_⟩
    refine polynomial_hom_ext fun i => (key _ j i).trans ((polynomialDesc_X _ _).trans ?_)
    rw [Equiv.symm_apply_apply]
    rfl

/-- The differences between the coordinates of `m` points and those of the first one. -/
def coordinateDifference (s : Fin (m * n)) : zeroCycles (polynomialDGAlgebra k ((m + 1) * n)).1 :=
  zeroCyclesMap (polynomialCopy k n m (finProdFinEquiv.symm s).1.succ)
      (polynomialCoordinate k n (finProdFinEquiv.symm s).2) -
    zeroCyclesMap (polynomialCopy k n m 0) (polynomialCoordinate k n (finProdFinEquiv.symm s).2)

variable {k n} in
/-- Maps from the homology of a polynomial algebra are known on the coordinates. -/
theorem polynomial_zeroHomology_hom_ext {S : Type*} [CommRing S] [Algebra k S]
    {f g : (polynomialDGAlgebra k n).1.zeroHomology →ₐ[k] S}
    (h : ∀ i, f (CommDGAlgCat.toZeroHomology _ (polynomialCoordinate k n i)) =
      g (CommDGAlgCat.toZeroHomology _ (polynomialCoordinate k n i))) : f = g := by
  let e := zeroHomologyOfAlgebraEquiv k (MvPolynomial (Fin n) k)
  have he (i) : e.symm (X i) = CommDGAlgCat.toZeroHomology _ (polynomialCoordinate k n i) :=
    e.symm_apply_eq.2 rfl
  have : f.comp e.symm.toAlgHom = g.comp e.symm.toAlgHom := algHom_ext fun i =>
    (congrArg f (he i)).trans ((h i).trans (congrArg g (he i)).symm)
  exact (AlgHom.cancel_right e.symm.surjective).1 this

/-- **The differences of the coordinates are variables** over the polynomials in the coordinates of
the first point. -/
theorem bijective_eval₂Hom_coordinateDifference :
    Function.Bijective (eval₂Hom (zeroHomologyMap (polynomialCopy k n m 0)).toRingHom fun s =>
      CommDGAlgCat.toZeroHomology _ (coordinateDifference k n m s)) := by
  let P := (polynomialDGAlgebra k n).1.zeroHomology
  let B := (polynomialDGAlgebra k ((m + 1) * n)).1.zeroHomology
  let c (i : Fin n) : P := CommDGAlgCat.toZeroHomology _ (polynomialCoordinate k n i)
  let c' (j : Fin (m + 1)) (i : Fin n) : B :=
    CommDGAlgCat.toZeroHomology _ (polynomialCoordinate k _ (finProdFinEquiv (j, i)))
  let v (t : Fin (m + 1) × Fin n) : MvPolynomial (Fin (m * n)) P :=
    Fin.cases (C (c t.2)) (fun a => X (finProdFinEquiv (a, t.2)) + C (c t.2)) t.1
  suffices ∀ Φ : MvPolynomial (Fin (m * n)) P →ₐ[k] B, (∀ i, Φ (C (c i)) = c' 0 i) →
      (∀ a i, Φ (X (finProdFinEquiv (a, i))) = c' a.succ i - c' 0 i) → Function.Bijective Φ by
    refine this (aevalTower (zeroHomologyMap (polynomialCopy k n m 0)) fun s =>
      CommDGAlgCat.toZeroHomology _ (coordinateDifference k n m s)) (fun i => ?_) fun a i => ?_
    · exact (aevalTower_C _ _ _).trans (congrArg _ (zeroCyclesMap_polynomialCopy k n m 0 i))
    · refine (aevalTower_X _ _ _).trans ?_
      rw [coordinateDifference, Equiv.symm_apply_apply, zeroCyclesMap_polynomialCopy,
        zeroCyclesMap_polynomialCopy, map_sub]
  intro Φ hC hX
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : B →ₐ[k] MvPolynomial (Fin (m * n)) P, ∀ j i, Θ (c' j i) = v (j, i) :=
    ⟨(aeval fun t => v (finProdFinEquiv.symm t)).comp
      (zeroHomologyOfAlgebraEquiv k (MvPolynomial (Fin ((m + 1) * n)) k)).toAlgHom, fun j i =>
        (aeval_X _ _).trans (by rw [Equiv.symm_apply_apply])⟩
  have h₁ : Θ.comp Φ = AlgHom.id k _ := by
    refine algHom_ext' (polynomial_zeroHomology_hom_ext fun i => ?_) fun s => ?_
    · change Θ (Φ (C (c i))) = C (c i)
      rw [hC, hΘ]
      rfl
    · obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective s
      rw [AlgHom.comp_apply, hX, map_sub, hΘ, hΘ]
      exact add_sub_cancel_right _ _
  have h₂ : Φ.comp Θ = AlgHom.id k _ := polynomial_zeroHomology_hom_ext fun t => by
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective t
    change Φ (Θ (c' j i)) = c' j i
    rw [hΘ]
    cases j using Fin.cases with
    | zero => exact hC i
    | succ a =>
      refine (map_add Φ _ _).trans ?_
      rw [hC, hX, sub_add_cancel]
  exact Function.bijective_iff_has_inverse.2 ⟨Θ, fun x => AlgHom.congr_fun h₁ x,
    fun x => AlgHom.congr_fun h₂ x⟩

variable {k n m} in
/-- Maps from the polynomials agree up to nilpotent elements when they do so on the coordinates. -/
theorem isNilpotent_zeroHomologyMap_sub {T : CommDGAlgCat.{u} k}
    {f g : (polynomialDGAlgebra k n).1 ⟶ T}
    (h : ∀ i, IsNilpotent (CommDGAlgCat.toZeroHomology _
      (zeroCyclesMap f (polynomialCoordinate k n i) -
        zeroCyclesMap g (polynomialCoordinate k n i)))) (a) :
    IsNilpotent (zeroHomologyMap f a - zeroHomologyMap g a) := by
  let π : T.zeroHomology →ₐ[k] T.zeroHomology ⧸ nilradical T.zeroHomology := Ideal.Quotient.mkₐ k _
  have key : π.comp (zeroHomologyMap f) = π.comp (zeroHomologyMap g) :=
    polynomial_zeroHomology_hom_ext fun i => Ideal.Quotient.eq.2 (mem_nilradical.2 (by
      have := h i
      rwa [map_sub] at this))
  exact mem_nilradical.1 (Ideal.Quotient.eq.1 (AlgHom.congr_fun key a))

/-- The homology of the polynomials over a field is reduced. -/
theorem isReduced_zeroHomology_polynomialDGAlgebra (k : Type u) [Field k] (n : ℕ) :
    _root_.IsReduced (polynomialDGAlgebra k n).1.zeroHomology :=
  isReduced_of_injective _ (zeroHomologyOfAlgebraEquiv k (MvPolynomial (Fin n) k)).injective

/-- **The Koszul algebras of powers of the differences are flat** by all maps from the polynomials
that agree with the coordinates of the first point up to nilpotent elements. -/
theorem isFlatMap_of_coordinates {k : Type u} [Field k] [Algebra ℚ k] {n m N : ℕ}
    {g : (polynomialDGAlgebra k n).1 ⟶
      (koszulStage (List.ofFn (coordinateDifference k n m))).tower.obj (op N)}
    (h : ∀ i, IsNilpotent (CommDGAlgCat.toZeroHomology _
      (zeroCyclesMap g (polynomialCoordinate k n i) -
        zeroCyclesMap (polynomialCopy k n m 0 ≫
          (koszulStage (List.ofFn (coordinateDifference k n m))).base.app (op N))
          (polynomialCoordinate k n i)))) : IsFlatMap g :=
  have := isReduced_zeroHomology_polynomialDGAlgebra k n
  isFlatMap_of_isNilpotent_sub (fun _ h => subsingleton_homologyModule_ofAlgebra k _ h)
    (fun _ h => subsingleton_homologyModule_ofAlgebra k _ h)
    (bijective_eval₂Hom_coordinateDifference k n m) N (isNilpotent_zeroHomologyMap_sub h)

end DerivedGeometry
