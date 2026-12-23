import Canon.Bridge.Proofs.DerivedGeometry.IndProper.LineChartMaps
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FieldBound

/-!
# The point at infinity of the projective line

A point of a prestack over the ground ring is a section over the point.  The origin of the affine
line is one; at a dg point over a field it lies where the coordinate has class zero, and its image
by the second chart lies outside the first chart of the projective line.

## Main results

* `LanglandsTheory.exists_section_point`: sections over the point;
* `LanglandsTheory.exists_lineOrigin`: the origin of the line.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  CommDGAlgCat

noncomputable section

namespace LanglandsTheory

variable {k : Type u}

section Sections

variable [CommRing k]

/-- A point over a strongly initial algebra gives a map out of the point. -/
theorem exists_section_point (V : Prestack k) {a : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    (ha : InfinityCat.IsStronglyInitial a) (x : V.points _⦋0⦌) (hx : V.proj.app _ x = a) :
    ∃ o : point k ⟶ V, (Hom.points o).app _ a = x := by
  obtain ⟨f, hf, hfx⟩ :=
    SSet.leftFibrations.exists_map_of_isStronglyInitial V.2 (𝟙 _) ha x hx
  exact ⟨ObjectProperty.homMk (Over.homMk f hf), hfx⟩

/-- The point of a dg point of an affine line off the image of the units is not in the first
chart. -/
theorem notMem_range_toUnion_zero {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {c : R.1.zeroCycles} (hc : ¬ IsUnit (LinePoints.residue R c)) :
    ∀ y, (Hom.points (deRhamOfFunctor.map (LineCover.toUnion k 0))).app (op ⦋0⦌) y ≠
      (Hom.points (deRhamOfFunctor.map (LineCover.toUnion k 1))).app (op ⦋0⦌)
        (LinePoints.pointAt R c).1.1 := by
  intro y hy
  obtain ⟨⟨⟨w, a⟩, hw⟩, -, hp⟩ :=
    LineCover.exists_points_inter k (op ⦋0⦌) y (LinePoints.pointAt R c).1.1 hy
  have h := congrArg (fun e : (deRhamOfFunctor.obj (forget (CommAlgCat.{u} k))).points _⦋0⦌ =>
    IsUnit ((e.1.1 : ComposableArrows (forget (CommAlgCat.{u} k)).Elements 0).obj 0).2) hp
  refine hc (h.mp ?_)
  obtain ⟨v, hv⟩ := ((w : ComposableArrows (LineCover.unitPoints k).toFunctor.Elements 0).obj 0).2.2
  exact ⟨v⁻¹, (Ring.inverse_unit v).symm.trans (congrArg Ring.inverse hv)⟩

end Sections

variable [Field k] [CharZero k]

omit [CharZero k] in
/-- A cycle with zero class in the reduced ring of a field algebra has zero class. -/
theorem toZeroHomology_eq_zero_of_residue [Algebra ℚ k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R) {c : R.1.zeroCycles}
    (hc : LinePoints.residue R c = 0) : toZeroHomology R.1 c = 0 := by
  obtain ⟨n, hn⟩ := mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 hc)
  have : IsReduced R.1.zeroHomology :=
    @isReduced_of_noZeroDivisors _ _ hR.1.isDomain.to_noZeroDivisors
  exact this.eq_zero _ ⟨n, (zeroHomologyEquiv (algebraVertex R) 0).injective
    ((map_pow _ _ _).trans (hn.trans (map_zero _).symm))⟩

omit [CharZero k] in
/-- **The origin of the line**: a map out of the point to the line; its image by `q` and the second
chart avoids the first, and on a dg point over a field algebra below it the coordinate has class
zero. -/
theorem exists_lineOrigin [Algebra ℚ k] (τ : zeroCycles (polynomialDGAlgebra k 1).1)
    (q : Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))) ⟶
      (ClassicalPrestack.affineLine k).deRham)
    (hτ : τ.1 = MvPolynomial.X 0)
    (hq : (dgPointsMap q).app _ (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))) =
      LinePoints.pointAt (polynomialDGAlgebra k 1) τ) :
    ∃ o : point k ⟶ Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))),
      ∀ {W : Prestack k} (f : W ⟶ point k) {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
        (w : (dgPoints W : SSet.{u + 1}) _⦋0⦌)
        (_ : (dgPoints.algebra W).app _ w = algebraVertex R), IsFieldAlgebra R →
        (∃ (φ : (polynomialDGAlgebra k 1).1 ⟶ R.1) (e : SSet.Edge
            (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1)))
            ((dgPointsMap (f ≫ o)).app _ w)),
          (dgPoints.algebra _).app _ e.edge = (algebraEdge φ).edge ∧
            toZeroHomology R.1 (zeroCyclesMap φ τ) = 0) ∧
        ∀ y, (Hom.points (deRhamOfFunctor.map (LineCover.toUnion k 0))).app (op ⦋0⦌) y ≠
          (Hom.points (f ≫ o ≫ q ≫ deRhamOfFunctor.map (LineCover.toUnion k 1))).app (op ⦋0⦌)
            w.1.1 := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  let G := groundSemifree k
  let ψ : (polynomialDGAlgebra k 1).1 ⟶ G.1 := LinePoints.polyMap (R := G) 0
  obtain ⟨v, η, hη⟩ := exists_specMap_edge (R := polynomialDGAlgebra k 1) (S := G) ψ
  let a := (toAnimated k).app _ (algebraVertex G)
  obtain ⟨σ, hσ⟩ := exists_section_point (Spec a) (hT.isStronglyInitial_app
    (isStronglyInitial_groundSemifree k)) (Spec.identityPoint a) (Spec.proj_identityPoint _)
  have hψ : zeroCyclesMap ψ τ = 0 := Subtype.ext (by
    change Presentation.substitution (fun _ : Fin 1 => (0 : G.1.zeroCycles)) τ.1 = _
    rw [hτ]
    exact Presentation.substitution_X _ _)
  refine ⟨σ ≫ v, fun {W} f {R} w hw hR => ?_⟩
  let b := (dgPointsMap (f ≫ σ)).app _ w
  have hb : (dgPoints.algebra (Spec a)).app _ b = algebraVertex R :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra (f ≫ σ)) (op ⦋0⦌)) w).trans
      hw
  obtain ⟨e₀⟩ := (isStronglyInitial_dgPoint_of_point hT (Spec a)
    (y := Spec.dgIdentityPoint (algebraVertex G))
    (InfinityCat.HomInitial.isStronglyInitial_identity _)).nonempty_edge b
  obtain ⟨φ₀, hφ₀⟩ := exists_algebraEdge_eq (R := G) (S := R)
    ((e₀.map (dgPoints.algebra (Spec a))).ofEq rfl hb)
  have hline : (dgPointsMap (f ≫ (σ ≫ v) ≫ q)).app _ w = LinePoints.pointAt R 0 := by
    have h₁ : (dgPointsMap (v ≫ q)).app _ (Spec.dgIdentityPoint (algebraVertex G)) =
        LinePoints.pointAt G 0 := by
      rw [dgPointsMap_comp, ← hψ]
      exact LinePoints.eq_pointAt_of_edge ψ (η.map (dgPointsMap q)) hq
        ((app_app_eq_of_section (dgPointsMap_algebra q) η.edge).trans hη)
    have h₂ := LinePoints.eq_pointAt_of_edge φ₀ (e₀.map (dgPointsMap (v ≫ q))) h₁
      ((app_app_eq_of_section (dgPointsMap_algebra (v ≫ q)) e₀.edge).trans hφ₀.symm)
    rw [map_zero] at h₂
    refine Eq.trans ?_ h₂
    simp only [b, dgPointsMap_comp, Category.assoc]
    rfl
  refine ⟨?_, ?_⟩
  · obtain ⟨e⟩ := (isStronglyInitial_dgPoint_of_point hT
      (Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))))
      (y := Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1)))
      (InfinityCat.HomInitial.isStronglyInitial_identity _)).nonempty_edge
        ((dgPointsMap (f ≫ σ ≫ v)).app _ w)
    obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq (R := polynomialDGAlgebra k 1) (S := R)
      ((e.map (dgPoints.algebra _)).ofEq rfl ((ConcreteCategory.congr_hom
        (NatTrans.congr_app (dgPointsMap_algebra (f ≫ σ ≫ v)) (op ⦋0⦌)) w).trans hw))
    refine ⟨φ, e, hφ.symm, toZeroHomology_eq_zero_of_residue hR ?_⟩
    have h₃ := LinePoints.eq_pointAt_of_edge φ (e.map (dgPointsMap q)) hq
      ((app_app_eq_of_section (dgPointsMap_algebra q) e.edge).trans hφ.symm)
    have h₄ : LinePoints.pointAt R (zeroCyclesMap φ τ) = LinePoints.pointAt R 0 := by
      refine h₃.symm.trans (Eq.trans ?_ hline)
      simp only [dgPointsMap_comp, Category.assoc]
      rfl
    exact (LinePoints.residue_eq_of_pointAt_eq h₄).trans
      ((congrArg (Ideal.Quotient.mk _) (map_zero _)).trans (map_zero _))
  · intro y hy
    refine notMem_range_toUnion_zero (R := R) (c := 0) ?_ y (hy.trans ?_)
    · have : IsDomain R.1.zeroHomology := hR.1.isDomain
      rw [LinePoints.isUnit_residue_iff, map_zero]
      exact not_isUnit_zero
    · rw [← hline]
      rfl

end LanglandsTheory

end
