import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.PointCategory
import Canon.Lemmas.LanglandsStatement.RankOne.DegreeClass.Projection
import Canon.Lemmas.LanglandsStatement.RankOne.DegreeClass.Cocycle
import Canon.DerivedGeometry.SchemePoints
import Mathlib.RingTheory.FiniteType

/-!
# Projections at the points of a de Rham space onto the line of a rational function

Let a scheme `X` over a field be covered by two opens with functions on them inverse to each
other on the intersection: a map to the projective line.  A point of finite type of the de Rham
space is an algebra with a point of `X` over its reduced algebra.  A projection at it is a
rank-one idempotent over the algebra reducing to a projection onto the pulled back tautological
line.  One exists at every point, and along every map the one at the target absorbs the other
modulo nilpotents, as the obstruction cocycle requires.

## Main definitions

* `RankOne.IsPointProjection`, `RankOne.ProjectedPoints`

## Main results

* `RankOne.exists_isPointProjection`, `RankOne.IsPointProjection.absorb`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite
open DerivedGeometry.DeRhamLine.LinePoint (ReducedElements)

noncomputable section

namespace RankOne

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The points of finite type of the de Rham space of a scheme. -/
abbrev CurvePoints (X : Over (Spec (CommRingCat.of k))) : Type (u + 1) :=
  ReducedElements ((Scheme.schemePoints (CommRingCat.of k)).obj X)

/-- The algebra of a point. -/
abbrev pointAlgebras (X : Over (Spec (CommRingCat.of k))) :
    CurvePoints X ⥤ CommAlgCat.{u} k :=
  CategoryOfElements.π _ ⋙ ObjectProperty.ι _

/-- The map to the scheme from the reduced algebra of a point. -/
abbrev pointMap (z : CurvePoints X) :
    Spec (CommRingCat.of (z.1.obj ⧸ nilradical z.1.obj)) ⟶ X.left :=
  z.2.left

/-- The reduction of a matrix as global functions on the reduced spectrum. -/
abbrev reducedGlobal {A : Type u} [CommRing A] (M : Matrix (Fin 2) (Fin 2) A) :
    Matrix (Fin 2) (Fin 2) Γ(Spec (CommRingCat.of (A ⧸ nilradical A)), ⊤) :=
  (reducedMatrix M).map (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ nilradical A))).inv.hom

variable {W₁ W₂ : X.left.Opens} (a : Γ(X.left, W₁)) (b : Γ(X.left, W₂))

/-- A rank-one idempotent over the algebra of a point reducing to a line projection. -/
def IsPointProjection (z : CurvePoints X) (e : Matrix (Fin 2) (Fin 2) z.1.obj) : Prop :=
  e.trace = 1 ∧ e.det = 0 ∧
    IsLineProjection ((pointMap z).app W₁ a) ((pointMap z).app W₂ b)
      (reducedGlobal e)

variable {a b}

/-- **A projection exists at every point.** -/
theorem exists_isPointProjection (hW : W₁ ⊔ W₂ = ⊤)
    (hab : (X.left.presheaf.map (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁)).op).hom a *
      (X.left.presheaf.map (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op).hom b = 1)
    (z : CurvePoints X) : ∃ e, IsPointProjection a b z e := by
  have : Algebra.FiniteType k z.1.obj := z.1.property
  have : IsNoetherianRing z.1.obj := Algebra.FiniteType.isNoetherianRing k z.1.obj
  let q := pointMap z
  have hres : ∀ {U V : X.left.Opens} (h : U ≤ V) (x : Γ(X.left, V)),
      ((Spec _).presheaf.map (homOfLE (show q ⁻¹ᵁ U ≤ q ⁻¹ᵁ V from fun _ hy => h hy)).op).hom
          ((q.app V).hom x) =
        (q.app U).hom ((X.left.presheaf.map (homOfLE h).op).hom x) := fun h x =>
    (ConcreteCategory.congr_hom (q.naturality (homOfLE h).op) x).symm
  obtain ⟨e₀, he₀⟩ := exists_isLineProjection (S := Spec _) (a := (q.app W₁).hom a)
    (b := (q.app W₂).hom b) (show q ⁻¹ᵁ (W₁ ⊔ W₂) = ⊤ by rw [hW]; rfl)
    ((congrArg₂ (· * ·) (hres inf_le_left a) (hres inf_le_right b)).trans
      ((map_mul (q.app (W₁ ⊓ W₂)).hom _ _).symm.trans
        ((congrArg (q.app (W₁ ⊓ W₂)).hom hab).trans (map_one _))))
  let σ : Γ(Spec (CommRingCat.of (z.1.obj ⧸ nilradical z.1.obj)), ⊤) ≃+*
      z.1.obj ⧸ nilradical z.1.obj := (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv
  obtain ⟨e, ht, hd, he⟩ := Matrix.exists_rankOne_lift
    (f := Ideal.Quotient.mk (nilradical z.1.obj)) Ideal.Quotient.mk_surjective
    (fun x hx => mem_nilradical.1 (by rwa [Ideal.mk_ker] at hx))
    (e₀ := e₀.map σ)
    ((AddMonoidHom.map_trace σ.toRingHom.toAddMonoidHom e₀).symm.trans
      ((congrArg σ he₀.1).trans (map_one σ)))
    ((σ.toRingHom.map_det e₀).symm.trans
      ((congrArg σ (he₀.det_eq_zero (show q ⁻¹ᵁ (W₁ ⊔ W₂) = ⊤ by rw [hW]; rfl))).trans
        (map_zero σ)))
  refine ⟨e, ht, hd, ?_⟩
  rw [reducedGlobal, show reducedMatrix e = e₀.map σ from he]
  convert he₀ using 1
  ext i j
  exact σ.symm_apply_apply (e₀ i j)

/-- **Along a map the projection at the target absorbs the one at the source.** -/
theorem IsPointProjection.absorb (hW : W₁ ⊔ W₂ = ⊤) {z z' : CurvePoints X} (m : z ⟶ z')
    {e : Matrix (Fin 2) (Fin 2) z.1.obj} {e' : Matrix (Fin 2) (Fin 2) z'.1.obj}
    (he : IsPointProjection a b z e) (he' : IsPointProjection a b z' e') :
    reducedMatrix e' * reducedMatrix (e.map m.1.hom.hom) = reducedMatrix e' := by
  let φ : z.1.obj ⧸ nilradical z.1.obj →ₐ[k] z'.1.obj ⧸ nilradical z'.1.obj :=
    ((CommAlgCat.nilradicalReduction k).map m.1.hom).hom
  let g : CommRingCat.of (z.1.obj ⧸ nilradical z.1.obj) ⟶
      CommRingCat.of (z'.1.obj ⧸ nilradical z'.1.obj) := CommRingCat.ofHom φ.toRingHom
  have hq : Spec.map g ≫ pointMap z = pointMap z' := congrArg CommaMorphism.left m.2
  have key : ∀ q', Spec.map g ≫ pointMap z = q' →
      IsLineProjection (q'.app W₁ a) (q'.app W₂ b)
        ((reducedGlobal e).map (Spec.map g).appTop.hom) := by
    rintro _ rfl
    exact he.2.2.map (Spec.map g)
  have hmat : (reducedGlobal e).map (Spec.map g).appTop.hom =
      reducedGlobal (e.map m.1.hom.hom) := by
    ext i j
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality g)
      (Ideal.Quotient.mk _ (e i j))).symm
  have hinj : Function.Injective
      (Scheme.ΓSpecIso (CommRingCat.of (z'.1.obj ⧸ nilradical z'.1.obj))).inv.hom :=
    (ConcreteCategory.bijective_of_isIso _).1
  refine Matrix.map_injective hinj (Matrix.map_mul.trans ?_)
  refine (congrArg (reducedGlobal e' * ·) hmat.symm).trans ?_
  exact (key _ hq).mul_eq (show pointMap z' ⁻¹ᵁ (W₁ ⊔ W₂) = ⊤ by rw [hW]; rfl) he'.2.2

variable (a b) in
/-- The points with a projection. -/
abbrev ProjectedPoints : Type (u + 1) :=
  InducedCategory (CurvePoints X)
    (Sigma.fst : (Σ z : CurvePoints X, {e // IsPointProjection a b z e}) → CurvePoints X)

variable (a b) in
/-- The algebra of a point with a projection. -/
abbrev projectedAlgebras : ProjectedPoints a b ⥤ CommAlgCat.{u} k :=
  inducedFunctor _ ⋙ pointAlgebras X

/-- The projection of a point with a projection. -/
abbrev projection (x : ProjectedPoints a b) :
    Matrix (Fin 2) (Fin 2) ((projectedAlgebras a b).obj x) :=
  x.2.1

/-- **The obstruction cocycle on the points with projections.** -/
theorem exists_obstruction_projected [Algebra ℚ k] (hW : W₁ ⊔ W₂ = ⊤) :
    ∃ c : ∀ {x y z : ProjectedPoints a b}, (x ⟶ y) → (y ⟶ z) → (projectedAlgebras a b).obj z,
      (∀ {x y z : ProjectedPoints a b} (f : x ⟶ y) (g : y ⟶ z), IsNilpotent (c f g) ∧
        let _ : Algebra ℚ ((projectedAlgebras a b).obj z) :=
          Algebra.compHom _ (algebraMap ℚ k)
        IsNilpotent.exp (c f g) *
            (projection z * (projection x).map ((projectedAlgebras a b).map (f ≫ g)).hom).trace =
          (projection z * (projection y).map ((projectedAlgebras a b).map g).hom *
            (projection x).map ((projectedAlgebras a b).map (f ≫ g)).hom).trace) ∧
      ∀ {x y z w : ProjectedPoints a b} (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w),
        ((projectedAlgebras a b).map h).hom (c f g) - c f (g ≫ h) + c (f ≫ g) h - c g h = 0 :=
  exists_obstruction (B := projectedAlgebras a b) (e := projection)
    (fun x => x.2.2.1) (fun x => x.2.2.2.1)
    (fun {x y} f => IsPointProjection.absorb hW f.hom x.2.2 y.2.2)

end RankOne

end
