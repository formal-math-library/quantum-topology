import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Charts
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Components

/-!
# Rational points of dg points

The algebra of a reduced dg point of a de Rham prestack is that of the point under it.  So over an
algebraically closed field a dg point over a domain of finite type has a rational point, and on the
point it has dimension zero when it has finitely many of them.

## Main results

* `DerivedGeometry.isIso_of_rational`: maps of rational points are isomorphisms;
* `DerivedGeometry.nonempty_affineSpacePoint_iso`: the rational points of the point;
* `DerivedGeometry.pointAlgebraEquiv`
* `DerivedGeometry.exists_rational_hom`
* `DerivedGeometry.ringKrullDim_eq_zero_of_finite_fibre`,
  `DerivedGeometry.ringKrullDim_eq_zero_of_finite_points`
-/

universe u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] (X : ClassicalPrestack k)
  (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌)

omit [CharZero k] in
/-- A map of rational points is an isomorphism. -/
theorem isIso_of_rational {a b : X.obj} (ha : Nonempty (X.p.obj a ≅ CommAlgCat.of k k))
    (hb : Nonempty (X.p.obj b ≅ CommAlgCat.of k k)) (φ : a ⟶ b) : IsIso φ := by
  obtain ⟨e⟩ := ha
  obtain ⟨e'⟩ := hb
  have hg : X.p.map φ = (e ≪≫ e'.symm).hom := (cancel_epi e.inv).1
    ((cancel_mono e'.hom).1 (CommAlgCat.hom_ext (Subsingleton.elim _ _)))
  have : IsIso (X.p.map φ) := hg ▸ Iso.isIso_hom _
  have := X.isStronglyCocartesian φ
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso X.p (X.p.map φ) φ

/-- The identity point of the point is rational. -/
theorem nonempty_iso_affineSpaceRing_zero :
    Nonempty ((affineSpacePrestack k 0).p.obj (affineSpacePoint k 0) ≅ CommAlgCat.of k k) :=
  ⟨CommAlgCat.isoMk ((affineSpaceRingEquiv k 0).trans (MvPolynomial.isEmptyAlgEquiv k _))⟩

/-- All maps from the algebra of the point are equal. -/
theorem eq_of_affineSpaceRing_zero {R : CommAlgCat.{u} k} (f g : affineSpaceRing k 0 ⟶ R) : f = g :=
  CommAlgCat.hom_ext ((AlgHom.cancel_right (f := (affineSpaceRingEquiv k 0).symm.toAlgHom)
    (affineSpaceRingEquiv k 0).symm.surjective).1 (MvPolynomial.algHom_ext fun i => i.elim0))

/-- The rational points of the point are isomorphic to the identity. -/
theorem nonempty_affineSpacePoint_iso {b : (affineSpacePrestack k 0).obj}
    (hb : Nonempty ((affineSpacePrestack k 0).p.obj b ≅ CommAlgCat.of k k)) :
    Nonempty (affineSpacePoint k 0 ≅ b) :=
  let φ : affineSpacePoint k 0 ⟶ b :=
    CategoryOfElements.homMk _ _ b.2 (eq_of_affineSpaceRing_zero _ _)
  have := isIso_of_rational _ nonempty_iso_affineSpaceRing_zero hb φ
  ⟨asIso φ⟩

/-- The algebra of a reduced dg point is that of the point under it. -/
def pointAlgebraEquiv
    [IsReduced (algebraOf ((Prestack.dgPoints.algebra X.deRham).app _ y)).1.zeroHomology] :
    (algebraOf ((Prestack.dgPoints.algebra X.deRham).app _ y)).1.zeroHomology ≃ₐ[k]
      X.p.obj ((pointChain X y).obj 0) :=
  (((Ideal.quotientEquivAlgOfEq k (nilradical_eq_zero _)).trans
    (AlgEquiv.quotientBot k _)).symm.trans
      (reducedPiZeroEquiv ((Prestack.dgPoints.algebra X.deRham).app _ y))).trans
    (CommAlgCat.algEquivOfIso (eqToIso
      (((congrArg (fun s : ComposableArrows (CommAlgCat.{u} k) 0 => s.obj 0) y.1.1.2).trans
        (congrArg (fun A => ((animatedAlgebras.reducedPiZero k).app _ A).obj 0) y.2)).symm)))

variable [IsAlgClosed k]
  [IsDomain (algebraOf ((Prestack.dgPoints.algebra X.deRham).app _ y)).1.zeroHomology]
  [Algebra.FiniteType k (algebraOf ((Prestack.dgPoints.algebra X.deRham).app _ y)).1.zeroHomology]

/-- A dg point over a domain of finite type has a rational point. -/
theorem exists_rational_hom :
    ∃ b : X.obj, Nonempty (X.p.obj b ≅ CommAlgCat.of k k) ∧
      Nonempty ((pointChain X y).obj 0 ⟶ b) := by
  obtain ⟨f⟩ := exists_algHom_of_isAlgClosed (k := k)
    (R := (algebraOf ((Prestack.dgPoints.algebra X.deRham).app _ y)).1.zeroHomology)
  let g : X.p.obj ((pointChain X y).obj 0) ⟶ CommAlgCat.of k k :=
    CommAlgCat.ofHom (f.comp (pointAlgebraEquiv X y).symm.toAlgHom)
  obtain ⟨b, φ, hφ⟩ := X.exists_lift _ g
  exact ⟨b, ⟨eqToIso (IsHomLift.codomain_eq X.p g φ)⟩, ⟨φ⟩⟩

variable {X y} in
/-- If all rational points are isomorphic to `b`, a dg point over a domain of finite type has
dimension zero as soon as finitely many of its rational points map to `b`. -/
theorem ringKrullDim_eq_zero_of_finite_fibre {b : X.obj}
    (hb : Nonempty (X.p.obj b ≅ CommAlgCat.of k k))
    (hX : ∀ c : X.obj, Nonempty (X.p.obj c ≅ CommAlgCat.of k k) → Nonempty (c ≅ b))
    [Finite {f : X.p.obj ((pointChain X y).obj 0) ⟶ X.p.obj b //
      ∃ φ : (pointChain X y).obj 0 ⟶ b, X.p.map φ = f}] :
    ringKrullDim (algebraOf ((Prestack.dgPoints.algebra X.deRham).app _ y)).1.zeroHomology = 0 := by
  obtain ⟨i⟩ := hb
  let e := pointAlgebraEquiv X y
  have : Finite ((algebraOf ((Prestack.dgPoints.algebra X.deRham).app _ y)).1.zeroHomology →ₐ[k]
      k) := by
    refine Finite.of_injective (β := {f : X.p.obj ((pointChain X y).obj 0) ⟶ X.p.obj b //
      ∃ φ : (pointChain X y).obj 0 ⟶ b, X.p.map φ = f})
      (fun g => ⟨CommAlgCat.ofHom (g.comp e.symm.toAlgHom) ≫ i.inv, ?_⟩)
      fun g g' h => AlgHom.ext fun x => ?_
    · let g' : X.p.obj ((pointChain X y).obj 0) ⟶ CommAlgCat.of k k :=
        CommAlgCat.ofHom (g.comp e.symm.toAlgHom)
      obtain ⟨c, φ, hφ⟩ := X.exists_lift _ g'
      have hc : X.p.obj c = CommAlgCat.of k k := IsHomLift.codomain_eq X.p g' φ
      obtain ⟨j⟩ := hX c ⟨eqToIso hc⟩
      refine ⟨φ ≫ j.hom, ?_⟩
      rw [X.p.map_comp, IsHomLift.fac' X.p g' φ, eqToHom_refl, Category.id_comp, Category.assoc]
      refine congrArg (g' ≫ ·) ((cancel_mono i.hom).1 (CommAlgCat.hom_ext (Subsingleton.elim _ _)))
    · have h' := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom ((cancel_mono i.inv).1
        (congrArg Subtype.val h))) (e x)
      change g (e.symm (e x)) = g' (e.symm (e x)) at h'
      rwa [e.symm_apply_apply] at h'
  exact ringKrullDim_eq_zero_of_finite (k := k)

/-- A dg point of the point over a domain of finite type has dimension zero if it has finitely many
rational points. -/
theorem ringKrullDim_eq_zero_of_finite_points
    {y : (Prestack.dgPoints (affineSpacePrestack k 0).deRham : SSet.{u + 1}) _⦋0⦌}
    [IsDomain (algebraOf ((Prestack.dgPoints.algebra _).app _ y)).1.zeroHomology]
    [Algebra.FiniteType k (algebraOf ((Prestack.dgPoints.algebra _).app _ y)).1.zeroHomology]
    (h : ∀ b : (affineSpacePrestack k 0).obj,
      Nonempty ((affineSpacePrestack k 0).p.obj b ≅ CommAlgCat.of k k) →
        Finite {f : (affineSpacePrestack k 0).p.obj ((pointChain _ y).obj 0) ⟶
          (affineSpacePrestack k 0).p.obj b //
            ∃ φ : (pointChain _ y).obj 0 ⟶ b, (affineSpacePrestack k 0).p.map φ = f}) :
    ringKrullDim (algebraOf ((Prestack.dgPoints.algebra _).app _ y)).1.zeroHomology = 0 :=
  have := h _ nonempty_iso_affineSpaceRing_zero
  ringKrullDim_eq_zero_of_finite_fibre nonempty_iso_affineSpaceRing_zero fun _ hc =>
    (nonempty_affineSpacePoint_iso hc).map Iso.symm

end DerivedGeometry

end
