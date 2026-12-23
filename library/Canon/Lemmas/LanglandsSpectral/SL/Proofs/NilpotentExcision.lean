import Canon.Lemmas.DerivedGeometry.MappingPrestack.CoverModels
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.NilpotentParts
import Canon.Lemmas.LanglandsSpectral.SL.SieveExcision

/-!
# Excision for parts cut out by two elements with nilpotent product

Over an affine, let two parts consist of the ends of the edges out of the corepresenting vertex
along which one of two elements of its algebra becomes nilpotent.  When the product of the
elements is nilpotent and restriction to each part is affine, restriction to their union is a
trivial fibration: the elements are classes of cycles, and such a cycle dies after adjoining the
odd cell with that boundary.

## Main results

* `LanglandsSpectral.exists_zeroHomology_equiv`: the algebra of a vertex as classes of cycles.
* `LanglandsSpectral.restricts_ι_of_isNilpotent_mul_pointRing`: the excision.
-/

universe u

open CategoryTheory Simplicial Opposite CoherentNerve
open InfinityCat InfinityCat.mappingFibration DerivedGeometry DerivedGeometry.CellExtension

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The algebra of a vertex of dg algebras consists of the classes of cycles, and along the edge
of a map a class is nilpotent when the class of the image is. -/
theorem exists_zeroHomology_equiv {R : (semifreeAlgebras k).Obj} {s : (DGAlgebra k) _⦋0⦌}
    (hs : s = vertexOf R) :
    ∃ c : CommDGAlgCat.zeroHomology R.1 ≃+* pointRing (dgAlgebraPiZero k) (𝟙 _) s,
      ∀ {S : (semifreeAlgebras k).Obj} (f : R.1 ⟶ S.1) {t : (DGAlgebra k) _⦋0⦌}
        (e : SSet.Edge s t), e.edge = (morphismEdge (homOfMap (X := R) (Y := S) f)).edge →
        ∀ g : CommDGAlgCat.zeroCycles R.1,
          CommDGAlgCat.toZeroHomology S.1 (CommDGAlgCat.zeroCyclesMap f g) = 0 →
            IsNilpotent ((edgeMap (dgAlgebraPiZero k) e).hom
              (c (CommDGAlgCat.toZeroHomology R.1 g))) := by
  subst hs
  have := isIso_constantsClass R
  let φ := constantsClass R ≫ eqToHom (pointRing_dgVertex R).symm
  refine ⟨RingEquiv.ofBijective φ.hom.toRingHom
    ((ConcreteCategory.isIso_iff_bijective φ).1 inferInstance), fun {S} f {t} e he g hg => ?_⟩
  refine (isNilpotent_edgeMap_congr _ e (dgEdge f) he _).2 ?_
  change IsNilpotent ((edgeMap (dgAlgebraPiZero k) (dgEdge f)).hom (cycleClassAt R g))
  rw [edgeMap_cycleClassAt]
  unfold cycleClassAt
  rw [hg, map_zero]
  exact IsNilpotent.zero

/-- The class of a cycle dies after adjoining the odd cell with that boundary. -/
theorem toZeroHomology_oneCell_eq_zero {R : CommDGAlgCat.{u} k} (g : CommDGAlgCat.zeroCycles R) :
    CommDGAlgCat.toZeroHomology (oneCell g.2.1 g.2.2).total
      (CommDGAlgCat.zeroCyclesMap (oneCell g.2.1 g.2.2).incl g) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2
    ⟨_, oneCellGen_mem g.2.1 g.2.2, d_oneCellGen g.2.1 g.2.2⟩

variable {K : SSet.{u + 1}} {v : K ⟶ (DGAlgebra k : SSet.{u + 1})}

/-- **Excision at elements.**  Over an affine, restriction to the union of the parts cut out by
two elements with nilpotent product is a trivial fibration when restriction to each is affine. -/
theorem restricts_ι_of_isNilpotent_mul_pointRing (hv : SSet.leftFibrations v) {x : K _⦋0⦌}
    (hx : IsStronglyInitial x) (a b : pointRing (dgAlgebraPiZero k) v x)
    (hab : IsNilpotent (a * b)) {P Q : Set (K _⦋0⦌)}
    (hP : ∀ y z, SSet.Edge y z → y ∈ P → z ∈ P) (hQ : ∀ y z, SSet.Edge y z → y ∈ Q → z ∈ Q)
    (hPa : ∀ (y : K _⦋0⦌) (e : SSet.Edge x y),
      y ∈ P ↔ IsNilpotent ((pointMap (dgAlgebraPiZero k) v e).hom a))
    (hQb : ∀ (y : K _⦋0⦌) (e : SSet.Edge x y),
      y ∈ Q ↔ IsNilpotent ((pointMap (dgAlgebraPiZero k) v e).hom b))
    (hRP : ∀ W : Over K, SSet.leftFibrations W.hom → (∃ w : W.left _⦋0⦌, IsStronglyInitial w) →
      IsAffineMorphism (precomp (partInclusion (fullSubcomplex K P)) W).left)
    (hRQ : ∀ W : Over K, SSet.leftFibrations W.hom → (∃ w : W.left _⦋0⦌, IsStronglyInitial w) →
      IsAffineMorphism (precomp (partInclusion (fullSubcomplex K Q)) W).left)
    (W : Over K) (hW : SSet.leftFibrations W.hom)
    (hw : ∃ w : W.left _⦋0⦌, IsStronglyInitial w) :
    LeftLocalization.Restricts (partInclusion (fullSubcomplex K (P ∪ Q))) W := by
  obtain ⟨R, hR⟩ := exists_vertexOf_eq (v.app _ x)
  obtain ⟨c, hc⟩ := exists_zeroHomology_equiv hR.symm
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (c.symm a)
  obtain ⟨h, hh⟩ := Ideal.Quotient.mk_surjective (c.symm b)
  have key : ∀ (g : CommDGAlgCat.zeroCycles R.1) (r : pointRing (dgAlgebraPiZero k) v x)
      (S : Set (K _⦋0⦌)), c (CommDGAlgCat.toZeroHomology R.1 g) = r →
      (∀ (y : K _⦋0⦌) (e : SSet.Edge x y),
        y ∈ S ↔ IsNilpotent ((pointMap (dgAlgebraPiZero k) v e).hom r)) →
      ∃ y ∈ S, ∃ ε : SSet.Edge x y, (ε.map v).edge = (morphismEdge (homOfMap (X := R)
        (Y := semifreeTotal (oneCell g.2.1 g.2.2)) (oneCell g.2.1 g.2.2).incl)).edge := by
    intro g r S hr hS
    let E := morphismEdge (homOfMap (X := R) (Y := semifreeTotal (oneCell g.2.1 g.2.2))
      (oneCell g.2.1 g.2.2).incl)
    obtain ⟨l, hl, hle⟩ := SSet.leftFibrations.exists_lift_edge hv x E.edge (E.src_eq.trans hR)
    let ε : SSet.Edge x (K.δ 0 l) := SSet.Edge.mk l hl rfl
    refine ⟨_, (hS _ ε).2 ?_, ε, hle⟩
    have h := hc (S := semifreeTotal (oneCell g.2.1 g.2.2)) (oneCell g.2.1 g.2.2).incl (ε.map v)
      hle g (toZeroHomology_oneCell_eq_zero g)
    rwa [hr] at h
  refine restricts_ι_of_isNilpotent_mul hv hx hR.symm g h ?_ hP hQ
    (key g a P ((congrArg c hg).trans (c.apply_symm_apply a)) hPa)
    (key h b Q ((congrArg c hh).trans (c.apply_symm_apply b)) hQb) hRP hRQ W hW hw
  refine (IsNilpotent.map_iff c.injective).1 ?_
  rwa [map_mul, map_mul, show c (CommDGAlgCat.toZeroHomology R.1 g) = a from
    (congrArg c hg).trans (c.apply_symm_apply a),
    show c (CommDGAlgCat.toZeroHomology R.1 h) = b from
    (congrArg c hh).trans (c.apply_symm_apply b)]

end LanglandsSpectral

end
