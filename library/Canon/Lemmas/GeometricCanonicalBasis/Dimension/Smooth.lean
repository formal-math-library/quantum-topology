import Canon.Lemmas.GeometricCanonicalBasis.AffineSpaceSmooth
import Canon.Lemmas.GeometricCanonicalBasis.Dimension.Fibers
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# The dimension of the points of a smooth scheme

A point of a scheme smooth of relative dimension `n` over another one has at most the dimension of
its image plus `n`, with equality exactly when it is generic in its fibre.

## Main results

* `pointDim_eq_add_iff`: the points of dimension `n` over their image.
* `smoothOfRelativeDimension_affineSpace_over`: affine space over a scheme is smooth.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {X Y Z : Scheme.{u}} {k : Type u} [Field k]

/-- Affine space of dimension `n` has dimension `n`. -/
theorem topologicalKrullDim_spec_mvPolynomial (n : ℕ) :
    topologicalKrullDim (Spec (CommRingCat.of (MvPolynomial (Fin n) k))) = n := by
  refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, Nat.card_fin,
    zero_add]

/-- The points of a scheme étale over affine space of dimension `n` have dimension at most `n`, with
equality for generic points. -/
theorem pointDim_le_and_of_etale {A : CommRingCat.{u}} {n : ℕ}
    (g : CommRingCat.of (MvPolynomial (Fin n) k) ⟶ A) (hg : g.hom.Etale) (x : Spec A) :
    pointDim x ≤ n ∧ ((∀ y, y ⤳ x → y = x) → pointDim x = n) := by
  let _ := g.hom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin n) k) A := hg
  have : LocallyOfFiniteType (Spec.map g) := HasRingHomProperty.Spec_iff.2
    (inferInstance : Algebra.FiniteType (MvPolynomial (Fin n) k) A)
  have : LocallyQuasiFinite (Spec.map g) := HasRingHomProperty.Spec_iff.2
    (inferInstance : Algebra.QuasiFinite (MvPolynomial (Fin n) k) A)
  have : Flat (Spec.map g) := Flat.SpecMap_iff.2
    (inferInstance : Module.Flat (MvPolynomial (Fin n) k) A)
  let f : Spec (.of (MvPolynomial (Fin n) k)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom MvPolynomial.C)
  have : LocallyOfFiniteType f := HasRingHomProperty.Spec_iff.2
    (RingHom.finiteType_algebraMap (A := k) (B := MvPolynomial (Fin n) k).2 inferInstance)
  rw [← pointDim_apply_eq_of_locallyQuasiFinite f (Spec.map g)]
  refine ⟨?_, fun h => ?_⟩
  · have h := natCast_pointDim_le f (Spec.map g x)
    rw [topologicalKrullDim_spec_mvPolynomial] at h
    exact_mod_cast h
  · obtain ⟨y, hy, h'⟩ := Flat.generalizingMap (Spec.map g)
      (genericPoint_specializes (Spec.map g x))
    rw [h y hy] at h'
    have h'' := natCast_pointDim_eq f (x := Spec.map g x) fun y => h' ▸ genericPoint_specializes y
    rw [topologicalKrullDim_spec_mvPolynomial] at h''
    exact_mod_cast h''

/-- The points of a smooth scheme of dimension `n` over a field have dimension at most `n`, with
equality for generic points. -/
theorem pointDim_le_and_of_field (f : X ⟶ Spec (CommRingCat.of k)) (n : ℕ)
    [SmoothOfRelativeDimension n f] (x : X) :
    pointDim x ≤ n ∧ ((∀ y, y ⤳ x → y = x) → pointDim x = n) := by
  obtain ⟨U, hU, V, hV, hx, e, hφ⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := f) x
  have htop : U = ⊤ := top_le_iff.1 fun y _ => Subsingleton.elim (f x) y ▸ e hx
  subst htop
  have : Smooth f := SmoothOfRelativeDimension.smooth n f
  obtain ⟨g, -, hg⟩ := (RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right _
    (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv hφ).exists_etale_mvPolynomial
  obtain ⟨v, rfl⟩ := hV.range_fromSpec.ge hx
  rw [pointDim_apply_eq f hV.fromSpec v]
  exact (pointDim_le_and_of_etale (CommRingCat.ofHom g) hg v).imp_right fun h h' => h fun y hy =>
    hV.fromSpec.isOpenEmbedding.injective (h' _ (hy.map hV.fromSpec.continuous))

/-- The fibres of a morphism smooth of relative dimension `n` are smooth of dimension `n`. -/
theorem smoothOfRelativeDimension_fiber (g : Y ⟶ X) (n : ℕ) [SmoothOfRelativeDimension n g]
    (x : X) : SmoothOfRelativeDimension n (g.fiberToSpecResidueField x) :=
  (smoothOfRelativeDimension_isStableUnderBaseChange n).of_isPullback
    (IsPullback.of_hasPullback g (X.fromSpecResidueField x)) inferInstance

/-- The points of a smooth scheme of relative dimension `n` have dimension at most `n` over their
image. -/
theorem pointDim_le_add (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] (g : Y ⟶ X)
    (n : ℕ) [SmoothOfRelativeDimension n g] (y : Y) : pointDim y ≤ pointDim (g y) + n := by
  have : Smooth g := SmoothOfRelativeDimension.smooth n g
  have := smoothOfRelativeDimension_fiber g n (g y)
  rw [pointDim_eq_add f g y]
  exact Nat.add_le_add_left
    (pointDim_le_and_of_field (k := X.residueField (g y)) (g.fiberToSpecResidueField (g y)) n _).1 _

/-- A point of a smooth scheme of relative dimension `n` has dimension `n` over its image exactly
when it is generic in its fibre. -/
theorem pointDim_eq_add_iff (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] (g : Y ⟶ X)
    (n : ℕ) [SmoothOfRelativeDimension n g] (y : Y) :
    pointDim y = pointDim (g y) + n ↔ ∀ z, z ⤳ y → g z = g y → z = y := by
  have : Smooth g := SmoothOfRelativeDimension.smooth n g
  refine ⟨fun h z hz he => ?_, fun h => ?_⟩
  · by_contra hne
    have h₁ := pointDim_lt (g ≫ f) hz hne
    have h₂ := pointDim_le_add f g n z
    rw [he] at h₂
    lia
  · have := smoothOfRelativeDimension_fiber g n (g y)
    rw [pointDim_eq_add f g y]
    refine congrArg _ ((pointDim_le_and_of_field (k := X.residueField (g y))
      (g.fiberToSpecResidueField (g y)) n _).2 fun z hz => ?_)
    refine (g.fiberι (g y)).isEmbedding.injective (Eq.trans (h _ ?_ ?_) (g.fiberι_asFiber y).symm)
    · exact (hz.map (g.fiberι (g y)).continuous).trans (specializes_of_eq (g.fiberι_asFiber y))
    · exact (g.range_fiberι (g y)).le ⟨z, rfl⟩

/-- Affine space over a scheme is smooth, of relative dimension the number of coordinates. -/
theorem smoothOfRelativeDimension_affineSpace_over (S : Scheme.{u}) (n : Type u) [Finite n] :
    SmoothOfRelativeDimension (Nat.card n) (𝔸(n; S) ↘ S) :=
  (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
    (AffineSpace.isPullback_map (specULiftZIsTerminal.from S))
    (smoothOfRelativeDimension_affineSpace _ n)

end ComparisonTheorems.GeometricCanonicalBasis
