import Canon.Lemmas.LanglandsTheory.CartanPosition.Orbit
import Canon.Lemmas.LanglandsTheory.Grassmannian.UnitPoint
import Canon.Lemmas.LanglandsSatake.TrivialReductive
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.CoveredCrystals
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.PointHeart
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.RationalPoints
import Canon.Lemmas.LanglandsStatement.TrivialGroup

/-!
# Coconnective crystals on the Grassmannian of the trivial group at a point

If all rational points of a prestack are isomorphic its smooth quasi-finite charts are points over
the field, and the values of a crystal at them have homology in the same degrees.  This is so for
the gerbe of roots on the affine Grassmannian of the trivial group at a rational point of a curve.

## Main results

* `LanglandsStatement.mem_perverseCoconnective_iff_of_rationalPoints`: coconnectivity is read at one
  dg point.
* `LanglandsStatement.mem_perverseCoconnective_grassmannianGerbeAt_iff`: the Grassmannian.
-/

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry ClassicalPrestack

noncomputable section

namespace LanglandsStatement

section RationalPoints

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
  {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
  (h₀ : (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex (groundSemifree k))

include h₀

/-- The point under a dg point over the field is rational. -/
theorem nonempty_iso_of_ground :
    Nonempty (X.p.obj (deRhamPointObject X y) ≅ CommAlgCat.of k k) := by
  obtain ⟨e⟩ : Nonempty ((algebraOf ((Prestack.dgPoints.algebra X.deRham).app _
      y)).1.zeroHomology ≃ₐ[k] k) := by
    rw [h₀]
    exact ⟨zeroHomologyGroundEquiv k⟩
  have := isReduced_of_injective e e.injective
  exact ⟨CommAlgCat.isoMk ((pointAlgebraEquiv X y).symm.trans e)⟩

/-- A dg point over the field has an edge to every dg point whose point receives a map from its
own. -/
theorem nonempty_edge_of_ground {z : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    (θ : deRhamPointObject X y ⟶ deRhamPointObject X z) : Nonempty (Edge y z) := by
  obtain ⟨i⟩ := nonempty_iso_of_ground h₀
  let f : MvPolynomial (Fin 0) k →ₐ[k] X.p.obj (deRhamPointObject X y) :=
    (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).trans (CommAlgCat.algEquivOfIso i).symm
  have hf : f.Etale := RingHom.Etale.of_bijective
    ((MvPolynomial.isEmptyAlgEquiv k (Fin 0)).trans (CommAlgCat.algEquivOfIso i).symm).bijective
  have : IsReduced (groundAlgebra k).zeroHomology :=
    isReduced_of_injective (zeroHomologyGroundEquiv k) (zeroHomologyGroundEquiv k).injective
  exact nonempty_edge_of_hom (R := groundSemifree k) hf (isSmoothIntegral_ground k).discrete h₀
    ⟨Iso.refl _⟩ θ

variable [IsAlgClosed k] (hX : ∀ a b : X.obj, Nonempty (X.p.obj a ≅ CommAlgCat.of k k) →
  Nonempty (X.p.obj b ≅ CommAlgCat.of k k) → Nonempty (a ≅ b))

include hX

/-- Where all rational points are isomorphic a smooth chart has dimension zero and receives an edge
from each dg point over the field. -/
theorem eq_zero_and_nonempty_edge {d : ℕ}
    {z : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌} (hz : IsSmoothQuasiFiniteChart X d z) :
    d = 0 ∧ Nonempty (Edge y z) := by
  have hy := nonempty_iso_of_ground h₀
  have := hz.1.isDomain
  have := hz.1.smooth
  have := hz.2 _ hy
  have hd : ringKrullDim (algebraOf ((Prestack.dgPoints.algebra X.deRham).app _
      z)).1.zeroHomology = 0 :=
    ringKrullDim_eq_zero_of_finite_fibre hy fun c hc => hX c _ hc hy
  obtain ⟨θ⟩ := hX _ (deRhamPointObject X z) hy ⟨(CommAlgCat.isoMk ((AlgEquiv.ofBijective
    (Algebra.ofId k _) (IsAlgClosed.bijective_algebraMap_of_ringKrullDim hd)).trans
      (pointAlgebraEquiv X z))).symm⟩
  exact ⟨by exact_mod_cast hz.1.dimension.symm.trans hd, nonempty_edge_of_ground h₀ θ.hom⟩

/-- **Where all rational points are isomorphic** a crystal is coconnective exactly when its value at
a dg point over the field has no homology in positive degrees. -/
theorem mem_perverseCoconnective_iff_of_rationalPoints
    {F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌} :
    F ∈ perverseCoconnective X ↔ ∀ n > 0, ValueVanishes X F y n := by
  refine ⟨fun h n hn => h 0 y (isChart_ground X h₀) n (by simpa [excludedDegrees] using hn),
    fun h d z hz n hn => ?_⟩
  obtain ⟨rfl, ⟨e⟩⟩ := eq_zero_and_nonempty_edge h₀ hX hz
  exact (valueVanishes_ground_iff F e h₀ hz n).2 (h n (by simpa [excludedDegrees] using hn))

end RationalPoints

section Grassmannian

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : testScheme (CommAlgCat.of k k) ⟶ X}

/-- **The Grassmannian of the trivial group at a point has one rational point.** -/
theorem nonempty_iso_grassmannianGerbeAt (a b : (grassmannianGerbeAt (H := k) x).obj)
    (ha : Nonempty ((grassmannianGerbeAt (H := k) x).p.obj a ≅ CommAlgCat.of k k))
    (hb : Nonempty ((grassmannianGerbeAt (H := k) x).p.obj b ≅ CommAlgCat.of k k)) :
    Nonempty (a ≅ b) := by
  have hH : HopfAlgebra.IsReductive k k := LanglandsSatake.isReductive_field k
  have h : ∀ c : (grassmannianGerbeAt (H := k) x).obj,
      Nonempty ((grassmannianGerbeAt (H := k) x).p.obj c ≅ CommAlgCat.of k k) →
        c ∈ pointsOver x (orbitPoints (TrivialGroup.borelTorus k) x 0) := fun c hc => by
    obtain ⟨l, hl, -⟩ := LanglandsTheory.existsUnique_mem_orbitPoints (TrivialGroup.borelTorus k) hH
      c hc
    obtain rfl : l = 0 := AddMonoidHom.ext fun z => by
      rw [Subsingleton.elim z 0, map_zero, map_zero]
    exact hl
  exact LanglandsTheory.Grassmannian.nonempty_iso_of_mem_orbitPoints_zero hH _ (h a ha) (h b hb)

/-- **Coconnective crystals on the Grassmannian of the trivial group at a point** are those whose
value at a dg point over the field has no homology in positive degrees. -/
theorem mem_perverseCoconnective_grassmannianGerbeAt_iff
    {w : (Prestack.dgPoints (grassmannianGerbeAt (H := k) x).deRham : SSet.{u + 1}) _⦋0⦌}
    (hw : (Prestack.dgPoints.algebra (grassmannianGerbeAt (H := k) x).deRham).app _ w =
      algebraVertex (groundSemifree k))
    {F : (Prestack.QCoh (grassmannianGerbeAt (H := k) x).deRham : SSet.{u + 1}) _⦋0⦌} :
    F ∈ perverseCoconnective (grassmannianGerbeAt (H := k) x) ↔
      ∀ n > 0, ValueVanishes (grassmannianGerbeAt (H := k) x) F w n :=
  mem_perverseCoconnective_iff_of_rationalPoints hw nonempty_iso_grassmannianGerbeAt

end Grassmannian

end LanglandsStatement

end
