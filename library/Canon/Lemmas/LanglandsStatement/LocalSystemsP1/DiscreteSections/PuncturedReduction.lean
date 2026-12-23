/-
Families of torsors on the punctured line with constant reduction as sections.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.FamilyReduction
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.UniversalSections
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.KernelPoint

/-!
# Families with constant reduction on the punctured line as sections

Let `f : A → T` be a surjection with kernel of square zero and `G` smooth.  A family of torsors on
the punctured line over `A` with compatible maps over `f` to the constant family is the family of
the universal connection at a vector killed by `f`.  So a map out of the punctured line at `A` that
leads to the constant family at `T` has the sections of a small vector.

## Main results

* `LanglandsStatement.ProjectiveLine.exists_universalFamily_hom`
* `LanglandsStatement.ProjectiveLine.exists_smallVector_of_transports`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization
open DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open DerivedGeometry.TorsorValues DerivedGeometry.ClassicalPrestack
open HopfAlgebra HopfAlgebra.AffineTorsor WithConv
open SSet (edgeClass)
open scoped TensorProduct LaurentPolynomial

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {A T : CommAlgCat.{u} k}

attribute [local instance] algebraRatOf

/-- **A family with constant reduction is that of a small vector.** -/
theorem exists_universalFamily_hom [Algebra.Smooth k H] {f : A →ₐ[k] T}
    (hsurj : Function.Surjective f) (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0)
    {S : TorsorFamily H A (puncturedFinitePoints (k := k))}
    (r : TorsorFamily.BaseMap f S (TorsorFamily.constant H T puncturedFinitePoints)) :
    ∃ x : (pointReduction k H A).ker, AlgHom.convMap H f (tangentVector x).form = 0 ∧
      Nonempty (S ⟶ universalFamily (R := (A : Type u)) x) := by
  obtain ⟨v, hv, φ, hφ⟩ := TorsorFamily.exists_isConnectionForm_punctured hsurj hf r
  obtain ⟨x, rfl⟩ := bijective_tangentVector.2 v
  refine ⟨x, hv, ?_⟩
  obtain ⟨α, -⟩ := TorsorFamily.existsUnique_hom_punctured_of_constant hf hv hv hφ
    (isConnectionForm_universalFamily x (convMul_eq_zero hf hv hv)) 1
    (by rw [Units.val_one, map_one, mul_one, one_mul])
  exact ⟨α⟩

/-- **The family of the origin is constant.** -/
theorem nonempty_hom_universalFamily_one :
    Nonempty (universalFamily (R := (A : Type u)) (1 : (pointReduction k H A).ker) ⟶
      TorsorFamily.constant H A (puncturedFinitePoints (k := k))) := by
  have h := form_tangentVector_one (k := k) (H := H) (R := A)
  have hid : ∀ x y : A, AlgHom.id k A x = 0 → AlgHom.id k A y = 0 → x * y = 0 :=
    fun x y hx _ ↦ by rw [show x = 0 from hx, zero_mul]
  have h₀ := isConnectionForm_universalFamily (R := (A : Type u))
    (1 : (pointReduction k H A).ker) (by rw [h, mul_zero])
  rw [h] at h₀
  obtain ⟨α, -⟩ := TorsorFamily.existsUnique_hom_punctured_of_constant (f := AlgHom.id k A) hid
    (a := 0) (a' := 0) (map_zero _) (map_zero _) h₀
    (Eq.mp (congrArg (IsConnectionForm _ _) (pureForm_zero_right (H := H) (R' := (A : Type u))
      (LaurentPolynomial.T (-1) : (puncturedTaut k).alg)).symm)
      (TorsorFamily.isConnectionForm_constant H A puncturedFinitePoints
        isChartPoint_puncturedTaut)) 1 (by rw [zero_mul, mul_zero])
  exact ⟨α⟩

variable {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k} (e : Ψ ≅ CommAlgCat.nilradicalReduction k)

/-- **The family of a small vector is its section.** -/
theorem nonempty_hom_curried_universal {f : A →ₐ[k] T} (a : SmallVectors H f) :
    Nonempty ((TorsorFamily.toSmallSection H A (puncturedFinitePoints (k := k))).obj
        (universalFamily a.obj.point) ⟶
      (curried (universalTorsors_forget (H := H) e f)).obj (upSmall.{u}.obj a)) := by
  let m (z : (puncturedFinitePoints (k := k)).FullSubcategory) :
      (universalFamily a.obj.point).toSectionObj.obj z ⟶
        (universalTorsors (H := H) e f).obj (z, a) := 𝟙 _
  exact ⟨⟨{ app := fun x ↦ upSmall.{u}.map (m (downSmall.{u}.obj x))
            naturality := fun x y g ↦ by
              refine (upSmall.{u}.map_comp _ _).symm.trans (Eq.trans ?_ (upSmall.{u}.map_comp _ _))
              refine congrArg upSmall.{u}.map ((Category.comp_id _).trans
                (Eq.trans ?_ (Category.id_comp _).symm))
              exact LocallyTrivialTorsor.Hom.ext rfl
                (universalTorsors_map_toAlgHom e f a (downSmall.{u}.map g)).symm },
    fun _ ↦ rfl⟩⟩

variable (hΨ : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ)
  {BG : Prestack k} {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}

/-- **A map out of the punctured line that leads to the constant family has the sections of a
small vector.** -/
theorem exists_smallVector_of_transports [Algebra.Smooth k H]
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (φ : A ⟶ T) (hsurj : Function.Surjective φ.hom)
    (hsq : ∀ x y, φ.hom x = 0 → φ.hom y = 0 → x * y = 0)
    {y : (pullback (mappingFibration
        (ClassicalPrestack.ofFunctor
        (pointsFunctorOf k (pullback (chartIncl k 0) (chartIncl k 1)))).deRham.obj BG.obj).hom
      (SSet.const (X := Δ[0])
        ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))) _⦋0⦌}
    {y₀ : (pullback (mappingFibration
        (ClassicalPrestack.ofFunctor
        (pointsFunctorOf k (pullback (chartIncl k 0) (chartIncl k 1)))).deRham.obj BG.obj).hom
      (SSet.const (X := Δ[0])
        ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm T)))) _⦋0⦌}
    (hy : Transports (edgeClass (discreteEdge φ)) y y₀)
    (hy₀ : SSet.π₀.mk ((pushedSections (isReducedCoordinate_overlap k) e T hΨ BG.obj).app _ y₀) =
      SSet.π₀.mk ((familyPoints (isReducedCoordinate_overlap k) e T ψ).app _
        (nerveEquiv.symm (TorsorFamily.constant H T puncturedFinitePoints)))) :
    ∃ a : SmallVectors H φ.hom,
      SSet.π₀.mk ((pushedSections (isReducedCoordinate_overlap k) e A hΨ BG.obj).app _ y) =
        SSet.π₀.mk ((toMapOver (chartValues (isReducedCoordinate_overlap k) e A) ψ).app (op ⦋0⦌)
          (nerveEquiv.symm
            ((curried (universalTorsors_forget (H := H) e φ.hom)).obj (upSmall.{u}.obj a)))) := by
  let hc := isReducedCoordinate_overlap k
  obtain ⟨S', hS⟩ := (isWeakEquivalence_familyPoints hc e A ψ hψ).bijective_mapπ₀.2
    (SSet.π₀.mk ((pushedSections hc e A hΨ BG.obj).app _ y))
  obtain ⟨S₀, rfl⟩ := SSet.π₀.mk_surjective S'
  obtain ⟨S, rfl⟩ := nerveEquiv.symm.surjective S₀
  replace hS := ((SSet.mapπ₀_mk _ _).symm.trans hS).symm
  obtain ⟨r⟩ := exists_baseMap_of_transports hc e hΨ φ hψ hy hS hy₀
  obtain ⟨x, hx, ⟨α⟩⟩ := exists_universalFamily_hom hsurj hsq r
  let a : SmallVectors H φ.hom := ⟨⟨x⟩, hx⟩
  obtain ⟨g⟩ := nonempty_hom_curried_universal e a
  refine ⟨a, (hS.trans (π₀_mk_familyPoints hc e A S)).trans ?_⟩
  exact SSet.π₀.sound ((nerve.edgeMk
    ((TorsorFamily.toSmallSection H A puncturedFinitePoints).map α ≫ g)).map
      (toMapOver (chartValues hc e A) ψ))

end LanglandsStatement.ProjectiveLine

end
