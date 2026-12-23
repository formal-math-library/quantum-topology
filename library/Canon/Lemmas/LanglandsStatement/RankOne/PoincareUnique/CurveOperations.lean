import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.Symmetry
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.CurveFibres

/-!
# Natural homomorphisms on the line classes of products with a curve

A homomorphism from the line classes of `X × V` to those of `V × S`, natural in the scheme `V` and
trivial on the diagonal of the curve `X`, is trivial on the universal bundle of the Jacobian: over a
rational point of `S` the image is multiplicative for the addition, and trivial on the curve away
from a point, where the universal bundle is `O(y - x)`.

See more: Milne, *Jacobian varieties*, Section 6.

## Main results

* `LanglandsSpectral.RankOne.apply_graphIdealClass_eq_one`: graphs.
* `LanglandsSpectral.RankOne.apply_universal_eq_one`: the universal bundle.
* `LanglandsSpectral.RankOne.apply_snd_pointIdealClass_eq_one`: points of the second factor.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open ClassicalLanglands DerivedGeometry AlgebraicGeometry.Scheme AlgebraicSet
open ClassicalLanglands.Picard (TwoChartCover)
open AlgebraicGeometry.Autoduality (curveMap graphIdealClass along_graphIdealClass pointIdealClass
  along_whiskerLeft_mul_graphIdealClass)
open AlgebraicGeometry.Scheme.LineClass (along mk_eq_mk_iff along_along along_one along_mul)
open scoped MonObj

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [IsAlgClosed k] {X S : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {w : ∀ V : (qcsSchemes k).FullSubcategory,
    (X ⊗ V.obj).left.LineClass →* (V.obj ⊗ S).left.LineClass}
  (hw : ∀ (V V' : (qcsSchemes k).FullSubcategory) (f : V' ⟶ V)
    (a : (X ⊗ V.obj).left.LineClass), w V' (along (X ◁ f.hom) a) = along (f.hom ▷ S) (w V a))
  {hX : qcsSchemes k X} (hΔ : w ⟨X, hX⟩ (graphIdealClass (𝟙 X)) = 1)

include hw hΔ

/-- **Graphs have trivial image** if the diagonal has. -/
theorem apply_graphIdealClass_eq_one (V : (qcsSchemes k).FullSubcategory) (y : V.obj ⟶ X) :
    w V (graphIdealClass y) = 1 := by
  have h := hw ⟨X, hX⟩ V (ObjectProperty.homMk y) (graphIdealClass (𝟙 X))
  rwa [hΔ, along_one, show along (X ◁ (ObjectProperty.homMk y : V ⟶ ⟨X, hX⟩).hom)
    (graphIdealClass (𝟙 X)) = graphIdealClass y from
      (along_graphIdealClass _ _).trans (congrArg _ (Category.comp_id y))] at h

variable {p : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X} (C : TwoChartCover X.hom)
  {A : Over (Spec (CommRingCat.of k))} (r : (picardDegreeFunctor p 0).RepresentableBy A)

/-- The image of the universal bundle on the curve is that of the point of the second factor. -/
theorem along_apply_universal {U : RigidifiedLineBundle p A}
    (hU : (r.homEquiv (𝟙 A)).1 = Quotient.mk'' U) (hA : qcsSchemes k A) :
    along (curveMap r ▷ S) (w ⟨A, hA⟩ (LineClass.mk U.bundle.1 U.bundle.2)) =
      w ⟨X, hX⟩ (along (snd X X) (pointIdealClass p)) := by
  have h := congrArg (w ⟨X, hX⟩) (along_whiskerLeft_mul_graphIdealClass (x := p) (f := curveMap r)
    (u := LineClass.mk U.bundle.1 U.bundle.2) (fun a => UniversalClass.along_lift_eq_one U a)
    fun y => mk_eq_mk_iff.2 (Autoduality.nonempty_tensor_curveMap_iso r hU y))
  have e : along (fst X X) (pointIdealClass p) = graphIdealClass (toUnit X ≫ p) := by
    rw [pointIdealClass, along_along, ← along_graphIdealClass]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [map_mul, map_mul, hΔ, _root_.mul_one, e,
    apply_graphIdealClass_eq_one hw hΔ ⟨X, hX⟩ (toUnit X ≫ p), _root_.one_mul] at h
  exact (hw ⟨A, hA⟩ ⟨X, hX⟩ (ObjectProperty.homMk (curveMap r)) _).symm.trans h

/-- **Natural homomorphisms trivial on the diagonal are trivial on the universal bundle.** -/
theorem apply_universal_eq_one :
    letI := jacobianGrpObj C p r
    ∀ [IsAbelianVariety A] {D : Over (Spec (CommRingCat.of k))} {Pd : RigidifiedLineBundle η[A] D},
      IsDualAbelianVariety A D Pd →
    ∀ (φ : D ≅ A) {U : RigidifiedLineBundle p A}, (r.homEquiv (𝟙 A)).1 = Quotient.mk'' U →
      (∀ (T : Over (Spec (CommRingCat.of k))) (y : T ⟶ D),
        Nonempty ((Scheme.Modules.pullback (X ◁ (y ≫ φ.hom)).left).obj U.bundle.1 ≅
          (Scheme.Modules.pullback (curveMap r ▷ T).left).obj
            ((Scheme.Modules.pullback (A ◁ y).left).obj Pd.bundle.1))) →
    ∀ [IsReduced S.left] [LocallyOfFiniteType S.hom] (hA : qcsSchemes k A),
      w ⟨A, hA⟩ (LineClass.mk U.bundle.1 U.bundle.2) = 1 := by
  let := jacobianGrpObj C p r
  intro _ D Pd hPd φ U hU hφ _ _ hA
  let A₀ : (qcsSchemes k).FullSubcategory := ⟨A, hA⟩
  let X₀ : (qcsSchemes k).FullSubcategory := ⟨X, hX⟩
  let u : (X ⊗ A).left.LineClass := LineClass.mk U.bundle.1 U.bundle.2
  let e : (A ⊗ S).left.LineClass := w A₀ u
  have hm : along (μ[A] ▷ S) e = along (fst A A ▷ S) e * along (snd A A ▷ S) e := by
    have h : along (X ◁ μ[A]) u = along (X ◁ fst A A) u * along (X ◁ snd A A) u := by
      rw [show μ[A] = fst A A * snd A A by
        rw [Hom.mul_def, lift_fst_snd, Category.id_comp]]
      exact mk_eq_mk_iff.2 (nonempty_pullback_mul_iso C p r hU (A ⊗ A) (fst A A) (snd A A))
    have h' := congrArg (w (A₀ ⊗ A₀)) h
    rw [map_mul] at h'
    exact (hw A₀ (A₀ ⊗ A₀) (ObjectProperty.homMk μ[A]) u).symm.trans (h'.trans
      (congrArg₂ (· * ·) (hw A₀ (A₀ ⊗ A₀) (fst A₀ A₀) u) (hw A₀ (A₀ ⊗ A₀) (snd A₀ A₀) u)))
  have hc : along (curveMap r ▷ S) e = w X₀ (along (snd X X) (pointIdealClass p)) :=
    along_apply_universal hw hΔ r hU hA
  have : IsIntegral X.left := CurveBridge.isIntegral X.hom
  let x : closedPoints X.left := ⟨p.left.base (IsLocalRing.closedPoint k), by
    have : IsClosedImmersion (p.left ≫ X.hom) := by
      rw [show p.left ≫ X.hom = 𝟙 _ from Over.w p]; infer_instance
    have : IsClosedImmersion p.left := IsClosedImmersion.of_comp _ X.hom
    let : Unique (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
      inferInstanceAs (Unique (PrimeSpectrum k))
    rw [mem_closedPoints_iff, Subsingleton.elim (IsLocalRing.closedPoint k) default,
      ← Set.range_unique]
    exact p.left.isClosedEmbedding.isClosed_range⟩
  have hx : ∀ q, p.left q = x.1 :=
    fun q => congrArg _ (Subsingleton.elim (α := PrimeSpectrum k) _ _)
  let U₀ : (qcsSchemes k).FullSubcategory := ⟨openOver (punctured x), by
    have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    exact ⟨inferInstanceAs (QuasiCompact ((punctured x).ι ≫ X.hom)),
      inferInstanceAs (IsSeparated ((punctured x).ι ≫ X.hom))⟩⟩
  let j : U₀ ⟶ X₀ := ObjectProperty.homMk (openι (punctured x))
  have hj : along (j.hom ▷ S) (along (curveMap r ▷ S) e) = 1 := by
    rw [hc, ← hw X₀ U₀ j, along_along, whiskerLeft_snd, ← along_along,
      show along j.hom (pointIdealClass p) = 1 from pullback_punctured_pointIdealClass p x hx,
      along_one, map_one]
  refine eq_one_of_multiplicative_of_forall_fibre r hU hPd φ hφ hm fun s => ?_
  refine along_eq_one_of_punctured r hU hPd φ hφ (multiplicative_along s hm) x
    (nonempty_punctured X.hom x) hx ?_
  have h := congrArg (along (U₀.obj ◁ s)) hj
  rw [along_one] at h
  refine Eq.trans ?_ h
  simp only [along_along]
  congr 1
  simp only [← whisker_exchange]
  simp only [← whisker_exchange_assoc]
  rfl

/-- The points of the second factor have trivial image. -/
theorem apply_snd_pointIdealClass_eq_one :
    letI := jacobianGrpObj C p r
    ∀ [IsAbelianVariety A] {D : Over (Spec (CommRingCat.of k))} {Pd : RigidifiedLineBundle η[A] D},
      IsDualAbelianVariety A D Pd →
    ∀ (φ : D ≅ A) {U : RigidifiedLineBundle p A}, (r.homEquiv (𝟙 A)).1 = Quotient.mk'' U →
      (∀ (T : Over (Spec (CommRingCat.of k))) (y : T ⟶ D),
        Nonempty ((Scheme.Modules.pullback (X ◁ (y ≫ φ.hom)).left).obj U.bundle.1 ≅
          (Scheme.Modules.pullback (curveMap r ▷ T).left).obj
            ((Scheme.Modules.pullback (A ◁ y).left).obj Pd.bundle.1))) →
    ∀ [IsReduced S.left] [LocallyOfFiniteType S.hom] (_ : qcsSchemes k A),
      w ⟨X, hX⟩ (along (snd X X) (pointIdealClass p)) = 1 := by
  let := jacobianGrpObj C p r
  intro _ D Pd hPd φ U hU hφ _ _ hA
  rw [← along_apply_universal hw hΔ r hU hA,
    apply_universal_eq_one hw hΔ C r hPd φ hU hφ hA, along_one]

end LanglandsSpectral.RankOne

end
