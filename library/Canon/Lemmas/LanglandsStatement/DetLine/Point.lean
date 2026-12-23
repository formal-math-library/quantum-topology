import Canon.ClassicalLanglands.BunStack
import Canon.ClassicalLanglands.SquareRootDet
import Canon.Lemmas.ClassicalLanglands.BunDeterminant.PointWeight
import Canon.Lemmas.LanglandsStatement.DetLine.AffineMotions

/-!
# A translation that halves the determinant bundle of the affine motions over a point

On bundles for `𝔾ₘ ⋉ 𝔾ₐ` over the curve `Spec k`, translation by the scaling `x ↦ 2 x` is an
automorphism of the trivial family, and pulling back along it halves the global sections of `det_G`:
its adjoint action has determinant two.

## Main results

* `ClassicalLanglands.Bun.detValue_translate_add`.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  HopfAlgebra

namespace ClassicalLanglands.Bun

variable (k : Type) [Field k]

/-- The group of affine motions of the line. -/
abbrev motions : Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of (AffineMotions.CoordRing k))).asOver (Spec (CommRingCat.of k))

/-- The affine motions are flat. -/
instance flat_motions : Flat (motions k).hom :=
  (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)

/-- The affine motions are of finite presentation. -/
instance lfp_motions : LocallyOfFinitePresentation (motions k).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
    (RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance))

/-- The trivial family over the point as a point of the stack. -/
def pointBunPoint : BunPoint (pointCurve k) (motions k) where
  algebra := CommAlgCat.of k k
  torsor := SchemeTorsor.trivial (motions k) _

variable [CharZero k]

/-- The translation by a scaling as an automorphism of that point. -/
def scalingAut : pointBunPoint k ⟶ pointBunPoint k where
  map := 𝟙 _
  torsor := (SchemeTorsor.MapOver.idMap _ rfl).compOver
    (translate (AffineMotions.scaling (k := k))).map (by
      rw [Category.id_comp]
      exact congrArg (pointCurve k ◁ ·)
        ((algSpec (CommRingCat.of k)).map_id (op (CommAlgCat.of k k))).symm)

/-- The scaling of the point, read as a map of the trivial family. -/
def scalingFamilyMap :
    pointFamily k (AffineMotions.CoordRing k) ⟶ pointFamily k (AffineMotions.CoordRing k) :=
  ⟨(algSpec (CommRingCat.of k)).map (scalingAut k).map.op, (scalingAut k).torsor⟩

omit [CharZero k] in
/-- The identity of `k` gives the identity of the base. -/
theorem algSpec_map_id_point :
    (algSpec (CommRingCat.of k)).map (𝟙 (CommAlgCat.of k k)).op = 𝟙 (pointBase k) :=
  (algSpec (CommRingCat.of k)).map_id _

/-- The scaling of the point is the translation on total spaces. -/
theorem scalingAut_torsor_hom : (scalingAut k).torsor.hom =
    𝟙 _ ≫ (translate (AffineMotions.scaling (k := k))).map.hom := rfl

/-- It is the translation. -/
theorem scalingFamilyMap_eq : scalingFamilyMap k = translate (AffineMotions.scaling (k := k)) :=
  Bun.Hom.ext' (a := pointFamily k _) (b := pointFamily k _) (algSpec_map_id_point k)
    ((scalingAut_torsor_hom k).trans (Category.id_comp _))

omit [CharZero k] in
/-- The identity of the point is the identity of the total space. -/
theorem id_torsor_hom : (𝟙 (pointBunPoint k) : pointBunPoint k ⟶ _).torsor.hom =
    𝟙 (pointBunPoint k).torsor.tot := rfl

omit [CharZero k] in
/-- The total space of the point is that of the trivial family. -/
theorem id_tot : 𝟙 (pointBunPoint k).torsor.tot =
    (𝟙 (pointFamily k (AffineMotions.CoordRing k)) :
      pointFamily k (AffineMotions.CoordRing k) ⟶ _).map.hom := rfl

omit [CharZero k] in
/-- The identity of the point, read as a map of the trivial family, is the identity. -/
theorem idFamilyMap_eq :
    (⟨(algSpec (CommRingCat.of k)).map (𝟙 (pointBunPoint k) : pointBunPoint k ⟶ _).map.op,
        (𝟙 (pointBunPoint k) : pointBunPoint k ⟶ _).torsor⟩ :
      pointFamily k (AffineMotions.CoordRing k) ⟶ pointFamily k (AffineMotions.CoordRing k)) =
      𝟙 (pointFamily k (AffineMotions.CoordRing k)) :=
  Bun.Hom.ext' (a := pointFamily k _) (b := pointFamily k _) (algSpec_map_id_point k)
    ((id_torsor_hom k).trans (id_tot k))

/-- The value of `det_G` on a global section along a map of a family to itself. -/
def detValue {k : Type} [Field k] {H : Type} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {C : Over (Spec (CommRingCat.of k))}
    {a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (f : a ⟶ a)
    (s : Γ((detAdjoint H C).obj a, ⊤)) : Γ((detAdjoint H C).obj a, ⊤) :=
  ((detAdjoint H C).map f).app ⊤ (Scheme.Modules.pullbackSec f.base.left _ ⊤ s)

/-- A map that is half of another one has half its values. -/
theorem app_add_app_of_eq_scale {Y : Scheme} {N : Y.Modules} {b : Y ⟶ Y}
    {F G : (Scheme.Modules.pullback b).obj N ⟶ N} {c : Γ(Y, ⊤)} (hc : c + c = 1)
    (h : F = G ≫ N.scale c) (s : Γ((Scheme.Modules.pullback b).obj N, ⊤)) :
    F.app ⊤ s + F.app ⊤ s = G.app ⊤ s := by
  subst h
  refine (add_smul _ _ (G.app ⊤ s)).symm.trans ((congrArg (· • G.app ⊤ s) ?_).trans (one_smul _ _))
  rw [← map_add, hc, map_one]

/-- **The scaling halves the sections of `det_G`.** -/
theorem detValue_translate_add
    (s : Γ((detAdjoint _ (pointCurve k)).obj (pointFamily k (AffineMotions.CoordRing k)), ⊤)) :
    detValue (translate (AffineMotions.scaling (k := k))) s +
      detValue (translate (AffineMotions.scaling (k := k))) s = detValue (𝟙 _) s :=
  app_add_app_of_eq_scale (c := (Scheme.ΓSpecIso (CommRingCat.of k)).inv 2⁻¹)
    (by rw [← map_add, ← two_mul, mul_inv_cancel₀ two_ne_zero, map_one])
    (normalisedDet_map_translate (isLocallyFreeOfRank_pointModule k)
      (adjointComodule k (AffineMotions.CoordRing k)) (AffineMotions.scaling (k := k)) (c := 2⁻¹)
      (by rw [AffineMotions.det_pointOp_scaling, pow_one, mul_inv_cancel₀ two_ne_zero])) _

end ClassicalLanglands.Bun

end
