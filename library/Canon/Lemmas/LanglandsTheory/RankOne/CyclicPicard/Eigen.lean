import Canon.Lemmas.ClassicalLanglands.ConstantPicardMap
import Canon.Lemmas.DerivedGeometry.CoherentSheavesIso
import Canon.Lemmas.DerivedGeometry.LineBundleInvariance
import Canon.Lemmas.DerivedGeometry.StructureSheafLineBundle
import Canon.Lemmas.LanglandsTheory.RankOne.CyclicPicard.Example
import Canon.Lemmas.LanglandsStatement.RankOne.BasePoint
import Canon.Lemmas.LanglandsStatement.RankOne.ConstantSystem
import Canon.Lemmas.LanglandsStatement.RankOne.EigenRestriction
import Canon.Lemmas.LanglandsTheory.RankOne.CyclicPicard.Generator

/-!
# Eigen line bundles of a local system that is not self-inverse

On `Spec k`, for `k` the ring of two planes glued along a hyperbola, a generator `L` of the line
bundles on the point gives a local system of rank one that is neither trivial nor its own inverse.
The pullbacks of `L` and of its inverse to `Pic_dR` are eigen line bundles of it, with different
signs, and that of the square of `L` is none.  The extra clauses say which sign fails, so that
each single-sign variant of the notion contradicts them.  Here an eigen line bundle of a local
system is a line bundle on `Pic_dR` that restricts to the local system or to its inverse.

## Main results

* `LanglandsTheory.RankOne.CyclicPicard.exists_eigen_signs`: the eigen line bundles of both signs
  and the line bundle that is none.
* `LanglandsTheory.RankOne.CyclicPicard.exists_eigen_dual`: for a generator an eigen line bundle
  can restrict to the inverse of the local system alone.
* `LanglandsTheory.RankOne.CyclicPicard.exists_generator_first_power`: for the generator the first
  power alone and natural powers alone do not give all line bundles.
-/

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack ClassicalLanglands LanglandsStatement

noncomputable section

namespace LanglandsTheory.RankOne.CyclicPicard

universe u

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Inverses are kept by pullback. -/
theorem hasUnitTensor_pullback {Y W : Prestack k} (f : W ⟶ Y)
    {x y : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (h : HasUnitTensor Y x y) :
    HasUnitTensor W ((underlyingPullback f).app (op ⦋0⦌) x)
      ((underlyingPullback f).app (op ⦋0⦌) y) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨o, ho, ho₀⟩ := h
  have hF := isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) f
  refine ⟨(Prestack.pullback f).app _ o, ?_, (congrArg
    (fun z => InfinityCat.IsTensorOf (qcohProj _) z _) (funext fun i => i.elim0)).mp (ho₀.map hF)⟩
  refine (congrArg (fun z => InfinityCat.IsTensorOf (qcohProj _) z _) ?_).mp (ho.map hF)
  funext i
  fin_cases i <;> rfl

/-- Powers are kept by pullback. -/
theorem isPowerOf_pullback {Y W : Prestack k} (f : W ⟶ Y) {n : ℕ}
    {x y : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (h : IsPowerOf (qcohProj Y) n x.1 y.1) :
    IsPowerOf (qcohProj W) n ((underlyingPullback f).app (op ⦋0⦌) x).1
      ((underlyingPullback f).app (op ⦋0⦌) y).1 := by
  have := quasicategory_dgAlgebra k
  exact h.map (isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) f)

omit [Algebra ℚ k] in
/-- Two maps to the point agree. -/
theorem map_point_ext {Y : Prestack k} (f g : Y ⟶ point k) : f = g := by
  ext1
  ext1
  exact ((Category.comp_id _).symm.trans (Prestack.Hom.points_proj f)).trans
    ((Category.comp_id _).symm.trans (Prestack.Hom.points_proj g)).symm

variable (k) in
/-- `Spec k` over itself. -/
abbrev baseScheme : Over (Spec (CommRingCat.of k)) :=
  Over.mk (𝟙 (Spec (CommRingCat.of k)))

/-- A sheaf on the point, constant on the de Rham prestack of `Spec k`, gives itself back at the
point of `Spec k`. -/
theorem pullback_baseSection (x : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌) :
    (underlyingPullback (BasePoint.baseSection k)).app (op ⦋0⦌)
      ((underlyingPullback (toPoint (schemeDeRham (baseScheme k)))).app (op ⦋0⦌) x) = x := by
  rw [Prestack.underlyingPullback_underlyingPullback, map_point_ext (_ ≫ toPoint _) (𝟙 (point k)),
    Prestack.underlyingPullback_refl]
  rfl

/-- The local system of the point of `LS` given by the map to the point is the constant one. -/
theorem bundleOfPoint_base (L : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌) :
    bundleOfPoint L (pointOfSystem (toPoint (schemeDeRham (baseScheme k)))) =
      (underlyingPullback (toPoint (schemeDeRham (baseScheme k)))).app (op ⦋0⦌) L := by
  rw [bundleOfPoint, universalBundle, Prestack.underlyingPullback_underlyingPullback,
    lift_pointOfSystem_eval]

/-- Sheaves on the point are isomorphic once their constant sheaves on `(Spec k)_dR` are. -/
theorem nonempty_iso_of_constant {x y : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    (h : Nonempty (hoObj ((underlyingPullback (toPoint (schemeDeRham (baseScheme k)))).app
        (op ⦋0⦌) x) ≅
      hoObj ((underlyingPullback (toPoint (schemeDeRham (baseScheme k)))).app (op ⦋0⦌) y))) :
    Nonempty (hoObj x ≅ hoObj y) := by
  have h' := ZeroOnPoint.map_iso (underlyingPullback (BasePoint.baseSection k)) h
  rwa [pullback_baseSection, pullback_baseSection] at h'

/-- Sheaves on the point are inverse once their constant sheaves on `(Spec k)_dR` are. -/
theorem hasUnitTensor_of_constant {x y : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    (h : HasUnitTensor _ ((underlyingPullback (toPoint (schemeDeRham (baseScheme k)))).app
        (op ⦋0⦌) x)
      ((underlyingPullback (toPoint (schemeDeRham (baseScheme k)))).app (op ⦋0⦌) y)) :
    HasUnitTensor (point k) x y := by
  have h' := hasUnitTensor_pullback (BasePoint.baseSection k) h
  rwa [pullback_baseSection, pullback_baseSection] at h'

/-- The pullback of a sheaf on the point to `Pic_dR`. -/
abbrev constantBundle (x : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌) :
    (QCoh (picardPrestack (baseScheme k)).deRham : SSet.{u + 1}) _⦋0⦌ :=
  (underlyingPullback (toPoint (picardPrestack (baseScheme k)).deRham)).app (op ⦋0⦌) x

/-- The restriction along the constant map to the Picard prestack. -/
abbrev restrictBase (d : (QCoh (picardPrestack (baseScheme k)).deRham : SSet.{u + 1}) _⦋0⦌) :
    (QCoh (schemeDeRham (baseScheme k)) : SSet.{u + 1}) _⦋0⦌ :=
  (underlyingPullback (ClassicalPrestack.deRhamMap (constantPicardMap (baseScheme k)) :
    schemeDeRham (baseScheme k) ⟶ _)).app (op ⦋0⦌) d

/-- The restriction of a constant bundle is constant. -/
theorem restrictBase_constantBundle (x : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌) :
    restrictBase (constantBundle x) =
      (underlyingPullback (toPoint (schemeDeRham (baseScheme k)))).app (op ⦋0⦌) x := by
  rw [restrictBase, constantBundle, Prestack.underlyingPullback_underlyingPullback]
  exact congrArg (fun f => (underlyingPullback f).app (op ⦋0⦌) x) (map_point_ext _ _)

/-- The constant bundle of a line bundle is a line bundle that restricts to the constant local
system of `L` or to its inverse exactly when its sheaf is `L` or inverse to `L`. -/
theorem isEigenLineBundle_constantBundle_iff {L x : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    (hx : IsLineBundle (point k) x) :
    (IsLineBundle _ (constantBundle x) ∧
      (Nonempty (hoObj (restrictBase (constantBundle x)) ≅
          hoObj (bundleOfPoint L (pointOfSystem (toPoint (schemeDeRham (baseScheme k)))))) ∨
        HasUnitTensor _ (restrictBase (constantBundle x))
          (bundleOfPoint L (pointOfSystem (toPoint (schemeDeRham (baseScheme k))))))) ↔
      Nonempty (hoObj x ≅ hoObj L) ∨ HasUnitTensor (point k) x L := by
  have e := restrictBase_constantBundle x
  have hb := bundleOfPoint_base L
  constructor
  · rintro ⟨-, h | h⟩
    · exact Or.inl (nonempty_iso_of_constant
        ⟨eqToIso (congrArg hoObj e.symm) ≪≫ h.some ≪≫ eqToIso (congrArg hoObj hb)⟩)
    · exact Or.inr (hasUnitTensor_of_constant ((congrArg₂ (HasUnitTensor _) e hb).mp h))
  · refine fun h => ⟨hx.pullback _, h.imp (fun h => ?_) fun h => ?_⟩
    · obtain ⟨i⟩ :=
        ZeroOnPoint.map_iso (underlyingPullback (toPoint (schemeDeRham (baseScheme k)))) h
      exact ⟨eqToIso (congrArg hoObj e) ≪≫ i ≪≫ eqToIso (congrArg hoObj hb.symm)⟩
    · exact (congrArg₂ (HasUnitTensor _) e hb).mpr (hasUnitTensor_pullback _ h)

/-- **Eigen line bundles of both signs.**  For a local system `E` on `(Spec k)_dR`, `k` two planes
glued along a hyperbola, that is neither trivial nor self-inverse: an eigen line bundle restricting
to `E` and not to its inverse, one restricting to the inverse and not to `E`, and a line bundle
restricting to the square of `E` that is none. -/
theorem exists_eigen_signs :
    ∃ (L : (QCoh (point GluedPlanes) : SSet.{1}) _⦋0⦌)
      (σ : point GluedPlanes ⟶ localSystems (baseScheme GluedPlanes) (point GluedPlanes))
      (d d' e : (QCoh (picardPrestack (baseScheme GluedPlanes)).deRham : SSet.{1}) _⦋0⦌),
      IsEmpty (hoObj (bundleOfPoint L σ) ≅ hoObj (structureSheaf _)) ∧
      (IsLineBundle _ d ∧ (Nonempty (hoObj (restrictBase d) ≅ hoObj (bundleOfPoint L σ)) ∨
        HasUnitTensor _ (restrictBase d) (bundleOfPoint L σ))) ∧
      ¬ HasUnitTensor _ (restrictBase d) (bundleOfPoint L σ) ∧
      (IsLineBundle _ d' ∧ (Nonempty (hoObj (restrictBase d') ≅ hoObj (bundleOfPoint L σ)) ∨
        HasUnitTensor _ (restrictBase d') (bundleOfPoint L σ))) ∧
      IsEmpty (hoObj (restrictBase d') ≅ hoObj (bundleOfPoint L σ)) ∧
      IsLineBundle _ e ∧
      IsPowerOf (qcohProj _) 2 (bundleOfPoint L σ).1 (restrictBase e).1 ∧
      ¬ (IsLineBundle _ e ∧ (Nonempty (hoObj (restrictBase e) ≅ hoObj (bundleOfPoint L σ)) ∨
        HasUnitTensor _ (restrictBase e) (bundleOfPoint L σ))) := by
  obtain ⟨g₀, hg₀⟩ := exists_generator_pic
  obtain ⟨g, -, hfree⟩ := exists_generator_zeroHomology GluedPlanes hg₀
  have hR := deg_groundSemifree_eq_bot GluedPlanes
  obtain ⟨L, hL, hLc⟩ := exists_lineBundle_hasClass GluedPlanes g
  obtain ⟨M, hM, hMc⟩ := exists_lineBundle_hasClass GluedPlanes g⁻¹
  obtain ⟨S, hS, hSc⟩ := exists_lineBundle_hasClass GluedPlanes (g ^ 2)
  obtain ⟨t, ht⟩ := exists_isPowerOf L 2
  have htc : HasClass (value t) (g ^ 2) := hasClass_of_isPowerOf GluedPlanes ht hLc
  have ht' : IsLineBundle (point GluedPlanes) t :=
    hS.of_iso (nonempty_hoObj_iso_iff.2 ((htc.nonempty_iso_iff hR hSc).2 rfl)).some
  refine ⟨L, pointOfSystem (toPoint _), constantBundle L, constantBundle M, constantBundle t, ?_,
    (isEigenLineBundle_constantBundle_iff hL).2 (Or.inl ⟨Iso.refl _⟩), ?_,
    (isEigenLineBundle_constantBundle_iff hM).2
      (Or.inr ((hasUnitTensor_iff_mul_eq_one GluedPlanes hMc hLc).2 (inv_mul_cancel g))), ?_,
    ht'.pullback _, ?_, ?_⟩
  · refine ⟨fun i => ?_⟩
    have h : Nonempty (hoObj ((underlyingPullback (toPoint (schemeDeRham
          (baseScheme GluedPlanes)))).app (op ⦋0⦌) L) ≅
        hoObj ((underlyingPullback (toPoint (schemeDeRham (baseScheme GluedPlanes)))).app (op ⦋0⦌)
          (structureSheaf (point GluedPlanes)))) :=
      ⟨eqToIso (congrArg hoObj (bundleOfPoint_base L).symm) ≪≫ i ≪≫
        eqToIso (congrArg hoObj (Subtype.ext (pullback_structureSheaf _)).symm)⟩
    have e := (hLc.nonempty_iso_iff hR (hasClass_structureSheaf GluedPlanes)).1
      (nonempty_hoObj_iso_iff.1 (nonempty_iso_of_constant h))
    exact one_ne_zero (hfree 1 (by rw [zpow_one, e]))
  · intro h
    have e := (hasUnitTensor_iff_mul_eq_one GluedPlanes hLc hLc).1
      (hasUnitTensor_of_constant ((congrArg₂ (HasUnitTensor _) (restrictBase_constantBundle L)
        (bundleOfPoint_base L)).mp h))
    exact two_ne_zero (hfree 2 (by rw [zpow_two, e]))
  · refine ⟨fun i => ?_⟩
    have e := (hMc.nonempty_iso_iff hR hLc).1 (nonempty_hoObj_iso_iff.1 (nonempty_iso_of_constant
      ⟨eqToIso (congrArg hoObj (restrictBase_constantBundle M).symm) ≪≫ i ≪≫
        eqToIso (congrArg hoObj (bundleOfPoint_base L))⟩))
    exact two_ne_zero (hfree 2 (by rw [zpow_two, mul_eq_one_iff_eq_inv, e]))
  · exact (congrArg₂ (fun x y => IsPowerOf (qcohProj _) 2 x y)
      (congrArg Subtype.val (bundleOfPoint_base L))
      (congrArg Subtype.val (restrictBase_constantBundle t))).mpr (isPowerOf_pullback _ ht)
  · intro h
    rcases (isEigenLineBundle_constantBundle_iff ht').1 h with h | h
    · have e := (htc.nonempty_iso_iff hR hLc).1 (nonempty_hoObj_iso_iff.1 h)
      exact one_ne_zero (hfree 1 (by
        rw [zpow_one]
        exact mul_eq_left.1 ((pow_two g).symm.trans e)))
    · have e := (hasUnitTensor_iff_mul_eq_one GluedPlanes htc hLc).1 h
      exact three_ne_zero (hfree 3 (by
        rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, pow_succ, e]))

/-- For a generator an eigen line bundle can restrict to the inverse of the local system alone. -/
theorem exists_eigen_dual :
    ∃ (L : (QCoh (point GluedPlanes) : SSet.{1}) _⦋0⦌)
      (σ : point GluedPlanes ⟶ localSystems (baseScheme GluedPlanes) (point GluedPlanes))
      (d : (QCoh (picardPrestack (baseScheme GluedPlanes)).deRham : SSet.{1}) _⦋0⦌),
      IsGeneratingLineBundle (point GluedPlanes) L ∧
      (IsLineBundle _ d ∧ (Nonempty (hoObj (restrictBase d) ≅ hoObj (bundleOfPoint L σ)) ∨
        HasUnitTensor _ (restrictBase d) (bundleOfPoint L σ))) ∧
      IsEmpty (hoObj (restrictBase d) ≅ hoObj (bundleOfPoint L σ)) := by
  obtain ⟨L, M, hgen, hM, hinv, hne⟩ := exists_generator_and_inverse
  refine ⟨L, pointOfSystem (toPoint _), constantBundle M, hgen,
    (isEigenLineBundle_constantBundle_iff hM).2 (Or.inr hinv),
    ⟨fun i => hne.false (nonempty_iso_of_constant ⟨eqToIso
      (congrArg hoObj (restrictBase_constantBundle M).symm) ≪≫ i ≪≫
        eqToIso (congrArg hoObj (bundleOfPoint_base L))⟩).some⟩⟩

/-- **The first power alone and the natural powers alone do not suffice.**  The generator `L`
has an inverse that is no natural power, and its first power is neither isomorphic nor inverse to
the structure sheaf, which is a line bundle. -/
theorem exists_generator_first_power :
    ∃ L M : (QCoh (point GluedPlanes) : SSet.{1}) _⦋0⦌,
      IsGeneratingLineBundle (point GluedPlanes) L ∧ IsLineBundle (point GluedPlanes) M ∧
      IsLineBundle (point GluedPlanes) (structureSheaf (point GluedPlanes)) ∧
      (∀ n t, IsPowerOf (qcohProj (point GluedPlanes)) n L.1 t.1 →
        IsEmpty (hoObj M ≅ hoObj t)) ∧
      ∀ t, IsPowerOf (qcohProj (point GluedPlanes)) 1 L.1 t.1 →
        IsEmpty (hoObj (structureSheaf (point GluedPlanes)) ≅ hoObj t) ∧
          ¬ HasUnitTensor (point GluedPlanes) (structureSheaf (point GluedPlanes)) t := by
  obtain ⟨L, M, hgen, hM, hne, -⟩ := exists_generator_gluedPlanes
  obtain ⟨c, hLc⟩ := exists_hasClass_of_isLineBundle GluedPlanes hgen.1
  obtain ⟨d, hMc⟩ := exists_hasClass_of_isLineBundle GluedPlanes hM
  have hR := deg_groundSemifree_eq_bot GluedPlanes
  have hc : c ≠ 1 := by
    rintro rfl
    obtain ⟨n, t, ht, h⟩ := hgen.2 M hM
    have htc := hasClass_of_isPowerOf GluedPlanes ht hLc
    refine (hne n t ht).false (nonempty_hoObj_iso_iff.2 ((hMc.nonempty_iso_iff hR htc).2 ?_)).some
    rw [one_pow]
    rcases h with h | h
    · simpa using (hMc.nonempty_iso_iff hR htc).1 (nonempty_hoObj_iso_iff.1 h)
    · simpa using (hasUnitTensor_iff_mul_eq_one GluedPlanes hMc htc).1 h
  refine ⟨L, M, hgen, hM, Prestack.isLineBundle_structureSheaf _, hne, fun t ht => ?_⟩
  have htc := hasClass_of_isPowerOf GluedPlanes ht hLc
  refine ⟨⟨fun i => hc ?_⟩, fun h => hc ?_⟩
  · simpa using (((hasClass_structureSheaf GluedPlanes).nonempty_iso_iff hR htc).1
      (nonempty_hoObj_iso_iff.1 ⟨i⟩)).symm
  · simpa using (hasUnitTensor_iff_mul_eq_one GluedPlanes (hasClass_structureSheaf GluedPlanes)
      htc).1 h

end LanglandsTheory.RankOne.CyclicPicard

end
