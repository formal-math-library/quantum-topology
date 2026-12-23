import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ProperMaps
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.ClassicalLanglands.Curve
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ChartCover
import Canon.Lemmas.LanglandsStatement.TuplesPower
import Canon.LanglandsStatement.SpectralLocalisation

/-!
# Left adjointability of the powers of a curve

The diagonal of a surjection of labels is a closed immersion of powers, so its de Rham map is
universally left adjointable; the powers of a proper scheme are so over the point, given the
projective line.

## Main results

* `LanglandsStatement.isUniversallyLeftAdjointable_tuplesDiagonal`: the diagonals.
* `LanglandsStatement.isUniversallyLeftAdjointable_toPoint_tuplesDeRham`: the powers.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet AlgebraicGeometry

noncomputable section

namespace LanglandsStatement

open InfinityCat DerivedGeometry DerivedGeometry.Prestack AlgebraicGeometry.BeilinsonDrinfeld

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  [IsProper X.hom]

omit [CharZero k] in
/-- The diagonal of a surjection of labels is a closed immersion. -/
theorem isClosedImmersion_powerMap {ι κ : Type u} [Finite ι] [Finite κ] {φ : ι → κ}
    (hφ : Function.Surjective φ) : IsClosedImmersion (powerMap X φ).left := by
  obtain ⟨s, hs⟩ := hφ.hasRightInverse
  have e : powerMap X φ ≫ powerMap X s = 𝟙 _ := power_hom_ext fun i => by
    rw [coord_comp_powerMap, powerMap, coord_tuple, hs i]
  have := property_power_hom (X := X) @IsProper inferInstance κ
  have := property_power_hom (X := X) @IsProper inferInstance ι
  have : IsSeparated ((powerMap X s).left ≫ (power X κ).hom) :=
    (Over.w (powerMap X s)).symm ▸ inferInstance
  have : IsSeparated (powerMap X s).left := IsSeparated.of_comp _ (power X κ).hom
  have : IsClosedImmersion ((powerMap X φ).left ≫ (powerMap X s).left) := by
    rw [← Over.comp_left, e]
    exact inferInstanceAs (IsClosedImmersion (𝟙 _))
  exact IsClosedImmersion.of_comp (powerMap X φ).left (powerMap X s).left

omit [CharZero k] in
/-- The powers are separated and of finite type. -/
theorem isSeparatedFiniteType_power (ι : Type u) [Finite ι] :
    IsSeparatedFiniteType (power X ι) :=
  have := property_power_hom (X := X) @IsProper inferInstance ι
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- **The diagonals are universally left adjointable.** -/
theorem isUniversallyLeftAdjointable_tuplesDiagonal {I J : SurjectionIndex.{u}} (f : I ⟶ J) :
    IsUniversallyLeftAdjointable (tuplesDiagonal X (ULift.down f).toFun) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have := isClosedImmersion_powerMap X (ULift.down f).surjective
  exact (ClosedSupport.isUniversallyLeftAdjointable_schemeDeRham_of_isClosedImmersion
    (powerMap X (ULift.down f).toFun) (isSeparatedFiniteType_power X _)).of_square
    (isPointwiseEquivalence_tuplesToPower X _) (isPointwiseEquivalence_tuplesToPower X _)
    (tuplesToPower_naturality X _).symm

/-- **The powers are universally left adjointable over the point.** -/
theorem isUniversallyLeftAdjointable_toPoint_tuplesDeRham
    (hP : IsUniversallyLeftAdjointable ((Prestack.schemeDeRham k).map
      (Over.homMk (projectiveLine k).hom (Category.comp_id _) :
        Over.mk (projectiveLine k).hom ⟶
        Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (ι : Type u) [Finite ι] : IsUniversallyLeftAdjointable (toPoint (tuplesDeRham X ι)) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -⟩ := exists_triangulated_qcohHo (k := k)
  let q : power X ι ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) := Over.homMk (power X ι).hom
  have := property_power_hom (X := X) @IsProper inferInstance ι
  have : IsProper q.left := this
  have hq : IsUniversallyLeftAdjointable ((Prestack.schemeDeRham k).map q) :=
    isUniversallyLeftAdjointable_of_isProper
      (fun φ hY' _ =>
        ClosedSupport.isUniversallyLeftAdjointable_schemeDeRham_of_isClosedImmersion φ hY')
      (fun T _ => hP.schemeDeRham_productProjection T) (fun φ hφ g => hφ.isLeftAdjointableAt_field g)
      (fun {Z} hZ {ι'} _ W g hg {V} m A t M hM => by
        have := hZ.2.1
        have : LocallyOfFinitePresentation Z.hom := inferInstance
        exact isZero_of_pullback_mapLeft_schemeDeRham g hg m t (fun T => isStableCategory_qcoh T)
          (fun T => (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
            exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
            exists_adjunction_baseChange T).2.2) M hM)
      q ⟨inferInstanceAs (IsSeparated (𝟙 _)), inferInstanceAs (LocallyOfFiniteType (𝟙 _)),
        inferInstanceAs (QuasiCompact (𝟙 _))⟩
  let Z := (Prestack.schemeDeRham k).obj (Over.mk (𝟙 (Spec (CommRingCat.of k))))
  have hZ : IsIso Z.proj := isIso_proj_schemeDeRham_final
  let b : point k ⟶ Z :=
    ObjectProperty.homMk (Over.homMk (@inv _ _ _ _ Z.proj hZ) (@IsIso.inv_hom_id _ _ _ _ Z.proj hZ))
  have hb : IsPointwiseEquivalence b :=
    isPointwiseEquivalence_of_rlp
      (have : IsIso (Hom.points b) := @IsIso.inv_isIso _ _ _ _ Z.proj hZ
      MorphismProperty.rlp_of_isIso _ _)
  refine hq.of_square (isPointwiseEquivalence_tuplesToPower X ι) hb
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_))
  exact (cancel_mono Z.proj).1
    ((Hom.points_proj (tuplesToPower X ι ≫ (Prestack.schemeDeRham k).map q)).trans
      (Hom.points_proj (toPoint (tuplesDeRham X ι) ≫ b)).symm)

end LanglandsStatement

end
