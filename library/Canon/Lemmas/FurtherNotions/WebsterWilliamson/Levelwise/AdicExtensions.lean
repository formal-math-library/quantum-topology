import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.RelativeExtensions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.ScaledSystem
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ExtensionSeries
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.DelayedSystem

/-!
# Extensions of modules over the quotients by the powers of a number

Consider the Weil systems whose `m`-th member `c ^ m` kills. Their extensions by a constructible
system are the extensions in the category of all Weil systems, up to powers of `c`. The difference
comes from systems where the transition maps are multiples of `c`, and `c` kills their extensions.

The category of these systems is any abelian category `A` with an exact and fully faithful functor
`i` that has them as its essential image.

## Main results

* `FurtherNotions.WebsterWilliamson.smul_eq_zero_of_iso_scaledSystem`: the extensions that `c` kills.
* `FurtherNotions.WebsterWilliamson.isExtBijective_of_isConstructible`: the comparison of the
  extensions.
-/

open CategoryTheory Limits Opposite WebsterWilliamson QuotientStack Abelian

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {c : ℕ}

theorem scale_map_succ {A : Type*} [Category* A] [Preadditive A] (H : ℕᵒᵖ ⥤ A) (m : ℕ) :
    (scale c H).map (homOfLE m.le_succ).op = c • H.map (homOfLE m.le_succ).op := by
  change c ^ (m + 1 - m) • H.map (homOfLE m.le_succ).op = _
  rw [Nat.add_sub_cancel_left, pow_one]

variable (c) in
/-- The transition maps as a map from the scaled system to the delayed one. -/
def scaledDelay (V : WeilSystem S F R) :
    (scaledSystem S F R c).obj V ⟶ (delaySystem S F R).obj ((scaledSystem S F R c).obj V) :=
  ObjectProperty.homMk
    { f := delay.lift (fun m ↦ V.obj.a.map (homOfLE m.le_succ).op) fun m ↦
        (congrArg (· ≫ V.obj.a.map (homOfLE m.le_succ).op) (scale_map_succ V.obj.a (m + 1))).trans
          ((Preadditive.nsmul_comp ..).trans ((Preadditive.comp_nsmul ..).symm.trans
            (congrArg (V.obj.a.map (homOfLE (m + 1).le_succ).op ≫ ·)
              (scale_map_succ V.obj.a m).symm)))
      h := delay.hom_ext fun m ↦ V.obj.str.naturality (homOfLE m.le_succ).op }

theorem toDelaySystem_scaledSystem (V : WeilSystem S F R) :
    (toDelaySystem S F R).app ((scaledSystem S F R c).obj V) = c • scaledDelay c V :=
  ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (delay.hom_ext fun m ↦
    scale_map_succ V.obj.a m))

variable {A : Type*} [Category* A] [Abelian A] [EnoughInjectives A] [HasExt A]
  {i : A ⥤ WeilSystem S F R} [i.Additive] [i.Full] [i.Faithful] [PreservesFiniteLimits i]
  [PreservesFiniteColimits i]
  (hi : ∀ V, i.essImage V ↔ ∀ m : ℕ, c ^ m • 𝟙 (V.obj.a.obj (op m)) = 0)
include hi

/-- The number `c` kills the extensions of a scaled system by a constructible one. -/
theorem smul_eq_zero_of_iso_scaledSystem {V N : A} {M : WeilSystem S F R}
    (e : i.obj V ≅ (scaledSystem S F R c).obj M) (hN : Weil.IsConstructible c (i.obj N).obj.a)
    {n : ℕ} (x : Ext V N n) : c • x = 0 := by
  have hD (X : A) : i.essImage ((i ⋙ delaySystem S F R).obj X) := (hi _).2 fun
    | 0 => (isZero_zero (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))).eq_of_tgt _ _
    | m + 1 => by
      have h := (hi _).1 (i.obj_mem_essImage X) m
      change c ^ (m + 1) • 𝟙 ((i.obj X).obj.a.obj (op m)) = 0
      rw [pow_succ', mul_smul, h, smul_zero]
  let D : A ⥤ A := Functor.essImage.liftFunctor _ i hD
  let Φ : D ⋙ i ≅ i ⋙ delaySystem S F R := Functor.essImage.liftFunctorCompIso ..
  have : (D ⋙ i).Additive := Functor.additive_of_iso Φ.symm
  have : D.Additive := Functor.additive_of_comp_faithful D i
  have : PreservesFiniteLimits D := ⟨fun J _ _ ↦
    have : PreservesLimitsOfShape J (D ⋙ i) := preservesLimitsOfShape_of_natIso Φ.symm
    preservesLimitsOfShape_of_reflects_of_preserves D i⟩
  have : PreservesFiniteColimits D := ⟨fun J _ _ ↦
    have : PreservesColimitsOfShape J (D ⋙ i) := preservesColimitsOfShape_of_natIso Φ.symm
    preservesColimitsOfShape_of_reflects_of_preserves D i⟩
  have hΦ {X Y : A} (f : X ⟶ Y) :
      Φ.inv.app X ≫ i.map (D.map f) = (delaySystem S F R).map (i.map f) ≫ Φ.inv.app Y :=
    (Φ.inv.naturality f).symm
  let τ : 𝟭 _ ⟶ D :=
    { app X := i.preimage ((toDelaySystem S F R).app (i.obj X) ≫ Φ.inv.app X)
      naturality _ _ f := i.map_injective (by
        have h := (toDelaySystem S F R).naturality (i.map f)
        rw [Functor.id_map] at h
        rw [i.map_comp, i.map_comp, i.map_preimage, i.map_preimage, Category.assoc, hΦ,
          Functor.id_map, reassoc_of% h]) }
  let α' := e.hom ≫ scaledDelay c M ≫ (delaySystem S F R).map e.inv
  have hα : (toDelaySystem S F R).app (i.obj V) = c • α' := by
    have h := (toDelaySystem S F R).naturality e.inv
    rw [Functor.id_map, toDelaySystem_scaledSystem, Iso.inv_comp_eq] at h
    rw [h, Preadditive.nsmul_comp, Preadditive.comp_nsmul]
  obtain ⟨ι, hι⟩ := exists_toDelaySystem_comp hN
  have h := smul_ext_eq_zero (R := ℤ) (r := (c : ℤ)) (T := D) (α := i.preimage (α' ≫ Φ.inv.app V))
    (ι := i.preimage (Φ.hom.app N ≫ ι)) (fun {X} ι f ↦ by
      obtain ⟨g, hg⟩ := exists_sub_delaySystem_eq α' (Φ.inv.app X ≫ i.map ι) (i.map f)
      refine ⟨i.preimage g, i.map_injective ?_⟩
      rw [i.map_sub, i.map_comp, i.map_comp, i.map_preimage, i.map_preimage, Category.assoc,
        reassoc_of% hΦ, i.map_preimage, hg]) τ
    (i.map_injective (by
      rw [natCast_zsmul, i.map_nsmul, i.map_preimage, i.map_preimage, hα, Preadditive.nsmul_comp]))
    (i.map_injective (by
      rw [natCast_zsmul, i.map_nsmul, i.map_comp, i.map_preimage, i.map_preimage, Category.assoc,
        Iso.inv_hom_id_app_assoc, hι, ← i.map_id])) x
  exact (@Nat.cast_smul_eq_nsmul ℤ _ _ _ Ext.instModule c x).symm.trans h

variable [HasExt (WeilSystem S F R)]

/-- The extensions of such systems by a constructible one are those of Weil systems, up to powers of
`c`. -/
theorem isExtBijective_of_isConstructible (hc : ∀ x : R, c • x = 0 → x = 0) (M : A) {N : A}
    (hN : Weil.IsConstructible c (i.obj N).obj.a) : IsExtBijective i c (𝟙 (i.obj M)) N := by
  refine isExtBijective_id (τ := scaledSystemMap S F R c) (fun X ↦ ?_) (exists_epi_mono_app hc)
    fun V ⟨e⟩ n x ↦ ⟨1, by rw [pow_one, smul_eq_zero_of_iso_scaledSystem hi e hN]⟩
  rw [scaledSystemMap_app_eq_zero_iff, ← hi]

end FurtherNotions.WebsterWilliamson
