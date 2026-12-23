import Canon.Lemmas.InfinityCat.Limits.ConeSpace
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Lifts of a cone, cell by cell

For a map `π : E ⟶ D` and a cone `c` over `p : K ⟶ D`, the lifts of `c` to `E` that are constant
in `K` over the apex are the simplices of a simplicial set, mapping by restriction to that of the
lifts of `p`.  So lifts extending given ones along the inclusions of the boundaries of the
simplices give lifts extending given ones along every monomorphism.

## Main definitions and results

* `InfinityCat.LiftsCone`: lifts of a cone extend from a simplicial subset.
* `InfinityCat.liftsCone_of_forall_boundary`: boundaries suffice.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Opposite

namespace InfinityCat

variable {K D E B : SSet.{u}} {p : K ⟶ D}

/-- The lifts along `π` of the cone `c`, constant in `K` over the apex, extend from `A` to `B`
over every lift of the diagram parametrised by `B`. -/
def LiftsCone (π : E ⟶ D) (c : (coneSpace p) _⦋0⦌) (A : B.Subcomplex) : Prop :=
  ∀ (a : (A : SSet.{u}) ⟶ E) (L : (K ⊗ (A : SSet.{u})) ⊗ Δ[1] ⟶ E) (t : K ⊗ B ⟶ E),
    a ≫ π = SSet.const (coneApex c) → L ≫ π = fst K _ ▷ Δ[1] ≫ coneCylinder c →
    ι₀ ≫ L = snd K _ ≫ a → ι₁ ≫ L = K ◁ A.ι ≫ t → t ≫ π = fst K B ≫ p →
    ∃ (a' : B ⟶ E) (L' : (K ⊗ B) ⊗ Δ[1] ⟶ E), A.ι ≫ a' = a ∧
      a' ≫ π = SSet.const (coneApex c) ∧ (K ◁ A.ι) ▷ Δ[1] ≫ L' = L ∧
      L' ≫ π = fst K B ▷ Δ[1] ≫ coneCylinder c ∧ ι₀ ≫ L' = snd K B ≫ a' ∧ ι₁ ≫ L' = t

variable (π : E ⟶ D) (c : (coneSpace p) _⦋0⦌)

namespace LiftsCone

/-- The parameter of a family of cylinders moved past the interval. -/
noncomputable abbrev parameterIn (K Z : SSet.{u}) : (K ⊗ Δ[1]) ⊗ Z ⟶ (K ⊗ Z) ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

/-- The parameter of a family of cylinders moved back. -/
noncomputable abbrev parameterOut (K Z : SSet.{u}) : (K ⊗ Z) ⊗ Δ[1] ⟶ (K ⊗ Δ[1]) ⊗ Z :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

/-- Moving the parameter there and back. -/
@[reassoc]
theorem parameterOut_parameterIn (K Z : SSet.{u}) :
    parameterOut K Z ≫ parameterIn K Z = 𝟙 _ := by
  ext d ⟨⟨k, z⟩, s⟩ <;> rfl

/-- The lifts of the apex. -/
noncomputable abbrev apexLifts : SSet.{u} :=
  pullback π (SSet.const (coneApex c) : Δ[0] ⟶ D)

/-- A family of cylinders in `E` to its family of first ends and its image in `D`. -/
noncomputable abbrev cylinderData :
    (ihom (K ⊗ Δ[1])).obj E ⟶ (ihom K).obj E ⊗ (ihom (K ⊗ Δ[1])).obj D :=
  CartesianMonoidalCategory.lift ((MonoidalClosed.pre (ι₀ : K ⟶ K ⊗ Δ[1])).app E)
    ((ihom (K ⊗ Δ[1])).map π)

/-- A lift of the apex to the constant family at it and the cone. -/
noncomputable abbrev apexData :
    apexLifts π c ⟶ (ihom K).obj E ⊗ (ihom (K ⊗ Δ[1])).obj D :=
  CartesianMonoidalCategory.lift (pullback.fst _ _ ≫ curry (snd K E))
    (curry (fst (K ⊗ Δ[1]) _ ≫ coneCylinder c))

/-- The lifts of the cone that are constant over the apex. -/
noncomputable abbrev coneLifts : SSet.{u} := pullback (apexData π c) (cylinderData π)

/-- The lifts of the diagram. -/
noncomputable abbrev diagramLifts (p : K ⟶ D) : SSet.{u} :=
  pullback ((ihom K).map π) (curry (fst K Δ[0] ≫ p))

variable {π c} {Z : SSet.{u}}

/-- The apex of a family of lifts of the cone. -/
noncomputable def apexOf (m : Z ⟶ coneLifts π c) : Z ⟶ E :=
  m ≫ pullback.fst _ _ ≫ pullback.fst _ _

/-- The cylinder of a family of lifts of the cone. -/
noncomputable def cylinderOfLifts (m : Z ⟶ coneLifts π c) : (K ⊗ Z) ⊗ Δ[1] ⟶ E :=
  parameterOut K Z ≫ uncurry (m ≫ pullback.snd _ _)

/-- The apexes lie over the apex. -/
theorem apexOf_comp (m : Z ⟶ coneLifts π c) : apexOf m ≫ π = SSet.const (coneApex c) := by
  rw [apexOf, Category.assoc, Category.assoc, pullback.condition, comp_const, comp_const,
    comp_const]

/-- The cylinders lie over the cone. -/
theorem cylinderOfLifts_comp (m : Z ⟶ coneLifts π c) :
    cylinderOfLifts m ≫ π = fst K Z ▷ Δ[1] ≫ coneCylinder c := by
  have h := congrArg (m ≫ · ≫ snd _ _) (pullback.condition (f := apexData π c) (g := cylinderData π))
  simp only [Category.assoc, lift_snd] at h
  rw [← Category.assoc m, ← curry_natural_left, ← Category.assoc m] at h
  replace h := congrArg uncurry h
  rw [uncurry_curry, uncurry_natural_right, whiskerLeft_fst_assoc] at h
  rw [cylinderOfLifts, Category.assoc, ← h, ← Category.assoc]
  congr 1

/-- The first ends of the cylinders are the apexes. -/
theorem ι₀_cylinderOfLifts (m : Z ⟶ coneLifts π c) :
    ι₀ ≫ cylinderOfLifts m = snd K Z ≫ apexOf m := by
  have h := congrArg (m ≫ · ≫ fst _ _) (pullback.condition (f := apexData π c) (g := cylinderData π))
  simp only [Category.assoc, lift_fst] at h
  rw [show m ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ curry (snd K E) =
      apexOf m ≫ curry (snd K E) by simp only [apexOf, Category.assoc], ← curry_natural_left,
    whiskerLeft_snd, ← Category.assoc m] at h
  replace h := congrArg uncurry h
  rw [uncurry_curry, uncurry_pre_app] at h
  rw [h, cylinderOfLifts]
  simp only [← Category.assoc]
  congr 1

/-- Restriction of apexes. -/
theorem apexOf_precomp {Z' : SSet.{u}} (i : Z' ⟶ Z) (m : Z ⟶ coneLifts π c) :
    apexOf (i ≫ m) = i ≫ apexOf m := by
  simp only [apexOf, Category.assoc]

/-- Restriction of cylinders. -/
theorem cylinderOfLifts_precomp {Z' : SSet.{u}} (i : Z' ⟶ Z) (m : Z ⟶ coneLifts π c) :
    cylinderOfLifts (i ≫ m) = (K ◁ i) ▷ Δ[1] ≫ cylinderOfLifts m := by
  rw [cylinderOfLifts, cylinderOfLifts, Category.assoc, uncurry_natural_left, ← Category.assoc,
    ← Category.assoc]
  congr 1

/-- Lifts are determined by apex and cylinder. -/
theorem hom_ext {m m' : Z ⟶ coneLifts π c} (ha : apexOf m = apexOf m')
    (hL : cylinderOfLifts m = cylinderOfLifts m') : m = m' := by
  refine pullback.hom_ext (pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _))
    (uncurry_injective ?_)
  · simpa only [apexOf, Category.assoc] using ha
  · have := congrArg (parameterIn K Z ≫ ·) hL
    simp only [cylinderOfLifts, ← Category.assoc] at this
    rwa [show parameterIn K Z ≫ parameterOut K Z = 𝟙 _ from by ext d ⟨⟨k, s⟩, z⟩ <;> rfl,
      Category.id_comp, Category.id_comp] at this

/-- A lift of the apex and one of the cylinder make a lift of the cone. -/
theorem exists_eq (a : Z ⟶ E) (L : (K ⊗ Z) ⊗ Δ[1] ⟶ E) (ha : a ≫ π = SSet.const (coneApex c))
    (hL : L ≫ π = fst K Z ▷ Δ[1] ≫ coneCylinder c) (hL₀ : ι₀ ≫ L = snd K Z ≫ a) :
    ∃ m : Z ⟶ coneLifts π c, apexOf m = a ∧ cylinderOfLifts m = L := by
  let a₀ : Z ⟶ apexLifts π c :=
    pullback.lift a (stdSimplex.isTerminalObj₀.from Z) (by rw [ha, comp_const])
  refine ⟨pullback.lift a₀ (curry (parameterIn K Z ≫ L)) ?_, ?_, ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, lift_fst, lift_fst, pullback.lift_fst_assoc]
      refine uncurry_injective ?_
      rw [uncurry_pre_app, uncurry_curry, uncurry_natural_left, uncurry_curry, whiskerLeft_snd,
        ← hL₀, ← Category.assoc]
      congr 1
    · rw [Category.assoc, Category.assoc, lift_snd, lift_snd]
      refine uncurry_injective ?_
      rw [uncurry_natural_left, uncurry_curry, whiskerLeft_fst_assoc, uncurry_natural_right,
        uncurry_curry, Category.assoc, hL, ← Category.assoc]
      congr 1
  · rw [apexOf, pullback.lift_fst_assoc, pullback.lift_fst]
  · rw [cylinderOfLifts, pullback.lift_snd, uncurry_curry, parameterOut_parameterIn_assoc]

variable (π c) in
/-- The diagram of a family of lifts of the cone. -/
noncomputable def restriction : coneLifts π c ⟶ diagramLifts π p :=
  pullback.lift (curry (ι₁ ≫ cylinderOfLifts (𝟙 _))) (stdSimplex.isTerminalObj₀.from _) (by
    rw [← curry_natural_right, ← curry_natural_left, Category.assoc, cylinderOfLifts_comp,
      ι₁_comp_assoc, ι₁_coneCylinder, whiskerLeft_fst_assoc])

/-- The diagram of a family of lifts of the cone is the end of the cylinder. -/
theorem restriction_fst (m : Z ⟶ coneLifts π c) :
    uncurry ((m ≫ restriction π c) ≫ pullback.fst _ _) = ι₁ ≫ cylinderOfLifts m := by
  rw [Category.assoc, restriction, pullback.lift_fst, uncurry_natural_left, uncurry_curry,
    ← ι₁_comp_assoc, ← cylinderOfLifts_precomp, Category.comp_id]

end LiftsCone

open LiftsCone in
/-- If lifts of a cone extend from the boundaries of the simplices, they extend from every
simplicial subset. -/
theorem liftsCone_of_forall_boundary {π : E ⟶ D} {c : (coneSpace p) _⦋0⦌}
    (h : ∀ n : ℕ, LiftsCone π c (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)) (A : B.Subcomplex) :
    LiftsCone π c A := by
  intro a L t ha hL hL₀ hL₁ ht
  have hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp (restriction π c) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {f g} sq => ?_⟩
    have hg : uncurry (g ≫ pullback.fst _ _) ≫ π = fst K Δ[n] ≫ p := by
      rw [← uncurry_natural_right, Category.assoc, pullback.condition, ← Category.assoc,
        ← curry_natural_left, uncurry_curry, whiskerLeft_fst_assoc]
    have hf : ι₁ ≫ cylinderOfLifts f =
        K ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ uncurry (g ≫ pullback.fst _ _) := by
      rw [← restriction_fst, sq.w, Category.assoc, uncurry_natural_left]
    obtain ⟨a', L', ha'A, ha', hL'A, hL', hL'₀, hL'₁⟩ := h n (apexOf f) (cylinderOfLifts f) _
      (apexOf_comp f) (cylinderOfLifts_comp f) (ι₀_cylinderOfLifts f) hf hg
    obtain ⟨m, hma, hmL⟩ := exists_eq a' L' ha' hL' hL'₀
    refine ⟨⟨⟨m, hom_ext ?_ ?_, pullback.hom_ext (uncurry_injective ?_)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩⟩
    · rw [apexOf_precomp, hma, ha'A]
    · rw [cylinderOfLifts_precomp, hmL, hL'A]
    · rw [restriction_fst, hmL, hL'₁]
  obtain ⟨m, hma, hmL⟩ := exists_eq a L ha hL hL₀
  let g : B ⟶ diagramLifts π p := pullback.lift (curry t) (stdSimplex.isTerminalObj₀.from B) (by
    rw [← curry_natural_right, ← curry_natural_left, ht, whiskerLeft_fst_assoc])
  have : HasLiftingProperty A.ι (restriction π c) :=
    hφ A.ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq m A.ι (restriction π c) g := ⟨pullback.hom_ext (uncurry_injective (by
    rw [restriction_fst, hmL, hL₁, Category.assoc, pullback.lift_fst, uncurry_natural_left,
      uncurry_curry])) (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  refine ⟨apexOf sq.lift, cylinderOfLifts sq.lift, ?_, apexOf_comp _, ?_, cylinderOfLifts_comp _,
    ι₀_cylinderOfLifts _, ?_⟩
  · rw [← apexOf_precomp, sq.fac_left, hma]
  · rw [← cylinderOfLifts_precomp, sq.fac_left, hmL]
  · rw [← restriction_fst, sq.fac_right, pullback.lift_fst, uncurry_curry]

end InfinityCat
