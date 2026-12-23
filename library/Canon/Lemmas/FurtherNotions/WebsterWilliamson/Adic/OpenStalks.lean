import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenUnits
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.KernelAdjoints
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.NonAdjoint
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.IntegerRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantStalk
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MemberStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.ClosedExact
import Canon.StatementNotions.WebsterWilliamson.Adic.ConstantSheaf

/-!
# Stalks of `ℓ`-adic systems and open substacks

The stalks of an extension by zero from an open substack vanish outside it, and the stalks of a
direct image from the closed complement vanish in it. So the constant sheaf on a connected quotient
stack has no maps to its extension by zero, and none from its restriction to the closed complement.

## Main definitions

* `FurtherNotions.WebsterWilliamson.adicStalk F E P m`: the stalks of the members of an `ℓ`-adic system.

## Main results

* `FurtherNotions.WebsterWilliamson.isEmpty_adjunction_leftAdjoint`: the extension by zero is not right
  adjoint to the restriction.
* `FurtherNotions.WebsterWilliamson.isEmpty_adjunction_kernel`: the restriction to the closed complement
  is not right adjoint to the direct image.
-/

open CategoryTheory Limits WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- The restriction of an object to a closed complement is not zero, if it has a value under an
exact functor that kills the open part. -/
theorem not_isZero_leftAdjoint_kernelι {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Abelian A] [Abelian B] [Abelian C] {L : A ⥤ B} [L.Additive] [PreservesFiniteLimits L]
    [PreservesFiniteColimits L] [L.IsRightAdjoint]
    [∀ Y, Mono ((Adjunction.ofIsRightAdjoint L).counit.app Y)] (G : A ⥤ C) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] {V : A}
    (h : IsZero (G.obj (L.leftAdjoint.obj (L.obj V)))) (hV : ¬ IsZero (G.obj V)) :
    ¬ IsZero (L.kernel.ι.leftAdjoint.obj V) := fun hi ↦ hV <| by
  have := (Adjunction.ofIsRightAdjoint L).left_adjoint_additive
  let adj := Adjunction.ofIsRightAdjoint L
  let K : L.kernel.FullSubcategory := ⟨_, kernel_cokernel_counit adj V⟩
  have h' : (cokernel.π adj.counit).app V = 0 :=
    ((Adjunction.ofIsRightAdjoint L.kernel.ι).homEquiv V K).symm.injective (hi.eq_of_src _ _)
  have := isIso_map_cokernel_π adj G h
  exact IsZero.of_mono_eq_zero (G.map ((cokernel.π adj.counit).app V))
    ((congrArg G.map h').trans (G.map_zero _ _))

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} {U : OpenPart S}

variable (F E) in
/-- The stalks of the members of an `ℓ`-adic system. -/
def adicStalk (P : (lisseEtaleTopology S F).Point) (m : ℕᵒᵖ) :
    Adic.ModuleSystem S F E ⥤ ModuleCat.{0} (IntegerRing E) :=
  (Adic.IsModule ℓ).ι ⋙ memberStalk P m

instance (P : (lisseEtaleTopology S F).Point) (m : ℕᵒᵖ) :
    PreservesFiniteLimits (adicStalk F E P m) :=
  comp_preservesFiniteLimits _ _

instance (P : (lisseEtaleTopology S F).Point) (m : ℕᵒᵖ) :
    PreservesFiniteColimits (adicStalk F E P m) :=
  comp_preservesFiniteColimits _ _

instance (P : (lisseEtaleTopology S F).Point) (m : ℕᵒᵖ) : (adicStalk F E P m).Additive :=
  Functor.additive_of_preserves_binary_products _

variable (F E) in
/-- The stalks of the constant sheaf. -/
def adicStalkConstantIso (P : (lisseEtaleTopology S F).Point) (m : ℕᵒᵖ) :
    (adicStalk F E P m).obj (Adic.constantSheaf S F E) ≅ (localCohomology.ringModIdeals
      (localCohomology.idealPowersDiagram (Ideal.span {(ℓ : IntegerRing E)}))).obj m :=
  ((constantStalk P).app _).symm

/-- An endomorphism of the constant sheaf on a connected quotient stack vanishes, if it vanishes
near one point. -/
theorem eq_zero_of_adicStalk {p₀ : LisseEtale S F} [ConnectedSpace (PrimeSpectrum p₀.ring)]
    (h₀ : ∀ p, Nonempty (p ⟶ p₀)) (P : (lisseEtaleTopology S F).Point)
    {g : Adic.constantSheaf S F E ⟶ Adic.constantSheaf S F E}
    (hg : ∀ m, (adicStalk F E P m).map g = 0) : g = 0 := by
  refine ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext
    (NatTrans.ext (funext fun m ↦ ?_))))
  let h := Weil.fullyFaithfulConstantSheaf (R := IntegerRing E) h₀
  let M := localCohomology.ringModIdeals
    (localCohomology.idealPowersDiagram (Ideal.span {(ℓ : IntegerRing E)}))
  let φ : M.obj m ⟶ M.obj m := h.preimage (g.hom.hom.f.app m)
  have hφ : (Weil.constantSheaf S F _).map φ = g.hom.hom.f.app m := h.map_preimage _
  have h' : φ ≫ (constantStalk P).hom.app (M.obj m) = 0 :=
    ((constantStalk P).hom.naturality φ).trans ((congrArg (fun ψ ↦ _ ≫ P.sheafFiber.map ψ) hφ).trans
      ((congrArg (_ ≫ ·) (hg m)).trans comp_zero))
  refine hφ.symm.trans ?_
  rw [(cancel_mono ((constantStalk P).hom.app (M.obj m))).1 (h'.trans zero_comp.symm),
    Functor.map_zero]
  rfl

variable {P : GeometricPoint S F}

/-- The stalks of an extension by zero vanish outside the open substack. -/
theorem isZero_adicStalk_leftAdjoint (hP : P.point ∉ U.1 F)
    (V : Adic.ModuleSystem (Weil.openSubstack U) F E) (m : ℕᵒᵖ) :
    IsZero ((adicStalk F E P.toPoint m).obj ((Adic.restriction F E U).leftAdjoint.obj V)) :=
  (isZero_sheafFiber_leftAdjoint hP V.obj m).of_iso
    ((memberStalk P.toPoint m).mapIso ((leftAdjointRestrictionIso F E U).app V))

/-- At the points of the open substack, a sheaf has the same stalks as the extension by zero of its
restriction. -/
theorem isIso_adicStalk_counit (hP : P.point ∈ U.1 F) (V : Adic.ModuleSystem S F E) (m : ℕᵒᵖ) :
    IsIso ((adicStalk F E P.toPoint m).map
      ((Adjunction.ofIsRightAdjoint (Adic.restriction F E U)).counit.app V)) := by
  let L := Adic.restriction F E U
  have : IsIso (Adjunction.ofIsRightAdjoint L).unit :=
    (Adjunction.Triple.mk (.ofIsRightAdjoint L)
      (.ofIsLeftAdjoint L)).isIso_unit_iff_isIso_counit.2 inferInstance
  have h : IsIso (L.map ((Adjunction.ofIsRightAdjoint L).counit.app V)) :=
    isIso_of_hom_comp_eq_id ((Adjunction.ofIsRightAdjoint L).unit.app _)
      ((Adjunction.ofIsRightAdjoint L).right_triangle_components V)
  have : IsIso ((Weil.sheafRestriction F U _).map
      (((Adjunction.ofIsRightAdjoint L).counit.app V).hom.hom.f.app m)) :=
    ((Adic.IsModule ℓ).ι ⋙ forgetSystem _ F _ ⋙ (evaluation _ _).obj m).map_isIso
      (L.map ((Adjunction.ofIsRightAdjoint L).counit.app V))
  exact isIso_sheafFiber_map hP (((Adjunction.ofIsRightAdjoint L).counit.app V).hom.hom.f.app m)

/-- At the points of an open substack, the stalks of a sheaf depend on its restriction to the open
substack alone. -/
theorem nonempty_adicStalk_iso (hP : P.point ∈ U.1 F) {V W : Adic.ModuleSystem S F E}
    (i : (Adic.restriction F E U).obj V ≅ (Adic.restriction F E U).obj W) (m : ℕᵒᵖ) :
    Nonempty ((adicStalk F E P.toPoint m).obj V ≅ (adicStalk F E P.toPoint m).obj W) :=
  have := isIso_adicStalk_counit hP V m
  have := isIso_adicStalk_counit hP W m
  ⟨(asIso ((adicStalk F E P.toPoint m).map ((Adjunction.ofIsRightAdjoint _).counit.app V))).symm ≪≫
    (adicStalk F E P.toPoint m).mapIso ((Adic.restriction F E U).leftAdjoint.mapIso i) ≪≫
      asIso ((adicStalk F E P.toPoint m).map ((Adjunction.ofIsRightAdjoint _).counit.app W))⟩

/-- At the points of an open substack, the sheaves on the closed complement have no stalks. -/
theorem isZero_adicStalk_of_kernel (hP : P.point ∈ U.1 F) {V : Adic.ModuleSystem S F E}
    (hV : (Adic.restriction F E U).kernel V) (m : ℕᵒᵖ) :
    IsZero ((adicStalk F E P.toPoint m).obj V) :=
  have := isIso_adicStalk_counit hP V m
  IsZero.of_iso
    ((adicStalk F E P.toPoint m).map_isZero ((Adic.restriction F E U).leftAdjoint.map_isZero hV))
    (asIso ((adicStalk F E P.toPoint m).map
      ((Adjunction.ofIsRightAdjoint (Adic.restriction F E U)).counit.app V))).symm

/-- The constant sheaf has stalks. -/
theorem not_isZero_adicStalk_constantSheaf [FiniteDimensional ℚ_[ℓ] E]
    (P : (lisseEtaleTopology S F).Point) :
    ¬ IsZero ((adicStalk F E P (.op 1)).obj (Adic.constantSheaf S F E)) := fun h ↦ by
  have h₁ : Subsingleton (IntegerRing E ⧸ Ideal.span {(ℓ : IntegerRing E)} ^ 1) :=
    ModuleCat.subsingleton_of_isZero (h.of_iso (adicStalkConstantIso F E P (.op 1)).symm)
  rw [Ideal.Quotient.subsingleton_iff, pow_one, Ideal.span_singleton_eq_top] at h₁
  exact StatementNotions.WebsterWilliamson.not_isUnit_natCast ℓ _ h₁

/-- The restriction of the constant sheaf to an open substack with a point is not zero. -/
theorem not_isZero_restriction [FiniteDimensional ℚ_[ℓ] E] (hP : P.point ∈ U.1 F) :
    ¬ IsZero ((Adic.restriction F E U).obj (Adic.constantSheaf S F E)) := fun h ↦
  not_isZero_adicStalk_constantSheaf P.toPoint (isZero_adicStalk_of_kernel hP h (.op 1))

/-- The restriction of the constant sheaf to the complement of an open substack that is not
everything is not zero. -/
theorem not_isZero_closedRestriction [FiniteDimensional ℚ_[ℓ] E] (hP : P.point ∉ U.1 F) :
    ¬ IsZero ((Adic.restriction F E U).kernel.ι.leftAdjoint.obj (Adic.constantSheaf S F E)) :=
  not_isZero_leftAdjoint_kernelι (adicStalk F E P.toPoint (.op 1))
    (isZero_adicStalk_leftAdjoint hP _ _) (not_isZero_adicStalk_constantSheaf P.toPoint)

section Connected

variable {p₀ : LisseEtale S F} [ConnectedSpace (PrimeSpectrum p₀.ring)]
  (h₀ : ∀ p, Nonempty (p ⟶ p₀)) {Q : GeometricPoint S F} (hP : P.point ∉ U.1 F)
  (hQ : Q.point ∈ U.1 F)

include h₀ hP

/-- On a connected quotient stack, the constant sheaf has no maps to its extension by zero from an
open substack that is not everything. -/
theorem eq_zero_of_hom_leftAdjoint (g : Adic.constantSheaf S F E ⟶
    (Adic.restriction F E U).leftAdjoint.obj ((Adic.restriction F E U).obj
      (Adic.constantSheaf S F E))) : g = 0 :=
  eq_zero_of_mono_counit (fun _ ↦ eq_zero_of_adicStalk h₀ P.toPoint)
    (.ofIsRightAdjoint (Adic.restriction F E U)) (isZero_adicStalk_leftAdjoint hP _) g

include hQ

/-- The extension by zero from an open substack of a connected quotient stack is not right adjoint
to the restriction, if the open substack is neither empty nor everything. -/
theorem isEmpty_adjunction_leftAdjoint [FiniteDimensional ℚ_[ℓ] E] :
    IsEmpty ((Adic.restriction F E U).mapDerivedPlus ⊣
      (Adic.restriction F E U).leftAdjoint.mapDerivedPlus) :=
  isEmpty_adjunction_of_eq_zero (not_isZero_restriction hQ) (eq_zero_of_hom_leftAdjoint h₀ hP)

/-- The restriction to the closed complement of an open substack of a connected quotient stack is
not right adjoint to the direct image, if the open substack is neither empty nor everything. -/
theorem isEmpty_adjunction_kernel [FiniteDimensional ℚ_[ℓ] E]
    [HasDerivedCategory (Adic.restriction F E U).kernel.FullSubcategory] :
    IsEmpty ((Adic.restriction F E U).kernel.ι.mapDerivedPlus ⊣
      (Adic.restriction F E U).kernel.ι.leftAdjoint.mapDerivedPlus) :=
  have := epi_unit_kernelι (L := Adic.restriction F E U) (Adic.constantSheaf S F E)
  isEmpty_adjunction_of_eq_zero' (not_isZero_closedRestriction hP)
    (eq_zero_of_epi_unit (fun _ ↦ eq_zero_of_adicStalk h₀ Q.toPoint)
      (.ofIsRightAdjoint (Adic.restriction F E U).kernel.ι)
        fun m ↦ isZero_adicStalk_of_kernel hQ (ObjectProperty.FullSubcategory.property _) m)

end Connected

end FurtherNotions.WebsterWilliamson
