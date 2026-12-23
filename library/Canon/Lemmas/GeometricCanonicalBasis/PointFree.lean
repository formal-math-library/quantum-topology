import Canon.Lemmas.GeometricCanonicalBasis.LocalExtension
import Canon.Lemmas.GeometricCanonicalBasis.PointCover
import Canon.Lemmas.GeometricCanonicalBasis.PointSections
import Canon.FurtherNotions.GeometricCanonicalBasis.Perverse
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Lisse sheaves on a geometric point

Over an algebraically closed field a sheaf of modules that is locally free of finite rank for the
pro-étale topology is free. The nonzero endomorphisms of the constant sheaf `ℚ̄_ℓ` on a connected
scheme are isomorphisms.
-/

universe v' u' u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {T : C} (hT : IsTerminal T)

section Slice

variable {X : C} (s : T ⟶ X)

/-- The functor to the slice category of `X` that a point `s` of `X` defines. -/
def sliceFunctor : C ⥤ Over X := (Over.equivalenceOfIsTerminal hT).inverse ⋙ Over.map s

instance : (sliceFunctor hT s).IsContinuous J (J.over X) := by
  have : (Over.equivalenceOfIsTerminal hT).functor.IsCocontinuous (J.over T) J :=
    inferInstanceAs ((Over.forget T).IsCocontinuous (J.over T) J)
  have := (Over.equivalenceOfIsTerminal hT).toAdjunction.isContinuous_of_isCocontinuous (J.over T) J
  exact Functor.isContinuous_comp _ _ J (J.over T) (J.over X)

variable (R) in
/-- The restriction of sheaves of modules on the slice category of `X` along a point of `X`. -/
noncomputable def sliceRestrict : SheafOfModules.{u} (R.over X) ⥤ SheafOfModules.{u} R :=
  SheafOfModules.pushforward (F := sliceFunctor hT s) ⟨𝟙 R.obj⟩

/-- Restricting a sheaf of modules to the slice category and then along a point gives it back. -/
noncomputable def sliceRestrictOverIso (M : SheafOfModules.{u} R) :
    (sliceRestrict R hT s).obj (M.over X) ≅ M :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun U ↦ Iso.refl _))

instance : (sliceRestrict R hT s).Additive where
  map_add := rfl

/-- Free sheaves of finite rank restrict to free sheaves. -/
noncomputable def sliceRestrictFreeIso [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
    [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}] (I : Type u) [Finite I] :
    (sliceRestrict R hT s).obj (.free I) ≅ .free I :=
  PreservesCoproduct.iso (sliceRestrict R hT s) _ ≪≫ Sigma.mapIso fun _ ↦ Iso.refl _

end Slice

include hT in
/-- If the global sections of the sheaf of rings form a division ring, then every nonzero
endomorphism of it, as a sheaf of modules, is an isomorphism. -/
theorem isIso_of_forall_isUnit (h : ∀ x : R.obj.obj (op T), x ≠ 0 → IsUnit x)
    {f : SheafOfModules.unit R ⟶ SheafOfModules.unit R} (hf : f ≠ 0) : IsIso f := by
  let e : (SheafOfModules.unit R ⟶ SheafOfModules.unit R) ≃+ R.obj.obj (op T) :=
    unitHomEquivTerminal hT _
  have he (g g' : SheafOfModules.unit R ⟶ SheafOfModules.unit R) : e (g ≫ g') = e g * e g' :=
    unitEndValue_comp T g g'
  obtain ⟨⟨s, s', h₁, h₂⟩, hs : s = _⟩ := h (e f) (e.map_ne_zero_iff.2 hf)
  refine ⟨e.symm s', e.injective ?_, e.injective ?_⟩
  · rw [he, AddEquiv.apply_symm_apply, ← hs, h₁]
    exact (unitEndValue_id T).symm
  · rw [he, AddEquiv.apply_symm_apply, ← hs, h₂]
    exact (unitEndValue_id T).symm

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k]

/-- A lisse sheaf on an algebraically closed field is free of finite rank. -/
theorem exists_iso_free_of_isLisse [IsAlgClosed k] {F : AdicSheaf ℓ (Spec (.of k))}
    (hF : F.IsLisse) :
    ∃ (I : Type (u + 1)) (_ : Finite I), Nonempty (F ≅ SheafOfModules.free I) := by
  obtain ⟨J, V, hV, h⟩ := hF
  let hT : IsTerminal (⊤_ (Spec (CommRingCat.of k)).ProEt) := terminalIsTerminal
  obtain ⟨j, ⟨s⟩⟩ : ∃ j, Nonempty ((⊤_ (Spec (CommRingCat.of k)).ProEt) ⟶ V j) :=
    Sieve.id_mem_iff_eq_top.2 (eq_top_of_mem_topology hT (hV _))
  obtain ⟨I, hI, ⟨e⟩⟩ := h j
  exact ⟨I, hI, ⟨(sliceRestrictOverIso hT s F).symm ≪≫ (sliceRestrict _ hT s).mapIso e ≪≫
    sliceRestrictFreeIso hT s I⟩⟩

/-- The nonzero endomorphisms of the constant sheaf on a connected scheme are isomorphisms. -/
theorem isIso_of_ne_zero {X : Scheme.{u}} [PreconnectedSpace X]
    {f : SheafOfModules.unit (coefficientSheaf ℓ X) ⟶ SheafOfModules.unit (coefficientSheaf ℓ X)}
    (hf : f ≠ 0) : IsIso f := by
  let T := Scheme.ProEt.mk (𝟙 X)
  have hT : IsTerminal T := IsTerminal.ofUniqueHom
    (fun V ↦ MorphismProperty.Over.homMk V.hom (Category.comp_id _) trivial) fun V m ↦
      MorphismProperty.Over.Hom.ext ((Category.comp_id _).symm.trans (MorphismProperty.Over.w m))
  refine isIso_of_forall_isUnit hT (fun (x : ULift.{u + 1} (adicFunctions ℓ T.left)) hx ↦ ?_) hf
  have : PreconnectedSpace T.left := inferInstanceAs (PreconnectedSpace X)
  have h (s t : T.left) : x.down.1 s = x.down.1 t :=
    (isPreconnected_range x.down.1.continuous).subsingleton ⟨s, rfl⟩ ⟨t, rfl⟩
  obtain ⟨y, hy⟩ := (isUnit_adicFunctions (f := x.down) fun t h' ↦ hx (ULift.down_injective
    (Subtype.ext (ContinuousMap.ext fun t' ↦ (h t' t).trans h')))).exists_right_inv
  exact ⟨⟨x, ⟨y⟩, congrArg ULift.up hy, congrArg ULift.up ((mul_comm _ _).trans hy)⟩, rfl⟩

end ComparisonTheorems.GeometricCanonicalBasis
