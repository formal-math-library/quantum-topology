import Canon.Lemmas.InfinityCat.CoCartesianIntoFinal
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.FinalOverCalculus
import Canon.Lemmas.InfinityCat.FinalOverFibre
import Canon.Lemmas.InfinityCat.ModuleCategory.AlgebraOfMap
import Canon.Lemmas.InfinityCat.Operators.TensorExact
import Canon.Lemmas.InfinityCat.Operators.ZeroColours
import Canon.Lemmas.InfinityCat.UnitalLifts.AlgebraExistence
import Canon.Lemmas.InfinityCat.UnitalLifts.IdempotentOperation
import Canon.Lemmas.LanglandsTheory.RightAdjointUnique
import Canon.Lemmas.FurtherNotions.WeaklyAffine.FinalObjects
import Canon.Lemmas.FurtherNotions.WeaklyAffine.TrivialModules
import Canon.FurtherNotions.ModuleImage

/-!
# The zero algebra and its modules

When tensor products preserve colimits in each variable, a zero object is a commutative algebra, and
all modules over it are zero.

See more: Lurie, *Higher algebra*, Propositions 4.8.2.4, 4.8.2.9 and 4.8.2.10.

## Main results

* `InfinityCat.Operators.exists_zeroAlgebra`
* `InfinityCat.Operators.isStronglyFinal_module`
* `InfinityCat.Operators.isFinalOver_algebraSection`
* `InfinityCat.Operators.exists_globalSections_of_isIso_proj`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.Operators

open SymmetricMonoidalInfinityCategory

section

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  (hC : ∀ T, C.IsTensorProduct T → PreservesColimitsInEachVariable.{w} T)
  {z : (underlyingSSet C) _⦋0⦌} (hz : IsZeroVertex (underlyingSSet C) z)
include hC hz

/-- Products with a zero object are zero. -/
theorem isZero_tensor (X : Colours (isOperatorCategory_homotopyIndex C)) :
    IsZero (objColour (C := C) z ⊗ X) := by
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (underlyingSSet C) := quasicategory_fibre C.proj _
  obtain ⟨T, hT⟩ := exists_tensorProduct C
  obtain ⟨b, hb⟩ := exists_fibreObj_eq C X.1 X.2
  obtain rfl : X = objColour b := Subtype.ext hb.symm
  obtain ⟨i⟩ := nonempty_tensorRight_iso hT b
  exact (isZero_objColour (isZeroVertex_app_of_preservesSmallColimits ((hC T hT).1 b)
    ⟨z, hz⟩ hz)).of_iso (i.app (Truncated.HomotopyCategory.mk z))

/-- Maps from the unit object to zero objects are idempotent. -/
theorem isIdempotentObject_of_isZero {E : Colours (isOperatorCategory_homotopyIndex C)}
    (hE : IsZero E) (e : 𝟙_ _ ⟶ E) : IsIdempotentObject e := by
  have h : ∀ X, IsZero (E ⊗ X) := fun X => (isZero_tensor hC hz X).of_iso
    (whiskerRightIso (hE.iso (isZero_objColour hz)) X)
  have iso : ∀ {X Y : Colours (isOperatorCategory_homotopyIndex C)} (_ : IsZero X) (_ : IsZero Y)
      (f : X ⟶ Y), IsIso f := fun hX hY f => ⟨hY.to_ _, hX.eq_of_src _ _, hY.eq_of_src _ _⟩
  exact ⟨iso (hE.of_iso (λ_ E)) (h E) _, iso (hE.of_iso (ρ_ E)) (h E) _⟩

/-- **There is a commutative algebra with zero underlying object.** -/
theorem exists_zeroAlgebra :
    ∃ A : (commutativeAlgebras C.proj) _⦋0⦌, IsZero (algebraColour C A) := by
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (underlyingSSet C) := quasicategory_fibre C.proj _
  have : Quasicategory (nullaryOperations C.proj : SSet.{u}) :=
    quasicategory_fibre ((ihom (Δ[1] : SSet.{u})).map C.proj) _
  obtain ⟨F, hF, -⟩ := FurtherNotions.exists_coCartesianSection C
  have hx : C.proj.app _ (F.app _ (NFin.pt 0)) = NFin.pt 0 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hF _) _
  have hz₁ : C.proj.app _ z.1 = NFin.pt 1 := (vertex_mem_fibre_iff _ _ _).1 z.2
  obtain ⟨c, hc⟩ := LanglandsTheory.exists_edge_of_isFinalOver
    (C.isSymmetricMonoidal.isCoCartesianFibration.isFinalOver_of_isStronglyFinal_fibre
      ((isStronglyFinal_iff_isHomTerminal z).2 hz.2)) (F.app _ (NFin.pt 0))
    (Edge.mk (NFin.fold.{u} 0).edge ((NFin.fold.{u} 0).src_eq.trans hx.symm)
      ((NFin.fold.{u} 0).tgt_eq.trans hz₁.symm))
  let η : (nullaryOperations C.proj : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv _ _ (SSet.yonedaEquiv.symm c.edge), (vertex_mem_fibre_iff _ _ _).2
      (congrArg (homVertexEquiv _ _) ((yonedaEquiv_symm_comp _ _).trans
        (congrArg SSet.yonedaEquiv.symm hc)) :)⟩
  have hη : nullaryEdge C η = c.edge := by
    rw [nullaryEdge, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have h₀ : IsZero (nullaryColour C η) := by
    rw [show nullaryColour C η = objColour z from
      Subtype.ext (congrArg (fun y => Truncated.HomotopyCategory.mk y)
        ((congrArg (C.total.δ 0) hη).trans c.tgt_eq))]
    exact isZero_objColour hz
  obtain ⟨A, hA⟩ := exists_algebra_of_isContractible _
    (isContractible_algebrasWithUnit_of_idempotent (isIdempotentObject_of_isZero hC hz h₀ _))
  obtain ⟨i, -⟩ := exists_iso_algebraColour hA
  exact ⟨A, h₀.of_iso i.symm⟩

/-- **Modules over an algebra with zero underlying object are zero.** -/
theorem isStronglyFinal_module {A : (commutativeAlgebras C.proj) _⦋0⦌}
    (hA : IsZero (algebraColour C A))
    (M : (underlying (commutativeModulesOver.proj C.proj A) : SSet.{u}) _⦋0⦌) :
    IsStronglyFinal M := by
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory C.total := inferInstance
  have : Quasicategory (underlyingSSet C) := quasicategory_fibre C.proj _
  have he := isIdempotentObject_of_isZero hC hz hA (algebraUnitHom C A)
  let F := Subcomplex.lift (algebraSection C.proj A)
    (range_le_fullSubcomplex _ (algebraSection_mem_localTuples he))
  have hx (x : (underlyingSSet C) _⦋0⦌) (hx : x.1 ∈ localTuples C (algebraUnitHom C A)) :
      IsStronglyFinal x := by
    have := (mem_localTuples_iff_colourOf x).1 hx
    have h : IsZero (colourOf x) := ((isZero_tensor hC hz _).of_iso
      (whiskerRightIso (hA.iso (isZero_objColour hz)) _)).of_iso
        ((λ_ _).symm ≪≫ asIso (algebraUnitHom C A ▷ colourOf x))
    exact (isStronglyFinal_iff_isHomTerminal x).2 (isZeroVertex_of_isZero_objColour ⟨z, hz⟩ h).2
  intro n σ hσ
  obtain ⟨b, hb⟩ := hx _ (moduleForget_mem_localTuples he M) n (σ ≫ moduleForget C.proj A)
    (congrArg ((moduleForget C.proj A).app _) hσ)
  obtain ⟨l, hl, -⟩ := (hasUnitalLifts_localTuples he).exists_lift_moduleForget A F
    (Subcomplex.lift_ι _ _)
    (isCoCartesianEdge_algebraSection_unit he (F.app _ (NFin.fold.{u} 0).edge).2) _ σ b (fun v => by
      have hv : v ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := by
        rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
        exact Set.mem_univ _
      rw [show b.app _ v = _ from congrArg (fun φ => φ.app _ ⟨v, hv⟩) hb]
      exact moduleForget_mem_localTuples he _) hb.symm
  exact ⟨l, hl⟩

omit hC in
/-- The values of an algebra with zero underlying object are final over the base. -/
theorem isFinalOver_algebraSection {A : (commutativeAlgebras C.proj) _⦋0⦌}
    (hA : IsZero (algebraColour C A)) (s : NFin.{u} _⦋0⦌) :
    IsFinalOver C.proj ((algebraSection C.proj A).app _ s) := by
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (underlyingSSet C) := quasicategory_fibre C.proj _
  have hF := isOperadMap_algebraSection C.proj A
  have hp : ∀ {k : ℕ} (y : NFin.{u} _⦋k⦌),
      C.proj.app _ ((algebraSection C.proj A).app _ y) = y := fun y =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hF.1 _) y
  let a (n : ℕ) : (fibre C.proj (NFin.pt n) : SSet.{u}) _⦋0⦌ :=
    ⟨(algebraSection C.proj A).app _ (NFin.pt n), (vertex_mem_fibre_iff _ _ _).2 (hp _)⟩
  have ha : IsStronglyFinal (a 1) := (isStronglyFinal_iff_isHomTerminal _).2
    (isZeroVertex_of_isZero_objColour (C := C) ⟨z, hz⟩ (x := a 1) hA).2
  obtain ⟨n, rfl⟩ : ∃ n, s = NFin.pt n :=
    ⟨(nerveEquiv s).card, (nerveEquiv.symm_apply_apply _).symm⟩
  exact IsCoCartesianFibration.isFinalOver_of_isStronglyFinal_fibre (z := a n)
    C.isSymmetricMonoidal.isCoCartesianFibration
    (C.isSymmetricMonoidal.isStronglyFinal_of_members ha
      (fun i => (NFin.rho n i).map (algebraSection C.proj A)) fun i =>
        ⟨hp _, (hF.2 _ ⟨NFin.isInertEdge_rho n i, isCoCartesianEdge_id _⟩).2⟩)

end

variable {C C' M : SymmetricMonoidalInfinityCategory.{u}}
  (hC : ∀ T, C.IsTensorProduct T → PreservesColimitsInEachVariable.{w} T)
  {z : (underlyingSSet C) _⦋0⦌} (hz : IsZeroVertex (underlyingSSet C) z)
  (hM : ∀ T, M.IsTensorProduct T → PreservesColimitsInEachVariable.{w} T)
  {P : C.total ⟶ C'.total} (hP : P ≫ C'.proj = C.proj) [IsIso C'.proj]
  {ev : C.total ⟶ M.total} (hev : IsSymMonFunctor C.proj M.proj ev) (hev' : IsEquivalence ev)

include hC hz hM hP hev hev' in
/-- **If `C'` has one tuple of each length, its objects are the modules over its functions** in `M`:
the right adjoint of `P` sends all objects to zero, so the functions are the zero algebra. -/
theorem exists_globalSections_of_isIso_proj :
    ∃ (A : (commutativeAlgebras M.proj) _⦋0⦌) (D : C'.total ⟶ C.total)
      (𝒪 : (commutativeAlgebras C'.proj) _⦋0⦌), IsLeftAdjoint P D ∧
      (∀ e, IsCoCartesianEdge C'.proj ((algebraSection _ 𝒪).app _ e)) ∧
      ∃ (hΓ : IsOperadMap C'.proj M.proj (D ≫ ev))
        (hA : algebraSection _ 𝒪 ≫ D ≫ ev = algebraSection _ A)
        (N : (underlyingSSet C') ⟶ underlying (commutativeModulesOver.proj C'.proj 𝒪)),
        N ≫ moduleForget _ 𝒪 = 𝟙 _ ∧ IsEquivalence (N ≫ FurtherNotions.moduleImage hΓ hA) := by
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have := C'.isSymmetricMonoidal.isCoCartesianFibration.1
  have := M.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory C.total := inferInstance
  have : Quasicategory C'.total := inferInstance
  have : Quasicategory (underlyingSSet C) := quasicategory_fibre C.proj _
  have : Quasicategory (underlyingSSet C') := quasicategory_fibre C'.proj _
  have : Quasicategory (underlyingSSet M) := quasicategory_fibre M.proj _
  obtain ⟨Z, hZ⟩ := exists_zeroAlgebra hC hz
  have hF := isFinalOver_algebraSection hz hZ
  have hZ' := isOperadMap_algebraSection C.proj Z
  obtain ⟨𝒪, N, h𝒪, hN, -⟩ := FurtherNotions.exists_isEquivalence_modules_trivialAlgebra C'
  have h₁ : algebraSection C'.proj 𝒪 ≫ C'.proj = 𝟙 _ := (isOperadMap_algebraSection C'.proj 𝒪).1
  have h₂ : (algebraSection C.proj Z ≫ ev) ≫ M.proj = 𝟙 _ := by
    rw [Category.assoc, hev.1, hZ'.1]
  obtain ⟨A, hA⟩ := FurtherTheory.exists_algebraSection_eq (q := M.proj)
    (O := algebraSection C.proj Z ≫ ev) ⟨h₂, fun e he => ⟨(congrArg NFin.IsInertEdge
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ _) e)).mpr he.1,
        hev.2 _ (hZ'.2 _ he).2⟩⟩
  have hp : P = C.proj ≫ inv C'.proj := (IsIso.eq_comp_inv _).2 hP
  have he := (hev'.isEquivalenceOver C.isSymmetricMonoidal.isCoCartesianFibration
    M.isSymmetricMonoidal.isCoCartesianFibration hev.1).isEquivalence_fibreMap (NFin.pt 1)
  let a : (underlyingSSet C) _⦋0⦌ := ⟨(algebraSection C.proj Z).app _ (NFin.pt 1),
    (vertex_mem_fibre_iff _ _ _).2 (ConcreteCategory.congr_hom (NatTrans.congr_app hZ'.1 _) _)⟩
  have ha : IsZeroVertex (underlyingSSet C) a :=
    isZeroVertex_of_isZero_objColour (C := C) ⟨z, hz⟩ (x := a) hZ
  have hA₀ : IsZero (algebraColour M A) := by
    have := isZero_objColour (C := M) (he.isZeroVertex_app ha)
    refine Eq.mp (congrArg IsZero (Subtype.ext ?_)) this
    exact congrArg (fun F : NFin.{u} ⟶ M.total => Truncated.HomotopyCategory.mk
      (V := (truncation 2).obj M.total) (F.app _ (NFin.pt 1))) hA.symm
  have hl : ∀ n, HasLiftingProperty ∂Δ[n].ι C'.proj := fun _ => inferInstance
  have hD : (C'.proj ≫ algebraSection C.proj Z) ≫ ev = C'.proj ≫ algebraSection M.proj A := by
    rw [Category.assoc, hA]
  refine ⟨A, C'.proj ≫ algebraSection C.proj Z, 𝒪, ?_, h𝒪, ⟨?_, fun e he => ?_⟩, ?_, N, hN, ?_⟩
  · refine isLeftAdjoint_of_isFinalOver ?_ fun b => ?_
    · rw [hp, Category.assoc, reassoc_of% hZ'.1, IsIso.hom_inv_id]
    · rw [hp]
      exact (hF _).comp (isFinalOver_of_hasLiftingProperty (fun _ => inferInstance) _)
  · rw [hD, Category.assoc, (isOperadMap_algebraSection M.proj A).1, Category.comp_id]
  · rw [hD]
    exact (isOperadMap_algebraSection M.proj A).2 _ ⟨he.1, isCoCartesianEdge_id _⟩
  · rw [hD, reassoc_of% h₁]
  · refine isEquivalence_of_forall_isStronglyFinal _
      ⟨(algebraSection C'.proj 𝒪).app _ (NFin.pt 1), (vertex_mem_fibre_iff _ _ _).2
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) _)⟩ (fun x => ?_)
      (isStronglyFinal_module hM (he.isZeroVertex_app hz) hA₀)
    exact IsFinalOver.isStronglyFinal_fibre (D := FinPtd) x
      (isFinalOver_of_hasLiftingProperty hl _)

end InfinityCat.Operators
