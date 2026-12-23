import Canon.Lemmas.GeometricCanonicalBasis.LinearCombination
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-!
# Local bases of sheaves of modules

A sheaf of modules is free of finite rank over an object `V` of the site if and only if it has
sections over `V` whose restrictions are a basis over every object over `V`.

## Main definitions

* `IsLocalBasis e`: the family `e` of sections over an object is a local basis.

## Main results

* `nonempty_iso_free_iff`, `IsLocalBasis.nonempty_iso_free`: the case of the whole site.
* `nonempty_over_iso_free_iff`: a sheaf of modules is free over `V` if and only if it has a local
  basis over `V`.
-/

universe u

open CategoryTheory Limits Opposite SheafOfModules

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {M N : SheafOfModules.{u} R} {I : Type*} [Fintype I]

/-- The linear combinations of sections of a sheaf of modules over an object of the site. -/
noncomputable def sectionsCombination (s : I → M.sections) (U : Cᵒᵖ) :
    (I → R.obj.obj U) →ₗ[R.obj.obj U] M.val.obj U :=
  Fintype.linearCombination _ fun i ↦ (s i).eval U

/-- Morphisms of sheaves preserve linear combinations of global sections. -/
theorem app_sectionsCombination (f : M ⟶ N) (s : I → M.sections) (U : Cᵒᵖ) (c : I → R.obj.obj U) :
    f.val.app U (sectionsCombination s U c) =
      sectionsCombination (fun i ↦ sectionsMap f (s i)) U c :=
  (map_sum (f.val.app U).hom _ _).trans
    (Finset.sum_congr rfl fun i _ ↦ (f.val.app U).hom.map_smul (c i) _)

/-- A family of sections of a sheaf of modules over an object `V` of the site is a local basis if
its restrictions to all objects over `V` are bases. -/
def IsLocalBasis {V : C} (e : I → M.val.obj (op V)) : Prop :=
  ∀ ⦃W : C⦄ (g : W ⟶ V), Function.Bijective
    (Fintype.linearCombination (R.obj.obj (op W)) fun i ↦ M.val.restrictₛₗ g.op (e i))

/-- The restriction of a restriction. -/
theorem restrict_restrict {U V W : C} (f : W ⟶ V) (g : V ⟶ U) (s : M.val.obj (op U)) :
    M.val.restrictₛₗ f.op (M.val.restrictₛₗ g.op s) = M.val.restrictₛₗ (f ≫ g).op s :=
  (M.val.map_comp_apply g.op f.op s).symm

/-- The restriction of a linear combination is the linear combination of the restrictions. -/
theorem restrict_linearCombination {U V : C} (g : V ⟶ U) (e : I → M.val.obj (op U))
    (c : I → R.obj.obj (op U)) :
    M.val.restrictₛₗ g.op (Fintype.linearCombination _ e c) =
      Fintype.linearCombination (R.obj.obj (op V)) (fun i ↦ M.val.restrictₛₗ g.op (e i))
        fun i ↦ R.obj.map g.op (c i) := by
  simp only [Fintype.linearCombination_apply, map_sum, map_smulₛₗ]

/-- Isomorphisms of the site preserve bases. -/
theorem bijective_restrict_iff {W W' : C} (b : W ≅ W') (e : I → M.val.obj (op W')) :
    Function.Bijective (Fintype.linearCombination (R.obj.obj (op W))
      fun i ↦ M.val.restrictₛₗ b.hom.op (e i)) ↔
    Function.Bijective (Fintype.linearCombination (R.obj.obj (op W')) e) := by
  have h₁ : Function.Bijective (R.obj.map b.hom.op) := ConcreteCategory.bijective_of_isIso _
  have h₂ : Function.Bijective (M.val.presheaf.map b.hom.op) :=
    ConcreteCategory.bijective_of_isIso _
  rw [← Function.Bijective.of_comp_iff _ (h₁.comp_left (α := I))]
  exact (iff_of_eq (congrArg Function.Bijective
    (funext fun c ↦ (restrict_linearCombination b.hom e c).symm))).trans
      (Function.Bijective.of_comp_iff' h₂ _)

/-- A local basis is a basis. -/
theorem IsLocalBasis.bijective {U : C} {e : I → M.val.obj (op U)} (he : IsLocalBasis e) :
    Function.Bijective (Fintype.linearCombination (R.obj.obj (op U)) e) :=
  (bijective_restrict_iff (Iso.refl U) e).1 (he (𝟙 U))

/-- The restrictions of a local basis are local bases. -/
theorem IsLocalBasis.restrict {U V : C} {e : I → M.val.obj (op U)} (he : IsLocalBasis e)
    (g : V ⟶ U) : IsLocalBasis fun i ↦ M.val.restrictₛₗ g.op (e i) := fun W h ↦ by
  convert he (h ≫ g) using 4 with i
  exact restrict_restrict h g (e i)

/-- A reindexed local basis is a local basis. -/
theorem IsLocalBasis.reindex {I' : Type*} [Fintype I'] {U : C} {e : I → M.val.obj (op U)}
    (he : IsLocalBasis e) (σ : I' ≃ I) : IsLocalBasis fun i ↦ e (σ i) := fun V g ↦ by
  have h (c : I' → R.obj.obj (op V)) : Fintype.linearCombination (R.obj.obj (op V))
      (fun i ↦ M.val.restrictₛₗ g.op (e (σ i))) c = Fintype.linearCombination (R.obj.obj (op V))
        (fun i ↦ M.val.restrictₛₗ g.op (e i)) (σ.arrowCongr (Equiv.refl _) c) := by
    simp only [Fintype.linearCombination_apply]
    exact Fintype.sum_equiv σ _ _ (by simp)
  exact (funext h : _ = _ ∘ _) ▸ (he g).comp (σ.arrowCongr (Equiv.refl _)).bijective

/-- Invertible matrices act on local bases. -/
theorem IsLocalBasis.of_matrix {I' : Type*} [Fintype I'] [DecidableEq I] [DecidableEq I'] {U : C}
    {e : I → M.val.obj (op U)} (he : IsLocalBasis e) {A : Matrix I' I (R.obj.obj (op U))}
    {B : Matrix I I' (R.obj.obj (op U))} (hAB : A * B = 1) (hBA : B * A = 1) :
    IsLocalBasis fun k ↦ Fintype.linearCombination _ e (A k) := fun V g ↦ by
  let r : R.obj.obj (op U) →+* R.obj.obj (op V) := (R.obj.map g.op).hom
  have h₁ (c : I' → R.obj.obj (op V)) : Fintype.linearCombination (R.obj.obj (op V))
      (fun k ↦ M.val.restrictₛₗ g.op (Fintype.linearCombination _ e (A k))) c =
      Fintype.linearCombination (R.obj.obj (op V)) (fun i ↦ M.val.restrictₛₗ g.op (e i))
        (Matrix.vecMul c (A.map r)) := by
    simp only [restrict_linearCombination, linearCombination_vecMul]
    rfl
  have h₂ : Function.Bijective fun c : I' → R.obj.obj (op V) ↦ Matrix.vecMul c (A.map r) := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun c ↦ Matrix.vecMul c (B.map r), fun c ↦ ?_,
      fun c ↦ ?_⟩
    · simp only [Matrix.vecMul_vecMul, ← Matrix.map_mul, hAB]
      simp
    · simp only [Matrix.vecMul_vecMul, ← Matrix.map_mul, hBA]
      simp
  exact (funext h₁ : _ = _ ∘ _) ▸ (he g).comp h₂

/-- A family of sections is a local basis if its restrictions are linearly independent and generate
the sheaf locally. -/
theorem isLocalBasis_of_local [J.HasSheafCompose (forget RingCat.{u})] {U : C}
    {e : I → M.val.obj (op U)} (h₁ : ∀ ⦃V : C⦄ (g : V ⟶ U), Function.Injective
      (Fintype.linearCombination (R.obj.obj (op V)) fun i ↦ M.val.restrictₛₗ g.op (e i)))
    (h₂ : ∀ ⦃V : C⦄ (g : V ⟶ U) (s : M.val.obj (op V)), ∃ S ∈ J V, ∀ ⦃W : C⦄ (f : W ⟶ V), S f →
      ∃ c : I → R.obj.obj (op W), Fintype.linearCombination (R.obj.obj (op W))
        (fun i ↦ M.val.restrictₛₗ f.op (M.val.restrictₛₗ g.op (e i))) c = M.val.restrictₛₗ f.op s) :
    IsLocalBasis e := fun V g ↦ ⟨h₁ g, fun s ↦ by
  obtain ⟨S, hS, h⟩ := h₂ g s
  choose c hc using h
  have hR := (isSheaf_iff_isSheaf_of_type J _).1
    (GrothendieckTopology.HasSheafCompose.isSheaf (F := forget RingCat.{u}) R.obj R.property) S hS
  let x (i : I) : Presieve.FamilyOfElements (R.obj ⋙ forget RingCat.{u}) S.arrows :=
    fun W f hf ↦ c f hf i
  have hx (i : I) : (x i).Compatible := by
    refine (Presieve.compatible_iff_sieveCompatible _).2 fun W W' f f' hf ↦ ?_
    have h₃ : c (f' ≫ f) (S.downward_closed hf f') = fun i ↦ R.obj.map f'.op (c f hf i) := by
      refine h₁ ((f' ≫ f) ≫ g) ?_
      simp only [← restrict_restrict (f' ≫ f) g, hc]
      simp only [← restrict_restrict f' f, ← restrict_linearCombination, hc]
    exact congrFun h₃ i
  refine ⟨fun i ↦ hR.amalgamate (x i) (hx i), M.isSheaf.isSeparated V S hS _ _ fun W f hf ↦ ?_⟩
  refine (restrict_linearCombination f _ _).trans (Eq.trans ?_ (hc f hf))
  exact congrArg _ (funext fun i ↦ hR.valid_glue (hx i) f hf)⟩

section Free

variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The tautological sections of a free sheaf of modules of finite rank are a basis over every
object of the site. -/
theorem bijective_sectionsCombination_freeSection (I : Type u) [Fintype I] (U : Cᵒᵖ) :
    Function.Bijective (sectionsCombination (freeSection (R := R) (I := I)) U) := by
  classical
  let π (j : I) : free (R := R) I ⟶ unit R :=
    Cofan.IsColimit.desc (isColimitFreeCofan I) fun i ↦ if i = j then 𝟙 _ else 0
  have hπ (i j : I) : ιFree i ≫ π j = if i = j then 𝟙 _ else 0 :=
    Cofan.IsColimit.fac (isColimitFreeCofan I) _ i
  have hid : ∑ j, π j ≫ ιFree j = 𝟙 (free (R := R) I) :=
    Cofan.IsColimit.hom_ext (isColimitFreeCofan I) _ _ fun i ↦ by
      change ιFree i ≫ (_ : free (R := R) I ⟶ _) = ιFree i ≫ 𝟙 _
      simp only [Preadditive.comp_sum, ← Category.assoc, hπ]
      simp [ite_comp]
  let coord (j : I) : (free (R := R) I).val.obj U →ₗ[R.obj.obj U] R.obj.obj U :=
    ((π j).val.app U).hom
  have h₁ (i j : I) : coord j ((freeSection i).eval U) = if i = j then 1 else 0 := by
    change (ιFree i ≫ π j).val.app U (1 : R.obj.obj U) = _
    rw [hπ]
    split_ifs <;> rfl
  refine ⟨fun c c' h ↦ funext fun j ↦ ?_, fun x ↦ ⟨fun j ↦ coord j x, ?_⟩⟩
  · have key (c : I → R.obj.obj U) : coord j (sectionsCombination freeSection U c) = c j := by
      simp [sectionsCombination, Fintype.linearCombination_apply, h₁]
    rw [← key c, h, key c']
  · let ev : (free (R := R) I ⟶ free I) →+ (free (R := R) I).val.obj U :=
      AddMonoidHom.mk' (fun f ↦ f.val.app U x) fun _ _ ↦ rfl
    refine Eq.trans ?_ (show ev (∑ j, π j ≫ ιFree j) = x by rw [hid]; rfl)
    rw [map_sum, sectionsCombination, Fintype.linearCombination_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine (((ιFree (R := R) j).val.app U).hom.map_smul (coord j x) (1 : R.obj.obj U)).symm.trans ?_
    exact congrArg ((ιFree (R := R) j).val.app U) (mul_one (coord j x))

/-- A sheaf of modules is free of finite rank if and only if it has sections that are a basis over
every object of the site. -/
theorem nonempty_iso_free_iff {I : Type u} [Fintype I] : Nonempty (M ≅ free I) ↔
    ∃ s : I → M.sections, ∀ U, Function.Bijective (sectionsCombination s U) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨fun i ↦ sectionsMap e.inv (freeSection i), fun U ↦ ?_⟩, fun ⟨s, hs⟩ ↦ ?_⟩
  · have h : Function.Bijective (e.inv.val.app U) :=
      ConcreteCategory.bijective_of_isIso ((evaluation R U).map e.inv)
    convert h.comp (bijective_sectionsCombination_freeSection I U) using 1
    exact funext fun c ↦ (app_sectionsCombination e.inv freeSection U c).symm
  · let φ : free I ⟶ M := M.freeHomEquiv.symm s
    have h (U : Cᵒᵖ) : Function.Bijective (φ.val.app U) := by
      have h₁ : φ.val.app U ∘ sectionsCombination freeSection U = sectionsCombination s U := by
        refine funext fun c ↦ (app_sectionsCombination φ freeSection U c).trans ?_
        congr 2
        exact funext fun i ↦ sectionsMap_freeHomEquiv_symm_freeSection s i
      exact (Function.Bijective.of_comp_iff _ (bijective_sectionsCombination_freeSection I U)).1
        (h₁ ▸ hs U)
    let e (U : Cᵒᵖ) : (free I).val.obj U ≅ M.val.obj U :=
      have := (ConcreteCategory.isIso_iff_bijective (φ.val.app U)).2 (h U)
      asIso (φ.val.app U)
    exact ⟨((fullyFaithfulForget R).preimageIso
      (PresheafOfModules.isoMk e fun _ _ f ↦ φ.val.naturality f)).symm⟩

/-- A sheaf of modules with a local basis over the terminal object is free. -/
theorem IsLocalBasis.nonempty_iso_free {I : Type u} [Fintype I] {T : C} (hT : IsTerminal T)
    {e : I → M.val.obj (op T)} (he : IsLocalBasis e) : Nonempty (M ≅ free I) :=
  nonempty_iso_free_iff.2 ⟨fun i ↦ PresheafOfModules.sectionsMk
    (fun U ↦ M.val.restrictₛₗ (hT.from U.unop).op (e i)) fun U _ f ↦
      (restrict_restrict f.unop (hT.from U.unop) (e i)).trans
        (M.val.congr_map_apply (congrArg Quiver.Hom.op (hT.hom_ext _ _)) _),
      fun U ↦ he (hT.from U.unop)⟩

end Free

/-- A sheaf of modules is free of finite rank over an object `V` if and only if it has a local basis
over `V`. -/
theorem nonempty_over_iso_free_iff {V : C} [HasWeakSheafify (J.over V) AddCommGrpCat.{u}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}] {I : Type u} [Fintype I] :
    Nonempty (M.over V ≅ free I) ↔ ∃ e : I → M.val.obj (op V), IsLocalBasis e := by
  rw [nonempty_iso_free_iff]
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨fun i ↦ (s i).eval (op (Over.mk (𝟙 V))), fun W g ↦ ?_⟩, fun ⟨e, he⟩ ↦
    ⟨fun i ↦ PresheafOfModules.sectionsMk (fun U ↦ M.val.restrictₛₗ U.unop.hom.op (e i))
      fun U U' f ↦ ?_, fun U ↦ he U.unop.hom⟩⟩
  · have h (i : I) : M.val.restrictₛₗ g.op ((s i).eval (op (Over.mk (𝟙 V)))) =
        (s i).eval (op (Over.mk g)) := (s i).2 (Over.homMk g : Over.mk g ⟶ Over.mk (𝟙 V)).op
    simp only [h]
    exact hs (op (Over.mk g))
  · exact (M.val.map_comp_apply U.unop.hom.op f.unop.left.op (e i)).symm.trans
      (M.val.congr_map_apply (congrArg Quiver.Hom.op (Over.w f.unop)) _)

end ComparisonTheorems.GeometricCanonicalBasis
