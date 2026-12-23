import Canon.Lemmas.LanglandsSatake.Fibre.StructureModuleDual
import Canon.Lemmas.LanglandsSatake.Fibre.SupportedClasses
import Canon.Lemmas.LanglandsSatake.Weight.ClauseHolonomic
import Canon.Lemmas.LanglandsStatement.NaturalDuality

/-!
# Classes spanned by supported ones

On a smooth proper variety, if restriction to closed subsets is jointly injective on the classes
of the dual of a holonomic module, the classes of the module in the complementary degree are sums
of classes that factor through complexes supported on those subsets.

## Main results

* `LanglandsSatake.iSup_range_precompRestrict_eq_top`
* `LanglandsSatake.mem_iSup_classesOutside`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  TopologicalSpace LanglandsStatement DerivedCategory Opposite
  ClassicalLanglands.ProperComparison

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

section Trace

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

universe w

/-- Composition with classes into `O_n`, followed by one functional, is a perfect pairing on the
holonomic modules with shifts. -/
theorem exists_perfect_trace [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [IsProper X.hom] (n : ℕ) :
    ∃ τ : Module.Dual k (Ext (structureModuleOfDim X n) (structureModuleOfDim X n) (2 * n)),
      ∀ M, IsHolonomicDModule M → ∀ i j (h : i + j = 2 * n),
        Function.Bijective fun a : Ext (structureModuleOfDim X n) M i =>
          τ.comp (yonedaMap k (structureModuleOfDim X n) (2 * n) M i j h a) := by
  obtain ⟨Φ, hbij, hnat⟩ := hasNatDuality_structureModuleOfDim X n
  obtain ⟨τ, hτ⟩ := bijective_ext_comp_of_natBijective (structureModuleOfDim X n) (2 * n)
    (holonomicComplexes_single (isHolonomicDModule_structureModuleOfDim n)) Φ hbij hnat
  exact ⟨τ, fun M hM => hτ M fun a =>
    (holonomicComplexes X).le_shift a _ (holonomicComplexes_single hM)⟩

/-- No classes of a holonomic module lie above twice the dimension. -/
theorem subsingleton_ext_structureModuleOfDim (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [IsProper X.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsHolonomicDModule M) {n j : ℕ} (hn : 2 * n < j) :
    Subsingleton (Ext (structureModuleOfDim X n) M j) := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  obtain ⟨Φ, hbij, -⟩ := hasNatDuality_structureModuleOfDim X n
  exact (subsingleton_ext_of_natBijective (structureModuleOfDim X n) (2 * n) Φ hbij M
    (fun a => (holonomicComplexes X).le_shift a _ (holonomicComplexes_single hM)) hn).1

end Trace

attribute [local instance] HasDerivedCategory.standard

section Generic

variable {k : Type u} [Field k] {X : Scheme.{u}}
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]
  {O M' : SheafOfModules.{u} R} {ι : Type*} {T : ι → Set X} (hT : ∀ l, IsClosed (T l))
  {N i j : ℕ} (h : i + j = N)

variable (k O M' j) in
/-- Precomposition with restriction to a closed subset. -/
def precompRestrict (l : ι) :
    Ext ((extendByZero (hT l).isLocallyClosed).obj M') O j →ₗ[k] Ext M' O j where
  toFun x := (Ext.mk₀ (restrictToClosed M' (hT l))).comp x (zero_add j)
  map_add' _ _ := Ext.comp_add _ _ _ _
  map_smul' c _ := Ext.comp_smul _ _ _ c

/-- **Joint injectivity of restriction gives spanning by supported extensions.** -/
theorem iSup_range_precompRestrict_eq_top (τ : Module.Dual k (Ext O O N))
    (hperf : Function.Surjective fun a : Ext O M' i => τ.comp (yonedaMap k O N M' i j h a))
    (hO : Function.Injective
      fun z : Ext O O N => τ.comp (yonedaMap k O N O N 0 (add_zero _) z))
    (hinj : ∀ a : Ext O M' i,
      (∀ l b, a.comp (precompRestrict k O M' hT j l b) h = 0) → a = 0) :
    ⨆ l, LinearMap.range (precompRestrict k O M' hT j l) = ⊤ := by
  refine Submodule.dualAnnihilator_eq_bot_iff.1 (eq_bot_iff.2 fun φ hφ => ?_)
  obtain ⟨a, rfl⟩ := hperf φ
  rw [Submodule.mem_bot, hinj a fun l b => hO (LinearMap.ext fun f => ?_)]
  · exact congrArg τ.comp (map_zero _) |>.trans τ.comp_zero
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 f
  have h0 := (Submodule.mem_dualAnnihilator _).1 hφ _ (Submodule.mem_iSup_of_mem l
    ⟨b.comp (Ext.mk₀ g) (add_zero j), rfl⟩)
  simp only [LinearMap.comp_apply, yonedaMap_apply, map_zero,
    LinearMap.zero_apply] at h0 ⊢
  rw [← h0]
  simp only [precompRestrict, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Ext.comp_assoc a _ _ h (add_zero j) (by omega), Ext.comp_assoc_of_third_deg_zero]

/-- An extension through the restriction to a closed subset factors outside its complement. -/
theorem factorsOutside_precompRestrict (l : ι)
    (b : Ext ((extendByZero (hT l).isLocallyClosed).obj M') O j) :
    FactorsOutside (⟨(T l)ᶜ, (hT l).isOpen_compl⟩ : Opens X)
      (precompRestrict k O M' hT j l b).hom := by
  refine ⟨(singleFunctor _ 0).obj ((extendByZero (hT l).isLocallyClosed).obj M'),
    (singleFunctor _ 0).map (restrictToClosed M' (hT l)), b.hom,
    supportOutside_single_of_isZero_stalkAb (R := R) (U := ⟨(T l)ᶜ, (hT l).isOpen_compl⟩)
      fun x hx => isZero_stalkAb_extendByZero _ _ hx, ?_⟩
  simp only [precompRestrict, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp]

end Generic

section Transpose

universe v v₀

/-- Transposition by a duality: maps `L' ⟶ S⟦j⟧`, `L'` the dual of `L` and `S` self-dual, give all
maps `S ⟶ L⟦j⟧`, keeping every property kept by composition, shifts and the duality. -/
theorem exists_transpose {C : Type v} [Category.{v₀} C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] (D : Cᵒᵖ ⥤ C) [D.Additive]
    (η : 𝟭 C ⟶ D.rightOp ⋙ D) {L L' S : C} (j : ℤ) [IsIso (η.app L)] (e : D.obj (op L) ≅ L')
    (q : D.obj (op (S⟦-j⟧)) ≅ S⟦j⟧) :
    ∃ Ψ : (L' ⟶ S⟦j⟧) →+ (S ⟶ L⟦j⟧), Function.Surjective Ψ ∧
      ∀ (P : ∀ ⦃A B : C⦄, (A ⟶ B) → Prop),
        (∀ ⦃A B B' : C⦄ (f : A ⟶ B) (g : B ⟶ B'), P f → P (f ≫ g)) →
        (∀ ⦃A' A B : C⦄ (g : A' ⟶ A) (f : A ⟶ B), P f → P (g ≫ f)) →
        (∀ ⦃A B : C⦄ (f : A ⟶ B), P f → P ((shiftFunctor C j).map f)) →
        (∀ ⦃A B : C⦄ (f : A ⟶ B), P f → P (D.map f.op)) → ∀ y, P y → P (Ψ y) := by
  let c := (shiftFunctorCompIsoId C (-j) j (neg_add_cancel j)).app S
  let ψ : (L' ⟶ S⟦j⟧) → (S ⟶ L⟦j⟧) := fun y =>
    c.inv ≫ (shiftFunctor C j).map
      (η.app (S⟦-j⟧) ≫ D.map (e.hom ≫ y ≫ q.inv).op ≫ inv (η.app L))
  refine ⟨AddMonoidHom.mk' ψ fun y y' => by
      simp only [ψ, Preadditive.add_comp, Preadditive.comp_add, op_add, Functor.map_add],
    fun f => ?_, fun P h₁ h₂ h₃ h₄ y hy => h₂ _ _ (h₃ _ (h₂ _ _ (h₁ _ _
      (h₄ _ (h₂ _ _ (h₁ _ _ hy))))))⟩
  obtain ⟨g, hg⟩ := (shiftFunctor C j).map_surjective (c.hom ≫ f)
  refine ⟨e.inv ≫ D.map g.op ≫ q.hom, ?_⟩
  have hn : η.app (S⟦-j⟧) ≫ D.map (D.map g.op).op ≫ inv (η.app L) = g := by
    rw [← Category.assoc, IsIso.comp_inv_eq]
    exact (η.naturality g).symm
  simp only [AddMonoidHom.mk'_apply, ψ, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id]
  rw [hn, hg, c.inv_hom_id_assoc]

end Transpose

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [IsProper X.hom]
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)} {ι : Type*} {T : ι → Set X.left}
  (hT : ∀ l, IsClosed (T l)) {n i j : ℕ} (h : i + j = 2 * n)

set_option maxHeartbeats 500000 in
-- instance search in the derived category of modules over differential operators
/-- **Classes spanned by supported ones.** -/
theorem mem_iSup_classesOutside (hM : IsHolonomicDModule M) (hM' : IsHolonomicDModule M')
    (e : (duality X).obj (op ((singleFunctor _ 0).obj M)) ≅ (singleFunctor _ 0).obj M')
    (hinj : ∀ a : Ext (structureModuleOfDim X n) M' i,
      (∀ l b, a.comp (precompRestrict k (structureModuleOfDim X n) M' hT j l b) h = 0) → a = 0)
    (x : Ext (structureModuleOfDim X n) M j) :
    x ∈ ⨆ l, classesOutside (⟨(T l)ᶜ, (hT l).isOpen_compl⟩ : X.left.Opens)
      (structureModuleOfDim X n) M j := by
  let D := duality X
  let s := singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0
  let S := s.obj (structureModuleOfDim X n)
  obtain ⟨dO⟩ : Nonempty (D.obj (op S) ≅ S) :=
    nonempty_duality_structureModuleOfDim ⟨X, ‹_›, inferInstance, inferInstance⟩ n
  obtain ⟨q⟩ := Pretriangulated.nonempty_iso_obj_shift D
    (fun hT => exists_distinguished_duality_map X hT) S (-(j : ℤ))
  let q' : D.obj (op (S⟦-(j : ℤ)⟧)) ≅ S⟦(j : ℤ)⟧ :=
    q ≪≫ (shiftFunctor _ _).mapIso dO ≪≫ eqToIso (by rw [neg_neg])
  have : IsIso ((biduality X).app (s.obj M)) :=
    isIso_biduality_app_single X (isHolonomicDModule_iff.1 hM).1 0
  obtain ⟨Ψ, hΨ, hP⟩ := exists_transpose D (biduality X) (j : ℤ) e q'
  let back : Ext M' (structureModuleOfDim X n) j →+ Ext (structureModuleOfDim X n) M j :=
    ((Ext.homAddEquiv
      (C := SheafOfModules.{u} (differentialOperatorSheaf X))).symm.toAddMonoidHom).comp
      (Ψ.comp Ext.homAddEquiv.toAddMonoidHom)
  have hback : ∀ y l, FactorsOutside (⟨(T l)ᶜ, (hT l).isOpen_compl⟩ : X.left.Opens) y.hom →
      back y ∈ ⨆ l, classesOutside (⟨(T l)ᶜ, (hT l).isOpen_compl⟩ : X.left.Opens)
        (structureModuleOfDim X n) M j := fun y l hy => by
    refine AddSubgroup.mem_iSup_of_mem l
      (show FactorsOutside (R := differentialOperatorSheaf X) _ (back y).hom from ?_)
    rw [show (back y).hom = Ψ y.hom from Ext.homAddEquiv.apply_symm_apply _]
    exact hP (fun _ _ f => FactorsOutside _ f) (fun _ _ _ _ g hf => hf.comp g)
      (fun _ _ _ g _ hf => hf.precomp g) (fun _ _ _ hf => hf.shift _)
      (fun _ _ _ hf => by
        obtain ⟨N, u, v, hN, rfl⟩ := hf
        exact ⟨D.obj (op N), D.map v.op, D.map u.op, supportOutside_duality X _ hN,
          (D.map_comp _ _).symm⟩) _ hy
  obtain ⟨y₀, hy₀⟩ := hΨ x.hom
  obtain ⟨y, rfl⟩ := Ext.homAddEquiv.surjective y₀
  have hx : back y = x := Ext.homAddEquiv.symm_apply_eq.2 hy₀
  obtain ⟨τ, hτ⟩ := exists_perfect_trace.{u, u + 1} X n
  have hy : y ∈ ⨆ l, LinearMap.range (precompRestrict k (structureModuleOfDim X n) M' hT j l) := by
    refine (iSup_range_precompRestrict_eq_top hT h τ (hτ M' hM' i j h).2
      (hτ _ (isHolonomicDModule_structureModuleOfDim n) (2 * n) 0 (add_zero _)).1 hinj).ge ?_
    exact Submodule.mem_top
  rw [← hx]
  refine Submodule.iSup_induction (motive := fun y => back y ∈ _) _ hy ?_ ?_
    fun y y' hy hy' => by rw [map_add]; exact add_mem hy hy'
  · rintro l _ ⟨b, rfl⟩
    exact hback _ l (factorsOutside_precompRestrict hT l b)
  · rw [map_zero]
    exact zero_mem _

end LanglandsSatake

end
