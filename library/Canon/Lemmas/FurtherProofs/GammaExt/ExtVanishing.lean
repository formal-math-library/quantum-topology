import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Generator.Presheaf
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Vanishing of extension groups along exact sequences and adjunctions

Tools to show that an extension group `Ext X Y n` of an abelian category is zero: the long exact
sequence of a short exact sequence in the first variable, and an adjunction `L ⊣ R` such that `R Y`
is injective.  The last section is about functors with values in abelian groups, where exactness is
tested on elements.

## Main results

* `HigherCat.GammaExt.subsingleton_right`, `HigherCat.GammaExt.subsingleton_middle`: two parts of
  the long exact sequence.
* `HigherCat.GammaExt.subsingleton_of_injective_right`: `Ext (L X) Y (n + 1)` is zero if `R Y`
  is injective.
* `HigherCat.GammaExt.subsingleton_kerFunctor`: the extension groups of the kernels in an exact
  sequence of functors with values in abelian groups.
-/

universe w w' v u v' u'

open CategoryTheory Limits Abelian

namespace HigherCat.GammaExt

section Sequence

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {S : ShortComplex C}

/-- In a short exact sequence, the extension group of the last term in degree `n + 1` is zero if
that of the middle term in degree `n + 1` and that of the first term in degree `n` are. -/
theorem subsingleton_right (hS : S.ShortExact) (Y : C) (n : ℕ)
    (h₁ : Subsingleton (Ext.{w} S.X₁ Y n)) (h₂ : Subsingleton (Ext.{w} S.X₂ Y (n + 1))) :
    Subsingleton (Ext.{w} S.X₃ Y (n + 1)) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS Y x (Subsingleton.elim _ _)
    (add_comm 1 n)
  rw [Subsingleton.elim y 0, Ext.comp_zero]

/-- In a short exact sequence, the extension group of the middle term is zero if those of the
first and of the last term are. -/
theorem subsingleton_middle (hS : S.ShortExact) (Y : C) (n : ℕ)
    (h₁ : Subsingleton (Ext.{w} S.X₁ Y n)) (h₃ : Subsingleton (Ext.{w} S.X₃ Y n)) :
    Subsingleton (Ext.{w} S.X₂ Y n) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₂ hS Y x (Subsingleton.elim _ _)
  rw [Subsingleton.elim y 0, Ext.comp_zero]

end Sequence

section Adjunction

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {L : C ⥤ D} {R : D ⥤ C}

/-- A right adjoint that preserves epimorphisms preserves short exact sequences. -/
theorem shortExact_map_rightAdjoint (adj : L ⊣ R) [R.PreservesZeroMorphisms]
    [R.PreservesEpimorphisms] {S : ShortComplex D} (hS : S.ShortExact) :
    (S.map R).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  have : PreservesLimitsOfSize.{0, 0} R := adj.rightAdjoint_preservesLimits
  exact
    { exact := hS.exact.map_of_mono_of_preservesKernel R inferInstance inferInstance
      mono_f := inferInstanceAs (Mono (R.map S.f))
      epi_g := inferInstanceAs (Epi (R.map S.g)) }

/-- The sequence of an object of a category with enough injectives, an injective object that
contains it, and their quotient. -/
noncomputable abbrev underComplex [EnoughInjectives D] (Y : D) : ShortComplex D :=
  ShortComplex.mk (Injective.ι Y) (cokernel.π (Injective.ι Y)) (cokernel.condition _)

/-- The sequence of an object, an injective object that contains it, and their quotient is short
exact. -/
theorem shortExact_underComplex [EnoughInjectives D] (Y : D) : (underComplex Y).ShortExact where
  exact := ShortComplex.exact_cokernel (Injective.ι Y)
  mono_f := inferInstanceAs (Mono (Injective.ι Y))
  epi_g := inferInstanceAs (Epi (cokernel.π (Injective.ι Y)))

/-- A short exact sequence with injective first term has a section. -/
theorem exists_section {T : ShortComplex C} (hT : T.ShortExact) (h : Injective T.X₁) :
    ∃ s : T.X₃ ⟶ T.X₂, s ≫ T.g = 𝟙 T.X₃ :=
  ⟨hT.splittingOfInjective.s, hT.splittingOfInjective.s_g⟩

omit [Abelian C] in
/-- A retract of an injective object is injective. -/
theorem injective_of_section {A B : C} (s : A ⟶ B) (p : B ⟶ A) (h : s ≫ p = 𝟙 A)
    (hB : Injective B) : Injective A :=
  ⟨fun g f _ => ⟨Injective.factorThru (g ≫ s) f ≫ p, by
    rw [Injective.comp_factorThru_assoc, Category.assoc, h, Category.comp_id]⟩⟩

/-- A map to the last term of a short exact sequence that lifts to the middle term has zero
product with the class of the sequence. -/
theorem comp_extClass_eq_zero [HasExt.{w} C] {T : ShortComplex C} (hT : T.ShortExact) {X : C}
    (a : X ⟶ T.X₂) (φ : X ⟶ T.X₃) (h : a ≫ T.g = φ) :
    (Ext.mk₀ φ).comp hT.extClass (zero_add 1) = 0 := by
  rw [← h, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hT.comp_extClass, Ext.comp_zero]

/-- Let `L` be left adjoint to `R`, preserve monomorphisms, and let `R` preserve epimorphisms.
If `R Y` is injective, then all higher extension groups of the objects `L X` by `Y` are zero. -/
theorem subsingleton_of_injective_right [HasExt.{w} D] [EnoughInjectives D] (adj : L ⊣ R)
    [L.PreservesMonomorphisms] [R.PreservesZeroMorphisms] [R.PreservesEpimorphisms] (X : C)
    (n : ℕ) (Y : D) (hY : Injective (R.obj Y)) :
    Subsingleton (Ext.{w} (L.obj X) Y (n + 1)) := by
  have hS := shortExact_underComplex Y
  obtain ⟨s, hs⟩ : ∃ s : R.obj (underComplex Y).X₃ ⟶ R.obj (underComplex Y).X₂,
      s ≫ R.map (underComplex Y).g = 𝟙 _ :=
    exists_section (shortExact_map_rightAdjoint adj hS) hY
  have hQ : Injective (R.obj (underComplex Y).X₃) :=
    injective_of_section s _ hs (adj.map_injective _ inferInstance)
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hz := Ext.subsingleton_of_injective.{w} (L.obj X) (Injective.under Y) n
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ (L.obj X) hS x (Subsingleton.elim _ _) rfl
  cases n with
  | zero =>
    obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    refine comp_extClass_eq_zero hS ((adj.homEquiv X _).symm (adj.homEquiv X _ φ ≫ s)) φ ?_
    rw [← Adjunction.homEquiv_naturality_right_symm, Category.assoc, hs, Category.comp_id,
      Equiv.symm_apply_apply]
  | succ n =>
    have := subsingleton_of_injective_right adj X n _ hQ
    rw [Subsingleton.elim y 0, Ext.zero_comp]

end Adjunction

section Functor

variable {J : Type u} [Category.{v} J]

/-- A functor with values in abelian groups acts on elements by a composite as by its factors. -/
theorem map_comp_apply (F : J ⥤ AddCommGrpCat.{w}) {a b c : J} (f : a ⟶ b) (g : b ⟶ c)
    (x : F.obj a) : (F.map (f ≫ g)).hom x = (F.map g).hom ((F.map f).hom x) := by
  rw [F.map_comp]
  rfl

/-- The naturality of a transformation of functors with values in abelian groups, on elements. -/
theorem app_map_apply {F F' : J ⥤ AddCommGrpCat.{w}} (φ : F ⟶ F') {a b : J} (f : a ⟶ b)
    (x : F.obj a) : (φ.app b).hom ((F.map f).hom x) = (F'.map f).hom ((φ.app a).hom x) :=
  congrArg (fun t => t.hom x) (φ.naturality f)

/-- A sequence of functors with values in abelian groups is short exact if it is so on
elements. -/
theorem shortExact_of_app (S : ShortComplex (J ⥤ AddCommGrpCat.{w}))
    (h₁ : ∀ j, Function.Injective (S.f.app j))
    (h₂ : ∀ (j : J) (x : S.X₂.obj j), S.g.app j x = 0 → ∃ y, S.f.app j y = x)
    (h₃ : ∀ j, Function.Surjective (S.g.app j)) : S.ShortExact := by
  have h₁' : ∀ j, Mono (S.f.app j) := fun j => (AddCommGrpCat.mono_iff_injective _).2 (h₁ j)
  have h₃' : ∀ j, Epi (S.g.app j) := fun j => (AddCommGrpCat.epi_iff_surjective _).2 (h₃ j)
  refine { exact := ?_, mono_f := NatTrans.mono_of_mono_app _, epi_g := NatTrans.epi_of_epi_app _ }
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  have : ∀ j, Epi ((kernel.lift S.g S.f S.zero).app j) := fun j => by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro x
    have hm : Function.Injective ((kernel.ι S.g).app j) :=
      (AddCommGrpCat.mono_iff_injective _).1 inferInstance
    obtain ⟨y, hy⟩ := h₂ j ((kernel.ι S.g).app j x) (by
      have := congrArg (fun t => t.app j x) (kernel.condition S.g)
      exact this)
    refine ⟨y, hm ?_⟩
    have := congrArg (fun t => t.app j y) (kernel.lift_ι S.g S.f S.zero)
    exact this.trans hy
  exact NatTrans.epi_of_epi_app _

/-- The subfunctor of a functor with values in abelian groups given by a family of subgroups that
is stable under the maps of the functor. -/
def subFunctor (F : J ⥤ AddCommGrpCat.{w}) (K : ∀ j, AddSubgroup (F.obj j))
    (hK : ∀ {j k : J} (f : j ⟶ k) (x : F.obj j), x ∈ K j → (F.map f).hom x ∈ K k) :
    J ⥤ AddCommGrpCat.{w} where
  obj j := AddCommGrpCat.of (K j)
  map f := AddCommGrpCat.ofHom
    { toFun := fun x => ⟨(F.map f).hom x.1, hK f x.1 x.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  map_id j := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
    Subtype.ext (congrArg (fun t => t.hom x.1) (F.map_id j))
  map_comp f g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
    Subtype.ext (congrArg (fun t => t.hom x.1) (F.map_comp f g))

variable {F : J ⥤ AddCommGrpCat.{w}} {K : ∀ j, AddSubgroup (F.obj j)}
  {hK : ∀ {j k : J} (f : j ⟶ k) (x : F.obj j), x ∈ K j → (F.map f).hom x ∈ K k}

/-- The inclusion of a subfunctor. -/
def subFunctor.ι : subFunctor F K hK ⟶ F where
  app j := AddCommGrpCat.ofHom (K j).subtype
  naturality _ _ _ := rfl

/-- The factorisation through a subfunctor of a transformation with values in it. -/
def subFunctor.lift {G : J ⥤ AddCommGrpCat.{w}} (θ : G ⟶ F)
    (h : ∀ (j : J) (x : G.obj j), (θ.app j).hom x ∈ K j) : G ⟶ subFunctor F K hK where
  app j := AddCommGrpCat.ofHom ((θ.app j).hom.codRestrict (K j) (h j))
  naturality _ _ f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
    Subtype.ext (congrArg (fun t => t.hom x) (θ.naturality f))

theorem map_mem_ker {F' : J ⥤ AddCommGrpCat.{w}} (θ : F ⟶ F') {j k : J} (f : j ⟶ k)
    (x : F.obj j) (hx : x ∈ (θ.app j).hom.ker) : (F.map f).hom x ∈ (θ.app k).hom.ker := by
  rw [AddMonoidHom.mem_ker] at hx ⊢
  rw [app_map_apply, hx, map_zero]

/-- The kernel of a transformation of functors with values in abelian groups, made of elements. -/
def kerFunctor {F' : J ⥤ AddCommGrpCat.{w}} (θ : F ⟶ F') : J ⥤ AddCommGrpCat.{w} :=
  subFunctor F (fun j => (θ.app j).hom.ker) (map_mem_ker θ)

/-- The inclusion of the kernel. -/
def kerFunctor.ι {F' : J ⥤ AddCommGrpCat.{w}} (θ : F ⟶ F') : kerFunctor θ ⟶ F where
  app j := AddCommGrpCat.ofHom (θ.app j).hom.ker.subtype
  naturality _ _ _ := rfl

/-- The kernel, the source and the target of a surjective transformation form a short exact
sequence. -/
theorem shortExact_ker {F' : J ⥤ AddCommGrpCat.{w}} {ψ : F ⟶ F'}
    (h : ∀ j, Function.Surjective (ψ.app j).hom) :
    (ShortComplex.mk (kerFunctor.ι ψ) ψ (NatTrans.ext (funext fun _ =>
      AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x => x.2))).ShortExact :=
  shortExact_of_app _ (fun _ => Subtype.val_injective) (fun _ x hx => ⟨⟨x, hx⟩, rfl⟩) h

/-- Two composable transformations of functors with values in abelian groups are exact on
elements. -/
def IsExactAt {F₁ F₂ F₃ : J ⥤ AddCommGrpCat.{w}} (φ : F₁ ⟶ F₂) (ψ : F₂ ⟶ F₃) : Prop :=
  ∀ (j : J) (x : F₂.obj j), (ψ.app j).hom x = 0 ↔ ∃ y, (φ.app j).hom y = x

theorem isExactAt_ι {F' : J ⥤ AddCommGrpCat.{w}} (θ : F ⟶ F') :
    IsExactAt (kerFunctor.ι θ) θ := fun _ x =>
  ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩

variable [HasExt.{w'} (J ⥤ AddCommGrpCat.{w})] {F₀ F₁ F₂ F₃ : J ⥤ AddCommGrpCat.{w}}

/-- Let `F₀ ⟶ F₁ ⟶ F₂ ⟶ F₃` be exact, the first map injective.  The extension group of the kernel of
`F₂ ⟶ F₃` in degree `n + 1` is zero if that of `F₁` in degree `n + 1` and that of `F₀` in degree `n`
are. -/
theorem subsingleton_kerFunctor {κ : F₀ ⟶ F₁} {φ : F₁ ⟶ F₂} {ψ : F₂ ⟶ F₃}
    (hκ : ∀ j, Function.Injective (κ.app j).hom) (h₁ : IsExactAt κ φ) (h₂ : IsExactAt φ ψ)
    (Y : J ⥤ AddCommGrpCat.{w}) (n : ℕ) (hF₀ : Subsingleton (Ext.{w'} F₀ Y n))
    (hF₁ : Subsingleton (Ext.{w'} F₁ Y (n + 1))) :
    Subsingleton (Ext.{w'} (kerFunctor ψ) Y (n + 1)) := by
  let S : ShortComplex (J ⥤ AddCommGrpCat.{w}) :=
    ShortComplex.mk κ (subFunctor.lift (hK := map_mem_ker ψ) φ fun j x => (h₂ j _).2 ⟨x, rfl⟩)
      (NatTrans.ext (funext fun j => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
        Subtype.ext ((h₁ j _).2 ⟨x, rfl⟩)))
  have hS : S.ShortExact := shortExact_of_app S hκ
    (fun j x hx => (h₁ j x).1 (congrArg Subtype.val hx))
    fun j x => ((h₂ j x.1).1 x.2).imp fun y hy => Subtype.ext hy
  exact subsingleton_right hS Y n hF₀ hF₁

/-- The extension group of a functor is zero if those of the kernel and of the target of a
surjective transformation are. -/
theorem subsingleton_of_ker {ψ : F₂ ⟶ F₃} (h : ∀ j, Function.Surjective (ψ.app j).hom)
    (Y : J ⥤ AddCommGrpCat.{w}) (n : ℕ) (h₁ : Subsingleton (Ext.{w'} (kerFunctor ψ) Y n))
    (h₂ : Subsingleton (Ext.{w'} F₃ Y n)) : Subsingleton (Ext.{w'} F₂ Y n) :=
  subsingleton_middle (shortExact_ker h) Y n h₁ h₂

/-- The extension groups of isomorphic functors vanish together. -/
theorem subsingleton_of_bijective {φ : F₁ ⟶ F₂} (h : ∀ j, Function.Bijective (φ.app j).hom)
    (Y : J ⥤ AddCommGrpCat.{w}) (n : ℕ) (h₁ : Subsingleton (Ext.{w'} F₁ Y n)) :
    Subsingleton (Ext.{w'} F₂ Y n) := by
  have : ∀ j, IsIso (φ.app j) := fun j => (ConcreteCategory.isIso_iff_bijective _).2 (h j)
  have : IsIso φ := NatIso.isIso_of_isIso_app φ
  refine subsingleton_of_forall_eq 0 fun x => ?_
  rw [← Ext.mk₀_id_comp x, ← IsIso.inv_hom_id φ, ← Ext.mk₀_comp_mk₀_assoc,
    Subsingleton.elim ((Ext.mk₀ φ).comp x (zero_add n)) 0, Ext.comp_zero]

/-- The extension group of the target of a surjective transformation in degree `n + 1` is zero if
that of the source in degree `n + 1` and that of the kernel in degree `n` are. -/
theorem subsingleton_of_surjective {ψ : F₂ ⟶ F₃} (h : ∀ j, Function.Surjective (ψ.app j).hom)
    (Y : J ⥤ AddCommGrpCat.{w}) (n : ℕ) (h₁ : Subsingleton (Ext.{w'} (kerFunctor ψ) Y n))
    (h₂ : Subsingleton (Ext.{w'} F₂ Y (n + 1))) : Subsingleton (Ext.{w'} F₃ Y (n + 1)) :=
  subsingleton_right (shortExact_ker h) Y n h₁ h₂

end Functor

/-- The functors from a small category to abelian groups form a Grothendieck abelian category. -/
theorem isGrothendieckAbelian_functor (J : Type u) [SmallCategory.{u} J] :
    IsGrothendieckAbelian.{u} (J ⥤ AddCommGrpCat.{u}) :=
  have : IsGrothendieckAbelian.{u} (Jᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u}) :=
    { ab5OfSize := { ofShape := fun _ _ _ => inferInstance } }
  IsGrothendieckAbelian.of_equivalence (opOpEquivalence J).congrLeft

end HigherCat.GammaExt
