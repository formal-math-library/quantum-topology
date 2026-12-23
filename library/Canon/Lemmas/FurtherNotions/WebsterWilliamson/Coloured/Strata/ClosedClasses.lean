import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedPullback
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebCohomology

/-!
# Cohomology classes on closed substacks

The restriction of a twist of the constant sheaf to the complement of an open part has cohomology
classes, with inverse images for smooth maps that respect the complements.

## Main definitions

* `StatementNotions.EtaleCohomology.extPush R e r n`: an exact functor on extensions, with a map from
  the image of the second object.
* `WebsterWilliamson.QuotientStack.ClosedClass F ℓ U b n`: the classes on the complement of `U`.
* `WebsterWilliamson.QuotientStack.closedPull F ℓ hφ h b n`: the inverse image of these classes.
* `WebsterWilliamson.QuotientStack.restrictPull F ℓ hφ U b n`: the restriction of the inverse images
  of cohomology classes.

## Main results

* `WebsterWilliamson.QuotientStack.closedPull_closedPull`,
  `WebsterWilliamson.QuotientStack.closedPull_restrictPull`,
  `WebsterWilliamson.QuotientStack.restrictPull_extMap`: composites.
* `WebsterWilliamson.QuotientStack.closedPull_eq_restrictPull`: equalities on smaller closed parts.
-/

universe w w' w'' v v' v'' u u' u''

open CategoryTheory Abelian Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace StatementNotions.EtaleCohomology

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {B : Type u'} [Category.{v'} B]
  [Abelian B] [HasExt.{w'} B] {C : Type u''} [Category.{v''} C] [Abelian C] [HasExt.{w''} C]
  (R : Type*) [CommRing R] [Linear R A] [Linear R B] [Linear R C] {X Y Z : A} {X' Y' Z' : B}
  {X'' Z'' : C} {V : A ⥤ B} [V.Additive] [V.Linear R] [PreservesFiniteLimits V]
  [PreservesFiniteColimits V] (e : V.obj X ≅ X') {f : V.obj Y ≅ Y'} (r : V.obj Z ⟶ Z') {n : ℕ}

/-- The action of an exact functor on extensions, with a map from the image of the second object. -/
def extPush (n : ℕ) : Ext X Z n →ₗ[R] Ext X' Z' n :=
  (Ext.mk₀ r).postcompOfLinear R X' (add_zero n) ∘ₗ extMap R V e (.refl _) n

theorem extPush_apply (x : Ext X Z n) : extPush R e r n x =
    (Ext.mk₀ e.inv).comp ((x.mapExactFunctor V).comp (Ext.mk₀ r) (add_zero n)) (zero_add n) := by
  change (extMap R V e (.refl _) n x).comp (Ext.mk₀ r) (add_zero n) = _
  simp [extMap_apply, Ext.comp_assoc_of_third_deg_zero]

theorem bijective_extPush_iff : Function.Bijective (extPush R e r n) ↔ Function.Bijective
    fun x : Ext X Z n ↦ (x.mapExactFunctor V).comp (Ext.mk₀ r) (add_zero n) :=
  (congrArg Function.Bijective (funext (extPush_apply R e r))).to_iff.trans
    (Function.Bijective.of_comp_iff' (f := fun y : Ext (V.obj X) Z' n ↦
      (Ext.mk₀ e.inv).comp y (zero_add n)) (Function.bijective_iff_has_inverse.2
        ⟨fun y ↦ (Ext.mk₀ e.hom).comp y (zero_add n), fun y ↦ by simp, fun y ↦ by simp⟩) _)

variable {r}

theorem extPush_comp_mk₀ {s : Y ⟶ Z} {s' : Y' ⟶ Z'} (h : V.map s ≫ r = f.hom ≫ s')
    (x : Ext X Y n) : extPush R e r n (x.comp (Ext.mk₀ s) (add_zero n)) =
      (extMap R V e f n x).comp (Ext.mk₀ s') (add_zero n) := by
  simp [extPush_apply, extMap_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, h]

variable {W : B ⥤ C} [W.Additive] [W.Linear R] [PreservesFiniteLimits W]
  [PreservesFiniteColimits W] {e' : W.obj X' ≅ X''} {r' : W.obj Z' ⟶ Z''} {G : A ⥤ C} [G.Additive]
  [G.Linear R] [PreservesFiniteLimits G] [PreservesFiniteColimits G] {e'' : G.obj X ≅ X''}
  {r'' : G.obj Z ⟶ Z''}

theorem extPush_extPush [EnoughInjectives A] (α : V ⋙ W ⟶ G)
    (he : W.map e.hom ≫ e'.hom = α.app X ≫ e''.hom) (hr : W.map r ≫ r' = α.app Z ≫ r'')
    (x : Ext X Z n) : extPush R e' r' n (extPush R e r n x) = extPush R e'' r'' n x := by
  have := comp_preservesFiniteLimits V W
  have := comp_preservesFiniteColimits V W
  have he' : e'.inv ≫ W.map e.inv ≫ α.app X = e''.inv := by
    rw [← cancel_mono e''.hom, Category.assoc, Category.assoc, ← he, ← W.map_comp_assoc]
    simp
  have h := mapExactFunctor_comp_mk₀_app α x
  rw [mapExactFunctor_functor_comp] at h
  simp only [extPush_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← he', hr]
  rw [← Ext.mk₀_comp_mk₀ (α.app Z), ← Ext.comp_assoc_of_third_deg_zero (Ext.mapExactFunctor W _), h]
  simp [Ext.comp_assoc_of_third_deg_zero]

end StatementNotions.EtaleCohomology

namespace WebsterWilliamson.QuotientStack

open Charts StatementNotions.EtaleCohomology

variable {k : Type} [Field k] [Fintype k] {S T R : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

section Sheaf

variable (F ℓ) (U : OpenPart S) (b : ℤ)

/-- A twist of the constant sheaf on the complement of an open part. -/
abbrev closedTwist : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]) :=
  closedPartObj (openSubstack_of_hom F U) (constantSheaf F ℓ ∅ b)

/-- The restriction of a twist of the constant sheaf. -/
abbrev toClosedTwist : constantSheaf F ℓ ∅ b ⟶ closedTwist F ℓ U b :=
  toClosedPart (openSubstack_of_hom F U) (constantSheaf F ℓ ∅ b)

variable {U} in
/-- The restriction to a smaller closed part. -/
theorem exists_toClosedTwist_comp {U₁ : OpenPart S}
    (hU : ∀ (A : Type) [CommRing A] [Algebra k A], U.1 A ≤ U₁.1 A) :
    ∃ r : closedTwist F ℓ U b ⟶ closedTwist F ℓ U₁ b,
      toClosedTwist F ℓ U b ≫ r = toClosedTwist F ℓ U₁ b := by
  obtain ⟨r, hr⟩ := (isOpenQuotient_toClosedPart (openSubstack_of_hom F U)
    (constantSheaf F ℓ ∅ b)).exists_comp_eq (isOpenQuotient_toClosedPart
      (openSubstack_of_hom F U₁) (constantSheaf F ℓ ∅ b)) (fun p hp ↦ hU p.ring hp) (𝟙 _)
  exact ⟨r, hr.trans (Category.id_comp _)⟩

end Sheaf

/-- A map respects the complements of two open parts. -/
def Map.RespectsClosed (φ : Map S T) (U : OpenPart S) (V : OpenPart T) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), φ.onPoints x ∈ V.1 A → x ∈ U.1 A

section Respects

omit [Fintype k]

open FurtherNotions.WebsterWilliamson (openPreimage)

/-- A map respects the complements of an open part and of its inverse image. -/
theorem respectsClosed_openPreimage (φ : Map S T) (V : OpenPart T) :
    φ.RespectsClosed (openPreimage φ V) V :=
  fun _ _ _ _ h ↦ h

/-- Composites respect the complements of open parts. -/
theorem Map.RespectsClosed.comp {φ : Map S T} {θ : Map R S} {ψ : Map R T} {U : OpenPart S}
    {V : OpenPart T} {U' : OpenPart R} (h : φ.RespectsClosed U V) (h' : θ.RespectsClosed U' U)
    (e : φ.comp θ = ψ) : ψ.RespectsClosed U' V := by
  subst e
  exact fun A _ _ x hx ↦ h' A x (h A _ hx)

end Respects

variable {φ : Map S T} {hφ : φ.IsSmooth} {θ : Map R S} {hθ : θ.IsSmooth} {U : OpenPart S}
  {V : OpenPart T} {U' : OpenPart R} {b : ℤ} {n : ℕ}

section Maps

variable (hφ) (h : φ.RespectsClosed U V)

variable (F ℓ b) in
include h in
theorem exists_closedMap : ∃ r : (inverseImage hφ ℤ_[ℓ]).obj (closedTwist F ℓ V b) ⟶
    closedTwist F ℓ U b, (inverseImage hφ ℤ_[ℓ]).map (toClosedTwist F ℓ V b) ≫ r =
      (constantIso F hφ ℓ b).hom ≫ toClosedTwist F ℓ U b :=
  ((isOpenQuotient_toClosedPart (openSubstack_of_hom F V) _).inverseImage hφ).exists_comp_eq
    (isOpenQuotient_toClosedPart (openSubstack_of_hom F U) _) (fun p ↦ h p.ring p.point) _

variable (F ℓ b) in
/-- The inverse image of a twist of the constant sheaf on a closed part. -/
def closedMap : (inverseImage hφ ℤ_[ℓ]).obj (closedTwist F ℓ V b) ⟶ closedTwist F ℓ U b :=
  (exists_closedMap F ℓ hφ b h).choose

theorem map_toClosedTwist : (inverseImage hφ ℤ_[ℓ]).map (toClosedTwist F ℓ V b) ≫
    closedMap F ℓ hφ b h = (constantIso F hφ ℓ b).hom ≫ toClosedTwist F ℓ U b :=
  (exists_closedMap F ℓ hφ b h).choose_spec

end Maps

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

variable (F ℓ) in
/-- The cohomology of a twist of the constant sheaf on the complement of an open part. -/
abbrev ClosedClass (U : OpenPart S) (b : ℤ) (n : ℕ) : Type w :=
  Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
    (closedTwist F ℓ U b) n

variable (F ℓ) in
/-- The inverse image of the cohomology of a closed part. -/
def closedPull (hφ : φ.IsSmooth) (h : φ.RespectsClosed U V) (b : ℤ) (n : ℕ) :
    ClosedClass F ℓ V b n →ₗ[ℤ_[ℓ]] ClosedClass F ℓ U b n :=
  extPush ℤ_[ℓ] (regularIso F hφ ℓ) (closedMap F ℓ hφ b h) n

variable (F ℓ) in
/-- The restriction of the inverse image of the cohomology to a closed part. -/
def restrictPull (hφ : φ.IsSmooth) (U : OpenPart S) (b : ℤ) (n : ℕ) :
    Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf T F ℓ)
      (constantSheaf F ℓ ∅ b) n →ₗ[ℤ_[ℓ]] ClosedClass F ℓ U b n :=
  extPush ℤ_[ℓ] (regularIso F hφ ℓ) ((constantIso F hφ ℓ b).hom ≫ toClosedTwist F ℓ U b) n

variable {h : φ.RespectsClosed U V} {h' : θ.RespectsClosed U' U}

theorem closedPull_closedPull (hψ : (φ.comp θ).IsSmooth) (h'' : (φ.comp θ).RespectsClosed U' V)
    (x : ClosedClass F ℓ V b n) : closedPull F ℓ hθ h' b n (closedPull F ℓ hφ h b n x) =
      closedPull F ℓ hψ h'' b n x := by
  refine extPush_extPush ℤ_[ℓ] _ (inverseImageComp F ℓ hθ hφ) (map_regularIso hθ hφ) ?_ x
  have := (inverseImage (F := F) hφ ℤ_[ℓ]).map_epi (toClosedTwist F ℓ V b)
  have := (inverseImage (F := F) hθ ℤ_[ℓ]).map_epi
    ((inverseImage hφ ℤ_[ℓ]).map (toClosedTwist F ℓ V b))
  have h₁ := (inverseImageComp F ℓ hθ hφ).naturality (toClosedTwist F ℓ V b)
  rw [← cancel_epi ((inverseImage hθ ℤ_[ℓ]).map ((inverseImage hφ ℤ_[ℓ]).map
    (toClosedTwist F ℓ V b))), ← Functor.map_comp_assoc, map_toClosedTwist, Functor.map_comp,
    Category.assoc, map_toClosedTwist]
  refine Eq.trans ?_ (congrArg (· ≫ closedMap F ℓ hψ b h'') h₁).symm
  rw [Category.assoc, map_toClosedTwist, ← Category.assoc, map_constantIso, Category.assoc]

theorem closedPull_restrictPull (hψ : (φ.comp θ).IsSmooth)
    (y : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf T F ℓ)
      (constantSheaf F ℓ ∅ b) n) : closedPull F ℓ hθ h' b n (restrictPull F ℓ hφ U b n y) =
        restrictPull F ℓ hψ U' b n y := by
  refine extPush_extPush ℤ_[ℓ] _ (inverseImageComp F ℓ hθ hφ) (map_regularIso hθ hφ) ?_ y
  rw [Functor.map_comp, Category.assoc, map_toClosedTwist, ← Category.assoc, map_constantIso,
    Category.assoc]

/-- The restriction of the inverse image of a class is a product. -/
theorem restrictPull_eq (y : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))
      (regularSheaf T F ℓ) (constantSheaf F ℓ ∅ b) n) : restrictPull F ℓ hφ U b n y =
        (extMap ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (regularIso F hφ ℓ) (constantIso F hφ ℓ b) n y).comp
          (Ext.mk₀ (toClosedTwist F ℓ U b)) (add_zero n) := by
  simp [restrictPull, extPush_apply, extMap_apply, Ext.comp_assoc_of_third_deg_zero]

theorem restrictPull_extMap (hψ : (φ.comp θ).IsSmooth)
    (y : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf T F ℓ)
      (constantSheaf F ℓ ∅ b) n) : restrictPull F ℓ hθ U' b n (extMap ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ])
        (regularIso F hφ ℓ) (constantIso F hφ ℓ b) n y) = restrictPull F ℓ hψ U' b n y := by
  rw [restrictPull_eq, restrictPull_eq]
  exact congrArg (Ext.comp · _ _) (extMap_extMap ℤ_[ℓ] _ (inverseImageComp F ℓ hθ hφ)
    (map_regularIso hθ hφ) (map_constantIso hθ hφ b) y)

/-- Inverse images for composites are bijective if they are for both maps. -/
theorem bijective_closedPull_comp {π : Map R T} (e : φ.comp θ = π)
    (h₁ : Function.Bijective (closedPull F ℓ hφ h b n))
    (h₂ : Function.Bijective (closedPull F ℓ hθ h' b n)) (hπ : π.IsSmooth)
    (h'' : π.RespectsClosed U' V) : Function.Bijective (closedPull F ℓ hπ h'' b n) := by
  subst e
  exact (congrArg Function.Bijective (funext fun x ↦ (closedPull_closedPull hπ h'' x).symm)).mpr
    (h₂.comp h₁)

/-- Affine bundles do not change whether restrictions of inverse images are bijective. -/
theorem bijective_restrictPull_comp [IsAlgClosed F] {ι : Type} [Finite ι] (hφ : φ.IsAffineBundle ι)
    (h : Function.Bijective (restrictPull F ℓ hθ U' b n)) (hψ : (φ.comp θ).IsSmooth) :
    Function.Bijective (restrictPull F ℓ hψ U' b n) := by
  have h₁ := bijective_mapExtAddHom_constantSheaf hφ (regularSheaf T F ℓ) ∅ b n
  have h₂ : Function.Bijective (extMap ℤ_[ℓ] (inverseImage hφ.isSmooth ℤ_[ℓ])
      (regularIso F hφ.isSmooth ℓ) (constantIso F hφ.isSmooth ℓ b) n) :=
    ⟨(injective_extMap_iff ℤ_[ℓ] _).2 h₁.1, (surjective_extMap_iff ℤ_[ℓ] _).2 h₁.2⟩
  exact (congrArg Function.Bijective (funext fun y ↦ (restrictPull_extMap hψ y).symm)).mpr
    (h.comp h₂)

/-- Classes on a closed part as classes of another quotient stack. -/
def closedEquiv {ψ : Map S R} {hψ : ψ.IsSmooth}
    (h₁ : Function.Bijective (closedPull F ℓ hφ h b n))
    (h₂ : Function.Bijective (restrictPull F ℓ hψ U b n)) : ClosedClass F ℓ V b n ≃ₗ[ℤ_[ℓ]]
      Ext (C := Sheaf (etaleTopology R F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf R F ℓ)
        (constantSheaf F ℓ ∅ b) n :=
  (LinearEquiv.ofBijective _ h₁).trans (LinearEquiv.ofBijective _ h₂).symm

theorem restrictPull_closedEquiv {ψ : Map S R} {hψ : ψ.IsSmooth}
    (h₁ : Function.Bijective (closedPull F ℓ hφ h b n))
    (h₂ : Function.Bijective (restrictPull F ℓ hψ U b n)) (x : ClosedClass F ℓ V b n) :
    restrictPull F ℓ hψ U b n (closedEquiv h₁ h₂ x) = closedPull F ℓ hφ h b n x :=
  (LinearEquiv.ofBijective _ h₂).apply_symm_apply _

variable {U₁ : OpenPart S} {R₁ : QuotientStack k} {ψ : Map S R} {hψ : ψ.IsSmooth} {π : Map S R₁}
  {hπ : π.IsSmooth}

/-- The inverse images of classes on two quotient stacks agree on a closed part, if they agree on a
smaller one with the same cohomology. -/
theorem closedPull_eq_restrictPull (hU : ∀ (A : Type) [CommRing A] [Algebra k A], U.1 A ≤ U₁.1 A)
    (hR : Function.Surjective (restrictPull F ℓ hψ U b n))
    (hR' : Function.Injective (restrictPull F ℓ hψ U₁ b n)) (h : φ.RespectsClosed U V)
    (h' : φ.RespectsClosed U₁ V) {x : ClosedClass F ℓ V b n}
    {y : Ext (C := Sheaf (etaleTopology R₁ F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf R₁ F ℓ)
      (constantSheaf F ℓ ∅ b) n}
    (hxy : closedPull F ℓ hφ h' b n x = restrictPull F ℓ hπ U₁ b n y) :
    closedPull F ℓ hφ h b n x = restrictPull F ℓ hπ U b n y := by
  obtain ⟨r, hr⟩ := exists_toClosedTwist_comp F ℓ b hU
  have h₁ {T : QuotientStack k} {π : Map S T} (hπ : π.IsSmooth)
      (z : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf T F ℓ)
        (constantSheaf F ℓ ∅ b) n) : (restrictPull F ℓ hπ U b n z).comp (Ext.mk₀ r) (add_zero n) =
          restrictPull F ℓ hπ U₁ b n z := by
    rw [restrictPull_eq, restrictPull_eq, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hr]
  have h₂ : (closedPull F ℓ hφ h b n x).comp (Ext.mk₀ r) (add_zero n) =
      closedPull F ℓ hφ h' b n x := by
    have := (inverseImage (F := F) hφ ℤ_[ℓ]).map_epi (toClosedTwist F ℓ V b)
    have h₃ : closedMap F ℓ hφ b h ≫ r = closedMap F ℓ hφ b h' := by
      rw [← cancel_epi ((inverseImage hφ ℤ_[ℓ]).map (toClosedTwist F ℓ V b)),
        ← Category.assoc, map_toClosedTwist, map_toClosedTwist, Category.assoc, hr]
    simp only [closedPull, extPush_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, h₃]
  obtain ⟨z, hz⟩ := hR (closedPull F ℓ hφ h b n x)
  obtain ⟨z', hz'⟩ := hR (restrictPull F ℓ hπ U b n y)
  rw [← hz, ← hz', hR' (a₁ := z) (a₂ := z')]
  rw [← h₁, ← h₁, hz, hz', h₂, h₁, hxy]

/-- Equalities of inverse images of classes have inverse images. -/
theorem closedPull_eq_restrictPull_comp {Q : QuotientStack k} {ψ : Map S Q} {hψ : ψ.IsSmooth}
    {φ' : Map R T} {ψ' : Map R Q} (e : φ.comp θ = φ') (e' : ψ.comp θ = ψ') (hθ : θ.IsSmooth)
    (hφ' : φ'.IsSmooth) (hψ' : ψ'.IsSmooth) (h' : θ.RespectsClosed U' U)
    (h'' : φ'.RespectsClosed U' V) {x : ClosedClass F ℓ V b n}
    {y : Ext (C := Sheaf (etaleTopology Q F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf Q F ℓ)
      (constantSheaf F ℓ ∅ b) n}
    (H : restrictPull F ℓ hψ U b n y = closedPull F ℓ hφ h b n x) :
    closedPull F ℓ hφ' h'' b n x = restrictPull F ℓ hψ' U' b n y := by
  subst e e'
  rw [← closedPull_closedPull (hφ := hφ) (hθ := hθ) (h := h) (h' := h') hφ' h'', ← H,
    closedPull_restrictPull hψ']

end WebsterWilliamson.QuotientStack
