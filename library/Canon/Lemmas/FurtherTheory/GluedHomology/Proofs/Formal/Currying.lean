/-
Currying into an infinity-category of symmetric monoidal functors with a property.
-/
import Canon.HomologyTheories.Proofs.Currying.Invertible
import Canon.HomologyTheories.Proofs.Currying.Basic
import Canon.Lemmas.InfinityCat.TruthValues

/-!
# Currying into symmetric monoidal functors with a property

Let `π : X ⟶ N(Fin_*)` and `q : V ⟶ N(Fin_*)` be symmetric monoidal infinity-categories and `E` a
property of the maps from `X` to `V`.  A functor from `C` to the infinity-category of the symmetric
monoidal functors with the property is a map of two variables out of `X ⊗ C` whose restriction at
every vertex of `C` has the property.  For homology theories, where `X` consists of manifolds and
`E` is excision, `Canon.HomologyTheories.Proofs.Currying` treats the manifolds with a finite good
cover; here `X` and `E` are arbitrary, as needed for other classes of manifolds.

## Main definitions and results

* `functorsWith π q E`: the infinity-category of symmetric monoidal functors with the property.
* `evalWith π q E`: the evaluation, a map of two variables.
* `exists_toFunctorsWith`: a map of two variables whose restrictions have the property is that of
  a functor.
* `areNaturallyEquivalent_of_evalWith`: equivalences of maps of two variables give equivalences of
  functors.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open HomologyTheories

noncomputable section

namespace FurtherTheory.GluedHomology

variable {X V C : SSet.{u}} (π : X ⟶ NFin.{u}) (q : V ⟶ NFin.{u}) (E : (X ⟶ V) → Prop)

/-- The symmetric monoidal functors from `X` to `V` with the property `E`, as a full simplicial
subset of all symmetric monoidal functors. -/
abbrev functorsWith : SSet.{u} :=
  (fullSubcomplex (FunTensor π q : SSet.{u}) {F | E ((homVertexEquiv X V).symm F.1)} : SSet.{u})

/-- The evaluation of the functors with the property: the map of two variables that sends a
vertex and a functor to the value of the functor at the vertex. -/
def evalWith : X ⊗ functorsWith π q E ⟶ V :=
  MonoidalClosed.uncurry ((fullSubcomplex _ _).ι ≫ (FunTensor π q).ι)

/-- The functor that a vertex stands for. -/
abbrev functorsWith.toHom (F : (functorsWith π q E) _⦋0⦌) : X ⟶ V :=
  (homVertexEquiv X V).symm F.1.1

theorem functorsWith.prop (F : (functorsWith π q E) _⦋0⦌) : E (functorsWith.toHom π q E F) :=
  (vertex_mem_fullSubcomplex_iff _).1 F.2

/-- The restriction of the evaluation at a functor is that functor. -/
theorem lift_const_evalWith (F : (functorsWith π q E) _⦋0⦌) :
    lift (𝟙 _) (SSet.const F) ≫ evalWith π q E = functorsWith.toHom π q E F :=
  (homVertexEquiv_symm_app_eq_lift_comp_uncurry
    ((fullSubcomplex _ _).ι ≫ (FunTensor π q).ι) F).symm

/-- The evaluation lies over pointed finite sets. -/
theorem evalWith_comp : evalWith π q E ≫ q = fst _ _ ≫ π := by
  refine (congrArg (· ≫ q) (MonoidalClosed.uncurry_natural_left _ _)).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (uncurry_funTensor_ι_comp _ q))).trans ?_
  exact whiskerLeft_fst_assoc _ _ _

variable {π q E}

/-- A map of two variables over pointed finite sets whose restrictions are symmetric monoidal and
have the property is that of a functor to the functors with the property. -/
theorem exists_toFunctorsWith (G : X ⊗ C ⟶ V) (hG : G ≫ q = fst _ _ ≫ π)
    (hs : ∀ c : C _⦋0⦌, IsSymMonFunctor π q (lift (𝟙 _) (SSet.const c) ≫ G))
    (hE : ∀ c : C _⦋0⦌, E (lift (𝟙 _) (SSet.const c) ≫ G)) :
    ∃ φ : C ⟶ functorsWith π q E, (X ◁ φ) ≫ evalWith π q E = G := by
  have hv : ∀ c : C _⦋0⦌, (homVertexEquiv _ V).symm ((MonoidalClosed.curry G).app _ c) =
      lift (𝟙 _) (SSet.const c) ≫ G := fun c => by
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
  have h₁ : Subcomplex.range (MonoidalClosed.curry G) ≤ FunTensor π q :=
    le_inf (range_curry_le_fibre q _ G hG) (range_le_fullSubcomplex _ fun c =>
      (congrArg (IsSymMonFunctor π q) (hv c)).mpr (hs c))
  have h₂ : Subcomplex.range (Subcomplex.lift (MonoidalClosed.curry G) h₁) ≤
      fullSubcomplex (FunTensor π q : SSet.{u}) {F | E ((homVertexEquiv X V).symm F.1)} :=
    range_le_fullSubcomplex _ fun c => (congrArg E (hv c)).mpr (hE c)
  refine ⟨Subcomplex.lift _ h₂, (MonoidalClosed.uncurry_natural_left _ _).symm.trans ?_⟩
  refine (congrArg MonoidalClosed.uncurry ?_).trans (MonoidalClosed.uncurry_curry G)
  exact (Category.assoc _ _ _).symm

/-- A functor into the functors with the property is determined by its map of two variables. -/
theorem eq_of_whiskerLeft_evalWith {φ ψ : C ⟶ functorsWith π q E}
    (h : (X ◁ φ) ≫ evalWith π q E = (X ◁ ψ) ≫ evalWith π q E) : φ = ψ :=
  (cancel_mono ((fullSubcomplex _ _).ι ≫ (FunTensor π q).ι)).1
    (MonoidalClosed.uncurry_injective ((MonoidalClosed.uncurry_natural_left _ _).trans
      (h.trans (MonoidalClosed.uncurry_natural_left _ _).symm)))

/-- The restriction at a vertex of the map of two variables of a functor is the value of the
functor there. -/
theorem lift_const_whiskerLeft_evalWith (φ : C ⟶ functorsWith π q E) (c : C _⦋0⦌) :
    lift (𝟙 _) (SSet.const c) ≫ (X ◁ φ) ≫ evalWith π q E =
      functorsWith.toHom π q E (φ.app _ c) := by
  rw [lift_whiskerLeft_assoc, const_comp, lift_const_evalWith]

/-- A transformation between families of functors with the property is invertible as soon as its
values are. -/
theorem isInvertibleTransformation_functorsWith [InnerFibration q] [Quasicategory V]
    (T : C ⊗ Δ[1] ⟶ functorsWith π q E)
    (h : IsInvertibleTransformation ((α_ _ C Δ[1]).hom ≫ MonoidalClosed.uncurry
      (T ≫ (fullSubcomplex _ _).ι ≫ (FunTensor π q).ι))) :
    IsInvertibleTransformation T :=
  isInvertibleTransformation_fullSubcomplex _ T (isInvertibleTransformation_funTensor _ h)

/-- Functors into the functors with the property whose maps of two variables are equivalent over
pointed finite sets are naturally equivalent. -/
theorem areNaturallyEquivalent_of_evalWith [hq : IsSymmetricMonoidal q]
    {φ ψ : C ⟶ functorsWith π q E}
    (h : AreNaturallyEquivalentOver q ((X ◁ φ) ≫ evalWith π q E) ((X ◁ ψ) ≫ evalWith π q E)) :
    AreNaturallyEquivalent φ ψ := by
  obtain ⟨H, h₀, h₁, hqH, hH⟩ := h.exists_invertibleTransformation
  have hbase : ∀ χ : C ⟶ functorsWith π q E,
      ((X ◁ χ) ≫ evalWith π q E) ≫ q = fst _ _ ≫ π := fun χ => by
    rw [Category.assoc, evalWith_comp, whiskerLeft_fst_assoc]
  have hA : ∀ (j : C ⟶ C ⊗ Δ[1]) (χ : C ⟶ functorsWith π q E),
      (X ◁ j) ≫ (α_ X C Δ[1]).inv ≫ H = (X ◁ χ) ≫ evalWith π q E → ∀ c,
        lift (𝟙 _) (SSet.const (j.app _ c)) ≫ (α_ X C Δ[1]).inv ≫ H =
          functorsWith.toHom π q E (χ.app _ c) := by
    intro j χ hj c
    rw [← lift_const_whiskerLeft_evalWith χ c, ← hj, lift_whiskerLeft_assoc, const_comp]
  have e₀ : (X ◁ ι₀) ≫ (α_ X C Δ[1]).inv = ι₀ := by
    ext m x <;> rfl
  have e₁ : (X ◁ ι₁) ≫ (α_ X C Δ[1]).inv = ι₁ := by
    ext m x <;> rfl
  have g₀ : (X ◁ ι₀) ≫ (α_ X C Δ[1]).inv ≫ H = (X ◁ φ) ≫ evalWith π q E := by
    rw [reassoc_of% e₀, h₀]
  have g₁ : (X ◁ ι₁) ≫ (α_ X C Δ[1]).inv ≫ H = (X ◁ ψ) ≫ evalWith π q E := by
    rw [reassoc_of% e₁, h₁]
  have hv : ∀ z : (C ⊗ Δ[1]) _⦋0⦌, ∃ F : (functorsWith π q E) _⦋0⦌,
      lift (𝟙 _) (SSet.const z) ≫ (α_ X C Δ[1]).inv ≫ H = functorsWith.toHom π q E F := fun z => by
    obtain hz | hz := cylinder_vertex_cases z
    · exact ⟨φ.app _ z.1, (congrArg (fun w => lift (𝟙 X) (SSet.const w) ≫ (α_ X C Δ[1]).inv ≫ H)
        hz).trans (hA _ φ g₀ z.1)⟩
    · exact ⟨ψ.app _ z.1, (congrArg (fun w => lift (𝟙 X) (SSet.const w) ≫ (α_ X C Δ[1]).inv ≫ H)
        hz).trans (hA _ ψ g₁ z.1)⟩
  obtain ⟨T, hT⟩ := exists_toFunctorsWith (E := E) ((α_ X C Δ[1]).inv ≫ H)
    (by rw [Category.assoc, hqH, hbase]; ext m x; rfl)
    (fun z => by
      obtain ⟨F, hF⟩ := hv z
      rw [hF]
      exact (vertex_mem_fullSubcomplex_iff _).1 F.1.2.2)
    (fun z => by
      obtain ⟨F, hF⟩ := hv z
      rw [hF]
      exact functorsWith.prop π q E F)
  refine ⟨T, eq_of_whiskerLeft_evalWith ?_, eq_of_whiskerLeft_evalWith ?_, ?_⟩
  · rw [whiskerLeft_comp, Category.assoc, hT, g₀]
  · rw [whiskerLeft_comp, Category.assoc, hT, g₁]
  have : Quasicategory (NFin.{u}) := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  refine isInvertibleTransformation_functorsWith T ?_
  have e : (α_ X C Δ[1]).hom ≫ MonoidalClosed.uncurry (T ≫ (fullSubcomplex _ _).ι ≫
      (FunTensor π q).ι) = H := by
    rw [← Iso.eq_inv_comp]
    exact (MonoidalClosed.uncurry_natural_left _ _).trans hT
  exact e.symm ▸ hH

end FurtherTheory.GluedHomology

end
