import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClassUnique
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# The degree of a fundamental class is the codimension

If a closed immersion `g : X ⟶ Y` of smooth schemes has a fundamental class in degree `c`, it takes
the part of dimension `n` of `X` into the part of dimension `n + c` of `Y`. Otherwise the functions
on `X` would have a direct summand without extensions after `g_*`, whose own identity is not zero.

## Main results

* `LanglandsStatement.dimensionLocus_le_of_isFundamentalClass`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsSatake

namespace LanglandsStatement

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

/-- An idempotent function `e` acts on the functions through a module that vanishes where `e`
does. -/
theorem exists_fac_idempotentProjection {e : Γ(X.left, ⊤)} (he : IsIdempotentElem e) :
    ∃ (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (π : structureModule X ⟶ M)
      (ι : M ⟶ structureModule X), π ≫ ι = idempotentProjection X he ∧
        ∀ W : X.left.Opens, restrictSections X (le_top : W ≤ ⊤) e = 0 → IsZeroOn M W := by
  obtain ⟨M, ι, π, h, h'⟩ := IsIdempotentComplete.idempotents_split (structureModule X)
    (idempotentProjection X he) (structureEnd_ext X fun U s => by
      change restrictSections X le_top e * (restrictSections X le_top e * s) =
        restrictSections X le_top e * s
      rw [← mul_assoc, ← map_mul, he.eq])
  refine ⟨M, π, ι, h', fun W hW V hV => subsingleton_of_forall_eq
    (0 : M.val.obj (op V)) fun s => ?_⟩
  let t : Γ(X.left, V) := (ι.val.app (op V)).hom s
  have hs : (π.val.app (op V)).hom t = s := congrArg (fun f => (f.val.app (op V)).hom s) h
  have ht : t = restrictSections X le_top e * t :=
    (congrArg (ι.val.app (op V)).hom hs).symm.trans
      (congrArg (fun f => (f.val.app (op V)).hom t) h')
  have he0 : restrictSections X (le_top : V ≤ ⊤) e = 0 :=
    (restrictSections_restrictSections X le_top hV e).symm.trans
      ((congrArg _ hW).trans (map_zero _))
  rw [he0, zero_mul] at ht
  exact hs.symm.trans ((congrArg _ ht).trans (map_zero _))

variable [CharZero k] [Smooth Y.hom] [QuasiCompact Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
  {c : ℕ}

/-- **A fundamental class of degree `c` makes `c` the codimension at every point.** -/
theorem dimensionLocus_le_of_isFundamentalClass
    {γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c}
    (hγ : IsFundamentalClass γ) (n : ℕ) :
    dimensionLocus X n ≤ g.left ⁻¹ᵁ dimensionLocus Y (n + c) := by
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun Z => HasDerivedCategory.standard _
  intro x hx
  obtain ⟨q, hq⟩ := Opens.mem_iSup.1 ((iSup_dimensionLocus Y).ge (Opens.mem_top (g.left x)))
  by_contra hne
  have hqn : n + c ≠ q := fun h => hne (h ▸ hq)
  let e : Γ(X.left, ⊤) := g.left.appTop.hom (dimensionFunction Y q)
  have he : IsIdempotentElem e := (isIdempotentElem_dimensionFunction Y q).map g.left.appTop.hom
  have hres {W : X.left.Opens} {m : ℕ} (h : W ≤ g.left ⁻¹ᵁ dimensionLocus Y m) :
      restrictSections X (le_top : W ≤ ⊤) e = if m = q then 1 else 0 := by
    have h1 : restrictSections X (le_top : W ≤ ⊤) e =
        g.left.appLE (dimensionLocus Y m) W h
          (restrictSections Y le_top (dimensionFunction Y q)) := by
      change (g.left.appTop ≫ X.left.presheaf.map _) (dimensionFunction Y q) =
        (Y.left.presheaf.map _ ≫ g.left.appLE (dimensionLocus Y m) W h) (dimensionFunction Y q)
      rw [Scheme.Hom.map_appLE]
      rfl
    rw [h1, dimensionFunction_restrict Y q le_rfl]
    split_ifs
    · exact map_one _
    · exact map_zero _
  obtain ⟨M, π, ι, hπ, hM⟩ := exists_fac_idempotentProjection he
  have hz : IsZeroOn M (g.left ⁻¹ᵁ dimensionLocus Y (n + c)) :=
    hM _ ((hres le_rfl).trans (if_neg hqn))
  have := subsingleton_ext_pushforward_of_isZeroOn g hz c
  have h0 : sectionsSupportedInι (structureModule X) (dimensionLocus X n) ≫ π = 0 :=
    (Ext.mk₀_bijective _ _).1 (((bijective_parts_of_isFundamentalClass g hγ n M (add_zero c)).1
      (Subsingleton.elim _ _)).trans (Ext.mk₀_zero _ _).symm)
  have h1 : dimensionProjection X n ≫ idempotentProjection X he = 0 := by
    rw [← structureModuleRetraction_sectionsSupportedInι, ← hπ, Category.assoc, reassoc_of% h0,
      zero_comp, comp_zero]
  let V := g.left ⁻¹ᵁ dimensionLocus Y q ⊓ dimensionLocus X n
  have : Nonempty V := ⟨⟨x, hq, hx⟩⟩
  have h2 : restrictSections X (le_top : V ≤ ⊤) e *
      (restrictSections X le_top (dimensionFunction X n) * (1 : Γ(X.left, V))) = 0 :=
    congrArg (fun f => (f.val.app (op V)).hom (1 : Γ(X.left, V))) h1
  rw [hres inf_le_left, if_pos rfl, dimensionFunction_restrict X n inf_le_right, if_pos rfl,
    one_mul, one_mul] at h2
  exact one_ne_zero h2

end LanglandsStatement
