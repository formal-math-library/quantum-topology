import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Category
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso
import Canon.Lemmas.FurtherNotions.QuasicoherentCharts.Pullback
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact

/-!
# Exactness of quasi-coherent sheaves is seen on affine opens

The sections over an affine open are exact on quasi-coherent sheaves, and those over affine opens
that cover the scheme detect isomorphisms. So a sequence of quasi-coherent sheaves is exact if and
only if the sections over these opens are, and a map of complexes of quasi-coherent sheaves is a
quasi-isomorphism if and only if it is bijective on the homology of the sections.

## Main results

* `QuasicoherentCharts.shortExact_iff_forall_sections`: short exact sequences, with elements.
* `QuasicoherentCharts.quasiIsoAt_iff_forall_sections`: quasi-isomorphisms, with elements.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules.QuasicoherentCharts

variable {X : Scheme.{u}} {V : X.Opens}

variable (V) in
/-- The sections of a quasi-coherent sheaf over an open, as a module over the integers. -/
def integralSections : (qcProp X).FullSubcategory ⥤ ModuleCat.{u} ℤ where
  obj M := ModuleCat.of ℤ Γ(M.obj, V)
  map f := ModuleCat.ofHom (f.hom.app V).hom.toIntLinearMap

instance : (integralSections V).Additive where

theorem preservesHomology_integralSections (hV : IsAffineOpen V) :
    (integralSections V).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun S hS => (ShortComplex.moduleCat_exact_iff _).2
    fun x hx => by
      let T := S.map (qcProp X).ι
      have : T.X₁.IsQuasicoherent := S.X₁.property
      have : T.X₂.IsQuasicoherent := S.X₂.property
      have : T.X₃.IsQuasicoherent := S.X₃.property
      exact exists_app_eq_of_exact_of_isAffineOpen hV (S := T) (hS.map (qcProp X).ι) x hx

section Cover

variable {κ : Type*} {V : κ → X.Opens} (hV : ∀ k, IsAffineOpen (V k)) (hcov : ∀ x, ∃ k, x ∈ V k)
include hV

theorem preservesFiniteLimits_integralSections (k : κ) :
    PreservesFiniteLimits (integralSections (V k)) :=
  have := preservesHomology_integralSections (hV k)
  Functor.preservesFiniteLimits_of_preservesHomology _

theorem preservesFiniteColimits_integralSections (k : κ) :
    PreservesFiniteColimits (integralSections (V k)) :=
  have := preservesHomology_integralSections (hV k)
  Functor.preservesFiniteColimits_of_preservesHomology _

include hcov

/-- A map of quasi-coherent sheaves is an isomorphism if it is bijective on the sections over affine
opens that cover the scheme. -/
theorem jointlyReflectIsomorphisms_integralSections :
    JointlyReflectIsomorphisms fun k => integralSections (V k) where
  isIso f h := by
    have : IsIso ((qcProp X).ι.map f) := isIso_of_app hV hcov f.hom fun k =>
      (ConcreteCategory.isIso_iff_bijective ((integralSections (V k)).map f)).1 (h k)
    exact isIso_of_reflects_iso f (qcProp X).ι

/-- **Short exact sequences are seen on affine opens** that cover the scheme. -/
theorem shortExact_iff_forall_sections {S : ShortComplex X.Modules} [h₁ : S.X₁.IsQuasicoherent]
    [h₂ : S.X₂.IsQuasicoherent] [h₃ : S.X₃.IsQuasicoherent] :
    S.ShortExact ↔ ∀ k, Function.Injective (S.f.app (V k)) ∧
      Function.Exact (S.f.app (V k)) (S.g.app (V k)) ∧ Function.Surjective (S.g.app (V k)) := by
  let T : ShortComplex (qcProp X).FullSubcategory :=
    ShortComplex.mk (X₁ := ⟨S.X₁, h₁⟩) (X₂ := ⟨S.X₂, h₂⟩) (X₃ := ⟨S.X₃, h₃⟩) ⟨S.f⟩ ⟨S.g⟩
      (ObjectProperty.hom_ext _ S.zero)
  have := preservesFiniteLimits_integralSections hV
  have := preservesFiniteColimits_integralSections hV
  refine (ShortExact.shortExact_map_iff (qcProp X).ι (S := T)).trans
    ((jointlyReflectIsomorphisms_integralSections hV hcov).shortExact_iff T |>.trans
      (forall_congr' fun k => ?_))
  exact ⟨fun h => ⟨h.moduleCat_injective_f,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h.exact,
    h.moduleCat_surjective_g⟩,
    fun ⟨hf, h, hg⟩ => ModuleCat.shortComplex_shortExact (T.map (integralSections (V k))) h hf hg⟩

end Cover

/-- **Quasi-isomorphisms are seen on affine opens.**  A map of complexes of quasi-coherent sheaves
is a quasi-isomorphism in a degree if and only if it is bijective there on the cycles modulo the
boundaries of the sections over affine opens that cover the scheme. -/
theorem quasiIsoAt_iff_forall_sections {κ : Type*} {V : κ → X.Opens}
    (hV : ∀ k, IsAffineOpen (V k)) (hcov : ∀ x, ∃ k, x ∈ V k) {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex X.Modules c} (hK : ∀ i, (K.X i).IsQuasicoherent)
    (hL : ∀ i, (L.X i).IsQuasicoherent) (f : K ⟶ L) (i j l : ι) (hi : c.prev j = i)
    (hl : c.next j = l) :
    QuasiIsoAt f j ↔ ∀ k,
      (∀ z : Γ(L.X j, V k), (L.d j l).app (V k) z = 0 →
          ∃ (x : Γ(K.X j, V k)) (w : Γ(L.X i, V k)), (K.d j l).app (V k) x = 0 ∧
            z = (f.f j).app (V k) x + (L.d i j).app (V k) w) ∧
        (∀ (x : Γ(K.X j, V k)) (w : Γ(L.X i, V k)), (K.d j l).app (V k) x = 0 →
          (f.f j).app (V k) x = (L.d i j).app (V k) w →
          ∃ y : Γ(K.X i, V k), x = (K.d i j).app (V k) y) := by
  let K' : HomologicalComplex (qcProp X).FullSubcategory c :=
    { X i := ⟨K.X i, hK i⟩
      d i j := ⟨K.d i j⟩
      shape i j h := ObjectProperty.hom_ext _ (K.shape i j h)
      d_comp_d' i j k _ _ := ObjectProperty.hom_ext _ (K.d_comp_d i j k) }
  let L' : HomologicalComplex (qcProp X).FullSubcategory c :=
    { X i := ⟨L.X i, hL i⟩
      d i j := ⟨L.d i j⟩
      shape i j h := ObjectProperty.hom_ext _ (L.shape i j h)
      d_comp_d' i j k _ _ := ObjectProperty.hom_ext _ (L.d_comp_d i j k) }
  let f' : K' ⟶ L' :=
    { f i := ⟨f.f i⟩
      comm' i j _ := ObjectProperty.hom_ext _ (f.comm i j) }
  have h1 : QuasiIsoAt f j ↔ QuasiIsoAt f' j :=
    HomologicalComplex.quasiIsoAt_map_iff_of_preservesHomology f' (qcProp X).ι j
  have := preservesFiniteLimits_integralSections hV
  have := preservesFiniteColimits_integralSections hV
  rw [h1, quasiIsoAt_iff' f' i j l hi hl,
    (jointlyReflectIsomorphisms_integralSections hV hcov).shortComplexQuasiIso_iff]
  exact forall_congr' fun k => ShortComplex.moduleCat_quasiIso_iff _

end AlgebraicGeometry.Scheme.Modules.QuasicoherentCharts
