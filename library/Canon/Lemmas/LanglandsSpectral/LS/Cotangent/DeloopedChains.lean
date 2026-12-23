import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.Embedding.Extend

/-!
# Connective deloopings of complexes of modules

A complex `E` in all degrees has a delooping in natural degrees: the cycles of degree `-1` in
degree zero and `E n` in degree `n + 1`.  It is the target of an acyclic complex of paths, whose
kernel is the part of `E` in natural degrees when this part is all of it.

## Main definitions

* `LanglandsSpectral.deloopedChains`, `LanglandsSpectral.pathChains`.
* `LanglandsSpectral.pathEnd`: the map from paths to the delooping.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace LanglandsSpectral

variable {R : Type u} [CommRing R]

/-- The cycles of degree `-1`. -/
abbrev lowCycles (E : ChainComplex (ModuleCat.{u} R) ℤ) : Submodule R (E.X (-1)) :=
  LinearMap.ker (E.d (-1) (-2)).hom

/-- Composite differentials vanish. -/
theorem d_d_apply (E : ChainComplex (ModuleCat.{u} R) ℤ) (i j l : ℤ) (x : E.X i) :
    (E.d j l).hom ((E.d i j).hom x) = 0 :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (E.d_comp_d i j l)) x

/-- Maps of complexes commute with the differentials. -/
theorem f_d_apply {E E' : ChainComplex (ModuleCat.{u} R) ℤ} (φ : E ⟶ E') (i j : ℤ) (x : E.X i) :
    (E'.d i j).hom ((φ.f i).hom x) = (φ.f j).hom ((E.d i j).hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (φ.comm i j)) x

/-- The minus differential out of degree zero, to the cycles. -/
def deloopZero (E : ChainComplex (ModuleCat.{u} R) ℤ) :
    E.X ((0 : ℕ) : ℤ) →ₗ[R] lowCycles E :=
  (-(E.d ((0 : ℕ) : ℤ) (-1)).hom).codRestrict _ fun x => by
    rw [LinearMap.mem_ker, LinearMap.neg_apply, map_neg, d_d_apply, neg_zero]

/-- The terms of the delooping. -/
def deloopX (E : ChainComplex (ModuleCat.{u} R) ℤ) : ℕ → ModuleCat.{u} R
  | 0 => ModuleCat.of R (lowCycles E)
  | n + 1 => E.X (n : ℤ)

/-- The differentials of the delooping. -/
def deloopD (E : ChainComplex (ModuleCat.{u} R) ℤ) : ∀ n, deloopX E (n + 1) ⟶ deloopX E n
  | 0 => ModuleCat.ofHom (deloopZero E)
  | n + 1 => -E.d ((n + 1 : ℕ) : ℤ) (n : ℤ)

/-- The square of the differential of the delooping vanishes. -/
theorem deloopD_comp (E : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℕ) :
    deloopD E (n + 1) ≫ deloopD E n = 0 := by
  cases n with
  | zero =>
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : E.X ((1 : ℕ) : ℤ)) => Subtype.ext ?_)
    change -(E.d _ _).hom (-(E.d _ _).hom x) = (0 : E.X (-1))
    rw [map_neg, neg_neg, d_d_apply]
  | succ n =>
    change (-E.d _ _) ≫ (-E.d _ _) = 0
    rw [Preadditive.neg_comp_neg, E.d_comp_d]

/-- The delooping of a complex, in natural degrees. -/
abbrev deloopObj (E : ChainComplex (ModuleCat.{u} R) ℤ) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (deloopX E) (deloopD E) (deloopD_comp E)

/-- The differential of the delooping. -/
theorem deloopObj_d (E : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℕ) :
    (deloopObj E).d (n + 1) n = deloopD E n :=
  ChainComplex.of_d (deloopX E) (deloopD E) n

/-- The components of the delooping of a map. -/
def deloopMapF {E E' : ChainComplex (ModuleCat.{u} R) ℤ} (φ : E ⟶ E') :
    ∀ n, deloopX E n ⟶ deloopX E' n
  | 0 => ModuleCat.ofHom ((φ.f (-1)).hom.restrict (p := lowCycles E) (q := lowCycles E')
      fun x hx => by
        rw [LinearMap.mem_ker] at hx ⊢
        rw [f_d_apply, hx, map_zero])
  | n + 1 => φ.f (n : ℤ)

/-- The delooping of complexes. -/
def deloopedChains : ChainComplex (ModuleCat.{u} R) ℤ ⥤ ChainComplex (ModuleCat.{u} R) ℕ where
  obj := deloopObj
  map {E E'} φ := ChainComplex.ofHom (deloopMapF φ) fun n => by
    rw [deloopObj_d, deloopObj_d]
    cases n with
    | zero =>
      refine ModuleCat.hom_ext (LinearMap.ext fun (x : E.X ((0 : ℕ) : ℤ)) => Subtype.ext ?_)
      change -(E'.d _ _).hom ((φ.f _).hom x) = (φ.f _).hom (-(E.d _ _).hom x)
      rw [f_d_apply, map_neg]
    | succ n =>
      change φ.f ((n + 1 : ℕ) : ℤ) ≫ (-E'.d ((n + 1 : ℕ) : ℤ) (n : ℤ)) =
        (-E.d ((n + 1 : ℕ) : ℤ) (n : ℤ)) ≫ φ.f (n : ℤ)
      rw [Preadditive.comp_neg, Preadditive.neg_comp, φ.comm]
  map_id E := by
    ext n : 1
    cases n <;> rfl
  map_comp φ ψ := by
    ext n : 1
    cases n <;> rfl

/-- The terms of the paths. -/
def pathX (E : ChainComplex (ModuleCat.{u} R) ℤ) : ℕ → ModuleCat.{u} R
  | 0 => E.X ((0 : ℕ) : ℤ)
  | n + 1 => ModuleCat.of R (E.X ((n + 1 : ℕ) : ℤ) × E.X (n : ℤ))

/-- The differentials of the paths. -/
def pathD (E : ChainComplex (ModuleCat.{u} R) ℤ) : ∀ n, pathX E (n + 1) ⟶ pathX E n
  | 0 => ModuleCat.ofHom ((E.d ((1 : ℕ) : ℤ) ((0 : ℕ) : ℤ)).hom.coprod LinearMap.id)
  | n + 1 => ModuleCat.ofHom
      (((E.d ((n + 2 : ℕ) : ℤ) ((n + 1 : ℕ) : ℤ)).hom.coprod LinearMap.id).prod
        (-(E.d ((n + 1 : ℕ) : ℤ) (n : ℤ)).hom ∘ₗ LinearMap.snd R _ _))

/-- The square of the differential of the paths vanishes. -/
theorem pathD_comp (E : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℕ) :
    pathD E (n + 1) ≫ pathD E n = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨x, y⟩ := (x : E.X ((n + 2 : ℕ) : ℤ) × E.X ((n + 1 : ℕ) : ℤ))
  cases n with
  | zero =>
    change (E.d _ _).hom ((E.d _ _).hom x + y) + -(E.d _ _).hom y = 0
    rw [map_add, d_d_apply, zero_add, add_neg_cancel]
  | succ n =>
    refine Prod.ext ?_ ?_
    · change (E.d _ _).hom ((E.d _ _).hom x + y) + -(E.d _ _).hom y = 0
      rw [map_add, d_d_apply, zero_add, add_neg_cancel]
    · change -(E.d _ _).hom (-(E.d _ _).hom y) = 0
      rw [map_neg, d_d_apply, neg_neg]

/-- The complex of paths, in natural degrees. -/
abbrev deloopPathObj (E : ChainComplex (ModuleCat.{u} R) ℤ) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (pathX E) (pathD E) (pathD_comp E)

/-- The differential of the paths. -/
theorem deloopPathObj_d (E : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℕ) :
    (deloopPathObj E).d (n + 1) n = pathD E n :=
  ChainComplex.of_d (pathX E) (pathD E) n

/-- The components of the map of paths. -/
def pathMapF {E E' : ChainComplex (ModuleCat.{u} R) ℤ} (φ : E ⟶ E') :
    ∀ n, pathX E n ⟶ pathX E' n
  | 0 => φ.f _
  | _ + 1 => ModuleCat.ofHom ((φ.f _).hom.prodMap (φ.f _).hom)

/-- The paths of complexes. -/
def pathChains : ChainComplex (ModuleCat.{u} R) ℤ ⥤ ChainComplex (ModuleCat.{u} R) ℕ where
  obj := deloopPathObj
  map {E E'} φ := ChainComplex.ofHom (pathMapF φ) fun n => by
    rw [deloopPathObj_d, deloopPathObj_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨x, y⟩ := (x : E.X ((n + 1 : ℕ) : ℤ) × E.X (n : ℤ))
    cases n with
    | zero =>
      change (E'.d _ _).hom ((φ.f _).hom x) + (φ.f _).hom y = (φ.f _).hom ((E.d _ _).hom x + y)
      rw [f_d_apply, map_add]
    | succ n =>
      refine Prod.ext ?_ ?_
      · change (E'.d _ _).hom ((φ.f _).hom x) + (φ.f _).hom y = (φ.f _).hom ((E.d _ _).hom x + y)
        rw [f_d_apply, map_add]
      · change -(E'.d _ _).hom ((φ.f _).hom y) = (φ.f _).hom (-(E.d _ _).hom y)
        rw [f_d_apply, map_neg]
  map_id E := by
    ext n : 1
    cases n <;> rfl
  map_comp φ ψ := by
    ext n : 1
    cases n <;> rfl

/-- The components of the end of a path. -/
def pathEndF (E : ChainComplex (ModuleCat.{u} R) ℤ) : ∀ n, pathX E n ⟶ deloopX E n
  | 0 => ModuleCat.ofHom (deloopZero E)
  | _ + 1 => ModuleCat.ofHom (LinearMap.snd R _ _)

/-- The end of a path. -/
def pathEnd : pathChains (R := R) ⟶ deloopedChains where
  app E := ChainComplex.ofHom (pathEndF E) fun n => by
    change pathEndF E (n + 1) ≫ (deloopObj E).d (n + 1) n = (deloopPathObj E).d (n + 1) n ≫
      pathEndF E n
    rw [deloopObj_d, deloopPathObj_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨x, y⟩ := (x : E.X ((n + 1 : ℕ) : ℤ) × E.X (n : ℤ))
    cases n with
    | zero =>
      refine Subtype.ext ?_
      change -(E.d _ _).hom y = -(E.d _ _).hom ((E.d _ _).hom x + y)
      rw [map_add, d_d_apply, zero_add]
    | succ n => rfl
  naturality {E E'} φ := by
    ext n : 1
    cases n with
    | zero =>
      change φ.f _ ≫ pathEndF E' 0 = pathEndF E 0 ≫ deloopMapF φ 0
      refine ModuleCat.hom_ext (LinearMap.ext fun (x : E.X ((0 : ℕ) : ℤ)) => Subtype.ext ?_)
      change -(E'.d _ _).hom ((φ.f _).hom x) = (φ.f _).hom (-(E.d _ _).hom x)
      rw [f_d_apply, map_neg]
    | succ n => rfl

/-- **The paths are acyclic.** -/
theorem exactAt_deloopPathObj (E : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℕ) :
    (deloopPathObj E).ExactAt n := by
  cases n with
  | zero =>
    rw [HomologicalComplex.exactAt_iff' _ 1 0 0 (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro x _
    refine ⟨((0 : E.X ((1 : ℕ) : ℤ)), x), ?_⟩
    have hd : (deloopPathObj E).d 1 0 = pathD E 0 := deloopPathObj_d E 0
    refine (congrArg (fun f => f.hom ((0 : E.X ((1 : ℕ) : ℤ)), x)) hd).trans ?_
    exact (congrArg (· + _) (map_zero (E.d ((1 : ℕ) : ℤ) ((0 : ℕ) : ℤ)).hom)).trans (zero_add _)
  | succ n =>
    rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨x, y⟩ := (x : E.X ((n + 1 : ℕ) : ℤ) × E.X (n : ℤ))
    refine ⟨((0 : E.X ((n + 2 : ℕ) : ℤ)), x), ?_⟩
    change ((deloopPathObj E).d (n + 2) (n + 1)).hom ((0 : E.X ((n + 2 : ℕ) : ℤ)), x) = (x, y)
    change ((deloopPathObj E).d (n + 1) n).hom (x, y) = 0 at hx
    have hd : (deloopPathObj E).d (n + 2) (n + 1) = pathD E (n + 1) := deloopPathObj_d E (n + 1)
    have hd' : (deloopPathObj E).d (n + 1) n = pathD E n := deloopPathObj_d E n
    refine (congrArg (fun f => f.hom ((0 : E.X ((n + 2 : ℕ) : ℤ)), x)) hd).trans ?_
    replace hx := (congrArg (fun f => f.hom (x, y)) hd').symm.trans hx
    refine Prod.ext ((congrArg (· + _) (map_zero
      (E.d ((n + 2 : ℕ) : ℤ) ((n + 1 : ℕ) : ℤ)).hom)).trans (zero_add _)) ?_
    change -(E.d ((n + 1 : ℕ) : ℤ) (n : ℤ)).hom x = y
    have hxy : (E.d ((n + 1 : ℕ) : ℤ) (n : ℤ)).hom x + y = 0 := by
      cases n with
      | zero => exact hx
      | succ n => exact congrArg Prod.fst hx
    exact neg_eq_of_add_eq_zero_right hxy

end LanglandsSpectral

end
