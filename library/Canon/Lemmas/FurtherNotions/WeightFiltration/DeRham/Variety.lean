/-
The de Rham theorem for cochains on smooth projective varieties.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.DeRham.Comparison
import Canon.Lemmas.FurtherNotions.WeightFiltration.DeRham.Components
import Canon.Lemmas.SingularCohomology.Basic

/-!
# Forms and singular cochains of smooth projective varieties

The smooth forms on the components of a smooth projective variety and its singular cochains are
functorial cochain complexes, joined by natural quasi-isomorphisms with the cochains on smooth
simplices.

## Main definitions

* `FurtherNotions.WeightFiltration.componentForms`: the smooth forms on the components.
* `FurtherNotions.WeightFiltration.componentSmoothCochains`: the cochains on their smooth simplices.
* `FurtherNotions.WeightFiltration.singularCochains k`: the singular cochains of the varieties.
* `FurtherNotions.WeightFiltration.restrictVarietyHom`: the restriction to the smooth simplices of the
  components.

## Main results

* `FurtherNotions.WeightFiltration.isQuasiIso_integralHom`
* `FurtherNotions.WeightFiltration.isQuasiIso_restrictVarietyHom`
-/

open Module Module.Grassmannian Set Topology AlgebraicTopology Manifold
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

universe u

/-- An isomorphism of complexes is a quasi-isomorphism. -/
theorem IsQuasiIso.of_bijective {k : Type*} [CommRing k] {X Y : ℕ → Type*}
    [∀ q, AddCommGroup (X q)] [∀ q, Module k (X q)] [∀ q, AddCommGroup (Y q)] [∀ q, Module k (Y q)]
    {d : ∀ q, X q →ₗ[k] X (q + 1)} {e : ∀ q, Y q →ₗ[k] Y (q + 1)} {f : ∀ q, X q →ₗ[k] Y q}
    (hf : ∀ q x, f (q + 1) (d q x) = e q (f q x)) (h : ∀ q, Function.Bijective (f q)) :
    IsQuasiIso d e f where
  mem_coboundaries q x _ hb := by
    cases q with
    | zero => exact (h 0).1 ((mem_coboundaries_zero.1 hb).trans (map_zero _).symm)
    | succ q =>
      obtain ⟨y, hy⟩ := hb
      obtain ⟨z, rfl⟩ := (h q).2 y
      exact ⟨z, (h (q + 1)).1 ((hf q z).trans hy)⟩
  exists_lift q y hy := by
    obtain ⟨x, rfl⟩ := (h q).2 y
    refine ⟨x, (h (q + 1)).1 ?_, ?_⟩
    · rw [hf, hy, map_zero]
    · rw [sub_self]
      exact zero_mem _

/-- The smooth forms on the components of smooth projective varieties. -/
def componentForms : ComponentFunctor.{0, 0} ℝ where
  X {S} c q := smoothForms (𝓡 (2 * componentDim S c)) (Component S c) q
  d {S} c := formDeriv (𝓡 (2 * componentDim S c)) (Component S c)
  map hf := pullbackForms hf
  d_d _ _ η := Subtype.ext (extDeriv_extDeriv η.2)
  map_d hf _ η := (formDeriv_pullbackForms hf η).symm
  map_map hf hg _ η := Subtype.ext
    (pullback_comp (hg.mdifferentiable (by simp)) (hf.mdifferentiable (by simp)) η.1).symm

/-- The cochains on the smooth simplices of the components of smooth projective varieties. -/
def componentSmoothCochains : ComponentFunctor.{0, 0} ℝ where
  X {S} c q := SmoothSimplex (𝓡 (2 * componentDim S c)) (Component S c) q → ℝ
  d {S} c := smoothCoboundary (𝓡 (2 * componentDim S c)) (Component S c)
  map hf := pullbackCochain hf
  d_d _ _ := smoothCoboundary_smoothCoboundary
  map_d hf _ φ := (smoothCoboundary_pullbackCochain hf φ).symm
  map_map _ _ _ _ := rfl

/-- The singular cochains of the components of smooth projective varieties. -/
def componentSingularCochains : ComponentFunctor.{0, 0} ℝ where
  X {S} c := singularCochain (Component S c) ℝ
  d {S} c := singularCoboundary ℝ (Component S c) ℝ
  map {_ _ _ _ f} hf q := singularCochainMap ℝ ℝ q ⟨f, hf.continuous⟩
  d_d {S} c := singularCoboundary_sq_apply ℝ (Component S c) ℝ
  map_d hf q := singularCochainMap_singularCoboundary ℝ ℝ q ⟨_, hf.continuous⟩
  map_map _ _ _ _ := rfl

/-- Integration of forms over smooth simplices. -/
def integralHom : ComponentFunctor.Hom componentForms componentSmoothCochains where
  f {S} c := integralCochain (𝓡 (2 * componentDim S c)) (Component S c)
  f_d _ _ η := (smoothCoboundary_integralCochain η).symm
  f_map hg _ η := integralCochain_pullbackForms hg η

/-- Restriction of singular cochains to smooth simplices. -/
def restrictHom : ComponentFunctor.Hom componentSingularCochains componentSmoothCochains where
  f {S} c := restrictCochain (𝓡 (2 * componentDim S c)) (Component S c)
  f_d _ _ φ := (smoothCoboundary_restrictCochain φ).symm
  f_map hg _ φ := restrictCochain_singularCochainMap hg φ

/-- Integration is a quasi-isomorphism from the forms on the components of a variety to the cochains
on smooth simplices. -/
theorem isQuasiIso_integralHom (S : SmoothProjectiveVariety) :
    IsQuasiIso (componentForms.product.d S) (componentSmoothCochains.product.d S)
      (integralHom.product.f S) :=
  integralHom.isQuasiIso_product fun _ =>
    isQuasiIso_integralCochain isPeriodDetermined_manifold

/-- Restriction to smooth simplices is a quasi-isomorphism on the components of a variety. -/
theorem isQuasiIso_restrictHom (S : SmoothProjectiveVariety) :
    IsQuasiIso (componentSingularCochains.product.d S) (componentSmoothCochains.product.d S)
      (restrictHom.product.f S) :=
  restrictHom.isQuasiIso_product fun _ =>
    isQuasiIso_restrictCochain isPeriodDetermined_manifold

/-- A regular map as a continuous map. -/
def regularMap {S T : SmoothProjectiveVariety} {f : S.points → T.points}
    (hf : IsRegularPairMap _ _ f) : C(S.points, T.points) :=
  ⟨f, FurtherTheory.continuous_of_isRegularPairMap hf⟩

/-- The singular cochains of smooth projective varieties. -/
def singularCochains (k : Type u) [CommRing k] : CochainFunctor.{u, u} k where
  X S := singularCochain S.points k
  d S := singularCoboundary k S.points k
  map hf q := singularCochainMap k k q (regularMap hf)
  d_d S := singularCoboundary_sq_apply k S.points k
  map_d hf q := singularCochainMap_singularCoboundary k k q (regularMap hf)
  map_map hf hg hf' hg' h q φ := by
    have e : (regularMap hg).comp (regularMap hf) = (regularMap hg').comp (regularMap hf') :=
      ContinuousMap.ext h
    have h1 := singularCochainMap_comp k k q (regularMap hg) (regularMap hf)
    rw [e, singularCochainMap_comp] at h1
    exact (LinearMap.congr_fun h1 φ).symm

/-- The inclusion of a component as a continuous map. -/
def Component.inclusion {S : SmoothProjectiveVariety} (c : ConnectedComponents S.points) :
    C(Component S c, S.points) :=
  ⟨Component.toPoint, Component.isOpenEmbedding_toPoint.continuous⟩

/-- A singular simplex of the component `c` as one of the variety. -/
def componentSimplex {S : SmoothProjectiveVariety} (q : ℕ)
    (τ : Σ c : ConnectedComponents S.points, (TopCat.toSSet.obj (TopCat.of (Component S c))) _⦋q⦌) :
    (TopCat.toSSet.obj (TopCat.of S.points)) _⦋q⦌ :=
  (TopCat.toSSet.map (TopCat.ofHom (Component.inclusion τ.1))).app (Opposite.op ⦋q⦌) τ.2

/-- Each singular simplex of a variety is one of exactly one component. -/
theorem bijective_componentSimplex (S : SmoothProjectiveVariety) (q : ℕ) :
    Function.Bijective (componentSimplex (S := S) q) := by
  let e (X : Type) [TopologicalSpace X] := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋q⦌)
  have he (c : ConnectedComponents S.points)
      (τ : (TopCat.toSSet.obj (TopCat.of (Component S c))) _⦋q⦌) :
      e S.points (componentSimplex q ⟨c, τ⟩) = (Component.inclusion c).comp (e (Component S c) τ) :=
    rfl
  constructor
  · rintro ⟨c, τ⟩ ⟨c', τ'⟩ h
    have h1 (t : stdSimplex ℝ (Fin (q + 1))) :
        (e (Component S c) τ t).toPoint = (e (Component S c') τ' t).toPoint := by
      have h2 := congrArg (e S.points) h
      rw [he, he] at h2
      exact congrArg (fun g : C(_, S.points) => g t) h2
    obtain rfl : c = c' := by
      rw [← (e (Component S c) τ (stdSimplex.vertex 0)).2,
        ← (e (Component S c') τ' (stdSimplex.vertex 0)).2]
      exact congrArg ConnectedComponents.mk (h1 _)
    obtain rfl : τ = τ' := (e (Component S c)).injective
      (ContinuousMap.ext fun t => Component.isOpenEmbedding_toPoint.injective (h1 t))
    rfl
  · intro σ
    let g : C(stdSimplex ℝ (Fin (q + 1)), S.points) := e S.points σ
    have hg : ∀ t, ConnectedComponents.mk (g t) =
        ConnectedComponents.mk (g (stdSimplex.vertex 0)) := fun t =>
      ConnectedComponents.coe_eq_coe'.2 <|
        (isPreconnected_range g.continuous).subset_connectedComponent (mem_range_self _)
          (mem_range_self t)
    refine ⟨⟨_, (e (Component S _)).symm ⟨fun t => ⟨g t, hg t⟩, g.continuous.subtype_mk hg⟩⟩,
      (e S.points).injective ?_⟩
    rw [he, Equiv.apply_symm_apply]
    rfl

/-- The singular cochains of a variety on the simplices of its components. -/
def componentHom : CochainFunctor.Hom (singularCochains ℝ) componentSingularCochains.product where
  f _ q := LinearMap.pi fun c => singularCochainMap ℝ ℝ q (Component.inclusion c)
  f_d _ q φ := funext fun c =>
    singularCochainMap_singularCoboundary ℝ ℝ q (Component.inclusion c) φ
  f_map {S T g} hg q φ := funext fun c => by
    have h1 := singularCochainMap_comp ℝ ℝ q (regularMap hg) (Component.inclusion c)
    have h2 := singularCochainMap_comp ℝ ℝ q (Component.inclusion (componentImage hg c))
      ⟨componentMap hg c, (contMDiff_componentMap hg c).continuous⟩
    exact (LinearMap.congr_fun h1 φ).symm.trans (LinearMap.congr_fun h2 φ)

/-- The singular cochains of a variety are those of its components. -/
theorem isQuasiIso_componentHom (S : SmoothProjectiveVariety) :
    IsQuasiIso ((singularCochains ℝ).d S) (componentSingularCochains.product.d S)
      (componentHom.f S) := by
  refine .of_bijective (componentHom.f_d S) fun q => ⟨fun φ ψ h => ?_, fun φ => ?_⟩
  · funext σ
    obtain ⟨τ, rfl⟩ := (bijective_componentSimplex S q).2 σ
    exact congrFun (congrFun h τ.1) τ.2
  · let e := Equiv.ofBijective _ (bijective_componentSimplex S q)
    refine ⟨fun σ => φ (e.symm σ).1 (e.symm σ).2, funext fun c => funext fun τ => ?_⟩
    exact congrArg (fun τ => φ τ.1 τ.2) (e.symm_apply_apply ⟨c, τ⟩)

/-- Restriction of the singular cochains of a variety to the smooth simplices of its components. -/
def restrictVarietyHom :
    CochainFunctor.Hom (singularCochains ℝ) componentSmoothCochains.product :=
  restrictHom.product.comp componentHom

/-- Restriction is a quasi-isomorphism from the singular cochains of a variety to the cochains on
smooth simplices. -/
theorem isQuasiIso_restrictVarietyHom (S : SmoothProjectiveVariety) :
    IsQuasiIso ((singularCochains ℝ).d S) (componentSmoothCochains.product.d S)
      (restrictVarietyHom.f S) :=
  (isQuasiIso_restrictHom S).comp (isQuasiIso_componentHom S) (componentHom.f_d S)
    (restrictHom.product.f_d S)

end FurtherNotions.WeightFiltration
