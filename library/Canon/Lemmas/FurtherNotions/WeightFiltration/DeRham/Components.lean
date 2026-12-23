/-
Functorial cochain complexes of the components of smooth projective varieties.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.DeRham.Functor

/-!
# Cochains on the components

Cochain complexes of the components of smooth projective varieties that are functorial in smooth
maps give, by products over the components, functorial cochain complexes of the varieties.

## Main definitions

* `FurtherNotions.WeightFiltration.componentMap hf c`: the map of the component `c` along a regular map.
* `FurtherNotions.WeightFiltration.ComponentFunctor k`: functorial cochain complexes of the components.
* `FurtherNotions.WeightFiltration.ComponentFunctor.product`: the products over the components.
-/

open Module Module.Grassmannian Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

universe u v v'

section

variable {S T : SmoothProjectiveVariety} {f : S.points → T.points}

/-- The component that contains the image of the component `c` under a regular map. -/
def componentImage (hf : IsRegularPairMap _ _ f) (c : ConnectedComponents S.points) :
    ConnectedComponents T.points :=
  (FurtherTheory.continuous_of_isRegularPairMap hf).connectedComponentsMap c

/-- A regular map on the component `c`. -/
def componentMap (hf : IsRegularPairMap _ _ f) (c : ConnectedComponents S.points) :
    Component S c → Component T (componentImage hf c) := fun x =>
  ⟨f x.toPoint, by
    obtain ⟨x, rfl⟩ := x
    rfl⟩

/-- A regular map is smooth on each component. -/
theorem contMDiff_componentMap (hf : IsRegularPairMap _ _ f) (c : ConnectedComponents S.points) :
    ContMDiff (𝓡 (2 * componentDim S c)) (𝓡 (2 * componentDim T (componentImage hf c))) ∞
      (componentMap hf c) :=
  contMDiff_component hf fun _ => rfl

/-- Maps of a component with the same values are the same map to the same component. -/
theorem component_ext {c : ConnectedComponents S.points} {c₁ c₂ : ConnectedComponents T.points}
    {f₁ : Component S c → Component T c₁} {f₂ : Component S c → Component T c₂}
    (h : ∀ x, (f₁ x).toPoint = (f₂ x).toPoint) : ∃ e : c₁ = c₂, e ▸ f₁ = f₂ := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (Component S c))
  obtain rfl : c₁ = c₂ := by
    rw [← (f₁ x).2, ← (f₂ x).2]
    exact congrArg ConnectedComponents.mk (h x)
  exact ⟨rfl, funext fun x => Subtype.ext (h x)⟩

end

/-- Functorial cochain complexes of the components of smooth projective varieties: a contravariant
functor from the smooth maps to the cochain complexes. -/
structure ComponentFunctor (k : Type u) [CommRing k] where
  /-- The cochains of degree `q`. -/
  X : ∀ {S : SmoothProjectiveVariety}, ConnectedComponents S.points → ℕ → Type v
  /-- The addition of cochains. -/
  [addCommGroup : ∀ {S : SmoothProjectiveVariety} (c : ConnectedComponents S.points) q,
    AddCommGroup (X c q)]
  /-- The scalar multiplication of cochains. -/
  [module : ∀ {S : SmoothProjectiveVariety} (c : ConnectedComponents S.points) q, Module k (X c q)]
  /-- The differentials. -/
  d : ∀ {S : SmoothProjectiveVariety} (c : ConnectedComponents S.points) q, X c q →ₗ[k] X c (q + 1)
  /-- The pull-back along a smooth map. -/
  map : ∀ {S T : SmoothProjectiveVariety} {c : ConnectedComponents S.points}
    {c' : ConnectedComponents T.points} {f : Component S c → Component T c'},
    ContMDiff (𝓡 (2 * componentDim S c)) (𝓡 (2 * componentDim T c')) ∞ f →
      ∀ q, X c' q →ₗ[k] X c q
  d_d : ∀ {S : SmoothProjectiveVariety} (c : ConnectedComponents S.points) q x,
    d c (q + 1) (d c q x) = 0
  map_d : ∀ {S T : SmoothProjectiveVariety} {c : ConnectedComponents S.points}
    {c' : ConnectedComponents T.points} {f : Component S c → Component T c'}
    (hf : ContMDiff (𝓡 (2 * componentDim S c)) (𝓡 (2 * componentDim T c')) ∞ f) q x,
      map hf (q + 1) (d c' q x) = d c q (map hf q x)
  map_map : ∀ {S T U : SmoothProjectiveVariety} {c : ConnectedComponents S.points}
    {c' : ConnectedComponents T.points} {c'' : ConnectedComponents U.points}
    {f : Component S c → Component T c'} {g : Component T c' → Component U c''}
    (hf : ContMDiff (𝓡 (2 * componentDim S c)) (𝓡 (2 * componentDim T c')) ∞ f)
    (hg : ContMDiff (𝓡 (2 * componentDim T c')) (𝓡 (2 * componentDim U c'')) ∞ g) q x,
      map hf q (map hg q x) = map (hg.comp hf) q x

namespace ComponentFunctor

variable {k : Type u} [CommRing k]

instance (F : ComponentFunctor.{u, v} k) {S : SmoothProjectiveVariety}
    (c : ConnectedComponents S.points) (q : ℕ) : AddCommGroup (F.X c q) := F.addCommGroup c q

instance (F : ComponentFunctor.{u, v} k) {S : SmoothProjectiveVariety}
    (c : ConnectedComponents S.points) (q : ℕ) : Module k (F.X c q) := F.module c q

variable (F : ComponentFunctor.{u, v} k)

/-- The pull-back along a map of components depends only on its values. -/
theorem map_congr {S T : SmoothProjectiveVariety} {c : ConnectedComponents S.points}
    {c₁ c₂ : ConnectedComponents T.points} {f₁ : Component S c → Component T c₁}
    {f₂ : Component S c → Component T c₂}
    (h₁ : ContMDiff (𝓡 (2 * componentDim S c)) (𝓡 (2 * componentDim T c₁)) ∞ f₁)
    (h₂ : ContMDiff (𝓡 (2 * componentDim S c)) (𝓡 (2 * componentDim T c₂)) ∞ f₂)
    (h : ∀ x, (f₁ x).toPoint = (f₂ x).toPoint) {q : ℕ}
    (x : ∀ c : ConnectedComponents T.points, F.X c q) :
    F.map h₁ q (x c₁) = F.map h₂ q (x c₂) := by
  obtain ⟨rfl, rfl⟩ := component_ext h
  rfl

/-- The products over the components of a variety. -/
def product : CochainFunctor.{u, v} k where
  X S q := ∀ c : ConnectedComponents S.points, F.X c q
  d _ q := LinearMap.piMap fun c => F.d c q
  map hf q := LinearMap.pi fun c => F.map (contMDiff_componentMap hf c) q ∘ₗ LinearMap.proj _
  d_d _ q x := funext fun c => F.d_d c q (x c)
  map_d hf q _ := funext fun c => F.map_d (contMDiff_componentMap hf c) q _
  map_map hf hg hf' hg' h q x := funext fun c =>
    (F.map_map _ _ q _).trans <| (F.map_congr
      ((contMDiff_componentMap hg _).comp (contMDiff_componentMap hf c))
      ((contMDiff_componentMap hg' _).comp (contMDiff_componentMap hf' c))
      (fun y => h y.toPoint) x).trans (F.map_map _ _ q _).symm

variable {F} {G : ComponentFunctor.{u, v'} k}

variable (F G) in
/-- A natural map of functorial cochain complexes of the components. -/
structure Hom where
  /-- The maps of cochains. -/
  f : ∀ {S : SmoothProjectiveVariety} (c : ConnectedComponents S.points) q, F.X c q →ₗ[k] G.X c q
  f_d : ∀ {S : SmoothProjectiveVariety} (c : ConnectedComponents S.points) q x,
    f c (q + 1) (F.d c q x) = G.d c q (f c q x)
  f_map : ∀ {S T : SmoothProjectiveVariety} {c : ConnectedComponents S.points}
    {c' : ConnectedComponents T.points} {g : Component S c → Component T c'}
    (hg : ContMDiff (𝓡 (2 * componentDim S c)) (𝓡 (2 * componentDim T c')) ∞ g) q x,
      f c q (F.map hg q x) = G.map hg q (f c' q x)

/-- The map of the products over the components. -/
def Hom.product (φ : Hom F G) : CochainFunctor.Hom F.product G.product where
  f _ q := LinearMap.piMap fun c => φ.f c q
  f_d _ q x := funext fun c => φ.f_d c q (x c)
  f_map hg q _ := funext fun c => φ.f_map (contMDiff_componentMap hg c) q _

/-- Quasi-isomorphisms on the components give quasi-isomorphisms of the products. -/
theorem Hom.isQuasiIso_product (φ : Hom F G) {S : SmoothProjectiveVariety}
    (h : ∀ c : ConnectedComponents S.points, IsQuasiIso (F.d c) (G.d c) (φ.f c)) :
    IsQuasiIso (F.product.d S) (G.product.d S) (φ.product.f S) :=
  IsQuasiIso.pi h

end ComponentFunctor

end FurtherNotions.WeightFiltration
