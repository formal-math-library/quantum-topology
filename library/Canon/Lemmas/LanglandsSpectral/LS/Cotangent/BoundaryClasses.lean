import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.GluedBoundary
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.TensorComponents

/-!
# Components of a gluing of connected parts

When the first two parts of a gluing are connected over the objects in question, every component
of the gluing is the boundary of a class of loops, so the components are the cokernel of the two
maps of loops tensored with the argument.

## Main results

* `LanglandsSpectral.exists_tensorComponents_of_connected`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat TensorProduct
open HigherCat (IsHomotopyPullback)
open SSet (leftFibrations overFibreMap)

noncomputable section

namespace LanglandsSpectral

variable {K : Type u} [CommRing K] {C : Type (u + 1)} [Category.{u} C] {T : ModuleCat.{u} K ⥤ C}
  {D X U W : Over (nerve C : SSet.{u + 1})} {a : D ⟶ X} {c : D ⟶ U} {f : X ⟶ W} {g : U ⟶ W}
  {s : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ D}
  {tX : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ X} {tU : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ U}
  {tW : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ W} {M₁ M₂ M : ModuleCat.{u} K}
  {φ₁ : ∀ V : ModuleCat.{u} K,
    M₁ ⊗[K] V ≃ SSet.π₀ (objectFibre (pathFibreProduct tX tX) (T.obj V))}
  {φ₂ : ∀ V : ModuleCat.{u} K,
    M₂ ⊗[K] V ≃ SSet.π₀ (objectFibre (pathFibreProduct tU tU) (T.obj V))}
  {φ : ∀ V : ModuleCat.{u} K,
    M ⊗[K] V ≃ SSet.π₀ (objectFibre (pathFibreProduct tW tW) (T.obj V))}
  {ρ₁ : M₁ ⟶ M} {ρ₂ : M₂ ⟶ M}

/-- **Over connected parts the components are classes of loops**: they are the cokernel of the
maps of loops, tensored, and the one of a class of loops goes in the fibre product by paths to
the boundary of the loop. -/
theorem exists_tensorComponents_of_connected (h : a ≫ f = c ≫ g)
    (hsq : ∀ V : ModuleCat.{u} K, IsHomotopyPullback (overFibreMap a (objectVertex (T.obj V)))
      (overFibreMap c (objectVertex (T.obj V))) (overFibreMap f (objectVertex (T.obj V)))
      (overFibreMap g (objectVertex (T.obj V))))
    (hD : leftFibrations D.hom) (hX : leftFibrations X.hom) (hU : leftFibrations U.hom)
    (hW : leftFibrations W.hom) (ha : s ≫ a = tX) (hc : s ≫ c = tU) (hf : tX ≫ f = tW)
    (hg : tU ≫ g = tW) (hX₀ : ∀ V, Subsingleton (SSet.π₀ (objectFibre X (T.obj V))))
    (hU₀ : ∀ V, Subsingleton (SSet.π₀ (objectFibre U (T.obj V))))
    (hφ : IsTensorComponents T M φ) (hρ₁ : IsTensorComponentsMap (loopsMap f hf) ρ₁ φ₁ φ)
    (hρ₂ : IsTensorComponentsMap (loopsMap g hg) ρ₂ φ₂ φ) :
    ∃ e : ∀ V : ModuleCat.{u} K, (M ⧸ LinearMap.range (ρ₁.hom.coprod ρ₂.hom)) ⊗[K] V ≃
        SSet.π₀ (objectFibre D (T.obj V)),
      IsTensorComponents T (ModuleCat.of K (M ⧸ LinearMap.range (ρ₁.hom.coprod ρ₂.hom))) e ∧
      ∀ V t, SSet.mapπ₀ (overFibreMap (pathFibreProduct.lift a c h) (objectVertex (T.obj V)))
          (e V ((LinearMap.range (ρ₁.hom.coprod ρ₂.hom)).mkQ.rTensor V t)) =
        SSet.mapπ₀ (overFibreMap (gluingBoundary (s := tW) (t := tX) (t' := tU) (f := f) (g := g)
          hf hg) (objectVertex (T.obj V))) (φ V t) := by
  obtain ⟨ι, hι, hinj, hrange, hkey⟩ :=
    exists_natural_boundary_of_gluing h hsq hD hX hU hW ha hc hf hg hφ hρ₁ hρ₂
  have hbij : ∀ V, Function.Bijective (ι V) := fun V => ⟨hinj V, fun z =>
    (hrange V z).2 ⟨(hX₀ V).elim _ _, (hU₀ V).elim _ _⟩⟩
  refine ⟨fun V => Equiv.ofBijective _ (hbij V), fun V V' r t x x' hx hxx' => ?_, hkey⟩
  exact (componentsFunctor_map_mk hD (T.map r) hxx').symm.trans
    ((congrArg ((componentsFunctor hD).map (T.map r)) hx).trans (hι V V' r t))

end LanglandsSpectral

end
