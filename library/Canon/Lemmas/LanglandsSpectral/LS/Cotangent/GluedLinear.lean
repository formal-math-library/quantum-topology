import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.GluedBoundary
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.GluedLegs
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.LinearDeformations
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.LinearFunctors

/-!
# Gluings with linear components

A gluing of left fibrations over simplicial modules whose parts have tensor products as components
has the maps out of a module as components when the cokernel of the maps of loops and the kernel
of the maps of components are finite-dimensional.

## Main results

* `LanglandsSpectral.hasLinearComponents_of_gluing`: components in general.
* `LanglandsSpectral.hasLinearComponents_of_connected`: when the first two parts are connected.
* `LanglandsSpectral.hasLinearComponents_of_connected_loops`: when the third has connected loops.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat TensorProduct
open HigherCat (IsHomotopyPullback)
open SSet (leftFibrations overFibreMap)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}
  {T : ModuleCat.{u} K ⥤ SimplicialObject (ModuleCat.{u} K)}
  {D X U W : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})}

/-- **A finite-dimensional extension is corepresented**: components that are an extension of
`B ⊗ V` by `A ⊗ V` are the maps out of the sum of the duals. -/
theorem hasLinearComponents_of_extension (hK : IsField K) (hD : leftFibrations D.hom)
    (hpairs : PreservesPairs (T ⋙ componentsFunctor hD)) (A B : ModuleCat.{u} K) [Module.Finite K A]
    [Module.Finite K B] (ι : ∀ V : ModuleCat.{u} K, A ⊗[K] V → SSet.π₀ (objectFibre D (T.obj V)))
    (p : ∀ V : ModuleCat.{u} K, SSet.π₀ (objectFibre D (T.obj V)) → B ⊗[K] V)
    (hι : ∀ (V V' : ModuleCat.{u} K) (r : V ⟶ V') t,
      (componentsFunctor hD).map (T.map r) (ι V t) = ι V' (r.hom.lTensor _ t))
    (hp : ∀ (V V' : ModuleCat.{u} K) (r : V ⟶ V') z,
      p V' ((componentsFunctor hD).map (T.map r) z) = r.hom.lTensor _ (p V z))
    (hinj : ∀ V, Function.Injective (ι V)) (hsurj : ∀ V, Function.Surjective (p V))
    (hker : ∀ V z, (∃ t, ι V t = z) ↔ p V z = 0) :
    HasLinearComponents D T
      (ModuleCat.of K (Module.Dual K A × Module.Dual K B)) := by
  obtain ⟨eA, heA⟩ := exists_natural_tensor_equiv_hom_dual hK A
  obtain ⟨eB, heB⟩ := exists_natural_tensor_equiv_hom_dual hK B
  obtain ⟨φ, hφ⟩ := exists_natural_equiv_hom_of_extension (F := T ⋙ componentsFunctor hD) hpairs
    (A := ModuleCat.of K (Module.Dual K A)) (B := ModuleCat.of K (Module.Dual K B))
    (fun V a => ι V ((eA V).symm a)) (fun V z => eB V (p V z))
    (fun {V W} f a => (hι V W f _).trans (congrArg (ι W) ((eA W).injective (by
      rw [heA, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]))))
    (fun {V W} f z => (congrArg (eB W) (hp V W f z)).trans (heB V W f _))
    (fun V a => (congrArg (eB V) ((hker V _).1 ⟨_, rfl⟩)).trans (map_zero _))
    (fun V z hz => by
      obtain ⟨t, ht⟩ := (hker V z).2 ((eB V).map_eq_zero_iff.1 hz)
      exact ⟨eA V t, by rw [AddEquiv.symm_apply_apply, ht]⟩)
    (fun V => (hinj V).comp (eA V).symm.injective)
    (fun V => (eB V).surjective.comp (hsurj V))
  refine ⟨φ, fun V V' f a x x' hx hxx' => ?_⟩
  exact (componentsFunctor_map_mk hD (T.map f) hxx').symm.trans
    ((congrArg ((componentsFunctor hD).map (T.map f)) hx).trans (hφ f a))

variable {a : D ⟶ X} {c : D ⟶ U} {f : X ⟶ W} {g : U ⟶ W} (h : a ≫ f = c ≫ g)
  (hsq : ∀ V : ModuleCat.{u} K, IsHomotopyPullback (overFibreMap a (objectVertex (T.obj V)))
    (overFibreMap c (objectVertex (T.obj V))) (overFibreMap f (objectVertex (T.obj V)))
    (overFibreMap g (objectVertex (T.obj V))))
  (hD : leftFibrations D.hom) (hX : leftFibrations X.hom) (hU : leftFibrations U.hom)
  (hW : leftFibrations W.hom)
  {s : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ D}
  {tX : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ X}
  {tU : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ U}
  {tW : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ W}
  (ha : s ≫ a = tX) (hc : s ≫ c = tU) (hf : tX ≫ f = tW) (hg : tU ≫ g = tW)
  {M₁ M₂ M N₁ N₂ N : ModuleCat.{u} K}
  {φ₁ : ∀ V : ModuleCat.{u} K, M₁ ⊗[K] V ≃ SSet.π₀ (objectFibre X (T.obj V))}
  {φ₂ : ∀ V : ModuleCat.{u} K, M₂ ⊗[K] V ≃ SSet.π₀ (objectFibre U (T.obj V))}
  {φ : ∀ V : ModuleCat.{u} K, M ⊗[K] V ≃ SSet.π₀ (objectFibre W (T.obj V))}
  {σ₁ : M₁ ⟶ M} {σ₂ : M₂ ⟶ M}
  {ψ₁ : ∀ V : ModuleCat.{u} K,
    N₁ ⊗[K] V ≃ SSet.π₀ (objectFibre (pathFibreProduct tX tX) (T.obj V))}
  {ψ₂ : ∀ V : ModuleCat.{u} K,
    N₂ ⊗[K] V ≃ SSet.π₀ (objectFibre (pathFibreProduct tU tU) (T.obj V))}
  {ψ : ∀ V : ModuleCat.{u} K,
    N ⊗[K] V ≃ SSet.π₀ (objectFibre (pathFibreProduct tW tW) (T.obj V))}
  {ρ₁ : N₁ ⟶ N} {ρ₂ : N₂ ⟶ N}

include h hsq hD hX hU hW ha hc hf hg in
/-- **The components of a gluing are linear.** -/
theorem hasLinearComponents_of_gluing (hK : IsField K)
    (hpairs : PreservesPairs (T ⋙ componentsFunctor hD))
    (hφ₁ : IsTensorComponents T M₁ φ₁) (hφ₂ : IsTensorComponents T M₂ φ₂)
    (hσ₁ : IsTensorComponentsMap f σ₁ φ₁ φ) (hσ₂ : IsTensorComponentsMap g σ₂ φ₂ φ)
    (hψ : IsTensorComponents T N ψ) (hρ₁ : IsTensorComponentsMap (loopsMap f hf) ρ₁ ψ₁ ψ)
    (hρ₂ : IsTensorComponentsMap (loopsMap g hg) ρ₂ ψ₂ ψ)
    [Module.Finite K (N ⧸ LinearMap.range (ρ₁.hom.coprod ρ₂.hom))]
    [Module.Finite K (LinearMap.ker (legsDifference σ₁ σ₂))] :
    HasLinearComponents D T (ModuleCat.of K
      (Module.Dual K (N ⧸ LinearMap.range (ρ₁.hom.coprod ρ₂.hom)) ×
        Module.Dual K (LinearMap.ker (legsDifference σ₁ σ₂)))) := by
  obtain ⟨ι, hι, hinj, hrange, -⟩ := exists_natural_boundary_of_gluing h hsq hD hX hU hW ha hc hf hg
    hψ hρ₁ hρ₂
  obtain ⟨p, hp, hsurj, hfib⟩ := exists_natural_legs_of_gluing hK h hsq hD hX hU hW hφ₁ hφ₂ hσ₁
    hσ₂
  have hs : ∀ V, p V (SSet.π₀.mk (sectionValue s (objectVertex (T.obj V)))) = 0 := fun V => by
    rw [← componentsFunctor_map_sectionValue hD s (T.map (0 : V ⟶ V)), hp]
    simp
  refine hasLinearComponents_of_extension hK hD hpairs
    (ModuleCat.of K (N ⧸ LinearMap.range (ρ₁.hom.coprod ρ₂.hom)))
    (ModuleCat.of K (LinearMap.ker (legsDifference σ₁ σ₂))) ι p hι hp hinj hsurj fun V z => ?_
  rw [hrange, ← hs V, hfib, SSet.mapπ₀_mk, SSet.mapπ₀_mk, overFibreMap_sectionValue a ha,
    overFibreMap_sectionValue c hc]

include h hsq hD hX hU hW ha hc hf hg in
/-- **Over connected parts the components are the boundary.** -/
theorem hasLinearComponents_of_connected (hK : IsField K)
    (hX₀ : ∀ V : ModuleCat.{u} K, Subsingleton (SSet.π₀ (objectFibre X (T.obj V))))
    (hU₀ : ∀ V : ModuleCat.{u} K, Subsingleton (SSet.π₀ (objectFibre U (T.obj V))))
    (hψ : IsTensorComponents T N ψ) (hρ₁ : IsTensorComponentsMap (loopsMap f hf) ρ₁ ψ₁ ψ)
    (hρ₂ : IsTensorComponentsMap (loopsMap g hg) ρ₂ ψ₂ ψ)
    [Module.Finite K (N ⧸ LinearMap.range (ρ₁.hom.coprod ρ₂.hom))] :
    HasLinearComponents D T (ModuleCat.of K
      (Module.Dual K (N ⧸ LinearMap.range (ρ₁.hom.coprod ρ₂.hom)))) := by
  obtain ⟨ι, hι, hinj, hrange, -⟩ := exists_natural_boundary_of_gluing h hsq hD hX hU hW ha hc hf hg
    hψ hρ₁ hρ₂
  obtain ⟨e, he⟩ := exists_natural_tensor_equiv_hom_dual hK
    (ModuleCat.of K (N ⧸ LinearMap.range (ρ₁.hom.coprod ρ₂.hom)))
  have hbij : ∀ V, Function.Bijective (ι V) := fun V => ⟨hinj V, fun z =>
    (hrange V z).2 ⟨(hX₀ V).elim _ _, (hU₀ V).elim _ _⟩⟩
  refine ⟨fun V => (e V).toEquiv.symm.trans (Equiv.ofBijective _ (hbij V)),
    fun V V' r l x x' hx hxx' => ?_⟩
  refine (componentsFunctor_map_mk hD (T.map r) hxx').symm.trans
    ((congrArg ((componentsFunctor hD).map (T.map r)) hx).trans
      ((hι V V' r _).trans (congrArg (ι V') ?_)))
  refine ((e V').symm_apply_eq.2 ?_).symm
  exact ((he V V' r _).trans (congrArg (· ≫ r) ((e V).apply_symm_apply l))).symm

include h hsq hD hX hU hW in
/-- **Over connected loops the components are the legs.** -/
theorem hasLinearComponents_of_connected_loops (hK : IsField K)
    (hφ₁ : IsTensorComponents T M₁ φ₁) (hφ₂ : IsTensorComponents T M₂ φ₂)
    (hσ₁ : IsTensorComponentsMap f σ₁ φ₁ φ) (hσ₂ : IsTensorComponentsMap g σ₂ φ₂ φ)
    (hW₀ : ∀ (V : ModuleCat.{u} K)
      (y : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) (objectVertex (T.obj V)))),
      Subsingleton (SSet.π₀ (HigherCat.hoPullback y y)))
    [Module.Finite K (LinearMap.ker (legsDifference σ₁ σ₂))] :
    HasLinearComponents D T (ModuleCat.of K
      (Module.Dual K (LinearMap.ker (legsDifference σ₁ σ₂)))) := by
  obtain ⟨p, hp, hsurj, hfib⟩ := exists_natural_legs_of_gluing hK h hsq hD hX hU hW hφ₁ hφ₂ hσ₁
    hσ₂
  obtain ⟨e, he⟩ := exists_natural_tensor_equiv_hom_dual hK
    (ModuleCat.of K (LinearMap.ker (legsDifference σ₁ σ₂)))
  have hbij : ∀ V, Function.Bijective (p V) := fun V => ⟨fun z z' hz => by
    obtain ⟨e₁, e₂⟩ := (hfib V z z').1 hz
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective z
    obtain ⟨x', rfl⟩ := SSet.π₀.mk_surjective z'
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e₁ e₂
    exact π₀_mk_eq_of_gluing (hsq V) hX hU hW e₁ e₂ (hW₀ V _), hsurj V⟩
  refine ⟨fun V => (e V).toEquiv.symm.trans (Equiv.ofBijective _ (hbij V)).symm,
    fun V V' r l x x' hx hxx' => ?_⟩
  refine (componentsFunctor_map_mk hD (T.map r) hxx').symm.trans ?_
  refine (hbij V').1 (((hp V V' r _).trans ?_).trans
    ((Equiv.ofBijective _ (hbij V')).apply_symm_apply _).symm)
  refine Eq.trans (congrArg (r.hom.lTensor _)
    ((congrArg (p V) hx).trans ((Equiv.ofBijective _ (hbij V)).apply_symm_apply _))) ?_
  refine ((e V').symm_apply_eq.2 ?_).symm
  exact ((he V V' r _).trans (congrArg (· ≫ r) ((e V).apply_symm_apply l))).symm

end LanglandsSpectral

end
