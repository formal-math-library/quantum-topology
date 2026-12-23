/-
The fibres of the bundle of the spaces `H¹` of the pulled back tangent bundle of the sphere.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AssemblyFormAction
import Canon.Lemmas.GromovWitten.FixedMaps.FormNaturality
import Canon.Lemmas.GromovWitten.FixedMaps.SectionBundle

/-!
# The obstructions of an assembled map in the directions of the sphere

Let `f` be a stable map from a curve `C` to the sphere that is put together along a numbered graph.
The tangent bundle of the sphere is `O(2)`.  The space `H¹(C, f^*O(2))` is the sum of the spaces
`H¹(C_v, 𝒪)` of the curves at the vertices, so it is the fibre of `tangentObstruction`.

## Main definition

* `GromovWitten.FixedMaps.IsAssembly.tangentEquiv`.

## Main results

* `GromovWitten.FixedMaps.IsAssembly.tangentEquiv_obstructionAction`: the action of the torus.
* `GromovWitten.FixedMaps.IsAssembly.map_tangentEquiv`: isomorphisms of maps.
-/

open Function Set RiemannSurface GromovWitten.TorusKnotBrane
open StableMappingClass.Moduli (IsNodalIso)
open scoped Manifold OnePoint

noncomputable section

namespace GromovWitten.FixedMaps.IsAssembly

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v)} {f : StableMap g (h + n) d}
  {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier}
  {t : ℂ} {ξ : atlas ℂ f.curve.carrier → ℂ → ℂ}

/-- The torus multiplies the restriction to the curve of a vertex by a weight. -/
theorem regularCoordinates_formAction (hA : IsAssembly Γ m C f i j) {l : ℤ} (hl : e = 0 ∨ l < 0)
    (hξ : IsTorusField f.curve.node f.toFun t ξ)
    (h0 : ∀ (e : atlas ℂ f.curve.carrier) z, (∀ k, e.1.symm z ∉ range (j k)) → ξ e z = 0) (w : ℂ)
    (θ : lineForms f.curve.node f.toFun l) (v : CurveVertex Γ m) :
    hA.regularCoordinates hl (formAction f.mdifferentiable f.toFun_node hξ w l θ) v =
      frameWeight t w l v.1.isRight • hA.regularCoordinates hl θ v := by
  refine toPoleForms_injective
    ((toFinite (endMarks Γ m v.1 (numPoints Γ m v.1) : Set _)).image (C v).mark) ?_
  rw [map_smul, toPoleForms_regularCoordinates, toPoleForms_regularCoordinates]
  exact hA.vertexForm_formAction hξ w θ v.2 fun E z ⟨x, hx⟩ => h0 E z fun k ⟨y, hy⟩ =>
    hA.curve_ne_cover v.2 x k y (hx.trans hy.symm)

/-- The regular differentials with values in `f^*O(-2)` are those of the curves at the vertices. -/
def regularEquiv (hA : IsAssembly Γ m C f i j) : lineForms f.curve.node f.toFun (-2) ≃ₗ[ℂ]
    ∀ v : CurveVertex Γ m, regularOneForms (C v).node :=
  .ofBijective _ (hA.bijective_regularCoordinates (.inr (by norm_num)))

/-- **The space `H¹(C, f^*O(2))`**, the dual of that of the regular differentials with values in
`f^*O(-2)`, as the fibre of `tangentObstruction`. -/
def tangentEquiv (hA : IsAssembly Γ m C f i j) (t : ℂ) :
    Module.Dual ℂ (lineForms f.curve.node f.toFun (-2)) ≃ₗ[ℂ] (tangentObstruction Γ m t).fibre C :=
  hA.regularEquiv.symm.dualMap ≪≫ₗ (LinearMap.lsum ℂ _ ℂ).symm ≪≫ₗ
    { toFun := fun q x => q x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun q v => q ⟨v, ()⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The torus acts on `H¹(C, f^*O(2))` as on the fibre. -/
theorem tangentEquiv_obstructionAction (hA : IsAssembly Γ m C f i j)
    (hξ : IsTorusField f.curve.node f.toFun t ξ)
    (h0 : ∀ (e : atlas ℂ f.curve.carrier) z, (∀ k, e.1.symm z ∉ range (j k)) → ξ e z = 0)
    (φ : Module.Dual ℂ (lineForms f.curve.node f.toFun (-2))) :
    hA.tangentEquiv t (obstructionAction f.mdifferentiable f.toFun_node hξ t 2 φ) =
      (tangentObstruction Γ m t).torusAction C (hA.tangentEquiv t φ) := by
  have key (v : CurveVertex Γ m) : obstructionAction f.mdifferentiable f.toFun_node hξ t 2 φ ∘ₗ
      hA.regularEquiv.symm.toLinearMap ∘ₗ LinearMap.single ℂ _ v =
        frameWeight t t 2 v.1.isRight • φ ∘ₗ hA.regularEquiv.symm.toLinearMap ∘ₗ
          LinearMap.single ℂ _ v := by
    refine LinearMap.ext fun ω => ?_
    set θ := hA.regularEquiv.symm (Pi.single v ω) with hθ
    have h1 : formAction f.mdifferentiable f.toFun_node hξ (-t) (-2) θ =
        -(frameWeight t t 2 v.1.isRight) • θ := by
      refine hA.regularEquiv.injective (funext fun v' => ?_)
      refine (hA.regularCoordinates_formAction (.inr (by norm_num)) hξ h0 (-t) θ v').trans ?_
      change frameWeight t (-t) (-2) v'.1.isRight • hA.regularEquiv θ v' = _
      rw [map_smul, hθ, LinearEquiv.apply_symm_apply, Pi.smul_apply]
      obtain rfl | hv := eq_or_ne v' v
      · congr 1
        rw [frameWeight, frameWeight]
        split_ifs <;> push_cast <;> ring
      · rw [Pi.single_eq_of_ne hv, smul_zero, smul_zero]
    change -φ (formAction f.mdifferentiable f.toFun_node hξ (-t) (-2) θ) = _ * φ θ
    rw [h1, map_smul, smul_eq_mul, neg_mul, neg_neg]
  exact funext fun x => key x.1

/-- **Isomorphisms of assembled maps** act on `H¹(C, f^*O(2))` as on the fibres. -/
theorem map_tangentEquiv {C' : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v)}
    {f' : StableMap g (h + n) d} {i' : ∀ v, (C' v).carrier → f'.curve.carrier}
    {j' : Fin e → OnePoint ℂ → f'.curve.carrier} (hA : IsAssembly Γ m C f i j)
    (hA' : IsAssembly Γ m C' f' i' j') (t : ℂ) {H : Biholomorph f.curve.carrier f'.curve.carrier}
    (hH : f.IsIso f' H) {φ : ∀ v, Biholomorph (C v).carrier (C' v).carrier}
    (hφ : ∀ v, IsNodalIso (C v) (C' v) (φ v))
    (hi : ∀ v, ¬ IsPoint Γ m v → ∀ x, H.toEquiv (i v x) = i' v ((φ v).toEquiv x))
    (ψ : Module.Dual ℂ (lineForms f.curve.node f.toFun (-2))) :
    (tangentObstruction Γ m t).map φ hφ (hA.tangentEquiv t ψ) =
      hA'.tangentEquiv t ((hH.pullForms (-2)).dualMap ψ) := by
  refine funext fun x => LinearMap.ext (M := regularOneForms (C' x.1).node) fun ω => congrArg ψ ?_
  refine hA.regularEquiv.injective ((hA.regularEquiv.apply_symm_apply _).trans ?_)
  funext v
  refine (regularMap (φ v.1) (hφ v.1)).injective (Eq.trans ?_ (hA.regularCoordinates_pullForms hA'
    (.inr (by norm_num)) hH (hφ v.1) (hi v.1 v.2) _).symm)
  refine Eq.trans ?_ (congrFun (hA'.regularEquiv.apply_symm_apply (Pi.single x.1 ω)) v).symm
  let R (v : CurveVertex Γ m) : regularOneForms (C v).node ≃ₗ[ℂ] regularOneForms (C' v).node :=
    regularMap (φ v.1) (hφ v.1)
  refine (Pi.apply_single (fun v => R v) (fun v => map_zero (R v)) x.1 ((R x.1).symm ω) v).trans ?_
  rw [LinearEquiv.apply_symm_apply]

end GromovWitten.FixedMaps.IsAssembly
