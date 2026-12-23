/-
Labellings of path classes and of the points of a universal covering.
-/
import Canon.Lemmas.Links2.DualSystem.Lift
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Labelling

/-!
# Labellings of path classes and points of the universal covering

The proofs label the homotopy classes of paths from a base point, the official notions the points of
a universal covering.

## Main definitions

* `Published2.Links.DualSystem.labellingOf`: the labelling given by an equivariant function on the
  points of the covering that is locally constant over a subset.
-/

noncomputable section

open Filter Hyperbolic Topology

namespace Published2.Links.DualSystem

variable {X : Type*} [TopologicalSpace X] {U : UniversalCovering X} (e₀ : U.E)

variable {V : Type*} {act : FundamentalGroup X (U.proj e₀) → V → V} {W : Set X}

/-- A labelling does not see a change of the name of the end point. -/
theorem labelling_cast (L : Canon.Labelling act W) {x y : X} (h : y = x) (hx : x ∈ W)
    (p : Path.Homotopic.Quotient (U.proj e₀) x) :
    L.toFun y (h ▸ hx) (p.cast rfl h) = L.toFun x hx p := by
  subst h
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

/-- Points of the covering joined by a path over the subset have the same label. -/
theorem labelling_eq_of_path (L : Canon.Labelling act W) {e e' : U.E} (γ : Path e e')
    (hγ : ∀ t, U.proj (γ t) ∈ W) (he : U.proj e ∈ W) (he' : U.proj e' ∈ W) :
    L.toFun _ he' (pathClass U e₀ e') = L.toFun _ he (pathClass U e₀ e) := by
  have h := pathClass_trans U e₀ γ rfl rfl (γ.map (isCoveringMap_proj U).continuous) fun _ => rfl
  rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl] at h
  rw [h]
  exact L.map_path _ _ _ _ _ _ hγ

/-- A covering transformation moves the label by the inverse of its loop. -/
theorem labelling_smul (L : Canon.Labelling act W) (g : U.Γ) {e : U.E} (he : U.proj e ∈ W)
    (he' : U.proj (g • e) ∈ W) :
    L.toFun _ he' (pathClass U e₀ (g • e)) =
      act (loopClass U e₀ g)⁻¹ (L.toFun _ he (pathClass U e₀ e)) := by
  rw [← L.map_loop, ← pathClass_smul]
  exact (labelling_cast e₀ L (proj_smul U g e).symm he' _).symm

variable (U act) in
/-- An equivariant function on the points of the covering that is locally constant over a subset
labels the subset. -/
def labellingOf (ℓ : U.E → V)
    (hℓ : ∀ (g : U.Γ) (x : U.E), U.proj x ∈ W → ℓ (g • x) = act (loopClass U e₀ g)⁻¹ (ℓ x))
    (hc : ∀ x, U.proj x ∈ W → ∀ᶠ y in 𝓝[U.proj ⁻¹' W] x, ℓ y = ℓ x) : Canon.Labelling act W where
  toFun _ _ p := ℓ (endPoint U e₀ p)
  map_loop x hx g p := by
    obtain ⟨γ, rfl, h⟩ := exists_loopClass_eq U e₀ g
    rw [h, hℓ _ _ (by rwa [proj_endPoint])]
  map_path x y hx hy p η hη := by
    have h0 : η 0 = U.proj (endPoint U e₀ p) := η.source.trans (proj_endPoint U e₀ p).symm
    let Γ := (isCoveringMap_proj U).liftPath η _ h0
    have hΓ : ∀ t, η t = U.proj (Γ t) := fun t =>
      (congrFun ((isCoveringMap_proj U).liftPath_lifts η _ h0) t).symm
    have hΓ0 : Γ 0 = endPoint U e₀ p := (isCoveringMap_proj U).liftPath_zero η _ h0
    rw [endPoint_trans U e₀ p ⟨Γ, hΓ0, rfl⟩ η hΓ, ← hΓ0]
    refine eq_of_forall_eventually_eq (f := fun t => ℓ (Γ t)) isPreconnected_univ (fun t _ => ?_)
      (Set.mem_univ _) (Set.mem_univ _)
    rw [nhdsWithin_univ]
    exact (tendsto_nhdsWithin_iff.2 ⟨Γ.continuous.continuousAt, .of_forall fun s => by
      show U.proj (Γ s) ∈ W
      exact hΓ s ▸ hη s⟩).eventually (hc (Γ t) (hΓ t ▸ hη t))

end Published2.Links.DualSystem
