/-
Isomorphisms of oriented cobordisms: the identity, inverses and composites.
-/
import Canon.AlgebraicTopology.InstantonFloer.Functor
import Canon.Lemmas.HQFT.OrientationPreserving

/-!
# Isomorphisms of oriented cobordisms

An isomorphism of oriented cobordisms between the same ends (`InstantonFloer.OrientedCobordism.Iso`)
is an orientation-preserving diffeomorphism of the manifolds that commutes with the
identifications of the ends.

* `InstantonFloer.OrientedCobordism.Iso.refl`: the identity.
* `InstantonFloer.OrientedCobordism.Iso.symm`: the inverse of an isomorphism.
* `InstantonFloer.OrientedCobordism.Iso.trans`: the composite of two isomorphisms.
* `InstantonFloer.OrientedCobordism.IsGluing.comp_iso`: a gluing of two oriented cobordisms,
  followed by an isomorphism of the composite, is a gluing onto the isomorphic cobordism.
* `InstantonFloer.Cobordism.IsCylinder.of_iso`: an oriented cobordism isomorphic to a cylinder is
  a cylinder.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace InstantonFloer.OrientedCobordism.Iso

variable {n : ℕ} {Y₁ Y₀ : Type} [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₁]
  [IsManifold (𝓡 n) ∞ Y₁] [TopologicalSpace Y₀] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₀]
  [IsManifold (𝓡 n) ∞ Y₀] {o₁ : HQFT.ManifoldOrientation (𝓡 n) Y₁}
  {o₀ : HQFT.ManifoldOrientation (𝓡 n) Y₀}

/-- The identity of an oriented cobordism, as an isomorphism. -/
def refl (c : OrientedCobordism n o₁ o₀) : c.Iso c where
  toDiffeomorph := Diffeomorph.refl _ _ _
  isPreserving := HQFT.ManifoldOrientation.isPreserving_id c.orientation
  comp_incl _ := rfl

/-- The inverse of an isomorphism of oriented cobordisms. -/
def symm {c c' : OrientedCobordism n o₁ o₀} (ψ : c.Iso c') : c'.Iso c where
  toDiffeomorph := ψ.toDiffeomorph.symm
  isPreserving := ψ.isPreserving.symm (by simp) ψ.toDiffeomorph
  comp_incl y := by
    rw [← ψ.comp_incl y]
    exact ψ.toDiffeomorph.symm_apply_apply _

/-- The composite of two isomorphisms of oriented cobordisms. -/
def trans {c c' c'' : OrientedCobordism n o₁ o₀} (ψ : c.Iso c') (ψ' : c'.Iso c'') : c.Iso c'' where
  toDiffeomorph := ψ.toDiffeomorph.trans ψ'.toDiffeomorph
  isPreserving := ψ'.isPreserving.comp ψ.isPreserving
    (fun w => ψ'.toDiffeomorph.mdifferentiable (by simp) w)
    (fun w => ψ.toDiffeomorph.mdifferentiable (by simp) w)
  comp_incl y := by
    change ψ'.toDiffeomorph (ψ.toDiffeomorph (c.incl y)) = c''.incl y
    rw [ψ.comp_incl, ψ'.comp_incl]

end InstantonFloer.OrientedCobordism.Iso

namespace InstantonFloer.OrientedCobordism

variable {n : ℕ} {Y₂ Y₁ Y₀ : Type} [TopologicalSpace Y₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₂] [IsManifold (𝓡 n) ∞ Y₂] [TopologicalSpace Y₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₁] [IsManifold (𝓡 n) ∞ Y₁] [TopologicalSpace Y₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₀] [IsManifold (𝓡 n) ∞ Y₀]
  {o₂ : HQFT.ManifoldOrientation (𝓡 n) Y₂} {o₁ : HQFT.ManifoldOrientation (𝓡 n) Y₁}
  {o₀ : HQFT.ManifoldOrientation (𝓡 n) Y₀}

/-- If an oriented cobordism `c` is glued from `c₁` and `c₂` along the maps `j₁` and `j₂`, every
oriented cobordism isomorphic to `c` is glued from `c₁` and `c₂` along `j₁` and `j₂` followed by
the isomorphism. -/
theorem IsGluing.comp_iso {c₁ : OrientedCobordism n o₂ o₁} {c₂ : OrientedCobordism n o₁ o₀}
    {c c' : OrientedCobordism n o₂ o₀} {j₁ : c₁.W → c.W} {j₂ : c₂.W → c.W}
    (h : c₁.IsGluing c₂ c j₁ j₂) (ψ : c.Iso c') :
    c₁.IsGluing c₂ c' (ψ.toDiffeomorph ∘ j₁) (ψ.toDiffeomorph ∘ j₂) := by
  obtain ⟨he₁, hs₁, hi₁, ho₁, he₂, hs₂, hi₂, ho₂, hcover, hinter, hmid, hin, hout⟩ := h
  have hψd : ∀ w, MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ψ.toDiffeomorph w :=
    fun w => ψ.toDiffeomorph.mdifferentiable (by simp) w
  have hψi : ∀ w, Function.Injective
      (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ψ.toDiffeomorph w) := fun w =>
    (ψ.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) w).injective
  have hd₁ : ∀ x, MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) j₁ x :=
    fun x => (hs₁ x).mdifferentiableAt (by simp)
  have hd₂ : ∀ x, MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) j₂ x :=
    fun x => (hs₂ x).mdifferentiableAt (by simp)
  refine ⟨ψ.toDiffeomorph.toHomeomorph.isClosedEmbedding.comp he₁,
    ψ.toDiffeomorph.contMDiff.comp hs₁, fun x => ?_, ψ.isPreserving.comp ho₁ hψd hd₁,
    ψ.toDiffeomorph.toHomeomorph.isClosedEmbedding.comp he₂,
    ψ.toDiffeomorph.contMDiff.comp hs₂, fun x => ?_, ψ.isPreserving.comp ho₂ hψd hd₂, ?_, ?_,
    fun y => congrArg ψ.toDiffeomorph (hmid y), fun y => ?_, fun y => ?_⟩
  · rw [mfderiv_comp x (hψd (j₁ x)) (hd₁ x)]
    exact (hψi (j₁ x)).comp (hi₁ x)
  · rw [mfderiv_comp x (hψd (j₂ x)) (hd₂ x)]
    exact (hψi (j₂ x)).comp (hi₂ x)
  · rw [range_comp, range_comp, ← image_union, hcover, image_univ]
    exact ψ.toDiffeomorph.surjective.range_eq
  · have hinj : Function.Injective (ψ.toDiffeomorph : c.W → c'.W) := ψ.toDiffeomorph.injective
    rw [range_comp, range_comp, ← image_inter hinj, hinter]
    exact (range_comp ψ.toDiffeomorph fun y => j₁ (c₁.incl (.inr y))).symm
  · change ψ.toDiffeomorph (j₁ (c₁.incl (.inl y))) = c'.incl (.inl y)
    rw [hin, ψ.comp_incl]
  · change ψ.toDiffeomorph (j₂ (c₂.incl (.inr y))) = c'.incl (.inr y)
    rw [hout, ψ.comp_incl]

end InstantonFloer.OrientedCobordism

/-- An oriented cobordism isomorphic to a cylinder is a cylinder: being an identity depends only
on the isomorphism class. -/
theorem InstantonFloer.Cobordism.IsCylinder.of_iso {n : ℕ} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y]
    {o : HQFT.ManifoldOrientation (𝓡 n) Y} {c c' : InstantonFloer.OrientedCobordism n o o}
    {ψ : c.W ≃ₘ⟮𝓡∂ (n + 1), (𝓡 n).prod (𝓡∂ 1)⟯ Y × Icc (0 : ℝ) 1}
    (h : InstantonFloer.Cobordism.IsCylinder c ψ) (χ : c.Iso c') :
    InstantonFloer.Cobordism.IsCylinder c' (χ.toDiffeomorph.symm.trans ψ) := by
  have hswap : ∀ p : Y × Icc (0 : ℝ) 1, MDifferentiableAt ((𝓡 n).prod (𝓡∂ 1))
      ((𝓡∂ 1).prod (𝓡 n)) Prod.swap p := fun p =>
    (contMDiff_snd.prodMk contMDiff_fst).mdifferentiableAt (by simp)
      (n := ∞) (x := p)
  have hF : ∀ w : c.W, MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
      (fun w => (Manifold.ProdOverHalfSpace.ofProd (Prod.swap (ψ w)) :
        InstantonFloer.OrientedCylinder.Space n Y)) w := fun w =>
    (Manifold.ProdOverHalfSpace.hasMFDerivAt_ofProd _).mdifferentiableAt.comp w
      ((hswap _).comp w (ψ.mdifferentiable (by simp) w))
  refine ⟨h.1.comp χ.symm.isPreserving hF
    (fun w => χ.toDiffeomorph.symm.mdifferentiable (by simp) w), fun y => ⟨?_, ?_⟩⟩
  · change ψ (χ.toDiffeomorph.symm (c'.incl (.inl y))) = _
    rw [← χ.comp_incl (.inl y), χ.toDiffeomorph.symm_apply_apply]
    exact (h.2 y).1
  · change ψ (χ.toDiffeomorph.symm (c'.incl (.inr y))) = _
    rw [← χ.comp_incl (.inr y), χ.toDiffeomorph.symm_apply_apply]
    exact (h.2 y).2
