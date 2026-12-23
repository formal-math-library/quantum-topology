/-
Gluings of oriented cobordisms and isomorphisms of the two pieces.
-/
import Canon.Lemmas.InstantonFloer.CobordismIso

/-!
# Gluings of oriented cobordisms and isomorphisms of the pieces

A gluing of two oriented cobordisms (`InstantonFloer.OrientedCobordism.IsGluing`) stays a gluing
when one of the two pieces is replaced by an isomorphic oriented cobordism: the gluing map of
that piece is preceded by the isomorphism.  Together with
`InstantonFloer.OrientedCobordism.IsGluing.comp_iso`, this says that being a composite is a
property of the isomorphism classes of the three cobordisms.

* `InstantonFloer.OrientedCobordism.IsGluing.iso_comp_left`: the first piece replaced.
* `InstantonFloer.OrientedCobordism.IsGluing.iso_comp_right`: the second piece replaced.
* `InstantonFloer.OrientedCobordism.IsGluing.exists_of_iso`: all three cobordisms replaced.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace InstantonFloer.OrientedCobordism

variable {n : ℕ} {Y₂ Y₁ Y₀ : Type} [TopologicalSpace Y₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₂] [IsManifold (𝓡 n) ∞ Y₂] [TopologicalSpace Y₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₁] [IsManifold (𝓡 n) ∞ Y₁] [TopologicalSpace Y₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₀] [IsManifold (𝓡 n) ∞ Y₀]
  {o₂ : HQFT.ManifoldOrientation (𝓡 n) Y₂} {o₁ : HQFT.ManifoldOrientation (𝓡 n) Y₁}
  {o₀ : HQFT.ManifoldOrientation (𝓡 n) Y₀}

/-- If an oriented cobordism `c` is glued from `c₁` and `c₂` along the maps `j₁` and `j₂`, and
`c₁'` is isomorphic to `c₁`, then `c` is glued from `c₁'` and `c₂` along the isomorphism followed
by `j₁`, and `j₂`. -/
theorem IsGluing.iso_comp_left {c₁ c₁' : OrientedCobordism n o₂ o₁}
    {c₂ : OrientedCobordism n o₁ o₀} {c : OrientedCobordism n o₂ o₀} {j₁ : c₁.W → c.W}
    {j₂ : c₂.W → c.W} (h : c₁.IsGluing c₂ c j₁ j₂) (φ : c₁'.Iso c₁) :
    c₁'.IsGluing c₂ c (j₁ ∘ φ.toDiffeomorph) j₂ := by
  obtain ⟨he₁, hs₁, hi₁, ho₁, he₂, hs₂, hi₂, ho₂, hcover, hinter, hmid, hin, hout⟩ := h
  have hφd : ∀ w, MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) φ.toDiffeomorph w :=
    fun w => φ.toDiffeomorph.mdifferentiable (by simp) w
  have hφi : ∀ w, Function.Injective
      (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) φ.toDiffeomorph w) := fun w =>
    (φ.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) w).injective
  have hd₁ : ∀ x, MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) j₁ x :=
    fun x => (hs₁ x).mdifferentiableAt (by simp)
  have hrange : range (j₁ ∘ φ.toDiffeomorph) = range j₁ :=
    φ.toDiffeomorph.surjective.range_comp j₁
  have hend : ∀ y, (j₁ ∘ φ.toDiffeomorph) (c₁'.incl y) = j₁ (c₁.incl y) := fun y =>
    congrArg j₁ (φ.comp_incl y)
  refine ⟨he₁.comp φ.toDiffeomorph.toHomeomorph.isClosedEmbedding,
    hs₁.comp φ.toDiffeomorph.contMDiff, fun x => ?_, ho₁.comp φ.isPreserving hd₁ hφd,
    he₂, hs₂, hi₂, ho₂, ?_, ?_, fun y => (hend _).trans (hmid y),
    fun y => (hend _).trans (hin y), hout⟩
  · rw [mfderiv_comp x (hd₁ (φ.toDiffeomorph x)) (hφd x)]
    exact (hi₁ (φ.toDiffeomorph x)).comp (hφi x)
  · rw [hrange, hcover]
  · rw [hrange, hinter]
    exact congrArg range (funext fun y => (hend _).symm)

/-- If an oriented cobordism `c` is glued from `c₁` and `c₂` along the maps `j₁` and `j₂`, and
`c₂'` is isomorphic to `c₂`, then `c` is glued from `c₁` and `c₂'` along `j₁`, and the
isomorphism followed by `j₂`. -/
theorem IsGluing.iso_comp_right {c₁ : OrientedCobordism n o₂ o₁}
    {c₂ c₂' : OrientedCobordism n o₁ o₀} {c : OrientedCobordism n o₂ o₀} {j₁ : c₁.W → c.W}
    {j₂ : c₂.W → c.W} (h : c₁.IsGluing c₂ c j₁ j₂) (φ : c₂'.Iso c₂) :
    c₁.IsGluing c₂' c j₁ (j₂ ∘ φ.toDiffeomorph) := by
  obtain ⟨he₁, hs₁, hi₁, ho₁, he₂, hs₂, hi₂, ho₂, hcover, hinter, hmid, hin, hout⟩ := h
  have hφd : ∀ w, MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) φ.toDiffeomorph w :=
    fun w => φ.toDiffeomorph.mdifferentiable (by simp) w
  have hφi : ∀ w, Function.Injective
      (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) φ.toDiffeomorph w) := fun w =>
    (φ.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) w).injective
  have hd₂ : ∀ x, MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) j₂ x :=
    fun x => (hs₂ x).mdifferentiableAt (by simp)
  have hrange : range (j₂ ∘ φ.toDiffeomorph) = range j₂ :=
    φ.toDiffeomorph.surjective.range_comp j₂
  have hend : ∀ y, (j₂ ∘ φ.toDiffeomorph) (c₂'.incl y) = j₂ (c₂.incl y) := fun y =>
    congrArg j₂ (φ.comp_incl y)
  refine ⟨he₁, hs₁, hi₁, ho₁, he₂.comp φ.toDiffeomorph.toHomeomorph.isClosedEmbedding,
    hs₂.comp φ.toDiffeomorph.contMDiff, fun x => ?_, ho₂.comp φ.isPreserving hd₂ hφd, ?_, ?_,
    fun y => (hmid y).trans (hend _).symm, hin, fun y => (hend _).trans (hout y)⟩
  · rw [mfderiv_comp x (hd₂ (φ.toDiffeomorph x)) (hφd x)]
    exact (hi₂ (φ.toDiffeomorph x)).comp (hφi x)
  · rw [hrange, hcover]
  · rw [hrange, hinter]

/-- **Being a composite is a property of isomorphism classes.**  If an oriented cobordism `c` is
a composite of `c₁` and `c₂`, every oriented cobordism isomorphic to `c` is a composite of every
pair of oriented cobordisms isomorphic to `c₁` and to `c₂`. -/
theorem IsGluing.exists_of_iso {c₁ c₁' : OrientedCobordism n o₂ o₁}
    {c₂ c₂' : OrientedCobordism n o₁ o₀} {c c' : OrientedCobordism n o₂ o₀} {j₁ : c₁.W → c.W}
    {j₂ : c₂.W → c.W} (h : c₁.IsGluing c₂ c j₁ j₂) (φ₁ : c₁'.Iso c₁) (φ₂ : c₂'.Iso c₂)
    (ψ : c.Iso c') :
    c₁'.IsGluing c₂' c' (ψ.toDiffeomorph ∘ j₁ ∘ φ₁.toDiffeomorph)
      (ψ.toDiffeomorph ∘ j₂ ∘ φ₂.toDiffeomorph) :=
  ((h.iso_comp_left φ₁).iso_comp_right φ₂).comp_iso ψ

end InstantonFloer.OrientedCobordism
