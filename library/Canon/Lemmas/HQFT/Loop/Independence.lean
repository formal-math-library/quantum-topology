/-
The module of a circle X-manifold depends only on the class of its loop.
-/
import Canon.Lemmas.HQFT.Loop.AnnulusGluing
import Canon.Lemmas.HQFT.Loop.Descend
import Canon.Lemmas.HQFT.Loop.ParamDiffeo
import Canon.Lemmas.HQFT.Loop.ParamPull
import Canon.Lemmas.HQFT.Loop.StdClass

/-!
# The module of a circle depends only on the class of its loop

For a homotopy quantum field theory `H` in dimension `1 + 1`, two circle X-manifolds whose loops
have one class in the fundamental group of the target have isomorphic modules. A homotopy between
the loops is a map of the annulus, so an X-cobordism between the circles; glued to the annulus
of the reversed homotopy it is a cylinder, whose homomorphism is invertible.

## Main statements

* `HQFT.Model.injective_surjective_τ_annulusX`: for two annuli that glue to a cylinder, the
  homomorphism of the first is injective and that of the second is surjective.
* `HQFT.Model.nonempty_linearEquiv_of_loopClass_eq`: circle X-manifolds whose loops have one
  class have isomorphic modules.
* `HQFT.Model.loopClass_eq_loopClass`: the class of the loop of a circle X-manifold does not
  depend on the parametrisation.
* `HQFT.Model.exists_circleParam_loopClass_eq`: every class is the class of a circle X-manifold.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace HQFT.Model

open Canon.Models.Annulus Bordism.HQFTBridge FundamentalGroup

universe v w

variable {X : Type v} [TopologicalSpace X] {x : X} {K : Type w} [CommRing K]

/-- Let `F` be a map of the annulus from `g₀` to `g₁` and `F'` one from `g₁` back to `g₀`, both
constant over the base point. Glued, the two annuli are a cylinder over the circle with map `g₀`,
whose homomorphism is invertible; so the homomorphism of the first annulus is injective and that
of the second is surjective. -/
theorem injective_surjective_τ_annulusX (H : HQFT.{0} X x 1 K) {g₀ g₁ : C(Circ, X)}
    (hg₀ : g₀ 0 = x) (F F' : C(Ann, X)) (k₀ : ∀ θ, F (θ, 0) = g₀ θ)
    (k₁ : ∀ θ, F (θ, 1) = g₁ θ) (kb : ∀ t, F (0, t) = x) (k₀' : ∀ θ, F' (θ, 0) = g₁ θ)
    (k₁' : ∀ θ, F' (θ, 1) = g₀ θ) (kb' : ∀ t, F' (0, t) = x) :
    Function.Injective (H.τ (annulusX F (kb 0) (kb 1))) ∧
      Function.Surjective (H.τ (annulusX F' (kb' 0) (kb' 1))) := by
  let f : (annulusX F (kb 0) (kb 1)).xBase₁.XHomeomorph (annulusX F' (kb' 0) (kb' 1)).xBase₀ :=
    { toDiffeomorph := Diffeomorph.refl (𝓡 1) Circ ∞
      isPreserving := oddRowCircOrientation.isPreserving_id
      image_basepoints := image_id _
      charMap_comp := fun θ => (k₀' θ).trans (k₁ θ).symm }
  obtain ⟨G, c₀, c₁, hG₀, hG₁, hGb, ⟨Gl⟩⟩ := exists_gluing_annulusX F F' (kb 0) (kb 1) (kb' 0)
    (kb' 1) (fun θ => (k₁ θ).trans (k₀' θ).symm) f (fun θ => rfl)
  let C : (circleX g₀ hg₀).Cylinder (annulusX G c₀ c₁) :=
    { toDiffeomorph := prdDiffeo
      base₀ := circleToBase₀ fun θ => (hG₀ θ).trans (k₀ θ)
      base₁ := circleToBase₁ fun θ => (hG₁ θ).trans (k₁' θ)
      zero := fun _ => rfl
      one := fun _ => rfl
      charMap_basepoint := fun p hp t => by
        rw [show p = (0 : Circ) from hp]
        exact hGb kb kb' t }
  have h1 := H.τ_cylinder C
  have h2 := H.τ_gluing f Gl
  have hW : Function.Bijective (H.τ (annulusX G c₀ c₁)) := by
    have : ⇑(H.τ (annulusX G c₀ c₁)) = ⇑(H.act C.base₁) ∘ ⇑(H.act C.base₀).symm := by
      funext v
      have := LinearMap.congr_fun h1 ((H.act C.base₀).symm v)
      simpa using this
    rw [this]
    exact (H.act C.base₁).bijective.comp (H.act C.base₀).symm.bijective
  have h3 : Function.Bijective ((H.act Gl.base₁).toLinearMap ∘ₗ
      H.τ (annulusX F' (kb' 0) (kb' 1)) ∘ₗ (H.act f).toLinearMap ∘ₗ
        H.τ (annulusX F (kb 0) (kb 1))) := by
    rw [← h2]
    exact hW.comp (H.act Gl.base₀).bijective
  constructor
  · intro a b hab
    apply h3.injective
    show H.act Gl.base₁ (H.τ _ (H.act f (H.τ _ a))) = H.act Gl.base₁ (H.τ _ (H.act f (H.τ _ b)))
    rw [hab]
  · intro y
    obtain ⟨v, hv⟩ := h3.surjective (H.act Gl.base₁ y)
    exact ⟨H.act f (H.τ _ v), (H.act Gl.base₁).injective hv⟩

/-- Two standard circles whose maps draw loops of one class have isomorphic modules: the
homomorphism of the annulus of a homotopy between the loops is an isomorphism. -/
theorem nonempty_linearEquiv_circleX (H : HQFT.{0} X x 1 K) (g₀ g₁ : C(Circ, X)) (hg₀ : g₀ 0 = x)
    (hg₁ : g₁ 0 = x) (h : Concat.mk (stdLoop g₀ hg₀) = Concat.mk (stdLoop g₁ hg₁)) :
    Nonempty (H.space (circleX g₀ hg₀) ≃ₗ[K] H.space (circleX g₁ hg₁)) := by
  have hh := mk_eq_mk_iff.1 h
  obtain ⟨F, k₀, k₁, kb⟩ := exists_annMap_of_homotopic g₀ g₁ hg₀ hg₁ hh
  obtain ⟨F', k₀', k₁', kb'⟩ := exists_annMap_of_homotopic g₁ g₀ hg₁ hg₀ hh.symm
  have hi := (injective_surjective_τ_annulusX H hg₀ F F' k₀ k₁ kb k₀' k₁' kb').1
  have hs := (injective_surjective_τ_annulusX H hg₁ F' F k₀' k₁' kb' k₀ k₁ kb).2
  exact ⟨(H.act (circleToBase₀ k₀)).trans ((LinearEquiv.ofBijective _ ⟨hi, hs⟩).trans
    (H.act (circleToBase₁ k₁)).symm)⟩

/-- Two circle X-manifolds whose loops have one class have isomorphic modules, for every
homotopy quantum field theory in dimension `1 + 1`. -/
theorem nonempty_linearEquiv_of_loopClass_eq (H : HQFT.{0} X x 1 K) {M N : XManifold.{0} X x 1}
    (c : M.CircleParam) (d : N.CircleParam) (h : c.loopClass = d.loopClass) :
    Nonempty (H.space M ≃ₗ[K] H.space N) := by
  obtain ⟨g, hg, e, he⟩ := exists_xHomeomorph_circleX c
  obtain ⟨g', hg', e', he'⟩ := exists_xHomeomorph_circleX d
  have hc : c.loopClass = Concat.mk (stdLoop g hg) :=
    loopClass_eq_mk c _ fun s =>
      (congrArg M.charMap (he s).symm).trans (e.charMap_comp ((s : ℝ) : Circ))
  have hd : d.loopClass = Concat.mk (stdLoop g' hg') :=
    loopClass_eq_mk d _ fun s =>
      (congrArg N.charMap (he' s).symm).trans (e'.charMap_comp ((s : ℝ) : Circ))
  obtain ⟨i⟩ := nonempty_linearEquiv_circleX H g g' hg hg' (by rw [← hc, ← hd, h])
  exact ⟨(H.act e).symm.trans (i.trans (H.act e'))⟩

/-- The class of the loop of a circle X-manifold does not depend on the oriented based
parametrisation. -/
theorem loopClass_eq_loopClass {M : XManifold.{0} X x 1} (c c' : M.CircleParam) :
    c.loopClass = c'.loopClass := by
  obtain ⟨g, hg, e, he⟩ := exists_xHomeomorph_circleX c
  obtain ⟨c'', hc''⟩ := exists_circleParam_comp e c'
  have hc : c.loopClass = Concat.mk (stdLoop g hg) :=
    loopClass_eq_mk c _ fun s =>
      (congrArg M.charMap (he s).symm).trans (e.charMap_comp ((s : ℝ) : Circ))
  have h'' : c'.loopClass = c''.loopClass :=
    congrArg Concat.mk (Path.ext (funext fun s =>
      (congrArg M.charMap (hc'' s).symm).trans (e.charMap_comp (c''.toFun s))))
  rw [hc, h'', loopClass_eq_of_circleX]

/-- Every class in the fundamental group of the target is the class of the loop of a circle
X-manifold. -/
theorem exists_circleParam_loopClass_eq (α : Concat X x) :
    ∃ (M : XManifold.{0} X x 1) (c : M.CircleParam), c.loopClass = α := by
  obtain ⟨γ, rfl⟩ : ∃ γ : Path x x, Concat.mk γ = α := by
    obtain ⟨q, hq⟩ := MulOpposite.op_surjective α
    obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath q)
    exact ⟨γ, by rw [← hq]; exact congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath hγ)⟩
  obtain ⟨g, hg, h⟩ := exists_stdLoop_eq γ
  exact ⟨circleX g hg, stdParam g hg, by rw [loopClass_stdParam, h]⟩

end HQFT.Model

end
