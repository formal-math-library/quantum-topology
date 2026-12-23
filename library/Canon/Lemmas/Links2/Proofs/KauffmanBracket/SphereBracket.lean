import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.Lemmas.Links2.Proofs.BHMV.SpanSpace
import Canon.Lemmas.Links2.Proofs.Skein.SkeinModule
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.KnotSphereValue
import Canon.Published2.KauffmanBracket.Space

/-!
# The Kauffman bracket on the skein module of the 3-sphere

`Canon.Skein.SpaceBracket.sphereBracket` moves a skein of the 3-sphere to `ℝ³` and takes its
bracket there.  The official `Published2.KauffmanBracket.sphereBracket` is the coordinate in the
basis of the empty link.  They agree under the isomorphism of the two skein modules of the 3-sphere,
over every ring and for every unit.

## Main results

* `Published2.Links.KauffmanBracket.sphereBracket_eq`: the linear forms.
* `Published2.Links.KauffmanBracket.ofOther_sphere`: the orientations of the 3-sphere.
-/

open Set
open Skein.OtherBridge
open scoped Manifold

noncomputable section

namespace Published2.Links.KauffmanBracket

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The two standard orientations of the 3-sphere agree. -/
theorem ofOther_sphere : Manifold.Orientation.ofOther (Canon.ManifoldOrientation.sphere 3) =
    Manifold.sphereOrientation 3 := by
  rw [← Manifold.toOther_sphereOrientation, Manifold.Orientation.ofOther_toOther]

/-- The bracket of the proofs is `1` on the empty link of the 3-sphere. -/
theorem sphereBracket_emptyLink : Canon.Skein.SpaceBracket.sphereBracket A
    (Canon.SkeinModule.mk (.sphere 3) R A (Canon.FramedLink.emptyLink _ _)) = 1 := by
  rw [← Canon.Skein.SpaceBracket.spaceBracket_empty A,
    ← Canon.Skein.SpaceBracket.sphereBracket_map]
  refine congrArg _ (Eq.trans ?_ (Canon.SkeinModule.map_mk _ _ _ _).symm)
  exact Canon.SkeinModule.mk_eq_mk_of_isIsotopic (Canon.FramedLink.isIsotopic_of_support_eq
    ((iUnion_eq_empty.2 fun i => i.elim0).trans (iUnion_eq_empty.2 fun i => i.elim0).symm))

/-- **The two Kauffman brackets on the skein module of the 3-sphere agree**, under the isomorphism
of its two skein modules. -/
theorem sphereBracket_eq (x : Canon.SkeinModule (Canon.ManifoldOrientation.sphere 3) R A) :
    Published2.KauffmanBracket.sphereBracket (.ofOther (.sphere 3)) A
      (SkeinModule.moduleEquiv (.ofOther (.sphere 3)) finrank_euclideanSpace_fin R A x) =
    Canon.Skein.SpaceBracket.sphereBracket A x := by
  let o := Manifold.Orientation.ofOther (Canon.ManifoldOrientation.sphere 3)
  let e : Canon.SkeinModule (.sphere 3) R A ≃ₗ[R] Skein.SkeinModule o R A :=
    SkeinModule.moduleEquiv o finrank_euclideanSpace_fin R A
  have h₀ : e (Canon.SkeinModule.mk (.sphere 3) R A (Canon.FramedLink.emptyLink _ _)) =
      Skein.SkeinModule.mk o R A ∅ := by
    rw [show e = _ from SkeinModule.moduleEquiv_eq o finrank_euclideanSpace_fin R A]
    exact skeinModuleEquiv_mk o finrank_euclideanSpace_fin R A _ _ BHMV.thickens_empty.linkClass_eq
  obtain ⟨r, hr⟩ :=
    (Published2.KauffmanBracket.bijective_toSpanSingleton_mk_empty_sphere o A).2 (e x)
  have hx : x = r • Canon.SkeinModule.mk (.sphere 3) R A (Canon.FramedLink.emptyLink _ _) :=
    e.injective (by rw [map_smul, h₀, ← hr, LinearMap.toSpanSingleton_apply])
  have hv : Canon.Skein.SpaceBracket.sphereBracket A x = r := by
    rw [hx, map_smul, sphereBracket_emptyLink, smul_eq_mul, mul_one]
  rw [hv]
  exact (LinearEquiv.symm_apply_eq _).2 hr.symm

end Published2.Links.KauffmanBracket

end
