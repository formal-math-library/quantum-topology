/-
Drillings as open embeddings.
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Published3.Manifold3.Drilling

/-!
# Drillings as open embeddings

A manifold `E` is drilled from `M` along a framed link when it is embedded in `M` onto the
complement of the link, with the ends in their places.

## Main definitions

* `Published3.TorusEndedManifold.FramedLink.incl`: the inclusion of the drilled manifold.
* `Published3.TorusEndedManifold.Drilling.ofEmbedding`: the drilling given by an embedding.
-/

open Filter Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.TorusEndedManifold

universe u v w x

variable {ι : Type v} {M : TorusEndedManifold.{u} ι} {n : ℕ} (F : M.FramedLink n)

/-- The inclusion of the drilled manifold in the manifold. -/
def FramedLink.incl (y : F.drill.carrier) : M.carrier :=
  (y : F.link.complement).1

theorem FramedLink.isLocalDiffeomorph_incl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ F.incl :=
  Manifold.isLocalDiffeomorph_subtype_val F.link.complement

theorem FramedLink.preserves_incl : F.drill.orientation.Preserves M.orientation F.incl :=
  M.orientation.restrictOpens_preserves F.link.complement

/-- The ends of the drilled manifold, as ends of the complement of the link in `M`. -/
theorem FramedLink.incl_torusEnd (x : Fin n ⊕ ι) (p : (Circle × Circle) × ℝ) :
    F.incl (F.drill.torusEnd x p) = F.endMap x (raise F.height p) :=
  rfl

/-- In the drilled manifold the height of a point of an end is the logarithm of its height over the
solid tori. -/
theorem FramedLink.incl_torusEnd_log (x : Fin n ⊕ ι) {q : Circle × Circle} {t : ℝ}
    (ht : F.height < t) : F.incl (F.drill.torusEnd x (q, Real.log (t - F.height))) =
      F.endMap x (q, t) :=
  congrArg (F.endMap x) (raise_log (p := (q, t)) ht)

variable {F} {κ : Type w} {E : TorusEndedManifold.{x} κ}

/-- An open embedding onto the complement of the link which preserves the orientation and takes
ends to ends is a drilling. -/
def Drilling.ofEmbedding (f : E.carrier → M.carrier) (hinj : Function.Injective f)
    (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f) (ho : E.orientation.Preserves M.orientation f)
    (hr : range f = F.link.carrierᶜ) (e : Fin n ⊕ ι ≃ κ)
    (he : ∀ x, ∃ h : ℝ → ℝ, Tendsto h atTop atTop ∧
      ∀ᶠ t in atTop, ∀ q, f (E.torusEnd (e x) (q, t)) = F.endMap x (q, h t)) : Drilling F E := by
  let g (y : E.carrier) : F.drill.carrier := (⟨f y, hr.le ⟨y, rfl⟩⟩ : F.link.complement)
  have hg : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g := fun y =>
    Manifold.isLocalDiffeomorphAt_of_comp_left (j := F.incl) Subtype.val_injective
      (F.isLocalDiffeomorph_incl _) (hf y)
  have hb : Function.Bijective g := by
    refine ⟨fun y z h => hinj (congrArg Subtype.val h), fun z => ?_⟩
    obtain ⟨y, hy⟩ := hr.ge (z : F.link.complement).2
    exact ⟨y, Subtype.ext hy⟩
  exact
    { hg.diffeomorphOfBijective hb with
      preserves := fun y => (F.preserves_incl _).of_comp_left (ho y)
        ((F.isLocalDiffeomorph_incl _).mdifferentiableAt (by simp))
        ((hg y).mdifferentiableAt (by simp))
      endEquiv := e
      exists_apply_torusEnd := fun x => by
        obtain ⟨h, hh, he⟩ := he x
        refine ⟨fun t => Real.log (h t - F.height),
          Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ hh), ?_⟩
        filter_upwards [he, hh.eventually_gt_atTop F.height] with t h1 h2 q
        exact Subtype.ext ((h1 q).trans (F.incl_torusEnd_log x h2).symm) }

end Published3.TorusEndedManifold
