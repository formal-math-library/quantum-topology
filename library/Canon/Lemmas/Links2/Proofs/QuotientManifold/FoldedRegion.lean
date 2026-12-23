import Canon.Geometry.Manifold.QuotientManifold
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.Links2.Proofs.Manifold.ClosedOriented
import Canon.Lemmas.Links2.Proofs.ManifoldOrientation.Induced
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Other.Proofs.Lemmas.Manifold.InvolutionGluing

/-!
# Closed surfaces folded from a plane region

`Canon.InvolutionGluing` folds an open subset of the plane by an involution of an open part of it,
and `Canon.InvolutionGluing.surface` is the closed oriented surface obtained.  Officially this
surface is a quotient manifold of the region, whose fibres are the classes of the involution.  It
is the only one, up to orientation-preserving diffeomorphism.

## Main result

* `Published2.Links.InvolutionGluing.isQuotientManifold_iff`.
-/

open Function
open Published2.Links.ClosedOrientedManifold (officialEquiv)
open scoped Manifold ContDiff Topology

namespace Published2.Links.InvolutionGluing

variable (P : Canon.InvolutionGluing)

/-- The folding map preserves the official orientations, that of the plane on the region and that of
the folded surface. -/
theorem preserves_fold : (Published2.ManifoldOrientation.restrict
    (Manifold.Orientation.euclidean 2) P.domain).Preserves
      (officialEquiv 2 P.surface).orientation P.fold := by
  have h : (Published2.ManifoldOrientation.restrict
      (Manifold.Orientation.euclidean 2) P.domain).toOther = P.domainOrientation :=
    (ManifoldOrientation.otherEquiv_restrict _ _).trans
      (congrArg (·.restrict P.domain) (Manifold.Orientation.toOther_euclidean 2))
  refine (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_
  rw [h]
  exact P.isOrientationPreserving_fold

/-- **The folded surface is the quotient manifold of the region by the involution.**  A map `π` of
the region to a closed oriented surface `Y` presents `Y` as a quotient manifold, with the classes of
the involution as fibres and the orientation of the plane, exactly when `π` is the folding map
followed by an orientation-preserving diffeomorphism. -/
theorem isQuotientManifold_iff (Y : BordismB.ClosedOrientedManifold 2) (π : P.domain → Y.carrier) :
    (Manifold.IsQuotientManifold (𝓡 2) (𝓡 2) π ∧ (Published2.ManifoldOrientation.restrict
        (Manifold.Orientation.euclidean 2) P.domain).Preserves Y.orientation π ∧
      ∀ a b, π a = π b ↔ a = b ∨ (a : EuclideanSpace ℝ (Fin 2)) ∈ P.overlap ∧ P.flip a = b) ↔
    ∃ e : (officialEquiv 2 P.surface).carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ Y.carrier,
      (officialEquiv 2 P.surface).orientation.Preserves Y.orientation e ∧ π = e ∘ P.fold := by
  have hfold : MDifferentiable (𝓡 2) (𝓡 2) P.fold := P.contMDiff_fold.mdifferentiable (by simp)
  constructor
  · rintro ⟨⟨hs, hπ, -⟩, ho, hf⟩
    let f : P.Space → Y.carrier := Quotient.lift π fun a b h => (hf a b).2 h
    have hsm : ContMDiff (𝓡 2) (𝓡 2) ∞ f := fun q => by
      obtain ⟨a, rfl⟩ := P.surjective_fold q
      obtain ⟨Φ, ha, hΦ⟩ := P.isLocalDiffeomorph_fold a
      have ht : Φ.target ∈ 𝓝 (P.fold a) := hΦ ha ▸ Φ.open_target.mem_nhds (Φ.map_source ha)
      refine ((hπ _).comp _ (Φ.contMDiffOn_invFun.contMDiffAt ht)).congr_of_eventuallyEq ?_
      filter_upwards [ht] with y hy
      exact congrArg f ((hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)).symm
    have hof : (officialEquiv 2 P.surface).orientation.Preserves Y.orientation f := fun q => by
      obtain ⟨a, rfl⟩ := P.surjective_fold q
      exact (preserves_fold P a).of_comp_right (ho a) (hsm.mdifferentiable (by simp) _) (hfold a)
    have hinj : Injective f := fun q r h => by
      obtain ⟨a, rfl⟩ := P.surjective_fold q
      obtain ⟨b, rfl⟩ := P.surjective_fold r
      exact P.fold_eq_fold_iff.2 ((hf a b).1 h)
    obtain ⟨e, he⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (f := f) (by simp) hsm
      ⟨hinj, hs.of_comp (g := P.fold)⟩ fun q => (hof q).bijective_mfderiv
    exact ⟨e, he ▸ hof, congrArg (· ∘ P.fold) he.symm⟩
  · rintro ⟨e, he, rfl⟩
    have hd := e.mdifferentiable (by simp)
    have ho : (Published2.ManifoldOrientation.restrict (Manifold.Orientation.euclidean 2)
        P.domain).Preserves Y.orientation (e ∘ P.fold) := fun a =>
      (he _).comp (preserves_fold P a) (hd _) (hfold a)
    exact ⟨⟨e.surjective.comp P.surjective_fold, e.contMDiff.comp P.contMDiff_fold,
      fun a => (ho a).bijective_mfderiv.2⟩, ho,
      fun a b => e.injective.eq_iff.trans P.fold_eq_fold_iff⟩

end Published2.Links.InvolutionGluing
