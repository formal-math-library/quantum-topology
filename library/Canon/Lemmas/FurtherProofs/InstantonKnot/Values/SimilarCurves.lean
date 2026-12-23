/-
Marked manifolds are similar if all double covers have the same values on their curves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.BoundsModTwo
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SameClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.Surgered
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Products
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.PushOff

/-!
# Curves on which all double covers have the same values

A diffeomorphism of marked manifolds keeps the surface.  If all double covers of the second manifold
have the same values on its curve and on the image of the first curve, then the two curves together
bound modulo two, once one of them is pushed off the other.  So the manifolds are similar.

## Main results

* `InstantonKnot.HasSign.image`: the value of a double cover on the image of a closed curve.
* `InstantonKnot.Marked.isSimilar_of_forall_hasSign`: similar manifolds.
-/

open scoped Manifold ContDiff
open Set Topology InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The value of a double cover on the image of a closed curve. -/
theorem HasSign.image {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {w : Set Y} {ε : ℤˣ}
    {f : C(Y, Z)} (hf : IsEmbedding f) {ρ : PathTransport Z ℤˣ} (h : HasSign (ρ.comap f) w ε) :
    HasSign ρ (f '' w) ε := by
  obtain ⟨n, c, hc, hd, rfl, rfl⟩ := h
  have hr : ∀ k, range (f.comp (c k)) = f '' range (c k) := fun k => range_comp f (c k)
  refine ⟨n, fun k => f.comp (c k), fun k => hf.comp (hc k), fun k l hkl => ?_, ?_,
    Finset.prod_congr rfl fun k _ => ρ.toFun_congr _ _ fun _ => rfl⟩
  · simp only [hr]
    exact (disjoint_image_iff hf.injective).2 (hd hkl)
  · simp only [hr, image_iUnion]

/-- **Similar manifolds.**  A diffeomorphism keeps the surface, and all double covers have the same
value on the second curve and on the image of the first one. -/
theorem Marked.isSimilar_of_forall_hasSign {A B : Marked} {f : A.Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ B.Y}
    (hf : A.orientation.Preserves B.orientation f) (hfs : ∀ y, B.surface (f y) = A.surface y)
    (h : ∀ ρ : PathTransport B.Y ℤˣ, ∃ ε, HasSign ρ (f '' A.curve) ε ∧ HasSign ρ B.curve ε) :
    A.IsSimilar B := by
  have hw : IsTransverseCurve (𝓡 3) B.surface (f '' A.curve) :=
    isTransverseCurve_image A.isTransverseCurve B.contMDiff_surface f.injective.injOn fun y _ =>
      ⟨f.contMDiff y, ((f.isLocalDiffeomorph y).mfderivToContinuousLinearEquiv (by simp)).injective,
        .of_forall hfs⟩
  -- the image of the first curve is pushed off the second one
  obtain ⟨Ψ, hΨ, hdisj, hhom⟩ := exists_diffeomorph_pushOff B.orientation hw
    ((nonempty_of_ncard_ne_zero A.odd_ncard.pos.ne').left.image f) B.isTransverseCurve
  refine ⟨f.trans Ψ, hΨ.comp hf (Ψ.mdifferentiable (by simp)) (f.mdifferentiable (by simp)), ?_, ?_⟩
  · obtain ⟨H⟩ := hhom
    have h1 := SameClassOn.of_continuous (F := fun s y => B.surface (H (s, y)))
      (B.contMDiff_surface.continuous.comp H.continuous) (fun _ _ => B.norm_surface _) 0 1
    refine (h1.comp f.continuous.continuousOn (mapsTo_univ _ _)).congr (fun y _ => ?_) fun y _ => ?_
    · simp [hfs]
    · simp
  rw [show f.trans Ψ '' A.curve = Ψ '' (f '' A.curve) from image_comp Ψ f _, hdisj.symmDiff_eq_sup]
  refine boundsModTwo_of_forall_hasSign B.orientation (θ := fun _ => -1) ?_ fun ρ => ?_
  · have hc : ∀ {θ w}, IsTransverseCurve (𝓡 3) θ w →
        IsTransverseCurve (𝓡 3) (fun _ : B.Y => -1) w := fun ⟨n, c, h1, h2, h3, h4⟩ =>
      ⟨n, c, h1, h2, h3, fun k t => ⟨(h4 k t).1, fun h => absurd h (by norm_num)⟩⟩
    exact isTransverseCurve_union (isTransverseCurve_image (hc hw) contMDiff_const
      Ψ.injective.injOn fun y _ => ⟨Ψ.contMDiff y, ((Ψ.isLocalDiffeomorph
        y).mfderivToContinuousLinearEquiv (by simp)).injective, .rfl⟩)
          (hc B.isTransverseCurve) hdisj
  obtain ⟨ε, h1, h2⟩ := h ρ
  have h3 : IsCompact (f '' A.curve) := by
    obtain ⟨n, c, -, -, h, -⟩ := hw
    exact h ▸ isCompact_iUnion fun k => isCompact_range (c k).contMDiff.continuous
  have h4 := (HasSign.image_of_homotopic hhom h3 (injOn_id _) Ψ.injective.injOn
    (by simpa using h1)).union h2 hdisj
  rwa [Int.units_mul_self] at h4

end FurtherProofs.InstantonKnot
