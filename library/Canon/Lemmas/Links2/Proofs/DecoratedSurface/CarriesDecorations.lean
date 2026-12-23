import Canon.Lemmas.Links2.Proofs.DecoratedSurface.Relabelling

/-!
# Diffeomorphisms that carry the decorations

In the mapping cylinders of the proofs the marked points of the two surfaces correspond with their
tangent vectors up to positive factors, and the Lagrangian subspaces are left aside; the official
notion asks for the tangent vectors themselves and for the Lagrangian subspaces. So the two agree
after the tangent vectors of the second surface are multiplied by positive numbers, for a suitable
Lagrangian subspace.

## Main results

* `Published2.Links.DecoratedSurface.carriesDecorations_iff`: the two notions.
-/

open SharedLemmasB.DecoratedSurface BordismB CGP Set
open Canon.DecoratedSurface (Relabelling)
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {S T : Canon.DecoratedSurface r}

/-- The decorated surface `T` with the tangent vectors at its marked points multiplied by the
positive numbers `a i`. -/
def scaleVectors (T : Canon.DecoratedSurface r) (a : Fin T.numPoints → ℝ) (ha : ∀ i, 0 < a i) :
    Canon.DecoratedSurface r :=
  { T with
    point := fun i => ⟨(T.point i).proj, (a i • (T.point i).2 : EuclideanSpace ℝ (Fin 2))⟩
    vector_ne_zero := fun i => smul_ne_zero (ha i).ne' (T.vector_ne_zero i) }

/-- The decorated surface `T` with another Lagrangian subspace. -/
def withLagrangian (T : Canon.DecoratedSurface r)
    (L : Submodule ℝ (Canon.RealFirstCohomology T.surface.carrier))
    (hL : Canon.IsLagrangian T.surface.cupForm L) : Canon.DecoratedSurface r :=
  { T with
    lagrangian := L
    isLagrangian := hL }

/-- A positive factor of a tangent vector, on the other side. -/
theorem eq_inv_smul {c : ℝ} (hc : 0 < c) {v w : EuclideanSpace ℝ (Fin 2)} (h : c • v = w) :
    v = c⁻¹ • w :=
  (eq_inv_smul_iff₀ hc.ne').2 h

/-- **The two notions of a diffeomorphism that carries the decorations agree** up to positive
factors of the tangent vectors and up to the Lagrangian subspaces, which the proofs leave aside. A
diffeomorphism `f` between decorated surfaces `S` and `T` of the proofs preserves orientation and
carries the decorations in the sense of the proofs if and only if it carries them in the official
sense once the tangent vectors of `T` are multiplied by suitable positive numbers and `T` has a
suitable Lagrangian subspace. -/
theorem carriesDecorations_iff (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier) :
    Canon.IsOrientationPreserving S.surface.orientation T.surface.orientation f ∧
        Canon.DecoratedCobordism.CarriesDecorations f ↔
      ∃ a ha L hL, Published2.DecoratedSurface.CarriesDecorations (ofOther S)
        (ofOther (withLagrangian (scaleVectors T a ha) L hL)) f := by
  constructor
  · rintro ⟨hf, himg, hpt, hbase, homega⟩
    choose σ hproj hsign hcol a ha hvec using hpt
    have hσ : Function.Bijective σ := by
      refine ⟨fun p q h => S.injective_point (f.injective ?_), fun q => ?_⟩
      · exact (hproj p).symm.trans ((congrArg (fun i => (T.point i).proj) h).trans (hproj q))
      · obtain ⟨_, ⟨p, rfl⟩, h⟩ := himg.superset (mem_range_self q)
        exact ⟨p, T.injective_point ((hproj p).trans h)⟩
    let e := Equiv.ofBijective σ hσ
    have hb : ∀ i, 0 < (a (e.symm i))⁻¹ := fun i => inv_pos.2 (ha _)
    let R : S.Relabelling (withLagrangian (scaleVectors T _ hb) (S.transport f hf).lagrangian
        (S.transport f hf).isLagrangian) :=
      { toDiffeomorph := f
        preserves := hf
        pointEquiv := e
        range_basePoint := hbase
        point_eq := fun p => Bundle.TotalSpace.ext (hproj p) (heq_of_eq
          ((congrArg (fun i => ((a i)⁻¹ • (T.point (σ p)).2 : EuclideanSpace ℝ (Fin 2)))
            (e.symm_apply_apply p)).trans (eq_inv_smul (ha p) (hvec p).symm).symm))
        sign_eq := hsign
        colour_eq := hcol
        omega_eq := homega
        lagrangian_eq := rfl }
    exact ⟨_, hb, _, _, (toDiffeo R).carriesDecorations⟩
  · rintro ⟨a, ha, L, hL, h⟩
    have hf : Canon.IsOrientationPreserving S.surface.orientation T.surface.orientation f :=
      (Manifold.Orientation.preserves_ofOther_iff _ _ _).1 h.preserves
    let F : Published2.DecoratedSurface.Diffeo (ofOther S)
        (ofOther (withLagrangian (scaleVectors T a ha) L hL)) :=
      { toDiffeomorph := f
        carriesDecorations := h }
    obtain ⟨R, hR⟩ := surjective_toDiffeo F
    have hRf : R.toDiffeomorph = f := congrArg (·.toDiffeomorph) hR
    have hp := R.point_eq
    have homega := R.omega_eq
    rw [hRf] at hp homega
    refine ⟨hf, hRf ▸ R.image_points, fun p => ⟨R.pointEquiv p, ?_, R.sign_eq p, R.colour_eq p,
      (a (R.pointEquiv p))⁻¹, inv_pos.2 (ha _), ?_⟩, hRf ▸ R.range_basePoint, homega⟩
    · exact congrArg Bundle.TotalSpace.proj (hp p)
    · exact eq_inv_smul (ha _) (congrArg (fun v : TangentBundle (𝓡 2) T.surface.carrier =>
        (v.2 : EuclideanSpace ℝ (Fin 2))) (hp p))

end Published2.Links.DecoratedSurface
