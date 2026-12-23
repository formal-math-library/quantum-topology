/-
Decorated surfaces that are cut along circles: when there is one, and that there is only one.
-/
import Canon.Lemmas.Links2.ExtendedSurface.Lagrangian
import Canon.Lemmas.FurtherNotions.SurfaceGluing.Conversion
import Canon.Lemmas.FurtherNotions.SurfaceGluing.CutExists
import Canon.Lemmas.FurtherNotions.SurfaceGluing.CutUnique

/-!
# Cutting a surface along circles: existence and uniqueness

A decorated surface can be cut along circles exactly if there are finitely many of them, they have
disjoint collars of the given width that respect the orientation, and they avoid the marked points.
The result is determined up to a diffeomorphism that matches the pieces, the marked points and the
Lagrangian subspaces.

## Main results

* `FurtherNotions.SurfaceGluing.CutAlongCircles.exists_iff`: when a surface can be cut.
* `FurtherNotions.SurfaceGluing.CutAlongCircles.exists_diffeomorph`: the cut surface is unique.
* `FurtherNotions.SurfaceGluing.CutAlongCircles.existsUnique_homeomorph`: so is the cobordism.
-/

noncomputable section

universe v u

namespace FurtherNotions.SurfaceGluing.CutAlongCircles

open AlgebraicTopology BordismB CategoryTheory DGGPR Manifold
open DefectTQFT.RoundSphere (S2)
open scoped ContDiff

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E Γ Γ' : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ} {U : ι → C}

/-- **When a decorated surface can be cut along circles**: there are finitely many circles, none of
them runs through a marked point, and the maps `f i` embed the annuli `|z| < ε` of the round sphere
disjointly and with their orientation, where `0 < ε < 1`.  The colours `U` of the new marked points
do not matter. -/
theorem exists_iff : (∃ Γ, Nonempty (CutAlongCircles E f ε U Γ)) ↔
    Finite ι ∧ (0 < ε ∧ ε < 1) ∧ (∀ m ∈ E.marks, m.pt ∉ equators f) ∧
      (∀ i u, |height u| < ε →
        @IsOrientedAt (ClosedOrientedManifold.sphere 2) E.surface (f i) u) ∧
      ∀ i j u v, |height u| < ε → |height v| < ε → f i u = f j v → i = j ∧ u = v := by
  refine ⟨fun ⟨Γ, ⟨K⟩⟩ => ⟨(equivSurfaceCut K).toPieces.finite_index, K.width, K.marks_notMem,
    K.collar_oriented, K.collar_injective⟩, fun ⟨_, hε, hm, ho, hi⟩ => ?_⟩
  obtain ⟨N, ⟨P⟩⟩ := exists_cutPieces hε ho hi
  obtain ⟨L, hL⟩ := Published2.ExtendedSurface.exists_isLagrangianB N
  obtain ⟨Γ, ⟨K⟩⟩ := exists_surfaceCut P hm hL U
  exact ⟨Γ, ⟨equivSurfaceCut.symm K⟩⟩

/-- **The surface cut along circles is unique**: two decorated surfaces cut along the same circles
are diffeomorphic by a map which preserves the orientation and matches the old pieces, the new
hemispheres, the marked points with their signs, framings and colours, and the Lagrangian
subspaces. -/
theorem exists_diffeomorph (K : CutAlongCircles E f ε U Γ) (K' : CutAlongCircles E f ε U Γ') :
    ∃ h : Γ.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Γ'.surface.carrier,
      Γ.surface.orientation.Preserves Γ'.surface.orientation h ∧
      (∀ x ∉ equators f, h (K.rest x) = K'.rest x) ∧
      (∀ i b, ∀ u ∈ polarCap ε b, h (K.cap i b u) = K'.cap i b u) ∧
      (∀ x s v V, HasMark Γ' (h x) s (mfderiv (𝓡 2) (𝓡 2) h x v) V ↔ HasMark Γ x s v V) ∧
      ∀ a, singularCohomologyB.map ℝ ℝ 1 ⟨h, h.continuous⟩ a ∈ Γ.lagrangian ↔ a ∈ Γ'.lagrangian :=
  exists_diffeomorph_surfaceCut (equivSurfaceCut K) (equivSurfaceCut K')

/-- **The cobordism back to the old surface is unique**: the diffeomorphism of the cut surfaces that
matches the pieces extends to one homeomorphism of the cobordisms over the cylinders, and this fixes
the old surface. -/
theorem existsUnique_homeomorph (K : CutAlongCircles E f ε U Γ) (K' : CutAlongCircles E f ε U Γ') :
    ∃ h : Γ.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Γ'.surface.carrier,
      (∀ x ∉ equators f, h (K.rest x) = K'.rest x) ∧
      (∀ i b, ∀ u ∈ polarCap ε b, h (K.cap i b u) = K'.cap i b u) ∧
      ∃! H : K.cobordism.toBordismB.carrier ≃ₜ K'.cobordism.toBordismB.carrier,
        (∀ t x, H (K.proj (t, x)) = K'.proj (t, h x)) ∧
        (∀ x, H (K.cobordism.toBordismB.inEnd x) = K'.cobordism.toBordismB.inEnd (h x)) ∧
        ∀ x, H (K.cobordism.toBordismB.outEnd x) = K'.cobordism.toBordismB.outEnd x := by
  obtain ⟨h, -, hr, hc, -⟩ := exists_diffeomorph K K'
  obtain ⟨g, hg, h1, h2⟩ := exists_cobordism_map (equivSurfaceCut K) (equivSurfaceCut K')
    (φ := .id _) (h := ⟨h, h.continuous⟩) (fun _ _ _ => rfl) (fun _ h => h) hr hc
  obtain ⟨g', hg', -⟩ := exists_cobordism_map (equivSurfaceCut K') (equivSurfaceCut K)
    (φ := .id _) (h := ⟨h.symm, h.symm.continuous⟩) (fun _ _ _ => rfl) (fun _ h => h)
    (fun x hx => h.symm_apply_eq.2 (hr x hx).symm)
    fun i b u hu => h.symm_apply_eq.2 (hc i b u hu).symm
  refine ⟨h, hr, hc, ⟨⟨g, g', fun z => ?_, fun z => ?_⟩, g.continuous, g'.continuous⟩,
    ⟨fun t x => hg (t, x), DFunLike.congr_fun h1, DFunLike.congr_fun h2⟩, fun H hH => ?_⟩
  · obtain ⟨a, rfl⟩ := K.proj_surjective z
    exact (congrArg g' (hg a)).trans ((hg' _).trans
      (congrArg (fun y => K.proj (a.1, y)) (h.symm_apply_apply a.2)))
  · obtain ⟨a, rfl⟩ := K'.proj_surjective z
    exact (congrArg g (hg' a)).trans ((hg _).trans
      (congrArg (fun y => K'.proj (a.1, y)) (h.apply_symm_apply a.2)))
  · refine Homeomorph.ext fun z => ?_
    obtain ⟨a, rfl⟩ := K.proj_surjective z
    exact (hH.1 a.1 a.2).trans (hg a).symm

end FurtherNotions.SurfaceGluing.CutAlongCircles

end
