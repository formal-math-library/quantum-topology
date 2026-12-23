/-
The fibres of the bundle of the tangent lines at a marked point of a joined curve.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.CoverNodes
import Canon.Lemmas.GromovWitten.CurveGraph.MarkBundle
import Canon.Lemmas.GromovWitten.CurveGraph.TorusField
import Canon.Lemmas.GromovWitten.FixedMaps.MarkFibre

/-!
# The tangent lines at a marked point of a joined curve

A curve is put together along a graph from stable curves at the vertices and spheres at the edges,
which a torus turns.  A marked point lies on the curve of a vertex, or it is the end of an edge.  In
the first case the tangent line there is that of the curve of the vertex, and the torus does not
move it.  In the second case it is constant, and the torus acts on it with the weight of the end.

## Main definition

* `GromovWitten.CurveGraph.tangentLine`: the tangent lines.

## Main result

* `GromovWitten.CurveGraph.hasBundle_tangentLine`: they are the fibres of `markBundle`.
-/

open Canon.Models.RiemannSphereOnePoint Filter Function GromovWitten.FixedMaps RiemannSurface Set
  Topology
open StableMappingClass.Recon (curveDeriv curveDeriv_id)
open scoped Manifold

noncomputable section

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace GromovWitten.CurveGraph

variable {V E : Type} [DecidableEq V] [Fintype E] {n : ℕ} {Γ : CurveGraph V E n}

/-- If a marked point lies at a vertex that is a mere point, then at most one edge ends there. -/
theorem edgeEnds_mark {y : Fin n} (hy : Γ.IsPoint (Γ.mark y)) {s : E × Bool}
    (hs : Γ.ends s.1 s.2 = Γ.mark y) : Γ.edgeEnds (Γ.mark y) = {s} :=
  Finset.eq_singleton_iff_unique_mem.2 ⟨mem_edgeEnds.2 hs, fun t ht => by
    simpa using eq_or_eq_of_isPoint hy (x := .inr y) (y := .inl s) (z := .inl t) rfl hs
      (mem_edgeEnds.1 ht) (by simp)⟩

variable (hΓ : Γ.IsConnected) (c : E → ℂ) (y : Fin n)

/-- The **tangent lines of the joined curves at a marked point**.  The torus turns the sphere of the
edge `k` with the weight `c k` at its first end.  Tangent vectors converge when they do so on the
curve of a vertex, or on the sphere, on which the point lies. -/
def tangentLine : Γ.joinedCurves.Representation where
  space A := TangentSpace 𝓘(ℂ) (A.domain.mark y)
  addCommGroup _ := inferInstanceAs (AddCommGroup ℂ)
  module _ := inferInstanceAs (Module ℂ ℂ)
  action A := zeroWeight (A.torusField c) (A.domain.mark y) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  map {A _} I := (curveDeriv I.domain.toEquiv (A.domain.mark y) : ℂ →ₗ[ℂ] ℂ)
  map_action {A A'} I x := by
    refine ((curveDeriv I.domain.toEquiv (A.domain.mark y)).map_smul _ x).trans
      (congrArg (· • _) ?_)
    rw [← I.domain_mark y, I.zeroWeight_torusField hΓ c (.inr ⟨y, rfl⟩)]
  TendsTo {A D} h x x₀ :=
    (∀ v i (u : ℕ → ℂ) u₀, ¬ Γ.IsPoint v → A.domain.mark y = A.curve v ((A.part v).mark i) →
      (∀ k, curveDeriv ((D k).curve v) (((D k).part v).mark i) (u k) = x k) →
        curveDeriv (A.curve v) ((A.part v).mark i) u₀ = x₀ →
          (tangentBundle i).TendsToVector (h v) (fun k => u k) u₀) ∧
    ∀ (s : E × Bool) (u : ℕ → ℂ) u₀, A.domain.mark y = A.cover s.1 (endPoint s.2) →
      (∀ k, curveDeriv ((D k).cover s.1) (endPoint s.2) (u k) = x k) →
        curveDeriv (A.cover s.1) (endPoint s.2) u₀ = x₀ → Tendsto u atTop (𝓝 u₀)

variable {c y}

/-- **The tangent lines at a marked point** are the fibres of `markBundle`. -/
theorem hasBundle_tangentLine : (tangentLine hΓ c y).HasBundle (Γ.markBundle c y) := by
  rw [markBundle]
  split_ifs with hy
  · obtain _ | ⟨⟨A⟩⟩ := isEmpty_or_nonempty (JoinedCurve Γ)
    · exact ⟨isEmptyElim (α := JoinedCurve Γ), isEmptyElim (α := JoinedCurve Γ),
        fun {A} => isEmptyElim (α := JoinedCurve Γ) A,
        fun {A} => (IsEmpty.false (α := JoinedCurve Γ) A).elim⟩
    obtain ⟨s, hs⟩ : ∃ s : E × Bool, Γ.ends s.1 s.2 = Γ.mark y := by
      obtain ⟨⟨v, x⟩ | ⟨k, z⟩, -⟩ := A.isJoined.bijective.2 (A.domain.mark y)
      · exact hΓ.exists_ends_eq_of_ne (w := v.1) fun h => v.2 (h ▸ hy)
      · exact hΓ.exists_ends_eq k _
    have hp (A : JoinedCurve Γ) : A.domain.mark y = A.cover s.1 (endPoint s.2) :=
      A.isJoined.mark_cover y s hs.symm (by rwa [slotVertex_inl, hs])
    have hd (A : JoinedCurve Γ) := (A.isJoined.cover s.1).1
    have hi (A : JoinedCurve Γ) := (A.isJoined.cover s.1).2.injective
    rw [edgeEnds_mark hy hs, Finset.sum_singleton]
    refine .single (fun A => (derivEquiv (hd A) (hi A) (endPoint s.2)).symm ≪≫ₗ
      (LinearEquiv.funUnique Unit ℂ ℂ).symm) (fun (A : JoinedCurve Γ) x => funext fun _ => ?_)
      (fun {A A'} I x => funext fun _ => ?_) fun {A D f} H x x₀ => ?_
    · refine ((derivEquiv (hd A) (hi A) _).symm.map_smul _ _).trans (congrArg (· * _) ?_)
      rw [hp, IsJoined.zeroWeight_cover (A.isRotation hΓ c)]
    · refine Eq.trans ?_ ((derivEquiv_symm_curveDeriv (φ := id) (hd A) (hi A) (hd A') (hi A')
        mdifferentiable_id I.domain.mdifferentiable_toFun (I.domain_cover _) (endPoint s.2) x).trans
          ?_)
      · rw [← hp A]
        rfl
      · rw [curveDeriv_id]
        rfl
    · refine Iff.trans ?_
        ((CurveBundle.tendsToVector_trivial_iff (H _)).trans tendsto_pi_nhds).symm
      refine ⟨fun hx _ => hx.2 s _ _ (hp A)
        (fun k => (derivEquiv (hd (D k)) (hi (D k)) _).apply_symm_apply (x k))
        ((derivEquiv (hd A) (hi A) _).apply_symm_apply x₀), fun hx => ⟨fun v i _ _ hv hvi => ?_,
          fun s' u u₀ hs' hu hu₀ => ?_⟩⟩
      · exact (A.isJoined.curve_ne_cover hv _ _ _ (hvi.symm.trans (hp A))).elim
      · obtain rfl := A.isJoined.end_injective (hs'.symm.trans (hp A))
        obtain rfl := (derivEquiv (hd A) (hi A) _).symm_apply_eq.2 hu₀.symm
        exact (hx ()).congr fun k =>
          (derivEquiv (hd (D k)) (hi (D k)) _).symm_apply_eq.2 (hu k).symm
  · have hp (A : JoinedCurve Γ) : A.domain.mark y =
        A.curve (Γ.mark y) ((A.part (Γ.mark y)).mark ⟨Γ.place (.inr y), Γ.place_lt hy⟩) :=
      A.isJoined.mark_curve _ _ y hy (Γ.getElem?_place (.inr y))
    refine .single (fun A => (derivEquiv (A.isJoined.curve _ hy).1
      (A.isJoined.curve _ hy).2.injective
      ((A.part _).mark ⟨Γ.place (.inr y), Γ.place_lt hy⟩)).symm) (fun (A : JoinedCurve Γ) x => ?_)
      (fun {A A' : JoinedCurve Γ} (I : A.Iso A') x => ?_) fun {A D f} H x x₀ => ?_
    · refine ((derivEquiv _ _ _).symm.map_smul _ _).trans (congrArg (· • _) ?_)
      rw [hp, A.isJoined.zeroWeight_curve (A.isRotation hΓ c) hy]
    · have h := derivEquiv_symm_curveDeriv (φ := (I.part (Γ.mark y)).toEquiv)
        (H := I.domain.toEquiv) (A.isJoined.curve _ hy).1
        (A.isJoined.curve _ hy).2.injective (A'.isJoined.curve _ hy).1
        (A'.isJoined.curve _ hy).2.injective (I.part _).mdifferentiable_toFun
        I.domain.mdifferentiable_toFun (I.domain_curve _ hy)
        ((A.part (Γ.mark y)).mark ⟨Γ.place (.inr y), Γ.place_lt hy⟩) x
      rw [← hp A, ← (I.isNodalIso _).2] at h
      exact h
    · refine ⟨fun hx => hx.1 _ _ _ _ hy (hp A)
        (fun k => (derivEquiv ((D k).isJoined.curve _ hy).1 _ _).apply_symm_apply (x k))
        ((derivEquiv (A.isJoined.curve _ hy).1 _ _).apply_symm_apply x₀), fun hx =>
          ⟨fun v i u u₀ hv hvi hu hu₀ => ?_, fun s u u₀ hs => ?_⟩⟩
      · obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 (A.isJoined.curve_injective hv hy
          (hvi.symm.trans (hp A)))
        obtain rfl := (A.part _).injective_mark (eq_of_heq h3)
        obtain rfl := (derivEquiv (A.isJoined.curve _ hy).1
          (A.isJoined.curve _ hy).2.injective _).symm_apply_eq.2 hu₀.symm
        obtain rfl : (fun k => (derivEquiv ((D k).isJoined.curve _ hy).1
            ((D k).isJoined.curve _ hy).2.injective _).symm (x k)) = u :=
          funext fun k => (derivEquiv _ _ _).symm_apply_eq.2 (hu k).symm
        exact hx
      · exact (A.isJoined.curve_ne_cover hy _ _ _ ((hp A).symm.trans hs)).elim

end GromovWitten.CurveGraph
