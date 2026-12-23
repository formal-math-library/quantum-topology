import Canon.Bridge.Proofs.Surface.ToHomeoMod
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.BasePointTrack
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Casson.Morita.Proofs.Core.ClosedRealisation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Casson.Morita.Proofs.Core.Dnb.DiscFamilies
import Canon.Lemmas.Surface.PointPush.Exists

/-!
# Diffeomorphisms of a closed surface inducing an automorphism

An automorphism fixing the surface word is induced by a homeomorphism, so by a diffeomorphism
pushed back to fix the base point.  This is straightened at the base point and then conjugated by
a shrinking of the disc; neither step changes the action on the fundamental group.

Route: the facts of `Casson/Morita/Proofs/Core/Dnb/Surjective` that the winding numbers need, from
the inputs of that file; the file itself declares, through the bordered intersection form, a name
that the negative definite fillings declare too, so both cannot be imported at once.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_diffeo_fixing_disc`: the
  diffeomorphism. -/

open Set Function Metric Topology FundamentalGroup FiniteTypeFoundations.MoritaCore
  FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

variable {X : Type} [TopologicalSpace X]

/-- A family of homeomorphisms from the identity, which keeps a point, ends at a map homotopic to
the identity relative to the point. -/
theorem homotopicRel_of_family {x : X} {G : ℝ → X ≃ₜ X}
    (hc : Continuous fun q : ℝ × X => G q.1 q.2) (h0 : G 0 = 1) (hx : ∀ t, G t x = x)
    (f : C(X, X)) (hf : f x = x) :
    f.HomotopicRel ((G 1 : C(X, X)).comp f) {x} :=
  ⟨{  toFun := fun q => G q.1 (f q.2)
      continuous_toFun := hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (f.continuous.comp continuous_snd))
      map_zero_left := fun y => by simp [h0]
      map_one_left := fun y => by simp
      prop' := fun t y hy => by
        rw [mem_singleton_iff] at hy
        subst hy
        simp [hf, hx] }⟩

variable [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] {g : ℕ}

/-- **The diffeomorphism fixing a disc.**  It induces the given automorphism of the fundamental
group at the centre, read in a marking. -/
theorem exists_diffeo_fixing_disc (Sg : Surface.ClosedOriented X g) (hg : 1 ≤ g) {e : ℂ → X}
    (he : Injective e) (hes : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e)
    (hed : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z))
    {η : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup X (e 0)} (hsurj : Surjective η)
    (hker : η.ker = Subgroup.normalClosure {Surface.surfaceRelator g}) (α : wordStabilizer g) :
    ∃ F ∈ Surface.diffeoGroup Sg.orientation (∅ : Set X), ∃ r > (1 : ℝ),
      (∀ z ∈ ball (0 : ℂ) r, F (e z) = e z) ∧
      ∀ h w, mapOfEq (F : C(X, X)) h (η w) = η ((α : MulAut (FreeGroup (Fin g ⊕ Fin g))) w) := by
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.connectedSpace
  -- a diffeomorphism in the homotopy class, pushed back to the base point
  obtain ⟨f, hf⟩ := exists_induces Sg hg hsurj hker α
  obtain ⟨d, hd, hiso⟩ := Surface.exists_mem_diffeoGroup_isotopicThrough Sg.orientation f.2
  obtain ⟨q, hq⟩ := hf.of_homotopic (hiso.elim fun H => ⟨H.toHomotopy.symm⟩)
  obtain ⟨G, p, hG, hGs, hG0, hp, hpq⟩ := Surface.exists_isotopy_tracking Sg.orientation q
    fun _ => BoundarylessManifold.isInteriorPoint
  set k : X ≃ₜ X := G 1 * d
  let H : (d : C(X, X)).Homotopy (k : C(X, X)) :=
    { toFun := fun y => G y.1 (d y.2)
      continuous_toFun := hGs.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (d.continuous.comp continuous_snd))
      map_zero_left := fun y => by simp [hG0]
      map_one_left := fun y => by simp [k] }
  have hk0 : k (e 0) = e 0 := (hp 1).symm.trans p.target
  have hk : ∀ w, mapOfEq (k : C(X, X)) hk0 (η w) =
      η ((α : MulAut (FreeGroup (Fin g ⊕ Fin g))) w) := fun w => by
    rw [mapOfEq_eq_track H hk0 p hp, fundamentalGroupMulEquivOfPath_congr hpq]
    exact (hq w).symm
  -- straightened, and conjugated by a shrinking of the disc
  obtain ⟨P, hP, hPs, hP0, hPx, ε, hε, hPk⟩ :=
    exists_straightening Sg.orientation he hes hed (mul_mem (hG 1) hd) hk0
  obtain ⟨Ψ, hΨ, hΨs, hΨ0, hΨx, -, r, a, hr, -, hΨe⟩ :=
    exists_discScale Sg.orientation he hes hed hε one_lt_two
  refine ⟨(Ψ 1)⁻¹ * (P 1 * k) * Ψ 1,
    mul_mem (mul_mem (inv_mem (hΨ 1)) (mul_mem (hP 1) (mul_mem (hG 1) hd))) (hΨ 1),
    r, hr, fun z hz => ?_, fun h w => ?_⟩
  · show (Ψ 1).symm (P 1 (k (Ψ 1 (e z)))) = _
    rw [(hΨe z hz).1, hPk _ (hΨe z hz).2, Homeomorph.symm_apply_eq, (hΨe z hz).1]
  set F : X ≃ₜ X := (Ψ 1)⁻¹ * (P 1 * k) * Ψ 1
  have hk' : (P 1 * k) (e 0) = e 0 := (congrArg (P 1) hk0).trans (hPx 1)
  have hPk' : mapOfEq ((P 1 * k : X ≃ₜ X) : C(X, X)) hk' = mapOfEq (k : C(X, X)) hk0 :=
    (mapOfEq_eq_of_homotopicRel
      (homotopicRel_of_family hPs.continuous hP0 hPx (k : C(X, X)) hk0) hk0 hk').symm
  have hΨid : ∀ u, mapOfEq (Ψ 1 : C(X, X)) (hΨx 1) u = u := fun u => by
    have h1 := (homotopicRel_of_family hΨs.continuous hΨ0 hΨx (ContinuousMap.id X) rfl).symm
    rw [ContinuousMap.comp_id] at h1
    rw [mapOfEq_eq_id_of_homotopicRel h1]
    rfl
  have hcomm : (Ψ 1 : C(X, X)).comp (F : C(X, X)) =
      ((P 1 * k : X ≃ₜ X) : C(X, X)).comp (Ψ 1 : C(X, X)) :=
    ContinuousMap.ext fun y => (Ψ 1).apply_symm_apply _
  have hl : ((Ψ 1 : C(X, X)).comp (F : C(X, X))) (e 0) = e 0 :=
    (congrArg (Ψ 1) h).trans (hΨx 1)
  have hr' : (((P 1 * k : X ≃ₜ X) : C(X, X)).comp (Ψ 1 : C(X, X))) (e 0) = e 0 :=
    (congrArg (P 1 * k) (hΨx 1)).trans hk'
  have key := mapOfEq_congr hcomm hl hr' (η w)
  rw [← DFunLike.congr_fun (mapOfEq_comp _ _ h (hΨx 1) hl) (η w),
    ← DFunLike.congr_fun (mapOfEq_comp _ _ (hΨx 1) hk' hr') (η w), MonoidHom.comp_apply,
    MonoidHom.comp_apply, hΨid, hΨid, hPk'] at key
  exact key.trans (hk w)

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
