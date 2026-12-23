/-
The results of surgery on framed links: those of the proofs and the official ones.
-/
import Canon.Lemmas.Clasper.FramedSurgeryResult
import Canon.Lemmas.Links2.Proofs.FramedSurgery.Gluing

/-!
# The results of surgery on framed links in the two forms

The proofs say that an oriented manifold is a result of surgery on a framed link with
`Canon.IsFramedSurgery`; the link is given by open tubes `τ i : S¹ × ℂ → M`.  The official relation
is `Clasper.IsTubeSurgery`, for solid tori with an angle as first coordinate.  For the same tubes
the two relations have the same results.

## Main results

* `Published2.Links.FramedSurgery.exists_isFramedSurgeryGluing_iff`: a map presents a result in one
  form exactly when it does in the other.
* `Published2.Links.FramedSurgery.isFramedSurgery_iff_isTubeSurgery`: the results agree.
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace Published2.Links.FramedSurgery

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold J ∞ M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J' ∞ N]
  {ι : Type*} {o : Manifold.Orientation J M} {o' : Manifold.Orientation J' N} {f : M → N}

/-- An official framed surgery uses only the values of the new solid tori on the open unit disc. -/
theorem isFramedSurgery_congr {κ : ι → ℝ × ℂ → M} {ν ν' : ι → ℝ × ℂ → N}
    (h : Clasper.IsFramedSurgery o κ o' f ν)
    (hν : ∀ i, EqOn (ν' i) (ν i) (univ ×ˢ ball (0 : ℂ) 1)) :
    Clasper.IsFramedSurgery o κ o' f ν' := by
  obtain ⟨hκ, hsm, hinj, hor, hνs, hνo, hνi, hcore, hcover, hglue⟩ := h
  refine ⟨hκ, hsm, hinj, hor, fun i => (hνs i).congr (hν i), fun i q hq =>
    (hνo i q hq).congr_of_eventuallyEq ?_, fun i j q hq q' hq' => ?_, fun i s => ?_, ?_,
    fun i t φ r hr => ?_⟩
  · exact (hν i).symm.eventuallyEq_of_mem ((isOpen_univ.prod isOpen_ball).mem_nhds hq)
  · rw [hν i hq, hν j hq']
    exact hνi i j q hq q' hq'
  · rw [hν i ⟨mem_univ _, mem_ball_self one_pos⟩]
    exact hcore i s
  · rwa [iUnion_congr fun i => (hν i).image_eq]
  · rw [hglue i t φ r hr, hν i ⟨mem_univ _, ?_⟩]
    simpa [Complex.norm_exp, abs_of_pos hr.1] using hr.2

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- **One map presents results in both forms.**  Let open tubes `τ i : S¹ × ℂ → M` give a framed
link in an oriented manifold without boundary.  Some new tubes make a map `f` a gluing of the proofs
exactly when some new solid tori make it an official framed surgery along the same tubes. -/
theorem exists_isFramedSurgeryGluing_iff [BoundarylessManifold J M] {τ : ι → Circle × ℂ → M}
    (hτ : Canon.IsFramedLinkTubes o.toOther τ) (o' : Manifold.Orientation J' N) (f : M → N) :
    (∃ σ, Canon.IsFramedSurgeryGluing o.toOther o'.toOther τ σ f) ↔
      ∃ ν, Clasper.IsFramedSurgery o (fun i => Canon.solidTorusCover (τ i)) o' f ν := by
  classical
  refine ⟨fun ⟨_, g⟩ => ⟨_, isFramedSurgery g⟩, fun ⟨ν, h⟩ => ?_⟩
  let σ : ι → Circle × ℂ → N := fun i p => if ‖p.2‖ < 1 then ν i (-Complex.arg (p.1 : ℂ), p.2) else
    f (τ i (Canon.exchangeCircles p))
  refine ⟨σ, isFramedSurgeryGluing hτ (isFramedSurgery_congr h fun i q hq => ?_) (fun i p hp => ?_)
    fun p _ hp => absurd hp (Canon.not_isBoundaryPoint _)⟩
  · have h1 : ‖q.2‖ < 1 := mem_ball_zero_iff.1 hq.2
    refine (if_pos h1).trans ((h.2.2.2.2.2.2.1 i i (-Complex.arg (Circle.exp (-q.1) : ℂ), q.2)
      ⟨mem_univ _, hq.2⟩ q hq).2 ⟨rfl, rfl, (Canon.circleExp_eq_iff_cexp _ _).1 ?_⟩)
    rw [Circle.exp_neg, Circle.exp_arg, Circle.exp_neg, inv_inv]
  · have h0 : p.2 ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hp)
    have h1 : ¬ ‖(Canon.exchangeCircles p).2‖ < 1 := by
      rw [Canon.norm_exchangeCircles_snd]
      exact hp.not_gt
    exact ((if_neg h1).trans (by rw [Canon.exchangeCircles_exchangeCircles h0])).symm

end General

variable {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {ι : Type*} {τ : ι → Circle × ℂ → M}

/-- **The results of surgery on a framed link agree.**  Let open tubes `τ i : S¹ × ℂ → M` give a
framed link in an oriented 3-manifold.  An oriented 3-manifold is a result of surgery on this link
in the sense of the proofs exactly when it is one in the official sense. -/
theorem isFramedSurgery_iff_isTubeSurgery (hτ : Canon.IsFramedLinkTubes oM.toOther τ) :
    Canon.IsFramedSurgery oM.toOther oN.toOther τ ↔
      Clasper.IsTubeSurgery oM (fun i => Canon.solidTorusCover (τ i)) oN := by
  constructor
  · rintro ⟨σ, ψ, g⟩
    have := (isFramedSurgery g).t2Space
    exact Clasper.isTubeSurgery_of_isFramedSurgery ⟨σ, ψ, g⟩
  · rintro ⟨c, e, L, T, hT, hS⟩
    obtain ⟨f, ν, h⟩ := Clasper.exists_isFramedSurgery_of_isOrientedDehnSurgery hS
    have h1 := h.reindex e.symm
    simp only [hT, e.apply_symm_apply] at h1
    obtain ⟨σ, g⟩ := (exists_isFramedSurgeryGluing_iff hτ oN f).2 ⟨_, h1⟩
    exact ⟨σ, f, g⟩

end Published2.Links.FramedSurgery
