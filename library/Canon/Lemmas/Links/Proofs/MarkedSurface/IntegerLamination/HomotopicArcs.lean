import Canon.Bridge.Proofs.MarkedSkein.Isotopy
import Canon.Lemmas.Links.Proofs.MarkedSurface.IntegerLamination.AmbientHomotopy
import Canon.Lemmas.Links.Proofs.MarkedSurface.IntegerLamination.BoundaryArc
import Canon.Lemmas.Links.Proofs.MarkedSurface.IntegerLamination.PunctureArc

/-!
# Homotopic simple arcs

Two simple arcs of a marked surface which are homotopic with fixed ends, through unmarked points of
the interior, are isotopic. This is proved by induction on the number of marked points in the
interior.

## Main statements

* `Published.Links.IntegerLamination.homotopicArcsIsotopic`: arcs whose ends are not the same point
  of the interior.
* `Published.Links.IntegerLamination.isIsotopic_of_isSingleArc`: arcs which an isotopy of the
  surface carries to each other.
-/

open Set Topology Real

namespace Published.Links.IntegerLamination

open Canon.MarkedSurface Canon.MarkedSurface.CurveDiagram

variable {M : Canon.MarkedSurface} {D D' : CurveDiagram M} {i : Fin D.numCurves}
  {i' : Fin D'.numCurves}

/-- A diagram isotopic to a single irreducible arc is a single irreducible arc. -/
theorem IsSingleArc.exists_of_isIsotopic (hD : IsSingleArc D i) (h : D.IsIsotopic D') :
    ∃ i', IsSingleArc D' i' := by
  obtain ⟨-, ε, hε⟩ := h.exists_matching hD.isIrreducible.1
  refine ⟨ε i, fun j ↦ ?_, ?_, hD.isIrreducible.of_isIsotopic h⟩
  · rw [← hD.eq (ε.symm j), ε.apply_symm_apply]
  · rw [← isArc_eq_of_single_isIsotopic (hε.single_isIsotopic i), hD.isArc]

/-- An isotopy which carries a simple arc to another gives a homotopy through simple arcs to an arc
that is isotopic to the second and leaves a given marked point on rays above the first axis. -/
theorem exists_isInnerHomotopy_ray (hD : IsSingleArc D i) (hD' : IsSingleArc D' i')
    (h : _root_.MarkedSurface.AmbientIsotopic (M.marked : Set M.carrier) D.image D'.image)
    (Q : PunctureChart M) :
    ∃ (E : CurveDiagram M) (k : Fin E.numCurves) (H : ℝ × ℝ → M.carrier), D'.IsIsotopic E ∧
      IsSingleArc E k ∧ IsInnerHomotopy (D.curve i) (E.curve k) H ∧
      (∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun t ↦ H (s, t)) (Ioo 0 1)) ∧
      ∀ b, E.curve k (endParam b) = Q.toFun 0 → ∃ σ > 0, ∃ θ ∈ Ioo 0 π,
        ∀ᶠ u in 𝓝[≥] (0 : ℝ), E.curve k (orient (!b) u) = Q.polar (σ * u) θ := by
  obtain ⟨G, hG, -, R, -, ℓ, σ, θ, hst, hθ⟩ := exists_isStraight_mem_Ioo hD'.isIrreducible.1 Q
  obtain ⟨j, hj⟩ := hD'.exists_of_isIsotopic hG
  obtain ⟨E, k, H, hE, hEG, ⟨a, ha⟩, hH, hinj⟩ := exists_isInnerHomotopy hD hj
    (_root_.MarkedSurface.exists_isotopy_trans h hG.ambientIsotopic)
  refine ⟨E, k, H, hG.trans _ _ _ (.symm _ _ (IsIsotopic.of_image_eq hEG)), hE, hH, hinj,
    fun b hb ↦ ?_⟩
  have hab : ∀ u, orient a (orient (!b) u) = orient (!!(a ^^ b)) u := fun u ↦ by
    cases a <;> cases b <;> simp
  obtain ⟨e, he⟩ := exists_ray hst hj.isArc (b := !(a ^^ b)) <| by
    rw [← orient_zero, ← Bool.not_not (a ^^ b), ← hab, orient_zero, Bool.not_not, ← ha, hb]
  exact ⟨σ e, hst.speed_pos e, θ e, hθ e, he.mono fun u hu ↦ by rw [ha, hab, hu]⟩

/-- **Homotopic simple arcs are isotopic** if their ends are not the same point of the interior. -/
theorem homotopicArcsIsotopic (M : Canon.MarkedSurface) : HomotopicArcsIsotopic M := by
  induction hn : ((M.marked : Set M.carrier) \ M.boundary).ncard using Nat.strong_induction_on
    generalizing M with | _ n ih =>
  intro D D' i i' H hD hD' h hends
  by_cases hM : M.BoundaryMarked
  · exact isIsotopic_of_boundaryMarked hM hD hD' h
  obtain ⟨p, hp, hb⟩ := not_subset.1 hM
  obtain ⟨Q, rfl⟩ := exists_punctureChart hp hb
  obtain ⟨E, k, K, hDE, hE, hK, -, hray⟩ :=
    exists_isInnerHomotopy_ray hD hD (MarkedSurface.exists_isotopy_refl _ _) Q
  obtain ⟨E', k', K', hDE', hE', hK', -, hray'⟩ :=
    exists_isInnerHomotopy_ray hD' hD' (MarkedSurface.exists_isotopy_refl _ _) Q
  have hH := (hK.symm.trans h).trans hK'
  have hbd : E.curve k 0 = E.curve k 1 → E.curve k 0 ∈ M.boundary := fun e ↦ by
    have e0 : E.curve k 0 = D.curve i 0 := hK.apply_endParam false
    have e1 : E.curve k 1 = D.curve i 1 := hK.apply_endParam true
    rw [e0] at e ⊢
    exact hends (e.trans e1)
  refine hDE.trans _ _ _ ((isIsotopic_of_ray hE hE' hH (fun b hb ↦ ?_)
    (fun b hb ↦ hray' b ((hH.apply_endParam b).trans hb)) (fun e0 e1 ↦ ?_) (fun e ↦ .inl (hbd e))
    fun F hF ↦ ih _ (hn ▸ hF) F rfl).trans _ _ _ (hDE'.symm _ _))
  · obtain ⟨σ, hσ, θ, -, h'⟩ := hray b hb
    exact ⟨σ, hσ, θ, h'⟩
  · exact absurd (e0 ▸ hbd (e0.trans e1.symm)) hb

/-- **Irreducible arcs which an isotopy of the surface carries to each other are isotopic through
smooth diagrams.** -/
theorem isIsotopic_of_isSingleArc (hD : IsSingleArc D i) (hD' : IsSingleArc D' i')
    (h : _root_.MarkedSurface.AmbientIsotopic (M.marked : Set M.carrier) D.image D'.image) :
    D.IsIsotopic D' := by
  by_cases hends : D.curve i 0 = D.curve i 1 → D.curve i 0 ∈ M.boundary
  · obtain ⟨E, k, H, hE, hEi, -, hH, -⟩ := exists_isInnerHomotopy hD hD' h
    exact (homotopicArcsIsotopic M hD hE hH hends).trans _ _ _ (IsIsotopic.of_image_eq hEi)
  push Not at hends
  obtain ⟨Q, hQ⟩ := exists_punctureChart (D.isTransverse.end_mem_marked hD.isArc false) hends.2
  obtain ⟨E, k, K, hDE, hE, hK, -, hray⟩ :=
    exists_isInnerHomotopy_ray hD hD (MarkedSurface.exists_isotopy_refl _ _) Q
  obtain ⟨E', k', H, hDE', hE', hH, hinj, hray'⟩ := exists_isInnerHomotopy_ray hE hD'
    (_root_.MarkedSurface.exists_isotopy_trans
    (_root_.MarkedSurface.exists_isotopy_symm hDE.ambientIsotopic) h) Q
  refine hDE.trans _ _ _ ((isIsotopic_of_ray hE hE' hH (fun b hb ↦ ?_)
    (fun b hb ↦ hray' b ((hH.apply_endParam b).trans hb)) (fun _ _ ↦ hinj) (fun e ↦ .inr ?_)
    fun F hF ↦ homotopicArcsIsotopic F).trans _ _ _ (hDE'.symm _ _))
  · obtain ⟨σ, hσ, θ, -, h'⟩ := hray b hb
    exact ⟨σ, hσ, θ, h'⟩
  · rw [hQ]
    exact hK.apply_endParam false

end Published.Links.IntegerLamination
