/-
A framing which is loosely presented by the diagram of a bent Heegaard surface.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LocalCircle
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BendFans

/-!
# Loosely presented framings and bends

A framing which is presented up to homotopy by a diagram on a Heegaard surface, and turned around a
bend of the surface, is presented up to homotopy by the diagram on the bent surface with the two
ovals of the bend.

## Main results

* `IsLooselyPresented.bend`: the presentation by the new diagram.
-/

open Set Filter Metric Kuperberg Manifold Manifold3.KKT
open Canon.BirthModel (Space flat)
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h h' : M → ℝ} {g : ℕ}
  {α β : Fin g → Circle → M} {χ : VecThree → M} {ψ : OpenPartialHomeomorph M Space}

/-- **A chart of a surface which changes away from its unit ball** is kept near this ball. -/
theorem exists_isSurfaceChart_of_sign (hχ : IsSurfaceChart o h χ) {K : Set M} (hK : IsClosed K)
    (hχK : Disjoint K (χ '' closedBall 0 1))
    (hs : ∀ p ∉ K, SignType.sign (h' p) = SignType.sign (h p)) :
    ∃ χ', IsSurfaceChart o h' χ' ∧ ∀ᶠ v in 𝓝ˢ (closedBall 0 1), χ' v = χ v := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : VecThree) 1).exists_cthickening_subset_open
    (hK.isOpen_compl.preimage hχ.1.continuous) fun v hv h1 =>
      disjoint_left.1 hχK h1 (mem_image_of_mem χ hv)
  rw [cthickening_closedBall hδ.le zero_le_one] at hsub
  obtain ⟨χ', h1, h2, h3⟩ := exists_isSurfaceChart_range_subset hχ (r := δ / 2 + 1) (R := δ + 1)
    (by positivity) (by linarith)
  refine ⟨χ', ⟨h1.1, h1.2.1, h1.2.2.1, fun v => ?_⟩, ?_⟩
  · obtain ⟨w, hw, e⟩ := h3 ⟨v, rfl⟩
    rw [← h1.2.2.2, hs]
    exact e ▸ hsub (ball_subset_closedBall hw)
  · filter_upwards [isOpen_ball.mem_nhdsSet.2 (closedBall_subset_ball (x := (0 : VecThree))
      (show (1 : ℝ) < δ / 2 + 1 by linarith))] with v hv using h2 v (mem_ball_zero_iff.1 hv).le

omit [IsManifold (𝓡 3) ∞ M] in
/-- The two ovals of a bend lie in the image of its chart. -/
theorem IsBentSurface.bendOval_mem_target (hb : IsBentSurface h h' ψ) {d : ℝ} (hd : d = 1 ∨ d = -1)
    (z : Circle) : bendOval d z ∈ ψ.target ∧ bendFlip (bendOval d z) ∈ ψ.target := by
  have h1 : ‖bendOval d z‖ ≤ 128 := by
    rw [← Circle.exp_arg z]
    linarith [norm_bendOval_lt hd (Complex.arg z)]
  exact ⟨hb.closedBall_subset (mem_closedBall_zero_iff.2 h1),
    hb.closedBall_subset (mem_closedBall_zero_iff.2 (by rwa [bendFlip.norm_map]))⟩

variable [T2Space M] [CompactSpace M]

/-- **The framing turned around a bend** is loosely presented by the diagram on the bent surface. -/
theorem IsLooselyPresented.bend (hF : IsLooselyPresented o F h α β χ)
    (hD : Manifold3.IsHeegaardDiagram g {p | h p ≤ 0} {p | 0 ≤ h p} α β)
    (hb : IsBentSurface h h' ψ)
    (hFψ : ∀ y ∈ closedBall (0 : Space) 128, ∀ v : VecThree,
      F (ψ.symm y) v = mfderiv (𝓡 3) (𝓡 3) ψ.symm y (!₂[v 2, v 0, v 1] : VecThree))
    (hα : ∀ i, Disjoint ψ.source (range (α i))) (hβ : ∀ j, Disjoint ψ.source (range (β j)))
    (hχψ : Disjoint ψ.source (χ '' closedBall 0 1)) :
    ∃ χ' : VecThree → M, χ' 0 = χ 0 ∧
      IsLooselyPresented o (lastTurnFrame F (chartAngle ψ bendAngle)) h'
        (Fin.cons (fun z => ψ.symm (bendOval 1 z)) α)
        (Fin.cons (fun z => ψ.symm (bendFlip (bendOval (-1) z))) β) χ' := by
  have hsource : ∀ y ∈ closedBall (0 : Space) 128, ψ.symm y ∈ ψ.source := fun y hy =>
    ψ.map_target (hb.closedBall_subset hy)
  have hclosed : IsClosed (ψ.symm '' closedBall (0 : Space) 60) :=
    ((isCompact_closedBall (0 : Space) 60).image_of_continuousOn (ψ.continuousOn_symm.mono
      ((closedBall_subset_closedBall (by norm_num)).trans hb.closedBall_subset))).isClosed
  obtain ⟨χ', hχ', hχχ⟩ := exists_isSurfaceChart_of_sign (h' := h') hF.chart hclosed
    (hχψ.mono_left (by
      rintro _ ⟨y, hy, rfl⟩
      exact hsource y (closedBall_subset_closedBall (by norm_num) hy)))
    fun p => hb.sign_eq_sign
  have he : ∀ v : VecThree, ‖v‖ ≤ 1 → χ' v = χ v := fun v hv =>
    hχχ.self_of_nhdsSet v (mem_closedBall_zero_iff.2 hv)
  have hcomp : ∀ {γ : Fin g → Circle → M},
      IsConnected (({p | h p ≤ 0} ∩ {p | 0 ≤ h p}) \ ⋃ j, range (γ j)) →
      (∀ j, Disjoint ψ.source (range (γ j))) → (∀ j z, χ 0 ≠ γ j z) →
      ψ.symm 0 ∈ connectedComponentIn ({p | h p = 0} \ ⋃ j, range (γ j)) (χ 0) := by
    intro γ hγ hψ hχγ
    rw [show {p | h p ≤ 0} ∩ {p | 0 ≤ h p} = {p | h p = 0} from
      ext fun p => (le_antisymm_iff (a := h p)).symm] at hγ
    refine hγ.isPreconnected.subset_connectedComponentIn ⟨apply_eq_zero_of_mem hF.chart rfl, ?_⟩
      subset_rfl ⟨?_, ?_⟩
    · rintro h1
      obtain ⟨j, z, hz⟩ := mem_iUnion.1 h1
      exact hχγ j z hz.symm
    · show h (ψ.symm 0) = 0
      rw [← sign_eq_zero_iff, hb.sign_eq 0 (by simp)]
      simp [flat]
    · rintro h1
      obtain ⟨j, hj⟩ := mem_iUnion.1 h1
      exact disjoint_left.1 (hψ j) (hsource 0 (by simp)) hj
  have hχv : ∀ v : VecThree, ‖v‖ ≤ 1 → χ v ∉ ψ.source := fun v hv h1 =>
    disjoint_left.1 hχψ h1 (mem_image_of_mem χ (mem_closedBall_zero_iff.2 hv))
  refine ⟨χ', he 0 (by simp), hχ', fun v hv i z => ?_, ?_, ?_⟩
  · rw [he v hv]
    cases i using Fin.cases with
    | zero =>
      exact ⟨fun h1 => hχv v hv (h1 ▸ ψ.map_target (hb.bendOval_mem_target (.inl rfl) z).1),
        fun h1 => hχv v hv (h1 ▸ ψ.map_target (hb.bendOval_mem_target (.inr rfl) z).2)⟩
    | succ i => exact hF.off v hv i z
  · exact (hF.lower.bend_lower hb hFψ hF.chart (fun i => (hD.lower_isEmbedding i).continuous) hα hχψ
      (fun v hv i z => (hF.off v hv i z).1) (hcomp hD.lower_connected hα fun i z =>
        (hF.off 0 (by simp) i z).1) (.inl rfl)).congr_chart (.inr rfl) hχχ
  · exact (hF.upper.bend_upper hb hFψ hF.chart (fun i => (hD.upper_isEmbedding i).continuous) hβ hχψ
      (fun v hv i z => (hF.off v hv i z).2) (hcomp hD.upper_connected hβ fun i z =>
        (hF.off 0 (by simp) i z).2) (.inr rfl)).congr_chart (.inl rfl) hχχ

end FurtherProofs.KuperbergFramed
