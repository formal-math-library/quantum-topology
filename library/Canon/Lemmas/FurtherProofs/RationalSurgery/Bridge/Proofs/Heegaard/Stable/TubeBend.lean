/-
A stabilisation of a Heegaard splitting is the pair of sides of a node of the next genus.
-/
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Bridge.Proofs.Heegaard.Stable.BendNode
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Heegaard.Stable.BendStabilisation

/-!
# A stabilisation is a bend

In the chart of a stabilisation the first piece is the lower half-space, which in the coordinates
of the model of a birth is the negative side of the model without critical points. So the side
bends by the model with a birth, and the isotopy of that model with the stabilisation model, read
in the chart, carries the bend onto the new first piece. As a bend of the low side of a node is
that of a node of the next genus, the two new pieces are the sides of such a node.

## Main results

* `Bridge.Stable.exists_chart_of_isLocalDiffeomorph`: an injective local diffeomorphism of space is
  the inverse of a chart.
* `Bridge.Stable.exists_node_of_isStabilisation`: the pieces of a stabilisation of a smooth
  splitting of genus `g` are carried onto the sides of a node of genus `g + 1`.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Bridge.Stable

open _root_.Bridge _root_.Bridge.Stable
open Canon Canon.BirthModel Bridge.HeegaardStable Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- An injective local diffeomorphism of space is the inverse of a chart. -/
theorem exists_chart_of_isLocalDiffeomorph {φ : Space → M}
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hinj : Injective φ) :
    ∃ e : OpenPartialHomeomorph M Space, e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧
      e.target = univ ∧ e.source = range φ ∧ ∀ q, e.symm q = φ q := by
  have hop : IsOpenEmbedding φ := .of_continuous_injective_isOpenMap hφ.contMDiff.continuous hinj
    hφ.isLocalHomeomorph.isOpenMap
  set e := (hop.toOpenPartialHomeomorph φ).symm
  have he : ∀ q, e.symm q = φ q := fun q => rfl
  refine ⟨e, e.mem_maximalAtlas_of_contMDiffOn ?_ ?_, by simp [e], by simp [e], he⟩
  · intro x hx
    obtain ⟨q, rfl⟩ : x ∈ range φ := by simpa [e] using hx
    obtain ⟨Ψ, hq, hΨ⟩ := hφ q
    have hnb : φ q ∈ Ψ.target := hΨ hq ▸ Ψ.map_source hq
    refine ((Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds hnb)).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
    filter_upwards [Ψ.open_target.mem_nhds hnb] with y hy
    have hy' : φ (Ψ.symm y) = y := (hΨ (Ψ.map_target hy)).trans (Ψ.right_inv hy)
    refine hinj ((show φ (e y) = y from ?_).trans hy'.symm)
    exact (he _).symm.trans (e.left_inv (by simp only [e]; simpa using ⟨_, hy'⟩))
  · exact hφ.contMDiff.contMDiffOn

variable {M : ClosedOrientedManifold 3}

/-- The pieces of a stabilisation of a smooth splitting of genus `g` are the images of the sides
of a node of genus `g + 1` under a diffeomorphism. -/
theorem exists_node_of_isStabilisation [ConnectedSpace M.carrier] {g : ℕ}
    {H₁ H₂ K₁ K₂ : Set M.carrier} (h : IsSmoothHeegaardSplitting g H₁ H₂)
    (hs : IsStabilisation H₁ H₂ K₁ K₂) :
    ∃ (N : SplittingNode M) (d : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier), N.genus = g + 1 ∧
      d '' closure N.middle.lowSide = K₁ ∧ d '' N.middle.lowSideᶜ = K₂ := by
  obtain ⟨φ, μ, hμ, hanti, hμ0, hμz, hφ, hinj, hφ₁, hφ₂, hK₁, hK₂⟩ := hs
  obtain ⟨N, hNg, hcl, hcompl⟩ := exists_node_of_isSmoothHeegaardSplitting h
  set U := N.middle.lowSide
  obtain ⟨e₀, he₀, he₀t, he₀s, he₀φ⟩ := exists_chart_of_isLocalDiffeomorph hφ hinj
  set e := e₀.transHomeomorph modelCoord.symm
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier :=
    transHomeomorph_mem_maximalAtlas_of_contDiff he₀ _ contDiff_modelCoord_symm
      contDiff_modelCoord
  have het : e.target = univ := by simp [e, he₀t]
  have hes : e.source = range φ := by simp [e, he₀s]
  have hsymm : ∀ p, e.symm p = φ (modelCoord p) := fun p => by simp [e, he₀φ]
  have hleft : ∀ x ∈ e.source, φ (modelCoord (e x)) = x := fun x hx => by
    rw [← hsymm, e.left_inv hx]
  have hU : ∀ x ∈ e.source, (x ∈ U ↔ flat 1 (-1) (e x) < 0) := fun x hx => by
    have h2 := Set.ext_iff.1 hφ₂ (modelCoord (e x))
    rw [mem_preimage, ← hcompl, mem_compl_iff, hleft x hx, mem_ofPred_eq,
      (modelCoord_apply (e x)).2.2] at h2
    rw [← not_iff_not, h2, not_lt]
    exact mul_nonneg_iff_of_pos_left scale_pos
  set V : Set M.carrier :=
    {x | (x ∈ e.source ∧ height 1 (-1) 0 (e x) < 0) ∨ (x ∉ e.source ∧ x ∈ U)}
  have hin : ∀ x ∈ e.source, (x ∈ U ↔ flat 1 (-1) (e x) < 0) ∧
      (x ∈ V ↔ height 1 (-1) 0 (e x) < 0) := fun x hx => ⟨hU x hx, by simp [V, hx]⟩
  have hout : ∀ x ∉ e.source, (x ∈ V ↔ x ∈ U) := fun x hx => by simp [V, hx]
  have hbend : IsBend U V := ⟨e, he, het ▸ subset_univ _, hin, hout⟩
  obtain ⟨N', hg', hV⟩ := hbend.exists_node (Relation.ReflTransGen.refl : IsFlowMovable 3 U U)
  obtain ⟨D, -, -, hD, -⟩ := exists_isIsotopyEnd_of_isFlowMovable hV
  obtain ⟨F, ψ, χ, -, hF, hψ, hχ, hψ0, hχψ, hψχ, hψf, hsign⟩ :=
    exists_isotopy_height_stabilisationModel ⟨hμ, hanti, hμ0, hμz⟩
  obtain ⟨k, -, hk, -, hk'⟩ := exists_chartIsotopy he (r := 60) (het ▸ subset_univ _) hψ hχ hψ0
    hχψ hψχ hψf
  -- the closure of the bend
  have hcore : IsClosed (e.symm '' closedBall (0 : Space) 128) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (e.continuousOn_symm.mono (het ▸ subset_univ _))).isClosed
  have hsame : ∀ x ∉ e.source, (x ∈ closure V ↔ x ∈ closure U) := fun x hx => by
    have hxc : x ∉ e.symm '' closedBall (0 : Space) 128 := by
      rintro ⟨p, -, rfl⟩
      exact hx (e.map_target (het ▸ mem_univ p))
    have hagree : ∀ y ∉ e.symm '' closedBall (0 : Space) 128, (y ∈ V ↔ y ∈ U) := fun y hy =>
      mem_iff_of_notMem_core hin hout fun hys => by
        by_contra! hlt
        exact hy ⟨e y, mem_closedBall_zero_iff.2 (by linarith), e.left_inv hys⟩
    simp only [mem_closure_iff_frequently]
    exact frequently_congr ((hcore.isOpen_compl.eventually_mem hxc).mono hagree)
  have hchart : ∀ x ∈ e.source, (x ∈ closure V ↔ height 1 (-1) 0 (e x) ≤ 0) := fun x hx =>
    mem_closure_iff_nonpos he (contDiff_height 1 (-1) 0) (fun p hp => fderiv_height_ne_zero hp)
      (fun y hy => (hin y hy).2) hx
  -- the isotopy in the chart carries the bend onto the new piece
  have hmem : ∀ x, k x ∈ K₁ ↔ x ∈ closure V := fun x => by
    by_cases hx : x ∈ e.source
    · rw [hk x hx, hsymm, hK₁, hchart x hx]
      have hsgn := hsign (e x)
      have hle : F (modelCoord (ψ 1 (e x))) ≤ 0 ↔ height 1 (-1) 0 (e x) ≤ 0 := by
        rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
        exact or_congr hsgn.1 hsgn.2
      rw [← hle, hF, mem_union, hinj.mem_set_image, ← mem_preimage, hφ₁]
      exact ⟨fun h => h.elim (fun h => .inl h) id, .inr⟩
    · rw [hk' x hx, hK₁, hsame x hx, hcl, mem_union,
        or_iff_left fun hxi => hx (hes ▸ image_subset_range _ _ hxi)]
  have hd : (D.symm.trans k) '' closure N'.middle.lowSide = K₁ := by
    rw [Diffeomorph.coe_trans, image_comp, ← hD, Diffeomorph.symm_image_image]
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (hmem x).2 hx, fun hy =>
      ⟨k.symm y, (hmem _).1 (by rwa [k.apply_symm_apply]), k.apply_symm_apply y⟩⟩
  refine ⟨N', D.symm.trans k, by omega, hd, ?_⟩
  rw [hK₂, ← hd, ← FurtherProofs.SmallFacts.closure_compl_closure_lowSide N'.middle]
  exact ((D.symm.trans k).toHomeomorph.image_closure _).trans
    (congrArg closure ((D.symm.trans k).toHomeomorph.image_compl _))

end FurtherProofs.RationalSurgery.Bridge.Stable

end
