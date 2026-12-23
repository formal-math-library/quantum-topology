import Canon.Lemmas.HigherFusion.Ribbon.Bundles.ConicallySmooth
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Field
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.OneSidedFunctions
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.ProperFamilies

/-!
# Fibre bundles up to bends along the walls

A family of manifolds with walls that is a fibre bundle up to bends along the walls is a fibre
bundle: near every parameter it is a product by maps that are smooth on either side of the walls,
and such a product structure can be replaced by one that is smooth across the walls.

## Main definitions

* `HigherFusion.ParameterSpace.IsSmoothOnSides`: functions that are smooth on either side.

## Main results

* `HigherFusion.FramedFamily.isFibreBundle_of_isSmoothOnSides`
-/

open Set Filter Topology LineFamily
open scoped ContDiff

noncomputable section

namespace HigherFusion

variable {Q : ParameterSpace}

/-- A function on a set `S` of points with parameters is smooth on either side of its part `H`: near
every point it is given by two smooth functions. -/
def ParameterSpace.IsSmoothOnSides (Q : ParameterSpace) {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Q.Points N → E) (S H : Set (Q.Points N)) : Prop :=
  ∀ x ∈ S, ∃ g, IsGivenOnSides Q.toVec f S H x g

namespace FramedFamily

variable {W : FramedFamily Q} {B B' : Set Q.Point}

/-- A chart at a point is a product structure. -/
theorem IsChartAt.isProductAt {w : Q.Points W.dim} {m : Set ℝ × Set ℝ}
    {φ : (Fin W.dim → ℝ) × Q.Vec → Fin 3 → ℝ} {κ : (Fin 3 → ℝ) × Q.Vec → Fin W.dim → ℝ}
    (h : W.IsChartAt B' w m φ κ) (hB : B ⊆ B') :
    IsProductAt (W.vectors B) (W.wallVectors B) (Q.vec '' B) (.proj 2) (Q.toVec w) m.1 m.2
      φ κ := by
  refine isProductAt_vectors ?_ ?_ h.contDiffAt h.contDiffAt_symm h.left_inv
    (h.mem_space.mono fun z hz hzB => hz.trans (and_iff_right (hB hzB)))
      (h.mem_wall.mono fun z hz _ hzS => hz.trans (and_iff_right hzS)) <;>
  rcases h.mem_wallModels with rfl | rfl | rfl | rfl | rfl <;> simp

/-- The members of the family have smooth proper functions. -/
theorem exists_isCompact_sublevel (hW : ∀ w ∈ W.space, w.2 ∈ B → ∃ m φ κ, W.IsChartAt B' w m φ κ)
    (hsub : W.wall ⊆ W.space) {b : Q.Point} (hb : b ∈ B) :
    ∃ f : (Fin W.dim → ℝ) → ℝ, (∀ y, (y, b) ∈ W.space → ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ f z) ∧
      ∀ R, IsCompact {y | (y, b) ∈ W.space ∧ f y ≤ R} := by
  have hg : ParameterSpace.IsSmooth (P := Q) fun _ => b := contDiff_const
  have hW' : ∀ w ∈ (W.pull fun _ : Q.Point => b).space, ∃ m φ κ,
      (W.pull fun _ : Q.Point => b).IsChartAt univ w m φ κ := fun w hw => by
    obtain ⟨m, φ, κ, h⟩ := hW _ hw hb
    have hB' : (fun _ : Q.Point => b) ⁻¹' B' = univ :=
      eq_univ_of_forall fun _ => (h.mem_space.self_of_nhds.1 hw).1
    exact ⟨m, _, _, hB' ▸ h.pull hg⟩
  obtain ⟨O, Z, -, hO, hZ, -, hs, -⟩ := exists_isOpen hW' (fun w hw => hsub hw) isClosed_univ
  have hc : Continuous fun y : Fin W.dim → ℝ => Q.toVec (y, b) :=
    ParameterSpace.continuous_toVec.comp (.prodMk_left b)
  have hs (y : Fin W.dim → ℝ) : (y, b) ∈ W.space ↔ Q.toVec (y, b) ∈ O ∩ Z := by
    rw [← hs, (Function.LeftInverse.injective Q.ofVec_toVec).mem_set_image]
    rfl
  obtain ⟨f, hf, -, hfc⟩ := exists_contDiffOn_isCompact_sublevel (hO.preimage hc)
  refine ⟨f, fun y hy => ?_, fun R => ?_⟩
  · filter_upwards [(hO.preimage hc).mem_nhds ((hs y).1 hy).1] with z hz
    exact hf.contDiffAt ((hO.preimage hc).mem_nhds hz)
  · refine (congrArg IsCompact (Set.ext fun y => ?_)).mp ((hfc R).inter_right (hZ.preimage hc))
    exact (and_right_comm.trans (and_congr_left fun _ => (hs y).symm))

/-- A family that is a product up to bends along the walls has isomorphic ends over the lines of a
contraction. -/
theorem hasIsomorphicEnds_of_isSmoothOnSides [FiniteDimensional ℝ Q.Vec] (hBB' : B ⊆ B')
    (hW : ∀ w ∈ W.space, w.2 ∈ B → ∃ m φ κ, W.IsChartAt B' w m φ κ) (hsub : W.wall ⊆ W.space)
    {b : Q.Point} (hb : b ∈ B) {τ σ : Q.Points W.dim → Fin W.dim → ℝ}
    (hτ : Q.IsSmoothOnSides τ {w ∈ W.space | w.2 ∈ B} W.wall)
    (hσ : Q.IsSmoothOnSides σ {w | (w.1, b) ∈ W.space ∧ w.2 ∈ B} {w | (w.1, b) ∈ W.wall})
    (h1 : ∀ w ∈ W.space, w.2 ∈ B → (τ w, b) ∈ W.space ∧ σ (τ w, w.2) = w.1 ∧
      ((τ w, b) ∈ W.wall ↔ w ∈ W.wall))
    (h2 : ∀ w : Q.Points W.dim, (w.1, b) ∈ W.space → w.2 ∈ B →
      (σ w, w.2) ∈ W.space ∧ τ (σ w, w.2) = w.1)
    {O : Set Q.Point} {ρ : Q.Vec × ℝ → Q.Point} (hρ : ContDiff ℝ ∞ fun v => Q.vec (ρ v))
    (hOB : ∀ b' ∈ O ∩ B, ∀ t, ρ (Q.vec b', t) ∈ B) :
    HasIsomorphicEnds (overLines (Q.vec '' (O ∩ B)) ρ (W.vectors B))
      (overLines (Q.vec '' (O ∩ B)) ρ (W.wallVectors B)) := by
  obtain ⟨f, hf, hfc⟩ := exists_isCompact_sublevel hW hsub hb
  set M := overLines (Q.vec '' (O ∩ B)) ρ (W.vectors B) with hM
  set H := overLines (Q.vec '' (O ∩ B)) ρ (W.wallVectors B) with hH
  let a : (Fin W.dim → ℝ) × Q.Vec × ℝ → Q.Points W.dim := fun z => (z.1, ρ z.2)
  have ha : ContDiff ℝ ∞ fun z => Q.toVec (a z) := contDiff_fst.prodMk (hρ.comp contDiff_snd)
  have hQ : IsEmbedding (Q.toVec (N := W.dim)) :=
    Function.LeftInverse.isEmbedding Q.ofVec_toVec Q.continuous_ofVec Q.continuous_toVec
  have hρB : ∀ v ∈ (Q.vec '' (O ∩ B)) ×ˢ (univ : Set ℝ), ρ v ∈ B := by
    rintro ⟨_, t⟩ ⟨⟨b', hb', rfl⟩, -⟩
    exact hOB b' hb' t
  have hMw : ∀ z, z ∈ M ↔ z.2 ∈ (Q.vec '' (O ∩ B)) ×ˢ univ ∧ a z ∈ W.space := fun z =>
    and_congr_right fun h => (toVec_mem_vectors (w := a z)).trans (and_iff_left (hρB _ h))
  have hMa : MapsTo a M {w ∈ W.space | w.2 ∈ B} := fun z hz =>
    ⟨((hMw z).1 hz).2, hρB _ ((hMw z).1 hz).1⟩
  have hHw : ∀ z ∈ M, z ∈ H ↔ a z ∈ W.wall := fun z hz =>
    (and_iff_right ((hMw z).1 hz).1).trans ((toVec_mem_wallVectors (w := a z)).trans
      ((and_iff_right (hMa hz).1).trans (and_iff_right (hMa hz).2)))
  refine hasIsomorphicEnds_of_isGivenOnSides (F := fun z => f (τ (a z))) (Y := Fin 3 → ℝ)
    (l := .proj 2) (B := Q.vec '' (O ∩ B)) (fun w hw => ?_)
      (fun z hz => ⟨hz.1, image_mono (fun y hy => And.intro hy.1 hy.2.1) hz.2⟩) ?_
  · obtain ⟨hwS, hwB⟩ := hMa hw
    obtain ⟨m, φ, κ, h⟩ := hW _ hwS hwB
    have hp := isProductAt_overLines hρ hOB (h.isProductAt hBB')
    obtain ⟨hτw, hστ, hτw'⟩ := h1 _ hwS hwB
    obtain ⟨g, hg⟩ := hτ _ (hMa hw)
    obtain ⟨g, hg, hτg⟩ := hg.exists_forall_eventuallyEq (hMa hw)
    obtain ⟨g, hg, hFg⟩ := (hg.comp (hQ.continuous_iff.2 ha.continuous) ha hMa hHw hw (k := f)
      fun i => (hτg i).self_of_nhdsWithin (hMa hw) Iff.rfl ▸ hf _ hτw).exists_forall_eventuallyEq hw
    -- the curve that is constant in the given product structure
    let p : ℝ → Q.Points W.dim := fun r => (τ (a w), ρ (w.2.1, w.2.2 + r))
    let c : ℝ → (Fin W.dim → ℝ) × Q.Vec × ℝ := fun r => (σ (p r), w.2.1, w.2.2 + r)
    have hwr : ∀ r : ℝ, (w.2.1, r) ∈ (Q.vec '' (O ∩ B)) ×ˢ (univ : Set ℝ) := fun r =>
      ⟨hw.1.1, trivial⟩
    have hpB : ∀ r, (p r).2 ∈ B := fun r => hρB _ (hwr _)
    have hpd : ContDiff ℝ ∞ fun r => Q.toVec (p r) :=
      contDiff_const.prodMk (hρ.comp (contDiff_const.prodMk (contDiff_const.add contDiff_id)))
    obtain ⟨g', hg'⟩ := hσ (p 0) ⟨hτw, hpB 0⟩
    obtain ⟨g', hg', hσg⟩ := hg'.exists_forall_eventuallyEq ⟨hτw, hpB 0⟩
    have hpt : Tendsto p (𝓝 0) (𝓝[{w | (w.1, b) ∈ W.space ∧ w.2 ∈ B}] (p 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hQ.continuous_iff.2 hpd.continuous).continuousAt,
        .of_forall fun r => ⟨hτw, hpB r⟩⟩
    have hσp : DifferentiableAt ℝ (fun r => σ (p r)) 0 :=
      (((hg'.contDiffAt true).self_of_nhds.comp 0 hpd.contDiffAt).differentiableAt
        (by simp)).congr_of_eventuallyEq ((hpt.eventually (hσg true)).mono fun r hr => hr Iff.rfl)
    have hcd : HasDerivAt c (deriv (fun r => σ (p r)) 0, (0, 1)) 0 :=
      hσp.hasDerivAt.prodMk ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id (0 : ℝ)).const_add _))
    have hc0 : c 0 = w := by
      simp only [c, p, add_zero]
      exact Prod.ext hστ rfl
    have hcτ : ∀ r, c r ∈ M ∧ τ (a (c r)) = τ (a w) := fun r =>
      ⟨(hMw _).2 ⟨hwr _, (h2 (p r) hτw (hpB r)).1⟩, (h2 (p r) hτw (hpB r)).2⟩
    have hcH : ∀ r, c r ∈ H ↔ w ∈ H := fun r => by
      rw [hHw _ hw, ← hτw', ← (hcτ r).2, (h1 _ (hMa (hcτ r).1).1 (hMa (hcτ r).1).2).2.2,
        hHw _ (hcτ r).1]
    obtain ⟨s, s', φ', κ', hp', hx⟩ := hp.exists_twist hc0 hcd
      (.of_forall fun r => ⟨(hcτ r).1, hcH r⟩) fun hwH => by
        have h3 := (isOpen_diff_of_mem_wallModels h.mem_wallModels).1.mem_nhds
          ⟨(hp.mem.self_of_nhds.1 hw).2.1, fun h3 => hwH (hp.mem_part.self_of_nhds.2 ⟨hw, h3⟩)⟩
        filter_upwards [((ContinuousLinearMap.continuous _).continuousAt.comp
          hp.contDiffAt.self_of_nhds.continuousAt).eventually h3, hp.mem_part] with z h4 h5
        exact ⟨h4.1, fun h6 => h4.2 (h5.1 h6).2⟩
    refine ⟨s, s', φ', κ', hp', g, hg, fun i => ?_⟩
    rw [hx]
    have h3 := ((hg.contDiffAt i).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    refine (HasFDerivAt.comp_hasDerivAt_of_eq 0 h3 hcd hc0.symm).unique
      ((hasDerivAt_const 0 (f (τ (a w)))).congr_of_eventuallyEq ?_)
    have h4 : Tendsto c (𝓝 0) (𝓝[M] w) := tendsto_nhdsWithin_iff.2
      ⟨hc0 ▸ hcd.continuousAt, .of_forall fun r => (hcτ r).1⟩
    filter_upwards [h4.eventually (hFg i)] with r hr
    exact (hr (hcH r)).symm.trans (congrArg f (hcτ r).2)
  · rintro _ ⟨b', hb', rfl⟩ R
    have hρc : Continuous fun q : (Fin W.dim → ℝ) × ℝ => (q.1, ρ (Q.vec b', q.2)) :=
      hQ.continuous_iff.2 (ha.continuous.comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
    have hσ' : ContinuousOn σ {w | (w.1, b) ∈ W.space ∧ w.2 ∈ B} := fun x hx =>
      have ⟨g, hg⟩ := hσ x hx
      hg.continuousWithinAt hx Q.continuous_toVec.continuousAt
    have hσc : ContinuousOn (fun q : (Fin W.dim → ℝ) × ℝ =>
        (σ (q.1, ρ (Q.vec b', q.2)), Q.vec b', q.2))
          ({y | (y, b) ∈ W.space ∧ f y ≤ R} ×ˢ Icc (0 : ℝ) 1) :=
      (hσ'.comp hρc.continuousOn fun q hq => ⟨hq.1.1, hOB b' hb' _⟩).prodMk
        (continuous_const.prodMk continuous_snd).continuousOn
    refine (congrArg IsCompact (Set.ext fun z => ⟨?_, ?_⟩)).mp
      (((hfc R).prod isCompact_Icc).image_of_continuousOn hσc)
    · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      obtain ⟨h3, h4⟩ := h2 (y, ρ (Q.vec b', t)) hy.1 (hOB b' hb' t)
      exact ⟨(hMw _).2 ⟨⟨⟨b', hb', rfl⟩, trivial⟩, h3⟩, rfl, ht, (congrArg f h4).trans_le hy.2⟩
    · obtain ⟨y, v, t⟩ := z
      rintro ⟨hz, rfl, ht, hR⟩
      obtain ⟨h3, h4, -⟩ := h1 _ (hMa hz).1 (hMa hz).2
      exact ⟨(_, t), ⟨⟨h3, hR⟩, ht⟩, Prod.ext h4 rfl⟩

/-- **Families that are fibre bundles up to bends along the walls are fibre bundles.**  Let a family
of manifolds with walls be near each of the parameters in `B` the product with the fibre, by maps
that are smooth on either side of the walls.  If the set `B` is near each of its points star-shaped,
up to the retraction to the parameters, then the family is a fibre bundle over `B`. -/
theorem isFibreBundle_of_isSmoothOnSides [FiniteDimensional ℝ Q.Vec] (hBB' : B ⊆ B')
    (hW : ∀ w ∈ W.space, w.2 ∈ B → ∃ m φ κ, W.IsChartAt B' w m φ κ) (hsub : W.wall ⊆ W.space)
    (hB : ∀ b ∈ B, ∀ᶠ b' in 𝓝[B] b, ∀ t ∈ Icc (0 : ℝ) 1,
      Q.retract (Q.vec b' + t • (Q.vec b - Q.vec b')) ∈ B)
    (h : ∀ b ∈ B, ∃ O ∈ 𝓝 b, ∃ τ σ : Q.Points W.dim → Fin W.dim → ℝ,
      Q.IsSmoothOnSides τ {w ∈ W.space | w.2 ∈ O ∩ B} W.wall ∧
        Q.IsSmoothOnSides σ {w | (w.1, b) ∈ W.space ∧ w.2 ∈ O ∩ B} {w | (w.1, b) ∈ W.wall} ∧
          (∀ w ∈ W.space, w.2 ∈ O ∩ B → (τ w, b) ∈ W.space ∧ σ (τ w, w.2) = w.1 ∧
            ((τ w, b) ∈ W.wall ↔ w ∈ W.wall)) ∧
              ∀ w, (w.1, b) ∈ W.space → w.2 ∈ O ∩ B →
                (σ w, w.2) ∈ W.space ∧ τ (σ w, w.2) = w.1) : W.IsFibreBundle B := by
  intro b hb
  obtain ⟨O, hO, τ, σ, hτ, hσ, h1, h2⟩ := h b hb
  have hbO : b ∈ O ∩ B := ⟨mem_of_mem_nhds hO, hb⟩
  have h3 : ∀ᶠ b' in 𝓝[O ∩ B] b, ∀ t ∈ Icc (0 : ℝ) 1,
      Q.retract (Q.vec b' + t • (Q.vec b - Q.vec b')) ∈ O ∩ B := by
    have h3 : ∀ᶠ b' in 𝓝 b, ∀ t ∈ Icc (0 : ℝ) 1,
        Q.retract (Q.vec b' + t • (Q.vec b - Q.vec b')) ∈ O := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      have hc : Continuous fun z : Q.Point × ℝ =>
          Q.retract (Q.vec z.1 + z.2 • (Q.vec b - Q.vec z.1)) := by
        have := Q.continuous_vec
        have := Q.continuous_retract
        fun_prop
      exact hc.continuousAt.eventually_mem (by simpa [Q.retract_vec] using hO)
    filter_upwards [nhdsWithin_le_nhds h3, nhdsWithin_mono b inter_subset_right (hB b hb)]
      with b' h4 h5 t ht using ⟨h4 t ht, h5 t ht⟩
  obtain ⟨O', hO', ρ, hρ, hOB⟩ := Q.exists_contraction h3
  have := exists_product_of_overLines hbO hOB (hasIsomorphicEnds_of_isSmoothOnSides
    (inter_subset_right.trans hBB') (fun w hw hwB => hW w hw hwB.2) hsub hbO hτ hσ h1 h2 hρ
      fun b' hb' => (hOB b' hb').2.2)
  rw [← inter_assoc] at this
  exact ⟨O' ∩ O, inter_mem hO' hO, this⟩

end FramedFamily

end HigherFusion

end
