import Canon.Lemmas.Links.Proofs.Skein.InnerVectors
import Canon.Other.Proofs.Lemmas.Skein.UprightArc.EndMove
import Canon.Other.Proofs.Lemmas.Skein.UprightArc.Turns

/-!
# Smooth stated tangles with given ends

On an oriented surface with boundary there is a smooth stated tangle of arcs with given places and
signs of the ends, as soon as the two ends of each arc lie in one component of the surface.

## Main results

* `Published.Links.TangleEnds.exists_statedTangle`: the tangle.
-/

noncomputable section

open Set Filter Bundle Function
open Canon.Skein
open Published.Links.InnerVectors
open scoped Manifold ContDiff Topology

namespace Published.Links.TangleEnds

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Canon.ManifoldOrientation (𝓡∂ 2) F}
  {ψ : EuclideanHalfSpace 2 → F}

/-- In a half plane chart, the vector along the edge at the point straight above the middle of the
edge at distance `c`. -/
def edgeVector (ψ : EuclideanHalfSpace 2 → F) (c : ℝ) : TangentBundle (𝓡∂ 2) F :=
  tangentMap (𝓡∂ 2) (𝓡∂ 2) ψ ⟨edgeCoordsPoint ⟨0, c⟩, edgeCoords 1⟩

theorem contMDiffOn_edgeVector (hψ : IsPositiveHalfPlaneChart o ψ) {c : ℝ → ℝ} {J : Set ℝ}
    (hc : ContDiffOn ℝ ∞ c J) (h0 : ∀ t ∈ J, 0 ≤ c t) :
    ContMDiffOn 𝓘(ℝ) (𝓡∂ 2).tangent ∞ (fun t => edgeVector ψ (c t)) J := by
  have h1 : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
      (fun t => edgeFramed ⟨0, c t⟩ 0 1 0) J := by
    refine contMDiffOn_edgeFramed ((hc.smul (contDiffOn_const (c := Complex.I))).congr fun t _ =>
      Complex.ext ?_ ?_) contDiffOn_const contDiffOn_const contDiffOn_const h0 <;> simp
  have h2 : ContMDiff thickeningModel (𝓡∂ 2) ∞
      (fun q : EuclideanHalfSpace 2 × ℝ => ψ q.1) := hψ.2.1.comp contMDiff_fst
  refine ((h2.contMDiff_tangentMap (m := ∞) le_rfl).comp_contMDiffOn h1).congr fun t _ => ?_
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  have h3 := mfderiv_comp (I := thickeningModel) (I' := 𝓡∂ 2) (I'' := 𝓡∂ 2) (g := ψ)
    (f := (Prod.fst : EuclideanHalfSpace 2 × ℝ → _)) (edgeCoordsPoint ⟨0, c t⟩, (0 : ℝ))
    (hψ.2.1.mdifferentiableAt (by simp)) mdifferentiableAt_fst
  rw [mfderiv_fst] at h3
  exact (DFunLike.congr_fun h3 (edgeCoords 1, (0 : ℝ))).symm

/-- The time from `t` to an end of the unit interval. -/
def fromEnd (b : Bool) (t : ℝ) : ℝ := cond b (1 - t) t

theorem hasDerivAt_fromEnd (b : Bool) (t : ℝ) : HasDerivAt (fromEnd b) (cond b (-1) 1) t := by
  cases b
  exacts [hasDerivAt_id t, (hasDerivAt_id t).const_sub 1]

theorem contDiff_fromEnd (b : Bool) : ContDiff ℝ ∞ (fromEnd b) := by
  cases b
  exacts [contDiff_id, contDiff_const.sub contDiff_id]

theorem fromEnd_nonneg (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ fromEnd b t := by
  cases b
  exacts [ht.1, sub_nonneg.2 ht.2]

/-- A smooth arc inside the surface but for its transversal ends on the boundary, with a nonzero
vector at each point, which is not tangent to the arc at the times closer than `ε` to the ends. -/
structure IsGuidedArc (G : ℝ → TangentBundle (𝓡∂ 2) F) (ε : ℝ) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2).tangent ∞ G (Icc 0 1)
  ne_zero : ∀ t ∈ Icc (0 : ℝ) 1, (G t).2 ≠ 0
  interior : ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (G t).proj
  boundary : ∀ b, (𝓡∂ 2).IsBoundaryPoint (G (endTime b)).proj
  transverse : ∀ b, shadowVelocity (fun t => (G t).proj) (endTime b) 0 ≠ 0
  independent : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1, fromEnd b t < ε →
    LinearIndependent ℝ ![shadowVelocity (fun t => (G t).proj) t, (G t).2]

/-- A smooth function that is the identity up to `1 / 4` and then rises to the constant `1`. -/
theorem exists_ramp : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ s ≤ 1 / 4, ρ s = s) ∧
    (∀ s, 1 / 2 ≤ s → ρ s = 1) ∧ ∀ s > 0, 0 < ρ s := by
  refine ⟨fun s => 1 - (1 - s) * Real.smoothTransition (2 - 4 * s),
    contDiff_const.sub ((contDiff_const.sub contDiff_id).mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id)))), fun s hs => ?_, fun s hs => ?_,
    fun s hs => ?_⟩
  · simp [Real.smoothTransition.one_of_one_le (show 1 ≤ 2 - 4 * s by linarith)]
  · simp [Real.smoothTransition.zero_of_nonpos (show 2 - 4 * s ≤ 0 by linarith)]
  · have h0 := Real.smoothTransition.nonneg (2 - 4 * s)
    have h1 := Real.smoothTransition.le_one (2 - 4 * s)
    rcases le_or_gt s 1 with h | h
    · nlinarith
    · nlinarith

/-- Two boundary points in one component of the surface are the ends of a guided arc. -/
theorem exists_isGuidedArc (o : Canon.ManifoldOrientation (𝓡∂ 2) F) {z : Bool → F}
    (hz : ∀ b, (𝓡∂ 2).IsBoundaryPoint (z b)) (h : Joined (z false) (z true)) :
    ∃ G : ℝ → TangentBundle (𝓡∂ 2) F, ∃ ε > 0, IsGuidedArc G ε ∧
      ∀ b, (G (endTime b)).proj = z b := by
  choose ψ hψ hψz _ using fun b => exists_isPositiveHalfPlaneChart (o := o) (hz b) univ_mem
  have hne : ∀ b c, (edgeVector (ψ b) c).2 ≠ 0 := fun b c h => by
    have h1 := ((hψ b).bijective_differential _).1 (h.trans (map_zero _).symm)
    exact one_ne_zero (edgeCoords_injective (h1.trans (map_zero edgeCoords).symm))
  have hint : ∀ b c, 0 < c → (𝓡∂ 2).IsInteriorPoint (edgeVector (ψ b) c).proj := fun b c hc => by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro h
    have h1 := (hψ b).zero_of_isBoundaryPoint h
    rw [val_edgeCoordsPoint hc.le, edgeCoords_apply] at h1
    exact hc.ne' (by simpa using h1)
  have hside : ∀ b, Joined (z b) (edgeVector (ψ b) 1).proj := fun b => by
    rw [← hψz b]
    exact (PathConnectedSpace.joined _ _).map (hψ b).1.continuous
  obtain ⟨f, hf, hfi, ε, hε, h0, h1⟩ := exists_contMDiff_innerVectors one_lt_rank_plane
    ⟨hne false 1, hint false 1 one_pos⟩ ⟨hne true 1, hint true 1 one_pos⟩
    (((hside false).symm.trans h).trans (hside true))
  obtain ⟨ρ, hρ, hρ0, hρ1, hρp⟩ := exists_ramp
  set δ := min ε (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min hε (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  let c : Bool → ℝ → ℝ := fun b t => ρ (fromEnd b t / δ)
  let G : ℝ → TangentBundle (𝓡∂ 2) F := fun t => if fromEnd false t < δ then
    edgeVector (ψ false) (c false t) else if fromEnd true t < δ then
      edgeVector (ψ true) (c true t) else f t
  have hG : ∀ b t, fromEnd b t < δ → G t = edgeVector (ψ b) (c b t) := fun b t ht => by
    cases b
    · exact if_pos ht
    · have h2 : ¬ fromEnd false t < δ := fun h => by
        change t < δ at h
        change 1 - t < δ at ht
        linarith
      exact (if_neg h2).trans (if_pos ht)
  have hGf : ∀ t, (∀ b, δ / 2 < fromEnd b t) → G t = f t := fun t ht => by
    have h2 : ∀ b, c b t = 1 := fun b => hρ1 _ (by rw [le_div_iff₀ hδ0]; linarith [ht b])
    by_cases h3 : fromEnd false t < δ
    · rw [hG _ _ h3, h2]
      exact (h0 t (h3.le.trans hδε)).symm
    by_cases h4 : fromEnd true t < δ
    · rw [hG _ _ h4, h2]
      change 1 - t < δ at h4
      exact (h1 t (by linarith)).symm
    · exact (if_neg h3).trans (if_neg h4)
  have hc0 : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ c b t := fun b t ht => by
    rcases (div_nonneg (fromEnd_nonneg b ht) hδ0.le).eq_or_lt with h2 | h2
    · exact (hρ0 0 (by norm_num)).ge.trans_eq (congrArg ρ h2)
    · exact (hρp _ h2).le
  have hnear : ∀ b t, fromEnd b t < δ → G =ᶠ[𝓝 t] fun s => edgeVector (ψ b) (c b s) :=
    fun b t ht => by
      filter_upwards [(contDiff_fromEnd b).continuous.continuousAt.eventually_lt
        continuousAt_const ht] with s hs
      exact hG b s hs
  have hfar : ∀ t, (¬ ∃ b, fromEnd b t < δ) → ∀ b, δ / 2 < fromEnd b t := fun t ht b => by
    push Not at ht
    linarith [ht b]
  have hzero : ∀ b, c b (endTime b) = 0 := fun b => by
    rw [← hρ0 0 (by norm_num)]
    exact congrArg ρ (by cases b <;> simp [fromEnd, endTime])
  have hstart : ∀ b, fromEnd b (endTime b) < δ / 4 := fun b => by
    rw [show fromEnd b (endTime b) = 0 by cases b <;> simp [fromEnd, endTime]]
    positivity
  have hend : ∀ b, (G (endTime b)).proj = z b := fun b => by
    rw [hG b _ ((hstart b).trans_le (by linarith)), hzero, ← hψz b]
    exact congrArg (ψ b) (congrArg halfPlanePoint (by ext i; fin_cases i <;> simp))
  have hvel : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1, fromEnd b t < δ / 4 →
      shadowVelocity (fun t => (G t).proj) t = Canon.differential (𝓡∂ 2) (𝓡∂ 2) (ψ b)
        (edgeCoordsPoint ⟨0, c b t⟩) (edgeCoords ⟨0, cond b (-1) 1 / δ⟩) := fun b t ht hb => by
    refine shadowVelocity_of_chart (hψ b) (ζ := fun u => ⟨0, c b u⟩) ht (hc0 b) ?_
      (((hnear b t (hb.trans_le (by linarith))).filter_mono nhdsWithin_le_nhds).fun_comp _)
    have h2 : HasDerivAt (c b) (cond b (-1) 1 / δ) t := by
      refine ((hasDerivAt_fromEnd b t).div_const δ).congr_of_eventuallyEq ?_
      filter_upwards [(contDiff_fromEnd b).continuous.continuousAt.eventually_lt
        continuousAt_const hb] with s hs
      exact hρ0 _ (by rw [div_le_iff₀ hδ0]; linarith)
    have e : ∀ x : ℝ, (⟨0, x⟩ : ℂ) = x • Complex.I := fun x => Complex.ext (by simp) (by simp)
    simpa only [e] using (h2.smul_const Complex.I).hasDerivWithinAt
  refine ⟨G, δ / 4, by positivity, ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun b => hend b ▸ hz b, fun b => ?_, fun b t ht hb => ?_⟩, hend⟩
  · by_cases h2 : ∃ b, fromEnd b t < δ
    · obtain ⟨b, hb⟩ := h2
      exact (contMDiffOn_edgeVector (hψ b) (hρ.comp ((contDiff_fromEnd b).div_const δ)).contDiffOn
        (hc0 b) t ht).congr_of_eventuallyEq ((hnear b t hb).filter_mono nhdsWithin_le_nhds)
        (hG b t hb)
    · refine (hf t).contMDiffWithinAt.congr_of_eventuallyEq (Filter.Eventually.filter_mono
        nhdsWithin_le_nhds ?_) (hGf t (hfar t h2))
      filter_upwards [Filter.eventually_all.2 fun b => continuousAt_const.eventually_lt
        (contDiff_fromEnd b).continuous.continuousAt (hfar t h2 b)] with s hs
      exact hGf s hs
  · by_cases h2 : ∃ b, fromEnd b t < δ
    · obtain ⟨b, hb⟩ := h2
      rw [hG b t hb]
      exact hne _ _
    · rw [hGf t (hfar t h2)]
      exact (hfi t).1
  · by_cases h2 : ∃ b, fromEnd b t < δ
    · obtain ⟨b, hb⟩ := h2
      rw [hG b t hb]
      refine hint _ _ (hρp _ (div_pos ?_ hδ0))
      cases b
      exacts [ht.1, sub_pos.2 ht.2]
    · rw [hGf t (hfar t h2)]
      exact (hfi t).2
  · rw [hvel b _ (endTime_mem b) (hstart b)]
    refine (hψ b).differential_ne_zero ?_ ?_
    · rw [hzero, val_edgeCoordsPoint le_rfl, edgeCoords_apply]
      simp
    · rw [edgeCoords_apply]
      cases b <;> simp [hδ0.ne']
  · rw [hvel b t ht hb, hG b t (hb.trans_le (by linarith))]
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    have h2 : edgeCoords (x • ⟨0, cond b (-1) 1 / δ⟩ + y • 1) = edgeCoords 0 := by
      refine ((hψ b).bijective_differential (edgeCoordsPoint ⟨0, c b t⟩)).1 ?_
      rw [map_add, map_smul, map_smul, map_zero, map_zero, map_add, map_smul, map_smul]
      exact hxy
    have h3 := edgeCoords_injective h2
    have h4 := congrArg Complex.im h3
    simp only [Complex.add_im, Complex.smul_im, Complex.one_im, Complex.zero_im, smul_eq_mul,
      mul_zero, add_zero] at h4
    exact ⟨(mul_eq_zero.1 h4).resolve_right (div_ne_zero (by cases b <;> simp) hδ0.ne'),
      by simpa using congrArg Complex.re h3⟩

/-- The heights of the `i`-th of `n` arcs, rising between levels of its own. -/
def level {n : ℕ} (i : Fin n) (t : ℝ) : ℝ := (i + 1 / 4 + t / 2) / n

theorem level_mem {n : ℕ} (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    level i t ∈ Ioo (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  rw [level]
  exact ⟨div_pos (by linarith [ht.1]) hn, (div_lt_one hn).2 (by linarith [ht.2])⟩

theorem level_inj {n : ℕ} {i j : Fin n} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : level i s = level j t) : i = j ∧ s = t := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  have h1 : (i : ℝ) + 1 / 4 + s / 2 = j + 1 / 4 + t / 2 := (div_left_inj' hn).1 h
  have h2 : i = j := Fin.ext <| le_antisymm
    (Nat.lt_succ_iff.1 (by exact_mod_cast (show (i : ℝ) < j + 1 by linarith [hs.1, ht.2])))
    (Nat.lt_succ_iff.1 (by exact_mod_cast (show (j : ℝ) < i + 1 by linarith [hs.2, ht.1])))
  subst h2
  exact ⟨rfl, by linarith⟩

theorem hasDerivAt_level {n : ℕ} (i : Fin n) (t : ℝ) : HasDerivAt (level i) (1 / 2 / n) t :=
  (((hasDerivAt_id t).div_const 2).const_add _).div_const _

theorem contDiff_level {n : ℕ} (i : Fin n) : ContDiff ℝ ∞ (level i) :=
  (contDiff_const.add (contDiff_id.div_const 2)).div_const _

/-- A horizontal vector is independent of a velocity that rises. -/
theorem linearIndependent_horizontal {v u : EuclideanSpace ℝ (Fin 2)} {h : ℝ} (hu : u ≠ 0)
    (hh : h ≠ 0) : LinearIndependent ℝ ![(v, h), (u, (0 : ℝ))] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h1 : a = 0 := by simpa [hh] using congrArg Prod.snd hab
  subst h1
  exact ⟨rfl, by simpa [hu] using congrArg Prod.fst hab⟩

/-- **Tangles with given ends.** There is a smooth stated tangle whose ends have given places on the
boundary and given signs, if the two ends of each arc lie in one component of the surface. -/
theorem exists_statedTangle (o : Canon.ManifoldOrientation (𝓡∂ 2) F) {κ : Type*} [Fintype κ]
    {z : κ → Bool → F} (hz : ∀ k b, (𝓡∂ 2).IsBoundaryPoint (z k b))
    (h : ∀ k, Joined (z k false) (z k true)) (σ : κ → Bool → ℤˣ) :
    ∃ (α : StatedTangle F) (e : Fin α.numArcs ≃ κ), ∀ i b,
      (α.endPoint (i, b)).proj.1 = z (e i) b ∧ α.state (i, b) = σ (e i) b := by
  let e := (Fintype.equivFin κ).symm
  choose G ε hε hG hGz using fun i => exists_isGuidedArc o (hz (e i)) (h (e i))
  let S := Real.smoothTransition
  let θ : Fin (Fintype.card κ) → ℝ → ℝ := fun i t =>
    S (fromEnd false t / ε i) * S (fromEnd true t / ε i) * (Real.pi / 2)
  let arc : Fin (Fintype.card κ) → ℝ → FramedPoint F := fun i t =>
    turnPoint ((G i t).proj, level i t) (G i t).2 1 (θ i t)
  have hθ : ∀ i, ContDiff ℝ ∞ (θ i) := fun i => by
    have h1 : ∀ b, ContDiff ℝ ∞ fun t => S (fromEnd b t / ε i) := fun b =>
      Real.smoothTransition.contDiff.comp ((contDiff_fromEnd b).div_const _)
    exact ((h1 false).mul (h1 true)).mul contDiff_const
  have hθ0 : ∀ i b, θ i (endTime b) = 0 := fun i b => by
    cases b <;> simp [θ, S, fromEnd, endTime]
  have hθ1 : ∀ i t, (∀ b, ε i ≤ fromEnd b t) → θ i t = Real.pi / 2 := fun i t ht => by
    have h1 : ∀ b, S (fromEnd b t / ε i) = 1 := fun b =>
      Real.smoothTransition.one_of_one_le ((one_le_div (hε i)).2 (ht b))
    simp [θ, h1]
  have hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, arcVelocity (fun u => (arc i u).proj) t =
      (shadowVelocity (fun u => (G i u).proj) t, 1 / 2 / (Fintype.card κ : ℝ)) :=
    fun i t ht => by
      refine (arcVelocity_prodMk ht (((contMDiff_proj _).comp_contMDiffOn (hG i).smooth
        t ht).mdifferentiableWithinAt (by simp))
        (hasDerivAt_level i t).differentiableAt.differentiableWithinAt).trans ?_
      rw [(hasDerivAt_level i t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      rfl
  have hT : IsTangleBand (fun i : Fin 0 => i.elim0) arc := by
    refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      fun i t ht => ?_, fun i j s hs t ht he => level_inj hs ht (congrArg Prod.snd he),
      fun i => i.elim0, fun i => i.elim0, fun i t ht => level_mem i ht, fun i => i.elim0,
      fun i => (hG i).interior, fun i => (hG i).boundary, fun i b => ?_, fun i t ht => ?_,
      fun i b => ⟨1, one_pos, ?_⟩, fun p q hpq _ he => hpq ?_⟩
    · exact contMDiffWithinAt_turnPoint ((hG i).smooth t ht) (contDiff_level i).contDiffWithinAt
        contDiffWithinAt_const (hθ i).contDiffWithinAt
    · rw [hvel i _ (endTime_mem b)]
      exact (hG i).transverse b
    · rw [hvel i t ht]
      by_cases h1 : ∃ b, fromEnd b t < ε i
      · obtain ⟨b, hb⟩ := h1
        have h2 := (hG i).independent b t ht hb
        exact linearIndependent_turned _ one_ne_zero (h2.ne_zero 0) (.inr h2)
      · push Not at h1
        have hn : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 i.pos
        have h2 : (arc i t).vector = ((G i t).2, (0 : ℝ)) := by
          show ((1 * Real.sin (θ i t)) • _, 1 * Real.cos (θ i t)) = _
          rw [hθ1 i t h1, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero, mul_one]
          exact Prod.ext (one_smul ℝ _) rfl
        rw [h2]
        exact linearIndependent_horizontal ((hG i).ne_zero t ht) (by positivity)
    · show ((1 * Real.sin (θ i (endTime b))) • _, 1 * Real.cos (θ i (endTime b))) = _
      rw [hθ0, Real.sin_zero, Real.cos_zero, mul_zero, mul_one]
      exact Prod.ext (zero_smul ℝ _) rfl
    · obtain ⟨h1, h2⟩ := level_inj (endTime_mem p.2) (endTime_mem q.2) he
      refine Prod.ext h1 ?_
      cases hp : p.2 <;> cases hq : q.2 <;> simp [hp, hq, endTime] at h2 ⊢
  exact ⟨⟨⟨0, _, _, arc, hT⟩, fun p => σ (e p.1) p.2⟩, e, fun i b => ⟨hGz i b, rfl⟩⟩

end Published.Links.TangleEnds
