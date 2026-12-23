/-
Isotopy of string links in vertical position is ambient isotopy relative to the end points.
-/
import Canon.Bridge.Proofs.Clasper.StringLink.Isotopy
import Canon.Bridge.Proofs.Clasper.StringLink.Transfer
import Canon.Lemmas.Links2.Proofs.StringLink.Vertical

/-!
# Isotopy of string links in vertical position

The classes of string links in a thickened surface are formed from string links in vertical
position, by smooth families with a common collar. This is the same as ambient isotopy of the links
that they trace, relative to the end points.

## Main result

* `Published2.Links.VerticalStringLink.isotopic_iff_equivalent`
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Published2.Links.VerticalStringLink

open Clasper Clasper.CylinderLink Canon.SurfaceStringLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] [T2Space S] {n : ℕ}

section Model

variable {x : Fin n → S} (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2))

/-- A string link over the model on Euclidean space. -/
def carried (γ : StringLink I x) : CylinderLink (I.transContinuousLinearEquiv e) x :=
  γ.mapDiffeomorph (cylinderDiffeomorph I e) fun _ => rfl

/-- Equivalence does not depend on the model. -/
theorem carried_equivalent_iff {γ γ' : StringLink I x} :
    (carried e γ).Equivalent (carried e γ') ↔ γ.Equivalent γ' := by
  have hP : ∀ p : Fin n × Bool, (cylinderDiffeomorph (S := S) I e).symm
      (x p.1, if p.2 then 1 else 0) = (x p.1, if p.2 then 1 else 0) := fun _ => rfl
  have hb : ∀ δ : StringLink I x,
      (carried e δ).mapDiffeomorph (cylinderDiffeomorph I e).symm hP = δ := fun δ =>
    Link.mapDiffeomorph_symm_mapDiffeomorph _ _ δ hP
  refine ⟨fun h0 => ?_, fun h0 => Link.Equivalent.mapDiffeomorph _ (fun _ => rfl) h0⟩
  rw [← hb γ, ← hb γ']
  exact h0.mapDiffeomorph _ hP

end Model

variable {x : Fin n ↪ I.interior S}

/-- The arcs of the link over the model on Euclidean space. -/
theorem arcs_carried (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) [FiniteDimensional ℝ E]
    (γ : Clasper.VerticalStringLink I x) (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (carried e γ.toStringLink).toSurface.arcs i t =
      (γ.strand i t, projIcc 0 1 zero_le_one (γ.height i t)) := by
  have h0 : (carried e γ.toStringLink).toSurface.arcs i t =
    γ.toStringLink.arc i (projIcc 0 1 zero_le_one t) := rfl
  rw [h0, γ.toStringLink_arc, coe_projIcc_of_mem ht]

/-- Isotopic string links in vertical position trace equivalent links. -/
theorem equivalent_of_isotopic [FiniteDimensional ℝ E] (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    {γ γ' : Clasper.VerticalStringLink I x} (h : γ.Isotopic γ') :
    γ.toStringLink.Equivalent γ'.toStringLink := by
  obtain ⟨Γ, ⟨⟨ε, hε, hc⟩, hs, hh⟩, rfl, rfl⟩ := h
  have hy : ∀ i, (I.transContinuousLinearEquiv e).IsInteriorPoint (x i : S) := fun i =>
    isInteriorPoint_transContinuousLinearEquiv e (x i).2
  have hm : min ε (1 / 2) ≤ ε := min_le_left _ _
  have hm' : min ε (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hstr : ∀ u i, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ ε ∨ 1 - ε ≤ t →
      (carried e (Γ u).toStringLink).toSurface.arcs i t = cylinderPoint (x i : S) t :=
    fun u i t ht ht' => by
      rw [arcs_carried e _ i ht, (hc u i t ht').1, (hc u i t ht').2]
      rfl
  refine (carried_equivalent_iff e).1 (equivalent_of_straightJoined hy
    ⟨fun i q => (carried e (Γ q.1).toStringLink).toSurface.arcs i q.2, min ε (1 / 2),
      ⟨fun i => ?_, fun u => ?_, fun i u => ?_, fun i u => ?_⟩, lt_min hε (by norm_num), hm',
      fun u => ⟨fun i t ht => ?_, fun i t ht => ?_⟩, fun i t _ => ⟨rfl, rfl⟩⟩)
  · have h0 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓡∂ 1)) ∞ (fun q : ℝ × ℝ => ((Γ q.1).strand i q.2,
        projIcc (0 : ℝ) 1 zero_le_one ((Γ q.1).height i q.2))) (univ ×ˢ Icc 0 1) :=
      (hs i).contMDiffOn.prodMk (contMDiffOn_projIcc.comp (hh i).contMDiff.contMDiffOn
        fun q hq => (Γ q.1).height_mem_Icc i hq.2)
    exact ((cylinderDiffeomorph I e).contMDiff.comp_contMDiffOn h0).congr fun q hq =>
      arcs_carried e _ i hq.2
  · have h0 := (carried e (Γ u).toStringLink).toSurface.toProperLink.isProperLinkFamily
    rwa [show (carried e (Γ u).toStringLink).toSurface.toProperLink.circle =
      fun i : Fin 0 => i.elim0 from funext fun i => i.elim0] at h0
  · exact (carried e (Γ u).toStringLink).toSurface.arc_zero i
  · exact (carried e (Γ u).toStringLink).toSurface.arc_one i
  · exact hstr u i t ⟨ht.1, by linarith [ht.2]⟩ (Or.inl (ht.2.trans hm))
  · exact hstr u i t ⟨by linarith [ht.1], ht.2⟩ (Or.inr (by linarith [ht.1]))

/-- String links in vertical position that trace equivalent links are isotopic. -/
theorem isotopic_of_equivalent [FiniteDimensional ℝ E] (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    {γ γ' : Clasper.VerticalStringLink I x}
    (h : γ.toStringLink.Equivalent γ'.toStringLink) : γ.Isotopic γ' := by
  have hy : ∀ i, (I.transContinuousLinearEquiv e).IsInteriorPoint (x i : S) := fun i =>
    isInteriorPoint_transContinuousLinearEquiv e (x i).2
  have hxi : Function.Injective fun i => (x i : S) := fun i j hij => x.injective (Subtype.ext hij)
  have hstr : ∀ δ : Clasper.VerticalStringLink I x, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ η ≤ ε, StraightBottom (fun i => (x i : S)) (carried e δ.toStringLink).toSurface.arcs η ∧
        StraightTop (fun i => (x i : S)) (carried e δ.toStringLink).toSurface.arcs η := fun δ => by
    obtain ⟨ε, hε, hε2, hc⟩ := δ.exists_collar
    have h0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ ε ∨ 1 - ε ≤ t →
        (carried e δ.toStringLink).toSurface.arcs i t = cylinderPoint (x i : S) t :=
      fun i t ht ht' => by
        rw [arcs_carried e _ i ht, (hc i t ht').1, (hc i t ht').2]
        rfl
    exact ⟨ε, hε, hε2.le, fun η hη =>
      ⟨fun i t ht => h0 i t ⟨ht.1, by linarith [ht.2]⟩ (Or.inl (ht.2.trans hη)),
        fun i t ht => h0 i t ⟨by linarith [ht.1], ht.2⟩ (Or.inr (by linarith [ht.1]))⟩⟩
  obtain ⟨ε, hε, hε2, h1⟩ := hstr γ
  obtain ⟨ε', hε', -, h1'⟩ := hstr γ'
  obtain ⟨Ψ, η, hΨ, hη, hη2, hs, he⟩ := straightJoined_of_joined hy hxi
    (joined_of_isIsotopic (isIsotopic_toSurface ((carried_equivalent_iff e).2 h)))
    (lt_min hε hε') ((min_le_left _ _).trans hε2) (h1 _ (min_le_left _ _)).1
    (h1 _ (min_le_left _ _)).2 (h1' _ (min_le_right _ _)).1 (h1' _ (min_le_right _ _)).2
  -- the members of the family as string links in vertical position
  have hv : ∀ u i, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ η ∨ 1 - η ≤ t →
      Ψ i (u, t) = ((x i : S), projIcc 0 1 zero_le_one t) := fun u i t ht ht' =>
    ht'.elim (fun ht' => (hs u).1 i t ⟨ht.1, ht'⟩) fun ht' => (hs u).2 i t ⟨ht', ht.2⟩
  have hL : ∀ u, ∃ δ : Clasper.VerticalStringLink I x,
      ∀ i (t : unitInterval), δ.toStringLink.arc i t = Ψ i (u, t) := fun u => by
    obtain ⟨L, hL⟩ := Link.exists_mapDiffeomorph_eq (cylinderDiffeomorph I e)
      (P := fun p : Fin n × Bool => ((x p.1 : S), if p.2 then 1 else 0)) (fun _ => rfl)
      (ofSurface hy ⟨⟨fun i => i.elim0, fun i t => Ψ i (u, t), hΨ.link u⟩,
        fun i => hΨ.start i u, fun i => hΨ.finish i u⟩)
    have hL' : ∀ i (t : unitInterval), L.arc i t = Ψ i (u, t) := fun i t => by
      have h0 := congrFun (congrFun (congrArg Link.arc hL) i) t
      exact h0
    obtain ⟨δ, hδ⟩ := exists_toStringLink_eq L hη fun i t ht => by
      rw [hL', hv u i t t.2 ht, projIcc_val]
    exact ⟨δ, fun i t => by rw [hδ, hL']⟩
  choose Γ hΓ using hL
  have hval : ∀ u i, ∀ t ∈ Icc (0 : ℝ) 1, (Γ u).strand i t = (Ψ i (u, t)).1 ∧
      (Γ u).height i t = ((Ψ i (u, t)).2 : ℝ) := fun u i t ht => by
    rw [← hΓ u i ⟨t, ht⟩]
    exact ⟨rfl, ((Γ u).coe_toStringLink_arc_snd i ⟨t, ht⟩).symm⟩
  have hcol : ∀ u i t, t ≤ η ∨ 1 - η ≤ t → (Γ u).strand i t = x i ∧ (Γ u).height i t = t :=
    fun u i t ht => by
      rcases le_or_gt t 0 with h0 | h0
      · exact ⟨(Γ u).strand_of_nonpos i h0, (Γ u).height_of_nonpos i h0⟩
      rcases le_or_gt 1 t with h2 | h2
      · exact ⟨(Γ u).strand_of_one_le i h2, (Γ u).height_of_one_le i h2⟩
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨h0.le, h2.le⟩
      rw [(hval u i t ht').1, (hval u i t ht').2, hv u i t ht' ht]
      exact ⟨rfl, coe_projIcc_of_mem ht'⟩
  have hend : ∀ u, ∀ δ : Clasper.VerticalStringLink I x, (∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      Ψ i (u, t) = (carried e δ.toStringLink).toSurface.arcs i t) → Γ u = δ := fun u δ h0 =>
    toStringLink_injective (Link.ext (fun i t => by
      rw [hΓ, h0 i t t.2, arcs_carried e δ i t.2]
      rfl) fun j => j.elim0)
  have hloc : ∀ t : ℝ, t ∉ Ioo (0 : ℝ) 1 → ∀ᶠ s in 𝓝 t, s ≤ η ∨ 1 - η ≤ s := fun t ht => by
    rcases le_or_gt t 0 with h0 | h0
    · filter_upwards [gt_mem_nhds (h0.trans_lt hη)] with s hs using Or.inl hs.le
    · have h1 : 1 ≤ t := not_lt.1 fun h1 => ht ⟨h0, h1⟩
      filter_upwards [lt_mem_nhds (show 1 - η < t by linarith)] with s hs using Or.inr hs.le
  have hsm : ∀ i, ∀ q : ℝ × ℝ, q.2 ∈ Ioo (0 : ℝ) 1 →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓡∂ 1)) ∞ (Ψ i) q := fun i q hq =>
    (cylinderDiffeomorph I e).symm.contMDiff.contMDiffAt.comp q
      ((hΨ.smooth i).contMDiffAt (prod_mem_nhds univ_mem (Icc_mem_nhds hq.1 hq.2)))
  refine ⟨Γ, ⟨⟨η, hη, hcol⟩, fun i q => ?_, fun i => contMDiff_iff_contDiff.1 fun q => ?_⟩,
    hend 0 γ fun i t ht => (he i t ht).1, hend 1 γ' fun i t ht => (he i t ht).2⟩
  · by_cases hq : q.2 ∈ Ioo (0 : ℝ) 1
    · refine (contMDiffAt_fst.comp q (hsm i q hq)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually (Icc_mem_nhds hq.1 hq.2)] with p hp
      exact (hval p.1 i p.2 hp).1
    · refine (contMDiffAt_const (c := (x i : S))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually (hloc q.2 hq)] with p hp
      exact (hcol p.1 i p.2 hp).1
  · by_cases hq : q.2 ∈ Ioo (0 : ℝ) 1
    · refine ((contMDiff_subtypeVal_Icc (n := ∞)).contMDiffAt.comp q
        (contMDiffAt_snd.comp q (hsm i q hq))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually (Icc_mem_nhds hq.1 hq.2)] with p hp
      exact (hval p.1 i p.2 hp).2
    · refine contDiff_snd.contMDiff.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually (hloc q.2 hq)] with p hp
      exact (hcol p.1 i p.2 hp).2

/-- String links in vertical position over a surface are isotopic exactly when the links that they
trace in the thickened surface are equivalent by an ambient isotopy relative to the end points. -/
theorem isotopic_iff_equivalent [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2)
    {γ γ' : Clasper.VerticalStringLink I x} :
    γ.Isotopic γ' ↔ γ.toStringLink.Equivalent γ'.toStringLink :=
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  ⟨equivalent_of_isotopic e, isotopic_of_equivalent e⟩

end Published2.Links.VerticalStringLink
