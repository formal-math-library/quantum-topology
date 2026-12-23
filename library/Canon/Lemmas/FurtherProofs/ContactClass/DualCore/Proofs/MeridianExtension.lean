/-
Local cocycles on the complement of a knot that extend over the knot.
-/
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.LoopValues
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTube
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.CocycleExtension
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.CoreDisc
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.TubePotential

/-!
# Cocycles over a knot

A homomorphism of the group of a knot complement that is trivial on the meridian is one of the
group of the manifold.  For local cocycles: a local cocycle on a piece without a knot in it whose
value on a meridian is one extends over the knot.

## Main results

* `FurtherProofs.ContactClass.DualCore.exists_extension_of_meridian`: the extension.
-/

open scoped Manifold Real
open Set Filter Metric Topology Function

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

/-- The part of a tube about a short piece of the core, without the core, is connected. -/
theorem isConnected_box_diff_core {t₀ ε : ℝ} (hε : 0 < ε) :
    IsConnected (Ioo (t₀ - ε) (t₀ + ε) ×ˢ (ball (0 : ℂ) ε \ {0})) := by
  have h : ball (0 : ℂ) ε \ {0} = Complex.exp '' {z | z.re < Real.log ε} := by
    ext w
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Complex.log w, ?_, Complex.exp_log h2⟩
      simpa [Complex.log_re] using Real.log_lt_log (norm_pos_iff.2 h2) (mem_ball_zero_iff.1 h1)
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, Complex.exp_ne_zero z⟩
      rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.lt_log_iff_exp_lt hε]
      exact hz
  refine (isConnected_Ioo (by linarith)).prod ?_
  rw [h]
  exact ((convex_halfSpace_re_lt _).isConnected ⟨⟨Real.log ε - 1, 0⟩, by simp⟩).image _
    Complex.continuous_exp.continuousOn

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) {U : Set M}

/-- **A local cocycle that is trivial on a meridian extends over the knot.** -/
theorem exists_extension_of_meridian (hT : T.closedTube ⊆ U) {G : Type*} [Group G]
    {ψ : ↥(U \ range (K 0)) → ↥(U \ range (K 0)) → G} (hψ : IsLocalCocycle ψ)
    {p : ℝ × PuncturedDisc}
    (hp : hψ.holonomy _ (Path.Homotopic.Quotient.mk ((puncturedTube T hT).meridian p)) = 1) :
    ∃ φ : U → U → G, IsLocalCocycle φ ∧
      ∀ x y : ↥(U \ range (K 0)), φ ⟨x, x.2.1⟩ ⟨y, y.2.1⟩ = ψ x y := by
  classical
  set j := puncturedTube T hT
  set L : Set U := Subtype.val ⁻¹' range (K 0)
  have hL : IsClosed L :=
    (isOpen_compl_iff.1 (Knot.Tube.isOpen_compl_range K 0)).preimage continuous_subtype_val
  let inc : ↥(U \ range (K 0)) → U := inclusion sdiff_subset
  have hinc : IsOpenEmbedding inc := by
    refine ⟨.inclusion _, ?_⟩
    rw [range_inclusion]
    convert hL.isOpen_compl using 1
    ext x
    simp [L]
  let ψ' : U → U → G := fun x y =>
    if h : x ∉ L ∧ y ∉ L then ψ ⟨x, x.2, h.1⟩ ⟨y, y.2, h.2⟩ else 1
  have hψ' : ∀ x y, ψ' (inc x) (inc y) = ψ x y := fun x y => dif_pos ⟨x.2.2, y.2.2⟩
  obtain ⟨k, hk⟩ := exists_potential (FloerAnalysis.isLocalCocycle_comap hψ j.continuous_toFun)
    (l := ⟨⟨fun s => (p.1, p.2.turn (2 * π * s)), by unfold PuncturedDisc.turn; fun_prop⟩,
      by simp [PuncturedDisc.turn], by simp [PuncturedDisc.turn]⟩) (fun s => rfl)
    ((hψ.holonomy_map j.continuous_toFun _).symm.trans hp)
  have key := exists_isLocalCocycle_extension (ψ := ψ') hL (fun x hx => ?_) fun x hx N hN => ?_
  · obtain ⟨φ, hφ, hφψ⟩ := key
    exact ⟨φ, hφ, fun x y => (hφψ (inc x) x.2.2 (inc y) y.2.2).trans (hψ' x y)⟩
  · obtain ⟨x, rfl⟩ : ∃ x', inc x' = x := ⟨⟨x, x.2, hx⟩, rfl⟩
    rw [← hinc.map_nhds_eq, eventually_map]
    filter_upwards [hψ.trans x] with y hy
    rw [← hinc.map_nhds_eq, eventually_map]
    filter_upwards [hy] with z hz
    rwa [hψ', hψ', hψ']
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, T 0 (t₀, 0) = x := by
    obtain ⟨t₀, ht₀⟩ := hx
    exact ⟨t₀, (T.core 0 t₀).trans ht₀⟩
  obtain ⟨O, hO, hON⟩ := mem_nhds_subtype _ _ _ |>.1 hN
  obtain ⟨ε, hε, hε1, hεO⟩ : ∃ ε > 0, ε ≤ 1 ∧
      MapsTo (T 0) (Ioo (t₀ - ε) (t₀ + ε) ×ˢ ball (0 : ℂ) ε) O := by
    have h := (T.continuous 0).continuousAt.preimage_mem_nhds (ht₀ ▸ hO)
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 h
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun q hq => h ?_⟩
    rw [← ball_prod_same, Real.ball_eq_Ioo]
    refine prod_mono (Ioo_subset_Ioo ?_ ?_) (ball_subset_ball (min_le_left _ _)) hq <;>
      linarith [min_le_left δ 1]
  set B := Ioo (t₀ - ε) (t₀ + ε) ×ˢ ball (0 : ℂ) ε
  have hB1 : ∀ q ∈ B, ‖q.2‖ ≤ 1 := fun q hq => (mem_ball_zero_iff.1 hq.2).le.trans hε1
  have hBU : ∀ q ∈ B, T 0 q ∈ U := fun q hq =>
    hT (mem_iUnion.2 ⟨0, q, ⟨mem_univ _, mem_closedBall_zero_iff.2 (hB1 q hq)⟩, rfl⟩)
  set W : Set U := Subtype.val ⁻¹' (T 0 '' B)
  have hW : IsOpen W :=
    (T.isOpenMap 0 _ (isOpen_Ioo.prod isOpen_ball)).preimage continuous_subtype_val
  have hWL : ∀ y : U, y ∈ W \ L ↔ ∃ q ∈ B, q.2 ≠ 0 ∧ T 0 q = y := by
    intro y
    constructor
    · rintro ⟨⟨q, hq, hqy⟩, hyL⟩
      refine ⟨q, hq, fun h => hyL ?_, hqy⟩
      rw [mem_preimage, ← hqy]
      exact T.apply_mem_range_core_iff.2 h
    · rintro ⟨q, hq, hq', hqy⟩
      refine ⟨⟨q, hq, hqy⟩, fun h => hq' ?_⟩
      rw [mem_preimage, ← hqy] at h
      exact T.apply_mem_range_core_iff.1 h
  refine ⟨W, ?_, hW, ⟨(t₀, 0), ⟨⟨by linarith, by linarith⟩, mem_ball_self hε⟩, ht₀⟩, ?_, ?_⟩
  · rintro y ⟨q, hq, hqy⟩
    exact hON (show (y : M) ∈ O from hqy ▸ hεO hq)
  · have := isConnected_iff_connectedSpace.1 (isConnected_box_diff_core (t₀ := t₀) hε)
    let m : ↥(Ioo (t₀ - ε) (t₀ + ε) ×ˢ (ball (0 : ℂ) ε \ {0})) → U := fun q =>
      ⟨T 0 q, hBU q ⟨q.2.1, q.2.2.1⟩⟩
    convert isConnected_range (f := m) (((T.continuous 0).comp continuous_subtype_val).subtype_mk _)
    ext y
    rw [hWL]
    exact ⟨fun ⟨q, hq, hq', hqy⟩ => ⟨⟨q, hq.1, hq.2, hq'⟩, Subtype.ext hqy⟩,
      fun ⟨q, hqy⟩ => ⟨q, ⟨q.2.1, q.2.2.1⟩, q.2.2.2, congrArg Subtype.val hqy⟩⟩
  · -- the coordinates of the tube near the point
    set e := tubeChart T t₀
    have he : ∀ y ∈ W \ L, (y : M) ∈ e.target ∧
        (toPuncturedDisc (e.symm y).2 : ℂ) = (e.symm y).2 := by
      intro y hy
      obtain ⟨q, hq, hq', hqy⟩ := (hWL y).1 hy
      have hs : q ∈ e.source := by
        have := Real.pi_gt_three
        exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, mem_univ _⟩
      rw [← hqy, show e.symm (T 0 q) = q from e.left_inv hs]
      exact ⟨e.map_source hs, coe_toPuncturedDisc (hB1 q hq) hq'⟩
    let c : U → ℝ × PuncturedDisc := fun y => ((e.symm y).1, toPuncturedDisc (e.symm y).2)
    have hc : ContinuousOn c (W \ L) := by
      have h := e.continuousOn_symm.comp continuous_subtype_val.continuousOn fun y hy => (he y hy).1
      exact (continuous_fst.comp_continuousOn h).prodMk (IsInducing.subtypeVal.continuousOn_iff.2
        ((continuous_snd.comp_continuousOn h).congr fun y hy => (he y hy).2))
    have hjc : ∀ y ∈ W \ L, inc (j.toFun (c y)) = y := fun y hy => by
      refine Subtype.ext (Eq.trans ?_ (e.right_inv (he y hy).1))
      exact congrArg (T 0) (Prod.ext rfl (he y hy).2)
    refine ⟨k ∘ c, fun y hy => ?_⟩
    have hn := (hW.sdiff hL).mem_nhds hy
    filter_upwards [(hc.continuousAt hn).eventually (hk (c y)), hn] with z h1 hz
    rw [comp_apply, comp_apply, h1, ← hψ', hjc y hy, hjc z hz]

end FurtherProofs.ContactClass.DualCore

end
