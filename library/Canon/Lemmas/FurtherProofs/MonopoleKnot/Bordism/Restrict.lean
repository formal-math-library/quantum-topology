/-
Spin-c structures on the parts of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Fields
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Squeeze
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Metrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Pull

/-!
# Restrictions of spin-c structures

Let a part of a four-manifold be another four-manifold without the late parts of some of its
cylindrical ends.  Then spin-c structures on the whole are restricted to the second manifold: their
restrictions to the part extend along the ends, uniquely up to isomorphism.

## Main results

* `FurtherProofs.MonopoleKnot.exists_isIso_of_ends`: the restriction exists.
* `FurtherProofs.MonopoleKnot.exists_isIso_refl_of_ends`: it is unique.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] [T2Space L]
  {T₁ : MetricFrame I' L 4} {κ : Type*} [Finite κ] {Z : κ → FramedSlice}
  {ε : κ → ℝ} {e : ∀ k, (Z k).EndOf T₁ (ε k)} (hε : ∀ k, ε k * ε k = 1)
  (he : Pairwise (onFun Disjoint fun k => (e k).map.target)) {r : ℝ} (hr : 0 < r)
include hε he hr

omit [FiniteDimensional ℝ E'] [T2Space L] [Finite κ] hε he hr in
/-- The points of an end are those of a product. -/
theorem FramedSlice.EndOf.exists_source_eq {Y : FramedSlice} {a : ℝ} (e : Y.EndOf T₁ a) :
    ∃ O : Set ℝ, O.OrdConnected ∧ e.map.source = O ×ˢ univ :=
  ⟨{t | 0 < a * t}, ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ a)).ordConnected, by
    ext p
    simp [e.mem_source_map]⟩

section Extension

variable {S₁ : SpincStructure T₁} {S : SpincBundle T} {i : OpenPartialHomeomorph L M}
  (hi : T₁.IsIdentification T i)
  (hO : ∀ k, ∃ O : Set ℝ, O.OrdConnected ∧ ((e k).map.trans i).source = O ×ˢ univ)
  (hc : IsClosed (latePart e r)) (hs : (latePart e r)ᶜ ⊆ i.source) {g : L → ℂ}
  (hg : S₁.bundle.IsIso S (i.restrOpen _ hc.isOpen_compl) g)
include hi hO hs hg

omit [T2Space L] [Finite κ] in
/-- Structures which are isomorphic on the early part of an end are isomorphic on the end. -/
private theorem exists_isIso_end (k : κ) :
    ∃ f, S₁.bundle.IsIso S (i.restrOpen _ (e k).map.open_target) f := by
  obtain ⟨O, hO, hOi⟩ := hO k
  obtain ⟨O', hO', hO'k⟩ := (e k).exists_source_eq
  obtain ⟨v, hv⟩ := S₁.bundle.exists_hasField hO' hO'k
    (S₁.isIdentification_frame (e k).isIdentification)
  have h1 : S.HasField ((e k).map.trans i) v := by
    refine SpincBundle.HasField.of_restrOpen hO hOi (((e k).isIdentification.trivial (V := ℝ)).trans
      (hi.trivial (V := ℝ))).toIsIdentification (s := {t : ℝ | ε k * t < r})
        (isOpen_Iio.preimage (continuous_const_mul (ε k))) ?_ ?_
    · have hy : (ε k * (r / 2), Classical.arbitrary (Z k).Slice) ∈ (e k).map.source :=
        (map_mem_source_iff hε).2 (half_pos hr)
      have ht : ε k * (ε k * (r / 2)) < r := by
        rw [← mul_assoc, hε, one_mul]
        exact half_lt_self hr
      exact ⟨_, ht, (hOi.le ⟨hy, hs fun h => ht.not_ge
        ((map_mem_latePart_iff hε he hr hy).1 h)⟩ : _ ∈ O ×ˢ univ).1⟩
    · obtain ⟨hvs, hv0, a, ha⟩ := hv
      refine ⟨hvs, hv0, _, (ha.trans hg).of_eqOnSource ⟨Set.ext fun p => ?_, fun _ _ => rfl⟩⟩
      exact ⟨fun h => ⟨h.1.1, h.1.2, fun h' =>
          h.2.not_ge ((map_mem_latePart_iff hε he hr h.1.1).1 h')⟩,
        fun h => ⟨⟨h.1, h.2.1⟩, not_le.1 fun h' =>
          h.2.2 ((map_mem_latePart_iff hε he hr h.1).2 h')⟩⟩
  obtain ⟨_, _, a, ha⟩ := hv
  obtain ⟨_, _, b, hb⟩ := h1
  have h2 {x} (hx : x ∈ (e k).map.target) : (e k).map ((e k).map.symm x) = x :=
    (e k).map.right_inv hx
  refine ⟨_, (ha.symm.trans hb).of_eqOnSource ⟨Set.ext fun x => ?_, fun x hx =>
    (congrArg i (h2 hx.2)).symm⟩⟩
  exact ⟨fun h => ⟨h.2, (e k).map.map_target h.2, (congrArg (· ∈ i.source) (h2 h.2)).mpr h.1⟩,
    fun h => ⟨(congrArg (· ∈ i.source) (h2 h.1)).mp h.2.2, h.1⟩⟩

/-- An isomorphism off the late parts of the ends is extended. -/
private theorem exists_isIso_of_latePart : ∃ f, S₁.bundle.IsIso S i f := by
  choose F hF using exists_isIso_end hε he hr hi hO hc hs hg
  obtain ⟨F₀, hF₀, hF₀'⟩ := exists_eqOn_of_pairwise_disjoint he F 1
  have hc' : IsClosed (latePart e (r / 4)) :=
    isClosed_latePart hε (by positivity) (by linarith) hc
  obtain ⟨ψ, hψr, hψ, hψe, hψs⟩ := exists_squeeze hε he hr hc'
  refine ⟨fun x => g (ψ x) / F₀ (ψ x) * F₀ x, SpincBundle.isIso_of_nhds
    (S₁.isIdentification_frame hi.symm).symm fun x hx => ?_⟩
  by_cases hxe : ∃ k, x ∈ (e k).map.target
  · obtain ⟨k, hk⟩ := hxe
    refine ⟨i.restrOpen _ (e k).map.open_target, _, ⟨hx, hk⟩,
      (hF k).mul (g' := fun x => g (ψ x) / F k (ψ x)) (fun y hy => ?_) (fun y hy => ?_), ?_⟩
    · obtain ⟨φ, hφ, hφψ, hφs⟩ := hψs y
      have h1 : (i.restrOpen _ hc.isOpen_compl).restrOpen _ (e k).map.open_target ≈
          (i.restrOpen _ (e k).map.open_target).restrOpen _ hc.isOpen_compl :=
        ⟨inter_right_comm _ _ _, fun _ _ => rfl⟩
      exact ((hg.restrOpen (e k).map.open_target).contMDiffAt_div
        (((hF k).restrOpen hc.isOpen_compl).of_eqOnSource h1) (x := ψ y)
          ⟨⟨hs (hψr y), hψr y⟩, hψe k hy.2⟩).comp y ((hφs.contMDiffAt hφ).congr_of_eventuallyEq
            (hφψ.symm.eventuallyEq_of_mem (φ.open_source.mem_nhds hφ)))
    · rw [norm_div, hg.norm_eq_one _ ⟨hs (hψr y), hψr y⟩,
        (hF k).norm_eq_one _ ⟨hs (hψr y), hψe k hy.2⟩, div_one]
    · filter_upwards [(e k).map.open_target.mem_nhds hk] with y hy
      exact ⟨rfl, by rw [hF₀ k hy, hF₀ k (hψe k hy)]⟩
  · have h1 {r : ℝ} (hr : 0 < r) : x ∉ latePart e r := fun h =>
      hxe (mem_iUnion.1 (latePart_subset hε hr h))
    refine ⟨i.restrOpen _ hc.isOpen_compl, g, ⟨hx, h1 hr⟩, hg, ?_⟩
    filter_upwards [i.open_source.mem_nhds hx, hc'.isOpen_compl.mem_nhds (h1 (by positivity))]
      with y hy hy'
    have h2 : F₀ y ≠ 0 := by
      by_cases h : ∃ k, y ∈ (e k).map.target
      · obtain ⟨k, hk⟩ := h
        exact hF₀ k hk ▸ (hF k).ne_zero ⟨hy, hk⟩
      · exact hF₀' (mt mem_iUnion.1 h) ▸ one_ne_zero
    exact ⟨rfl, by rw [hψ y hy', div_mul_cancel₀ _ h2]⟩

end Extension

variable {j : OpenPartialHomeomorph L M} (hs : j.source = (latePart e r)ᶜ)
include hs

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space L] [Finite κ] [IsManifold I ∞ M] in
/-- The part of an end which belongs to the part of the manifold. -/
theorem exists_source_trans_eq (k : κ) :
    ∃ O : Set ℝ, O.OrdConnected ∧ ((e k).map.trans j).source = O ×ˢ univ := by
  refine ⟨{t | 0 < ε k * t ∧ ε k * t < r}, ((convex_Ioo 0 r).linear_preimage
    (LinearMap.mulLeft ℝ (ε k))).ordConnected, Set.ext fun p => ?_⟩
  have h1 : p ∈ ((e k).map.trans j).source ↔ 0 < ε k * p.1 ∧ (e k).map p ∈ j.source :=
    and_congr_left' ((e k).mem_source_map p)
  rw [h1, hs, mem_prod]
  simp only [mem_univ, and_true]
  exact and_congr_right fun hp =>
    (map_mem_latePart_iff hε he hr (((e k).mem_source_map p).2 hp)).not.trans not_le

/-- **Isomorphisms over the part are extended.** -/
theorem exists_isIso_refl_of_ends {S : SpincBundle T} {S₁ S₂ : SpincStructure T₁} {f f' : L → ℂ}
    (h : S₁.bundle.IsIso S j f) (h' : S₂.bundle.IsIso S j f') :
    ∃ g, S₁.bundle.IsIso S₂.bundle (.refl L) g := by
  refine exists_isIso_of_latePart hε he hr S₂.isIdentification.symm (fun k => ?_)
    ⟨hs ▸ j.open_source⟩ (subset_univ _) ((h.trans h'.symm).of_eqOnSource ⟨?_, fun x hx => ?_⟩)
  · simpa using (e k).exists_source_eq
  · exact (univ_inter _).trans (hs.symm.trans j.self_trans_symm.source_eq.symm)
  · exact (j.left_inv (hs.ge hx.2)).symm

/-- **Spin-c structures are restricted.** -/
theorem exists_isIso_of_ends (hj : T₁.IsIdentification T j) (S : SpincStructure T) :
    ∃ S₁ : SpincStructure T₁, ∃ f, S₁.bundle.IsIso S.bundle j f := by
  have hS := S.isIdentification_frame hj
  have hc : IsClosed (latePart e (r / 4)) :=
    isClosed_latePart hε (by positivity) (by linarith) ⟨hs ▸ j.open_source⟩
  obtain ⟨ψ, hψr, hψ, -, hψs⟩ := exists_squeeze hε he hr hc
  have h2 (x) : ∃ i : OpenPartialHomeomorph L M, x ∈ i.source ∧ EqOn i (fun x => j (ψ x)) i.source ∧
      T₁.IsPositive S.frame i := by
    obtain ⟨φ, hx, hφ, hφ'⟩ := hψs x
    exact ⟨φ.trans j, ⟨hx, hs.ge ((hφ hx).symm ▸ hψr x)⟩, fun y hy => congrArg j (hφ hy.1),
      hφ'.trans hS.isPositive⟩
  have h3 : IsLocalDiffeomorph I' I ∞ fun x => j (ψ x) := fun x => by
    obtain ⟨i, hx, hi, hi'⟩ := h2 x
    exact ⟨⟨i.toPartialEquiv, i.open_source, i.open_target, hi'.contMDiffOn, hi'.contMDiffOn_symm⟩,
      hx, hi.symm⟩
  have h4 : T₁.IsPositive (S.frame.pull h3) (.refl L) := by
    refine .of_forall contMDiff_id.contMDiffOn contMDiff_id.contMDiffOn fun x _ => ?_
    obtain ⟨i, hx, hi, hi'⟩ := h2 x
    refine ⟨i.trans i.symm, i.self_trans_symm.source_eq.ge hx, ?_,
      hi'.trans (S.frame.isIdentification_pull h3 hi).symm.isPositive⟩
    filter_upwards [i.open_source.mem_nhds hx] with y hy using i.left_inv hy
  obtain ⟨G, A, -, hT, hA⟩ := exists_stretch_regauge h4
  -- where nothing is squeezed the metrics and the structures are the same
  set i := j.restrOpen _ hc.isOpen_compl
  have hi : i.source = (latePart e (r / 4))ᶜ := inter_eq_right.2 fun x hx =>
    hs.ge fun h => hx (latePart_anti (by linarith) h)
  have h5 : EqOn i (fun x => j (ψ x)) i.source := fun x hx => (congrArg j (hψ x hx.2)).symm
  have h6 := ((hS.trivial (V := ℝ)).restrOpen hc.isOpen_compl).trans
    ((S.frame.isIdentification_pull h3 h5).trivial (V := ℝ)).symm
  have h7 (x) (hx : x ∈ (latePart e (r / 4))ᶜ) (l : Fin 4) :
      T₁.frame l x = (S.frame.pull h3).frame l x :=
    (MetricFrame.isIdentification_iff_of_eqOn (e := i.trans i.symm) fun y hy => i.left_inv hy.1).1
      h6.toIsIdentification l x (i.self_trans_symm.source_eq.ge (hi.ge hx))
  have h8 := SpincBundle.IsIso.of_isIdentification (isIdentification_stretch_regauge
    (S := S.bundle.pull h3) hc.isOpen_compl (G := G) (A := A) fun x hx => hA x (h7 x hx)).1
  exact ⟨⟨_, hT.symm, ((S.bundle.pull h3).stretch G).regauge A⟩, exists_isIso_of_latePart
    (r := r / 4) hε he (by positivity) hS (exists_source_trans_eq hε he hr hs) hc (hi.ge.trans
      inter_subset_left) ((h8.symm.trans (S.bundle.isIso_pull h3 h5)).of_eqOnSource
        ⟨Set.ext fun x => ⟨fun h => ⟨h.2, h⟩, fun h => h.2⟩, fun _ _ => rfl⟩)⟩

end FurtherProofs.MonopoleKnot
