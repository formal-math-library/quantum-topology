/-
Two circles in a small disc about a basepoint of a diagram of a link.
-/
import Canon.Lemmas.Links2.FreeStabilisation.Pair
import Canon.Lemmas.Links2.LinkFloer.Basepoints
import Canon.Published2.FreeStabilisation.Basic

/-!
# Two circles about a basepoint

Two round circles in a small disc about a basepoint `z i` of a diagram of a link meet in two points,
and they can be added to the diagram with the centre as a basepoint of the first kind. The regions
of the two circles contain further points, by which the basepoint `z i` can be replaced.

## Main statements

* `Published2.Links.exists_disc_split`: the two circles, and the points that they enclose.
* `Published2.Links.exists_splitBasepoint`: a point inside the first circle only and one inside the
  second circle only.
-/

namespace Published2.Links

open Set Metric Topology Matrix FloerAnalysis
open Published2.FreeStabilisation Published2.LinkFloer
open scoped Manifold ContDiff

/-- Let a disc of radius `2` lie off the curves. The circle of radius `1` about a point `c` of the
disc, `‖c‖ < 1`, encloses exactly the points of the disc at distance less than `1` from `c`: these
are in the component of the centre of the disc. -/
theorem mem_component_disc_iff {S : Type*} [TopologicalSpace S] [T2Space S] {φ : ℂ → S}
    (hφ : ContinuousOn φ (ball 0 2)) (hi : InjOn φ (ball 0 2))
    (ho : ∀ B ⊆ ball (0 : ℂ) 2, IsOpen B → IsOpen (φ '' B)) {n : ℕ} {γ : Fin n → Circle → S}
    (hd : Disjoint (φ '' ball 0 2) (⋃ l, range (γ l))) {c x : ℂ} (hc : ‖c‖ < 1) (hx : ‖x‖ < 2) :
    φ x ∈ connectedComponentIn (⋃ l, range (vecCons (fun u : Circle => φ (c + u)) γ l))ᶜ (φ 0) ↔
      ‖x - c‖ < 1 := by
  have hball : closedBall c 1 ⊆ ball 0 2 := fun a ha => by
    rw [mem_ball_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at ha
    linarith [norm_sub_norm_le a c]
  have hcirc : ∀ a ∈ ball (0 : ℂ) 2,
      φ a ∈ (⋃ l, range (vecCons (fun u : Circle => φ (c + u)) γ l)) ↔ ‖a - c‖ = 1 := fun a ha => by
    constructor
    · intro h
      obtain ⟨l, u, hu⟩ := mem_iUnion.1 h
      cases l using Fin.cases with
      | zero =>
        have h1 : c + u = a := hi (hball (by simp [u.norm_coe])) ha hu
        rw [← h1, add_sub_cancel_left, u.norm_coe]
      | succ l => exact (disjoint_left.1 hd ⟨_, ha, rfl⟩ (mem_iUnion.2 ⟨l, u, hu⟩)).elim
    · intro h
      exact mem_iUnion.2 ⟨0, ⟨a - c, mem_sphere_zero_iff_norm.2 h⟩, congrArg φ (by ring)⟩
  have hin : φ '' ball c 1 ⊆ (⋃ l, range (vecCons (fun u : Circle => φ (c + u)) γ l))ᶜ := by
    rintro _ ⟨a, ha, rfl⟩ h
    have := (hcirc a (hball (ball_subset_closedBall ha))).1 h
    rw [mem_ball, dist_eq_norm] at ha
    exact ha.ne this
  have h0 : φ 0 ∈ φ '' ball c 1 := ⟨0, by simpa [dist_eq_norm] using hc, rfl⟩
  constructor
  · intro h
    by_contra hxc
    have hx1 : ‖x - c‖ ≠ 1 := fun h1 =>
      connectedComponentIn_subset _ _ h ((hcirc x (mem_ball_zero_iff.2 hx)).2 h1)
    have hK : IsClosed (φ '' closedBall c 1) :=
      ((isCompact_closedBall c 1).image_of_continuousOn (hφ.mono hball)).isClosed
    have hsub : connectedComponentIn
        (⋃ l, range (vecCons (fun u : Circle => φ (c + u)) γ l))ᶜ (φ 0) ⊆
          φ '' ball c 1 ∪ (φ '' closedBall c 1)ᶜ := fun q hq => by
      by_cases hqK : q ∈ φ '' closedBall c 1
      · obtain ⟨a, ha, rfl⟩ := hqK
        refine Or.inl ⟨a, mem_ball.2 (lt_of_le_of_ne ha fun h1 => ?_), rfl⟩
        exact connectedComponentIn_subset _ _ hq ((hcirc a (hball ha)).2 (by rwa [← dist_eq_norm]))
      · exact Or.inr hqK
    have hxK : φ x ∉ φ '' closedBall c 1 := by
      rintro ⟨a, ha, hax⟩
      rw [hi (hball ha) (mem_ball_zero_iff.2 hx) hax, mem_closedBall, dist_eq_norm] at ha
      exact hxc (lt_of_le_of_ne ha hx1)
    obtain ⟨q, -, hq1, hq2⟩ := isPreconnected_connectedComponentIn _ _
      (ho _ (ball_subset_closedBall.trans hball) isOpen_ball) hK.isOpen_compl hsub
      ⟨φ 0, mem_connectedComponentIn (hin h0), h0⟩ ⟨φ x, h, hxK⟩
    exact hq2 (image_mono ball_subset_closedBall hq1)
  · intro h
    exact ((convex_ball c 1).isPreconnected.image φ
      (hφ.mono (ball_subset_closedBall.trans hball))).subset_connectedComponentIn h0 hin
      ⟨x, by rwa [mem_ball, dist_eq_norm], rfl⟩

/-- In a disc about a basepoint `z i` of a diagram of a link there are two circles that can be added
to the diagram with the centre as a basepoint of the first kind. They have the radius `1` and the
centres `-1 / 2` and `1 / 2` in a coordinate of the disc. -/
theorem exists_disc_split (D : LinkDiagram) (i : Fin D.k) :
    ∃ (P : NewPair D.toPointedDiagram) (φ : ℂ → D.Surface), φ 0 = P.w ∧ InjOn φ (ball 0 2) ∧
      (range P.lower ∩ range P.upper).ncard = 2 ∧
      (∀ x y : ℂ, ‖x‖ ≤ 3 / 2 → ‖y‖ ≤ 3 / 2 →
        ∃ ψ : closedBall (0 : ℂ) 1 → D.Surface, IsEmbedding ψ ∧
          {P.w, φ x, φ y, D.z i} ∪ range P.lower ∪ range P.upper ⊆ range ψ ∧
          Disjoint (range ψ) ((⋃ l, range (D.lower l)) ∪ (⋃ l, range (D.upper l)) ∪ range D.w ∪
            D.z '' {i}ᶜ)) ∧
      ∀ x : ℂ, ‖x‖ ≤ 3 / 2 →
        (φ x ∈ range P.lower ↔ ‖x + 1 / 2‖ = 1) ∧ (φ x ∈ range P.upper ↔ ‖x - 1 / 2‖ = 1) ∧
        (φ x ∈ connectedComponentIn (⋃ l, range (P.diagram.lower l))ᶜ P.w ↔ ‖x + 1 / 2‖ < 1) ∧
        (φ x ∈ connectedComponentIn (⋃ l, range (P.diagram.upper l))ᶜ P.w ↔ ‖x - 1 / 2‖ < 1) := by
  have hC : IsClosed ((⋃ l, range (D.lower l)) ∪ (⋃ l, range (D.upper l)) ∪ range D.w ∪
      D.z '' {i}ᶜ) :=
    (((isClosed_iUnion_of_finite fun l =>
      (isCompact_range (D.lower_isSmoothEmbedding l).isEmbedding.continuous).isClosed).union
      (isClosed_iUnion_of_finite fun l =>
        (isCompact_range (D.upper_isSmoothEmbedding l).isEmbedding.continuous).isClosed)).union
      (finite_range D.w).isClosed).union (toFinite _).isClosed
  have hp : D.z i ∈ ((⋃ l, range (D.lower l)) ∪ (⋃ l, range (D.upper l)) ∪ range D.w ∪
      D.z '' {i}ᶜ)ᶜ := by
    rintro ((h | ⟨m, hm⟩) | ⟨m, hm, h⟩)
    · exact D.z_notMem i h
    · exact D.w_ne_z m i hm
    · exact hm (D.z_injective h)
  obtain ⟨φ, hφ0, hsm, hi, ho, hφU, ha, hb, hab, h2⟩ :=
    exists_disc_freePair D.toPointedDiagram hC.isOpen_compl
      (disjoint_compl_left.mono_right subset_union_left) hp
  have hd := subset_compl_iff_disjoint_right.1 hφU
  have hmem : ∀ {x : ℂ}, ‖x‖ ≤ 3 / 2 → x ∈ ball (0 : ℂ) 2 := fun hx =>
    mem_ball_zero_iff.2 (by linarith)
  have hcirc : ∀ {c : ℂ}, ‖c‖ ≤ 1 / 2 → ∀ u : Circle, ‖c + u‖ ≤ 3 / 2 := fun {c} hc u => by
    linarith [norm_add_le c u, u.norm_coe]
  have hrange : ∀ {c x : ℂ}, ‖c‖ ≤ 1 / 2 → ‖x‖ ≤ 3 / 2 →
      (φ x ∈ range (fun u : Circle => φ (c + u)) ↔ ‖x - c‖ = 1) := fun {c x} hc hx => by
    constructor
    · rintro ⟨u, hu⟩
      rw [← hi (hmem (hcirc hc u)) (hmem hx) hu, add_sub_cancel_left, u.norm_coe]
    · exact fun h => ⟨⟨x - c, mem_sphere_zero_iff_norm.2 h⟩, congrArg φ (by ring)⟩
  have e : ∀ x : ℂ, x + 1 / 2 = x - -1 / 2 := fun x => by ring
  refine ⟨⟨fun u => φ (-1 / 2 + u), fun u => φ (1 / 2 + u), D.z i, ha, hb, hab⟩, φ, hφ0, hi, h2,
    fun x y hx hy => ?_, fun x hx => ⟨?_, hrange (by norm_num) hx, ?_, ?_⟩⟩
  · have hball : ∀ x : closedBall (0 : ℂ) 1, ‖3 / 2 * (x : ℂ)‖ ≤ 3 / 2 := fun x => by
      have := mem_closedBall_zero_iff.1 x.2
      rw [norm_mul]
      norm_num
      linarith
    have hsub : ∀ {x : ℂ}, ‖x‖ ≤ 3 / 2 →
        φ x ∈ range fun x : closedBall (0 : ℂ) 1 => φ (3 / 2 * x) := fun {x} hx => by
      refine ⟨⟨2 / 3 * x, ?_⟩, congrArg φ (by ring)⟩
      rw [mem_closedBall_zero_iff, norm_mul]
      norm_num
      linarith
    have h0 : D.z i ∈ range fun x : closedBall (0 : ℂ) 1 => φ (3 / 2 * x) :=
      hφ0 ▸ hsub (by norm_num)
    refine ⟨fun x => φ (3 / 2 * x), ?_, ?_, ?_⟩
    · refine (Continuous.isClosedEmbedding ?_ fun x y h => ?_).isEmbedding
      · exact hsm.continuousOn.comp_continuous (by fun_prop) fun x => hmem (hball x)
      · exact Subtype.ext (mul_left_cancel₀ (by norm_num) (hi (hmem (hball x)) (hmem (hball y)) h))
    · rintro _ (((rfl | rfl | rfl | rfl) | ⟨u, rfl⟩) | ⟨u, rfl⟩)
      exacts [h0, hsub hx, hsub hy, h0, hsub (hcirc (by norm_num) u), hsub (hcirc (by norm_num) u)]
    · refine hd.mono_left ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨_, hmem (hball x), rfl⟩
  · rw [e]
    exact hrange (by norm_num) hx
  · have h := mem_component_disc_iff hsm.continuousOn hi ho (γ := D.lower) (hd.mono_right
      (subset_union_left.trans (subset_union_left.trans subset_union_left))) (c := -1 / 2) (x := x)
      (by norm_num) (by linarith)
    rwa [hφ0, ← e] at h
  · have h := mem_component_disc_iff hsm.continuousOn hi ho (γ := D.upper) (hd.mono_right
      (subset_union_right.trans (subset_union_left.trans subset_union_left))) (c := 1 / 2) (x := x)
      (by norm_num) (by linarith)
    rwa [hφ0] at h

/-- Near every basepoint `z i` of a diagram of a link there are two circles and a basepoint `w` that
can be added to the diagram. They lie in a disc and meet in two points. There are further points `x`
and `y` in the disc: the first circle encloses `x`, but not `y`, and the second one `y`, but not
`x`. -/
theorem exists_splitBasepoint (D : LinkDiagram) (i : Fin D.k) :
    ∃ (P : NewPair D.toPointedDiagram) (x y : D.Surface),
      (range P.lower ∩ range P.upper).ncard = 2 ∧
      (∃ ψ : closedBall (0 : ℂ) 1 → D.Surface, IsEmbedding ψ ∧
        {P.w, x, y, D.z i} ∪ range P.lower ∪ range P.upper ⊆ range ψ ∧
        Disjoint (range ψ) ((⋃ l, range (D.lower l)) ∪ (⋃ l, range (D.upper l)) ∪ range D.w ∪
          D.z '' {i}ᶜ)) ∧
      x ∈ connectedComponentIn (⋃ l, range (P.diagram.lower l))ᶜ P.w \
        (range P.upper ∪ connectedComponentIn (⋃ l, range (P.diagram.upper l))ᶜ P.w) ∧
      y ∈ connectedComponentIn (⋃ l, range (P.diagram.upper l))ᶜ P.w \
        (range P.lower ∪ connectedComponentIn (⋃ l, range (P.diagram.lower l))ᶜ P.w) := by
  obtain ⟨P, φ, -, -, h2, hψ, h⟩ := exists_disc_split D i
  obtain ⟨h1, h3, h4, h5⟩ := h (-1) (by norm_num)
  obtain ⟨h1', h3', h4', h5'⟩ := h 1 (by norm_num)
  refine ⟨P, φ (-1), φ 1, h2, hψ _ _ (by norm_num) (by norm_num), ⟨h4.2 (by norm_num), ?_⟩,
    h5'.2 (by norm_num), ?_⟩
  · rintro (h | h)
    · have := h3.1 h
      norm_num at this
    · have := h5.1 h
      norm_num at this
  · rintro (h | h)
    · have := h1'.1 h
      norm_num at this
    · have := h4'.1 h
      norm_num at this

end Published2.Links
