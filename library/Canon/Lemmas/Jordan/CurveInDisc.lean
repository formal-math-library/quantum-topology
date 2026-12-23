/-
A Jordan curve in a closed disc of a surface.
-/
import Canon.Lemmas.Jordan.Theta

/-!
# Jordan curves in a disc

A Jordan curve in an embedded closed disc of a surface bounds a part of the open disc.

## Main results

* `Jordan.IsJordanCurve.exists_isArc_union_eq`: two points of a curve cut it into two arcs.
* `Jordan.IsJordanCurve.exists_isOpen_subset`: the part of the disc that a curve bounds.
* `Jordan.exists_mem_nhds_inter_subset`: this part near an arc of the curve on the rim of the disc.
* `Jordan.IsJordanCurve.exists_connectedComponentIn_subset`: one side of a curve in a disc lies in
  the open disc.
-/

open Set Metric Topology

namespace Jordan

/-- A Jordan curve in the closed unit disc has its inside in the open unit disc. -/
theorem IsJordanCurve.inside_subset_ball {K : Set ℂ} (hK : IsJordanCurve K)
    (h : K ⊆ closedBall 0 1) : inside K ⊆ ball 0 1 := by
  rw [← interior_closedBall (0 : ℂ) one_ne_zero]
  refine hK.isOpen_inside.subset_interior_iff.2 fun z hz => by_contra fun hz' => ?_
  exact (disjoint_inside_outside K).le_bot ⟨hz, compl_closedBall_subset_outside h hz'⟩

variable {X : Type*} [TopologicalSpace X] {C V S : Set X}

/-- Two points of a Jordan curve cut it into two arcs. -/
theorem IsJordanCurve.exists_isArc_union_eq (hC : IsJordanCurve C) {p q : X} (hp : p ∈ C)
    (hq : q ∈ C) (hpq : p ≠ q) :
    ∃ A B, IsArc A p q ∧ IsArc B p q ∧ A ∪ B = C ∧ A ∩ B = {p, q} := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hC
  obtain ⟨x, rfl⟩ := hp
  obtain ⟨y, rfl⟩ := hq
  have hxy : x ≠ y := fun h => hpq (congrArg γ h)
  refine ⟨γ '' range (Circle.path x y), γ '' range (Circle.path y x),
    (isArc_range_circle_path hxy).image hγ.continuousOn hinj.injOn,
    ((isArc_range_circle_path hxy.symm).image hγ.continuousOn hinj.injOn).symm, ?_, ?_⟩
  · rw [← image_union, Circle.range_path_union_range_path hxy, image_univ]
  · rw [← image_inter hinj, Circle.range_path_inter_range_path hxy, image_pair]

/-- When `V` is open and becomes closed with the points of `C`, a connected set that meets `V` but
not `C` lies in `V`. -/
theorem subset_of_isClosed_union (hV : IsOpen V) (hVC : IsClosed (V ∪ C)) (hS : IsPreconnected S)
    (hSC : Disjoint S C) (h : (S ∩ V).Nonempty) : S ⊆ V := by
  refine hS.subset_left_of_subset_union hV hVC.isOpen_compl
    (disjoint_left.2 fun x hx hx' => hx' (Or.inl hx)) (fun x hx => ?_) h
  by_cases hx' : x ∈ V
  exacts [Or.inl hx', Or.inr fun h => h.elim hx' (disjoint_left.1 hSC hx)]

variable {Δ : closedBall (0 : ℂ) 1 → X}

/-- **A Jordan curve in a disc** bounds a part of the open disc, when the inner points of the disc
form an open set. -/
theorem IsJordanCurve.exists_isOpen_subset [T2Space X] (hC : IsJordanCurve C) (hΔ : IsEmbedding Δ)
    (ho : IsOpen (Δ '' {z | ‖z.1‖ < 1})) (hCΔ : C ⊆ range Δ) :
    ∃ V ⊆ Δ '' {z | ‖z.1‖ < 1}, IsOpen V ∧ Disjoint V C ∧ IsClosed (V ∪ C) ∧ C ⊆ closure V := by
  -- the curve in the plane
  obtain ⟨γ, hγ, hinj, rfl⟩ := hC
  choose g hg using fun t => hCΔ (mem_range_self t)
  have hgc : Continuous g := hΔ.continuous_iff.2 (by simpa only [Function.comp_def, hg] using hγ)
  have hgi : Function.Injective g := fun s t h => hinj (by rw [← hg s, ← hg t, h])
  have hK : IsJordanCurve (range fun t => (g t).1) :=
    ⟨_, continuous_subtype_val.comp hgc, Subtype.val_injective.comp hgi, rfl⟩
  set K := range fun t => (g t).1
  have hin : inside K ⊆ ball 0 1 := hK.inside_subset_ball (range_subset_iff.2 fun t => (g t).2)
  -- its inside, carried into the surface
  have hV : Δ '' {z | z.1 ∈ inside K} ⊆ Δ '' {z | ‖z.1‖ < 1} :=
    image_mono fun z hz => mem_ball_zero_iff.1 (hin hz)
  have hcl : Δ '' {z | z.1 ∈ inside K} ∪ range γ = Δ '' {z | z.1 ∈ closure (inside K)} := by
    rw [hK.closure_inside]
    ext x
    constructor
    · rintro (⟨z, hz, rfl⟩ | ⟨t, rfl⟩)
      exacts [⟨z, Or.inl hz, rfl⟩, ⟨g t, Or.inr ⟨t, rfl⟩, hg t⟩]
    · rintro ⟨z, hz | ⟨t, ht⟩, rfl⟩
      exacts [Or.inl ⟨z, hz, rfl⟩, Or.inr ⟨t, by rw [← hg t, Subtype.ext ht]⟩]
  refine ⟨_, hV, ?_, ?_, ?_, ?_⟩
  · obtain ⟨W, hW, hWV⟩ := hΔ.isInducing.isOpen_iff.1
      (hK.isOpen_inside.preimage (continuous_subtype_val (p := (· ∈ closedBall (0 : ℂ) 1))))
    have : Δ '' {z | z.1 ∈ inside K} = W ∩ Δ '' {z | ‖z.1‖ < 1} := by
      refine Subset.antisymm (fun x hx => ⟨?_, hV hx⟩) ?_
      · obtain ⟨z, hz, rfl⟩ := hx
        exact hWV.ge hz
      · rintro _ ⟨hx, z, -, rfl⟩
        exact ⟨z, hWV.le hx, rfl⟩
    exact this ▸ hW.inter ho
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨t, ht⟩
    exact hz.1 ⟨t, congrArg Subtype.val (hΔ.injective ((hg t).trans ht))⟩
  · rw [hcl]
    exact ((isClosed_closure.preimage continuous_subtype_val).isCompact.image
      hΔ.continuous).isClosed
  · refine subset_union_right.trans (hcl.trans_subset ((image_mono fun z hz => ?_).trans
      (image_closure_subset_closure_image hΔ.continuous)))
    rw [closure_subtype, show Subtype.val '' {z : closedBall (0 : ℂ) 1 | z.1 ∈ inside K} = inside K
      from Subset.antisymm (image_subset_iff.2 fun z hz => hz)
        fun z hz => ⟨⟨z, ball_subset_closedBall (hin hz)⟩, hz, rfl⟩]
    exact hz

/-- Let a curve `C` bound the part `V` of an open disc, and let `Δ z` be a point of the curve on the
rim of the disc near which the curve does not enter the open disc.  Near this point all of the open
disc is in `V`. -/
theorem exists_mem_nhds_inter_subset (hΔ : IsEmbedding Δ) (hVΔ : V ⊆ Δ '' {z | ‖z.1‖ < 1})
    (hV : IsOpen V) (hVC : IsClosed (V ∪ C)) (hCV : C ⊆ closure V) {z : closedBall (0 : ℂ) 1}
    (hz : Δ z ∈ C) (h : ∀ᶠ w in 𝓝 z, ‖w.1‖ < 1 → Δ w ∉ C) :
    ∃ N ∈ 𝓝 (Δ z), N ∩ Δ '' {z | ‖z.1‖ < 1} ⊆ V := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  obtain ⟨N, hN, hNε⟩ := (hΔ.isInducing.nhds_eq_comap z ▸ ball_mem_nhds z hε :)
  have hN' : N ∩ Δ '' {z | ‖z.1‖ < 1} ⊆ Δ '' {w | w ∈ ball z ε ∧ ‖w.1‖ < 1} := by
    rintro _ ⟨hw, w, hw', rfl⟩
    exact ⟨w, ⟨hNε hw, hw'⟩, rfl⟩
  refine ⟨N, hN, hN'.trans (subset_of_isClosed_union hV hVC (IsPreconnected.image ?_ _
    hΔ.continuous.continuousOn) ?_ ?_)⟩
  · rw [← IsInducing.subtypeVal.isPreconnected_image,
      show Subtype.val '' {w : closedBall (0 : ℂ) 1 | w ∈ ball z ε ∧ ‖w.1‖ < 1} =
        ball z.1 ε ∩ ball 0 1 from Subset.antisymm
          (image_subset_iff.2 fun w hw => ⟨hw.1, mem_ball_zero_iff.2 hw.2⟩)
          fun w hw => ⟨⟨w, ball_subset_closedBall hw.2⟩, ⟨hw.1, mem_ball_zero_iff.1 hw.2⟩, rfl⟩]
    exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  · rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩
    exact hball w hw.1 hw.2
  · obtain ⟨x, hxN, hxV⟩ := mem_closure_iff_nhds.1 (hCV hz) N hN
    exact ⟨x, hN' ⟨hxN, hVΔ hxV⟩, hxV⟩

/-- When the inner points of a closed disc form an open set and a Jordan curve lies in the disc, one
of the parts into which it cuts the surface lies in the open disc. -/
theorem IsJordanCurve.exists_connectedComponentIn_subset [T2Space X] (hC : IsJordanCurve C)
    (hΔ : IsEmbedding Δ) (ho : IsOpen (Δ '' {z | ‖z.1‖ < 1})) (hCΔ : C ⊆ range Δ) :
    ∃ b ∉ C, connectedComponentIn Cᶜ b ⊆ Δ '' {z | ‖z.1‖ < 1} := by
  obtain ⟨V, hVΔ, hV, hVC, hVC', hCV⟩ := hC.exists_isOpen_subset hΔ ho hCΔ
  obtain ⟨γ, -, -, rfl⟩ := hC
  obtain ⟨b, hb⟩ := closure_nonempty_iff.1 ⟨_, hCV (mem_range_self 1)⟩
  have hb' := disjoint_left.1 hVC hb
  exact ⟨b, hb', (subset_of_isClosed_union hV hVC' isPreconnected_connectedComponentIn
    (disjoint_left.2 fun x hx => connectedComponentIn_subset _ _ hx)
    ⟨b, mem_connectedComponentIn hb', hb⟩).trans hVΔ⟩

end Jordan
