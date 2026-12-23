/-
A link that handles join to a knot.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.LinkNecks

/-!
# Handles that join a link to a knot

If a link becomes a knot when it is continued through necks, then its components are connected by
the handles, and with the smallest number of handles each of them joins two distinct components.

## Main results

* `FurtherNotions.KnotFloer.IsLinkNecks.eq_of_forall_joined`: the components are connected.
* `FurtherNotions.KnotFloer.IsLinkNecks.notMem_range`: each handle joins distinct components.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace FurtherNotions.KnotFloer

/-- A function on finitely many closed sets that cover a connected set is constant if it has the
same value on sets which meet. -/
theorem eq_of_isPreconnected {X κ α : Type*} [TopologicalSpace X] [Finite κ] {Z : κ → Set X}
    {s : Set X} (hs : IsPreconnected s) (hZ : ∀ c, IsClosed (Z c)) (hsZ : s ⊆ ⋃ c, Z c) {f : κ → α}
    (hf : ∀ c c' x, x ∈ s → x ∈ Z c → x ∈ Z c' → f c = f c') {c c' : κ} (hc : (s ∩ Z c).Nonempty)
    (hc' : (s ∩ Z c').Nonempty) : f c = f c' := by
  by_contra hne
  obtain ⟨x, hx, h₁, h₂⟩ := isPreconnected_closed_iff.1 hs (⋃ a ∈ {a | f a = f c}, Z a)
    (⋃ a ∈ {a | f a ≠ f c}, Z a) ((toFinite _).isClosed_biUnion fun a _ => hZ a)
    ((toFinite _).isClosed_biUnion fun a _ => hZ a) (fun x hx => by
      obtain ⟨a, ha⟩ := mem_iUnion.1 (hsZ hx)
      by_cases h : f a = f c
      · exact Or.inl (mem_biUnion h ha)
      · exact Or.inr (mem_biUnion h ha))
    (hc.mono (inter_subset_inter_right _ (subset_biUnion_of_mem (u := Z) rfl)))
    (hc'.mono (inter_subset_inter_right _ (subset_biUnion_of_mem (u := Z) (Ne.symm hne))))
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 h₁
  obtain ⟨a', ha', hxa'⟩ := mem_iUnion₂.1 h₂
  exact ha' ((hf a' a x hx hxa' hxa).trans ha)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V3 M] [TopologicalSpace N]
  [ChartedSpace V3 N] {ι : Type*} {i : N → M} {G : ι → ℝ × S2 → N} {b : ι → Bool → V3 → M}
  {l l' : ℕ}
  {L : Knot.Link (𝓡 3) M l} {L' : Knot.Link (𝓡 3) N l'}

/-- A link with some of its points identified is connected, if its components are connected by the
identified points. -/
theorem connectedSpace_quot {L : Knot.Link (𝓡 3) M (l + 1)} {C : ι → Set M}
    (h : ∀ f : Fin (l + 1) → Prop, (∀ j c c' s s', L c s ∈ C j → L c' s' ∈ C j → (f c ↔ f c')) →
      ∀ c, f 0 ↔ f c) :
    ConnectedSpace (Quot fun x y : L.carrier => ∃ j, {(x : M), (y : M)} ⊆ C j) := by
  let q (c : Fin (l + 1)) (s : ℝ) : Quot fun x y : L.carrier => ∃ j, {(x : M), (y : M)} ⊆ C j :=
    Quot.mk _ ⟨L c s, mem_iUnion.2 ⟨c, s, rfl⟩⟩
  have hq : ∀ c, Continuous (q c) := fun c =>
    continuous_quot_mk.comp ((L.contMDiff c).continuous.subtype_mk _)
  have : Nonempty (Quot fun x y : L.carrier => ∃ j, {(x : M), (y : M)} ⊆ C j) := ⟨q 0 0⟩
  refine connectedSpace_iff_clopen.2 ⟨this, fun U hU => ?_⟩
  have hconst : ∀ c s, q c 0 ∈ U ↔ q c s ∈ U := fun c s => by
    rcases isClopen_iff.1 (hU.preimage (hq c)) with h | h
    · exact iff_of_false (fun h' => h.le h') fun h' => h.le h'
    · exact iff_of_true (h.ge (mem_univ _)) (h.ge (mem_univ _))
  have key := h (fun c => q c 0 ∈ U) fun j c c' s s' hs hs' => by
    rw [hconst c s, hconst c' s', show q c s = q c' s' from Quot.sound ⟨j, pair_subset hs hs'⟩]
  have hall : ∀ x, x ∈ U ↔ q 0 0 ∈ U := by
    rintro ⟨x, hx⟩
    obtain ⟨c, s, rfl⟩ := mem_iUnion.1 hx
    exact ((key c).trans (hconst c s)).symm
  by_cases h0 : q 0 0 ∈ U
  · exact Or.inr (eq_univ_of_forall fun x => (hall x).2 h0)
  · exact Or.inl (eq_empty_of_forall_notMem fun x hx => h0 ((hall x).1 hx))

namespace IsLinkNecks

/-- The link in a ball belongs to the component through the centre. -/
theorem centre_mem_range (h : IsLinkNecks i G b L L') {j : ι} {k : Bool} {y : V3}
    (hy : y ∈ ball (0 : V3) 1) {c : Fin l} (hc : b j k y ∈ range (L c)) :
    b j k 0 ∈ range (L c) := by
  have := L.t2Space
  have hseg : segment ℝ 0 y ⊆ ball (0 : V3) 1 :=
    (convex_ball 0 1).segment_subset (mem_ball_self one_pos) hy
  have hL := (h.ball_mem_link j k y hy).1 (mem_iUnion.2 ⟨c, hc⟩)
  have hL' : ∀ z ∈ segment ℝ 0 y, b j k z ∈ ⋃ c, range (L c) := fun z hz => by
    refine (h.ball_mem_link j k z (hseg hz)).2 ?_
    rw [segment_eq_image'] at hz
    obtain ⟨t, -, rfl⟩ := hz
    simp [hL.1, hL.2]
  obtain ⟨c', hc'⟩ := mem_iUnion.1 (hL' 0 (left_mem_segment ℝ 0 y))
  obtain rfl : c = c' := eq_of_isPreconnected (f := id)
    ((convex_segment (0 : V3) y).isPreconnected.image (b j k) fun z hz =>
      (h.isLocalDiffeomorphAt_ball j k z (hseg hz)).contMDiffAt.continuousAt.continuousWithinAt)
    (fun c => (L.isCompact_range c).isClosed) (image_subset_iff.2 hL')
    (fun c c' x _ h h' => L.eq_of_mem_range h h')
    ⟨_, mem_image_of_mem _ (right_mem_segment ℝ 0 y), hc⟩
    ⟨_, mem_image_of_mem _ (left_mem_segment ℝ 0 y), hc'⟩
  exact hc'

/-- **The handles connect the components** of the old link that belong to one component of the new
one. -/
theorem eq_of_mem_range [Finite ι] (h : IsLinkNecks i G b L L') {α : Type*} {f : Fin l → α}
    (hf : ∀ j c c', b j true 0 ∈ range (L c) → b j false 0 ∈ range (L c') → f c = f c')
    {a : Fin l'} {x y : N} (hx : x ∈ range (L' a)) (hy : y ∈ range (L' a)) (hxm : x ∉ middles G)
    (hym : y ∉ middles G) {c c' : Fin l} (hc : i x ∈ range (L c)) (hc' : i y ∈ range (L c')) :
    f c = f c' := by
  have := L.t2Space
  have hL' : range (L' a) ⊆ ⋃ c, closure (i ⁻¹' range (L c) \ middles G) := by
    rw [← closure_iUnion_of_finite, ← iUnion_sdiff, ← preimage_iUnion]
    exact (subset_iUnion (fun a => range (L' a)) a).trans h.carrier_eq.le
  refine eq_of_isPreconnected (L'.isConnected_range a).isPreconnected (fun c => isClosed_closure)
    hL' (fun c c' y _ hy hy' => ?_) ⟨x, hx, subset_closure ⟨hc, hxm⟩⟩
    ⟨y, hy, subset_closure ⟨hc', hym⟩⟩
  by_cases hm : y ∈ middles G
  · obtain ⟨j, ⟨t, v⟩, ⟨rfl, -⟩, rfl⟩ := mem_iUnion.1 hm
    have key : ∀ c, G j (0, v) ∈ closure (i ⁻¹' range (L c) \ middles G) →
        ∃ k, b j k 0 ∈ range (L c) := fun c hc => by
      obtain ⟨_, ⟨⟨s, w⟩, hs, rfl⟩, hsc, hsm⟩ := mem_closure_iff.1 hc _
        (Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt (isOpen_Ioo.prod isOpen_univ)
          fun q hq => h.isLocalDiffeomorphAt_neck j q hq.1)
        ⟨(0, v), ⟨by norm_num, mem_univ _⟩, rfl⟩
      rw [mem_preimage, h.apply_neck j s hs.1 fun h0 => hsm (h0 ▸ IsNecks.mem_middles)] at hsc
      refine ⟨_, h.centre_mem_range ?_ hsc⟩
      rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, norm_abs_eq_norm]
      exact abs_lt.2 hs.1
    obtain ⟨k, hk⟩ := key c hy
    obtain ⟨k', hk'⟩ := key c' hy'
    cases k <;> cases k'
    · exact congrArg f (L.eq_of_mem_range hk hk')
    · exact (hf j c' c hk' hk).symm
    · exact hf j c c' hk hk'
    · exact congrArg f (L.eq_of_mem_range hk hk')
  · have key : ∀ c, y ∈ closure (i ⁻¹' range (L c) \ middles G) → i y ∈ range (L c) := fun c hc =>
      (L.isCompact_range c).isClosed.mem_of_frequently_of_tendsto
        ((mem_closure_iff_frequently.1 hc).mono fun z hz => hz.1)
        (h.isLocalDiffeomorphAt y hm).contMDiffAt.continuousAt
    exact congrArg f (L.eq_of_mem_range (key c hy) (key c' hy'))

/-- Each component has points over it off any finite set. -/
theorem exists_mem_range_notMem [Finite ι] (h : IsLinkNecks i G b L L') (c : Fin l) {F : Set M}
    (hF : F.Finite) : ∃ a s, L' a s ∉ middles G ∧ i (L' a s) ∈ range (L c) \ F := by
  obtain ⟨x, hx, hx'⟩ := (L.infinite_range c).exists_notMem_finite
    ((finite_range fun p : ι × Bool => b p.1 p.2 0).union hF)
  obtain ⟨y, hy, rfl⟩ : x ∈ i '' (middles G)ᶜ := h.image ▸ fun hx => hx' (Or.inl hx)
  obtain ⟨a, s, rfl⟩ := mem_iUnion.1 ((h.mem_carrier_iff hy).2 (mem_iUnion.2 ⟨c, hx⟩))
  exact ⟨a, s, hy, hx, fun h => hx' (Or.inr h)⟩

/-- **The components of a link that becomes a knot are connected by the handles.** -/
theorem eq_of_forall_joined [Finite ι] {K : Knot.Link (𝓡 3) N 1} (h : IsLinkNecks i G b L K)
    {α : Type*} {f : Fin l → α}
    (hf : ∀ j c c', b j true 0 ∈ range (L c) → b j false 0 ∈ range (L c') → f c = f c')
    (c c' : Fin l) : f c = f c' := by
  obtain ⟨a, s, hs, hc, -⟩ := h.exists_mem_range_notMem c finite_empty
  obtain ⟨a', s', hs', hc', -⟩ := h.exists_mem_range_notMem c' finite_empty
  exact h.eq_of_mem_range hf ⟨s, rfl⟩ (Subsingleton.elim a' a ▸ ⟨s', rfl⟩) hs hs' hc hc'

/-- **Each handle joins two distinct components**, if there are not more handles than needed. -/
theorem notMem_range {n : ℕ} {L : Knot.Link (𝓡 3) M (n + 2)} {K : Knot.Link (𝓡 3) N 1}
    {G : Fin (n + 1) → ℝ × S2 → N} {b : Fin (n + 1) → Bool → V3 → M} (h : IsLinkNecks i G b L K)
    (j : Fin (n + 1)) (a : Fin (n + 2)) (ha : b j true 0 ∈ range (L a)) :
    b j false 0 ∉ range (L a) := by
  intro ha'
  have hc : ∀ j k, ∃ c, b j k 0 ∈ range (L c) := fun j k =>
    mem_iUnion.1 ((h.ball_mem_link j k 0 (mem_ball_self one_pos)).2 ⟨rfl, rfl⟩)
  choose c hc using hc
  have hu : ∀ j k a, b j k 0 ∈ range (L a) → c j k = a := fun j k a ha =>
    L.eq_of_mem_range (hc j k) ha
  let T : (Fin (n + 2) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ :=
    LinearMap.pi fun j => (LinearMap.proj (c j true) : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ) -
      LinearMap.proj (c j false)
  have hT : ∀ f j, T f j = f (c j true) - f (c j false) := fun f j => rfl
  have hker : T.ker ≤ ℝ ∙ (1 : Fin (n + 2) → ℝ) := fun f hf => by
    refine Submodule.mem_span_singleton.2 ⟨f 0, funext fun a => ?_⟩
    rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    refine h.eq_of_forall_joined (fun j a a' ha ha' => ?_) 0 a
    have h0 := congrFun (LinearMap.mem_ker.1 hf) j
    rw [hT, hu j _ a ha, hu j _ a' ha', Pi.zero_apply, sub_eq_zero] at h0
    exact h0
  have h1 := (Submodule.finrank_mono hker).trans (finrank_span_le_card _)
  have h2 := T.finrank_range_add_finrank_ker
  have hsurj : T.range = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    simp at h1 h2 ⊢
    omega
  obtain ⟨f, hf⟩ := LinearMap.range_eq_top.1 hsurj 1
  have h3 := congrFun hf j
  rw [hT, hu j _ a ha, hu j _ a ha', sub_self] at h3
  exact zero_ne_one h3

end IsLinkNecks

end FurtherNotions.KnotFloer
