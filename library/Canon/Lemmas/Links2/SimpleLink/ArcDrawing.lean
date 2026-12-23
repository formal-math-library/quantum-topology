/-
Graphs drawn with arcs, and the number of arcs at a point.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.ProjIcc

/-!
# Graphs drawn with arcs

A graph is drawn in a space by giving its vertices as points and its edges as arcs that meet only
in their ends.

The number of arcs that leave a point of a set and cover a neighbourhood of it depends on the set
alone.  So two graphs drawn on the same set have the same degree at common vertices, and a vertex of
one that is inside an arc of the other has degree two.

## Main definitions and results

* `Published2.Links.SpineComplex.IsDrawing`: a drawing of a graph.
* `Published2.Links.SpineComplex.IsDrawing.eq_iff`: two drawings of one graph have the same
  coincidences.
* `Published2.Links.SimpleLink.IsStar`: arcs around a point.
* `Published2.Links.SimpleLink.IsStar.card_eq`: their number is determined.
* `Published2.Links.SimpleLink.isStar_vertex`, `isStar_inner`: the arcs around a vertex of a
  drawing and around a point inside an arc.
-/

noncomputable section

open Set Topology Filter

namespace Published2.Links.SpineComplex

/-- A graph with vertices `V`, edges `I` and the given ends, drawn in a space: the vertices are the
points `p v` and the edges are the arcs `γ i`, `-1 ≤ u ≤ 1`, which meet only in their ends. -/
structure IsDrawing {V I E : Type*} [TopologicalSpace E] (ends : I → V × V) (p : V → E)
    (γ : I → ℝ → E) : Prop where
  /-- Different vertices are different points. -/
  injective : Function.Injective p
  /-- The arcs are continuous. -/
  continuousOn : ∀ i, ContinuousOn (γ i) (Icc (-1) 1)
  /-- The arcs do not meet themselves. -/
  injOn : ∀ i, InjOn (γ i) (Icc (-1) 1)
  /-- The arcs start at the first end. -/
  start : ∀ i, γ i (-1) = p (ends i).1
  /-- The arcs stop at the second end. -/
  stop : ∀ i, γ i 1 = p (ends i).2
  /-- A point of an arc on another arc is an end of it. -/
  meet : ∀ i j, i ≠ j → ∀ u ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1, γ i u = γ j v →
    u = -1 ∨ u = 1

namespace IsDrawing

variable {V I E F : Type*} [TopologicalSpace E] [TopologicalSpace F] {ends : I → V × V} {p : V → E}
  {γ : I → ℝ → E} {p' : V → F} {γ' : I → ℝ → F}

/-- Points of the arcs of one drawing that coincide also coincide in another. -/
theorem eq_of_eq (h : IsDrawing ends p γ) (h' : IsDrawing ends p' γ') {i j : I} {u v : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1) (he : γ i u = γ j v) :
    γ' i u = γ' j v := by
  by_cases hij : i = j
  · subst hij
    rw [h.injOn i hu hv he]
  have h1 := h.meet i j hij u hu v hv he
  have h2 := h.meet j i (Ne.symm hij) v hv u hu he.symm
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · rw [h.start, h.start] at he
    rw [h'.start, h'.start, h.injective he]
  · rw [h.start, h.stop] at he
    rw [h'.start, h'.stop, h.injective he]
  · rw [h.stop, h.start] at he
    rw [h'.stop, h'.start, h.injective he]
  · rw [h.stop, h.stop] at he
    rw [h'.stop, h'.stop, h.injective he]

/-- The coincidences of the points of the arcs are the same in two drawings of a graph. -/
theorem eq_iff (h : IsDrawing ends p γ) (h' : IsDrawing ends p' γ') {i j : I} {u v : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1) : γ i u = γ j v ↔ γ' i u = γ' j v :=
  ⟨h.eq_of_eq h' hu hv, h'.eq_of_eq h hu hv⟩

end IsDrawing

end Published2.Links.SpineComplex

namespace Published2.Links.SimpleLink

open SpineComplex

/-- The arcs `δ j` leave the point `x` of the set `S`, meet nowhere else, and cover a neighbourhood
of the point in the set. -/
structure IsStar {E J : Type*} [TopologicalSpace E] (S : Set E) (x : E) (δ : J → ℝ → E) :
    Prop where
  /-- The arcs are continuous. -/
  continuousOn : ∀ j, ContinuousOn (δ j) (Icc 0 1)
  /-- They lie in the set. -/
  mapsTo : ∀ j, MapsTo (δ j) (Icc 0 1) S
  /-- They leave the point. -/
  zero : ∀ j, δ j 0 = x
  /-- They meet nowhere else. -/
  eq_of_eq : ∀ j k, ∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, δ j u = δ k v → j = k ∧ u = v
  /-- They cover a neighbourhood. -/
  mem_nhds : ⋃ j, δ j '' Icc 0 1 ∈ 𝓝[S] x

namespace IsStar

variable {E J J' : Type*} [TopologicalSpace E] [Finite J] {S : Set E} {x : E} {δ : J → ℝ → E}
  {δ' : J' → ℝ → E}

omit [Finite J] in
/-- The arcs do not come back to the point. -/
theorem ne (h : IsStar S x δ) (j : J) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) : δ j u ≠ x := fun he =>
  hu.1.ne' (h.eq_of_eq j j u hu 0 (by simp) (he.trans (h.zero j).symm)).2

/-- The arcs begin in any neighbourhood of the point. -/
theorem exists_radius (h : IsStar S x δ) {N : Set E} (hN : N ∈ 𝓝[S] x) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∀ j, ∀ u ∈ Icc 0 r, δ j u ∈ N := by
  have h1 : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] 0, ∀ j, δ j u ∈ N := eventually_all.2 fun j => by
    refine (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩ : Tendsto (δ j) (𝓝[Icc (0 : ℝ) 1] 0) (𝓝[S] x)) hN
    · exact h.zero j ▸ h.continuousOn j 0 (by simp)
    · exact eventually_nhdsWithin_of_forall fun u hu => h.mapsTo j hu
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 h1
  refine ⟨min (ε / 2) 1, ⟨lt_min (by linarith) one_pos, min_le_right _ _⟩, fun j u hu => ?_⟩
  refine hball ⟨?_, hu.1, hu.2.trans (min_le_right _ _)⟩ j
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
  linarith [hu.2.trans (min_le_left _ _)]

variable [T2Space E]

omit [Finite J] in
theorem isClosed_image (h : IsStar S x δ) (j : J) {r s : ℝ} (hr : 0 ≤ r) (hs : s ≤ 1) :
    IsClosed (δ j '' Icc r s) :=
  (isCompact_Icc.image_of_continuousOn ((h.continuousOn j).mono (Icc_subset_Icc hr hs))).isClosed

/-- The first pieces of the arcs still cover a neighbourhood. -/
theorem mem_nhds_of_pos (h : IsStar S x δ) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ⋃ j, δ j '' Icc 0 r ∈ 𝓝[S] x := by
  have hK : IsClosed (⋃ j, δ j '' Icc r 1) :=
    isClosed_iUnion_of_finite fun j => h.isClosed_image j hr.1.le le_rfl
  have hx : x ∈ (⋃ j, δ j '' Icc r 1)ᶜ := fun hx => by
    obtain ⟨j, u, hu, he⟩ := mem_iUnion.1 hx
    exact h.ne j ⟨hr.1.trans_le hu.1, hu.2⟩ he
  filter_upwards [h.mem_nhds, mem_nhdsWithin_of_mem_nhds (hK.isOpen_compl.mem_nhds hx)] with
    z hz hz'
  obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 hz
  refine mem_iUnion.2 ⟨j, u, ⟨hu.1, le_of_not_ge fun hru => hz' ?_⟩, rfl⟩
  exact mem_iUnion.2 ⟨j, u, ⟨hru, hu.2⟩, rfl⟩

end IsStar

/-- The members of a finite closed cover of a connected set are chained by the pairs that meet. -/
theorem reflTransGen_of_isPreconnected {E J : Type*} [TopologicalSpace E] [Finite J]
    {F : J → Set E} (hF : ∀ j, IsClosed (F j)) {C : Set E} (hC : IsPreconnected C)
    (hcov : C ⊆ ⋃ j, F j) {R : J → J → Prop}
    (hR : ∀ j k, j ≠ k → ∀ z ∈ C, z ∈ F j → z ∈ F k → R j k) {j k : J}
    (hj : (C ∩ F j).Nonempty) (hk : (C ∩ F k).Nonempty) : Relation.ReflTransGen R j k := by
  by_contra hjk
  let A : Set J := {l | Relation.ReflTransGen R j l}
  obtain ⟨z, hzC, hzA, hzB⟩ := isPreconnected_closed_iff.1 hC (⋃ l ∈ A, F l) (⋃ l ∈ Aᶜ, F l)
    ((toFinite _).isClosed_biUnion fun l _ => hF l) ((toFinite _).isClosed_biUnion fun l _ => hF l)
    (fun z hz => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 (hcov hz)
      by_cases hA : l ∈ A
      exacts [Or.inl (mem_biUnion hA hl), Or.inr (mem_biUnion hA hl)])
    (hj.mono (inter_subset_inter_right _ (subset_biUnion_of_mem (show j ∈ A from .refl))))
    (hk.mono (inter_subset_inter_right _ (subset_biUnion_of_mem (show k ∈ Aᶜ from hjk))))
  obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.1 hzA
  obtain ⟨m, hm, hzm⟩ := mem_iUnion₂.1 hzB
  exact hm (Relation.ReflTransGen.tail hl (hR l m (fun h => hm (h ▸ hl)) z hzC hzl hzm))

/-- A connected set in a finite union of closed sets that do not meet in it lies in one of them. -/
theorem exists_subset_of_isPreconnected {E J : Type*} [TopologicalSpace E] [Finite J]
    {F : J → Set E} (hF : ∀ j, IsClosed (F j)) {C : Set E} (hC : IsPreconnected C)
    (hne : C.Nonempty) (hcov : C ⊆ ⋃ j, F j) (hdisj : ∀ j k, ∀ z ∈ C, z ∈ F j → z ∈ F k → j = k) :
    ∃ j, C ⊆ F j := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hz)
  refine ⟨j, fun y hy => ?_⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hy)
  have := reflTransGen_of_isPreconnected hF hC hcov (R := Eq) (fun j k _ => hdisj j k) ⟨z, hz, hj⟩
    ⟨y, hy, hk⟩
  rw [Relation.reflTransGen_eq_self] at this
  exact this ▸ hk

namespace IsStar

variable {E J J' : Type*} [TopologicalSpace E] [T2Space E] [Finite J] [Finite J'] {S : Set E}
  {x : E} {δ : J → ℝ → E} {δ' : J' → ℝ → E}

/-- Arcs around a point are at least as many as others around it. -/
theorem card_le (h : IsStar S x δ) (h' : IsStar S x δ') : Nat.card J' ≤ Nat.card J := by
  obtain ⟨r, hr, hrN⟩ := h.exists_radius h'.mem_nhds
  have key : ∀ j, ∃ k, δ j '' Ioc 0 r ⊆ δ' k '' Icc 0 1 := fun j => by
    refine exists_subset_of_isPreconnected (fun k => h'.isClosed_image k le_rfl le_rfl)
      (isPreconnected_Ioc.image _ ((h.continuousOn j).mono fun u hu => ⟨hu.1.le, hu.2.trans hr.2⟩))
      ⟨_, mem_image_of_mem _ (right_mem_Ioc.2 hr.1)⟩
      (image_subset_iff.2 fun u hu => hrN j u (Ioc_subset_Icc_self hu)) ?_
    rintro k l _ ⟨u, hu, rfl⟩ ⟨v, hv, hkv⟩ ⟨w, hw, hlw⟩
    refine (h'.eq_of_eq k l v ⟨hv.1.lt_of_ne fun h0 => ?_, hv.2⟩ w hw (hkv.trans hlw.symm)).1
    rw [← h0, h'.zero] at hkv
    exact h.ne j ⟨hu.1, hu.2.trans hr.2⟩ hkv.symm
  choose f hf using key
  refine Nat.card_le_card_of_surjective f fun k => ?_
  obtain ⟨s, hs, hsN⟩ := h'.exists_radius (h.mem_nhds_of_pos hr)
  obtain ⟨j, u, hu, he⟩ := mem_iUnion.1 (hsN k s (right_mem_Icc.2 hs.1.le))
  have hu0 : 0 < u := hu.1.lt_of_ne fun h0 => h'.ne k hs (by rw [← he, ← h0, h.zero])
  obtain ⟨v, hv, hev⟩ := hf j (mem_image_of_mem _ ⟨hu0, hu.2⟩)
  exact ⟨j, (h'.eq_of_eq k (f j) s hs v hv (he.symm.trans hev.symm)).1.symm⟩

/-- The number of arcs around a point of a set is determined by the set. -/
theorem card_eq (h : IsStar S x δ) (h' : IsStar S x δ') : Nat.card J = Nat.card J' :=
  le_antisymm (h'.card_le h) (h.card_le h')

end IsStar

/-! ### The arcs of a drawing -/

variable {V I E : Type*} [TopologicalSpace E] {ends : I → V × V} {p : V → E} {γ : I → ℝ → E}

/-- The arcs of a drawing with the vertex `a` as an end. -/
abbrev ArcsAt (ends : I → V × V) (a : V) : Type _ := {i : I // (ends i).1 = a ∨ (ends i).2 = a}

open Classical in
/-- The place on an arc at the distance `u` from its end `a`. -/
def place (ends : I → V × V) (a : V) (i : I) (u : ℝ) : ℝ :=
  if (ends i).1 = a then u - 1 else 1 - u

theorem place_mem {a : V} {i : I} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    place ends a i u ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hu
  unfold place
  split_ifs <;> constructor <;> linarith

theorem place_ne {a : V} {i : I} {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    ¬ (place ends a i u = -1 ∨ place ends a i u = 1) := by
  obtain ⟨h0, h1⟩ := hu
  unfold place
  split_ifs <;> rintro (h | h) <;> linarith

/-- The two ends of an arc are different. -/
theorem ends_ne (h : IsDrawing ends p γ) (i : I) : (ends i).1 ≠ (ends i).2 := fun he => by
  have := h.injOn i (by simp) (by simp) ((h.start i).trans ((congrArg p he).trans (h.stop i).symm))
  norm_num at this

/-- A vertex that is an end of some arc is only at the ends of arcs. -/
theorem vertex_eq (h : IsDrawing ends p γ) {a : V} (ha : Nonempty (ArcsAt ends a)) {i : I} {v : ℝ}
    (hv : v ∈ Icc (-1 : ℝ) 1) (he : γ i v = p a) :
    v = -1 ∧ (ends i).1 = a ∨ v = 1 ∧ (ends i).2 = a := by
  have h1 : v = -1 ∨ v = 1 := by
    obtain ⟨j, hj⟩ := ha
    obtain ⟨w, hw, hjw⟩ : ∃ w, (w = -1 ∨ w = 1) ∧ γ j w = p a := by
      rcases hj with rfl | rfl
      exacts [⟨-1, Or.inl rfl, h.start j⟩, ⟨1, Or.inr rfl, h.stop j⟩]
    have hw' : w ∈ Icc (-1 : ℝ) 1 := by rcases hw with rfl | rfl <;> simp
    by_cases hij : i = j
    · subst hij
      rwa [h.injOn i hv hw' (he.trans hjw.symm)]
    · exact h.meet i j hij v hv w hw' (he.trans hjw.symm)
  rcases h1 with rfl | rfl
  · exact Or.inl ⟨rfl, h.injective ((h.start i).symm.trans he)⟩
  · exact Or.inr ⟨rfl, h.injective ((h.stop i).symm.trans he)⟩

variable [T2Space E] [Finite I]

/-- A set contains a neighbourhood of a point if it contains the arcs off closed parts that miss
the point. -/
theorem mem_nhdsWithin_of_arcs (h : IsDrawing ends p γ) {K : I → Set ℝ} (hK : ∀ i, IsClosed (K i))
    {x : E} (hx : ∀ i, ∀ v ∈ Icc (-1 : ℝ) 1, v ∈ K i → γ i v ≠ x) {N : Set E}
    (hN : ∀ i, ∀ v ∈ Icc (-1 : ℝ) 1, v ∉ K i → γ i v ∈ N) :
    N ∈ 𝓝[⋃ i, γ i '' Icc (-1) 1] x := by
  have hF : IsClosed (⋃ i, γ i '' (Icc (-1) 1 ∩ K i)) := isClosed_iUnion_of_finite fun i =>
    ((isCompact_Icc.inter_right (hK i)).image_of_continuousOn
      ((h.continuousOn i).mono inter_subset_left)).isClosed
  have hxF : x ∈ (⋃ i, γ i '' (Icc (-1) 1 ∩ K i))ᶜ := fun hxF => by
    obtain ⟨i, v, hv, he⟩ := mem_iUnion.1 hxF
    exact hx i v hv.1 hv.2 he
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hF.isOpen_compl.mem_nhds hxF)]
    with z hz hz'
  obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 hz
  exact hN i v hv fun hvK => hz' (mem_iUnion.2 ⟨i, v, ⟨hv, hvK⟩, rfl⟩)

/-- The halves of the arcs at a vertex of a drawing are a star. -/
theorem isStar_vertex (h : IsDrawing ends p γ) {a : V} (ha : Nonempty (ArcsAt ends a)) :
    IsStar (⋃ i, γ i '' Icc (-1) 1) (p a)
      fun (i : ArcsAt ends a) u => γ i.1 (place ends a i.1 u) where
  continuousOn i := (h.continuousOn i.1).comp (by unfold place; split_ifs <;> fun_prop)
    fun u hu => place_mem hu
  mapsTo i u hu := mem_iUnion.2 ⟨i.1, _, place_mem hu, rfl⟩
  zero i := by
    unfold place
    split_ifs with h1
    · rw [zero_sub, h.start, h1]
    · rw [sub_zero, h.stop, i.2.resolve_left h1]
  eq_of_eq i j u hu v hv he := by
    have hij : i.1 = j.1 := by_contra fun hij =>
      place_ne hu (h.meet _ _ hij _ (place_mem (Ioc_subset_Icc_self hu)) _ (place_mem hv) he)
    obtain rfl := Subtype.ext hij
    refine ⟨rfl, ?_⟩
    have := h.injOn _ (place_mem (Ioc_subset_Icc_self hu)) (place_mem hv) he
    unfold place at this
    split_ifs at this <;> linarith
  mem_nhds := by
    classical
    refine mem_nhdsWithin_of_arcs h (K := fun i => if (ends i).1 = a then Ici 0 else
      if (ends i).2 = a then Iic 0 else univ) (fun i => ?_) (fun i v hv hvK he => ?_)
      fun i v hv hvK => ?_
    · split_ifs
      exacts [isClosed_Ici, isClosed_Iic, isClosed_univ]
    · rcases vertex_eq h ha hv he with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
      · rw [if_pos h1, mem_Ici] at hvK
        linarith
      · rw [if_neg fun h2 => ends_ne h i (h2.trans h1.symm), if_pos h1, mem_Iic] at hvK
        linarith
    · rw [mem_iUnion]
      split_ifs at hvK with h1 h2
      · rw [mem_Ici, not_le] at hvK
        exact ⟨⟨i, Or.inl h1⟩, v + 1, ⟨by linarith [hv.1], by linarith⟩, by simp [place, h1]⟩
      · rw [mem_Iic, not_le] at hvK
        exact ⟨⟨i, Or.inr h2⟩, 1 - v, ⟨by linarith [hv.2], by linarith⟩, by simp [place, h1]⟩
      · exact absurd (mem_univ v) hvK

/-- The two directions along an arc are a star at a point inside it. -/
theorem isStar_inner (h : IsDrawing ends p γ) (i : I) {w : ℝ} (hw : w ∈ Ioo (-1 : ℝ) 1) :
    ∃ δ : Bool → ℝ → E, IsStar (⋃ i, γ i '' Icc (-1) 1) (γ i w) δ := by
  classical
  obtain ⟨c, hc, hcw⟩ : ∃ c > 0, |w| + c < 1 :=
    ⟨(1 - |w|) / 2, half_pos (sub_pos.2 (abs_lt.2 hw)), by linarith [abs_lt.2 hw]⟩
  let q : Bool → ℝ → ℝ := fun b u => w + (if b then u else -u) * c
  have hq : ∀ b, ∀ u ∈ Icc (0 : ℝ) 1, q b u ∈ Icc (-1 : ℝ) 1 := fun b u hu => by
    have h1 : u * c ≤ c := mul_le_of_le_one_left hc.le hu.2
    have h2 : 0 ≤ u * c := mul_nonneg hu.1 hc.le
    have h3 := le_abs_self w
    have h4 := neg_abs_le w
    cases b <;> simp only [q, if_true, Bool.false_eq_true, if_false] <;> constructor <;> linarith
  refine ⟨fun b u => γ i (q b u), fun b => ?_, fun b u hu => ?_, fun b => ?_,
    fun b b' u hu v hv he => ?_, ?_⟩
  · refine (h.continuousOn i).comp ?_ fun u hu => hq b u hu
    cases b <;> simp only [q, if_true, Bool.false_eq_true, if_false] <;> fun_prop
  · exact mem_iUnion.2 ⟨i, _, hq b u hu, rfl⟩
  · simp [q]
  · have h1 := h.injOn i (hq b u (Ioc_subset_Icc_self hu)) (hq b' v hv) he
    have h2 := mul_right_cancel₀ hc.ne' (add_left_cancel h1)
    have h3 := hu.1
    have h4 := hv.1
    cases b <;> cases b' <;> simp only [if_true, Bool.false_eq_true, if_false] at h2
    · exact ⟨rfl, neg_injective h2⟩
    · linarith
    · linarith
    · exact ⟨rfl, h2⟩
  · refine mem_nhdsWithin_of_arcs h (K := fun j => if j = i then {v | c ≤ |v - w|} else univ)
      (fun j => ?_) (fun j v hv hvK he => ?_) fun j v hv hvK => ?_
    · split_ifs
      exacts [isClosed_le continuous_const (by fun_prop), isClosed_univ]
    · by_cases hj : j = i
      · subst hj
        rw [h.injOn j hv (Ioo_subset_Icc_self hw) he, if_pos rfl, mem_ofPred_eq, sub_self,
          abs_zero] at hvK
        exact hc.not_ge hvK
      · rcases h.meet i j (Ne.symm hj) w (Ioo_subset_Icc_self hw) v hv he.symm with h1 | h1
        exacts [hw.1.ne' h1, hw.2.ne h1]
    · split_ifs at hvK with hj
      · subst hj
        rw [mem_ofPred_eq, not_le] at hvK
        refine mem_iUnion.2 ⟨decide (w ≤ v), |v - w| / c, ⟨by positivity,
          (div_le_one hc).2 hvK.le⟩, congrArg (γ j) ?_⟩
        by_cases hwv : w ≤ v
        · simp only [q, hwv, decide_true, if_true]
          rw [div_mul_cancel₀ _ hc.ne', abs_of_nonneg (by linarith)]
          ring
        · simp only [q, hwv, decide_false, Bool.false_eq_true, if_false]
          rw [neg_mul, div_mul_cancel₀ _ hc.ne', abs_of_nonpos (by linarith)]
          ring
      · exact absurd (mem_univ v) hvK

section Drawings

variable {V I E V' I' : Type*} [TopologicalSpace E] {ends : I → V × V} {p : V → E}
  {γ : I → ℝ → E} {ends' : I' → V' × V'} {p' : V' → E} {γ' : I' → ℝ → E}

/-- A drawing is carried along a homeomorphism. -/
theorem exists_drawing_of_homeomorph {F : Type*} [TopologicalSpace F] {S : Set F}
    (h : IsDrawing ends p γ) (hends : ∀ a, Nonempty (ArcsAt ends a))
    (e : (⋃ i, γ i '' Icc (-1) 1 : Set E) ≃ₜ S) :
    ∃ (q : V → F) (δ : I → ℝ → F), IsDrawing ends q δ ∧ S = ⋃ i, δ i '' Icc (-1) 1 := by
  have hp : ∀ a, p a ∈ ⋃ i, γ i '' Icc (-1) 1 := fun a => by
    obtain ⟨i, rfl | rfl⟩ := hends a
    exacts [mem_iUnion.2 ⟨i, -1, by simp, h.start i⟩, mem_iUnion.2 ⟨i, 1, by simp, h.stop i⟩]
  let r : I → ℝ → (⋃ i, γ i '' Icc (-1) 1 : Set E) := fun i u =>
    ⟨γ i (projIcc (-1) 1 (by norm_num) u), mem_iUnion.2 ⟨i, _, (projIcc _ _ _ u).2, rfl⟩⟩
  have hr : ∀ i, ∀ u ∈ Icc (-1 : ℝ) 1, (r i u : E) = γ i u := fun i u hu =>
    congrArg (γ i) (congrArg Subtype.val (projIcc_of_mem (by norm_num) hu))
  have hinj : ∀ i j, ∀ u ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1, (e (r i u) : F) = e (r j v) →
      γ i u = γ j v := fun i j u hu v hv he => by
    rw [← hr i u hu, ← hr j v hv, e.injective (Subtype.ext he)]
  refine ⟨fun a => e ⟨p a, hp a⟩, fun i u => e (r i u), ⟨fun a b he => ?_, fun i => ?_,
    fun i u hu v hv he => h.injOn i hu hv (hinj i i u hu v hv he), fun i => ?_, fun i => ?_,
    fun i j hij u hu v hv he => h.meet i j hij u hu v hv (hinj i j u hu v hv he)⟩, ?_⟩
  · exact h.injective (congrArg Subtype.val (e.injective (Subtype.ext he)))
  · refine (continuous_subtype_val.comp (e.continuous.comp ?_)).continuousOn
    exact Continuous.subtype_mk ((h.continuousOn i).domRestrict.comp continuous_projIcc) _
  · exact congrArg (fun x => (e x : F)) (Subtype.ext ((hr i _ (by simp)).trans (h.start i)))
  · exact congrArg (fun x => (e x : F)) (Subtype.ext ((hr i _ (by simp)).trans (h.stop i)))
  · ext y
    rw [mem_iUnion]
    constructor
    · intro hy
      obtain ⟨i, u, hu, he⟩ := mem_iUnion.1 (e.symm ⟨y, hy⟩).2
      refine ⟨i, u, hu, ?_⟩
      show (e (r i u) : F) = y
      rw [show r i u = e.symm ⟨y, hy⟩ from Subtype.ext ((hr i u hu).trans he), e.apply_symm_apply]
    · rintro ⟨i, u, hu, rfl⟩
      exact (e (r i u)).2

/-- A point of an arc is a vertex or inside the arc. -/
theorem eq_vertex_or_mem_Ioo (h : IsDrawing ends p γ) (i : I) {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) :
    (∃ a, γ i v = p a) ∨ v ∈ Ioo (-1 : ℝ) 1 := by
  rcases eq_or_ne v (-1) with rfl | h1
  · exact Or.inl ⟨_, h.start i⟩
  rcases eq_or_ne v 1 with rfl | h2
  · exact Or.inl ⟨_, h.stop i⟩
  · exact Or.inr ⟨lt_of_le_of_ne hv.1 h1.symm, lt_of_le_of_ne hv.2 h2⟩

/-- A closed set that contains an arc without its ends contains the arc. -/
theorem image_Icc_subset (h : IsDrawing ends p γ) {i : I} {F : Set E} (hF : IsClosed F)
    (hi : γ i '' Ioo (-1) 1 ⊆ F) : γ i '' Icc (-1) 1 ⊆ F := by
  have hI : closure (Ioo (-1 : ℝ) 1) = Icc (-1) 1 := closure_Ioo (by norm_num)
  rw [← hI]
  exact (ContinuousOn.image_closure (hI ▸ h.continuousOn i)).trans (closure_minimal hi hF)

variable [T2Space E] [Finite I] [Finite I']

/-- A vertex that two drawings of a set have in common has the same number of arcs in both. -/
theorem card_arcsAt_eq (h : IsDrawing ends p γ) (h' : IsDrawing ends' p' γ')
    (hS : ⋃ i, γ i '' Icc (-1) 1 = ⋃ i, γ' i '' Icc (-1) 1) {a : V} {a' : V'}
    (ha : Nonempty (ArcsAt ends a)) (ha' : Nonempty (ArcsAt ends' a')) (he : p a = p' a') :
    Nat.card (ArcsAt ends a) = Nat.card (ArcsAt ends' a') :=
  (isStar_vertex h ha).card_eq (hS ▸ he ▸ isStar_vertex h' ha')

/-- A vertex of a drawing of a set that is inside an arc of another has two arcs. -/
theorem card_arcsAt_eq_two (h : IsDrawing ends p γ) (h' : IsDrawing ends' p' γ')
    (hS : ⋃ i, γ i '' Icc (-1) 1 = ⋃ i, γ' i '' Icc (-1) 1) {a : V}
    (ha : Nonempty (ArcsAt ends a)) {k : I'} {w : ℝ} (hw : w ∈ Ioo (-1 : ℝ) 1)
    (he : p a = γ' k w) : Nat.card (ArcsAt ends a) = 2 := by
  obtain ⟨δ, hδ⟩ := isStar_inner h' k hw
  rw [(isStar_vertex h ha).card_eq (hS ▸ he ▸ hδ), Nat.card_eq_fintype_card, Fintype.card_bool]

end Drawings

end Published2.Links.SimpleLink

end
