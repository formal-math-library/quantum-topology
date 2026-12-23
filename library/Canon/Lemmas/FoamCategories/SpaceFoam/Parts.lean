/-
Parts of foams between vertical walls.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Braid
import Canon.Lemmas.FoamCategories.SpaceFoam.Slices

/-!
# Parts of foams between vertical walls

Where a foam has no seams over two vertical segments, the part between these *walls* is read by
itself.

## Main definitions

* `FoamCat.SpaceFoam.IsWall`: there is neither a seam nor a dot over a point.
* `FoamCat.SpaceFoam.ReadsOn`: how the part of a foam between two walls is read.

## Main results

* `FoamCat.SpaceFoam.IsLeftDirected.exists_readsOn`: a part whose nodes have different heights is
  read as a list of layers.
* `FoamCat.SpaceFoam.ReadsOn.exists_merge`: the words of two parts side by side are combined.
-/

open Set Filter Topology
open scoped ContDiff

namespace FoamCat.SpaceFoam

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {F : SpaceFoam ι} {N : ℕ} {a b s t t₀ t₁ : ℝ}
  {x y u v w : List ℕ} {D : List Layer}

/-- There is neither a seam nor a dot over the point `a` at the height `t`. -/
def IsWall (F : SpaceFoam ι) (a t : ℝ) : Prop :=
  (∀ k, F.gap k ⟨a, t⟩ ≠ 0) ∧ ∀ i, F.dot i ≠ ⟨a, t⟩

variable (κ F) in
/-- The part between `a` and `b` of the slice at the height `t` carries one node and is read as the
layer `l`. -/
def IsLayerOn (a b t : ℝ) (l : Layer) : Prop :=
  ∃ x ∈ Ioo a b, F.IsNodeAt κ ⟨x, t⟩ l.2.1 ∧ F.IsSlice (Ico a x) t l.1 ∧ F.IsSlice (Ioc x b) t l.2.2

variable (κ F) in
/-- Between the heights `t₀` and `t₁` the part of the foam between `a` and `b` is read as the layers
`D`. -/
inductive ReadsOn (a b : ℝ) : ℝ → List ℕ → List Layer → ℝ → List ℕ → Prop
  | nil {t₀ t₁ : ℝ} {x : List ℕ} (h : t₀ ≤ t₁) (slice : ∀ t ∈ Icc t₀ t₁, F.IsSlice (Icc a b) t x) :
      ReadsOn a b t₀ x [] t₁ x
  | cons {t₀ t t' t₁ : ℝ} {u v y : List ℕ} {g : Node} {D : List Layer} (h₀ : t₀ < t) (h₁ : t < t')
      (below : ∀ s ∈ Ico t₀ t, F.IsSlice (Icc a b) s (u ++ g.dom ++ v))
      (node : IsLayerOn κ F a b t (u, g, v))
      (above : ∀ s ∈ Ioc t t', F.IsSlice (Icc a b) s (u ++ g.cod ++ v))
      (rest : ReadsOn a b t' (u ++ g.cod ++ v) D t₁ y) :
      ReadsOn a b t₀ (u ++ g.dom ++ v) ((u, g, v) :: D) t₁ y

/-- The vertices of a slice with the germs of the foam there. -/
theorem IsSlice.exists_germs [Finite ι] {I : Set ℝ} (h : F.IsSlice I t w)
    (hF : F.IsLeftDirected κ N) :
    ∃ L : List (ℝ × List ℕ), L.flatMap Prod.snd = w ∧ (L.map Prod.fst).Pairwise (· < ·) ∧
      (∀ p ∈ L, p.1 ∈ I ∧ ¬IsWall F p.1 t ∧ F.HasGerm (𝓝 t) p.1 p.2) ∧
      ∀ x ∈ I, (∀ p ∈ L, p.1 ≠ x) → IsWall F x t := by
  rw [isSlice_iff] at h
  obtain ⟨⟨L, rfl, h₁, h₂⟩, h₃, h₄⟩ := h
  have hd : ∀ x ∈ I, ∀ i, F.dot i ≠ ⟨x, t⟩ := fun x hx i hi =>
    h₄ i (by rw [hi]) (by rwa [hi])
  refine ⟨L.map fun p => (p.1, [p.2]), ?_, by simpa [Function.comp_def] using h₁, fun p hp => ?_,
    fun x hx hL => ⟨fun k hk => ?_, hd x hx⟩⟩
  · rw [List.flatMap_map]
    exact List.flatMap_pure_eq_map _ _
  · obtain ⟨⟨x, k⟩, hxk, rfl⟩ := List.mem_map.1 hp
    obtain ⟨hx, hk⟩ := (h₂ x k).2 hxk
    refine ⟨hx, fun h => h.1 k hk, hasGerm_vertex hF (z := ⟨x, t⟩) hk
      (h₃ x hx k hk) (fun l hl hl' => hl ?_) (hd x hx)⟩
    have hn : (L.map Prod.fst).Nodup := h₁.imp fun h => h.ne
    exact congrArg Prod.snd (List.inj_on_of_nodup_map hn ((h₂ x l).1 ⟨hx, hl'⟩) hxk rfl)
  · exact hL (x, [k]) (List.mem_map.2 ⟨(x, k), (h₂ x k).1 ⟨hx, hk⟩, rfl⟩) rfl

/-- The slices near a web are the same webs. -/
theorem IsSlice.eventually [Finite ι] (h : F.IsSlice (Icc a b) t w) (hF : F.IsLeftDirected κ N)
    (ha : IsWall F a t) (hb : IsWall F b t) : ∀ᶠ s in 𝓝 t, F.IsSlice (Icc a b) s w := by
  obtain ⟨L, rfl, h₁, h₂, h₃⟩ := h.exists_germs hF
  refine eventually_isSlice hF le_rfl h₁ (fun p hp => ?_) (fun p hp => (h₂ p hp).2.2) h₃
  obtain ⟨h₄, h₅, -⟩ := h₂ p hp
  exact ⟨h₄.1.lt_of_ne fun h => h₅ (h ▸ ha), h₄.2.lt_of_ne fun h => h₅ (h ▸ hb)⟩

/-- The slices near a node are the words of its layer. -/
theorem IsLayerOn.eventually [Finite ι] {g : Node} (h : IsLayerOn κ F a b t (u, g, v))
    (hF : F.IsLeftDirected κ N) (ha : IsWall F a t) (hb : IsWall F b t) :
    (∀ᶠ s in 𝓝[<] t, F.IsSlice (Icc a b) s (u ++ g.dom ++ v)) ∧
      ∀ᶠ s in 𝓝[>] t, F.IsSlice (Icc a b) s (u ++ g.cod ++ v) := by
  obtain ⟨x, hxab, hx, hu, hv⟩ := h
  obtain ⟨L, rfl, h₁, h₂, h₃⟩ := hu.exists_germs hF
  obtain ⟨M, rfl, h₁', h₂', h₃'⟩ := hv.exists_germs hF
  have key : ∀ {l : Filter ℝ} {w : List ℕ}, l ≤ 𝓝 t → F.HasGerm l x w →
      ∀ᶠ s in l, F.IsSlice (Icc a b) s (L.flatMap Prod.snd ++ w ++ M.flatMap Prod.snd) := by
    intro l w hl hw
    have := eventually_isSlice hF hl (a := a) (b := b) (L := L ++ [(x, w)] ++ M) ?_ ?_ ?_ ?_
    · simpa using this
    · simp only [List.map_append, List.map_cons, List.append_assoc, List.singleton_append,
        List.pairwise_append, List.pairwise_cons, List.mem_cons, List.forall_mem_map]
      refine ⟨h₁, ⟨fun q hq => (h₂' q hq).1.1, h₁'⟩, fun p hp y hy => ?_⟩
      obtain rfl | hy := hy
      · exact (h₂ p hp).1.2
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
        exact lt_trans (h₂ p hp).1.2 (h₂' q hq).1.1
    · simp only [List.mem_append, List.mem_singleton]
      rintro p ((hp | rfl) | hp)
      · obtain ⟨h₄, h₅, -⟩ := h₂ p hp
        exact ⟨h₄.1.lt_of_ne fun h => h₅ (h ▸ ha), h₄.2.trans hxab.2⟩
      · exact hxab
      · obtain ⟨h₄, h₅, -⟩ := h₂' p hp
        exact ⟨hxab.1.trans h₄.1, h₄.2.lt_of_ne fun h => h₅ (h ▸ hb)⟩
    · simp only [List.mem_append, List.mem_singleton]
      rintro p ((hp | rfl) | hp)
      exacts [(h₂ p hp).2.2.mono fun δ h => hl h, hw, (h₂' p hp).2.2.mono fun δ h => hl h]
    · simp only [List.mem_append, List.mem_singleton]
      intro y hy hL
      rcases lt_trichotomy y x with hyx | rfl | hyx
      · exact h₃ y ⟨hy.1, hyx⟩ fun p hp => hL p (.inl (.inl hp))
      · exact (hL (y, w) (.inl (.inr rfl)) rfl).elim
      · exact h₃' y ⟨hyx, hy.2⟩ fun p hp => hL p (.inr hp)
  exact ⟨key nhdsWithin_le_nhds (hx.hasGerm_dom hF), key nhdsWithin_le_nhds (hx.hasGerm_cod hF)⟩

/-- Webs between two walls change only at the heights of the nodes. -/
theorem IsSlice.of_isPreconnected [Finite ι] (hw : F.IsSlice (Icc a b) s w)
    (hF : F.IsLeftDirected κ N) {J : Set ℝ} (hJ : IsPreconnected J)
    (ha : ∀ t ∈ J, IsWall F a t) (hb : ∀ t ∈ J, IsWall F b t)
    (h : ∀ s ∈ J, ∃ w, F.IsSlice (Icc a b) s w) (hs : s ∈ J) (ht : t ∈ J) :
    F.IsSlice (Icc a b) t w := by
  refine (hJ.induction₂ (fun s t => ∀ w, F.IsSlice (Icc a b) s w ↔ F.IsSlice (Icc a b) t w)
    (fun s hs => ?_) (fun _ _ _ _ _ _ h h' w => (h w).trans (h' w)) (fun _ _ _ _ h w => (h w).symm)
    hs ht w).1 hw
  obtain ⟨w, hw⟩ := h s hs
  filter_upwards [nhdsWithin_le_nhds (hw.eventually hF (ha s hs) (hb s hs))] with t ht v
  exact ⟨fun h => h.unique hw ▸ ht, fun h => h.unique ht ▸ hw⟩

theorem ReadsOn.isSlice_left (h : ReadsOn κ F a b t₀ x D t₁ y) : F.IsSlice (Icc a b) t₀ x := by
  cases h with
  | nil h slice => exact slice _ (left_mem_Icc.2 h)
  | cons h₀ h₁ below node above rest => exact below _ (left_mem_Ico.2 h₀)

/-- The part of a foam between two walls is read as a word when its nodes have different heights. -/
theorem IsLeftDirected.exists_readsOn [Finite ι] (hF : F.IsLeftDirected κ N) (h : t₀ ≤ t₁)
    (ha : ∀ t ∈ Icc t₀ t₁, IsWall F a t) (hb : ∀ t ∈ Icc t₀ t₁, IsWall F b t) (T : Finset ℝ)
    (hT : ∀ t ∈ T, t₀ < t ∧ t < t₁ ∧ ∃ l, IsLayerOn κ F a b t l)
    (h' : ∀ t ∈ Icc t₀ t₁, t ∉ T → ∃ w, F.IsSlice (Icc a b) t w) :
    ∃ x D y, ReadsOn κ F a b t₀ x D t₁ y := by
  induction T using Finset.induction_on_min generalizing t₀ with
  | empty =>
    have h₁ : ∀ t ∈ Icc t₀ t₁, ∃ w, F.IsSlice (Icc a b) t w := fun t ht =>
      h' t ht (Finset.notMem_empty _)
    obtain ⟨w, hw⟩ := h₁ t₀ (left_mem_Icc.2 h)
    exact ⟨w, [], w, .nil h fun t ht =>
      hw.of_isPreconnected hF isPreconnected_Icc ha hb h₁ (left_mem_Icc.2 h) ht⟩
  | insert t T ht ih =>
    obtain ⟨h₀, h₁, ⟨u, g, v⟩, hl⟩ := hT t (Finset.mem_insert_self _ _)
    have hlt : ∀ {s}, t < s → ∀ᶠ t' in 𝓝[>] t, t' < s := fun hs =>
      nhdsWithin_le_nhds (Iio_mem_nhds hs)
    obtain ⟨t', h₂, h₃, h₄⟩ := (((Finset.eventually_all T).2 fun s hs => hlt (ht s hs)).and
      ((hlt h₁).and self_mem_nhdsWithin)).exists
    have i₁ : Icc t' t₁ ⊆ Icc t₀ t₁ := Icc_subset_Icc_left (h₀.le.trans (le_of_lt h₄))
    have i₂ : Ico t₀ t ⊆ Icc t₀ t₁ := fun s hs => ⟨hs.1, hs.2.le.trans h₁.le⟩
    have i₃ : Ioc t t' ⊆ Icc t₀ t₁ := fun s hs => ⟨h₀.le.trans hs.1.le, hs.2.trans h₃.le⟩
    obtain ⟨x, D, y, hD⟩ := ih h₃.le (fun t ht => ha t (i₁ ht)) (fun t ht => hb t (i₁ ht))
      (fun s hs => ⟨h₂ s hs, (hT s (Finset.mem_insert_of_mem hs)).2⟩)
      fun s hs hsT => h' s (i₁ hs) (by
        rw [Finset.mem_insert, not_or]
        exact ⟨(lt_of_lt_of_le h₄ hs.1).ne', hsT⟩)
    have ht₀ : t ∈ Icc t₀ t₁ := ⟨h₀.le, h₁.le⟩
    obtain ⟨hbl, hab⟩ := hl.eventually hF (ha t ht₀) (hb t ht₀)
    have hb' : ∀ s ∈ Ico t₀ t, ∃ w, F.IsSlice (Icc a b) s w := fun s hs => h' s (i₂ hs) (by
      rw [Finset.mem_insert, not_or]
      exact ⟨hs.2.ne, fun h => (ht s h).not_gt hs.2⟩)
    have ha' : ∀ s ∈ Ioc t t', ∃ w, F.IsSlice (Icc a b) s w := fun s hs => h' s (i₃ hs) (by
      rw [Finset.mem_insert, not_or]
      exact ⟨hs.1.ne', fun h => (h₂ s h).not_ge hs.2⟩)
    obtain ⟨p, hp, hp₀⟩ := (hbl.and (Ico_mem_nhdsLT h₀)).exists
    obtain ⟨q, hq, hq₀⟩ := (hab.and (Ioc_mem_nhdsGT h₄)).exists
    have hq : ∀ s ∈ Ioc t t', F.IsSlice (Icc a b) s _ := fun s hs =>
      hq.of_isPreconnected hF isPreconnected_Ioc (fun t ht => ha t (i₃ ht))
        (fun t ht => hb t (i₃ ht)) ha' hq₀ hs
    obtain rfl := hD.isSlice_left.unique (hq t' (right_mem_Ioc.2 h₄))
    exact ⟨_, _, y, .cons h₀ h₄ (fun s hs => hp.of_isPreconnected hF isPreconnected_Ico
      (fun t ht => ha t (i₂ ht)) (fun t ht => hb t (i₂ ht)) hb' hp₀ hs) hl hq hD⟩

theorem ReadsOn.lower (h : ReadsOn κ F a b t₀ x D t₁ y) (ht : t ≤ t₀)
    (hs : ∀ s ∈ Icc t t₀, F.IsSlice (Icc a b) s x) : ReadsOn κ F a b t x D t₁ y := by
  cases h with
  | nil h slice =>
    exact .nil (ht.trans h) fun s h' => (le_total s t₀).elim (fun h₁ => hs s ⟨h'.1, h₁⟩)
      fun h₁ => slice s ⟨h₁, h'.2⟩
  | cons h₀ h₁ below node above rest =>
    exact .cons (ht.trans_lt h₀) h₁ (fun s h' => (le_total s t₀).elim
      (fun h₁ => hs s ⟨h'.1, h₁⟩) fun h₁ => below s ⟨h₁, h'.2⟩) node above rest

variable {O : Finset ℕ} {c : ℝ} {u₁ v₁ : List ℕ} {L R : List Layer} {g : Node}

theorem IsSlice.append (hu : F.IsSlice (Icc a b) t u) (hv : F.IsSlice (Icc b c) t v) (hab : a ≤ b)
    (hbc : b ≤ c) (hb : IsWall F b t) : F.IsSlice (Icc a c) t (u ++ v) := by
  have := hu.union hv (fun x hx => hx.2) (fun x hx => hx.1) hb.1
  rwa [Icc_union_Icc_eq_Icc hab hbc] at this

theorem IsLayerOn.append_right (h : IsLayerOn κ F a b t (u, g, w)) (hv : F.IsSlice (Icc b c) t v)
    (hbc : b ≤ c) (hb : IsWall F b t) : IsLayerOn κ F a c t (u, g, w ++ v) := by
  obtain ⟨x, hx, h₁, h₂, h₃⟩ := h
  refine ⟨x, ⟨hx.1, hx.2.trans_le hbc⟩, h₁, h₂, ?_⟩
  have := h₃.union hv (fun x hx => hx.2) (fun x hx => hx.1) hb.1
  rwa [Ioc_union_Icc_eq_Ioc hx.2 hbc] at this

theorem IsLayerOn.append_left (h : IsLayerOn κ F b c t (v, g, w)) (hu : F.IsSlice (Icc a b) t u)
    (hab : a ≤ b) (hb : IsWall F b t) : IsLayerOn κ F a c t (u ++ v, g, w) := by
  obtain ⟨x, hx, h₁, h₂, h₃⟩ := h
  refine ⟨x, ⟨hab.trans_lt hx.1, hx.2⟩, h₁, ?_, h₃⟩
  have := hu.union h₂ (fun x hx => hx.2) (fun x hx => hx.1) hb.1
  rwa [Icc_union_Ico_eq_Ico hab hx.1] at this

theorem ReadsOn.isPath (h : ReadsOn κ F a b t₀ x D t₁ y) : IsPath x D y := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => exact ⟨rfl, ih⟩

theorem ReadsOn.le (h : ReadsOn κ F a b t₀ x D t₁ y) : t₀ ≤ t₁ := by
  induction h with
  | nil h => exact h
  | cons h₀ h₁ _ _ _ _ ih => exact h₀.le.trans (h₁.le.trans ih)

/-- The words of two parts of a foam side by side are combined to a word of their union. -/
theorem ReadsOn.exists_merge (hL : ReadsOn κ F a b t₀ u L t₁ u₁) (hR : ReadsOn κ F b c t₀ v R t₁ v₁)
    (hab : a ≤ b) (hbc : b ≤ c) (hb : ∀ t ∈ Icc t₀ t₁, IsWall F b t)
    (h : ∀ t l l', IsLayerOn κ F a b t l → ¬IsLayerOn κ F b c t l') :
    ∃ M, ReadsOn κ F a c t₀ (u ++ v) M t₁ (u₁ ++ v₁) ∧
      Equivalent O (u ++ v) (u₁ ++ v₁) (beside [] L v ++ beside u₁ R []) M := by
  induction hn : L.length + R.length using Nat.strong_induction_on generalizing t₀ u v L R with
  | _ n ih =>
  subst hn
  -- the lowest node is on the right
  have stepR : ∀ {t t' : ℝ} {p q : List ℕ} {g : Node} {R' : List Layer}, t₀ < t → t < t' →
      ReadsOn κ F a b t' u L t₁ u₁ → (∀ s ∈ Icc t₀ t', F.IsSlice (Icc a b) s u) →
      v = p ++ g.dom ++ q → R = (p, g, q) :: R' →
      (∀ s ∈ Ico t₀ t, F.IsSlice (Icc b c) s (p ++ g.dom ++ q)) → IsLayerOn κ F b c t (p, g, q) →
      (∀ s ∈ Ioc t t', F.IsSlice (Icc b c) s (p ++ g.cod ++ q)) →
      ReadsOn κ F b c t' (p ++ g.cod ++ q) R' t₁ v₁ →
      ∃ M, ReadsOn κ F a c t₀ (u ++ v) M t₁ (u₁ ++ v₁) ∧
        Equivalent O (u ++ v) (u₁ ++ v₁) (beside [] L v ++ beside u₁ R []) M := by
    rintro t t' p q g R' h₀ h₁ hL' hu rfl rfl below node above rest
    have ht' := rest.le
    obtain ⟨M, hM, he⟩ := ih _ (by simp) hL' rest
      (fun t ht => hb t ⟨h₀.le.trans (h₁.le.trans ht.1), ht.2⟩) rfl
    refine ⟨(u ++ p, g, q) :: M, ?_, ?_⟩
    · have := ReadsOn.cons (κ := κ) (F := F) (a := a) (b := c) (u := u ++ p) (v := q) (g := g)
        (D := M) (y := u₁ ++ v₁) h₀ h₁ (fun s hs => ?_)
        (node.append_left (hu t ⟨h₀.le, h₁.le⟩) hab (hb t ⟨h₀.le, h₁.le.trans ht'⟩))
        (fun s hs => ?_) (by simpa using hM)
      · simpa using this
      · simpa using (hu s ⟨hs.1, hs.2.le.trans h₁.le⟩).append (below s hs) hab hbc
          (hb s ⟨hs.1, hs.2.le.trans (h₁.le.trans ht')⟩)
      · simpa using (hu s ⟨h₀.le.trans hs.1.le, hs.2⟩).append (above s hs) hab hbc
          (hb s ⟨h₀.le.trans hs.1.le, hs.2.trans ht'⟩)
    · have i₁ := (Equivalent.interchange (O := O) hL.isPath (D' := [(p, g, q)])
        (x' := p ++ g.dom ++ q) (y' := p ++ g.cod ++ q) ⟨rfl, rfl⟩).append_right
        (by simpa using rest.isPath.beside u₁ [])
      have i₂ := he.append_left (x := u ++ (p ++ g.dom ++ q)) (D := [(u ++ p, g, q)]) (by simp)
      simpa using i₁.trans (by simpa using i₂)
  -- the lowest node is on the left
  have stepL : ∀ {t t' : ℝ} {p q : List ℕ} {g : Node} {L' : List Layer}, t₀ < t → t < t' →
      ReadsOn κ F b c t' v R t₁ v₁ → (∀ s ∈ Icc t₀ t', F.IsSlice (Icc b c) s v) →
      u = p ++ g.dom ++ q → L = (p, g, q) :: L' →
      (∀ s ∈ Ico t₀ t, F.IsSlice (Icc a b) s (p ++ g.dom ++ q)) → IsLayerOn κ F a b t (p, g, q) →
      (∀ s ∈ Ioc t t', F.IsSlice (Icc a b) s (p ++ g.cod ++ q)) →
      ReadsOn κ F a b t' (p ++ g.cod ++ q) L' t₁ u₁ →
      ∃ M, ReadsOn κ F a c t₀ (u ++ v) M t₁ (u₁ ++ v₁) ∧
        Equivalent O (u ++ v) (u₁ ++ v₁) (beside [] L v ++ beside u₁ R []) M := by
    rintro t t' p q g L' h₀ h₁ hR' hv rfl rfl below node above rest
    have ht' := rest.le
    obtain ⟨M, hM, he⟩ := ih _ (by simp) rest hR'
      (fun t ht => hb t ⟨h₀.le.trans (h₁.le.trans ht.1), ht.2⟩) rfl
    refine ⟨(p, g, q ++ v) :: M, ?_, ?_⟩
    · have := ReadsOn.cons (κ := κ) (F := F) (a := a) (b := c) (u := p) (v := q ++ v) (g := g)
        (D := M) (y := u₁ ++ v₁) h₀ h₁ (fun s hs => ?_)
        (node.append_right (hv t ⟨h₀.le, h₁.le⟩) hbc (hb t ⟨h₀.le, h₁.le.trans ht'⟩))
        (fun s hs => ?_) (by simpa using hM)
      · simpa using this
      · simpa using (below s hs).append (hv s ⟨hs.1, hs.2.le.trans h₁.le⟩) hab hbc
          (hb s ⟨hs.1, hs.2.le.trans (h₁.le.trans ht')⟩)
      · simpa using (above s hs).append (hv s ⟨h₀.le.trans hs.1.le, hs.2⟩) hab hbc
          (hb s ⟨h₀.le.trans hs.1.le, hs.2.trans ht'⟩)
    · simpa using he.append_left (x := p ++ g.dom ++ q ++ v) (D := [(p, g, q ++ v)]) (by simp)
  cases hL with
  | nil hl slice =>
    cases hR with
    | nil hr slice' =>
      exact ⟨[], .nil hl fun t ht => (slice t ht).append (slice' t ht) hab hbc (hb t ht), .refl _⟩
    | cons h₀ h₁ below node above rest =>
      exact stepR h₀ h₁ (.nil rest.le fun t ht => slice t ⟨h₀.le.trans (h₁.le.trans ht.1), ht.2⟩)
        (fun t ht => slice t ⟨ht.1, ht.2.trans rest.le⟩) rfl rfl below node above rest
  | @cons _ t t' _ _ _ _ _ _ h₀ h₁ below node above rest =>
    cases hR with
    | nil hr slice' =>
      exact stepL h₀ h₁ (.nil rest.le fun t ht => slice' t ⟨h₀.le.trans (h₁.le.trans ht.1), ht.2⟩)
        (fun t ht => slice' t ⟨ht.1, ht.2.trans rest.le⟩) rfl rfl below node above rest
    | @cons _ s s' _ _ _ _ _ _ i₀ i₁ below' node' above' rest' =>
      rcases lt_trichotomy t s with hlt | rfl | hlt
      · obtain ⟨r, hr, hr'⟩ := exists_between (lt_min h₁ hlt)
        rw [lt_min_iff] at hr'
        exact stepL h₀ hr
          (.cons hr'.2 i₁ (fun s hs => below' s ⟨h₀.le.trans (hr.le.trans hs.1), hs.2⟩)
            node' above' rest') (fun s hs => below' s ⟨hs.1, hs.2.trans_lt hr'.2⟩) rfl rfl below
          node (fun s hs => above s ⟨hs.1, hs.2.trans hr'.1.le⟩)
          (rest.lower hr'.1.le fun s hs => above s ⟨hr.trans_le hs.1, hs.2⟩)
      · exact (h _ _ _ node node').elim
      · obtain ⟨r, hr, hr'⟩ := exists_between (lt_min i₁ hlt)
        rw [lt_min_iff] at hr'
        exact stepR i₀ hr
          (.cons hr'.2 h₁ (fun s hs => below s ⟨i₀.le.trans (hr.le.trans hs.1), hs.2⟩)
            node above rest) (fun s hs => below s ⟨hs.1, hs.2.trans_lt hr'.2⟩) rfl rfl below' node'
          (fun s hs => above' s ⟨hs.1, hs.2.trans hr'.1.le⟩)
          (rest'.lower hr'.1.le fun s hs => above' s ⟨hr.trans_le hs.1, hs.2⟩)

end FoamCat.SpaceFoam
