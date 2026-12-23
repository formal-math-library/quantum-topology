/-
The common graph of two subdivisions of a sphere.
-/
import Canon.Lemmas.DefectTQFT.Bord.AlignedCharts
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.CommonGraph
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.SubdividedStars
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Vertices

/-!
# The common graph of two subdivisions of a sphere

Two subdivisions of a decorated sphere that cut its edges at the same vertices have the parts of
these edges in common.

## Main results

* `FurtherNotions.RTDefect.haveCommonGraph`: they are a common graph.
-/

open Finset CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
  DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v

namespace FurtherNotions.RTDefect

/-- A list can be turned so that a part of it begins anywhere. -/
theorem exists_isRotated_filter {α : Type*} {p : α → Bool} {l m : List α} (h : l.filter p ~r m) :
    ∃ l', l ~r l' ∧ l'.filter p = m := by
  obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.1 h
  rw [List.rotate_eq_drop_append_take hn]
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ :=
    List.filter_eq_append_iff.1 (List.take_append_drop n (l.filter p)).symm
  exact ⟨l₂ ++ l₁, List.isRotated_append, by rw [List.filter_append, h₁, h₂]⟩

/-- Two arrangements of at most two elements are one after a turn. -/
theorem isRotated_of_perm {α : Type*} {l l' : List α} (h : l.Perm l') (hl : l.length ≤ 2) :
    l ~r l' := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
  · rw [List.nil_perm.1 h]
  · rw [List.singleton_perm.1 h]
  · rcases List.pair_perm.1 h with rfl | rfl
    exacts [.refl _, ⟨1, rfl⟩]
  · simp at hl

/-- Lists that correspond to one list, up to a turn, are one list after a turn. -/
theorem isRotated_of_forall₂ {α β : Type*} {r r' : α → β → Prop} {m m' : List α} {l l' : List β}
    (h : List.Forall₂ r m l) (h' : List.Forall₂ r' m' l') (hm : m ~r m')
    (hl : ∀ a ∈ m, ∀ x ∈ l, ∀ y ∈ l', r a x → r' a y → x = y) : l ~r l' := by
  obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.1 hm
  refine ⟨n, ?_⟩
  have hr : List.Forall₂ r (m.rotate n) (l.rotate n) := by
    rw [List.rotate_eq_drop_append_take hn, List.rotate_eq_drop_append_take (h.length_eq ▸ hn)]
    exact List.rel_append (List.forall₂_drop n h) (List.forall₂_take n h)
  replace hl : ∀ a ∈ m.rotate n, ∀ x ∈ l.rotate n, ∀ y ∈ l', r a x → r' a y → x = y :=
    fun a ha x hx => hl a (List.mem_rotate.1 ha) x (List.mem_rotate.1 hx)
  generalize l.rotate n = l at hl hr
  generalize m.rotate n = m at h' hr hl
  clear h hm hn
  induction hr generalizing l' with
  | nil => cases h'; rfl
  | cons hx _ ih =>
    cases h' with
    | cons hy h' =>
      rw [hl _ (by simp) _ (by simp) _ (by simp) hx hy, ih h' fun a ha x hx y hy =>
        hl a (.tail _ ha) x (.tail _ hx) y (.tail _ hy)]

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {K R S : StratifiedComplex (HigherLabel P E) 1} {g g' : ℕ → ℕ → ℝ} {h : R.Space ≃ₜ S.Space}
  {h' : K.Space ≃ₜ S.Space}

open Classical in
/-- The neighbours along edges of `S` have one order in both subdivisions. -/
theorem exists_isStar_of_areAligned (A : AreAligned K R S g' g) (H : IsLinearChart R S g h)
    (H' : IsLinearChart K S g' h') (hg : ∀ v ∈ S.vertices, v ∈ R.vertices ∧ g v = Pi.single v 1)
    (hg' : ∀ v ∈ S.vertices, v ∈ K.vertices ∧ g' v = Pi.single v 1)
    (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    (hR : IsDefectSphere (higherData P E).adjacency (i := 0) R)
    (hK : IsDefectSphere (higherData P E).adjacency (i := 0) K) {v : ℕ} (hv : v ∈ K.vertices) :
    ∃ l l', IsStar K v l ∧ IsStar R v l' ∧
      l.filter (fun u => {v, u} ∈ cutEdges R S g) =
        l'.filter fun u => {v, u} ∈ cutEdges R S g := by
  obtain ⟨l, hl⟩ := exists_isStar hK hv
  obtain ⟨l', hl'⟩ := exists_isStar hR ((A.mem_iff v).1 hv).1
  suffices h : (l'.filter fun u => {v, u} ∈ cutEdges R S g) ~r
      l.filter fun u => {v, u} ∈ cutEdges R S g by
    obtain ⟨l'', h₁, h₂⟩ := exists_isRotated_filter h
    exact ⟨l, l'', hl, hl'.of_isRotated h₁, h₂.symm⟩
  by_cases hvS : v ∈ S.vertices
  · obtain ⟨m, hm⟩ := exists_isStar hS hvS
    obtain ⟨m₁, h₁, h₁'⟩ := IsStar.exists_forall₂ (D := higherData P E) H hR hS hvS (hg v hvS).1
      (hg v hvS).2 hm hl'
    obtain ⟨m₂, h₂, h₂'⟩ := IsStar.exists_forall₂ (D := higherData P E) H' hK hS hvS (hg' v hvS).1
      (hg' v hvS).2 hm hl
    have hR' {u : ℕ} (hu : u ∈ l') : {v, u} ∈ cutEdges R S g ↔ ∃ a, a ≠ v ∧ g u v + g u a = 1 :=
      H.pair_mem_cutEdges_iff_exists (hg v hvS).2 ((hl'.2.1 u).1 hu).1.symm ((hl'.2.1 u).1 hu).2
    have hK' {u : ℕ} (hu : u ∈ l) : {v, u} ∈ cutEdges R S g ↔
        ∃ a, a ≠ v ∧ g' u v + g' u a = 1 := by
      rw [← A.cutEdges_eq H H']
      exact H'.pair_mem_cutEdges_iff_exists (hg' v hvS).2 ((hl.2.1 u).1 hu).1.symm
        ((hl.2.1 u).1 hu).2
    rw [List.filter_congr fun u hu => decide_eq_decide.2 (hR' hu).symm] at h₁'
    rw [List.filter_congr fun u hu => decide_eq_decide.2 (hK' hu).symm] at h₂'
    refine isRotated_of_forall₂ h₁' h₂' (h₁.symm.trans h₂) fun a ha x hx y hy hax hay => ?_
    obtain ⟨hav, hf⟩ := (hm.2.1 a).1 (h₁.mem_iff.2 ha)
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    have hay := (A.mem_edge_iff H H' hav.symm
      (mem_vertices_of_mem ((hl.2.1 y).1 hy.1).2 (by simp))).1 hay
    have h0 {x : ℕ} (hx : {v, x} ∈ cutEdges R S g) (hxv : x ≠ v) (hax : g x v + g x a = 1) :
        g v a < g x a := by
      have hp := H.mem_points (mem_vertices_of_mem hx.1 (mem_insert_of_mem (mem_singleton_self x)))
      rw [(hg v hvS).2, Pi.single_eq_of_ne hav]
      refine (hp.1 a).lt_of_ne' fun h0 => hxv (H.injOn ?_ (hg v hvS).1
        ((eq_single_of_apply_eq_one hp ?_).trans (hg v hvS).2.symm))
      · exact mem_vertices_of_mem hx.1 (by simp)
      · rw [← hax, h0, add_zero]
    exact H.eq_of_pair_mem_faces hav.symm hf hx.2.1 hy.2.1 (by simp [(hg v hvS).2, hav]) hax hay
      (h0 hx.2 ((hl'.2.1 x).1 hx.1).1 hax) (h0 hy.2 ((hl.2.1 y).1 hy.1).1 hay)
  · have hR₁ := (A.mem_iff v).1 hv
    have hp := H.mem_points hR₁.1
    have hc : (S.support (g v)).card ≠ 1 := fun hc => hvS (by
      obtain ⟨a, ha⟩ := card_eq_one.1 hc
      have haS : a ∈ S.vertices := (ha ▸ hp.2.2.1 : {a} ∈ S.faces)
      rwa [H.injOn hR₁.1 (hg a haS).1 ((eq_single_of_support_eq hp ha).trans (hg a haS).2.symm)])
    obtain ⟨a, b, hab, he⟩ := card_eq_two.1 (le_antisymm hR₁.2 (Nat.lt_of_le_of_ne
      (card_pos.2 (nonempty_of_mem_faces hp.2.2.1)) hc.symm))
    have hf : {a, b} ∈ S.faces := he ▸ hp.2.2.1
    have hv' := (add_eq_one_iff hp hab).2 he.le
    have key {u : ℕ} (hu : {v, u} ∈ cutEdges R S g) : v ≠ u ∧ g u a + g u b = 1 := by
      have hvu : v ≠ u := fun e => by simpa [e] using hu.2.1
      obtain ⟨-, a', b', hab', hf', h₁, h₂⟩ := (H.pair_mem_cutEdges_iff hvu).1 hu
      have hu' := H.mem_points (mem_vertices_of_mem hu.1 (mem_insert_of_mem (mem_singleton_self u)))
      have e : ({a, b} : Finset ℕ) = {a', b'} := eq_of_subset_of_card_le
        (he ▸ (add_eq_one_iff hp hab').1 h₁) (by rw [card_pair hab, card_pair hab'])
      exact ⟨hvu, (add_eq_one_iff hu' hab).2
        (e ▸ (add_eq_one_iff hu' hab').1 h₂)⟩
    have hmem {u : ℕ} : {v, u} ∈ cutEdges R S g → {v, u} ∈ K.faces := fun h =>
      ((A.cutEdges_eq H H').symm ▸ h : {v, u} ∈ cutEdges K S g').1
    refine isRotated_of_perm ((List.perm_ext_iff_of_nodup (hl'.1.filter _) (hl.1.filter _)).2
      fun u => ?_) ?_
    · simp only [List.mem_filter, decide_eq_true_eq, hl'.2.1, hl.2.1]
      exact and_congr_left fun h => and_congr_right fun _ => iff_of_true h.1 (hmem h)
    · rw [← List.length_map fun u => decide (g v b < g u b)]
      refine (List.Nodup.map_on (fun x hx y hy h => ?_) (hl'.1.filter _)).length_le_card
      simp only [List.mem_filter, decide_eq_true_eq, decide_eq_decide] at hx hy h
      obtain ⟨hvx, hx'⟩ := key hx.2
      obtain ⟨hvy, hy'⟩ := key hy.2
      by_cases hvx' : g v b < g x b
      · exact H.eq_of_pair_mem_faces hab hf hx.2.1 hy.2.1 hv' hx' hy' hvx' (h.1 hvx')
      · have hne {x : ℕ} (hvx : v ≠ x) (hx : {v, x} ∈ cutEdges R S g) (hx' : g x a + g x b = 1)
            (h : ¬g v b < g x b) : g v a < g x a := by
          have := (not_lt.1 h).lt_of_ne fun e => hvx (H.eq_of_apply_eq hab
            (mem_vertices_of_mem hx.1 (by simp)) hR₁.1 hx' hv' e).symm
          linarith
        exact H.eq_of_pair_mem_faces hab.symm (pair_comm a b ▸ hf) hx.2.1 hy.2.1
          ((add_comm _ _).trans hv') ((add_comm _ _).trans hx') ((add_comm _ _).trans hy')
          (hne hvx hx.2 hx' hvx') (hne hvy hy.2 hy' (mt h.2 hvx'))

open Classical in
/-- Two subdivisions that cut the edges of a sphere at the same vertices have the parts of these
edges in common. -/
theorem haveCommonGraph (A : AreAligned K R S g' g) (H : IsLinearChart R S g h)
    (H' : IsLinearChart K S g' h') (hg : ∀ v ∈ S.vertices, v ∈ R.vertices ∧ g v = Pi.single v 1)
    (hg' : ∀ v ∈ S.vertices, v ∈ K.vertices ∧ g' v = Pi.single v 1)
    (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    (hR : IsDefectSphere (higherData P E).adjacency (i := 0) R)
    (hK : IsDefectSphere (higherData P E).adjacency (i := 0) K) :
    HaveCommonGraph K R (cutEdges R S g) where
  subset v hv := ((A.mem_iff v).1 hv).1
  label_vertex v hv := A.label_orient_singleton H H' hv
  label_edge v u _ he := ⟨((A.cutEdges_eq H H').symm ▸ he : {v, u} ∈ cutEdges K S g').1,
    A.label_orient_eq H H' he⟩
  mem_of_isWallEdge v u hw := by
    rcases hw with ⟨hvu, w, hw⟩ | ⟨hvu, w, hw⟩
    · rw [← A.cutEdges_eq H H']
      have hf : {v, u} ∈ K.faces := mem_faces.2 (by rw [hw]; rfl)
      have h₁ := S.card_le (H'.label_imageSimplex hw)
      have h₂ := H'.card_le_imageSimplex hf
      rw [card_pair hvu] at h₂
      exact ⟨hf, card_pair hvu, le_antisymm (Nat.le_of_succ_le_succ h₁) h₂⟩
    · have hf : {v, u} ∈ R.faces := mem_faces.2 (by rw [hw]; rfl)
      have h₁ := S.card_le (H.label_imageSimplex hw)
      have h₂ := H.card_le_imageSimplex hf
      rw [card_pair hvu] at h₂
      exact ⟨hf, card_pair hvu, le_antisymm (Nat.le_of_succ_le_succ h₁) h₂⟩
  mem_of_label v x hx := by
    refine (A.mem_iff v).2 ⟨mem_faces.2 (by rw [hx]; rfl), ?_⟩
    have h₁ := S.card_le (H.label_imageSimplex hx)
    rw [imageSimplex, singleton_biUnion] at h₁
    exact (Nat.le_of_succ_le_succ h₁).trans one_le_two
  connected s hs v hv hvs u hu := by
    have hpt {a b : ℕ} (ha : a ∈ S.vertices) (hab : a ≠ b) : g a a + g a b = 1 := by
      simp [(hg a ha).2, hab.symm]
    have key {v : ℕ} (hv : v ∈ K.vertices) : ∃ a ∈ S.vertices, v ∈ s ↔ a ∈ s := by
      obtain ⟨hv, hc⟩ := (A.mem_iff v).1 hv
      have hp := H.mem_points hv
      obtain ⟨a, ha⟩ := nonempty_of_mem_faces hp.2.2.1
      have ha' := mem_vertices_of_mem hp.2.2.1 ha
      refine ⟨a, ha', ?_⟩
      obtain hc | hc := hc.eq_or_lt
      · obtain ⟨b, hb⟩ := card_eq_one.1 ((card_erase_of_mem ha).trans (congrArg (· - 1) hc))
        have hab : a ≠ b := (ne_of_mem_erase (by rw [hb]; exact mem_singleton_self b)).symm
        have he : S.support (g v) = {a, b} := by rw [← insert_erase ha, hb]
        have hf : {a, b} ∈ S.faces := he ▸ hp.2.2.1
        have hv' := (add_eq_one_iff hp hab).2 he.le
        exact ⟨H.mem_of_cutEdges hab hf hs hv (hg a ha').1 hv' (hpt ha' hab),
          H.mem_of_cutEdges hab hf hs (hg a ha').1 hv (hpt ha' hab) hv'⟩
      · obtain ⟨b, hb⟩ := card_eq_one.1 (le_antisymm (Nat.le_of_lt_succ hc) (card_pos.2 ⟨a, ha⟩))
        obtain rfl : a = b := by simpa [hb] using ha
        rw [H.injOn hv (hg a ha').1 ((eq_single_of_support_eq hp hb).trans (hg a ha').2.symm)]
    obtain ⟨a, ha, h₁⟩ := key hv
    obtain ⟨b, hb, h₂⟩ := key hu
    refine h₂.2 (mem_of_adjacent (preconnectedSpace hS) ha (h₁.1 hvs) (fun a b hf ha => ?_) hb)
    rcases eq_or_ne a b with rfl | hab
    · exact ha
    have ha' := mem_vertices_of_mem hf (mem_insert_self a _)
    have hb' := mem_vertices_of_mem hf (mem_insert_of_mem (mem_singleton_self b))
    exact H.mem_of_cutEdges hab hf hs (hg a ha').1 (hg b hb').1 (hpt ha' hab)
      ((add_comm _ _).trans (hpt hb' hab.symm)) ha
  exists_isStar v hv := exists_isStar_of_areAligned A H H' hg hg' hS hR hK hv

end FurtherNotions.RTDefect

end
