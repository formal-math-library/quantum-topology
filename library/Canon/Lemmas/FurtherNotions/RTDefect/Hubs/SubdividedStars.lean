/-
The edges around a vertex in a subdivision.
-/
import Canon.Lemmas.DefectTQFT.Bord.SubdividedEdges
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.SphereNet

/-!
# The edges around a vertex in a subdivision

## Main results

* `FurtherNotions.RTDefect.IsStar.exists_forall₂`: in a linear subdivision of a sphere the first parts
  of the edges at an old vertex have the old order.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect

universe u

namespace FurtherNotions.RTDefect

/-- The sign of an order of three vertices. -/
theorem shuffleSign_triple {a b c : ℕ} (h : a ≠ b) :
    shuffleSign {a} {b} * shuffleSign {a, b} {c} = (-1) ^ inversions [a, b, c] := by
  have h₁ : shuffleSign {a} {b} = (-1) ^ (if b < a then 1 else 0) := by
    rw [shuffleSign]
    congr 1
    split_ifs with h <;> simp [filter_singleton, h]
  have h₂ : shuffleSign {a, b} {c} =
      (-1) ^ ((if c < a then 1 else 0) + if c < b then 1 else 0) := by
    rw [shuffleSign]
    congr 1
    have : ({a, b} : Finset ℕ) ×ˢ {c} = {(a, c), (b, c)} := by ext ⟨x, y⟩; simp
    rw [this, filter_insert, filter_singleton]
    split_ifs <;> simp [h]
  rw [h₁, h₂, ← pow_add]
  congr 1
  simp only [inversions, List.countP_cons, List.countP_nil, decide_eq_true_eq]
  ring

variable {L : Fin 4 → Type u} {R P : StratifiedComplex L 1} {g : ℕ → ℕ → ℝ}
  {h : R.Space ≃ₜ P.Space}

/-- A linear chart keeps the order around a vertex. -/
theorem det_pos_of_isTri (H : IsLinearChart R P g h) {v a b u w : ℕ} (hg : g v = Pi.single v 1)
    (h₁ : IsTri P 1 v a b) (h₂ : IsTri R 1 v u w) (hu : ∀ l ∉ ({v, a, b} : Finset ℕ), g u l = 0)
    (hw : ∀ l ∉ ({v, a, b} : Finset ℕ), g w l = 0) : 0 < g u a * g w b - g u b * g w a := by
  obtain ⟨n₁, f₁, s₁⟩ := h₁
  obtain ⟨n₂, f₂, s₂⟩ := h₂
  have c₁ : ({v, a, b} : Finset ℕ).card = 3 := by simpa using List.toFinset_card_of_nodup n₁
  have c₂ : ({v, u, w} : Finset ℕ).card = 3 := by simpa using List.toFinset_card_of_nodup n₂
  have htop {S : StratifiedComplex L 1} {s : Finset ℕ} (hs : s ∈ S.faces) (hc : s.card = 3) :
      S.IsTop s := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hs)
    have := S.card_le hx
    exact ⟨x, hx, by omega⟩
  have hz (j : Fin 3) (l : ℕ) (hl : l ∉ ({v, a, b} : Finset ℕ)) :
      g (({v, u, w} : Finset ℕ).orderEmbOfFin c₂ j) l = 0 := by
    have := orderEmbOfFin_mem ({v, u, w} : Finset ℕ) c₂ j
    simp only [mem_insert, mem_singleton] at this
    rcases this with e | e | e <;> rw [e]
    · rw [hg, Pi.single_eq_of_ne (by rintro rfl; simp at hl)]
    · exact hu l hl
    · exact hw l hl
  have h₀ := frameDet_ne_zero c₁ hz (H.linearIndependent f₂ c₂)
  have key := H.orient_pos _ _ 3 c₂ c₁ (htop f₂ c₂) (htop f₁ c₁) hz h₀
  have hr := det_listing c₂ n₂ (by simp) fun i j => g j ([v, a, b].getD i 0)
  have hc := det_listing c₁ n₁ (by simp) fun i j => g (({v, u, w} : Finset ℕ).orderEmbOfFin c₂ i) j
  rw [← Matrix.det_transpose] at hc
  have hm : (Matrix.of fun i j : Fin 3 => g ([v, u, w].getD j 0) ([v, a, b].getD i 0)).det =
      g u a * g w b - g u b * g w a := by
    have hva : a ≠ v := fun e => by simp [e] at n₁
    have hvb : b ≠ v := fun e => by simp [e] at n₁
    rw [Matrix.det_fin_three]
    simp [hg, hva, hvb]
    ring
  rw [mul_assoc, shuffleSign_triple (by rintro rfl; simp at n₁), mul_eq_one_iff_eq_inv,
    Int.units_inv_eq_self] at s₁
  rw [mul_assoc, shuffleSign_triple (by rintro rfl; simp at n₂), mul_eq_one_iff_eq_inv,
    Int.units_inv_eq_self] at s₂
  rw [← hm, hr, ← s₂]
  refine key.trans_eq ((mul_assoc _ _ _).trans (congrArg _ ?_))
  rw [s₁]
  exact hc.symm

section Star

variable (H : IsLinearChart R P g h) {v : ℕ} (hg : g v = Pi.single v 1)
  (C : CyclicOrder (P.link v))
include H hg

/-- From one neighbour of a vertex to the next. -/
theorem pos_of_isTri {i u w : ℕ} (h₂ : IsTri R 1 v u w)
    (hu : ∀ l ∉ ({v, C.vertex i, C.vertex (i + 1)} : Finset ℕ), g u l = 0)
    (hu₀ : 0 < g u (C.vertex i)) :
    (∀ l ∉ ({v, C.vertex i, C.vertex (i + 1)} : Finset ℕ), g w l = 0) ∧
      0 < g u (C.vertex i) * g w (C.vertex (i + 1)) -
        g u (C.vertex (i + 1)) * g w (C.vertex i) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 h₂.2.1)
  have hT := H.label_imageSimplex hx
  set T := imageSimplex P g {v, u, w}
  have hTf : T ∈ P.faces := mem_faces.2 (by rw [hT]; rfl)
  have hc : T.card = 3 := by
    have h₁ : _ ≤ T.card := H.card_le_imageSimplex h₂.2.1
    have h₃ : ({v, u, w} : Finset ℕ).card = 3 := by simpa using List.toFinset_card_of_nodup h₂.1
    have := P.card_le hT
    omega
  have hz {y l : ℕ} (hy : y ∈ ({v, u, w} : Finset ℕ)) (hl : l ∉ T) : g y l = 0 :=
    H.apply_eq_zero h₂.2.1 hy hl
  have hv : v ∈ T := by
    by_contra hv
    simpa [hg] using hz (y := v) (by simp) hv
  have hi : C.vertex i ∈ T := by
    by_contra hi
    exact hu₀.ne' (hz (y := u) (by simp) hi)
  obtain ⟨j, hj⟩ := exists_triangle C (mem_facesOf.2 ⟨hTf, hc⟩) hv
  have hdet := det_pos_of_isTri H hg (isTri_vertex C j) h₂ (fun l hl => hz (by simp) (hj ▸ hl))
    fun l hl => hz (by simp) (hj ▸ hl)
  have hi' : C.vertex i = C.vertex j ∨ C.vertex i = C.vertex (j + 1) := by
    rw [hj] at hi
    simpa [(ne_vertex C i).symm] using hi
  rcases hi' with hi' | hi'
  · have hi'' : C.vertex (i + 1) = C.vertex (j + 1) :=
      C.vertex_eq_iff.2 (Nat.ModEq.add_right 1 (C.vertex_eq_iff.1 hi'))
    rw [hi', hi'']
    exact ⟨fun l hl => hz (by simp) (hj ▸ hl), hdet⟩
  · exfalso
    have hw := (H.mem_points (mem_vertices_of_mem h₂.2.1 (by simp : w ∈ _))).1 (C.vertex j)
    rw [← hi'] at hdet
    have hu₁ : C.vertex j ∈ ({v, C.vertex i, C.vertex (i + 1)} : Finset ℕ) := by
      by_contra hl
      rw [hu _ hl] at hdet
      nlinarith
    have hi'' : C.vertex (i + 1) = C.vertex (j + 1 + 1) :=
      C.vertex_eq_iff.2 (Nat.ModEq.add_right 1 (C.vertex_eq_iff.1 hi'))
    rw [hi', hi'', mem_insert, mem_insert, mem_singleton] at hu₁
    rcases hu₁ with e | e | e
    · exact ne_vertex C j e.symm
    · exact C.vertex_ne_succ j e
    · have h₃ := (Nat.modEq_iff_dvd' (by omega)).1 (C.vertex_eq_iff.1 e)
      have h₄ := Nat.le_of_dvd (by omega) h₃
      have := C.three_le
      omega

omit hg in
/-- The coordinates of a place in a triangle. -/
theorem sum_place {i u : ℕ} (hu : u ∈ R.vertices)
    (h₀ : ∀ l ∉ ({v, C.vertex i, C.vertex (i + 1)} : Finset ℕ), g u l = 0) :
    g u v + (g u (C.vertex i) + g u (C.vertex (i + 1))) = 1 := by
  have hf := (mem_facesOf.1 (triangle_mem_facesOf C i)).1
  rw [← (H.mem_points hu).2.2.2, ← sum_subset (subset_vertexFinset hf) fun l _ => h₀ l,
    sum_insert (by simpa using ⟨ne_vertex C i, ne_vertex C (i + 1)⟩),
    sum_pair (C.vertex_ne_succ i)]

variable (C' : CyclicOrder (R.link v))

/-- One of the neighbours is on an edge at the vertex. -/
theorem exists_edge : ∃ k i, (∀ l ∉ ({C.vertex i, v} : Finset ℕ), g (C'.vertex k) l = 0) ∧
    0 < g (C'.vertex k) (C.vertex i) := by
  by_contra! hk
  have hp (k : ℕ) := (H.mem_points (mem_vertices_of_mem
    (mem_facesOf.1 (triangle_mem_facesOf C' k)).1 (by simp : C'.vertex k ∈ _))).1
  -- the first neighbour
  obtain ⟨j, h₀, h₁⟩ : ∃ j, (∀ l ∉ ({v, C.vertex j, C.vertex (j + 1)} : Finset ℕ),
      g (C'.vertex 0) l = 0) ∧ 0 < g (C'.vertex 0) (C.vertex j) := by
    have hf := (mem_faces_link.1 (C'.vertex_mem 0)).2.2
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hf)
    have hT := H.label_imageSimplex hx
    have hc := H.card_le_imageSimplex hf
    have hv : v ∈ imageSimplex P g (insert v {C'.vertex 0}) := by
      by_contra hv
      simpa [hg] using H.apply_eq_zero hf (mem_insert_self v _) hv
    rw [card_pair (ne_vertex C' 0), ← card_erase_add_one hv] at hc
    have hl : (imageSimplex P g (insert v {C'.vertex 0})).erase v ∈ (P.link v).faces :=
      mem_faces_link.2 ⟨notMem_erase _ _, card_pos.1 (by omega), by
        rw [insert_erase hv]
        exact mem_faces.2 (by rw [hT]; rfl)⟩
    obtain ⟨j, -, h⟩ := (C.isSome_label _).1 (mem_faces.1 hl)
    refine ⟨j, fun l hl => H.apply_eq_zero hf (mem_insert_of_mem (mem_singleton_self _))
      fun h' => ?_, (hp 0 _).lt_of_ne' ?_⟩
    · by_cases hlv : l = v
      · simp [hlv] at hl
      · have := mem_erase.2 ⟨hlv, h'⟩
        rcases h with h | h <;> rw [h] at this <;> simp at this hl <;> tauto
    · have : C.vertex j ∈ (imageSimplex P g (insert v {C'.vertex 0})).erase v := by
        rcases h with h | h <;> simp [h]
      obtain ⟨x, hx, hl⟩ := mem_biUnion.1 (mem_of_mem_erase this)
      rcases mem_insert.1 hx with rfl | hx
      · rw [hg] at hl
        exact absurd (Pi.single_eq_of_ne (ne_vertex C j).symm _) (mem_support.1 hl).2
      · exact mem_singleton.1 hx ▸ (mem_support.1 hl).2
  have key (n : ℕ) : (∀ l ∉ ({v, C.vertex j, C.vertex (j + 1)} : Finset ℕ),
      g (C'.vertex n) l = 0) ∧ 0 < g (C'.vertex n) (C.vertex j) := by
    induction n with
    | zero => exact ⟨h₀, h₁⟩
    | succ n ih =>
      have h := pos_of_isTri H hg C (isTri_vertex C' n) ih.1 ih.2
      refine ⟨h.1, (hp _ _).lt_of_ne' fun e => (hk (n + 1) (j + 1) fun l hl => ?_).not_gt ?_⟩
      · by_cases hlj : l = C.vertex j
        · rw [hlj, e]
        · exact h.1 l (by simp at hl ⊢; tauto)
      · rw [e] at h
        have := hp n (C.vertex j)
        nlinarith [h.2]
  have hs : StrictMono fun n =>
      g (C'.vertex n) (C.vertex (j + 1)) / g (C'.vertex n) (C.vertex j) := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    rw [div_lt_div_iff₀ (key n).2 (key (n + 1)).2]
    have := (pos_of_isTri H hg C (isTri_vertex C' n) (key n).1 (key n).2).2
    linarith
  have := hs C'.size_pos
  have hp := C'.periodic 0
  rw [zero_add] at hp
  simp [hp] at this

omit hg in
/-- Whether a place is on an edge at the vertex. -/
theorem exists_edge_iff {i u : ℕ} (hu : u ∈ R.vertices)
    (h₀ : ∀ l ∉ ({v, C.vertex i, C.vertex (i + 1)} : Finset ℕ), g u l = 0)
    (h₁ : 0 < g u (C.vertex (i + 1))) :
    (∃ a, a ≠ v ∧ g u v + g u a = 1) ↔ g u (C.vertex i) = 0 := by
  have hs := sum_place H C hu h₀
  refine ⟨fun ⟨a, ha, h⟩ => ?_, fun h => ⟨_, (ne_vertex C (i + 1)).symm, ?_⟩⟩
  swap
  · rwa [h, zero_add] at hs
  have hi := (H.mem_points hu).1 (C.vertex i)
  by_cases ha' : a ∈ ({v, C.vertex i, C.vertex (i + 1)} : Finset ℕ)
  · simp only [mem_insert, mem_singleton, ha, false_or] at ha'
    rcases ha' with rfl | rfl <;> linarith
  · rw [h₀ a ha'] at h
    linarith

open Classical in
/-- The neighbours on edges follow each other like the edges. -/
theorem exists_forall₂_range {k i : ℕ}
    (h₀ : ∀ l ∉ ({v, C.vertex i, C.vertex (i + 1)} : Finset ℕ), g (C'.vertex k) l = 0)
    (h₁ : 0 < g (C'.vertex k) (C.vertex i)) (n : ℕ) :
    ∃ r, ((∀ l ∉ ({v, C.vertex (i + r), C.vertex (i + r + 1)} : Finset ℕ),
        g (C'.vertex (k + n)) l = 0) ∧ 0 < g (C'.vertex (k + n)) (C.vertex (i + r))) ∧
      List.Forall₂ (fun a u => g u v + g u a = 1 ∧ 0 < g u a)
        ((List.range r).map fun j => C.vertex (i + 1 + j))
        (((List.range n).map fun m => C'.vertex (k + 1 + m)).filter
          fun u => ∃ a, a ≠ v ∧ g u v + g u a = 1) := by
  induction n with
  | zero => exact ⟨0, ⟨h₀, h₁⟩, .nil⟩
  | succ n ih =>
    obtain ⟨r, ⟨h₂, h₃⟩, h⟩ := ih
    have hm : C'.vertex (k + n + 1) ∈ R.vertices :=
      mem_vertices_of_mem (mem_facesOf.1 (triangle_mem_facesOf C' (k + n))).1 (by simp)
    have hp := (H.mem_points hm).1
    have hp' := (H.mem_points (mem_vertices_of_mem
      (mem_facesOf.1 (triangle_mem_facesOf C' (k + n))).1 (by simp : C'.vertex (k + n) ∈ _))).1
    obtain ⟨h₄, h₅⟩ := pos_of_isTri H hg C (isTri_vertex C' (k + n)) h₂ h₃
    have h₆ : 0 < g (C'.vertex (k + n + 1)) (C.vertex (i + r + 1)) := by
      refine (hp _).lt_of_ne' fun e => ?_
      rw [e] at h₅
      nlinarith [hp (C.vertex (i + r)), hp' (C.vertex (i + r + 1))]
    have hE := exists_edge_iff H C hm h₄ h₆
    rw [List.range_succ, List.map_append, List.filter_append, List.map_singleton, add_right_comm k]
    by_cases e : g (C'.vertex (k + n + 1)) (C.vertex (i + r)) = 0
    · refine ⟨r + 1, ⟨fun l hl => ?_, h₆⟩, ?_⟩
      · by_cases hlj : l = C.vertex (i + r)
        · rw [hlj]
          exact e
        · refine h₄ l ?_
          simp [← add_assoc] at hl ⊢
          tauto
      · rw [List.range_succ, List.map_append]
        refine List.rel_append h ?_
        rw [List.filter_cons_of_pos (by simpa using hE.2 e), List.map_singleton, add_right_comm i]
        have := sum_place H C hm h₄
        rw [e, zero_add] at this
        exact .cons ⟨this, h₆⟩ .nil
    · refine ⟨r, ⟨h₄, (hp _).lt_of_ne' e⟩, ?_⟩
      rw [List.filter_cons_of_neg (by simpa using fun h => e (hE.1 h)), List.filter_nil,
        List.append_nil]
      exact h

end Star

/-- A list beside a part of a rotated one. -/
theorem exists_forall₂_of_isRotated {α β : Type*} {Q : α → β → Prop} {p : β → Bool} {l : List α}
    {m m' : List β} (h : l.Forall₂ Q (m.filter p)) (hr : m ~r m') :
    ∃ l', l ~r l' ∧ l'.Forall₂ Q (m'.filter p) := by
  obtain ⟨n, rfl⟩ := hr
  rw [← List.take_append_drop (n % m.length) m, List.filter_append] at h
  rw [List.rotate_eq_drop_append_take_mod, List.filter_append]
  refine ⟨_, ?_, List.rel_append (List.forall₂_drop_append _ _ _ h)
    (List.forall₂_take_append _ _ _ h)⟩
  exact .trans (by rw [List.take_append_drop]) List.isRotated_append

open Classical in
/-- In a linear subdivision `R` of a sphere `S` the first parts of the edges at an old vertex have
the old order. -/
theorem IsStar.exists_forall₂ {D : DefectTQFT.DefectData.{u} 3} {R S : StratifiedComplex D.Label 1}
    {g : ℕ → ℕ → ℝ} {h : R.Space ≃ₜ S.Space} (H : IsLinearChart R S g h)
    (hR : IsDefectSphere D.adjacency (i := 0) R) (hS : IsDefectSphere D.adjacency (i := 0) S)
    {v : ℕ} (hv : v ∈ S.vertices) (hv' : v ∈ R.vertices) (hg : g v = Pi.single v 1) {l l' : List ℕ}
    (hl : IsStar S v l) (hl' : IsStar R v l') :
    ∃ m, l ~r m ∧ List.Forall₂ (fun a u => g u v + g u a = 1) m
      (l'.filter fun u => ∃ a, a ≠ v ∧ g u v + g u a = 1) := by
  obtain ⟨C⟩ := nonempty_cyclicOrder hS hv
  obtain ⟨C'⟩ := nonempty_cyclicOrder hR hv'
  obtain ⟨k, i, h₀, h₁⟩ := exists_edge H hg C C'
  obtain ⟨r, ⟨h₂, h₃⟩, h⟩ := exists_forall₂_range H hg C C' (k := k) (i := i)
    (fun l hl => h₀ l (by simp at hl ⊢; tauto)) h₁ C'.size
  rw [C'.periodic] at h₂ h₃
  have hN := (hl'.isRotated_vertex C' (k + 1))
  suffices hr : r = C.size by
    subst hr
    obtain ⟨m, hm, hm'⟩ := exists_forall₂_of_isRotated (h.imp fun _ _ h => h.1) hN.symm
    exact ⟨m, (hl.isRotated_vertex C (i + 1)).trans hm, hm'⟩
  have hm {u : ℕ} (hu : u ∈ l') : {v, u} ∈ R.faces := ((hl'.2.1 u).1 hu).2
  have hk : C'.vertex k ∈ l' :=
    (hl'.2.1 _).2 ⟨(ne_vertex C' k).symm, (mem_faces_link.1 (C'.vertex_mem k)).2.2⟩
  have h₄ : C.size ∣ r := by
    have h : C.vertex (i + r) ∈ ({C.vertex i, v} : Finset ℕ) := by_contra fun h => h₃.ne' (h₀ _ h)
    rw [mem_insert, mem_singleton] at h
    have := (Nat.modEq_iff_dvd' (Nat.le_add_right i r)).1
      (C.vertex_eq_iff.1 (h.resolve_right (ne_vertex C _).symm)).symm
    rwa [Nat.add_sub_cancel_left] at this
  have h₅ : 0 < r := by
    have := h.length_eq
    rw [List.length_map, List.length_range] at this
    rw [this]
    refine List.length_pos_of_mem (a := C'.vertex k) (List.mem_filter.2 ⟨hN.mem_iff.1 hk, ?_⟩)
    have hs := sum_place H C (mem_vertices_of_mem (hm hk) (by simp))
      (i := i) fun l hl => h₀ l (by simp at hl ⊢; tauto)
    rw [h₀ (C.vertex (i + 1)) (by simp [(C.vertex_ne_succ i).symm, (ne_vertex C (i + 1)).symm]),
      add_zero] at hs
    exact decide_eq_true ⟨_, (ne_vertex C i).symm, hs⟩
  have h₆ : r ≤ C.size := by
    by_contra! hr
    have hn := (hN.nodup_iff.1 hl'.1).filter fun u => decide (∃ a, a ≠ v ∧ g u v + g u a = 1)
    have hl := h.length_eq
    rw [List.length_map, List.length_range] at hl
    have h₇ := h.get (i := 0) (by simpa using h₅) (hl ▸ h₅)
    have h₈ := h.get (i := C.size) (by simpa using hr) (hl ▸ hr)
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, C.periodic _,
      add_zero] at h₇ h₈
    have hf {m : ℕ} (hm' : m < r) := hm (hN.mem_iff.2 (List.mem_of_mem_filter
      (List.getElem_mem (hl ▸ hm'))))
    refine C.size_pos.ne (hn.getElem_inj_iff.1 (H.eq_of_pair_mem_faces (ne_vertex C (i + 1))
      (mem_faces_link.1 (C.vertex_mem (i + 1))).2.2 (hf h₅) (hf hr) ?_ h₇.1 h₈.1 ?_ ?_)) <;>
      simp [hg, (ne_vertex C (i + 1)).symm, h₇.2, h₈.2]
  exact h₆.antisymm (Nat.le_of_dvd h₅ h₄)

end FurtherNotions.RTDefect
