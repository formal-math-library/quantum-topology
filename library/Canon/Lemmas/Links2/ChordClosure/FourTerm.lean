import Canon.Lemmas.Links2.ChordClosure.Word
import Canon.Lemmas.StrandChord.Closures
import Canon.Lemmas.StrandChord.TurnLine

/-!
# Joining strands into circles respects the four-term relations

The diagram on circles got by joining strands, with the sign `-1` for each end of a chord on a
strand run through downwards, is a linear function of the class of the diagram on the strands.
-/

namespace Published2.ChordClosure

open StrandChord ChordDiagram

variable {ι : Type*} [DecidableEq ι] {k : ℕ} (R : Type*) [CommRing R]
  {walk : Fin k → List (ι × Bool)} (hw : ∀ s, ∑ c, ((walk c).map Prod.fst).count s = 1)

/-- An end point has the letter of the set of the chords that end at it. -/
theorem findIdx_eq_chordsAt {D : Diagram ι} (L : List (ι × ℕ)) {x : ι × ℕ}
    (hx : x ∈ Raw.points D.chords) :
    (L.findIdx fun y => x = y ∨ s(x, y) ∈ D.chords) =
      L.findIdx fun y => ∃ e ∈ chordsAt D.chords x, y ∈ e := by
  congr 1
  funext y
  refine decide_eq_decide.2 ⟨?_, ?_⟩
  · rintro (rfl | h)
    · obtain ⟨e, he, hxe⟩ := Raw.mem_points.1 hx
      exact ⟨e, Finset.mem_filter.2 ⟨he, hxe⟩, hxe⟩
    · exact ⟨_, Finset.mem_filter.2 ⟨h, Sym2.mem_mk_left x y⟩, Sym2.mem_mk_right x y⟩
  · rintro ⟨e, he, hy⟩
    obtain ⟨he, z, rfl⟩ := Finset.mem_filter.1 he
    rcases Sym2.mem_iff.1 hy with rfl | rfl
    · exact .inl rfl
    · exact .inr he

/-- The diagram on the circles, as the closure of the diagram whose upward strands are turned. -/
theorem of_word (D : Diagram ι) (comp : ι → Fin k) (up : ι → Bool)
    (hc : ∀ s i, s ∈ (walk i).map Prod.fst ↔ comp s = i) (hn : ∀ i, ((walk i).map Prod.fst).Nodup)
    (hu : ∀ i, ∀ x ∈ walk i, up x.1 = x.2) :
    Space.of R (OnCircles.mk _ (isCode_word hw D)) =
      (D.glue (fun s => (s, 0)) up).closuresClass R comp fun c => (walk c).map Prod.fst := by
  set L := (List.ofFn fun c => ends D (walk c)).flatten with hL
  rw [D.closuresClass_glue_turn R hc hn up (fun S => L.findIdx fun y => ∃ e ∈ S, y ∈ e) ?_,
    ← Space.ofWords_of_isCode]
  · congr 1
    funext i
    rw [word, ends, List.flatMap_map, List.map_flatMap, List.map_flatMap]
    refine List.flatMap_congr fun x hx => ?_
    have key : ∀ l : List ℕ, (∀ h ∈ l, h < D.count x.1) →
        (l.map (Prod.mk x.1)).map (fun x => L.findIdx fun y => x = y ∨ s(x, y) ∈ D.chords) =
          (l.map fun h => chordsAt D.chords (x.1, h)).map
            fun S => L.findIdx fun y => ∃ e ∈ S, y ∈ e := fun l hl => by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun h hh =>
        findIdx_eq_chordsAt L ((D.mem_points_iff x.1 h).2 (hl h hh))
    rw [hu i x hx, Diagram.strandLetters, ← List.map_reverse, List.reverse_reverse]
    split_ifs
    · exact key _ fun h hh => List.mem_range.1 hh
    · exact key _ fun h hh => List.mem_range.1 (List.mem_reverse.1 hh)
  · intro x hx y hy hxy
    rw [← findIdx_eq_chordsAt L hx, ← findIdx_eq_chordsAt L hy,
      findIdx_eq_iff ((mem_flatten_ends hw).2 hx)] at hxy
    rcases hxy with rfl | h
    · rfl
    · have key : ∀ {x y : ι × ℕ}, s(x, y) ∈ D.chords → chordsAt D.chords x = {s(x, y)} := fun h =>
        Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨h, Sym2.mem_mk_left _ _⟩,
          fun e he => D.isValid_chords.eq_of_mem (Finset.mem_filter.1 he).1 h
            (Finset.mem_filter.1 he).2 (Sym2.mem_mk_left _ _)⟩
      rw [key h, key (Sym2.eq_swap ▸ h), Sym2.eq_swap]

include hw in
/-- Every strand lies on one circle and is run through in one direction. -/
theorem exists_comp_up : ∃ (comp : ι → Fin k) (up : ι → Bool),
    (∀ s i, s ∈ (walk i).map Prod.fst ↔ comp s = i) ∧ (∀ i, ((walk i).map Prod.fst).Nodup) ∧
      ∀ i, ∀ x ∈ walk i, up x.1 = x.2 := by
  have hn : ((List.ofFn walk).flatten.map Prod.fst).Nodup :=
    List.nodup_iff_count_le_one.2 fun s => (count_walk hw s).le
  have hm : ∀ {i x}, x ∈ walk i → x ∈ (List.ofFn walk).flatten := fun {i x} hx =>
    List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, hx⟩
  have key : ∀ s, ∃ (c : Fin k) (up : Bool), (s, up) ∈ walk c := fun s => by
    have h : s ∈ (List.ofFn walk).flatten.map Prod.fst :=
      List.count_pos_iff.1 (by rw [count_walk hw]; exact one_pos)
    obtain ⟨⟨s, up⟩, hx, rfl⟩ := List.mem_map.1 h
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 hx
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hl
    exact ⟨c, up, hx⟩
  choose comp up h using key
  refine ⟨comp, up, fun s i => ⟨fun hs => ?_, ?_⟩, fun i => ?_, fun i x hx => ?_⟩
  · by_contra hne
    have h₁ : 0 < ((walk (comp s)).map Prod.fst).count s :=
      List.count_pos_iff.2 (List.mem_map.2 ⟨_, h s, rfl⟩)
    have h₂ := List.count_pos_iff.2 hs
    have h₃ := Finset.sum_le_sum_of_subset (f := fun c => ((walk c).map Prod.fst).count s)
      (Finset.subset_univ {comp s, i})
    rw [Finset.sum_pair hne, hw s] at h₃
    omega
  · rintro rfl
    exact List.mem_map.2 ⟨_, h s, rfl⟩
  · refine List.nodup_iff_count_le_one.2 fun s => (hw s).le.trans' ?_
    exact Finset.single_le_sum (f := fun c => ((walk c).map Prod.fst).count s)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  · exact congrArg Prod.snd (List.inj_on_of_nodup_map hn (hm (h x.1)) (hm hx) rfl)

/-- The diagram on the circles with its sign, by turning over the upward strands and closing up. -/
theorem closures_glue_of (D : Diagram ι) (comp : ι → Fin k) (up : ι → Bool)
    (hc : ∀ s i, s ∈ (walk i).map Prod.fst ↔ comp s = i) (hn : ∀ i, ((walk i).map Prod.fst).Nodup)
    (hu : ∀ i, ∀ x ∈ walk i, up x.1 = x.2) :
    ChordAlgebra.closures R comp (fun c => (walk c).map Prod.fst)
        (ChordAlgebra.glue R (fun s => (s, 0)) up (ChordAlgebra.of R ι D)) =
      (-1 : ℤ) ^ ((Raw.points D.chords).filter fun x => ∃ c, (x.1, false) ∈ walk c).card •
        Space.of R (OnCircles.mk _ (isCode_word hw D)) := by
  rw [ChordAlgebra.glue_of R fun _ _ h => (Prod.mk.inj h).1, map_zsmul,
    ChordAlgebra.closures_of R fun s => (hc s _).2 rfl, of_word R hw D comp up hc hn hu,
    ← D.glueSign_not]
  refine congrArg (fun s : Finset (ι × ℕ) => (-1 : ℤ) ^ s.card • _) <|
    Finset.filter_congr fun x _ => ?_
  rw [Bool.not_eq_true']
  refine ⟨fun h => ?_, fun ⟨c, hx⟩ => hu c _ hx⟩
  obtain ⟨y, hy, hyx⟩ := List.mem_map.1 ((hc x.1 _).2 rfl)
  have : (x.1, false) = y := Prod.ext hyx.symm (by rw [← hu _ _ hy, hyx, h])
  exact ⟨comp x.1, this ▸ hy⟩

/-- Joining strands into circles is well defined on the algebra of chord diagrams. -/
theorem exists_linearMap : ∃ T : ChordAlgebra R ι →ₗ[R] Space R k, ∀ D : Diagram ι,
    T (ChordAlgebra.of R ι D) =
      (-1 : ℤ) ^ ((Raw.points D.chords).filter fun x => ∃ c, (x.1, false) ∈ walk c).card •
        Space.of R (OnCircles.mk _ (isCode_word hw D)) := by
  obtain ⟨comp, up, hc, hn, hu⟩ := exists_comp_up hw
  exact ⟨ChordAlgebra.closures R comp (fun c => (walk c).map Prod.fst) ∘ₗ
    ChordAlgebra.glue R (fun s => (s, 0)) up, fun D => closures_glue_of R hw D comp up hc hn hu⟩

/-- The diagram on the circles has as many chords as the diagram on the strands. -/
theorem order_word (D : Diagram ι) : (OnCircles.mk _ (isCode_word hw D)).order = D.degree := by
  have h : ∑ c, (word D walk c).length = (Raw.points D.chords).card := by
    have h₁ : (Raw.points D.chords) = (List.ofFn fun c => ends D (walk c)).flatten.toFinset := by
      ext x
      rw [List.mem_toFinset, mem_flatten_ends hw]
    rw [h₁, List.toFinset_card_of_nodup (nodup_flatten_ends hw D), List.length_flatten,
      List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun c _ => List.length_map _
  rw [OnCircles.order_mk, h, D.card_points_eq_two_mul_degree, Nat.mul_div_cancel_left _ two_pos]

end Published2.ChordClosure
