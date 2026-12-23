/-
The values of horizontal chord diagrams given by words.
-/
import Canon.Lemmas.Links2.ChordWord.LieValue
import Canon.Published2.InvariantTensor.ChordValue

/-!
# Horizontal chord diagrams as words

A list of chords, each joining two of `n` lines, gives a chord diagram on these lines: the chords
are met in the order of the list. For a symmetric tensor `t` the value of this diagram is the
product of the `t_ij` for the chords `ij` of the list.

## Main results

* `Published2.ChordWord.horizontal c`: the diagram with the horizontal chords `c 0`, `c 1`, ….
* `Published2.ChordWord.lieValue_horizontal`: its value.
-/

open scoped TensorProduct

namespace Published2.ChordWord

open ChordDiagram UniversalEnvelopingAlgebra

universe u v

variable {n m : ℕ}

/-- The chord diagram with the horizontal chords `c 0`, `c 1`, … from the start of the lines to
their end. -/
def horizontal (c : Fin m → Chord n) : ChordWord (Fin n) (Fin 0) (Fin m) where
  word := Sum.elim (fun l => (List.finRange m).filter fun a => l ∈ (c a).1) isEmptyElim
  count_eq_two a := by
    rw [Fintype.sum_sum_type, Fintype.sum_empty fun c : Fin 0 => _, add_zero]
    have h (l : Fin n) : ((List.finRange m).filter fun a => l ∈ (c a).1).count a =
        if l ∈ (c a).1 then 1 else 0 := by
      split_ifs with h
      · rw [List.count_filter (by simpa using h), List.count_eq_one_of_mem (List.nodup_finRange m)
          (List.mem_finRange a)]
      · exact List.count_eq_zero.2 fun h' => h (by simpa using (List.mem_filter.1 h').2)
    simp only [Sum.elim_inl, h]
    rw [Finset.sum_boole, ← Sym2.card_toFinset_of_not_isDiag _ (c a).2]
    exact congrArg _ (congrArg _ (Finset.ext fun l => by simp))

/-- The ends of horizontal chords are met in the order of the lines, and on each line in the order
of the chords. -/
theorem pairwise_ends_horizontal (c : Fin m → Chord n) : (horizontal c).ends.Pairwise fun e e' =>
    e.1 < e'.1 ∨ e.1 = e'.1 ∧ e.2 < e'.2 := by
  rw [ends, List.pairwise_flatMap]
  refine ⟨fun l _ => List.pairwise_map.2 ?_,
    (List.pairwise_lt_finRange n).imp fun h x hx y hy => ?_⟩
  · exact ((List.pairwise_lt_finRange m).filter _).imp fun h => .inr ⟨rfl, h⟩
  · obtain ⟨-, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨-, -, rfl⟩ := List.mem_map.1 hy
    exact .inl h

/-- A product over a part of a list. -/
theorem prod_map_filter {α M : Type*} [Monoid M] (L : List α) (p : α → Bool) (f : α → M) :
    ((L.filter p).map f).prod = (L.map fun a => if p a then f a else 1).prod := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases h : p a <;> simp [h, ih]

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- The ends of horizontal chords lie on the lines of the chords. -/
theorem fst_mem_horizontal {c : Fin m → Chord n} {e : Fin n × Fin m}
    (he : e ∈ (horizontal c).ends) : e.1 ∈ (c e.2).1 := by
  obtain ⟨l, -, h⟩ := List.mem_flatMap.1 he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
  simpa using (List.mem_filter.1 ha).2

/-- When each chord joins two lines and the ends are met in the order of the lines, the first end of
a chord is the one on the first of its lines. -/
theorem eq_firstEnd_iff_fst_eq (w : ChordWord (Fin n) (Fin 0) (Fin m)) {i j : Fin m → Fin n}
    (hij : ∀ a, i a < j a) (hw : w.ends.Pairwise fun e e' => e.1 < e'.1 ∨ e.1 = e'.1 ∧ e.2 < e'.2)
    (hmem : ∀ e ∈ w.ends, e.1 = i e.2 ∨ e.1 = j e.2) (p : Fin w.ends.length) :
    p = w.firstEnd w.ends[p].2 ↔ w.ends[p].1 = i w.ends[p].2 := by
  have h1 : ∀ r : Fin w.ends.length, w.ends[r].1 = i w.ends[r].2 ∨ w.ends[r].1 = j w.ends[r].2 :=
    fun r => hmem _ (List.getElem_mem r.2)
  generalize ha : w.ends[p].2 = a
  have hf := (w.snd_ends_eq_iff a _).2 (.inl rfl)
  have hs := (w.snd_ends_eq_iff a _).2 (.inr rfl)
  have h2 := h1 (w.firstEnd a)
  have h3 := h1 (w.secondEnd a)
  rw [hf] at h2
  rw [hs] at h3
  have h4 : w.ends[w.firstEnd a].1 < w.ends[w.secondEnd a].1 :=
    (List.pairwise_iff_getElem.1 hw _ _ (w.firstEnd a).2 (w.secondEnd a).2
      (w.firstEnd_lt_secondEnd a)).resolve_right fun h => (hf.trans hs.symm).not_lt h.2
  have h5 := hij a
  rcases (w.snd_ends_eq_iff a p).1 ha with rfl | rfl
  · refine iff_of_true rfl (h2.resolve_right fun h => ?_)
    rcases h3 with h6 | h6 <;> rw [h, h6] at h4
    exacts [h4.not_gt h5, lt_irrefl _ h4]
  · refine iff_of_false (w.firstEnd_lt_secondEnd a).ne' fun h => ?_
    rcases h2 with h6 | h6 <;> rw [h, h6] at h4
    exacts [lt_irrefl _ h4, h4.not_gt h5]

/-- **The value of horizontal chords** at a symmetric tensor is the product of the tensors in the
factors of the lines of the chords. -/
theorem lieValue_horizontal {t : g ⊗[k] g} (ht : LieAlgebra.IsSymmInvariantTensor k t)
    (c : Fin m → Chord n) : (horizontal c).lieValue t =
      InvariantTensor.chordValue ht n (HorizontalAlgebra.ofWord k (List.ofFn c)) := by
  have h1 : ∀ a, ∃ i j, ∃ h : i < j, c a = Chord.mk i j h.ne := fun a => by
    obtain ⟨i, j, h, e⟩ := (c a).exists_eq_mk
    rcases lt_or_gt_of_ne h with h' | h'
    · exact ⟨i, j, h', e⟩
    · exact ⟨j, i, h', e.trans (Chord.mk_comm i j h)⟩
  choose i j hij hc using h1
  have h2 : ⇑(InvariantTensor.chordValue ht n) ∘ HorizontalAlgebra.ι k ∘ c = fun a =>
      legPair k g n (i a) (j a) t := by
    funext a
    rw [Function.comp_apply, Function.comp_apply, hc]
    exact HorizontalAlgebra.liftFamily_chord _ _ _ _ _ _ _
  rw [HorizontalAlgebra.ofWord, map_list_prod, List.map_map, List.map_ofFn, Function.comp_assoc, h2]
  obtain ⟨κ, _, x, y, rfl⟩ : ∃ (κ : Type v) (_ : Fintype κ) (x y : κ → g),
      t = ∑ s, x s ⊗ₜ[k] y s := by
    obtain ⟨S, hS⟩ := TensorProduct.exists_finset t
    exact ⟨S, inferInstance, fun s => s.1.1, fun s => s.1.2, hS.trans
      (Finset.sum_coe_sort S fun s => s.1 ⊗ₜ[k] s.2).symm⟩
  have h3 := (MultilinearMap.mkPiAlgebraFin k m
    (⨂[k] _ : Fin n, UniversalEnvelopingAlgebra k g)).map_sum
      (fun a s => legPair k g n (i a) (j a) (x s ⊗ₜ y s))
  simp only [MultilinearMap.mkPiAlgebraFin_apply] at h3
  simp only [map_sum]
  rw [h3, lieValue_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h4 := (horizontal c).eq_firstEnd_iff_fst_eq hij (pairwise_ends_horizontal c) fun e he => by
    simpa [hc, Chord.mk] using fst_mem_horizontal he
  simp only [stateAt, h4]
  refine (congrArg List.prod (List.ofFn_getElem_eq_map (horizontal c).ends fun e =>
    legι k g n e.1 (if e.1 = i e.2 then x (σ e.2) else y (σ e.2)))).trans
      ((prod_map_ends k _ _).trans ?_)
  have h4 : (fun a => legPair k g n (i a) (j a) (x (σ a) ⊗ₜ y (σ a))) =
      PiTensorProduct.tprodMonoidHom k (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) ∘
        fun a => Pi.mulSingle (i a) (ι k (x (σ a))) * Pi.mulSingle (j a) (ι k (y (σ a))) := by
    funext a
    rw [Function.comp_apply, map_mul]
    rfl
  rw [h4, ← List.map_ofFn, ← map_list_prod]
  refine congrArg (PiTensorProduct.tprod k) (funext fun l => ?_)
  rw [Pi.list_prod_apply, List.map_ofFn, List.ofFn_eq_map]
  refine (prod_map_filter _ _ _).trans (congrArg List.prod (List.map_congr_left fun a _ => ?_))
  have h5 : l ∈ (c a).1 ↔ l = i a ∨ l = j a := by
    rw [hc, Chord.mk, Sym2.mem_iff]
  change _ = (Pi.mulSingle (M := fun _ => UniversalEnvelopingAlgebra k g) (i a) _ l) *
    Pi.mulSingle (M := fun _ => UniversalEnvelopingAlgebra k g) (j a) _ l
  simp only [decide_eq_true_eq, h5]
  by_cases h6 : l = i a
  · rw [h6, if_pos (.inl rfl), if_pos rfl, Pi.mulSingle_eq_same,
      Pi.mulSingle_eq_of_ne (hij a).ne, mul_one]
  · rw [Pi.mulSingle_eq_of_ne h6, one_mul, if_neg h6]
    by_cases h7 : l = j a
    · rw [h7, if_pos (.inr rfl), Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne h7, if_neg (not_or.2 ⟨h6, h7⟩)]

end Published2.ChordWord
