import Canon.Lemmas.Links2.Proofs.StrandChord.StrandMaps
import Canon.Lemmas.StrandChord.GlueLinear
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.TurnMoves

/-!
# Joining strands of chord diagrams end to end

The proofs join the strands of chord diagrams into longer ones by `Canon.FiniteType.ChordSum.join`:
a list for every new strand names the old strands it runs through, each upwards or downwards. The
gluing `StrandChord.ChordAlgebra.glue` is told instead for every old strand which piece of which new
strand it becomes. The two maps are the same, on classes of diagrams with `n` chords, on finite sums
and on series.

## Main statements

* `Published2.Links.StrandWords.IsPlacement`: a place for every old strand that fits the lists of
  the proofs; there is one (`exists_isPlacement`).
* `Published2.Links.StrandWords.ofFramed_join`, `chordSumEquiv_join`, `chordSeriesEquiv_join`: the
  two ways of joining agree.
-/

noncomputable section

namespace Published2.Links.StrandWords

open StrandChord StrandChord.Diagram
open Canon.FiniteType (Skeleton ChordWord FramedChordSpace ChordSum ChordSeries)
open Canon.FiniteType.Gluing (IsGluing piece joinWord joinClass)

/-- The letters of a family of words that are written one after the other. -/
theorem getElem?_flatMap {β γ : Type*} (f : β → List γ) (L : List β) (i : ℕ) (a : γ) :
    (L.flatMap f)[i]? = some a ↔ ∃ k x j, L[k]? = some x ∧ (f x)[j]? = some a ∧
      ((L.take k).flatMap f).length + j = i := by
  induction L generalizing i with
  | nil => simp
  | cons y L ih =>
    rw [List.flatMap_cons, List.getElem?_append]
    constructor
    · intro h
      split_ifs at h with hi
      · exact ⟨0, y, i, rfl, h, by simp⟩
      · obtain ⟨k, x, j, hk, hj, e⟩ := (ih _).1 h
        refine ⟨k + 1, x, j, hk, hj, ?_⟩
        rw [List.take_succ_cons, List.flatMap_cons, List.length_append]
        omega
    · rintro ⟨k, x, j, hk, hj, rfl⟩
      cases k with
      | zero =>
        obtain rfl : y = x := by simpa using hk
        rw [if_pos (by simpa using (List.getElem?_eq_some_iff.1 hj).1)]
        simpa using hj
      | succ k =>
        rw [List.take_succ_cons, List.flatMap_cons, List.length_append, if_neg (by omega)]
        exact (ih _).2 ⟨k, x, j, hk, hj, by omega⟩

variable {α : Type*} [DecidableEq α] {l m n : ℕ} {q : Fin l → List (Fin m × Bool)}
  {p : Fin m → Fin l × ℕ} {r : Fin m → Bool}

/-- Every strand `s` is the piece number `(p s).2` of the new strand `(p s).1`, which runs through
it downwards exactly when `r s` is true. -/
def IsPlacement (q : Fin l → List (Fin m × Bool)) (p : Fin m → Fin l × ℕ) (r : Fin m → Bool) :
    Prop :=
  ∀ s, (q (p s).1)[(p s).2]? = some (s, !r s)

/-- Different strands have different places. -/
theorem IsPlacement.injective (h : IsPlacement q p r) : Function.Injective p := fun s t hst => by
  have h1 := h s
  rw [hst, h t] at h1
  exact (congrArg Prod.fst (Option.some_injective _ h1)).symm

/-- Lists of pieces in which every strand occurs once give a place to every strand. -/
theorem exists_isPlacement (hq : IsGluing q) : ∃ p r, IsPlacement q p r := by
  have h : ∀ s, ∃ x : (Fin l × ℕ) × Bool, (q x.1.1)[x.1.2]? = some (s, !x.2) := by
    intro s
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hq s]; exact one_ne_zero)
    obtain ⟨⟨t, b⟩, hx, rfl⟩ := List.mem_map.1 (List.count_pos_iff.1 (Nat.pos_of_ne_zero hc))
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hx
    exact ⟨((c, k), !b), by simpa using hk⟩
  choose x hx using h
  exact ⟨fun s => (x s).1, fun s => (x s).2, hx⟩

/-- No strand occurs at another place. -/
theorem IsPlacement.eq_of_getElem? (h : IsPlacement q p r) (hq : IsGluing q) {c : Fin l} {k : ℕ}
    {x : Fin m × Bool} (hk : (q c)[k]? = some x) : p x.1 = (c, k) ∧ x.2 = !r x.1 := by
  obtain ⟨s, b⟩ := x
  have h1 := List.count_pos_iff.2 (List.mem_map_of_mem (f := Prod.fst) (List.mem_of_getElem? hk))
  have h2 := List.count_pos_iff.2 (List.mem_map_of_mem (f := Prod.fst) (List.mem_of_getElem? (h s)))
  have hc : (p s).1 = c := by
    by_contra hne
    have h3 := Finset.sum_le_sum_of_subset (f := fun e => ((q e).map Prod.fst).count s)
      (Finset.subset_univ {(p s).1, c})
    rw [Finset.sum_pair hne, hq] at h3
    simp only at h1 h2
    omega
  have hs := h s
  rw [hc] at hs
  have e : (p s).2 = k := by
    have h4 : ((q c).map Prod.fst)[(p s).2]? = ((q c).map Prod.fst)[k]? := by
      rw [List.getElem?_map, List.getElem?_map, hs, hk]
      rfl
    exact (List.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.1 hs).1) (hq.nodup c)).1 h4
  rw [e, hk] at hs
  exact ⟨Prod.ext hc e, congrArg Prod.snd (Option.some_injective _ hs)⟩

/-- Gluing the diagram of a family of words gives the diagram of the joined words. -/
theorem glue_ofWords (h : IsPlacement q p r) (hq : IsGluing q)
    {v : (Skeleton.strands m).Component → List α} (hv : ∀ a, ∑ s, (v (.inr s)).count a = 2) :
    (ofWords fun s => v (.inr s)).glue p r = ofWords fun c => joinWord q v (.inr c) := by
  set w : Fin m → List α := fun s => v (.inr s)
  have hw : ∀ s, v (.inr s) = w s := fun _ => rfl
  let off : Fin l → ℕ → ℕ := fun c k => (((q c).take k).flatMap (piece v)).length
  have hlen : ∀ x : Fin m × Bool, (piece v x).length = (w x.1).length := fun x => by
    unfold piece
    split_ifs <;> simp [hw]
  have hoff : ∀ s, off (p s).1 ((p s).2 + 1) = off (p s).1 (p s).2 + (w s).length := fun s => by
    simp only [off]
    rw [List.take_add_one, h s, List.flatMap_append, List.length_append]
    simp [hlen]
  have hmono : ∀ c, Monotone (off c) := fun c => monotone_nat_of_le_succ fun k => by
    simp only [off]
    rw [List.take_add_one, List.flatMap_append, List.length_append]
    exact Nat.le_add_right _ _
  let φ : Fin m × ℕ → Fin l × ℕ := fun z =>
    ((p z.1).1, off (p z.1).1 (p z.1).2 + if r z.1 then (w z.1).length - 1 - z.2 else z.2)
  have hφ : ∀ {z}, z.2 < (w z.1).length →
      off (p z.1).1 (p z.1).2 ≤ (φ z).2 ∧ (φ z).2 < off (p z.1).1 ((p z.1).2 + 1) := by
    intro z hz
    rw [hoff]
    simp only [φ]
    split_ifs <;> omega
  have hpiece : ∀ {s i a}, i < (w s).length →
      ((piece v (s, !r s))[if r s then (w s).length - 1 - i else i]? = some a ↔
        (w s)[i]? = some a) := by
    intro s i a hi
    cases hr : r s
    · simp [piece, hw]
    · simp only [piece, Bool.not_true, Bool.false_eq_true, if_false, if_true, hw]
      rw [List.getElem?_reverse (by omega),
        show (w s).length - 1 - ((w s).length - 1 - i) = i by omega]
  have hpt : ∀ {x}, x ∈ Raw.points (joined (marks (places w))) ↔ x.2 < (w x.1).length :=
    mem_points_places hv
  have h2 : ∀ x ∈ Raw.points (joined (marks (places w))),
      ∀ y ∈ Raw.points (joined (marks (places w))), (p x.1).1 = (p y.1).1 →
        (p x.1).2 < (p y.1).2 → (φ x).2 < (φ y).2 := by
    intro x hx y hy hc hk
    rw [hpt] at hx hy
    refine (hφ hx).2.trans_le (le_trans ?_ (hφ hy).1)
    rw [hc]
    exact hmono _ hk
  have h3 : ∀ x ∈ Raw.points (joined (marks (places w))),
      ∀ y ∈ Raw.points (joined (marks (places w))), x.1 = y.1 → x.2 < y.2 →
        if r x.1 then (φ y).2 < (φ x).2 else (φ x).2 < (φ y).2 := by
    rintro ⟨s, i⟩ hx ⟨t, j⟩ hy hc hk
    rw [hpt] at hx hy
    obtain rfl : s = t := hc
    simp only [φ] at hk hx hy ⊢
    split_ifs <;> omega
  have hinj : ∀ x ∈ Raw.points (joined (marks (places w))),
      ∀ y ∈ Raw.points (joined (marks (places w))), φ x = φ y → x = y := by
    intro x hx y hy hxy
    have e1 : (φ x).1 = (φ y).1 := congrArg Prod.fst hxy
    have e2 : (φ x).2 = (φ y).2 := congrArg Prod.snd hxy
    rcases lt_trichotomy (p x.1).2 (p y.1).2 with hlt | heq | hlt
    · exact absurd e2 (h2 x hx y hy e1 hlt).ne
    · have e3 : x.1 = y.1 := h.injective (Prod.ext e1 heq)
      rcases lt_trichotomy x.2 y.2 with hlt | heq | hlt
      · have := h3 x hx y hy e3 hlt
        split_ifs at this <;> omega
      · exact Prod.ext e3 heq
      · have := h3 y hy x hx e3.symm hlt
        split_ifs at this <;> omega
    · exact absurd e2 (h2 y hy x hx e1.symm hlt).ne'
  rw [ofWords, glue_ofRaw (isPaired_places hv).isValid h.injective r (φ := φ) (fun _ _ => rfl) h2
    h3, ← joined_image, ofWords]
  · refine congrArg _ (congrArg _ (Finset.ext fun ⟨y, a⟩ => ?_))
    rw [mem_marks, mem_places, Finset.mem_image]
    refine Iff.trans ?_ (getElem?_flatMap (piece v) (q y.1) y.2 a).symm
    constructor
    · rintro ⟨⟨⟨s, i⟩, b⟩, hm, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [mem_marks, mem_places] at hm
      exact ⟨(p s).2, _, _, h s, (hpiece (List.getElem?_eq_some_iff.1 hm).1).2 hm, rfl⟩
    · rintro ⟨k, ⟨s, b⟩, j, hk, hj, e⟩
      obtain ⟨h4, rfl⟩ : p s = (y.1, k) ∧ b = !r s := h.eq_of_getElem? hq hk
      have hj' : j < (w s).length := by
        have := (List.getElem?_eq_some_iff.1 hj).1
        rwa [hlen] at this
      have h5 : (p s).1 = y.1 := by rw [h4]
      refine ⟨((s, if r s then (w s).length - 1 - j else j), a), ?_,
        congrArg (·, a) (Prod.ext h5 ?_)⟩
      · rw [mem_marks, mem_places]
        refine (hpiece (by simp only; split_ifs <;> omega)).1 ?_
        convert hj using 2
        simp only
        split_ifs <;> omega
      · rw [← e]
        simp only [φ, h4, off]
        split_ifs <;> omega
  · rintro ⟨x, a⟩ hx ⟨y, b⟩ hy hxy
    rw [mem_marks, mem_places] at hx hy
    exact hinj x (hpt.2 (List.getElem?_eq_some_iff.1 hx).1) y
      (hpt.2 (List.getElem?_eq_some_iff.1 hy).1) hxy

/-- The signs of a joined diagram agree. -/
theorem glueSign_ofWords (h : IsPlacement q p r) (hq : IsGluing q)
    {v : (Skeleton.strands m).Component → List α} (hv : ∀ a, ∑ s, (v (.inr s)).count a = 2) :
    (ofWords fun s => v (.inr s)).glueSign r = Canon.FiniteType.Gluing.glueSign q v := by
  let f : Fin m → ℤ := fun s => if r s then (-1) ^ (v (.inr s)).length else 1
  have h1 : Canon.FiniteType.Gluing.glueSign q v = ∏ s, f s := by
    have h2 := congrArg Additive.toMul
      (hq.sum_pieces (N := Additive ℤ) fun s => Additive.ofMul (f s))
    simp only [toMul_sum, toMul_list_sum, List.map_map, Function.comp_def, toMul_ofMul] at h2
    rw [← h2, Canon.FiniteType.Gluing.glueSign]
    refine Finset.prod_congr rfl fun c _ => congrArg _ (List.map_congr_left fun x hx => ?_)
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hx
    rw [(h.eq_of_getElem? hq hk).2]
    simp only [f]
    cases r x.1 <;> rfl
  rw [ofWords, glueSign_ofRaw (isPaired_places hv).isValid, h1,
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      fun x _ => Finset.mem_coe.2 (Finset.mem_univ _), ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun s _ => ?_
  simp only [f]
  split_ifs with hr
  · rw [← Finset.card_range (v (.inr s)).length,
      ← Finset.card_image_of_injective (Finset.range _) (Prod.mk_right_injective s)]
    refine congrArg (fun E : Finset (Fin m × ℕ) => (-1 : ℤ) ^ E.card) (Finset.ext fun ⟨t, i⟩ => ?_)
    simp only [Finset.mem_filter, mem_points_places hv, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hi, -⟩, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨j, hj, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨⟨hj, hr⟩, rfl⟩
  · rw [Finset.filter_filter, Finset.filter_false_of_mem, Finset.card_empty, pow_zero]
    rintro x - ⟨h2, rfl⟩
    exact hr h2

variable (R : Type*) [CommRing R]

/-- **Joining strands end to end**, on diagrams with `n` chords: the joining of the proofs is the
official gluing. -/
theorem ofFramed_join (h : IsPlacement q p r) (hq : IsGluing q)
    (x : FramedChordSpace R (Skeleton.strands m) n) :
    ofFramed R l n (FramedChordSpace.join hq x) = ChordAlgebra.glue R p r (ofFramed R m n x) := by
  refine LinearMap.congr_fun (f := ofFramed R l n ∘ₗ FramedChordSpace.join hq)
    (g := ChordAlgebra.glue R p r ∘ₗ ofFramed R m n)
    (FramedChordSpace.linearMap_ext fun D => ?_) x
  obtain ⟨w, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  have hw := count_strandWord w
  have hj : ∀ a, ∑ c, (joinWord q w.word (.inr c)).count a = 2 := fun a =>
    (sum_strands _).symm.trans ((Canon.FiniteType.Gluing.count_joinWord hq w.word a).trans
      (w.count_eq_two a))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, FramedChordSpace.join_ofDiagram_mk,
    ofFramed_ofDiagram, ChordAlgebra.glue_of R h.injective, ofOther_mk, glue_ofWords h hq hw,
    glueSign_ofWords h hq hw, joinClass, map_zsmul, ← ofFramed_classOf R hj]
  refine congrArg _ (congrArg _ (congrArg _ (funext fun c => ?_)))
  rcases c with c | c
  · exact c.elim0
  · rfl

/-- **Joining strands end to end**, on finite sums of diagrams. -/
theorem chordSumEquiv_join (h : IsPlacement q p r) (hq : IsGluing q) (x : ChordSum R m) :
    chordSumEquiv R l (ChordSum.join hq x) = ChordAlgebra.glue R p r (chordSumEquiv R m x) := by
  refine LinearMap.congr_fun (f := (chordSumHom R l).toLinearMap ∘ₗ ChordSum.join hq)
    (g := ChordAlgebra.glue R p r ∘ₗ (chordSumHom R m).toLinearMap)
    (DirectSum.linearMap_ext R fun n => LinearMap.ext fun y => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ChordSum.join_lof, chordSumHom_lof,
    ofFramed_join R h]

/-- **Joining strands end to end**, on series of diagrams. -/
theorem chordSeriesEquiv_join (h : IsPlacement q p r) (hq : IsGluing q) (x : ChordSeries R m) :
    chordSeriesEquiv R l (ChordSeries.join hq x) =
      CompletedChordAlgebra.glue R p r (chordSeriesEquiv R m x) :=
  chordSeriesEquiv_eq fun k => by
    rw [ChordSeries.component_join, ofFramed_join R h, CompletedChordAlgebra.component_glue,
      component_chordSeriesEquiv]

end Published2.Links.StrandWords
