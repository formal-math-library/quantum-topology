/-
The end of a visit turns at a corner, in the words selected from the whole vertex.
-/
import Canon.Lemmas.LatticeConjectures.Modular.VisitTurn

/-!
# A step of the run of an end

While the end of a visit runs through a vertex, the words of the points that it has passed are
selected from the words of the whole vertex. A turn at a corner selects the end and its partner
across the rim; its scalar is the twist of the bend and that of a chord whose second point comes
after its first one in the whole word.

## Main results

* `LatticeConjectures.Modular.VertexWords.HasCups.exists_filter`: selected points have cups.
* `LatticeConjectures.Modular.endVertex_select_turn`: the turn.
-/

open CategoryTheory MonoidalCategory FusionTheory FusionTheory.SplittingVertex

universe u

namespace LatticeConjectures.Modular

/-- Selecting in a word without repetitions keeps the order of the selected points. -/
theorem idxOf_filter_lt_iff {α : Type*} [DecidableEq α] {q : α → Bool} {a b : α}
    (ha : q a = true) (hb : q b = true) : ∀ l : List α, a ∈ l → b ∈ l →
      ((l.filter q).idxOf a < (l.filter q).idxOf b ↔ l.idxOf a < l.idxOf b)
  | [], h, _ => nomatch h
  | x :: l, hal, hbl => by
    rcases eq_or_ne x a with rfl | hxa
    · rcases eq_or_ne x b with rfl | hxb
      · simp
      · simp [ha, List.idxOf_cons_ne _ hxb]
    · rcases eq_or_ne x b with rfl | hxb
      · simp [hb]
      · have ha' := (List.mem_cons.1 hal).resolve_left hxa.symm
        have hb' := (List.mem_cons.1 hbl).resolve_left hxb.symm
        have ih := idxOf_filter_lt_iff ha hb l ha' hb'
        by_cases hx : q x = true <;>
          simp [hx, List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxb, ih]

section Words

variable {α : Type*} {W : VertexWords α} {σ : α → α} {top : Bool}

/-- A point of a corner is on no other side of the vertex. -/
theorem VertexWords.notMem_of_mem_cornerIn (h : (W.word σ top).Nodup) {g : Fin 3} {v : α}
    (hv : v ∈ W.cornerIn σ g top) :
    v ∉ (W.root top).map σ ∧ v ∉ W.fst top ∧ v ∉ W.snd top ∧
      ∀ j, j ≠ g → v ∉ W.cornerIn σ j top := by
  simp only [VertexWords.word, List.nodup_append, List.mem_reverse, List.mem_append] at h
  obtain ⟨-, ⟨-, ⟨-, ⟨-, ⟨-, -, d₄⟩, d₃⟩, d₂⟩, d₁⟩, d₀⟩ := h
  fin_cases g <;>
    refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun j hj hm => ?_⟩ <;>
    (try fin_cases j) <;> grind

/-- Every point of a corner is in the word round the vertex, in either sheet. -/
theorem VertexWords.mem_word_of_mem_cornerIn {g : Fin 3} {v : α} (hv : v ∈ W.cornerIn σ g top) :
    v ∈ W.word σ top := by
  fin_cases g <;> simp_all [VertexWords.word]

/-- Selecting points, the same off one corner, selects in the word round the vertex. -/
theorem VertexWords.word_select_of_corner {g : Fin 3} {q q₀ : α → Bool} {R F S : Bool → List α}
    (hn : ∀ top, (W.word σ top).Nodup) (hR : ∀ top, R top = (W.root top).filter fun x => q (σ x))
    (hF : ∀ top, F top = (W.fst top).filter q) (hS : ∀ top, S top = (W.snd top).filter q)
    (hq₀ : ∀ j, ∀ x ∈ W.corner j, q₀ (σ x) = q₀ x)
    (hs : ∀ top, ∀ v ∈ W.word σ top, v ∉ W.cornerIn σ g top → q₀ v = q v) (top : Bool) :
    (VertexWords.mk R F S fun j => (W.corner j).filter q₀).word σ top =
      (W.word σ top).filter q₀ := by
  have hdis := fun top {v} (hv : v ∈ W.cornerIn σ g top) =>
    VertexWords.notMem_of_mem_cornerIn (hn top) hv
  have hR₀ : ∀ top, (W.root top).filter (fun x => q₀ (σ x)) = R top := fun top => by
    rw [hR top]
    refine List.filter_congr fun x hx => ?_
    have hm : σ x ∈ (W.root top).map σ := List.mem_map_of_mem hx
    exact hs top _ (by simp [VertexWords.word, List.mem_map_of_mem hx])
      fun hg => (hdis top hg).1 hm
  have hF₀ : ∀ top, (W.fst top).filter q₀ = F top := fun top => by
    rw [hF top]
    exact List.filter_congr fun x hx => hs top x (by simp [VertexWords.word, hx])
      fun hg => (hdis top hg).2.1 hx
  have hS₀ : ∀ top, (W.snd top).filter q₀ = S top := fun top => by
    rw [hS top]
    exact List.filter_congr fun x hx => hs top x (by simp [VertexWords.word, hx])
      fun hg => (hdis top hg).2.2.1 hx
  rw [← W.word_select σ (qr := fun x => q₀ (σ x)) (q₁ := q₀) (q₂ := q₀) (qc := q₀)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun j x hx => ⟨rfl, (hq₀ j x hx).symm⟩) top]
  refine congrArg (fun W => VertexWords.word W σ top) ?_
  simp only [VertexWords.select, hR₀, hF₀, hS₀]

/-- Selecting an end on a corner and its partner across the rim adds the point of the corner to
the selected ones. -/
theorem VertexWords.splits_corner_select [DecidableEq α] {base : VertexWords α}
    (hn : (base.word σ false).Nodup) (hσi : Function.Involutive σ) {over : α → Bool}
    (hover : ∀ top, ∀ x ∈ base.word σ top, over x = top) {g : Fin 3} {a z : α} {t : Bool}
    (hag : a ∈ base.corner g) (haz : (bif t then σ a else a) = z) (htz : over z = t)
    (htz' : over (σ z) = !t) {q q' : α → Bool}
    (hqz : q z = false) (hcor : ∀ j, ∀ x ∈ base.corner j, q (σ x) = q x)
    (hq' : ∀ x, q' x = (q x || decide (x = z) || decide (x = σ z))) :
    Splits [a] ((base.corner g).filter q) ((base.corner g).filter q') := by
  have hnd := nodup_corner_of_word hn g
  have hqa : q a = false := by
    cases t
    · obtain rfl : a = z := haz
      exact hqz
    · exact (hcor g a hag).symm.trans ((congrArg q haz).trans hqz)
  have hq'a : q' a = true := by
    cases t
    · obtain rfl : a = z := haz
      simp [hq']
    · simp [hq', ← haz, hσi a]
  refine ⟨fun x => decide (x = a), ?_, ?_⟩
  · refine (List.perm_singleton.1 ?_).symm
    rw [List.perm_ext_iff_of_nodup ((hnd.filter _).filter _) (List.nodup_singleton a)]
    intro x
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨⟨h ▸ hag, h ▸ hq'a⟩, h⟩⟩
  · rw [List.filter_filter]
    refine List.filter_congr fun x hx => ?_
    have hxw : x ∈ base.word σ false :=
      VertexWords.mem_word_of_mem_cornerIn (show x ∈ base.cornerIn σ g false from hx)
    by_cases hxa : x = a
    · subst hxa
      simp [hqa]
    · have h₁ : x ≠ z := by
        rintro rfl
        obtain rfl : t = false := htz.symm.trans (hover _ _ hxw)
        exact hxa haz.symm
      have h₂ : x ≠ σ z := by
        rintro rfl
        cases t
        · exact Bool.noConfusion ((hover _ _ hxw).symm.trans htz')
        · exact hxa (by rw [← haz]; exact hσi a)
      simp [hq', hxa, h₁, h₂]

end Words

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}
  {pt : α → M × Bool} {σ τ : α → α}
  (hσ : ∀ a, pt (σ a) = opposite (pt a)) (hτ : ∀ a, pt (τ a) = opposite (pt a))
  (B : T.Braiding)

include B in
/-- The points of the word of a vertex with a property that the chords keep have cups. -/
theorem VertexWords.HasCups.exists_filter {W : VertexWords α} (hW : W.HasCups T σ hτ)
    (hτi : Function.Involutive τ) (top : Bool) {f : α → Bool}
    (hf : ∀ x ∈ W.word σ top, f (τ x) = f x) :
    ∃ g, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ) ((W.word σ top).filter f) g := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  obtain ⟨hn, k, hk⟩ := hW top
  obtain ⟨h, hs⟩ := exists_isShuffle_filter (obj := fun a => pointObj T (pt a)) f (W.word σ top)
  obtain ⟨f', -, hf', -, -⟩ := hk.exists_stack hτi hn hs
    (fun x hx => List.mem_filter.2 ⟨hk.mem_partner hτi x (List.mem_filter.1 hx).1,
      (hf x (List.mem_filter.1 hx).1).trans (List.mem_filter.1 hx).2⟩)
    (fun x hx => List.mem_filter.2 ⟨hk.mem_partner hτi x (List.mem_filter.1 hx).1,
      (congrArg not (hf x (List.mem_filter.1 hx).1)).trans (List.mem_filter.1 hx).2⟩)
  exact ⟨f', hf'⟩

omit [Fintype M] [DecidableEq M] in
/-- A selection invariant under the partner away from a pair is invariant without the second
point of the pair, and with the first one added. -/
theorem select_partner [DecidableEq α] (hτi : Function.Involutive τ) {q : α → Bool} {z : α}
    (hqz : q z = false) (hqy : q (τ z) = true)
    (hcl : ∀ x, x ≠ z → x ≠ τ z → q (τ x) = q x) (x : α) :
    (decide (τ x ≠ τ z) && q (τ x)) = (decide (x ≠ τ z) && q x) ∧
      (q (τ x) || decide (τ x = z)) = (q x || decide (x = z)) := by
  by_cases h₁ : x = z
  · subst h₁
    simp [hqz, hqy]
  by_cases h₂ : x = τ z
  · subst h₂
    simp [hτi z, hqz, hqy]
  have h₃ : τ x ≠ τ z := hτi.injective.ne h₁
  have h₄ : τ x ≠ z := fun h => h₂ (by rw [← h, hτi])
  simp [hcl x h₁ h₂, h₁, h₂, h₃, h₄]

variable [DecidableEq α] (hσi : Function.Involutive σ) (hτi : Function.Involutive τ)
  {p : M × Bool}

include hσi hτi in
/-- **A turn in selected words.** An end in the sheet `t` that turns at the corner `g` of the
words selected by `q` runs on in the other sheet in the words that select it and its partner
across the rim too. -/
theorem endVertex_select_turn {base : VertexWords α} (hW : base.HasCups T σ hτ) {over : α → Bool}
    (hover : ∀ top, ∀ x ∈ base.word σ top, over x = top) {g : Fin 3} {a z z' : α} {t : Bool}
    (hag : a ∈ base.corner g) (haz : (bif t then σ a else a) = z) (hz' : τ z' = σ z)
    (hz : pt z = p) (hzp : pt z' = p) {q q' : α → Bool} (hqz : q z = false)
    (hqy : q (τ z) = true) (hcl : ∀ x, x ≠ z → x ≠ τ z → q (τ x) = q x)
    (hcor : ∀ j, ∀ x ∈ base.corner j, q (σ x) = q x)
    (hq' : ∀ x, q' x = (q x || decide (x = z) || decide (x = σ z)))
    {R F S : Bool → List α} (hR : ∀ top, R top = (base.root top).filter fun x => q (σ x))
    (hF : ∀ top, F top = (base.fst top).filter q) (hS : ∀ top, S top = (base.snd top).filter q)
    (x₁ x₂ : T.Obj) :
    letI := B.braidedCategory
    endVertex hσ hτ B ⟨R, F, S, fun j => (base.corner j).filter q⟩ hz t x₁ x₂ ≫
        (tensor T.Obj).obj (pointsPair T pt (fun top => ((R top).map σ).reverse)) ◁
          ((BraidSlide.place t (pointObj T p)
              [wordBundle T pt F ⊗ x₁, wordBundle T pt S ⊗ x₂] g).hom ≫
            (BraidSlide.place (!t) (pointObj T p)
              [wordBundle T pt F ⊗ x₁, wordBundle T pt S ⊗ x₂] g).inv) =
      ((bif p.2 then 1 else turnPhase B (!t) p.1) *
          if (base.word σ t).idxOf (τ z) < (base.word σ t).idxOf z then turnPhase B (!t) p.1
          else 1) •
        endVertex hσ hτ B ⟨R, F, S, fun j => (base.corner j).filter q'⟩ hzp (!t) x₁ x₂ := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  -- the end and its partner across the rim are on the corner, one in each sheet
  have hzc : z ∈ base.cornerIn σ g t := by
    cases t <;> subst haz
    exacts [hag, List.mem_map_of_mem hag]
  have hzc' : σ z ∈ base.cornerIn σ g (!t) := by
    cases t <;> subst haz
    exacts [List.mem_map_of_mem hag, (hσi a).symm ▸ hag]
  have hzw := VertexWords.mem_word_of_mem_cornerIn hzc
  have hzw' := VertexWords.mem_word_of_mem_cornerIn hzc'
  have htz : over z = t := hover t z hzw
  have htz' : over (σ z) = !t := hover _ _ hzw'
  have hτw : τ z ∈ base.word σ t := by
    obtain ⟨-, k, hk⟩ := hW t
    exact hk.mem_partner hτi z hzw
  have hzz : τ z ≠ z := fun h => Bool.false_ne_true ((hqz.symm.trans (congrArg q h.symm)).trans hqy)
  have hsame : ∀ top, ∀ v ∈ base.word σ top, v ∉ base.cornerIn σ g top → q' v = q v := by
    intro top v hv hn
    have h₁ : v ≠ z := by
      rintro rfl
      exact hn ((htz.symm.trans (hover top v hv)) ▸ hzc)
    have h₂ : v ≠ σ z := by
      rintro rfl
      exact hn ((htz'.symm.trans (hover top _ hv)) ▸ hzc')
    simp [hq', h₁, h₂]
  have hdis := fun top {v} (hv : v ∈ base.cornerIn σ g top) =>
    VertexWords.notMem_of_mem_cornerIn (hW top).1 hv
  -- the selected words
  have hcor' : ∀ j, ∀ x ∈ base.corner j, q' (σ x) = q' x := by
    intro j x hx
    have e₁ : σ x = z ↔ x = σ z := ⟨fun h => by rw [← h, hσi], fun h => by rw [h, hσi]⟩
    simp only [hq', hcor j x hx, e₁, hσi.injective.eq_iff]
    cases q x <;> cases decide (x = σ z) <;> cases decide (x = z) <;> rfl
  have hw := base.word_select_of_corner (g := g) (fun top => (hW top).1) hR hF hS hcor
    fun _ _ _ _ => rfl
  have hw' := base.word_select_of_corner (g := g) (fun top => (hW top).1) hR hF hS hcor' hsame
  have hn' : ∀ top, ((VertexWords.mk R F S fun j => (base.corner j).filter q').word σ top).Nodup :=
    fun top => by rw [hw' top]; exact (hW top).1.filter _
  have hC : ∀ j, j ≠ g → (base.corner j).filter q' = (base.corner j).filter q :=
    fun j hj => List.filter_congr fun x hx => by
      have hx' : x ∈ base.cornerIn σ j false := hx
      exact hsame false x (VertexWords.mem_word_of_mem_cornerIn hx')
        fun hg => (hdis false hg).2.2.2 j hj hx'
  have hs := base.splits_corner_select (hW false).1 hσi hover hag haz htz htz' hqz hcor hq'
  have hf : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      (((VertexWords.mk R F S fun j => (base.corner j).filter q).word σ t).filter
        fun x => decide (x ≠ τ z)) f := by
    rw [hw t, List.filter_filter]
    exact hW.exists_filter hτ B hτi t fun x _ => (select_partner hτi hqz hqy hcl x).1
  have hk : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      ((VertexWords.mk R F S fun j => (base.corner j).filter q').word σ t) f := by
    rw [hw' t, List.filter_congr (q := fun x => q x || decide (x = z)) fun x hx => by
      have : x ≠ σ z := by
        rintro rfl
        exact absurd ((hover t _ hx).symm.trans htz') (by simp)
      simp [hq', this]]
    exact hW.exists_filter hτ B hτi t fun x _ => (select_partner hτi hqz hqy hcl x).2
  have hy : τ z ∈ (VertexWords.mk R F S fun j => (base.corner j).filter q).word σ t := by
    rw [hw t]
    exact List.mem_filter.2 ⟨hτw, hqy⟩
  have hidx : ((VertexWords.mk R F S fun j => (base.corner j).filter q').word σ t).idxOf (τ z) <
      ((VertexWords.mk R F S fun j => (base.corner j).filter q').word σ t).idxOf z ↔
      (base.word σ t).idxOf (τ z) < (base.word σ t).idxOf z := by
    rw [hw' t]
    exact idxOf_filter_lt_iff (by simp [hq', hqy]) (by simp [hq']) _ hτw hzw
  -- the two turns
  cases t
  · obtain rfl : a = z := haz
    have hc := cupAt_comp_braiding_inv B hτ (congrArg Prod.fst hz) (hτi a)
    have hu := pointCorner_bottomTop B hτ hσ hz hz' ((hσ a).trans (congrArg opposite hz)) hzp
    have h := endVertex_bottomTop (R := R) (F := F) (S := S)
      (C := fun j => (base.corner j).filter q) (C' := fun j => (base.corner j).filter q')
      (u := bif p.2 then 1 else turnPhase B true p.1) (c := T.topologicalSpin B p.1)
      hσ hτ B hσi hτi g rfl hz' hz hzp hc
      (fun x => by
        simp only [endPair, endIso, eqToHom_refl]
        erw [Category.id_comp]
        exact hu x)
      hC hs hy hf hn' hk x₁ x₂
    simp only [hidx] at h
    exact h
  · have ha : pt a = opposite p := by
      rw [show a = σ z by rw [← show σ a = z from haz, hσi], hσ, hz]
    have hza : σ a = z := haz
    have hzs : τ z' = a := hz'.trans (by rw [← hza, hσi])
    have hc := cupAt_comp_braiding B hτ (congrArg Prod.fst hz) (hτi z)
    have hu := pointCorner_topBottom B hτ hσ ha hza hzs hz hzp
    have h := endVertex_topBottom (R := R) (F := F) (S := S)
      (C := fun j => (base.corner j).filter q) (C' := fun j => (base.corner j).filter q')
      hσ hτ B hσi hτi g hza hzs hz hzp hc
      (fun x => by simp only [endPair, endIso]; exact hu x) hC hs hy hf hn' hk x₁ x₂
    simp only [hidx] at h
    exact h

end LatticeConjectures.Modular
