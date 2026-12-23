/-
Normal forms of the grid presentations of a knot for the block sum.
-/
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Grid.ClosedBraid
import Canon.Lemmas.Grid.EventBraidWord
import Canon.Lemmas.Grid.EventDiagram
import Canon.Lemmas.Grid.EventRank
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Grid.HalfTurn
import Canon.Lemmas.Grid.JumpMatrix
import Canon.Lemmas.Grid.Torsion.BlockSum
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Normal forms of grid presentations of a knot

A cyclic permutation of a grid diagram and the splitting of a column next to an `X` keep the knot
that the diagram presents: the first rotates the braid word or, after a half turn about the
diagonal, is such a rotation, and the second keeps the braid word.  Hence every knot has a
presentation with an `X` in the top right square, and one with `X`s in the bottom left and top
right squares and an `O` in the bottom right square, the normal forms of the block sum.

## Main results

* `Grid.Diagram.exists_presentsAt_of_isCyclicPermutation`: cyclic permutations keep the knot.
* `Grid.Diagram.PresentsAt.exists_split`: a column may be split next to its `X`.
* `Grid.Diagram.PresentsAt.exists_isBlockLeft`, `Grid.Diagram.PresentsAt.exists_isBlockRight`:
  the normal forms.
-/

open scoped Manifold

open Relation

namespace Grid

namespace Events

variable {H : Type*} [LinearOrder H]

/-- The letters of a jump to the same rank are none. -/
theorem letters_self (p : ℕ) : letters p p = [] := by
  simp [letters]

/-- The crossings of two lists of jumps, one after the other. -/
theorem finWord_append (s : ℕ) (v w : List (ℕ × Bool)) :
    finWord s (v ++ w) = finWord s v ++ finWord s w :=
  List.filterMap_append

/-- A new height immediately above the height that an event leaves carries no strand along a
valid list, and splitting the event there keeps the strands and the crossings. -/
theorem Valid.word_split {L₁ L₂ : List (H × H)} {x o h : H}
    (hv : Valid (L₁ ++ (x, o) :: L₂)) (hh : h ∉ (L₁ ++ (x, o) :: L₂).map Prod.fst)
    (hxh : x < h) (hadj : ∀ y ∈ (L₁ ++ (x, o) :: L₂).map Prod.fst, y ≤ x ∨ h < y) :
    strands (L₁ ++ (x, h) :: (h, o) :: L₂) = strands (L₁ ++ (x, o) :: L₂) ∧
      word (L₁ ++ (x, h) :: (h, o) :: L₂) = word (L₁ ++ (x, o) :: L₂) := by
  have hheight : ∀ y ∈ after (init (L₁ ++ (x, o) :: L₂)) L₁,
      y ∈ (L₁ ++ (x, o) :: L₂).map Prod.fst := by
    suffices key : ∀ (L : List (H × H)) (A : Finset H),
        (∀ y ∈ A, y ∈ (L₁ ++ (x, o) :: L₂).map Prod.fst) → L ⊆ L₁ ++ (x, o) :: L₂ →
          ∀ y ∈ after A L, y ∈ (L₁ ++ (x, o) :: L₂).map Prod.fst from
      key L₁ _ (fun y hy => List.mem_toFinset.1 (Finset.mem_filter.1 hy).1)
        (List.subset_append_left _ _)
    intro L
    induction L with
    | nil => exact fun A hA _ => hA
    | cons e L ih =>
      intro A hA hsub
      refine ih (step A e) (fun y hy => ?_) (List.subset_of_cons_subset hsub)
      rw [step, Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact (hv.2.2.1 _).2 (List.mem_map_of_mem (hsub List.mem_cons_self))
      · exact hA y (Finset.mem_of_mem_erase hy)
  have hr := hv.runs_init
  rw [runs_append] at hr
  obtain ⟨hr₁, hx, ho, hr₂⟩ := hr
  set B := after (init (L₁ ++ (x, o) :: L₂)) L₁ with hB
  have hhB : h ∉ B := fun hm => hh (hheight h hm)
  have hoh : o ≠ h := by
    rintro rfl
    exact hh ((hv.2.2.1 o).mpr (by simp))
  have herase : (step B (x, h)).erase h = B.erase x := by
    simp only [step]
    exact Finset.erase_insert fun hm => hhB (Finset.mem_of_mem_erase hm)
  have hstep : step (step B (x, h)) (h, o) = step B (x, o) := by
    simp only [step] at herase ⊢
    rw [herase]
  have hinit : init (L₁ ++ (x, h) :: (h, o) :: L₂) = init (L₁ ++ (x, o) :: L₂) := by
    refine (hv.split_fwd hh).init_eq_of_runs ?_ fun y hy => ?_
    · rw [runs_append]
      refine ⟨hr₁, hx, hhB, Finset.mem_insert_self _ _, ?_, by rw [hstep]; exact hr₂⟩
      simp only [step, Finset.mem_insert, not_or]
      exact ⟨hoh, fun hm => ho (Finset.mem_of_mem_erase hm)⟩
    · have := List.mem_toFinset.1 (Finset.mem_filter.1 hy).1
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at this ⊢
      tauto
  refine ⟨by rw [strands, strands, hinit], ?_⟩
  have hfh : (B.erase x).filter (· < h) = B.filter (· < x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase]
    refine ⟨fun ⟨⟨hyx, hy⟩, hyh⟩ => ⟨hy, ?_⟩, fun ⟨hy, hyx⟩ => ⟨⟨hyx.ne, hy⟩, hyx.trans hxh⟩⟩
    rcases hadj y (hheight y hy) with h' | h'
    · exact lt_of_le_of_ne h' hyx
    · exact absurd hyh (lt_asymm h')
  have hfh' : (step B (x, h)).filter (· < h) = (B.erase x).filter (· < h) := by
    simp [step, Finset.filter_insert]
  simp only [word, hinit, jw_append, jw, hstep, wordOf, List.flatMap_append, List.flatMap_cons,
    sym, herase, hfh', hfh, letters_self, List.nil_append, ← hB]

end Events

namespace Diagram

open Events

variable {n m : ℕ} {G : Diagram n}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Any column may be the marked column of a presentation of a knot. -/
theorem PresentsAt.column {c : Fin n} (h : G.PresentsAt ![c] K) (d : Fin n) :
    G.PresentsAt ![d] K := by
  have hb := h.bijective
  have hd : ∀ k, G.comp (![c] k) = G.comp (![d] k) := fun k => by
    obtain ⟨j, hj⟩ := hb.2 (G.comp (![d] k))
    rwa [Subsingleton.elim j k] at hj
  have hb' : Function.Bijective (G.comp ∘ ![d]) := by
    rw [show G.comp ∘ ![d] = G.comp ∘ ![c] from funext fun k => (hd k).symm]
    exact hb
  obtain ⟨K', hK'⟩ := G.exists_presentsAt hb'
  exact hK'.of_isotopic (hK'.isotopic_of_comp_eq h fun k => (hd k).symm)

/-- **A diagram with a Markov equivalent braid presents the same knot.** -/
theorem PresentsAt.exists_of_markovEquiv {G' : Diagram m} {c : Fin n} (h : G.PresentsAt ![c] K)
    (hM : Braid.MarkovEquiv
      ⟨G.braidStrands, Braid.BraidGroup.mk _ (FreeGroup.mk G.braidWord)⟩
      ⟨G'.braidStrands, Braid.BraidGroup.mk _ (FreeGroup.mk G'.braidWord)⟩) (d : Fin m) :
    G'.PresentsAt ![d] K := by
  suffices hP : G'.Presents K by
    obtain ⟨start, hs⟩ := presents_iff_exists_presentsAt.1 hP
    have he : ![start 0] = start := funext fun i => by
      rw [Subsingleton.elim i 0]
      rfl
    exact PresentsAt.column (he ▸ hs) d
  obtain ⟨L, hL, hiso⟩ := h
  obtain ⟨K', start', L', hL', hiso'⟩ := G'.exists_link_presents
  obtain ⟨C, hC, hLC⟩ := G.exists_isClosedBraid_isotopic L _ hL
  obtain ⟨C', hC', hLC'⟩ := G'.exists_isClosedBraid_isotopic L' _ hL'
  have hcl : Braid.IsClosure (Braid.BraidGroup.mk _ (FreeGroup.mk G.braidWord)) L :=
    ⟨G.braidWord, C, rfl, hC, hLC.symm⟩
  have hcl' : Braid.IsClosure (Braid.BraidGroup.mk _ (FreeGroup.mk G'.braidWord)) L' :=
    ⟨G'.braidWord, C', rfl, hC', hLC'.symm⟩
  obtain ⟨hk, heq⟩ := hM.exists_equivalent hcl hcl'
  have key : ∀ (k : ℕ) (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
      (start' : Fin k → Fin m), G'.IsGridLink L' start' → ∀ hk : 1 = k,
        (hk ▸ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k).Equivalent L' →
          G'.Presents K := by
    rintro k L' start' hL' rfl he
    have he' : L.Equivalent L' := he
    exact (show G'.Presents L'.toSphere from ⟨start', L', hL', Knot.Link.IsotopicB.refl _⟩)
      |>.of_equivalent ((Knot.Link.equivalent_toSphere_iff.2 he').symm.trans hiso.equivalent)
  exact key _ L' start' hL' hk heq

/-- The braid of a diagram, from the list of its columns. -/
theorem IsDiagOf.sigma_braid {E : List (ℝ × ℝ)} (h : G.IsDiagOf E) :
    (⟨G.braidStrands, Braid.BraidGroup.mk _ (FreeGroup.mk G.braidWord)⟩ :
        (k : ℕ) × Braid.BraidGroup k) =
      ⟨strands E, Braid.BraidGroup.mk _ (FreeGroup.mk (finWord (strands E) (word E)))⟩ := by
  rw [← h.braidLetters_eq, ← h.braidStrands_eq]
  rfl

/-- Moving the first columns to the end keeps the knot. -/
theorem PresentsAt.exists_columns {G' : Diagram n} {c : Fin n} (h : G.PresentsAt ![c] K)
    (b : Fin n) (hO : G'.O = G.O * finCycle b) (hX : G'.X = G.X * finCycle b) (d : Fin n) :
    G'.PresentsAt ![d] K := by
  set β : Fin n → ℝ := fun i => (i : ℕ) with hβ
  have hmono : StrictMono β := fun i j hij => by
    simp only [hβ, Nat.cast_lt]
    exact hij
  set E := G.eventsAt β with hE
  have hD : G.IsDiagOf E := ⟨β, hmono, rfl⟩
  have hD' : G'.IsDiagOf (E.drop b ++ E.take b) := by
    refine ⟨β, hmono, ?_⟩
    have hlen : E.length = n := by rw [hE, length_eventsAt]
    rw [← List.rotate_eq_drop_append_take (by omega)]
    refine List.ext_getElem (by simp [hlen]) fun k h₁ h₂ => ?_
    have hk : k < n := by simpa using h₂
    have hsum : (⟨(k + b) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = finCycle b ⟨k, hk⟩ := by
      rw [finCycle_apply]
      exact Fin.ext rfl
    simp only [List.getElem_rotate, List.getElem_ofFn, hO, hX, Equiv.Perm.mul_apply, hE,
      length_eventsAt]
    rw [getElem_eventsAt _ _ _ (Nat.mod_lt _ (by omega : 0 < n)), hsum]
  have hv := hD.valid
  rw [← List.take_append_drop b E] at hv
  refine h.exists_of_markovEquiv ?_ d
  rw [hD.sigma_braid, hD'.sigma_braid, hv.strands_rotate, List.take_append_drop]
  refine EqvGen.rel _ _ (Or.inl ⟨Braid.BraidGroup.mk _ (FreeGroup.mk
    (finWord (strands E) (wordOf (jw (init E) (E.take b))))), ?_⟩)
  have h1 : word E = wordOf (jw (init E) (E.take b)) ++
      wordOf (jw (after (init E) (E.take b)) (E.drop b)) := by
    have := jw_append (init E) (E.take b) (E.drop b)
    rw [List.take_append_drop] at this
    simp [word, this, wordOf]
  have h2 : word (E.drop b ++ E.take b) =
      wordOf (jw (after (init E) (E.take b)) (E.drop b)) ++
        wordOf (jw (init E) (E.take b)) := by
    rw [word, hv.jw_rotate, List.take_append_drop]
    simp [wordOf]
  simp only [h1, h2, finWord_append, ← FreeGroup.mul_mk, map_mul, inv_mul_cancel_left]

/-- **Cyclic permutations keep the knot.** -/
theorem exists_presentsAt_of_isCyclicPermutation {G' : Diagram n} {c : Fin n}
    (hG : G.IsCyclicPermutation G') (h : G.PresentsAt ![c] K) (d : Fin n) :
    G'.PresentsAt ![d] K := by
  obtain ⟨a, b, hO, hX⟩ := hG
  have : NeZero n := ⟨c.pos.ne'⟩
  have hneg : finCycle (-a) = (finCycle a)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left (Equiv.ext fun i => ?_)
    simp [Equiv.Perm.mul_apply, finCycle_apply]
  let G₁ : Diagram n :=
    ⟨G.O * finCycle b, G.X * finCycle b, fun i h => G.O_ne_X (finCycle b i) h⟩
  let G₂ : Diagram n :=
    ⟨G₁.halfTurn.O * finCycle (-a), G₁.halfTurn.X * finCycle (-a),
      fun i h => G₁.halfTurn.O_ne_X (finCycle (-a) i) h⟩
  have h₁ : G₁.PresentsAt ![c] K := h.exists_columns b rfl rfl c
  have h₁' : G₁.halfTurn.PresentsAt ![G₁.O c] K := by
    have := h₁.halfTurn
    rwa [show (fun k => G₁.O (![c] k)) = ![G₁.O c] from funext fun k => by
      rw [Subsingleton.elim k 0]; rfl] at this
  have h₂ : G₂.PresentsAt ![c] K := h₁'.exists_columns (-a) rfl rfl c
  have h₃ := h₂.halfTurn
  rw [show (fun k => G₂.O (![c] k)) = ![G₂.O c] from funext fun k => by
      rw [Subsingleton.elim k 0]; rfl] at h₃
  have he : G₂.halfTurn = G' := by
    refine Diagram.ext ?_ ?_
    · change (G₁.O⁻¹ * finCycle (-a))⁻¹ = G'.O
      rw [hO, hneg, mul_inv_rev, inv_inv, inv_inv, ← mul_assoc]
    · change (G₁.X⁻¹ * finCycle (-a))⁻¹ = G'.X
      rw [hX, hneg, mul_inv_rev, inv_inv, inv_inv, ← mul_assoc]
  rw [he] at h₃
  exact h₃.column d

/-- **Splitting a column next to its `X`.**  The new column and the column that is split are
adjacent, and the two new rows are adjacent, in the order `X`, `O`; there is one more column. -/
theorem PresentsAt.exists_split {c : Fin n} (h : G.PresentsAt ![c] K) :
    ∃ (k : ℕ) (D : Diagram k) (p q : Fin k), k = n + 1 ∧ (q : ℕ) = p + 1 ∧
      (D.O p : ℕ) = D.X p + 1 ∧ D.X q = D.O p ∧ D.PresentsAt ![p] K := by
  set β : Fin n → ℝ := fun i => (i : ℕ) with hβ
  have hmono : StrictMono β := fun i j hij => by
    simp only [hβ, Nat.cast_lt]
    exact hij
  set x : ℝ := β (G.X c)
  set E := G.eventsAt β with hE
  have hlen : E.length = n := by rw [hE, length_eventsAt]
  have hD : G.IsDiagOf E := ⟨β, hmono, rfl⟩
  set L₁ := E.take c
  set L₂ := E.drop (c + 1)
  have hsplit : E = L₁ ++ (x, β (G.O c)) :: L₂ := by
    rw [← getElem_eventsAt G β c c.isLt, List.cons_getElem_drop_succ,
      List.take_append_drop]
  have hmem : ∀ y ∈ E.map Prod.fst, ∃ i : Fin n, β i = y := fun y hy => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 he
    exact ⟨G.X j, rfl⟩
  have hgap : ∀ y ∈ E.map Prod.fst, y ≤ x ∨ x + 1 / 2 < y := fun y hy => by
    obtain ⟨i, rfl⟩ := hmem y hy
    rcases Nat.lt_or_ge (G.X c : ℕ) i with hi | hi
    · have : ((G.X c : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hi
      exact Or.inr (show ((G.X c : ℕ) : ℝ) + 1 / 2 < (i : ℕ) by linarith)
    · exact Or.inl (show ((i : ℕ) : ℝ) ≤ (G.X c : ℕ) by exact_mod_cast hi)
  have hv := hD.valid
  have hh : x + 1 / 2 ∉ E.map Prod.fst := fun hm => by
    rcases hgap _ hm with h1 | h1 <;> linarith
  rw [hsplit] at hv hh hgap
  obtain ⟨hs, hw⟩ := hv.word_split hh (by linarith) hgap
  have hv' := hv.split_fwd hh
  obtain ⟨E', hE'⟩ : ∃ E', E' = L₁ ++ (x, x + 1 / 2) :: (x + 1 / 2, β (G.O c)) :: L₂ := ⟨_, rfl⟩
  rw [← hE'] at hv' hs hw
  obtain ⟨D, hDd⟩ := hv'.exists_isDiagOf
  have hL₁ : L₁.length = c := by
    simp only [L₁, List.length_take, hlen]
    omega
  have hlt : (c : ℕ) + 1 < E'.length := by
    simp only [hE', List.length_append, List.length_cons, hL₁]
    omega
  obtain ⟨γ, hγ, hEγ⟩ := hDd
  set p : Fin E'.length := ⟨c, by omega⟩ with hp
  set q : Fin E'.length := ⟨c + 1, hlt⟩ with hq
  have hpe : (γ (D.X p), γ (D.O p)) = (x, x + 1 / 2) := by
    have h1 := getElem?_of_eq_ofFn hEγ p
    replace h1 := (congrArg (fun l : List (ℝ × ℝ) => l[(p : ℕ)]?) hE'.symm).trans h1
    simp only [hp] at h1
    rw [List.getElem?_append_right (by omega)] at h1
    simpa [hL₁, hp] using h1.symm
  have hqe : (γ (D.X q), γ (D.O q)) = (x + 1 / 2, β (G.O c)) := by
    have h1 := getElem?_of_eq_ofFn hEγ q
    replace h1 := (congrArg (fun l : List (ℝ × ℝ) => l[(q : ℕ)]?) hE'.symm).trans h1
    simp only [hq] at h1
    rw [List.getElem?_append_right (by omega)] at h1
    simpa [hL₁, hq] using h1.symm
  have hX := congrArg Prod.fst hpe
  have hO := congrArg Prod.snd hpe
  simp only at hX hO
  have hlt' : D.X p < D.O p := hγ.lt_iff_lt.1 (by rw [hX, hO]; linarith)
  refine ⟨_, D, p, q, ?_, rfl, ?_, hγ.injective ((congrArg Prod.fst hqe).trans hO.symm), ?_⟩
  · simp only [hE', List.length_append, List.length_cons, hL₁, L₂, List.length_drop, hlen]
    omega
  · by_contra hne
    have hr : (D.X p : ℕ) + 1 < D.O p := by
      have := Fin.lt_def.1 hlt'
      omega
    set r : Fin E'.length := ⟨D.X p + 1, by have := (D.O p).isLt; omega⟩ with hr'
    have h1 : x < γ r := hX ▸ hγ (Fin.lt_def.2 (by simp [hr']))
    have h2 : γ r < x + 1 / 2 := hO ▸ hγ (Fin.lt_def.2 hr)
    have hm : γ r ∈ E'.map Prod.fst :=
      List.mem_map.2 ⟨(γ (D.X (D.X.symm r)), γ (D.O (D.X.symm r))),
        List.mem_of_getElem? (getElem?_of_eq_ofFn hEγ (D.X.symm r)), by simp⟩
    have hm' : γ r = x + 1 / 2 ∨ γ r ∈ (L₁ ++ (x, β (G.O c)) :: L₂).map Prod.fst := by
      have hm' := (congrArg (fun l => γ r ∈ List.map Prod.fst l) hE').mp hm
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hm' ⊢
      tauto
    rcases hm' with e | e
    · linarith
    · rcases hgap _ e with h3 | h3 <;> linarith
  · refine h.exists_of_markovEquiv ?_ p
    rw [hD.sigma_braid, (show D.IsDiagOf E' from ⟨γ, hγ, hEγ⟩).sigma_braid, hs, hw, ← hsplit]

/-- **Every knot has a presentation with an `X` in the top right square.** -/
theorem PresentsAt.exists_isBlockLeft {c : Fin n} (h : G.PresentsAt ![c] K) :
    ∃ (o : ℕ) (G₁ : Diagram (o + 1)) (c₁ : Fin (o + 1)),
      G₁.IsBlockLeft ∧ G₁.PresentsAt ![c₁] K := by
  obtain ⟨o, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero c.pos.ne'
  set b : Fin (o + 1) := G.X.symm (Fin.last o) - Fin.last o
  let G₁ : Diagram (o + 1) :=
    ⟨G.O * finCycle b, G.X * finCycle b, fun i h => G.O_ne_X (finCycle b i) h⟩
  refine ⟨o, G₁, c, ?_, h.exists_columns b rfl rfl c⟩
  simp [IsBlockLeft, G₁, b, finCycle_apply]

/-- **Every knot has a presentation with `X`s in the bottom left and top right squares and an
`O` in the bottom right square.** -/
theorem PresentsAt.exists_isBlockRight {c : Fin n} (h : G.PresentsAt ![c] K) :
    ∃ (G₂ : Diagram (n + 1)) (c₂ : Fin (n + 1)),
      G₂.IsBlockRight ∧ G₂.PresentsAt ![c₂] K := by
  obtain ⟨_, D, p, q, rfl, hq, hOX, hXq, hD⟩ := h.exists_split
  have hq' : q = p + 1 := by
    apply Fin.ext
    have := q.isLt
    rw [Fin.val_add_one_of_lt (Fin.lt_def.2 (by simp; omega))]
    exact hq
  have hO' : D.O p = D.X p + 1 := by
    apply Fin.ext
    have := (D.O p).isLt
    rw [Fin.val_add_one_of_lt (Fin.lt_def.2 (by simp; omega))]
    exact hOX
  let G₂ : Diagram (n + 1) :=
    ⟨finCycle (-D.O p) * D.O * finCycle q, finCycle (-D.O p) * D.X * finCycle q,
      fun i h => D.O_ne_X (finCycle q i) ((finCycle (-D.O p)).injective h)⟩
  refine ⟨G₂, p, ⟨?_, ?_, ?_⟩,
    exists_presentsAt_of_isCyclicPermutation ⟨-D.O p, q, rfl, rfl⟩ hD p⟩
  · simp [G₂, finCycle_apply, hXq]
  all_goals
    have hlast : Fin.last n + q = p := by
      rw [hq', ← add_left_comm, Fin.last_add_one, add_zero]
    simp [G₂, finCycle_apply, hlast]
  rw [hO']
  rw [eq_neg_of_add_eq_zero_left (Fin.last_add_one n)]
  abel

end Diagram

end Grid
