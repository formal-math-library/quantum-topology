/-
The saddles of a cube of resolutions act on the labellings of the circles as edge maps.
-/
import Canon.Lemmas.FoamCategories.Sl2.CompositeCube
import Canon.Lemmas.FoamCategories.Sl2.CubeHom
import Canon.Lemmas.FoamCategories.Sl2.SmoothedWord
import Canon.Lemmas.Khovanov.MergeSplit

/-!
# Edges of a cube of resolutions

The dots on the lines between the blocks commute with the saddle at a crossing.  When the circles
of the resolutions are those of the smoothings of a diagram and every arc lies on a line, the
saddle therefore acts on the labellings as the edge map of the diagram at the crossing, up to a
sign.

## Main definitions

* `FoamCat.Sl2.lineDot`: a signed dot on a line between blocks.
* `FoamCat.Sl2.HasLines`: every arc of a diagram lies on a line between blocks.
* `FoamCat.Sl2.IsCircleLabelling`: coordinates of a resolution indexed by the circles of a state.

## Main results

* `FoamCat.Sl2.exists_sign_edge`: the map of chains of a saddle.
-/

open CategoryTheory PresentedBicategory Diagram Function KhovanovB.CubeCommutes

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {ℓ : Labels m} {w : List (Letter m)} {B B₁ B₂ : List (Block m)} {a : Step m}

/-- The smoothings of the crossings below the first `k` blocks. -/
def lowerBits (B : List (Block m)) (σ : ℕ → Bool) (k : ℕ) : ℕ → Bool :=
  fun n => σ (crossingCount (B.take k) + n)

/-- A resolution cut at a line. -/
theorem resolve_cut (B : List (Block m)) (σ : ℕ → Bool) (k : ℕ) :
    resolve B σ = resolve (B.take k) σ ++ resolve (B.drop k) (lowerBits B σ k) := by
  conv_lhs => rw [← List.take_append_drop k B]
  exact resolve_append _ _ _

/-- A resolution around one crossing. -/
theorem resolve_crossing (B₁ B₂ : List (Block m)) (a : Step m) (σ : ℕ → Bool) :
    resolve (B₁ ++ .crossing a :: B₂) σ = resolve B₁ σ ++
      ((Block.crossing a).web (σ (crossingCount B₁)) ++
        resolve B₂ fun n => σ (crossingCount B₁ + 1 + n)) := by
  rw [resolve_append]
  simp [resolve, crossingCount, Block.isCrossing, Nat.add_assoc]

/-- The signed dot on an upright of the line above the blocks from the `k`-th on. -/
def lineDot (ℓ : Labels m) (B : List (Block m)) (σ : ℕ → Bool) (k : ℕ) (ν : Labels m) (j : Fin m) :
    Cell m :=
  signedDot ℓ (resolve (B.take k) σ) (resolve (B.drop k) (lowerBits B σ k)) ν j

/-- **Dots on lines commute with a saddle.** -/
theorem lineDot_mul_foamCell {σ τ : ℕ → Bool} (hB : B = B₁ ++ .crossing a :: B₂)
    (hστ : ∀ n, n ≠ crossingCount B₁ → σ n = τ n) {lo hi : List (Rung m)} {π : Piece m lo hi}
    (hdom : π.dom = (Block.crossing a).web (σ (crossingCount B₁)))
    (hcod : π.cod = (Block.crossing a).web (τ (crossingCount B₁)))
    (hact : wordAct Rung.act π.dom
        (wordAct Rung.act (resolve B₂ fun n => σ (crossingCount B₁ + 1 + n)) (some ℓ)) =
      wordAct Rung.act π.cod
        (wordAct Rung.act (resolve B₂ fun n => σ (crossingCount B₁ + 1 + n)) (some ℓ)))
    (k : ℕ) (ν : Labels m) (j : Fin m) :
    lineDot ℓ B σ k ν j * foamCell (some ℓ) (resolve B₁ σ) π
        (resolve B₂ fun n => σ (crossingCount B₁ + 1 + n)) -
      foamCell (some ℓ) (resolve B₁ σ) π (resolve B₂ fun n => σ (crossingCount B₁ + 1 + n)) *
        lineDot ℓ B τ k ν j ∈ zeroIdeal (some ℓ) (resolve B σ) (resolve B τ) := by
  have hU : resolve B₁ τ = resolve B₁ σ := resolve_congr fun n hn => (hστ n (by omega)).symm
  have hV : (fun n => τ (crossingCount B₁ + 1 + n)) = fun n => σ (crossingCount B₁ + 1 + n) :=
    funext fun n => (hστ _ (by omega)).symm
  have eσ : resolve B σ = resolve B₁ σ ++ π.dom ++
      resolve B₂ fun n => σ (crossingCount B₁ + 1 + n) := by
    rw [hB, resolve_crossing, hdom, List.append_assoc]
  have eτ : resolve B τ = resolve B₁ σ ++ π.cod ++
      resolve B₂ fun n => σ (crossingCount B₁ + 1 + n) := by
    rw [hB, resolve_crossing, hcod, hU, hV, List.append_assoc]
  refine foamIdeal_le_zeroIdeal ?_
  rw [eσ, eτ]
  rcases Nat.lt_or_ge B₁.length k with hk | hk
  · -- below the crossing
    obtain ⟨i, rfl⟩ : ∃ i, k = B₁.length + 1 + i := ⟨k - B₁.length - 1, by omega⟩
    have ht : B.take (B₁.length + 1 + i) = B₁ ++ .crossing a :: B₂.take i := by
      rw [hB, List.take_append, List.take_of_length_le (by omega)]
      simp [show B₁.length + 1 + i - B₁.length = i + 1 by omega]
    have hd : B.drop (B₁.length + 1 + i) = B₂.drop i := by
      rw [hB, List.drop_append, List.drop_eq_nil_of_le (by omega)]
      simp [show B₁.length + 1 + i - B₁.length = i + 1 by omega]
    have hcount : ∀ ρ : ℕ → Bool, lowerBits B ρ (B₁.length + 1 + i) =
        lowerBits B₂ (fun n => ρ (crossingCount B₁ + 1 + n)) i := fun ρ => by
      funext n
      simp only [lowerBits, ht]
      congr 1
      simp [crossingCount, Block.isCrossing, List.countP_cons]
      omega
    simp only [lineDot, ht, hd, hcount, resolve_crossing, hU, hV, ← hdom, ← hcod]
    rw [resolve_cut B₂ (fun n => σ (crossingCount B₁ + 1 + n)) i]
    simp only [← List.append_assoc]
    exact signedDot_mul_foamCell_below
  · -- above the crossing
    have ht : B.take k = B₁.take k := by rw [hB, List.take_append_of_le_length hk]
    have hd : B.drop k = B₁.drop k ++ .crossing a :: B₂ := by
      rw [hB, List.drop_append_of_le_length hk]
    have hcount : ∀ n, crossingCount (B₁.take k) + (crossingCount (B₁.drop k) + n) =
        crossingCount B₁ + n := fun n => by
      rw [← Nat.add_assoc]
      congr 1
      conv_rhs => rw [← List.take_append_drop k B₁]
      exact List.countP_append.symm
    have htake : resolve (B₁.take k) τ = resolve (B₁.take k) σ := resolve_congr fun n hn => by
      have := hcount 0
      exact (hστ n (by omega)).symm
    have hdrop : resolve (B₁.drop k) (fun n => τ (crossingCount (B₁.take k) + n)) =
        resolve (B₁.drop k) (fun n => σ (crossingCount (B₁.take k) + n)) :=
      resolve_congr fun n hn => by
        have := hcount 0
        exact (hστ _ (by omega)).symm
    have hc₀ : crossingCount (B₁.take k) + crossingCount (B₁.drop k) = crossingCount B₁ := by
      simpa using hcount 0
    have hc₁ : ∀ (ρ : ℕ → Bool), (fun n => ρ (crossingCount (B₁.take k) +
        (crossingCount (B₁.drop k) + 1 + n))) = fun n => ρ (crossingCount B₁ + 1 + n) := fun ρ =>
      funext fun n => congrArg ρ (by omega)
    have hlow : ∀ ρ : ℕ → Bool,
        lowerBits B ρ k = fun n => ρ (crossingCount (B₁.take k) + n) := fun ρ => by
      funext n
      simp only [lowerBits, ht]
    simp only [lineDot, hlow, ht, hd, resolve_crossing, hc₀, hc₁, htake, hdrop, hV, ← hdom,
      ← hcod]
    rw [resolve_cut B₁ σ k]
    simp only [← List.append_assoc]
    exact signedDot_mul_foamCell_above hact

variable {D : PD}

/-- Every arc lies on a line between blocks, those through the darts `0` and `2` of a crossing on
the left upright below it and on the right upright above it. -/
structure HasLines (w : List (Letter m)) (ℓ : Labels m) (B : List (Block m)) (D : PD)
    (line : ℕ → Fin m → D.Edge) : Prop where
  /-- Every arc is on a line. -/
  surj : ∀ e, ∃ k, k ≤ B.length ∧ ∃ ν j,
    wordAct Letter.act (w.drop k) (some ℓ) = some ν ∧ ν j = 1 ∧ line k j = e
  /-- The arcs at a crossing. -/
  crossing : ∀ B₁ a B₂, B = B₁ ++ .crossing a :: B₂ → ∀ c : D.Crossing,
    crossingCount B₁ = c.val →
      line (B₁.length + 1) a.left = D.edgeOf (c, 0) ∧ line B₁.length a.right = D.edgeOf (c, 2)

/-- The coordinates of the colourings of the resolution of a state are indexed by its circles:
the pigment on an upright of a line is the coordinate of the circle of its arc. -/
def IsCircleLabelling (w : List (Letter m)) (ℓ : Labels m) (B : List (Block m))
    (line : ℕ → Fin m → D.Edge) (s : D.State) {n : ℕ}
    (ψ : LadderColourings ℓ (resolve B (stateBit s)) ≃ (Fin n → Bool))
    (e : D.Circle s ≃ Fin n) : Prop :=
  ∀ k, k ≤ B.length → ∀ ν j, wordAct Letter.act (w.drop k) (some ℓ) = some ν → ν j = 1 →
    ∀ x, regionAt (resolve (B.take k) (stateBit s)).length x true j =
      xor (checker ν j) (ψ x (e (D.circleOf s (line k j))))

/-- The dots on lines are variables of circles. -/
theorem IsCircleLabelling.isCircleVar_lineDot {line : ℕ → Fin m → D.Edge} {s : D.State} {n : ℕ}
    {ψ : LadderColourings ℓ (resolve B (stateBit s)) ≃ (Fin n → Bool)} {e : D.Circle s ≃ Fin n}
    (he : IsCircleLabelling w ℓ B line s ψ e) {K : Type*} [Field K] {x : Bool → K}
    (hs : x false + x true = 0) (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) (hB : Resolves ℓ w B) {k : ℕ}
    (hk : k ≤ B.length) {ν : Labels m} (hν : wordAct Letter.act (w.drop k) (some ℓ) = some ν)
    {j : Fin m} (hj : ν j = 1) :
    IsCircleVar x ψ (lineDot ℓ B (stateBit s) k ν j) (e (D.circleOf s (line k j))) :=
  isCircleVar_dot hs h02 (resolve_cut B (stateBit s) k)
    (((hB.drop k).wordAct_resolve _).trans hν) hj (he k hk ν j hν hj)

/-- The labels at a crossing block. -/
theorem Resolves.exists_labels (hB : Resolves ℓ w B) (h : B = B₁ ++ .crossing a :: B₂) :
    ∃ μ : Labels m, wordAct Letter.act (w.drop B₁.length) (some ℓ) = some μ ∧
      wordAct Letter.act (w.drop (B₁.length + 1)) (some ℓ) = some μ ∧
      (∀ σ, wordAct Rung.act (resolve B₂ σ) (some ℓ) = some μ) ∧ μ a.left = 1 ∧ μ a.right = 1 := by
  have h1 := hB.drop B₁.length
  rw [h, List.drop_left] at h1
  have h2 := hB.drop (B₁.length + 1)
  rw [h, List.drop_append, List.drop_eq_nil_of_le (Nat.le_succ _), Nat.add_sub_cancel_left] at h2
  generalize hw₁ : w.drop B₁.length = w₁ at h1
  cases h1 with
  | crossing h' hμ hl hr =>
    rename_i w₂ μ
    have hw₂ : w.drop (B₁.length + 1) = w₂ := by
      rw [← List.drop_drop, hw₁]
      rfl
    exact ⟨μ, by rw [wordAct_cons, hμ, crossing_act_eq_self hl hr], by rw [hw₂]; exact hμ,
      fun σ => (h'.wordAct_resolve σ).trans hμ, hl, hr⟩

/-- Circles with other names have the same merges and splits. -/
theorem mergeOrSplit_equiv {X A A' C C' : Type*} {f : X → A} {g : X → C} {p q : X}
    (h : MergeOrSplit f g p q) (e : A ≃ A') (e' : C ≃ C') :
    MergeOrSplit (e ∘ f) (e' ∘ g) p q := by
  simpa [MergeOrSplit, Refines] using h

/-- The two directions of an edge with its two resolutions. -/
theorem exists_signs_flip (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) (hB : Resolves ℓ w B)
    (hsplit : B = B₁ ++ .crossing a :: B₂) {line : ℕ → Fin m → D.Edge}
    (hline : HasLines w ℓ B D line) {c : D.Crossing} (hc : crossingCount B₁ = c.val)
    {u v : D.State} (huv : ∀ i, i ≠ c → u i = v i)
    (hu : (Block.crossing a).web (u c) = []) (hv : (Block.crossing a).web (v c) = iWord a)
    {nu nv : ℕ} {ψu : LadderColourings ℓ (resolve B (stateBit u)) ≃ (Fin nu → Bool)}
    {ψv : LadderColourings ℓ (resolve B (stateBit v)) ≃ (Fin nv → Bool)}
    {eu : D.Circle u ≃ Fin nu} {ev : D.Circle v ≃ Fin nv}
    (heu : IsCircleLabelling w ℓ B line u ψu eu) (hev : IsCircleLabelling w ℓ B line v ψv ev)
    {qu pu : Finset (Fin nu) → Cell m} {qv pv : Finset (Fin nv) → Cell m}
    (hqu : IsDottedCups Colouring.genericVar ψu qu pu)
    (hqv : IsDottedCups Colouring.genericVar ψv qv pv)
    (hms : MergeOrSplit (D.circleOf u) (D.circleOf v) (D.edgeOf (c, 0)) (D.edgeOf (c, 2))) :
    ∃ σ σ' : ℤˣ,
      (∀ F, stateCell qv ((σ : ℤ) • edgeLin (eu ∘ D.circleOf u) (ev ∘ D.circleOf v)
          (D.edgeOf (c, 0)) (D.edgeOf (c, 2)) F) - stateCell qu F *
        foamCell (some ℓ) (resolve B₁ (stateBit u)) (.create a.down)
          (resolve B₂ fun n => stateBit u (crossingCount B₁ + 1 + n)) ∈
        zeroIdeal (some ℓ) [] (resolve B (stateBit v))) ∧
      ∀ F, stateCell qu ((σ' : ℤ) • edgeLin (ev ∘ D.circleOf v) (eu ∘ D.circleOf u)
          (D.edgeOf (c, 0)) (D.edgeOf (c, 2)) F) - stateCell qv F *
        foamCell (some ℓ) (resolve B₁ (stateBit u)) (.annihilate a.down)
          (resolve B₂ fun n => stateBit u (crossingCount B₁ + 1 + n)) ∈
        zeroIdeal (some ℓ) [] (resolve B (stateBit u)) := by
  classical
  set k₀ := B₁.length
  set U := resolve B₁ (stateBit u)
  set V := resolve B₂ fun n => (stateBit u) (crossingCount B₁ + 1 + n)
  have hbit : ∀ s : D.State, stateBit s (crossingCount B₁) = s c := fun s => by
    rw [stateBit, dif_pos (hc ▸ c.isLt)]
    exact congrArg s (Fin.ext hc)
  have hagree : ∀ n, n ≠ crossingCount B₁ → (stateBit u) n = (stateBit v) n := fun n hn => by
    simp only [stateBit]
    split_ifs with h
    · exact huv ⟨n, h⟩ fun e => hn (by rw [hc, ← e])
    · rfl
  obtain ⟨μ, hμ₀, hμ₁, hμ, hl, hr⟩ := hB.exists_labels hsplit
  have hV : wordAct Rung.act V (some ℓ) = some μ := hμ _
  have hs : μ a.down.source = 1 := hl
  have ht : μ a.down.target = 1 := hr
  have eu' : resolve B (stateBit u) = U ++ V := by
    rw [hsplit, resolve_crossing, hbit, hu, List.nil_append]
  have ev' : resolve B (stateBit v) = U ++ iWord a ++ V := by
    rw [hsplit, resolve_crossing, hbit, hv, List.append_assoc,
      resolve_congr fun n hn => (hagree n (by omega)).symm,
      show (fun n => (stateBit v) (crossingCount B₁ + 1 + n)) =
        fun n => (stateBit u) (crossingCount B₁ + 1 + n) from
        funext fun n => (hagree _ (by omega)).symm]
  obtain ⟨hP, hQ⟩ := hline.crossing B₁ a B₂ hsplit c hc
  set P := D.edgeOf (c, 0)
  set Q := D.edgeOf (c, 2)
  have hPQ : P ≠ Q := fun e => hms.elim (fun h => h.1 (by rw [e])) fun h => h.1 (by rw [e])
  -- a position for every arc, those at the crossing next to it
  have hlen : k₀ + 1 ≤ B.length := by simp [hsplit, k₀]
  have hpos : ∀ e, ∃ (k : ℕ) (ν : Labels m) (j : Fin m), k ≤ B.length ∧
      wordAct Letter.act (w.drop k) (some ℓ) = some ν ∧ ν j = 1 ∧ line k j = e ∧
      (e = P → k = k₀ + 1 ∧ ν = μ ∧ j = a.left) ∧ (e = Q → k = k₀ ∧ ν = μ ∧ j = a.right) := by
    intro e
    by_cases h₁ : e = P
    · exact ⟨k₀ + 1, μ, a.left, hlen, hμ₁, hl, h₁ ▸ hP, fun _ => ⟨rfl, rfl, rfl⟩,
        fun h₂ => absurd (h₁.symm.trans h₂) hPQ⟩
    · by_cases h₂ : e = Q
      · exact ⟨k₀, μ, a.right, by omega, hμ₀, hr, h₂ ▸ hQ, fun h => absurd h h₁,
          fun _ => ⟨rfl, rfl, rfl⟩⟩
      · obtain ⟨k, hk, ν, j, hν, hj, he⟩ := hline.surj e
        exact ⟨k, ν, j, hk, hν, hj, he, fun h => absurd h h₁, fun h => absurd h h₂⟩
  choose K N J hK hN hJ hline' hPpos hQpos using hpos
  have hacts : wordAct Rung.act ([] : List (Rung m)) (wordAct Rung.act V (some ℓ)) =
      wordAct Rung.act (iWord a) (wordAct Rung.act V (some ℓ)) := by
    rw [hV, wordAct_iWord a hl hr]
    rfl
  have hcomm := fun e => lineDot_mul_foamCell (π := .create a.down) (ℓ := ℓ) hsplit hagree
    (by rw [hbit, hu]) (by rw [hbit, hv]; rfl) hacts (K e) (N e) (J e)
  have hcomm' := fun e => lineDot_mul_foamCell (π := .annihilate a.down) (ℓ := ℓ) hsplit
    (σ := (stateBit v)) (τ := (stateBit u)) (fun n hn => (hagree n hn).symm)
    (by rw [hbit, hv]; rfl) (by rw [hbit, hu])
    (by
      rw [show (fun n => (stateBit v) (crossingCount B₁ + 1 + n)) =
        fun n => (stateBit u) (crossingCount B₁ + 1 + n)
        from funext fun n => (hagree _ (by omega)).symm]
      exact hacts.symm) (K e) (N e) (J e)
  rw [show resolve B₁ (stateBit v) = U from resolve_congr fun n hn => (hagree n (by omega)).symm,
    show (fun n => (stateBit v) (crossingCount B₁ + 1 + n)) =
      fun n => (stateBit u) (crossingCount B₁ + 1 + n) from
      funext fun n => (hagree _ (by omega)).symm] at hcomm'
  obtain ⟨ε, hε⟩ := create_mul_annihilate_signedDot (U := U) hV hs ht
  have htake : B.take k₀ = B₁ ∧ B.take (k₀ + 1) = B₁ ++ [.crossing a] := by
    refine ⟨by simp [hsplit, k₀], ?_⟩
    rw [hsplit, List.take_append, List.take_of_length_le (by omega)]
    simp [k₀]
  have hdrop : B.drop k₀ = .crossing a :: B₂ ∧ B.drop (k₀ + 1) = B₂ := by
    refine ⟨by simp [hsplit, k₀], ?_⟩
    rw [hsplit, List.drop_append, List.drop_eq_nil_of_le (by omega)]
    simp [k₀]
  have hdP : lineDot ℓ B (stateBit u) (K P) (N P) (J P) = signedDot ℓ U V μ a.left := by
    obtain ⟨e₁, e₂, e₃⟩ := hPpos P rfl
    unfold lineDot lowerBits
    simp only [e₁, e₂, e₃, htake.2, hdrop.2]
    rw [show B₁ ++ [Block.crossing a] = B₁ ++ .crossing a :: [] from rfl, resolve_crossing, hbit,
      hu, show crossingCount (B₁ ++ [Block.crossing a]) = crossingCount B₁ + 1 by
        simp [crossingCount, Block.isCrossing, List.countP_append]]
    simp [resolve, U, V]
  have hdQ : lineDot ℓ B (stateBit u) (K Q) (N Q) (J Q) = signedDot ℓ U V μ a.right := by
    obtain ⟨e₁, e₂, e₃⟩ := hQpos Q rfl
    unfold lineDot lowerBits
    simp only [e₁, e₂, e₃, htake.1, hdrop.1]
    simp only [resolve, Nat.add_zero, hbit, hu, List.nil_append]
    simp [U, V, crossingCount, Block.isCrossing, Nat.add_assoc]
  have hmem := saddle_mem_cellsDeg (U := U) hV hs ht
  rw [← eu', show U ++ [Rung.single a.down, .single a.down.reverse] ++ V =
    resolve B (stateBit v) from ev'.symm] at hmem
  have hvar : ∀ (s : D.State) (n : ℕ) (ψ : LadderColourings ℓ (resolve B (stateBit s)) ≃
      (Fin n → Bool)) (e' : D.Circle s ≃ Fin n), IsCircleLabelling w ℓ B line s ψ e' → ∀ e,
      IsCircleVar Colouring.genericVar ψ (lineDot ℓ B (stateBit s) (K e) (N e) (J e))
        (e' (D.circleOf s e)) := fun s n ψ e' he e => by
    have := he.isCircleVar_lineDot Colouring.genericVar_add h02 hB (hK e) (hN e) (hJ e)
    rwa [hline' e] at this
  refine exists_signs_edgeFoam hqu hqv h02 hmem.1 hmem.2 (mergeOrSplit_equiv hms eu ev)
    (eu.surjective.comp (D.circleOf_surjective u)) (ev.surjective.comp (D.circleOf_surjective v))
    (d := fun e => lineDot ℓ B (stateBit u) (K e) (N e) (J e))
    (d' := fun e => lineDot ℓ B (stateBit v) (K e) (N e) (J e)) (hvar u nu ψu eu heu)
    (hvar v nv ψv ev hev) hcomm hcomm' ε ?_
  rw [hdP, hdQ, eu']
  exact foamIdeal_le_zeroIdeal hε

/-- **The saddle of an edge is the edge map up to a sign.** -/
theorem exists_sign_edge (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) (hB : Resolves ℓ w B)
    (hsplit : B = B₁ ++ .crossing a :: B₂) {line : ℕ → Fin m → D.Edge}
    (hline : HasLines w ℓ B D line) {c : D.Crossing} (hc : crossingCount B₁ = c.val)
    (hms : KhovanovB.IsMergeSplit D) {s : D.State} (hs : s c = false) {n n' : ℕ}
    {ψ : LadderColourings ℓ (resolve B (stateBit s)) ≃ (Fin n → Bool)}
    {ψ' : LadderColourings ℓ (resolve B (stateBit (update s c true))) ≃ (Fin n' → Bool)}
    {e : D.Circle s ≃ Fin n} {e' : D.Circle (update s c true) ≃ Fin n'}
    (he : IsCircleLabelling w ℓ B line s ψ e)
    (he' : IsCircleLabelling w ℓ B line (update s c true) ψ' e')
    {q p : Finset (Fin n) → Cell m} {q' p' : Finset (Fin n') → Cell m}
    (hq : IsDottedCups Colouring.genericVar ψ q p)
    (hq' : IsDottedCups Colouring.genericVar ψ' q' p') :
    ∃ σ : ℤˣ, ∀ F, stateCell q' ((σ : ℤ) • edgeLin (e ∘ D.circleOf s)
        (e' ∘ D.circleOf (update s c true)) (D.edgeOf (c, 0)) (D.edgeOf (c, 2)) F) -
      stateCell q F * saddle (some ℓ) (resolve B₁ (stateBit s)) a
        (resolve B₂ fun k => stateBit s (crossingCount B₁ + 1 + k)) ∈
      zeroIdeal (some ℓ) [] (resolve B (stateBit (update s c true))) := by
  have huv : ∀ i, i ≠ c → s i = update s c true i := fun i hi => (update_of_ne hi _ _).symm
  have hmos := hms.mergeOrSplit s _ c hs rfl
  by_cases ha : a.1 = 1
  · obtain ⟨σ, -, hσ, -⟩ := exists_signs_flip h02 hB hsplit hline hc huv
      (by simp [Block.web, hs, ha]) (by simp [Block.web, ha]) he he' hq hq' hmos
    exact ⟨σ, fun F => by rw [saddle, if_pos ha]; exact hσ F⟩
  · obtain ⟨-, σ, -, hσ⟩ := exists_signs_flip h02 hB hsplit hline hc
      (fun i hi => (huv i hi).symm) (by simp [Block.web, ha]) (by simp [Block.web, hs, ha]) he' he
      hq' hq hmos.symm
    refine ⟨σ, fun F => ?_⟩
    have h := hσ F
    have hne : ∀ k, k ≠ crossingCount B₁ →
        stateBit (update s c true) k = stateBit s k := fun k hk => by
      simp only [stateBit]
      split_ifs with h'
      · exact update_of_ne (fun h'' => hk (by rw [hc, ← h''])) _ _
      · rfl
    rw [resolve_congr (B := B₁) (σ' := stateBit s) fun k hk => hne k (by omega),
      show (fun k => stateBit (update s c true) (crossingCount B₁ + 1 + k)) =
        fun k => stateBit s (crossingCount B₁ + 1 + k) from funext fun k => hne _ (by omega)] at h
    rw [saddle, if_neg ha]
    exact h

end FoamCat.Sl2
