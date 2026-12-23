/-
Readings of the words of cables.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CableLabels
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.LabelledReading

/-!
# The words of cables read as codes

If the arcs of a code are named on the parallels of a framed link at every level of its diagram, the
word of the cable reads as the code.  The same holds if two neighbouring parallels are cut open at
the marked point of their component and turn back there.

## Main results

* `FoamCat.exists_wordReading_cable`: the word of a cable.
* `FoamCat.exists_wordReading_turned`: the word with a cap and a cup at the marked point.
-/

open Canon (LinkDiagram)
open Diagram.Layered

namespace FoamCat

variable {r : ℕ}

/-- The word of the cable with `μ s` parallels of the segment `s`. -/
def cableWord (ls : List (TangleLayer r)) (μ : ℕ × ℕ → ℕ) : List PlanarPiece :=
  (cabledLayers ls μ).flatten.map PlanarPiece.ofLayer

/-- The level of that word below the layer number `j`. -/
def cableLevel (ls : List (TangleLayer r)) (μ : ℕ × ℕ → ℕ) (j : ℕ) : ℕ :=
  (((cabledLayers ls μ).take j).map List.length).sum

variable (T : FramedTangle r [] []) (m : Fin r → ℕ) {D : LinkDiagram}

/-- Every crossing of the code is one of the crossings `x j a b` of parallels in the layers. -/
def NamesCrossings (x : ℕ → ℕ → ℕ → Option (Fin D.numCrossings)) : Prop :=
  (∀ c, ∃! p : ℕ × ℕ × ℕ, x p.1 p.2.1 p.2.2 = some c) ∧
    ∀ j a b c, x j a b = some c → ∃ p y₁ y₂ o q,
      T.layers[j]? = some (p, .inr (.inr (.inr (y₁, y₂, o))), q) ∧ a < cableBase m y₁.1 ∧
        b < cableBase m y₂.1

/-- The words of the cabled layers. -/
theorem map_ofLayer_cabledLayers (ls : List (TangleLayer r)) :
    (cabledLayers ls (segmentBase ls m)).map (List.map PlanarPiece.ofLayer) =
      ls.map (layerBlock (cableBase m)) := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  have hj : j < ls.length := by simpa using hj
  simp only [List.getElem_map, List.getElem_zipWith, List.getElem_range]
  refine map_ofLayer_cableLayer (cableBase m) _ _ 0 fun s σ hσ => ?_
  have h := congrArg (·[s]?) ((map_strand_layerSegments ls[j] 0).trans
    (map_strand_layerSegments ls[j] j).symm)
  simp only [List.getElem?_map, hσ, Option.map_some] at h
  obtain ⟨τ, hτ, h⟩ := Option.map_eq_some_iff.1 h.symm
  simp [length_parallelStrands, segmentBase, segmentAt, hj, hσ, hτ, h]

theorem cableWord_eq (ls : List (TangleLayer r)) :
    cableWord ls (segmentBase ls m) = (ls.map (layerBlock (cableBase m))).flatten := by
  rw [← map_ofLayer_cabledLayers, ← List.map_flatten, cableWord]

/-- A cable without parallels is empty. -/
theorem cableWord_eq_nil {m : Fin r → ℕ} (hm : ∀ i, m i = 0) :
    cableWord T.layers (segmentBase T.layers m) = [] := by
  have h {j : ℕ} {y : TangleStrand r} (hy : y ∈ levelWord [] T.layers j) : cableBase m y.1 = 0 := by
    obtain ⟨s, hs⟩ := List.mem_iff_getElem?.1 hy
    obtain ⟨i, hi⟩ := exists_name_of_strand hs
    rw [hi, cableBase, hm]
  rw [cableWord_eq, List.flatten_eq_nil_iff, List.forall_mem_map]
  intro l hl
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl
  have hdom := (levelWord_eq T.isPath).1 j l hj
  have hcod : levelWord [] T.layers (j + 1) = l.cod TangleStrand.reverse PEmpty.elim := by
    rw [levelWord, hj, Option.elim_some]
  obtain ⟨p, f | y | y | ⟨y₁, y₂, o⟩, q⟩ := l
  · exact f.elim
  · rw [layerBlock, cabledPiece, h (j := j) (y := y) (by simp [hdom, Layer.dom, Piece.dom])]
    rfl
  · rw [layerBlock, cabledPiece, h (j := j + 1) (y := y) (by simp [hcod, Layer.cod, Piece.cod])]
    rfl
  · rw [layerBlock, cabledPiece, h (j := j) (y := y₁) (by simp [hdom, Layer.dom, Piece.dom])]
    rfl

theorem cableLevel_eq (ls : List (TangleLayer r)) (j : ℕ) :
    cableLevel ls (segmentBase ls m) j = blockLevel (ls.map (layerBlock (cableBase m))) j := by
  rw [← map_ofLayer_cabledLayers, blockLevel, cableLevel, List.length_flatten, ← List.map_take]
  simp only [List.map_map, Function.comp_def, List.length_map]

variable {T m} {x : ℕ → ℕ → ℕ → Option (Fin D.numCrossings)} {slot : Fin D.numCrossings → Fin 4}
  {j₀ : ℕ} {J : List PlanarPiece}

/-- The places of the crossings in the word. -/
theorem NamesCrossings.exists_piece (hx : NamesCrossings T m x) (j₀ : ℕ) (J : List PlanarPiece) :
    ∃ piece : Fin D.numCrossings → ℕ, Function.Injective piece ∧
      (∀ c, ∃ i o, (turnedBlocks T m j₀ J).flatten[piece c]? = some (.cross i o)) ∧
      ∀ j a b c p y₁ y₂ o q, T.layers[j]? = some (p, .inr (.inr (.inr (y₁, y₂, o))), q) →
        x j a b = some c → piece c = blockLevel (turnedBlocks T m j₀ J) (blockNumber j₀ j) +
          ((cableBase m y₁.1 - 1 - a) * cableBase m y₂.1 + b) := by
  have h (c : Fin D.numCrossings) : ∃ j a b p y₁ y₂ o q, x j a b = some c ∧
      T.layers[j]? = some (p, .inr (.inr (.inr (y₁, y₂, o))), q) ∧ a < cableBase m y₁.1 ∧
        b < cableBase m y₂.1 := by
    obtain ⟨⟨j, a, b⟩, h, -⟩ := hx.1 c
    obtain ⟨p, y₁, y₂, o, q, h'⟩ := hx.2 j a b c h
    exact ⟨j, a, b, p, y₁, y₂, o, q, h, h'⟩
  choose j a b p y₁ y₂ o q hc hl ha hb using h
  have hk (c : Fin D.numCrossings) : (cableBase m (y₁ c).1 - 1 - a c) * cableBase m (y₂ c).1 + b c <
      (layerBlock (cableBase m) (p c, .inr (.inr (.inr (y₁ c, y₂ c, o c))), q c)).length := by
    simp only [layerBlock, cabledPiece, List.length_map, length_grid]
    have := hb c
    have := Nat.mul_le_mul_right (cableBase m (y₂ c).1)
      (show cableBase m (y₁ c).1 - 1 - a c + 1 ≤ cableBase m (y₁ c).1 by have := ha c; omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hlt (c c' : Fin D.numCrossings) (h : blockLevel (turnedBlocks T m j₀ J)
      (blockNumber j₀ (j c)) + ((cableBase m (y₁ c).1 - 1 - a c) * cableBase m (y₂ c).1 + b c) =
        blockLevel (turnedBlocks T m j₀ J) (blockNumber j₀ (j c')) +
          ((cableBase m (y₁ c').1 - 1 - a c') * cableBase m (y₂ c').1 + b c')) : j c' ≤ j c := by
    by_contra hj
    have h₁ := blockLevel_mono (turnedBlocks T m j₀ J)
      (show blockNumber j₀ (j c) + 1 ≤ blockNumber j₀ (j c') by
        simp only [blockNumber]; split_ifs <;> omega)
    rw [blockLevel_succ (getElem?_turnedBlocks (hl c))] at h₁
    have := hk c
    omega
  refine ⟨fun c => blockLevel (turnedBlocks T m j₀ J) (blockNumber j₀ (j c)) +
    ((cableBase m (y₁ c).1 - 1 - a c) * cableBase m (y₂ c).1 + b c), fun c c' h => ?_, fun c => ?_,
    fun j' a' b' c p' y₁' y₂' o' q' hl' hc' => ?_⟩
  · have hj := (hlt c' c h.symm).antisymm (hlt c c' h)
    have e := hl c
    rw [hj, hl c'] at e
    obtain ⟨-, ⟨h₁, h₂, -⟩, -⟩ : p c' = p c ∧ (y₁ c' = y₁ c ∧ y₂ c' = y₂ c ∧ o c' = o c) ∧
        q c' = q c := by simpa using e
    dsimp only at h
    rw [hj, h₁, h₂, Nat.add_right_inj] at h
    have hb' : b c = b c' := by
      have := congrArg (· % cableBase m (y₂ c).1) h
      rwa [Nat.mul_add_mod_of_lt (hb c), Nat.mul_add_mod_of_lt (h₂ ▸ hb c')] at this
    rw [hb', Nat.add_left_inj, Nat.mul_left_inj (Nat.ne_zero_of_lt (hb c))] at h
    have ha' : a c = a c' := by
      have := ha c
      have := h₁ ▸ ha c'
      omega
    exact Option.some_injective _ ((hc c).symm.trans (by rw [hj, ha', hb', hc c']))
  · have hB := getElem?_turnedBlocks (m := m) (j₀ := j₀) (J := J) (hl c)
    rw [getElem?_flatten_blockLevel hB (hk c), List.getElem?_eq_getElem (hk c)]
    obtain ⟨g, hg, e⟩ := List.mem_map.1 (List.getElem_mem (hk c))
    obtain ⟨i, rfl⟩ := eq_cross_of_mem_grid hg
    exact ⟨_, _, congrArg some e.symm⟩
  · obtain ⟨rfl, rfl, rfl⟩ : j c = j' ∧ a c = a' ∧ b c = b' := by
      simpa using (hx.1 c).unique (y₁ := (j c, a c, b c)) (y₂ := (j', a', b')) (hc c) hc'
    obtain ⟨-, ⟨rfl, rfl, -⟩, -⟩ : p c = p' ∧ (y₁ c = y₁' ∧ y₂ c = y₂' ∧ o c = o') ∧ q c = q' := by
      simpa using (hl c).symm.trans hl'
    rfl

/-- **The word of a cable, with a further word at a level, reads as a code** whose arcs are named on
the parallels below and above this level. -/
theorem exists_wordReading_turnedBlocks (M : TangleMarking T) (hj₀ : j₀ ≤ T.layers.length)
    {f : Fin r → ℕ → ℕ} (hJ : IsTurnedName T m M j₀ J f) (below above : ℕ → List (List (CodeArc D)))
    (name : CodeArc D → Fin r × ℕ)
    (hname : ∀ c s, name (codeArc D (.inl (c, s + 2))) = name (codeArc D (.inl (c, s))))
    (hlen : ∀ j ≤ T.layers.length,
      (below j).map List.length = (levelWord [] T.layers j).map (fun y => cableBase m y.1) ∧
        (above j).map List.length = (levelWord [] T.layers j).map fun y => cableBase m y.1)
    (hlayer : ∀ j l, T.layers[j]? = some l → LayerReads D l (above j) (below (j + 1)) (x j) slot)
    (hoff : ∀ j ≠ j₀, below j = above j)
    (hturn : ∀ cr, Labels cr J (below j₀).flatten (above j₀).flatten) (hx : NamesCrossings T m x)
    (hfree : ∀ k, ∃ j ≤ T.layers.length,
      codeArc D (.inr k) ∈ (below j).flatten ++ (above j).flatten)
    (hline : ∀ (j s a : ℕ) (E : List (CodeArc D)) (e : CodeArc D) (i : Fin r) (up : Bool),
      j ≤ T.layers.length → (levelWord [] T.layers j)[s]? = some (some i, up) →
      ((below j)[s]? = some E ∨ (above j)[s]? = some E) → E[a]? = some e →
      name e = (i, f i (laneIndex (m i) up a))) :
    ∃ R : WordReading (turnedBlocks T m j₀ J).flatten D, R.slot = slot ∧
      (∀ j ≤ T.layers.length, ∀ (a : ℕ) (e : CodeArc D) q,
        ((below j).flatten[a]? = some e → (R.LiesOn (blockLevel (turnedBlocks T m j₀ J)
          (blockNumber (j₀ + 1) j), a) q ↔ codeArc D q = e)) ∧
        ((above j).flatten[a]? = some e → (R.LiesOn (blockLevel (turnedBlocks T m j₀ J)
          (blockNumber j₀ j), a) q ↔ codeArc D q = e))) ∧
      ∀ j a b c p y₁ y₂ o q, T.layers[j]? = some (p, .inr (.inr (.inr (y₁, y₂, o))), q) →
        x j a b = some c → R.piece c = blockLevel (turnedBlocks T m j₀ J) (blockNumber j₀ j) +
          ((cableBase m y₁.1 - 1 - a) * cableBase m y₂.1 + b) := by
  -- the arcs between the blocks
  let Y (n : ℕ) : List (CodeArc D) :=
    if n ≤ j₀ then (below n).flatten else (above (n - 1)).flatten
  have hbelow : ∀ j, Y (blockNumber (j₀ + 1) j) = (below j).flatten := fun j => by
    rcases Nat.lt_or_ge j (j₀ + 1) with h | h
    · simp [Y, blockNumber, h, Nat.le_of_lt_succ h]
    · simp [Y, blockNumber, not_lt.2 h, hoff j (by omega), show ¬ j + 1 ≤ j₀ by omega]
  have habove : ∀ j, Y (blockNumber j₀ j) = (above j).flatten := fun j => by
    rcases Nat.lt_or_ge j j₀ with h | h
    · simp [Y, blockNumber, h, h.le, hoff j h.ne]
    · simp [Y, blockNumber, not_lt.2 h, show ¬ j + 1 ≤ j₀ by omega]
  obtain ⟨piece, hinj, hpiece, hnum⟩ := hx.exists_piece j₀ J
  obtain ⟨L, hL, hLY⟩ := exists_isLabelled_flatten (turnedBlocks T m j₀ J)
    (fun l o e => ∃ c, piece c = l ∧ IsCornered D c (slot c) o e) Y fun n b hb => by
      rcases cases_turnedBlocks hb with ⟨rfl, rfl⟩ | ⟨j, l, hj, rfl, rfl⟩
      · simpa [Y] using hturn _
      · have hj' := (List.getElem?_eq_some_iff.1 hj).1
        rw [habove, ← blockNumber_succ, hbelow]
        refine (hlayer j l hj).labels (μ := cableBase m)
          (by rw [(hlen j hj'.le).2, (levelWord_eq T.isPath).1 _ _ hj])
          (by rw [(hlen (j + 1) hj').1, levelWord, hj, Option.elim_some])
          fun p y₁ y₂ o q hl a _ b _ c e hc he => ⟨c, ?_, he⟩
        subst hl
        exact hnum j a b c p y₁ y₂ o q hj hc
  have hn : ∀ j ≤ T.layers.length, ∀ n, n = blockNumber j₀ j ∨ n = blockNumber (j₀ + 1) j →
      n ≤ (turnedBlocks T m j₀ J).length := by
    rintro j hj _ (rfl | rfl) <;>
      simp only [blockNumber, turnedBlocks, List.length_insertIdx, List.length_map, hj₀,
        if_true] <;>
      split_ifs <;> omega
  have hLbelow : ∀ j ≤ T.layers.length,
      L (blockLevel (turnedBlocks T m j₀ J) (blockNumber (j₀ + 1) j)) = (below j).flatten :=
    fun j hj => (hLY _ (hn j hj _ (Or.inr rfl))).trans (hbelow j)
  have hLabove : ∀ j ≤ T.layers.length,
      L (blockLevel (turnedBlocks T m j₀ J) (blockNumber j₀ j)) = (above j).flatten :=
    fun j hj => (hLY _ (hn j hj _ (Or.inl rfl))).trans (habove j)
  -- the names of the arcs at a level
  have hnames : ∀ j ≤ T.layers.length, ∀ F, F = below j ∨ F = above j →
      F.flatten.map name = (levelWord [] T.layers j).flatMap (parallelNames m f) := by
    intro j hj F hF
    have h : F.map List.length = (levelWord [] T.layers j).map fun y => cableBase m y.1 := by
      rcases hF with rfl | rfl
      exacts [(hlen j hj).1, (hlen j hj).2]
    rw [List.map_flatten, List.flatMap_def]
    refine congrArg List.flatten (List.ext_getElem (by simpa using congrArg List.length h)
      fun s h₁ h₂ => ?_)
    simp only [List.length_map] at h₁ h₂
    obtain ⟨i, hi⟩ := exists_name_of_strand (List.getElem?_eq_getElem h₂)
    have hs : (levelWord [] T.layers j)[s]? = some (some i, (levelWord [] T.layers j)[s].2) := by
      rw [List.getElem?_eq_getElem h₂, ← hi]
    have hm : F[s].length = m i := by
      have h := congrArg (·[s]?) h
      simpa [h₁, hs, cableBase] using h
    simp only [List.getElem_map, parallelNames, hi, Option.elim_some]
    refine List.ext_getElem (by simp [hm]) fun a h₃ _ => ?_
    rw [List.length_map] at h₃
    simp only [List.getElem_map, List.getElem_range]
    refine hline j s a F[s] _ i _ hj hs ?_ (List.getElem?_eq_getElem h₃)
    rw [← List.getElem?_eq_getElem h₁]
    exact hF.imp (fun h => by rw [h]) fun h => by rw [h]
  have h₀ : L 0 = [] := by
    have h := hLbelow 0 (Nat.zero_le _)
    have h' := (hlen 0 (Nat.zero_le _)).1
    simp only [levelWord, List.map_nil, List.map_eq_nil_iff] at h'
    simpa [blockNumber, blockLevel, h'] using h
  have hfree' : ∀ k, ∃ l ≤ (turnedBlocks T m j₀ J).flatten.length, codeArc D (.inr k) ∈ L l := by
    intro k
    obtain ⟨j, hj, h⟩ := hfree k
    rcases List.mem_append.1 h with h | h
    · exact ⟨_, blockLevel_le _ _, hLbelow j hj ▸ h⟩
    · exact ⟨_, blockLevel_le _ _, hLabove j hj ▸ h⟩
  obtain ⟨R, hR, rfl, hs⟩ := exists_wordReading_of_isLabelled piece hinj slot hL h₀ hpiece hfree'
    name hname fun Λ hΛ hΛ' l l' y y' hl hl' hy hy' h => by
      rw [eq_of_parallelName M hj₀ hJ hΛ (fun j hj n hn => ?_) hl hl' hy hy' h]
      · exact id
      · rw [hΛ']
        rcases hn with rfl | rfl
        · rw [hLabove j hj, hnames j hj _ (Or.inr rfl)]
        · rw [hLbelow j hj, hnames j hj _ (Or.inl rfl)]
  refine ⟨R, hs, fun j hj a e q => ⟨fun h => ?_, fun h => ?_⟩, hnum⟩
  · rw [hR, hLbelow j hj, h, Option.some.injEq, eq_comm]
  · rw [hR, hLabove j hj, h, Option.some.injEq, eq_comm]

variable (T m)

/-- **The word of a cable reads as a code** whose arcs are named on the parallels, in `line j` on
those at the level `j`, if different parallels lie on different components. -/
theorem exists_wordReading_cable
    (line : ℕ → List (List (CodeArc D))) (x : ℕ → ℕ → ℕ → Option (Fin D.numCrossings))
    (slot : Fin D.numCrossings → Fin 4) (name : CodeArc D → Fin r × ℕ)
    (hname : ∀ c s, name (codeArc D (.inl (c, s + 2))) = name (codeArc D (.inl (c, s))))
    (hlen : ∀ j ≤ T.layers.length,
      (line j).map List.length = (levelWord [] T.layers j).map fun y => cableBase m y.1)
    (hlayer : ∀ j l, T.layers[j]? = some l → LayerReads D l (line j) (line (j + 1)) (x j) slot)
    (hx : NamesCrossings T m x)
    (hfree : ∀ k, ∃ j ≤ T.layers.length, codeArc D (.inr k) ∈ (line j).flatten)
    (hline : ∀ (j s a : ℕ) (E : List (CodeArc D)) (e : CodeArc D) (i : Fin r) (up : Bool),
      j ≤ T.layers.length → (levelWord [] T.layers j)[s]? = some (some i, up) →
      (line j)[s]? = some E → E[a]? = some e → name e = (i, laneIndex (m i) up a)) :
    ∃ R : WordReading (cableWord T.layers (segmentBase T.layers m)) D, R.slot = slot ∧
      (∀ (j a : ℕ) (e : CodeArc D), j ≤ T.layers.length → (line j).flatten[a]? = some e →
        ∀ q, R.LiesOn (cableLevel T.layers (segmentBase T.layers m) j, a) q ↔ codeArc D q = e) ∧
      ∀ j a b c p y₁ y₂ o q, T.layers[j]? = some (p, .inr (.inr (.inr (y₁, y₂, o))), q) →
        x j a b = some c → R.piece c = cableLevel T.layers (segmentBase T.layers m) j +
          (cableBase m y₁.1 - 1 - a) * cableBase m y₂.1 + b := by
  obtain ⟨M⟩ := T.nonempty_marking
  obtain ⟨R, hs, hR, hR'⟩ := exists_wordReading_turnedBlocks (j₀ := 0) (J := [])
    (f := fun _ a => a) M (Nat.zero_le _) (Or.inl ⟨rfl, fun _ _ => rfl⟩) line line name hname
    (fun j hj => ⟨hlen j hj, hlen j hj⟩) hlayer (fun _ _ => rfl) (fun _ => labels_nil.2 rfl) hx
    (fun k => by simpa using hfree k) fun j s a E e i up hj hs h he =>
      hline j s a E e i up hj hs (or_self_iff.1 h) he
  have hl (j : ℕ) : blockLevel (turnedBlocks T m 0 []) (blockNumber 0 j) =
      cableLevel T.layers (segmentBase T.layers m) j := by
    rw [cableLevel_eq, turnedBlocks, blockLevel_insertIdx _ _ (Nat.zero_le _)]
    simp
  simp only [hl, ← Nat.add_assoc] at hR hR'
  rw [cableWord_eq]
  exact ⟨R, hs, fun j a e hj h q => (hR j hj a e q).2 h, hR'⟩

/-- **The word with a cap and a cup at the marked point** of the component `i₀`, by which its
parallels `g` and `g + 1` turn back there, reads as a code whose arcs are named in `below j` and
`above j` on the parallels below and above these turnbacks. -/
theorem exists_wordReading_turned (M : TangleMarking T) (i₀ : Fin r) (g : ℕ) (hg : g + 1 < m i₀)
    (below above : ℕ → List (List (CodeArc D))) (x : ℕ → ℕ → ℕ → Option (Fin D.numCrossings))
    (slot : Fin D.numCrossings → Fin 4) (name : CodeArc D → Fin r × ℕ)
    (hname : ∀ c s, name (codeArc D (.inl (c, s + 2))) = name (codeArc D (.inl (c, s))))
    (hlen : ∀ j ≤ T.layers.length,
      (below j).map List.length = (levelWord [] T.layers j).map (fun y => cableBase m y.1) ∧
        (above j).map List.length = (levelWord [] T.layers j).map fun y => cableBase m y.1)
    (hlayer : ∀ j l, T.layers[j]? = some l → LayerReads D l (above j) (below (j + 1)) (x j) slot)
    (hoff : ∀ j s, (j, s) ≠ M.point i₀ → (below j)[s]? = (above j)[s]?)
    (up : Bool) (hup : (levelWord [] T.layers (M.point i₀).1)[(M.point i₀).2]? = some (some i₀, up))
    (hturn : ∃ U V e e', U.length = (if up then g else m i₀ - 2 - g) ∧
      (below (M.point i₀).1)[(M.point i₀).2]? = some (U ++ [e, e] ++ V) ∧
      (above (M.point i₀).1)[(M.point i₀).2]? = some (U ++ [e', e'] ++ V))
    (hx : NamesCrossings T m x)
    (hfree : ∀ k, ∃ j ≤ T.layers.length,
      codeArc D (.inr k) ∈ (below j).flatten ++ (above j).flatten)
    (hline : ∀ (j s a : ℕ) (E : List (CodeArc D)) (e : CodeArc D) (i : Fin r) (up : Bool),
      j ≤ T.layers.length → (levelWord [] T.layers j)[s]? = some (some i, up) →
      ((below j)[s]? = some E ∨ (above j)[s]? = some E) → E[a]? = some e →
      name e = (i, if i = i₀ ∧ laneIndex (m i) up a = g + 1 then g
        else laneIndex (m i) up a)) :
    let μ := segmentBase T.layers m
    let l₀ := cableLevel T.layers μ (M.point i₀).1
    let p₀ := (((below (M.point i₀).1).take (M.point i₀).2).map List.length).sum +
      if up then g else m i₀ - 2 - g
    ∃ R : WordReading ((cableWord T.layers μ).take l₀ ++ [.cap p₀, .cup p₀] ++
        (cableWord T.layers μ).drop l₀) D, R.slot = slot ∧
      (∀ (j a : ℕ) (e : CodeArc D), j ≤ (M.point i₀).1 → (below j).flatten[a]? = some e →
        ∀ q, R.LiesOn (cableLevel T.layers μ j, a) q ↔ codeArc D q = e) ∧
      (∀ (j a : ℕ) (e : CodeArc D), (M.point i₀).1 ≤ j → j ≤ T.layers.length →
        (above j).flatten[a]? = some e →
        ∀ q, R.LiesOn (cableLevel T.layers μ j + 2, a) q ↔ codeArc D q = e) ∧
      ∀ j a b c p y₁ y₂ o q, T.layers[j]? = some (p, .inr (.inr (.inr (y₁, y₂, o))), q) →
        x j a b = some c → R.piece c = cableLevel T.layers μ j +
          (if j < (M.point i₀).1 then 0 else 2) +
            (cableBase m y₁.1 - 1 - a) * cableBase m y₂.1 + b := by
  intro μ l₀ p₀
  obtain ⟨U, V, e, e', hU, hE, hE'⟩ := hturn
  have hj₀ : (M.point i₀).1 ≤ T.layers.length := (level_of_strand hup).2.le
  -- the two lists of arcs at the marked level
  obtain ⟨P, Q, hP, hbelow, habove⟩ : ∃ P Q, (below (M.point i₀).1).take (M.point i₀).2 = P ∧
      below (M.point i₀).1 = P ++ (U ++ [e, e] ++ V) :: Q ∧
      above (M.point i₀).1 = P ++ (U ++ [e', e'] ++ V) :: Q := by
    obtain ⟨hs, he⟩ := List.getElem?_eq_some_iff.1 hE
    refine ⟨_, (below (M.point i₀).1).drop ((M.point i₀).2 + 1), rfl, ?_, ?_⟩
    · rw [← he, ← List.drop_eq_getElem_cons, List.take_append_drop]
    · rw [← List.set_eq_take_cons_drop _ hs]
      refine List.ext_getElem? fun s => ?_
      rw [List.getElem?_set]
      split_ifs with h
      · rw [← h, hE']
      · exact (hoff _ s fun h' => h (congrArg Prod.snd h').symm).symm
  have hp₀ : p₀ = (P.flatten ++ U).length := by
    simp only [p₀, hP, List.length_append, List.length_flatten, hU]
  have hp₀' : p₀ = (((levelWord [] T.layers (M.point i₀).1).take (M.point i₀).2).map
      fun y => cableBase m y.1).sum + if up then g else m i₀ - 2 - g := by
    simp only [p₀, List.map_take, (hlen _ hj₀).1]
  obtain ⟨R, hs, hR, hR'⟩ := exists_wordReading_turnedBlocks (j₀ := (M.point i₀).1)
    (J := [.cap p₀, .cup p₀]) (f := fun i a => if i = i₀ ∧ a = g + 1 then g else a) M hj₀
    (Or.inr ⟨i₀, g, up, hg, rfl, hup, fun _ _ => rfl, by rw [hp₀']⟩) below above name hname hlen
    hlayer (fun j hj => List.ext_getElem? fun s => hoff j s fun h => hj (congrArg Prod.fst h))
    (fun cr => by
      rw [hbelow, habove]
      exact labels_cons.2 ⟨P.flatten ++ U ++ (V ++ Q.flatten), ⟨_, _, e, hp₀.symm, by simp, rfl⟩,
        labels_singleton.2 ⟨_, _, e', hp₀.symm, rfl, by simp⟩⟩) hx hfree hline
  have hw : (turnedBlocks T m (M.point i₀).1 [.cap p₀, .cup p₀]).flatten =
      (cableWord T.layers μ).take l₀ ++ [.cap p₀, .cup p₀] ++ (cableWord T.layers μ).drop l₀ := by
    rw [turnedBlocks, flatten_insertIdx _ (by simpa using hj₀), ← cableWord_eq, ← cableLevel_eq]
  have hl (j : ℕ) : blockLevel (turnedBlocks T m (M.point i₀).1 [.cap p₀, .cup p₀])
      (blockNumber (M.point i₀).1 j) =
        cableLevel T.layers μ j + if j < (M.point i₀).1 then 0 else 2 := by
    rw [turnedBlocks, blockLevel_insertIdx _ _ (by simpa using hj₀), ← cableLevel_eq]
    rfl
  have hl' (j : ℕ) (hj : j ≤ (M.point i₀).1) : blockLevel (turnedBlocks T m (M.point i₀).1
      [.cap p₀, .cup p₀]) (blockNumber ((M.point i₀).1 + 1) j) = cableLevel T.layers μ j := by
    rw [blockNumber, if_pos (Nat.lt_succ_of_le hj), blockLevel, turnedBlocks,
      List.take_insertIdx_eq_take_of_le _ _ _ _ hj, ← blockLevel, ← cableLevel_eq]
  rw [← hw]
  refine ⟨R, hs, fun j a f hj h q => ?_, fun j a f hj hj' h q => ?_,
    fun j a b c p y₁ y₂ o q h h' => ?_⟩
  · have h := (hR j (hj.trans hj₀) a f q).1 h
    rwa [hl' j hj] at h
  · have h := (hR j hj' a f q).2 h
    rwa [hl, if_neg (by omega)] at h
  · rw [hR' j a b c p y₁ y₂ o q h h', hl, Nat.add_assoc _ (_ * _)]

end FoamCat
