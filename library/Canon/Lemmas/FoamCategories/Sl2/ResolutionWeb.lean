/-
The colourings of the resolutions of a link diagram drawn by ladders, as bits on its lines.
-/
import Canon.Lemmas.FoamCategories.Sl2.ColouringCube
import Canon.Lemmas.FoamCategories.Sl2.LetterColouring

/-!
# Colourings of resolutions

The blocks of a composite with crossings are resolved into a closed ladder.  The pigments on the
uprights labelled `1` between the blocks are bits on the lines of the picture of the composite,
and in this way the colourings of the ladder are the alternating bits on the lines of the
smoothed picture.

## Main definitions

* `FoamCat.Sl2.linesEquiv`: the colourings as bits on lines.

## Main results

* `FoamCat.Sl2.Resolves.getD_cutLines`: the bit of an upright on a line is its pigment in the
  region at that line.
-/

open Diagram PresentedBicategory

namespace FoamCat.Sl2

variable {m : ℕ}

/-- The labels above a word over `ℓ`. -/
def labelsAfter (ℓ : Labels m) (w : List (Letter m)) : Labels m :=
  (wordAct Letter.act w (some ℓ)).getD ℓ

/-- The bits on the lines of a word from the colourings of the regions of a resolution of its
blocks. -/
def cutLines (ℓ : Labels m) :
    List (Letter m) → List (Block m) → (ℕ → Bool) → List (Colouring m) → List (List Bool)
  | L :: w, b :: B, σ, xs => lineBits (labelsAfter ℓ (L :: w)) (xs.getD 0 (baseColouring ℓ)) ::
      cutLines ℓ w B (fun n => σ (crossingCount [b] + n)) (xs.drop (b.web (σ 0)).length)
  | _, _, _, xs => [lineBits ℓ (xs.getD 0 (baseColouring ℓ))]

variable {ℓ μ μ' : Labels m} {L : Letter m} {w : List (Letter m)} {B : List (Block m)}
  {σ : ℕ → Bool} {A C : Colouring m}

/-- The labels after a word are those it carries the given labels to. -/
theorem labelsAfter_eq (h : wordAct Letter.act w (some ℓ) = some μ) : labelsAfter ℓ w = μ := by
  rw [labelsAfter, h, Option.getD_some]

/-- A letter above a word acts on labels. -/
theorem exists_labels_tail (h : wordAct Letter.act (L :: w) (some ℓ) = some μ') :
    ∃ μ, wordAct Letter.act w (some ℓ) = some μ ∧ L.act (some μ) = some μ' := by
  rw [wordAct_cons] at h
  rcases hw : wordAct Letter.act w (some ℓ) with _ | μ
  · rw [hw] at h
    cases L <;> simp [Letter.act] at h
  · exact ⟨μ, rfl, by rwa [hw] at h⟩

/-- The row on top of the picture of a word. -/
theorem linkRows_cons (hw : wordAct Letter.act w (some ℓ) = some μ)
    (hL : L.act (some μ) = some μ') :
    linkRows (some ℓ) (L :: w) = L.row μ μ' :: linkRows (some ℓ) w := by
  simp only [linkRows, wordAct_cons, hw, hL]

/-- The ends of the row of a letter. -/
theorem simpleEnds_row (hL : L.act (some μ) = some μ') :
    simpleEnds (L.row μ μ') true = (oneUprights μ').length ∧
      simpleEnds (L.row μ μ') false = (oneUprights μ).length := by
  obtain ⟨e₁, e₂⟩ := ones_away hL
  obtain ⟨h₁, h₂⟩ := simpleEnds_piece hL
  have hid : ∀ k b, simpleEnds (List.replicate k Elementary.id) b = k := fun k b => by
    simp [simpleEnds, Elementary.ends]
  have happ : ∀ (s t : List Elementary) b,
      simpleEnds (s ++ t) b = simpleEnds s b + simpleEnds t b :=
    fun s t b => by simp [simpleEnds]
  rw [row_eq, ones_split L.step.2 μ, ones_split L.step.2 μ', e₁, e₂]
  simp only [happ, hid, h₁, h₂, List.length_append]
  exact ⟨trivial, trivial⟩

/-- Closed labels have no upright labelled `1`. -/
theorem oneUprights_eq_nil (hℓ : IsClosedLabels ℓ) : oneUprights ℓ = [] :=
  List.filter_eq_nil_iff.2 fun s _ => by simpa using hℓ s

/-- Closed labels are `0` or `2`. -/
theorem eq_zero_or_two (hℓ : IsClosedLabels ℓ) (j : Fin m) : ℓ j = 0 ∨ ℓ j = 2 := by
  have := hℓ j
  revert this
  generalize ℓ j = x
  fin_cases x <;> simp

/-- The picture of a word is sliced. -/
theorem isSliced_linkRows (hℓ : IsClosedLabels ℓ) : ∀ {w : List (Letter m)} {μ' : Labels m},
    wordAct Letter.act w (some ℓ) = some μ' →
      IsSliced (linkRows (some ℓ) w) 0 (oneUprights μ').length
  | [], _, h => by
    obtain rfl := Option.some.inj h
    simp [linkRows, IsSliced, oneUprights_eq_nil hℓ]
  | L :: w, μ', h => by
    obtain ⟨μ, hw, hL⟩ := exists_labels_tail h
    rw [linkRows_cons hw hL]
    obtain ⟨h₁, h₂⟩ := simpleEnds_row hL
    exact ⟨h₁, by rw [h₂]; exact isSliced_linkRows hℓ hw⟩

/-- A colouring of the composite of two ladders, cut. -/
theorem exists_paths_split {u v : List (Rung m)} (x : ColouredPaths (u ++ v) A C) :
    ∃ (M : Colouring m) (p : ColouredPaths u A M) (z : ColouredPaths v M C),
      x.1 = (p.append z).1 := by
  obtain ⟨⟨M, p, z⟩, h⟩ := Between.append_surjective (u := u.map Rung.colour)
    (v := v.map Rung.colour) (⟨x.1, by rw [← List.map_append]; exact x.2⟩ :
      Between Colouring.rungStep (u.map Rung.colour ++ v.map Rung.colour) A C)
  exact ⟨M, p, z, (congrArg Subtype.val h).symm⟩

/-- Colourings of two ladders, put together. -/
def joinPaths {u v : List (Rung m)} {M : Colouring m} (p : ColouredPaths u A M)
    (z : ColouredPaths v M C) : ColouredPaths (u ++ v) A C :=
  ⟨(p.append z).1, by rw [List.map_append]; exact (p.append z).2⟩

/-- A colouring is given by its labels and its bits. -/
theorem eq_of_lineBits (hA : HasLabels A μ) (hC : HasLabels C μ)
    (h : lineBits μ A = lineBits μ C) : A = C :=
  funext fun a => funext fun s => apply_eq_of_hasLabels hA hC rfl
    (fun hs => List.map_inj_left.1 h s (by simp [oneUprights, hs])) a

/-- The colouring with given labels and bits. -/
def ofBits (μ : Labels m) (l : List Bool) : Colouring m :=
  fun a s => if μ s = 1 then a == l.getD ((oneUprights μ).idxOf s) false else decide (μ s = 2)

/-- The colouring made from labels and bits has those labels. -/
theorem hasLabels_ofBits (l : List Bool) : HasLabels (ofBits μ l) μ := fun s => by
  simp only [Colouring.count, Colouring.occ, ofBits]
  have key : ∀ (x : Fin 3) (b : Bool),
      (if (if x = 1 then false == b else decide (x = 2)) = true then (1 : ℤ) else 0) +
        (if (if x = 1 then true == b else decide (x = 2)) = true then (1 : ℤ) else 0) =
      (x : ℕ) := by
    decide
  exact key _ _

/-- The bits on the uprights labelled `1` of the colouring made from bits are those bits. -/
theorem lineBits_ofBits {l : List Bool} (hl : l.length = (oneUprights μ).length) :
    lineBits μ (ofBits μ l) = l := by
  refine List.ext_getElem (by simp [lineBits, hl]) fun k hk hk' => ?_
  have hmem : μ ((oneUprights μ)[k]'(hl ▸ hk')) = 1 := by
    exact of_decide_eq_true
      (List.mem_filter.1 (List.getElem_mem (l := oneUprights μ) (hl ▸ hk'))).2
  have hnd : (oneUprights μ).Nodup := (List.nodup_finRange m).filter _
  simp [lineBits, ofBits, hmem, hnd.idxOf_getElem, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk']

/-- The first region of a cut colouring, and those after the cut. -/
theorem getD_zero_drop {u v : List (Rung m)} {M : Colouring m} (p : ColouredPaths u A M)
    (z : ColouredPaths v M C) (d : Colouring m) :
    (p.append z).1.getD 0 d = A ∧ (p.append z).1.drop u.length = z.1 := by
  refine ⟨(p.append z).getD_zero d, ?_⟩
  rw [Between.append_val]
  exact List.drop_left' (by simp [List.length_dropLast, p.2.1.length_eq])

/-- The crossings of the row of a factor that is not a crossing of labels `1`, `1`. -/
theorem countP_row_of_ne (hcr : ∀ a, L = .crossing a → ¬(μ a.left = 1 ∧ μ a.right = 1)) :
    (L.row μ μ').countP Elementary.isCross = 0 := by
  have hid : ∀ k, (List.replicate k Elementary.id).countP Elementary.isCross = 0 := fun k => by
    simp [List.countP_replicate, Elementary.isCross]
  rw [row_eq, List.countP_append, List.countP_append, hid, hid, Nat.zero_add, Nat.add_zero]
  cases L with
  | rung l =>
    simp only [Letter.piece]
    split <;> simp_all [Elementary.isCross]
  | crossing a =>
    have hc := hcr a rfl
    simp only [Letter.piece, Letter.step]
    generalize μ a.left = x, μ a.right = y, List.count 1 [μ' a.left, μ' a.right] = n at hc
    fin_cases x <;> fin_cases y <;> rcases n with _ | _ | _ | n <;>
      first | exact absurd ⟨rfl, rfl⟩ hc | simp [Elementary.isCross]

/-- The crossing in the row of a crossing of labels `1`, `1`. -/
theorem row_crossing {a : Step m} (hl : μ a.left = 1) (hr : μ a.right = 1) :
    (Letter.crossing a).row μ μ = List.replicate (onesLeft a.2 μ).length .id ++
      (if a.1 = 1 then Elementary.crossPos else .crossNeg) ::
        List.replicate (onesRight a.2 μ).length .id := by
  rw [row_eq]
  simp only [Letter.piece, Letter.step, hl, hr]
  by_cases e : a.1 = 1 <;> simp [e]

/-- The row of a crossing of labels `1`, `1` has one crossing. -/
theorem countP_row_crossing {a : Step m} (hl : μ a.left = 1) (hr : μ a.right = 1) :
    ((Letter.crossing a).row μ μ).countP Elementary.isCross = 1 := by
  rw [row_crossing hl hr]
  by_cases e : a.1 = 1 <;>
    simp [e, List.countP_replicate, List.countP_cons, Elementary.isCross]

/-- The rows of a resolved word. -/
theorem Resolves.linkRows_induction {P : List (Letter m) → List (Block m) → Prop}
    (hB : Resolves ℓ w B) (nil : P [] [])
    (cons : ∀ {L w b B μ μ'}, Resolves ℓ w B → wordAct Letter.act w (some ℓ) = some μ →
      L.act (some μ) = some μ' → linkRows (some ℓ) (L :: w) = L.row μ μ' :: linkRows (some ℓ) w →
      (L.row μ μ').countP Elementary.isCross = crossingCount [b] →
      (∀ σ : ℕ → Bool, wordAct Rung.act (b.web (σ 0)) (some μ) = some μ' ∧
        ∀ A C, HasLabels A μ' → HasLabels C μ →
          Subsingleton (ColouredPaths (b.web (σ 0)) A C) ∧
            (Nonempty (ColouredPaths (b.web (σ 0)) A C) ↔
              RowFlips (L.row μ μ') σ (lineBits μ' A) (lineBits μ C))) →
      P w B → P (L :: w) (b :: B)) : P w B := by
  induction hB with
  | nil => exact nil
  | @ladder L w B v μ ν h hμ hν hcr hlen hnode hv ih =>
    refine cons h hμ hν (linkRows_cons hμ hν) ?_ (fun σ => ⟨hv, fun A C hA hC =>
      ⟨subsingleton_blockPaths (b := Block.ladder v) hC (fun v' e => by cases e; exact hlen)
        (fun a e => by cases e),
        nonempty_ladderBlock_iff hν hcr hlen hnode hv hA hC⟩⟩) ih
    rw [countP_row_of_ne hcr]
    rfl
  | @crossing a w B μ h hμ hl hr ih =>
    refine cons h hμ (crossing_act_eq_self hl hr) (linkRows_cons hμ (crossing_act_eq_self hl hr))
      ?_ (fun σ => ⟨wordAct_crossing_web hl hr _, fun A C hA hC =>
        ⟨subsingleton_blockPaths hC (fun v e => by cases e) (fun a' e => by
          cases e; exact ⟨hl, hr⟩),
          nonempty_crossingBlock_iff hl hr hA hC⟩⟩) ih
    rw [countP_row_crossing hl hr]
    rfl

/-- **The crossings of the picture are the crossings among the blocks.** -/
theorem Resolves.countP_linkRows (hB : Resolves ℓ w B) :
    ((linkRows (some ℓ) w).map fun s => s.countP Elementary.isCross).sum = crossingCount B :=
  hB.linkRows_induction (P := fun w B =>
    ((linkRows (some ℓ) w).map fun s => s.countP Elementary.isCross).sum = crossingCount B) rfl
    fun {L w b B μ μ'} _ _ _ hrows hcount _ ih => by
      rw [hrows, List.map_cons, List.sum_cons, hcount, ih]
      simp only [crossingCount, List.countP_cons, List.countP_nil]
      omega

/-- **Colourings of a resolution are bits on lines.** -/
theorem Resolves.cutLines_spec (hℓ : IsClosedLabels ℓ) (hB : Resolves ℓ w B) :
    ∀ {μ' : Labels m} (σ : ℕ → Bool), wordAct Letter.act w (some ℓ) = some μ' →
      ∀ {A : Colouring m}, HasLabels A μ' →
      (∀ x : ColouredPaths (resolve B σ) A (baseColouring ℓ),
        IsSmoothColouring (linkRows (some ℓ) w) σ (cutLines ℓ w B σ x.1) ∧
          (cutLines ℓ w B σ x.1).getD 0 [] = lineBits μ' A) ∧
      (Function.Injective fun x : ColouredPaths (resolve B σ) A (baseColouring ℓ) =>
        cutLines ℓ w B σ x.1) ∧
      ∀ t, IsSmoothColouring (linkRows (some ℓ) w) σ t → t.getD 0 [] = lineBits μ' A →
        ∃ x : ColouredPaths (resolve B σ) A (baseColouring ℓ), cutLines ℓ w B σ x.1 = t := by
  refine hB.linkRows_induction (P := fun w B =>
    ∀ {μ' : Labels m} (σ : ℕ → Bool), wordAct Letter.act w (some ℓ) = some μ' →
      ∀ {A : Colouring m}, HasLabels A μ' →
      (∀ x : ColouredPaths (resolve B σ) A (baseColouring ℓ),
        IsSmoothColouring (linkRows (some ℓ) w) σ (cutLines ℓ w B σ x.1) ∧
          (cutLines ℓ w B σ x.1).getD 0 [] = lineBits μ' A) ∧
      (Function.Injective fun x : ColouredPaths (resolve B σ) A (baseColouring ℓ) =>
        cutLines ℓ w B σ x.1) ∧
      ∀ t, IsSmoothColouring (linkRows (some ℓ) w) σ t → t.getD 0 [] = lineBits μ' A →
        ∃ x : ColouredPaths (resolve B σ) A (baseColouring ℓ), cutLines ℓ w B σ x.1 = t) ?_ ?_
  · intro μ' σ h A hA
    obtain rfl := Option.some.inj h
    obtain rfl : A = baseColouring ℓ := eq_baseColouring (eq_zero_or_two hℓ) hA
    have hline : ∀ R : Colouring m, lineBits ℓ R = [] := fun R => by
      simp [lineBits, oneUprights_eq_nil hℓ]
    refine ⟨fun x => ?_, fun x y _ => ?_, fun t ht _ => ?_⟩
    · simp only [cutLines, linkRows, hline, isSmoothColouring_nil]
      exact ⟨trivial, rfl⟩
    · exact Between.nilEquiv.injective (Subsingleton.elim _ _)
    · refine ⟨Between.nilEquiv.symm ⟨rfl⟩, ?_⟩
      simp only [linkRows, isSmoothColouring_nil] at ht
      simp [cutLines, hline, ht]
  intro L w b B μ ν hB' hw hL hrows hcount hblock ih μ' σ h A hA
  obtain rfl : ν = μ' := by
    rw [wordAct_cons, hw, hL] at h
    exact Option.some.inj h
  obtain ⟨-, hpaths⟩ := hblock σ
  set σ' : ℕ → Bool := fun n => σ (crossingCount [b] + n)
  have hσ : (fun n => σ ((L.row μ ν).countP Elementary.isCross + n)) = σ' := by rw [hcount]
  have hcut : ∀ {M : Colouring m} (p : ColouredPaths (b.web (σ 0)) A M)
      (z : ColouredPaths (resolve B σ') M (baseColouring ℓ)),
      cutLines ℓ (L :: w) (b :: B) σ (p.append z).1 =
        lineBits ν A :: cutLines ℓ w B σ' z.1 := by
    intro M p z
    obtain ⟨h₁, h₂⟩ := getD_zero_drop p z (baseColouring ℓ)
    rw [cutLines, labelsAfter_eq h, h₁, h₂]
  have key : ∀ x : ColouredPaths (resolve (b :: B) σ) A (baseColouring ℓ),
      ∃ (M : Colouring m) (p : ColouredPaths (b.web (σ 0)) A M)
        (z : ColouredPaths (resolve B σ') M (baseColouring ℓ)),
        x.1 = (p.append z).1 ∧ HasLabels M μ := by
    intro x
    obtain ⟨M, p, z, hx⟩ := exists_paths_split (u := b.web (σ 0)) (v := resolve B σ') x
    exact ⟨M, p, z, hx, hasLabels_of_between z (hasLabels_baseColouring (eq_zero_or_two hℓ))
      ((hB'.wordAct_resolve σ').trans hw)⟩
  refine ⟨fun x => ?_, fun x y hxy => ?_, fun t ht ht₀ => ?_⟩
  · obtain ⟨M, p, z, hx, hM⟩ := key x
    obtain ⟨hz, hz₀⟩ := (ih σ' hw hM).1 z
    rw [hx, hcut, hrows, isSmoothColouring_cons, hσ, hz₀, List.getD_cons_zero]
    exact ⟨⟨(hpaths A M hA hM).2.1 ⟨p⟩, hz⟩, rfl⟩
  · obtain ⟨M, p, z, hx, hM⟩ := key x
    obtain ⟨M', p', z', hy, hM'⟩ := key y
    simp only [hx, hy, hcut, List.cons.injEq, true_and] at hxy
    have hMM : M = M' := eq_of_lineBits hM hM' (by
      rw [← ((ih σ' hw hM).1 z).2, ← ((ih σ' hw hM').1 z').2, hxy])
    subst hMM
    have := (hpaths A M hA hM).1
    apply Subtype.ext
    rw [hx, hy, Subsingleton.elim p p', (ih σ' hw hM).2.1 hxy]
  · rw [hrows] at ht
    obtain ⟨t₀, rest, rfl⟩ : ∃ t₀ rest, t = t₀ :: rest :=
      List.exists_cons_of_length_eq_add_one ht.1
    rw [List.getD_cons_zero] at ht₀
    rw [isSmoothColouring_cons, hσ] at ht
    obtain ⟨hrow, hrest⟩ := ht
    have hM : HasLabels (ofBits μ (rest.getD 0 [])) μ := hasLabels_ofBits _
    have hbits := lineBits_ofBits (μ := μ) (l := rest.getD 0 [])
      (hrow.length.2.trans (simpleEnds_row hL).2)
    rw [ht₀, ← hbits] at hrow
    obtain ⟨p⟩ := (hpaths A _ hA hM).2.2 hrow
    obtain ⟨z, hz⟩ := (ih σ' hw hM).2.2 rest hrest hbits.symm
    refine ⟨joinPaths p z, ?_⟩
    show cutLines ℓ (L :: w) (b :: B) σ (p.append z).1 = _
    rw [hcut, hz, ht₀]

/-- **The bit of an upright on a line is its pigment** in the region at that line. -/
theorem Resolves.getD_cutLines (hB : Resolves ℓ w B) :
    ∀ (σ : ℕ → Bool) {A : Colouring m} (x : ColouredPaths (resolve B σ) A (baseColouring ℓ)),
      ∀ k ≤ B.length, ∀ ν, wordAct Letter.act (w.drop k) (some ℓ) = some ν →
        (cutLines ℓ w B σ x.1).getD k [] =
          lineBits ν (x.1.getD (resolve (B.take k) σ).length (baseColouring ℓ)) := by
  refine hB.linkRows_induction (P := fun w B =>
    ∀ (σ : ℕ → Bool) {A : Colouring m} (x : ColouredPaths (resolve B σ) A (baseColouring ℓ)),
      ∀ k ≤ B.length, ∀ ν, wordAct Letter.act (w.drop k) (some ℓ) = some ν →
        (cutLines ℓ w B σ x.1).getD k [] =
          lineBits ν (x.1.getD (resolve (B.take k) σ).length (baseColouring ℓ))) ?_ ?_
  · intro σ A x k hk ν hν
    obtain rfl : k = 0 := by simpa using hk
    simp only [List.drop_nil, wordAct_nil, Option.some.injEq] at hν
    subst hν
    simp [cutLines, resolve]
  intro L w b B μ μ' _ hw hL hrows hcount _ ih σ A x k hk ν hν
  match k, hk, hν with
  | 0, _, hν =>
    rw [List.drop_zero] at hν
    simp [cutLines, labelsAfter_eq hν, resolve]
  | k + 1, hk, hν =>
    obtain ⟨M, p, z, hx⟩ := exists_paths_split (u := b.web (σ 0)) (v := resolve B _) x
    rw [hx, cutLines, List.getD_cons_succ, (getD_zero_drop p z (baseColouring ℓ)).2,
      ih _ z k (by simpa using hk) ν (by simpa using hν)]
    congr 1
    have := Between.getD_append_right p z (resolve (B.take k) fun n =>
      σ (crossingCount [b] + n)).length (baseColouring ℓ)
    rw [List.length_map] at this
    rw [List.take_succ_cons, resolve, List.length_append, this]

/-- The colourings of the resolution of a closed word, as bits on the lines of its picture. -/
noncomputable def linesEquiv (hℓ : IsClosedLabels ℓ) (hB : Resolves ℓ w B)
    (hw : wordAct Letter.act w (some ℓ) = some ℓ) (σ : ℕ → Bool) :
    LadderColourings ℓ (resolve B σ) ≃ {t // IsSmoothColouring (linkRows (some ℓ) w) σ t} :=
  have hbase := hasLabels_baseColouring (eq_zero_or_two hℓ)
  Equiv.ofBijective
    (fun x => ⟨cutLines ℓ w B σ x.1, ((hB.cutLines_spec hℓ σ hw hbase).1 x).1⟩)
    ⟨fun _ _ h => (hB.cutLines_spec hℓ σ hw hbase).2.1 (congrArg Subtype.val h), fun t => by
      obtain ⟨t, ht⟩ := t
      obtain ⟨x, hx⟩ := (hB.cutLines_spec hℓ σ hw hbase).2.2 t ht (by
        have hs := isSliced_linkRows hℓ hw
        rw [lineBits, oneUprights_eq_nil hℓ]
        rw [oneUprights_eq_nil hℓ] at hs
        revert hs ht
        generalize linkRows (some ℓ) w = rows
        intro ht hs
        cases rows with
        | nil =>
          rw [isSmoothColouring_nil] at ht
          simp [ht]
        | cons r rs =>
          have h₀ := ht.2.2 0 (Nat.succ_pos _)
          have := h₀.length.1
          rw [show Diagram.Sliced.layer (r :: rs) 0 = r from rfl, hs.1] at this
          exact List.length_eq_zero_iff.1 this)
      exact ⟨x, Subtype.ext hx⟩⟩

end FoamCat.Sl2
