/-
Lemmas only: a copy of the development in Detection/Balance/FreeParity
over the quick check of stars.
-/
import Canon.Lemmas.FurtherTheory.GrigsbyNi.Star.Edges
import Canon.Lemmas.FloerLinks.Detection.Lattice.NegativeSides
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Sector

/-!
# Free vertices round a set of regions

In a sampled chain let a set of cubes be a union of regions, and choose for each vertex off the
curve a sole free square.  Then evenly many of these squares have just one side in the set.  So
the parity of the owned vertices is even on every mod 2 cycle of squares, and moves can make it
even on every piece.

## Main results

* `FurtherTheory.GrigsbyNi.IsSampledChain.even_card_ownerSides`
-/

open Grid.Cubical

namespace FurtherTheory.GrigsbyNi

open FloerLinks FloerLinks.Detection

open FurtherTheory.GrigsbyNi.Star
open FloerLinks.Lattice (octantFace SameSector IsExposed)

variable {ι : Type*} {sq : ι → Square} {τ : ι → ℤˣ}

/-- A sector in the sense of the numbered star. -/
theorem testBit_sector_iff {X : Finset Square} (hX : ∀ s, s ∈ X ↔ s ∈ Set.range sq) {v : Vertex}
    (hval : hasValence (presentAt X v) = true) {o i : ℕ} (ho : o < 8) :
    (sector (presentAt X v) o).testBit i = true ↔
      i < 8 ∧ SameSector (Set.range sq) v (octant o) (octant i) := by
  classical
  have hclosed : IsClosedUnder (presentAt X v) (sector (presentAt X v) o) :=
    (starValue_of_hasValence _ (fun _ => false) hval).1.1 o ho
  have hclass : IsClosedUnder (presentAt X v)
      (maskBelow 8 fun i => decide (SameSector (Set.range sq) v (octant o) (octant i))) := by
    intro s hs hp
    have hlt : s.1 < 12 ∧ s.2.1 < 8 ∧ s.2.2 < 8 := by fin_cases hs <;> simp
    have hn : starSquare v s.1 ∉ Set.range sq := by
      rw [← hX]
      simpa [presentAt, testBit_maskBelow, hlt.1] using hp
    obtain ⟨hflip, hget, hlow⟩ : octant s.2.2 = (octant s.2.1).flip (planeOf s.1) ∧
        sides.getD s.1 (0, 0, 0) = s ∧ True := by
      fin_cases hs <;> decide +kernel
    have hne : ¬IsExposed (Set.range sq) v (octant s.2.1) (planeOf s.1) := by
      rw [starSquare, hget] at hn
      exact hn
    simp only [testBit_maskBelow, hlt.2.1, hlt.2.2, decide_true, Bool.true_and, decide_eq_decide,
      hflip]
    exact ⟨fun h => h.trans (SameSector.flip hne), fun h => h.trans (SameSector.flip hne).symm⟩
  constructor
  · intro h
    have h' := testBit_sector_of_subset hclass
      (by simp [testBit_maskBelow, ho, SameSector, Relation.ReflTransGen.refl]) i h
    simpa [testBit_maskBelow] using h'
  · rintro ⟨hi, h⟩
    suffices ∀ o', SameSector (Set.range sq) v (octant o) o' →
        (sector (presentAt X v) o).testBit (octantNum o') = true by
      simpa [octantNum_octant i hi] using this _ h
    intro o' h'
    induction h' with
    | refl => simpa [octantNum_octant o ho] using testBit_sector_self (presentAt X v) o
    | @tail a b _ hab ih =>
      obtain ⟨p, hp, rfl⟩ := hab
      obtain ⟨s, hs, hsq, hflip, -, ha⟩ := exists_side_octantFace v a p
      have hlt : s.1 < 12 ∧ s.2.1 < 8 ∧ s.2.2 < 8 := by fin_cases hs <;> simp
      have hn : starSquare v s.1 ∉ X := by
        rw [hX, hsq]
        exact hp
      have e := hclosed s hs (by simp [presentAt, testBit_maskBelow, hlt.1, hn])
      cases hside : a.side p <;> rw [hside] at ha
      · simp only [Bool.false_eq_true, if_false] at ha
        subst ha
        rw [← hflip, octantNum_octant _ hlt.2.2, ← e, ← octantNum_octant _ hlt.2.1]
        exact ih
      · simp only [if_true] at ha
        subst ha
        rw [hflip, Lattice.Octant.flip_flip, octantNum_octant _ hlt.2.1, e,
          ← octantNum_octant _ hlt.2.2]
        exact ih

/-- The signs shown to a sector. -/
private theorem shownValue_iff {X : Finset Square} {neg : Square → Bool}
    (hX : ∀ s, s ∈ X ↔ s ∈ Set.range sq) (hneg : ∀ t, neg (sq t) = (sq t).negSide (τ t))
    {v : Vertex} (hval : hasValence (presentAt X v) = true) {o : ℕ} (ho : o < 8) (pos : Bool) :
    boolOps.shownValue (presentAt X v) (upperAt X neg v).testBit pos (sector (presentAt X v) o) =
        true ↔
      ∃ o' p t, SameSector (Set.range sq) v (octant o) o' ∧ sq t = octantFace v o' p ∧
        (o'.side p == (sq t).negSide (τ t)) = !pos := by
  have hbits : ∀ s ∈ sides, s.1 < 12 ∧ s.2.1 < 8 ∧ s.2.2 < 8 := fun s hs => by
    fin_cases hs <;> simp
  simp only [Ops.shownValue, some'_eq_true, List.mem_flatMap]
  constructor
  · rintro ⟨b, ⟨s, hs, hb⟩, rfl⟩
    obtain ⟨hflip, hget, hlow⟩ : octant s.2.2 = (octant s.2.1).flip (planeOf s.1) ∧
        sides.getD s.1 (0, 0, 0) = s ∧ (octant s.2.1).side (planeOf s.1) = false := by
      fin_cases hs <;> decide +kernel
    by_cases hp : (presentAt X v).testBit s.1 = true
    swap
    · simp [hp] at hb
    have hmem : starSquare v s.1 ∈ X := by
      simpa [presentAt, testBit_maskBelow, (hbits s hs).1] using hp
    obtain ⟨t, ht⟩ := (hX _).1 hmem
    have hu : (upperAt X neg v).testBit s.1 = (sq t).negSide (τ t) := by
      rw [← hneg, ht]
      simp [upperAt, testBit_maskBelow, (hbits s hs).1, hmem]
    have hface : starSquare v s.1 = octantFace v (octant s.2.1) (planeOf s.1) := by
      rw [starSquare, hget]
    have hface' : starSquare v s.1 = octantFace v (octant s.2.2) (planeOf s.1) := by
      rw [hflip, Lattice.octantFace_flip, hface]
    rw [if_pos hp, List.mem_append] at hb
    rcases hb with hb | hb
    · by_cases hR : (sector (presentAt X v) o).testBit s.2.1 = true
      swap
      · simp [hR] at hb
      rw [if_pos hR, List.mem_singleton] at hb
      refine ⟨octant s.2.1, planeOf s.1, t, ((testBit_sector_iff hX hval ho).1 hR).2,
        ht.trans hface, ?_⟩
      rw [hlow, ← hu]
      cases pos <;> cases hv : (upperAt X neg v).testBit s.1 <;>
        simp [hv, Ops.neg, boolOps] at hb ⊢
    · by_cases hR : (sector (presentAt X v) o).testBit s.2.2 = true
      swap
      · simp [hR] at hb
      rw [if_pos hR, List.mem_singleton] at hb
      refine ⟨octant s.2.2, planeOf s.1, t, ((testBit_sector_iff hX hval ho).1 hR).2,
        ht.trans hface', ?_⟩
      rw [hflip, Lattice.Octant.side_flip_self, hlow, ← hu]
      cases pos <;> cases hv : (upperAt X neg v).testBit s.1 <;>
        simp [hv, Ops.neg, boolOps] at hb ⊢
  · rintro ⟨o', p, t, hsec, ht, hside⟩
    obtain ⟨s, hs, hsq, hflip, hlow, ho'⟩ := exists_side_octantFace v o' p
    have hmem : starSquare v s.1 ∈ X := (hX _).2 ⟨t, ht.trans hsq.symm⟩
    have hp : (presentAt X v).testBit s.1 = true := by
      simp [presentAt, testBit_maskBelow, (hbits s hs).1, hmem]
    have hu : (upperAt X neg v).testBit s.1 = (sq t).negSide (τ t) := by
      rw [← hneg, ht.trans hsq.symm]
      simp [upperAt, testBit_maskBelow, (hbits s hs).1, hmem]
    refine ⟨true, ⟨s, hs, ?_⟩, rfl⟩
    rw [if_pos hp, List.mem_append]
    cases hs' : o'.side p <;> rw [hs'] at ho' hside
    · simp only [Bool.false_eq_true, if_false] at ho'
      left
      rw [if_pos ((testBit_sector_iff hX hval ho).2 ⟨(hbits s hs).2.1, ho' ▸ hsec⟩)]
      cases pos <;> cases hv : (sq t).negSide (τ t) <;>
        simp [hv, hu, Ops.neg, boolOps] at hside ⊢
    · simp only [if_true] at ho'
      right
      rw [if_pos ((testBit_sector_iff hX hval ho).2 ⟨(hbits s hs).2.2, ho' ▸ hsec⟩)]
      cases pos <;> cases hv : (sq t).negSide (τ t) <;>
        simp [hv, hu, Ops.neg, boolOps] at hside ⊢

/-- A sector with a square sees one sign exactly when the check says so. -/
theorem oneValue_iff {X : Finset Square} {neg : Square → Bool}
    (hX : ∀ s, s ∈ X ↔ s ∈ Set.range sq) (hneg : ∀ t, neg (sq t) = (sq t).negSide (τ t))
    {v : Vertex} (hval : hasValence (presentAt X v) = true) {o : ℕ} (ho : o < 8) :
    boolOps.oneValue (presentAt X v) (upperAt X neg v).testBit (sector (presentAt X v) o) = true ↔
      SeesOneSign sq τ v (octant o) ∧
        ∃ o' p, SameSector (Set.range sq) v (octant o) o' ∧ IsExposed (Set.range sq) v o' p := by
  have e₁ := shownValue_iff hX hneg hval ho true
  have e₂ := shownValue_iff hX hneg hval ho false
  have hdiff : ∀ a b : Bool, boolOps.differ a b = true ↔
      (a = true ∧ ¬b = true) ∨ (¬a = true ∧ b = true) := by decide
  simp only [Bool.not_true, Bool.not_false] at e₁ e₂
  rw [Ops.oneValue, hdiff, e₁, e₂]
  constructor
  · rintro (⟨⟨o', p, t, h, ht, -⟩, hn⟩ | ⟨hn, ⟨o', p, t, h, ht, -⟩⟩)
    · refine ⟨⟨false, fun o'' p' t' h' ht' => ?_⟩, o', p, h, ⟨t, ht⟩⟩
      by_contra hb
      exact hn ⟨o'', p', t', h', ht', by simpa using hb⟩
    · refine ⟨⟨true, fun o'' p' t' h' ht' => ?_⟩, o', p, h, ⟨t, ht⟩⟩
      by_contra hb
      exact hn ⟨o'', p', t', h', ht', by simpa using hb⟩
  · rintro ⟨⟨b, hb⟩, o', p, h, t, ht⟩
    cases b
    · exact .inl ⟨⟨o', p, t, h, ht, hb o' p t h ht⟩,
        fun ⟨o'', p', t', h', ht', e⟩ => by simp [hb o'' p' t' h' ht'] at e⟩
    · exact .inr ⟨fun ⟨o'', p', t', h', ht', e⟩ => by simp [hb o'' p' t' h' ht'] at e,
        ⟨o', p, t, h, ht, hb o' p t h ht⟩⟩

/-- Different numbers give different squares at a vertex. -/
theorem starSquare_injective (v : Vertex) {i j : ℕ} (hi : i < 12) (hj : j < 12)
    (h : starSquare v i = starSquare v j) : i = j := by
  have hmem : ∀ i < 12, ∃ s ∈ sides, s.1 = i := by decide +kernel
  have key : ∀ a ∈ sides, ∀ b ∈ sides, octant a.2.1 = octant b.2.1 →
      octant a.2.2 = octant b.2.2 → a = b := by decide +kernel
  obtain ⟨a, ha, rfl⟩ := hmem i hi
  obtain ⟨b, hb, rfl⟩ := hmem j hj
  obtain ⟨e₁, e₂⟩ := cubeOn_starSquare v a ha
  obtain ⟨f₁, f₂⟩ := cubeOn_starSquare v b hb
  rw [h] at e₁ e₂
  exact congrArg Prod.fst (key a ha b hb (Lattice.octantCube_injective v (e₁.symm.trans f₁))
    (Lattice.octantCube_injective v (e₂.symm.trans f₂)))

/-- An edge with two turns against each other and at most one more. -/
private theorem values_of_turns_ne {pres : ℕ} {u : ℕ → Bool} {rd : Round} {a b : ℕ × Bool × ℕ}
    (hnd : (Ops.presentList pres rd).Nodup) (ha : a ∈ Ops.presentList pres rd)
    (hb : b ∈ Ops.presentList pres rd) (hT : boolOps.turnValue u a ≠ boolOps.turnValue u b)
    (hrest : ∀ c ∈ Ops.presentList pres rd, c ≠ a → c ≠ b →
      ∀ d ∈ Ops.presentList pres rd, d = a ∨ d = b ∨ d = c) :
    (Ops.presentList pres rd).length ≠ 1 ∧ (Ops.presentList pres rd).length ≠ 4 ∧
      boolOps.validValue pres u rd = true ∧ boolOps.curveValue pres u rd = false := by
  have hlen : (Ops.presentList pres rd).length ≤ 3 := by
    by_cases hex : ∃ c ∈ Ops.presentList pres rd, c ≠ a ∧ c ≠ b
    · obtain ⟨c, hc, hca, hcb⟩ := hex
      exact (hnd.subperm (l₂ := [a, b, c]) fun d hd => by
        simpa using hrest c hc hca hcb d hd).length_le
    · push Not at hex
      exact (hnd.subperm (l₂ := [a, b, a]) fun d hd => by
        by_cases hd' : d = a
        · simp [hd']
        · simp [hex d hd hd']).length_le
  simp only [Ops.validValue, Ops.curveValue]
  generalize Ops.presentList pres rd = l at ha hb hlen
  match l, hlen with
  | [x], _ => simp_all
  | [x, y], _ =>
    refine ⟨by simp, by simp, rfl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    have hxy : boolOps.turnValue u x ≠ boolOps.turnValue u y := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl hT | exact hT | exact hT.symm
    dsimp only
    revert hxy
    generalize boolOps.turnValue u x = p
    generalize boolOps.turnValue u y = q
    revert p q
    decide
  | [x, y, z], _ =>
    refine ⟨by simp, by simp, ?_, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    have hxyz : ¬(boolOps.turnValue u x = boolOps.turnValue u y ∧
        boolOps.turnValue u y = boolOps.turnValue u z) := fun ⟨e₁, e₂⟩ => by
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        exact hT (by simp only [e₁, e₂])
    dsimp only
    revert hxyz
    generalize boolOps.turnValue u x = p
    generalize boolOps.turnValue u y = q
    generalize boolOps.turnValue u z = r
    revert p q r
    decide

/-- An edge with just two squares turning one way. -/
private theorem values_of_turns_eq {pres : ℕ} {u : ℕ → Bool} {rd : Round} {a b : ℕ × Bool × ℕ}
    (hnd : (Ops.presentList pres rd).Nodup) (ha : a ∈ Ops.presentList pres rd)
    (hb : b ∈ Ops.presentList pres rd) (hne : a ≠ b)
    (hT : boolOps.turnValue u a = boolOps.turnValue u b)
    (hall : ∀ c ∈ Ops.presentList pres rd, c = a ∨ c = b) :
    (Ops.presentList pres rd).length ≠ 1 ∧ (Ops.presentList pres rd).length ≠ 4 ∧
      boolOps.validValue pres u rd = true ∧ boolOps.curveValue pres u rd = true := by
  have hperm : (Ops.presentList pres rd).Perm [a, b] :=
    (List.perm_ext_iff_of_nodup hnd (by simp [hne])).2 fun e =>
      ⟨fun he => by simpa using hall e he, fun he => by
        rcases (by simpa using he : e = a ∨ e = b) with rfl | rfl <;> assumption⟩
  simp only [Ops.validValue, Ops.curveValue]
  generalize Ops.presentList pres rd = l at ha hb hperm hall
  match l, hperm.length_eq with
  | [x, y], _ =>
    refine ⟨by simp, by simp, rfl, ?_⟩
    have hxy : boolOps.turnValue u x = boolOps.turnValue u y := by
      rcases hall x (by simp) with rfl | rfl <;> rcases hall y (by simp) with rfl | rfl <;>
        first | rfl | exact hT | exact hT.symm
    dsimp only
    rw [hxy]
    generalize boolOps.turnValue u y = q
    revert q
    decide

/-- An edge without squares. -/
private theorem values_of_empty {pres : ℕ} {u : ℕ → Bool} {rd : Round}
    (h : Ops.presentList pres rd = []) :
    (Ops.presentList pres rd).length ≠ 1 ∧ (Ops.presentList pres rd).length ≠ 4 ∧
      boolOps.validValue pres u rd = true ∧ boolOps.curveValue pres u rd = false := by
  simp [Ops.validValue, Ops.curveValue, h, Ops.bot, boolOps]

variable [Fintype ι] {lo hi : Vertex} {S : Finset Vertex} {next : Equiv.Perm Vertex}
  {lev : ι → ℕ}

open Classical in
/-- The edges of a numbered edge, from the rules at the edges off and on a curve. -/
theorem roundValues_of_edges (hsqinj : Function.Injective sq)
    (hknot : ∀ u v, curveChain S next u v ≠ 0 → ∃ t₀ t₁, lev t₀ = 0 ∧ lev t₁ = 1 ∧
      edgeSign sq τ t₀ u v = curveChain S next u v ∧
      edgeSign sq τ t₁ u v = curveChain S next u v ∧
        ∀ t, edgeSign sq τ t u v ≠ 0 → t = t₀ ∨ t = t₁)
    (hedges : ∀ u v t, curveChain S next u v = 0 → edgeSign sq τ t u v ≠ 0 →
      ∃ r r', lev r = lev r' ∧ edgeSign sq τ r u v ≠ 0 ∧
        edgeSign sq τ r' u v = -edgeSign sq τ r u v ∧
        ∀ e, edgeSign sq τ e u v ≠ 0 → e ≠ r → e ≠ r' →
          max (lev r) 1 < lev e ∧ ∀ e', edgeSign sq τ e' u v ≠ 0 → e' = r ∨ e' = r' ∨ e' = e)
    {X : Finset Square}
    {neg : Square → Bool} (hX : ∀ s, s ∈ X ↔ s ∈ Set.range sq)
    (hneg : ∀ t, neg (sq t) = (sq t).negSide (τ t)) (v : Vertex) {k : ℕ} (hk : k < 6) :
    let rd := rounds.getD k ((0, false, 0), (0, false, 0), (0, false, 0), (0, false, 0))
    let l := Ops.presentList (presentAt X v) rd
    l.length ≠ 1 ∧ l.length ≠ 4 ∧
      boolOps.validValue (presentAt X v) (upperAt X neg v).testBit rd = true ∧
      (boolOps.curveValue (presentAt X v) (upperAt X neg v).testBit rd = true ↔
        curveChain S next v (roundEnd k v).1 ≠ 0) := by
  intro rd l
  set w := (roundEnd k v).1
  set T : ℕ × Bool × ℕ → Bool := fun e => boolOps.turnValue (upperAt X neg v).testBit e
  -- the squares at the edge are the present entries
  have hkey : ∀ t, edgeSign sq τ t v w ≠ 0 →
      ∃ e ∈ l, starSquare v e.1 = sq t := fun t ht => by
    obtain ⟨e, he, hsq⟩ := exists_entry_of_boundary_ne_zero hk (right_ne_zero_of_mul ht)
    refine ⟨e, ?_, hsq⟩
    have hlt : e.1 < 12 := by interval_cases k <;> fin_cases he <;> norm_num
    exact List.mem_filter.2 ⟨he, by simp [presentAt, testBit_maskBelow, hlt, hX, hsq]⟩
  have hent : ∀ e ∈ l, e ∈ entries rd ∧ ∃ t, starSquare v e.1 = sq t ∧
      edgeSign sq τ t v w = (roundEnd k v).2 * if T e then 1 else -1 := fun e he => by
    have hrd : e ∈ entries rd ∧ (presentAt X v).testBit e.1 = true := List.mem_filter.1 he
    have hlt : e.1 < 12 := by
      have := hrd.2
      simp only [presentAt, testBit_maskBelow, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
    have hmem : starSquare v e.1 ∈ X := by
      simpa [presentAt, testBit_maskBelow, hlt] using hrd.2
    obtain ⟨t, ht⟩ := (hX _).1 hmem
    refine ⟨hrd.1, t, ht.symm, ?_⟩
    have hu : (upperAt X neg v).testBit e.1 = (sq t).negSide (τ t) := by
      rw [← hneg, ht]
      simp [upperAt, testBit_maskBelow, hlt, hmem]
    have hb := boundary_roundEnd v (τ t) hk hrd.1
    rw [← ht] at hb
    rw [edgeSign, hb]
    simp only [T, Ops.turnValue, hu, Ops.neg, boolOps]
    cases e.2.1 <;> cases (sq t).negSide (τ t) <;> rfl
  choose te hte using fun e (he : e ∈ l) => (hent e he).2
  have hinj : ∀ e (he : e ∈ l) e' (he' : e' ∈ l), te e he = te e' he' → e = e' := by
    intro e he e' he' htt
    have hfst : ∀ k < 6, ∀ a ∈ entries (rounds.getD k
        ((0, false, 0), (0, false, 0), (0, false, 0), (0, false, 0))),
        a.1 < 12 ∧ ∀ b ∈ entries (rounds.getD k
          ((0, false, 0), (0, false, 0), (0, false, 0), (0, false, 0))), a.1 = b.1 → a = b := by
      decide +kernel
    have h₁ := hfst k hk e (hent e he).1
    have h₂ := hfst k hk e' (hent e' he').1
    exact h₁.2 e' (hent e' he').1 (starSquare_injective v h₁.1 h₂.1
      (by rw [(hte e he).1, (hte e' he').1, htt]))
  have hnd : l.Nodup := by
    have : ∀ k < 6, (entries (rounds.getD k
        ((0, false, 0), (0, false, 0), (0, false, 0), (0, false, 0)))).Nodup := by decide +kernel
    exact List.Nodup.filter (fun e => (presentAt X v).testBit e.1) (this k hk)
  have hne : ∀ e (he : e ∈ l), edgeSign sq τ (te e he) v w ≠ 0 := fun e he => by
    rw [(hte e he).2]
    have : (roundEnd k v).2 = 1 ∨ (roundEnd k v).2 = -1 := by
      simp only [roundEnd]; split_ifs <;> simp
    rcases this with e' | e' <;> rw [e'] <;> split_ifs <;> norm_num
  have hcomplete : ∀ t, edgeSign sq τ t v w ≠ 0 → ∃ e, ∃ he : e ∈ l, te e he = t := fun t ht => by
    obtain ⟨e, he, hsq⟩ := hkey t ht
    exact ⟨e, he, hsqinj ((hte e he).1.symm.trans hsq)⟩
  have hTeq : ∀ e (he : e ∈ l) e' (he' : e' ∈ l),
      (T e = T e' ↔ edgeSign sq τ (te e he) v w = edgeSign sq τ (te e' he') v w) := by
    intro e he e' he'
    rw [(hte e he).2, (hte e' he').2]
    have : (roundEnd k v).2 = 1 ∨ (roundEnd k v).2 = -1 := by
      simp only [roundEnd]; split_ifs <;> simp
    rcases this with h' | h' <;> rw [h'] <;> cases T e <;> cases T e' <;> simp
  by_cases hc : curveChain S next v w = 0
  · -- off the curve: none, or two against each other and at most one more
    have hfalse : ∀ b : Bool, b = false → (b = true ↔ curveChain S next v w ≠ 0) := fun b hb => by
      simp [hb, hc]
    rcases List.eq_nil_or_concat' l with hl | ⟨l', x, hl⟩
    · obtain ⟨h₁, h₄, hv, hcv⟩ := values_of_empty (u := (upperAt X neg v).testBit) hl
      exact ⟨h₁, h₄, hv, hfalse _ hcv⟩
    have hx : x ∈ l := by simp [hl]
    obtain ⟨r, r', -, hr, hrr, hrest⟩ := hedges v w _ hc (hne x hx)
    obtain ⟨er, her, hter⟩ := hcomplete r hr
    obtain ⟨er', her', hter'⟩ := hcomplete r' (by rw [hrr]; exact neg_ne_zero.2 hr)
    obtain ⟨h₁, h₄, hv, hcv⟩ := values_of_turns_ne (u := (upperAt X neg v).testBit) hnd her her'
      (fun e => by
        have := (hTeq er her er' her').1 e
        rw [hter, hter', hrr] at this
        exact hr (by linarith))
      fun a ha hae hae' b hb => by
        have h1 : te a ha ≠ r := fun e => hae (hinj a ha er her (e.trans hter.symm))
        have h2 : te a ha ≠ r' := fun e => hae' (hinj a ha er' her' (e.trans hter'.symm))
        rcases (hrest _ (hne a ha) h1 h2).2 _ (hne b hb) with e | e | e
        exacts [.inl (hinj b hb er her (e.trans hter.symm)),
          .inr (.inl (hinj b hb er' her' (e.trans hter'.symm))), .inr (.inr (hinj b hb a ha e))]
    exact ⟨h₁, h₄, hv, hfalse _ hcv⟩
  · -- on the curve: two along each other
    obtain ⟨t₀, t₁, hl0, hl1, h0, h1, hall⟩ := hknot v w hc
    obtain ⟨a, ha, hta⟩ := hcomplete t₀ (h0 ▸ hc)
    obtain ⟨b, hb, htb⟩ := hcomplete t₁ (h1 ▸ hc)
    obtain ⟨h₁, h₄, hv, hcv⟩ := values_of_turns_eq (u := (upperAt X neg v).testBit) hnd ha hb
      (fun e => by
        subst e
        rw [hta] at htb
        subst htb
        omega)
      ((hTeq a ha b hb).2 (by rw [hta, htb, h0, h1]))
      fun e he => (hall _ (hne e he)).imp (fun e' => hinj e he a ha (e'.trans hta.symm))
        fun e' => hinj e he b hb (e'.trans htb.symm)
    exact ⟨h₁, h₄, hv, iff_of_true hcv hc⟩

open Classical in
/-- The edges of a numbered edge in a sampled chain. -/
theorem IsSampledChain.roundValues (h : IsSampledChain lo hi S next sq τ lev) {X : Finset Square}
    {neg : Square → Bool} (hX : ∀ s, s ∈ X ↔ s ∈ Set.range sq)
    (hneg : ∀ t, neg (sq t) = (sq t).negSide (τ t)) (v : Vertex) {k : ℕ} (hk : k < 6) :
    let rd := rounds.getD k ((0, false, 0), (0, false, 0), (0, false, 0), (0, false, 0))
    let l := Ops.presentList (presentAt X v) rd
    l.length ≠ 1 ∧ l.length ≠ 4 ∧
      boolOps.validValue (presentAt X v) (upperAt X neg v).testBit rd = true ∧
      (boolOps.curveValue (presentAt X v) (upperAt X neg v).testBit rd = true ↔
        curveChain S next v (roundEnd k v).1 ≠ 0) :=
  roundValues_of_edges h.injective h.knot h.edges hX hneg v hk

open Classical in
/-- The star at a vertex of a sampled chain is one of those checked. -/
theorem IsSampledChain.starData (h : IsSampledChain lo hi S next sq τ lev) {X : Finset Square}
    {neg : Square → Bool} (hX : ∀ s, s ∈ X ↔ s ∈ Set.range sq)
    (hneg : ∀ t, neg (sq t) = (sq t).negSide (τ t)) (v : Vertex) :
    hasValence (presentAt X v) = true ∧
      (∀ rd ∈ rounds, boolOps.validValue (presentAt X v) (upperAt X neg v).testBit rd = true) ∧
      curveEdges (presentAt X v) (upperAt X neg v).testBit = if v ∈ S then 2 else 0 := by
  have hr := fun k (hk : k < 6) => (IsSampledChain.roundValues h) hX hneg v hk
  have hget : ∀ rd ∈ rounds, ∃ k < 6,
      rounds.getD k ((0, false, 0), (0, false, 0), (0, false, 0), (0, false, 0)) = rd := by
    intro rd hrd
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hrd
    exact ⟨k, hk, (List.getD_eq_getElem _ _ hk)⟩
  refine ⟨?_, fun rd hrd => ?_, ?_⟩
  · simp only [hasValence, List.all_eq_true, decide_eq_true_eq]
    intro rd hrd
    obtain ⟨k, hk, rfl⟩ := hget rd hrd
    exact ⟨(hr k hk).1, (hr k hk).2.1⟩
  · obtain ⟨k, hk, rfl⟩ := hget rd hrd
    exact (hr k hk).2.2.1
  · have hcount : curveEdges (presentAt X v) (upperAt X neg v).testBit =
        ((Finset.range 6).filter fun k => curveChain S next v (roundEnd k v).1 ≠ 0).card := by
      rw [curveEdges, List.countP_map, show rounds = (List.range 6).map fun k =>
        rounds.getD k ((0, false, 0), (0, false, 0), (0, false, 0), (0, false, 0)) from rfl,
        List.countP_map]
      rw [Finset.card_def, Finset.filter_val, Finset.range_val, ← Multiset.countP_eq_card_filter,
        ← Multiset.coe_range, Multiset.coe_countP]
      refine List.countP_congr fun k hk => ?_
      have hk' := List.mem_range.1 hk
      simpa using (hr k hk').2.2.2
    rw [hcount]
    have hnz : ∀ w, curveChain S next v w ≠ 0 → v ∈ S := fun w hw => by
      by_contra hv
      unfold curveChain at hw
      split_ifs at hw with h₁ h₂ h₃ <;> try omega
      all_goals first
        | exact hv h₁.1
        | exact hv ((h.curve.mem w).1 h₂.1 |> fun m => h₂.2 ▸ m)
        | exact hv ((h.curve.mem w).1 h₃.1 |> fun m => h₃.2 ▸ m)
    split_ifs with hv
    · have hpS : next.symm v ∈ S := (h.curve.mem _).2 (by simpa using hv)
      have hp : next (next.symm v) = v := next.apply_symm_apply v
      have hnp : next v ≠ next.symm v := fun e => h.curve.not_back v hv (by rw [e, hp])
      obtain ⟨a, ha, haw⟩ := exists_roundEnd_of_adjacent (h.curve.adjacent v hv)
      obtain ⟨b, hb, hbw⟩ := exists_roundEnd_of_adjacent
        (show Adjacent v (next.symm v) by simpa [hp] using (h.curve.adjacent _ hpS).symm)
      have hab : a ≠ b := fun e => hnp (haw.symm.trans (e ▸ hbw))
      have hset : ((Finset.range 6).filter fun k => curveChain S next v (roundEnd k v).1 ≠ 0) =
          {a, b} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hk, hne⟩
          unfold curveChain at hne
          by_cases h₁ : v ∈ S ∧ next v = (roundEnd k v).1
          · exact .inl (roundEnd_injective v hk ha (h₁.2.symm.trans haw.symm))
          · by_cases h₂ : (roundEnd k v).1 ∈ S ∧ next (roundEnd k v).1 = v
            · refine .inr (roundEnd_injective v hk hb (Eq.trans ?_ hbw.symm))
              exact (next.eq_symm_apply).2 h₂.2
            · simp [h₁, h₂] at hne
        · rintro (rfl | rfl)
          · refine ⟨ha, ?_⟩
            simp only [curveChain, haw, hv, true_and, if_true]
            rw [if_neg fun h' => h.curve.not_back v hv h'.2]
            norm_num
          · refine ⟨hb, ?_⟩
            simp only [curveChain, hbw, hp, hpS, true_and, if_true]
            rw [if_neg fun h' => hnp h'.2]
            norm_num
      rw [hset, Finset.card_pair hab]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun k _ hne => hv (hnz _ hne)

open Classical in
/-- **Evenly many owners on a closed surface.**  For cubes closed under steps across squares off
the chain, and a sole free square chosen at every vertex of the squares off the curve, evenly many
vertices have their square with one side in the set. -/
theorem IsSampledChain.even_card_ownerSides (h : IsSampledChain lo hi S next sq τ lev)
    (C : Finset Vertex)
    (hC : ∀ s ∉ Set.range sq, (s.cubeOn true ∈ C ↔ s.cubeOn false ∈ C)) (own : Vertex → ι)
    (hown : ∀ v ∈ (Finset.univ.biUnion fun t => squareVertices (sq t)) \ S,
      IsSoleFreeAt sq τ (own v) v) :
    Even (((Finset.univ.biUnion fun t => squareVertices (sq t)) \ S).filter fun v =>
      ¬((sq (own v)).cubeOn true ∈ C ↔ (sq (own v)).cubeOn false ∈ C)).card := by
  set W := (Finset.univ.biUnion fun t => squareVertices (sq t)) \ S with hW
  set X : Finset Square := Finset.univ.image sq
  have hX : ∀ s, s ∈ X ↔ s ∈ Set.range sq := fun s => by simp [X]
  set neg : Square → Bool := fun s => if hs : ∃ t, sq t = s then s.negSide (τ hs.choose) else false
  have hneg : ∀ t, neg (sq t) = (sq t).negSide (τ t) := fun t => by
    have hs : ∃ r, sq r = sq t := ⟨t, rfl⟩
    simp only [neg, dif_pos hs, h.injective hs.choose_spec]
  have hbits : ∀ s ∈ sides, s.1 < 12 ∧ s.2.1 < 8 ∧ s.2.2 < 8 := fun s hs => by
    fin_cases hs <;> simp
  have hface : ∀ v ∈ W, ∃ s ∈ sides, starSquare v s.1 = sq (own v) ∧
      boolOps.freeValue (presentAt X v) (upperAt X neg v).testBit s = true := by
    intro v hv
    obtain ⟨o, p, hsq, h₁, h₂, honly⟩ := hown v hv
    obtain ⟨s, hs, hsq', hflip, hlow, ho⟩ := exists_side_octantFace v o p
    refine ⟨s, hs, hsq'.trans hsq.symm, ?_⟩
    obtain ⟨hlt, hl1, hl2⟩ := hbits s hs
    obtain ⟨hval, -, -⟩ := (IsSampledChain.starData h) hX hneg v
    have hexp : IsExposed (Set.range sq) v (octant s.2.1) p := by
      refine ⟨own v, hsq.trans ?_⟩
      cases hside : o.side p <;> rw [hside] at ho
      · simp only [Bool.false_eq_true, if_false] at ho; rw [ho]
      · simp only [if_true] at ho; rw [ho, hflip, Lattice.octantFace_flip]
    have hexp' : IsExposed (Set.range sq) v (octant s.2.2) p := by
      rw [hflip]
      exact Lattice.isExposed_flip_iff.2 hexp
    have hsees : SeesOneSign sq τ v (octant s.2.1) ∧ SeesOneSign sq τ v (octant s.2.2) := by
      cases hside : o.side p <;> rw [hside] at ho
      · simp only [Bool.false_eq_true, if_false] at ho
        exact ⟨ho ▸ h₁, hflip ▸ ho ▸ h₂⟩
      · simp only [if_true] at ho
        refine ⟨?_, ho ▸ h₁⟩
        rw [ho, hflip, Lattice.Octant.flip_flip] at h₂
        exact h₂
    have hpres : (presentAt X v).testBit s.1 = true := by
      simp [presentAt, testBit_maskBelow, hlt, hX, hsq', hsq.symm]
    have hone₁ := (oneValue_iff hX hneg hval hl1).2 ⟨hsees.1, _, p, .refl, hexp⟩
    have hone₂ := (oneValue_iff hX hneg hval hl2).2 ⟨hsees.2, _, p, .refl, hexp'⟩
    have hboth : ∀ a b, boolOps.both a b = (a && b) := fun _ _ => rfl
    simp only [Ops.freeValue, hpres, if_true, hone₁, hone₂, hboth, Bool.true_and, every_eq_true,
      List.mem_map, List.mem_filter, List.mem_range]
    rintro b ⟨i, ⟨hi, hnot⟩, rfl⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnot
    cases hone : boolOps.oneValue (presentAt X v) (upperAt X neg v).testBit
        (sector (presentAt X v) i) with
    | false => simp [Ops.neg, boolOps]
    | true =>
      exfalso
      obtain ⟨hsee, -⟩ := (oneValue_iff hX hneg hval hi).1 hone
      have hbit : ∀ j, SameSector (Set.range sq) v (octant i) (octant j) → j < 8 →
          (sector (presentAt X v) i).testBit j = true := fun j hj hj8 =>
        (testBit_sector_iff hX hval hi).2 ⟨hj8, hj⟩
      have hcases : SameSector (Set.range sq) v (octant i) (octant s.2.1) ∨
          SameSector (Set.range sq) v (octant i) (octant s.2.2) := by
        have := honly _ hsee
        cases hside : o.side p <;> rw [hside] at ho
        · simp only [Bool.false_eq_true, if_false] at ho
          rwa [hflip, ← ho]
        · simp only [if_true] at ho
          rw [ho] at this
          rw [hflip, Lattice.Octant.flip_flip] at this
          rw [hflip]
          exact this.symm
      rcases hcases with hj | hj
      · simp [hbit _ hj hl1] at hnot
      · simp [hbit _ hj hl2] at hnot
  choose sd hsd using hface
  set r : Vertex → Option (ℕ × ℕ × ℕ) := fun v => if hv : v ∈ W then some (sd v hv) else none
  set V := W ∪ C.biUnion fun c => (Finset.univ : Finset Lattice.Octant).image fun o =>
    (⟨c.x + if o.1 then 0 else 1, c.y + if o.2.1 then 0 else 1, c.z + if o.2.2 then 0 else 1⟩ :
      Vertex)
  have heven := even_sum_sidesIn (X := X) (neg := neg) (C := C)
    (fun s hs => hC s fun hr => hs ((hX s).2 hr)) r (fun v => ((IsSampledChain.starData h) hX hneg v).1)
    (fun v => ((IsSampledChain.starData h) hX hneg v).2.1) (fun v hv => ?_) (fun v s hv => ?_) (V := V)
    fun v ⟨o, ho, hc⟩ => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, hc,
      Finset.mem_image.2 ⟨octant o, Finset.mem_univ _, by
        ext <;> simp [starCube, Lattice.octantCube]⟩⟩)
  rotate_left
  · have hvW : v ∉ W := fun hW' => by simp [r, dif_pos hW'] at hv
    by_cases hS : v ∈ S
    · refine .inr ⟨by rw [((IsSampledChain.starData h) hX hneg v).2.2, if_pos hS], fun o ho => ?_⟩
      rw [Bool.eq_false_iff, ne_eq, oneValue_iff hX hneg ((IsSampledChain.starData h) hX hneg v).1 ho]
      rintro ⟨⟨b, hb⟩, o', p, hsec, hexp⟩
      exact h.onCurve v hS o' p hexp
        ⟨b, fun o'' p' t h' ht => hb o'' p' t (hsec.trans h') ht⟩
    · refine .inl (Nat.eq_of_testBit_eq fun i => ?_)
      rw [Nat.zero_testBit]
      by_cases hi : i < 12
      · simp only [presentAt, testBit_maskBelow, hi, decide_true, Bool.true_and,
          decide_eq_false_iff_not, hX]
        rintro ⟨t, ht⟩
        refine hvW (Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, ?_⟩, hS⟩)
        rw [ht, mem_squareVertices]
        exact Lattice.vertex_octantFace v _ _
      · simp [presentAt, testBit_maskBelow, hi]
  · have hvW : v ∈ W := by by_contra hn; simp [r, dif_neg hn] at hv
    obtain rfl : sd v hvW = s := by simpa [r, dif_pos hvW] using hv
    exact ⟨by rw [((IsSampledChain.starData h) hX hneg v).2.2, if_neg (Finset.mem_sdiff.1 hvW).2],
      (hsd v hvW).1, (hsd v hvW).2.2⟩
  have hterm : ∀ v ∈ V, ((r v).elim 0 (sidesIn (cubesAt C v))) % 2 =
      (if v ∈ W ∧ ¬((sq (own v)).cubeOn true ∈ C ↔ (sq (own v)).cubeOn false ∈ C) then 1 else 0) := by
    intro v _
    by_cases hv : v ∈ W
    swap
    · simp [r, hv]
    obtain ⟨hs, hsq, -⟩ := hsd v hv
    obtain ⟨e₁, e₂⟩ := cubeOn_starSquare v _ hs
    rw [hsq] at e₁ e₂
    simp only [r, dif_pos hv, Option.elim_some, sidesIn, countIn, cubesAt, testBit_maskBelow,
      (hbits _ hs).2.1, (hbits _ hs).2.2, decide_true, Bool.true_and, decide_eq_true_eq, hv,
      true_and, e₁, e₂]
    split_ifs <;> simp_all
  rw [Nat.even_iff, Finset.sum_nat_mod, Finset.sum_congr rfl hterm, ← Finset.card_filter] at heven
  rw [Nat.even_iff]
  refine Eq.trans (congrArg (fun n => n % 2) (congrArg Finset.card ?_)) heven
  ext v
  simp only [Finset.mem_filter]
  exact ⟨fun hv => ⟨Finset.mem_union_left _ hv.1, hv⟩, fun hv => hv.2⟩

end FurtherTheory.GrigsbyNi
