/-
The blocks of the operations on layered states, and their renamings.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Braid
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Mates

/-!
# Blocks of operations

An operation is determined by the chords that it meets, its block.  It may be computed with the
block in any place, and a renaming of the ends that respects the block carries its value along.

* `HandleCalculus.FreeBP.BlockKind`: the eight sorts of blocks.
* `HandleCalculus.FreeBP.OpsData.computes`: the value of an operation at a block in any place.
* `HandleCalculus.FreeBP.OpsData.comm_of_blocks`: operations on two separate blocks commute.
-/

universe v u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory

/-- The sorts of blocks of the operations. -/
inductive BlockKind : Type
  /-- A crossing of the two ends of one chord. -/
  | flip (o : Bool) (i : ℕ)
  /-- A crossing of two chords, the higher one first. -/
  | pass (o : Bool) (i : ℕ) (a b : Chord)
  /-- A minimum. -/
  | cup (i : ℕ)
  /-- A minimum with an integral element. -/
  | lam (i : ℕ)
  /-- A maximum at one chord. -/
  | close (i : ℕ)
  /-- A maximum at two chords, the left one first. -/
  | merge (i : ℕ) (a b : Chord)
  /-- A doubling. -/
  | dbl (p q : ℕ)
  /-- An erasing. -/
  | erase (p q : ℕ)

namespace BlockKind

/-- The chords of the block. -/
def block : BlockKind → List Chord
  | .flip _ i | .close i => [(i, i + 1)]
  | .pass _ _ a b | .merge _ a b => [a, b]
  | .cup _ | .lam _ => []
  | .dbl p q | .erase p q => [(p, q)]

/-- The new name of an end of another chord. -/
def shift : BlockKind → ℕ → ℕ
  | .flip o i | .pass o i _ _ => genShift (.cross o) i
  | .cup i | .lam i => genShift .cup i
  | .close i | .merge i _ _ => genShift .cap i
  | .dbl p q => dblShift p q
  | .erase p q => eraseShift p q

/-- The chords that replace the block. -/
def out : BlockKind → List Chord
  | .flip _ i | .cup i | .lam i => [(i, i + 1)]
  | .pass _ i a b => [relabel i a, relabel i b]
  | .close _ | .erase _ _ => []
  | .merge i a b => [reChord (genShift .cap i) (joinChord i a b)]
  | .dbl p q => [(p, q + 2), (p + 1, q + 1)]

/-- The block meets the positions of its operation in the right order. -/
def Ok : BlockKind → Prop
  | .pass o i a b => Has a (upper o i) ∧ Has b (lower o i)
  | .merge i a b => Has a i ∧ Has b (i + 1)
  | _ => True

/-- The block with its ends renamed by `τ` and its position moved to `i'`. -/
def move (τ : ℕ → ℕ) (i' : ℕ) : BlockKind → BlockKind
  | .flip o _ => .flip o i'
  | .pass o _ a b => .pass o i' (reChord τ a) (reChord τ b)
  | .cup _ => .cup i'
  | .lam _ => .lam i'
  | .close _ => .close i'
  | .merge _ a b => .merge i' (reChord τ a) (reChord τ b)
  | .dbl p q => .dbl (τ p) (τ q)
  | .erase p q => .erase (τ p) (τ q)

/-- The block is that of the generator `g` at `i`. -/
def IsGen (g : Gen) (i : ℕ) : BlockKind → Prop
  | .flip o j | .pass o j _ _ => g = .cross o ∧ j = i
  | .cup j => g = .cup ∧ j = i
  | .lam j => g = .lam ∧ j = i
  | .close j | .merge j _ _ => g = .cap ∧ j = i
  | .dbl _ _ | .erase _ _ => False

end BlockKind

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

namespace OpsData

variable (d : OpsData X) {A : C}

/-- The morphism of a block, placed at a height. -/
def kindMap : BlockKind → ℕ → Elem A X → Elem A X
  | .flip o _ => d.flipElem o
  | .pass _ _ _ _ => fun _ x => x
  | .cup _ => fun k => place k (insertMap d.unit)
  | .lam _ => fun k => place k (insertMap d.integral)
  | .close _ => fun k => place k (removeMap d.close)
  | .merge i a b => fun k => place k (joinMap (d.merge i a b))
  | .dbl _ _ => fun k => place k (splitMap d.comul)
  | .erase _ _ => fun k => place k (removeMap d.counit)

/-- The operation of a block. -/
def kindOp : BlockKind → (d.swapData A).State → (d.swapData A).State
  | .flip o i | .pass o i _ _ => d.genOp (.cross o) i
  | .cup i => d.genOp .cup i
  | .lam i => d.genOp .lam i
  | .close i | .merge i _ _ => d.genOp .cap i
  | .dbl p _ => d.blockOp (doubleRule p d.comul) A
  | .erase p _ => d.blockOp (eraseRule p d.counit) A

/-- The morphism of a block is a placed morphism. -/
theorem exists_place (K : BlockKind) :
    ∃ f : pow X K.block.length ⟶ pow X K.out.length, ∀ k (x : Elem A X),
      d.kindMap K k x = place k f x := by
  cases K with
  | flip o i => exact ⟨oneMap (d.flipMap o), fun _ _ => rfl⟩
  | pass o i a b => exact ⟨𝟙 (pow X 2), fun k x => (place_id k 2 x).symm⟩
  | cup i => exact ⟨insertMap d.unit, fun _ _ => rfl⟩
  | lam i => exact ⟨insertMap d.integral, fun _ _ => rfl⟩
  | close i => exact ⟨removeMap d.close, fun _ _ => rfl⟩
  | merge i a b => exact ⟨joinMap (d.merge i a b), fun _ _ => rfl⟩
  | dbl p q => exact ⟨splitMap d.comul, fun _ _ => rfl⟩
  | erase p q => exact ⟨removeMap d.counit, fun _ _ => rfl⟩

/-- Renaming away from a crossing does nothing. -/
theorem map_shift_cross {o : Bool} {i : ℕ} (l : List Chord) :
    l.map (reChord (genShift (.cross o) i)) = l := by
  have e : genShift (.cross o) i = id := by
    funext p
    simp only [genShift, Gen.arity, Gen.coarity, id]
    split_ifs <;> omega
  rw [e]
  exact List.map_id l

/-- The operation of a block may be computed with the block in any place. -/
theorem computes {K : BlockKind} (hK : K.Ok) {pre post : List Chord} {x : Elem A X}
    (hx : (d.swapData A).Valid (pre ++ K.block ++ post, x)) :
    d.kindOp K ((d.swapData A).cls (pre ++ K.block ++ post, x)) =
        (d.swapData A).cls (pre.map (reChord K.shift) ++ K.out ++ post.map (reChord K.shift),
          d.kindMap K pre.length x) ∧
      (d.swapData A).Valid (pre.map (reChord K.shift) ++ K.out ++ post.map (reChord K.shift),
        d.kindMap K pre.length x) := by
  have hg : Good (K.block ++ (pre ++ post)) := hx.good.of_perm (by
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right post)
  have hx' : (d.swapData A).Valid (pre ++ K.block ++ post, x) := hx
  cases K with
  | flip o i =>
    simp only [BlockKind.block, List.append_assoc, List.singleton_append] at hx
    obtain ⟨e, hv⟩ := (d.swapData A).cross_cls_flip (o := o) (i := i) hx (by simp)
    have hi : (i, i + 1) ∉ pre := fun h => by
      have := hx.good.nodup
      simp [List.nodup_append] at this
      exact this.2.2 _ _ h |>.1 rfl rfl
    rw [idxOf_middle _ hi] at e hv
    simp only [BlockKind.block, BlockKind.shift, BlockKind.out, map_shift_cross, List.append_assoc,
      List.singleton_append]
    exact ⟨e, hv⟩
  | pass o i a b =>
    obtain ⟨ha, hb⟩ := hK
    simp only [BlockKind.block, List.append_assoc, List.cons_append, List.nil_append] at hx hg
    have hab : IsPair a b := SwapData.good_head hg
    have hwin : ∀ {u : Chord}, u ∈ pre ++ post → ¬ Has u i ∧ ¬ Has u (i + 1) := by
      intro u hu
      have h₁ := ((List.pairwise_cons.1 hg.apart).1 u (List.mem_cons_of_mem _ hu)).not_has ha
      have h₂ := ((List.pairwise_cons.1 (SwapData.good_tail hg).apart).1 u hu).not_has hb
      cases o <;> simp only [upper, lower, if_true, if_false, Bool.false_eq_true] at h₁ h₂ <;>
        exact ⟨by assumption, by assumption⟩
    have hn : (i, i + 1) ∉ pre ++ a :: b :: post := by
      intro h
      have hu : Has ((i, i + 1) : Chord) (upper o i) := by cases o <;> simp [Has, upper]
      have hl : Has ((i, i + 1) : Chord) (lower o i) := by cases o <;> simp [Has, lower]
      have ea : ((i, i + 1) : Chord) = a := hx.good.eq_of_has h (by simp) hu ha
      exact hab.apart.not_has (ea ▸ hl) hb
    have hfix : ∀ {l : List Chord}, (∀ u ∈ l, u ∈ pre ++ post) → l.map (relabel i) = l :=
      fun {l} hl => (List.map_congr_left (g := id) fun u hu => by
        obtain ⟨h₁, h₂⟩ := hwin (hl u hu)
        simp only [Has, not_or] at h₁ h₂
        simp [relabel, Equiv.swap_apply_of_ne_of_ne h₁.1 h₂.1,
          Equiv.swap_apply_of_ne_of_ne h₁.2 h₂.2]).trans (List.map_id l)
    have habove : Above (upper o i) (lower o i) (pre ++ a :: b :: post) := by
      have hlow : ∀ {u : Chord}, u ∈ pre ++ post → ¬ Has u (lower o i) := fun hu h => by
        cases o <;> simp only [lower, if_true, if_false, Bool.false_eq_true] at h
        · exact (hwin hu).1 h
        · exact (hwin hu).2 h
      have hup : ∀ {u : Chord}, u ∈ pre ++ post → ¬ Has u (upper o i) := fun hu h => by
        cases o <;> simp only [upper, if_true, if_false, Bool.false_eq_true] at h
        · exact (hwin hu).2 h
        · exact (hwin hu).1 h
      refine List.pairwise_append.2 ⟨List.pairwise_of_forall_mem_list fun u hu _ _ e =>
        hlow (List.mem_append_left _ hu) e.1, List.pairwise_cons.2 ⟨fun v _ e =>
        hab.apart.not_has e.1 hb, List.pairwise_cons.2 ⟨fun v hv e => hup
          (List.mem_append_right _ hv) e.2, List.pairwise_of_forall_mem_list fun u hu _ _ e =>
        hlow (List.mem_append_right _ hu) e.1⟩⟩,
        fun u hu _ _ e => hlow (List.mem_append_left _ hu) e.1⟩
    obtain ⟨e, hv⟩ := (d.swapData A).cross_cls_map (o := o) (i := i) hx hn habove
    simp only [List.map_append, List.map_cons, hfix (fun u hu => List.mem_append_left _ hu),
      hfix (fun u hu => List.mem_append_right _ hu)] at e hv
    simp only [BlockKind.block, BlockKind.shift, BlockKind.out, map_shift_cross, List.append_assoc,
      List.cons_append, List.nil_append]
    exact ⟨e, hv⟩
  | cup i =>
    simp only [BlockKind.block, List.append_nil] at hx
    refine ⟨?_, (d.fits_insert (A := A) d.unit_exch i hx.good).valid hx'⟩
    simpa [BlockKind.block, BlockKind.shift, BlockKind.out, kindOp, kindMap] using d.genOp_cup_cls i hx
  | lam i =>
    simp only [BlockKind.block, List.append_nil] at hx
    refine ⟨?_, (d.fits_insert (A := A) d.integral_exch i hx.good).valid hx'⟩
    simpa [BlockKind.block, BlockKind.shift, BlockKind.out, kindOp, kindMap] using d.genOp_lam_cls i hx
  | close i =>
    simp only [BlockKind.block, List.append_assoc, List.singleton_append] at hx hg
    refine ⟨?_, (d.fits_remove (A := A) i hg).valid hx'⟩
    simpa [BlockKind.block, BlockKind.shift, BlockKind.out, kindOp, kindMap] using d.genOp_close_cls hx
  | merge i a b =>
    obtain ⟨ha, hb⟩ := hK
    simp only [BlockKind.block, List.append_assoc, List.cons_append, List.nil_append] at hx hg
    refine ⟨?_, (d.fits_merge (A := A) hg ha hb).valid hx'⟩
    simpa [BlockKind.block, BlockKind.shift, BlockKind.out, kindOp, kindMap] using d.genOp_merge_cls ha hb hx
  | dbl p q =>
    simp only [BlockKind.block, List.append_assoc, List.singleton_append] at hx hg
    refine ⟨?_, (d.fits_double (A := A) hg).valid hx'⟩
    simpa [BlockKind.block, BlockKind.shift, BlockKind.out, kindOp, kindMap] using d.double_cls hx
  | erase p q =>
    simp only [BlockKind.block, List.append_assoc, List.singleton_append] at hx hg
    refine ⟨?_, (d.fits_erase (A := A) hg).valid hx'⟩
    simpa [BlockKind.block, BlockKind.shift, BlockKind.out, kindOp, kindMap] using d.erase_cls hx

/-- The block `K'` is the block `K` renamed by `τ`, its value that of `K` renamed by `τ'`. -/
structure Carried (A : C) (τ τ' : ℕ → ℕ) (K K' : BlockKind) : Prop where
  ok : K'.Ok
  block : K.block.map (reChord τ) = K'.block
  out : K.out.map (reChord τ') = K'.out
  map : ∀ k (x : Elem A X), d.kindMap K' k x = d.kindMap K k x

/-- Operations on separate blocks commute. -/
theorem comm_of_blocks {K K' L L' : BlockKind} (hK : K.Ok) (hL : L.Ok)
    (cK : d.Carried A L.shift L'.shift K K') (cL : d.Carried A K.shift K'.shift L L')
    {R : List Chord} {x : Elem A X}
    (hx : (d.swapData A).Valid (K.block ++ L.block ++ R, x))
    (hR : ∀ u ∈ R, reChord L'.shift (reChord K.shift u) = reChord K'.shift (reChord L.shift u)) :
    d.kindOp L' (d.kindOp K ((d.swapData A).cls (K.block ++ L.block ++ R, x))) =
      d.kindOp K' (d.kindOp L ((d.swapData A).cls (K.block ++ L.block ++ R, x))) := by
  obtain ⟨e₁, v₁⟩ := d.computes hK (pre := []) (post := L.block ++ R) (x := x) (by simpa using hx)
  obtain ⟨e₂, v₂⟩ := d.computes hL (pre := K.block) (post := R) (x := x) hx
  simp only [List.map_nil, List.nil_append, List.append_assoc, List.map_append,
    List.length_nil] at e₁ e₂ v₁ v₂ ⊢
  rw [e₁, e₂]
  rw [cL.block] at v₁ ⊢
  rw [cK.block] at v₂ ⊢
  obtain ⟨e₃, -⟩ := d.computes cL.ok (pre := K.out) (post := R.map (reChord K.shift))
    (x := d.kindMap K 0 x) (by simpa using v₁)
  obtain ⟨e₄, -⟩ := d.computes cK.ok (pre := []) (post := L.out ++ R.map (reChord L.shift))
    (x := d.kindMap L K.block.length x) (by simpa using v₂)
  simp only [List.map_nil, List.nil_append, List.append_assoc, List.map_append] at e₃ e₄
  have hlen : K.block.length + L.block.length ≤ x.1 := by
    have := hx.len
    simp only [List.length_append] at this
    have : K.block.length + L.block.length ≤ (d.swapData A).len x := by omega
    exact this
  obtain ⟨f, hf⟩ := d.exists_place (A := A) K
  obtain ⟨g, hg⟩ := d.exists_place (A := A) L
  simp only [List.length_nil] at e₄
  rw [e₃, e₄, cK.out, cL.out, cL.map, cK.map, hf, hg, hg, hf]
  congr 1
  refine Prod.ext ?_ ?_
  · simp only [List.map_map]
    congr 2
    exact List.map_congr_left hR
  · have e := place_comm (i := 0) (j := 0) f g
      (show 0 + K.block.length + 0 + L.block.length ≤ x.1 by omega)
    simpa using e.symm

end OpsData

end HandleCalculus.FreeBP
