/-
Fingers around a gate make bigons and squares.
-/
import Canon.Bridge.Proofs.Sutured.Nice.LinePoke
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.FingerAlgorithm
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.Cover
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.Poke

/-!
# The algorithm around a gate

In a class of maps with a gate that is closed under fingers off the gate, fingers bring both sides
of the second line of the gate to marked faces, and then they leave only bigons and squares off the
marked faces.

## Main definitions

* `FurtherProofs.BorderedSlides.IsGateClass`: what is needed of the class.
* `FurtherProofs.BorderedSlides.HasMarkedSide`: a side of the second line meets a marked face.

## Main results

* `FurtherProofs.BorderedSlides.IsGateClass.exists_half_le_two`.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap Sutured.Nice
open FurtherProofs.BorderedNice (IsFingerClass)

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] SquareMap.push LineMap.poke

/-- The darts on the side of `x` of its alpha line. -/
def alphaSide (M : SquareMap) (x : M.Dart) : Set M.Dart :=
  {y | Relation.ReflTransGen (fun u v => v = M.sA u ∨ v = M.fB u) x y}

/-- The upper end of the square of `t`, on the square or beyond it. -/
def farEnd (M : SquareMap) (t : M.Dart) (f : Bool) : M.Dart :=
  cond f (M.fA (M.sB t)) (M.sB t)

/-- A side of the second line of a gate meets a marked face. -/
def HasMarkedSide (f : Bool) (L : LineMap) (t : L.toMap.Dart) : Prop :=
  ∃ y ∈ alphaSide L.toMap (farEnd L.toMap t f), L.toMap.marked y

/-- A class of maps with a gate for the algorithm: it is closed under fingers off the gate. -/
structure IsGateClass (P₀ : LineMap → Prop) (P : ∀ L : LineMap, L.toMap.Dart → Prop) : Prop where
  /-- The maps without their gates are in a class for the algorithm. -/
  isFingerClass : IsFingerClass P₀
  /-- The maps are in that class. -/
  mem : ∀ {L t}, P L t → P₀ L
  /-- The beta lines are fixed as a whole. -/
  fixedB_fA : ∀ {L t}, P L t → ∀ x, L.fixedB (L.toMap.fA x) ↔ L.fixedB x
  /-- There is a gate. -/
  isGate : ∀ {L t}, P L t → IsGate L t
  /-- Fingers off the gate stay in the class. -/
  poke : ∀ {L t} (hL : P L t) {s a} (h : (isGate hL).lines.toMap.CanPush s fun _ : Fin 1 => a),
    L.toMap.SameFace s a → ¬ (isGate hL).lines.fixedB s →
      P (L.poke ((isGate hL).canPush h)) (.inl t)

section Sides

variable {M : SquareMap} {s a : M.Dart} (h : M.CanPush s fun _ : Fin 1 => a)

/-- The part of the crossed edge inside the finger is on the side of this edge. -/
theorem inr_mem_alphaSide : .inr (0, true, false, true) ∈ alphaSide (poked h) (.inl a) :=
  ((Relation.ReflTransGen.single (.inl (push_sA_alphaEnd h 0 false false).symm)).tail
    (c := .inr (0, false, false, true)) (.inr rfl)).tail (.inl rfl)

/-- The sides of the alpha lines go on after a finger. -/
theorem inl_mem_alphaSide {x y : M.Dart} (hxy : y ∈ alphaSide M x) :
    .inl y ∈ alphaSide (poked h) (.inl x) := by
  induction hxy with
  | refl => exact .refl
  | @tail y z _ hyz ih =>
    rcases hyz with rfl | rfl
    · by_cases hy : ∃ q, alphaEnd (fun _ : Fin 1 => a) q = y
      · obtain ⟨⟨i, e, f⟩, rfl⟩ := hy
        rw [sA_alphaEnd]
        exact (((ih.tail (.inl (push_sA_alphaEnd h i e f).symm)).tail
          (c := .inr (i, e, f, true)) (.inr rfl)).tail
          (c := .inr (i, !e, f, true)) (.inl rfl)).tail (c := .inr (i, !e, f, false)) (.inr rfl)
          |>.tail (.inl rfl)
      · exact ih.tail (.inl (push_sA_inl h hy).symm)
    · exact ih.tail (.inr rfl)

end Sides

/-- Nearer to the marked faces than the pushed edge, the finger changes nothing. -/
theorem reachAcross_inl {L : LineMap} {s a : L.toMap.Dart}
    (h : L.toMap.CanPush s fun _ : Fin 1 => a) (hs : L.toMap.SameFace s a) {k : ℕ}
    {x : L.toMap.Dart} (hx : L.ReachAcross k x) (hk : k < L.distAcross s) :
    (L.poke h).ReachAcross k (.inl x) := by
  induction hx with
  | marked hm => exact .marked hm
  | @face k x y hx hxy ih =>
    refine (ih hk).face (sameFace_inl_of_not_sameFace h hs (fun hf => ?_) hxy)
    exact (hx.distAcross_le.trans_lt hk).ne (LineMap.distAcross_congr hf).symm
  | @crossA k x _ hf ih => exact (ih (by omega)).crossA hf
  | @crossB k x _ hf ih => exact (ih (by omega)).crossB hf

/-- The second line of a gate leaves it at the square. -/
theorem IsGate.fB_farEnd_notMem {L : LineMap} {t : L.toMap.Dart} (hg : IsGate L t) (f : Bool) :
    L.toMap.fB (farEnd L.toMap t f) ∉ gate L.toMap t := by
  obtain ⟨c, hc, hu, ht⟩ := hg.exists_line
  have hmem : L.toMap.fB (farEnd L.toMap t f) ∈ c := by
    cases f
    exacts [hc.fB_mem.2 hu, hc.fB_mem.2 (hc.fA_mem.2 hu)]
  have key : ∀ {x y : L.toMap.Dart}, x = y → L.toMap.parity x = L.toMap.parity y :=
    congrArg L.toMap.parity
  rintro (h | h | h | h | h | h)
  · exact ht (h ▸ hmem)
  · exact ht (hc.sA_mem.1 (h ▸ hmem))
  · cases f
    · simpa [farEnd] using key h
    · exact L.toMap.fA_ne_fB (L.toMap.sB t) (by simpa [farEnd] using congrArg L.toMap.fB h)
  · cases f
    · exact hg.fB_ne h
    · simpa [farEnd] using key h
  · cases f
    · exact L.toMap.fA_ne_fB _ h.symm
    · simpa [farEnd] using key h
  · cases f
    · simpa [farEnd] using key h
    · refine hg.fB_ne (fA_injective (M := L.toMap) ?_)
      rw [L.toMap.fA_fB, ← L.toMap.sA_fA]
      exact h

/-- The other side of a beta line. -/
theorem fB_mem_side {M : SquareMap} {x y : M.Dart} (h : y ∈ M.side x) :
    M.fB y ∈ M.side (M.fB x) := by
  refine Relation.ReflTransGen.lift M.fB (fun u v h => ?_) _ _ h
  rcases h with rfl | rfl
  exacts [.inl (M.sB_fB u).symm, .inr (M.fA_fB u).symm]

/-- The beta edges of a gate are on one side of a beta line. -/
theorem IsGate.mem_side {L : LineMap} {t x : L.toMap.Dart} (hg : IsGate L t)
    (hx : x ∈ gate L.toMap t) : t ∈ L.toMap.side x := by
  have h1 : t ∈ L.toMap.side (L.toMap.sB t) := .single (.inl (L.toMap.sB_sB t).symm)
  have h2 : t ∈ L.toMap.side (L.toMap.fA (L.toMap.sB t)) :=
    .head (.inr (L.toMap.fA_fA _).symm) h1
  have h3 : t ∈ L.toMap.side (L.toMap.sA (L.toMap.fA (L.toMap.sB t))) :=
    .head (.inl (by rw [← hg.tip, L.toMap.sB_sB])) h2
  have h4 : t ∈ L.toMap.side (L.toMap.sA (L.toMap.sB t)) :=
    .head (.inr (L.toMap.sA_fA _)) h3
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [.refl, .head (.inl hg.square.symm) h4, h1, h4, h2, h3]

/-- The faces of a gate are a square and a bigon. -/
theorem IsGate.half_le_two {L : LineMap} {t x : L.toMap.Dart} (hg : IsGate L t)
    (hx : x ∈ gate L.toMap t) : L.toMap.half x ≤ 2 := by
  have h1 : L.toMap.half t ≤ 2 := by
    refine IsPeriodicPt.minimalPeriod_le (by norm_num) ?_
    show L.toMap.sB (L.toMap.sA (L.toMap.sB (L.toMap.sA t))) = t
    rw [hg.square, L.toMap.sA_sA, L.toMap.sB_sB]
  have h2 : L.toMap.half (L.toMap.fA (L.toMap.sB t)) ≤ 2 := by
    refine (IsPeriodicPt.minimalPeriod_le one_pos ?_).trans one_le_two
    show L.toMap.sB (L.toMap.sA (L.toMap.fA (L.toMap.sB t))) = L.toMap.fA (L.toMap.sB t)
    rw [← hg.tip, L.toMap.sB_sB]
  have key : ∀ {y : L.toMap.Dart}, L.toMap.half y ≤ 2 →
      L.toMap.half (L.toMap.sA y) ≤ 2 ∧ L.toMap.half (L.toMap.sB y) ≤ 2 := fun {y} h =>
    ⟨(sameFace_sA y).half_eq ▸ h, (sameFace_sB y).half_eq ▸ h⟩
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h1, (key h1).1, (key h1).2, (key (key h1).2).1, h2, (key h2).1]

/-- The second line of a gate stays. -/
theorem IsGate.farEnd_inl {L : LineMap} {t s a : L.toMap.Dart} (hg : IsGate L t)
    (h : hg.lines.toMap.CanPush s fun _ : Fin 1 => a) (hs : ¬ hg.lines.fixedB s) (f : Bool) :
    farEnd (L.poke (hg.canPush h)).toMap (.inl t) f = .inl (farEnd L.toMap t f) := by
  have h1 : (L.poke (hg.canPush h)).toMap.sB (.inl t) = .inl (L.toMap.sB t) :=
    hg.sB_inl h hs (by simp [gate])
  rw [farEnd, h1]
  cases f <;> rfl

namespace IsGateClass

variable {P₀ : LineMap → Prop} {P : ∀ L : LineMap, L.toMap.Dart → Prop} (hP : IsGateClass P₀ P)
  {L : LineMap} {t : L.toMap.Dart}
include hP

/-- The map with the marked gate is covered. -/
theorem isCoveredAcross (hL : P L t) : (hP.isGate hL).lines.IsCoveredAcross :=
  (hP.isGate hL).isCoveredAcross (hP.isFingerClass.isCoveredAcross (hP.mem hL))
    (hP.isFingerClass.fixedA (hP.mem hL)) (hP.isFingerClass.fixedB_fB (hP.mem hL))

/-- In the map with the marked gate the two sides of a beta edge are fixed together. -/
theorem fixedB_fB (hL : P L t) (x : L.toMap.Dart) :
    (hP.isGate hL).lines.fixedB (L.toMap.fB x) ↔ (hP.isGate hL).lines.fixedB x :=
  (hP.isGate hL).fixedB_fB (hP.isFingerClass.fixedB_fB (hP.mem hL)) x

/-- **Fingers bring a side of the second line to a marked face.** -/
theorem exists_hasMarkedSide (f : Bool) (hL : P L t) :
    ∃ L' t', P L' t' ∧ HasMarkedSide f L' t' := by
  suffices key : ∀ d, ∀ {L : LineMap} {t : L.toMap.Dart} (hL : P L t) (x : L.toMap.Dart),
      x ∈ alphaSide L.toMap (farEnd L.toMap t f) → x ∉ gate L.toMap t →
      (hP.isGate hL).lines.distAcross x < d → ∃ L' t', P L' t' ∧ HasMarkedSide f L' t' from
    key _ hL (L.toMap.fB (farEnd L.toMap t f)) (.single (.inr rfl))
      ((hP.isGate hL).fB_farEnd_notMem f) (Nat.lt_succ_self _)
  intro d
  induction d with
  | zero => exact fun _ _ _ _ hd => absurd hd (Nat.not_lt_zero _)
  | succ d ih =>
    intro L t hL x hx hxg hd
    have hg := hP.isGate hL
    have hA := hP.isFingerClass.fixedA (hP.mem hL)
    by_cases hm : L.toMap.marked x
    · exact ⟨L, t, hL, x, hx, hm⟩
    have hm' : ¬ hg.lines.toMap.marked x := not_or.2 ⟨hm, hxg⟩
    obtain ⟨y, hy, hc⟩ := LineMap.exists_cross (hP.isCoveredAcross hL)
      (fun z => iff_of_true (hA _) (hA z)) (hP.fixedB_fB hL) hm'
    obtain ⟨hfree, hyd⟩ := hc.resolve_left fun h => h.1 (hA y)
    replace hyd : hg.lines.distAcross (L.toMap.fB y) + 1 = hg.lines.distAcross x := hyd
    obtain ⟨a, ha, hs, hp⟩ : ∃ a ∈ alphaSide L.toMap x, L.toMap.SameFace y a ∧
        L.toMap.parity a = !L.toMap.parity y := by
      by_cases hp : L.toMap.parity x = !L.toMap.parity y
      · exact ⟨x, .refl, hy.symm, hp⟩
      · refine ⟨L.toMap.sA x, .single (.inl rfl), sameFace_sA_right.2 hy.symm, ?_⟩
        rw [L.toMap.parity_sA]
        exact congrArg (!·) (Bool.not_eq_not.1 hp)
    have h : hg.lines.toMap.CanPush y fun _ : Fin 1 => a :=
      { parity_eq := fun _ => hp
        separated := fun i j hij => absurd (Fin.ext (by omega)) hij
        not_marked := fun h' => hm' (hy.marked_iff.2 h')
        not_marked_near := fun _ h' => hm' ((hy.trans hs).marked_iff.2 h')
        not_marked_far := fun i => i.elim0 }
    refine ih (hP.poke hL h hs hfree) (.inr (0, true, false, true)) ?_
      (hg.inr_notMem_gate h hfree _) ?_
    · rw [hg.farEnd_inl h hfree]
      exact Relation.ReflTransGen.trans (inl_mem_alphaSide (hg.canPush h) (hx.trans ha))
        (inr_mem_alphaSide (hg.canPush h))
    · have hyx : hg.lines.distAcross x = hg.lines.distAcross y := LineMap.distAcross_congr hy
      have h1 := reachAcross_inl h hs ((hP.isCoveredAcross hL).reach (L.toMap.fB y))
        (by omega)
      have h2 : (poked h).SameFace (.inl (L.toMap.fB y)) (.inr (0, true, false, true)) :=
        .single (.inr (push_sB_betaEnd h true true).symm)
      exact ((hg.linesPoke h hfree).symm.reachAcross (h1.face h2)).distAcross_le.trans_lt (by omega)

/-- A marked side stays marked. -/
theorem hasMarkedSide (f : Bool) : IsGateClass P₀ fun L t => P L t ∧ HasMarkedSide f L t where
  isFingerClass := hP.isFingerClass
  mem hL := hP.mem hL.1
  fixedB_fA hL := hP.fixedB_fA hL.1
  isGate hL := hP.isGate hL.1
  poke {L t} hL {s a} h hs hfree := by
    obtain ⟨y, hy, hm⟩ := hL.2
    refine ⟨hP.poke hL.1 h hs hfree, .inl y, ?_, hm⟩
    rw [(hP.isGate hL.1).farEnd_inl h hfree]
    exact inl_mem_alphaSide ((hP.isGate hL.1).canPush h) hy

/-- A beta edge at the gate goes on to a free edge or to a marked face. -/
theorem exists_mem_side (hL : P L t) {x : L.toMap.Dart} (hx : ¬ L.fixedB x) :
    ∃ y ∈ L.toMap.side x,
      (hP.isGate hL).lines.toMap.marked y ∨ ¬ (hP.isGate hL).lines.fixedB y := by
  have hg := hP.isGate hL
  obtain ⟨c, hc, hu, -⟩ := hg.exists_line
  have ht : ¬ L.fixedB t := fun h =>
    hc.free hu ((hP.isFingerClass.fixedB_sB (hP.mem hL) t).2 h)
  by_cases hxg : L.toMap.fB x ∈ gate L.toMap t
  · refine ⟨L.toMap.fA (L.toMap.fB t), (fA_mem_side _).2 ?_, ?_⟩
    · exact L.toMap.fB_fB x ▸ fB_mem_side (hg.mem_side hxg)
    · refine or_iff_not_imp_left.2 fun h => not_or.2 ⟨fun h' => ht ?_, not_or.2
        ⟨fun h' => h (.inr h'), fun h' => hg.not_marked_of_mem h' ?_⟩⟩
      · rwa [hP.fixedB_fA hL, hP.isFingerClass.fixedB_fB (hP.mem hL)] at h'
      · rw [L.toMap.fA_fB, L.toMap.fB_fB]
        exact hg.marked
  · by_cases hxg' : x ∈ gate L.toMap t
    · exact ⟨x, .refl, .inl (.inr hxg')⟩
    · exact ⟨x, .refl, .inr (not_or.2 ⟨hx, not_or.2 ⟨hxg', hxg⟩⟩)⟩

/-- **The maps with the marked gates are a class for the algorithm.** -/
theorem lines : IsFingerClass fun L' =>
    ∃ (L : LineMap) (t : L.toMap.Dart) (hL : P L t), Nonempty ((hP.isGate hL).lines.Iso L') where
  poke := by
    rintro L' ⟨L, t, hL, ⟨g⟩⟩ s a h hs hfree
    have h' := g.symm.canPush h
    have hf' : ¬ (hP.isGate hL).lines.fixedB (g.symm.toEquiv s) := fun e =>
      hfree ((g.symm.fixedB s).1 e)
    exact ⟨_, _, hP.poke hL h' (g.symm.sameFace hs) hf',
      ⟨((hP.isGate hL).linesPoke h' hf').trans (g.symm.poke h).symm⟩⟩
  isCoveredAcross := by
    rintro L' ⟨L, t, hL, ⟨g⟩⟩
    exact g.isCoveredAcross (hP.isCoveredAcross hL)
  isCovered_swap := by
    rintro L' ⟨L, t, hL, ⟨g⟩⟩
    have key : ∀ {k} {x : (swapMap L.toMap).Dart}, (swapMap L.toMap).Reach k x →
        (swapMap (hP.isGate hL).lines.toMap).Reach k x := fun h => by
      induction h with
      | marked hm => exact .marked (.inl hm)
      | face _ hs ih => exact ih.face hs
      | cross _ ih => exact ih.cross
    exact g.swap.isCovered fun x =>
      (hP.isFingerClass.isCovered_swap (hP.mem hL) x).imp fun _ h => key h
  fixedA := by
    rintro L' ⟨L, t, hL, ⟨g⟩⟩ x
    obtain ⟨x, rfl⟩ := g.toEquiv.surjective x
    exact (g.fixedA x).2 (hP.isFingerClass.fixedA (hP.mem hL) x)
  fixedB_fB := by
    rintro L' ⟨L, t, hL, ⟨g⟩⟩ x
    obtain ⟨x, rfl⟩ := g.toEquiv.surjective x
    rw [g.fB, g.fixedB, g.fixedB]
    exact hP.fixedB_fB hL x
  fixedB_sB := by
    rintro L' ⟨L, t, hL, ⟨g⟩⟩ x
    obtain ⟨x, rfl⟩ := g.toEquiv.surjective x
    rw [g.sB, g.fixedB, g.fixedB]
    refine or_congr (hP.isFingerClass.fixedB_sB (hP.mem hL) x)
      (or_congr (hP.isGate hL).sB_mem_gate ?_)
    show L.toMap.fB (L.toMap.sB x) ∈ _ ↔ _
    rw [← L.toMap.sB_fB]
    exact (hP.isGate hL).sB_mem_gate
  side := by
    rintro L' ⟨L, t, hL, ⟨g⟩⟩ x -
    obtain ⟨x, rfl⟩ := g.toEquiv.surjective x
    have key : ∃ y ∈ L.toMap.side x,
        (hP.isGate hL).lines.toMap.marked y ∨ ¬ (hP.isGate hL).lines.fixedB y := by
      by_cases hx : L.fixedB x
      · obtain ⟨y, hy, hm | hf⟩ := hP.isFingerClass.side (hP.mem hL) x hx
        · exact ⟨y, hy, .inl (.inl hm)⟩
        · obtain ⟨z, hz, h⟩ := hP.exists_mem_side hL hf
          exact ⟨z, Relation.ReflTransGen.trans hy hz, h⟩
      · exact hP.exists_mem_side hL hx
    obtain ⟨y, hy, h⟩ := key
    exact ⟨g.toEquiv y, Relation.ReflTransGen.lift g.toEquiv
      (fun a _ hab => hab.imp (fun e => (g.sB a).symm ▸ congrArg g.toEquiv e)
        fun e => (g.fA a).symm ▸ congrArg g.toEquiv e) _ _ hy,
      h.imp (g.marked y).2 (g.fixedB y).not.2⟩

/-- **Fingers off the gate leave only bigons and squares** off the marked faces, with a marked face
on each side of the second line. -/
theorem exists_half_le_two (hL : P L t) :
    ∃ L' t', P L' t' ∧ HasMarkedSide false L' t' ∧ HasMarkedSide true L' t' ∧
      ∀ x, ¬ L'.toMap.marked x → L'.toMap.half x ≤ 2 := by
  obtain ⟨L₁, t₁, hL₁⟩ := hP.exists_hasMarkedSide false hL
  obtain ⟨L₂, t₂, hL₂⟩ := (hP.hasMarkedSide false).exists_hasMarkedSide true hL₁
  obtain ⟨L₃, ⟨L', t', hL', ⟨g⟩⟩, h⟩ := BorderedNice.exists_half_le_two
    ((hP.hasMarkedSide false).hasMarkedSide true).lines ⟨L₂, t₂, hL₂, ⟨.refl _⟩⟩
  refine ⟨L', t', hL'.1.1, hL'.1.2, hL'.2, fun x hx => ?_⟩
  have hg := hP.isGate hL'.1.1
  by_cases hxg : x ∈ gate L'.toMap t'
  · exact hg.half_le_two hxg
  · exact (g.half_eq x).symm.trans_le (h _ ((g.marked x).not.2 (not_or.2 ⟨hx, hxg⟩)))

end IsGateClass

end FurtherProofs.BorderedSlides
