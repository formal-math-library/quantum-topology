/-
The order of the legs in the configurations of a decomposition.
-/
import Canon.Lemmas.Jacobi.Ring.SumRegion
import Mathlib.Data.List.Sort

/-!
# The order of the legs

Off a null set the configurations that a decomposition allows are those of the cell of its pattern
in which its pieces come in the order of their parameters, the diagram of one line in that of its
own, and the legs of each piece in the order of their numbers.

## Main definitions

* `Jacobi.ThinRing.Decomposition.IsOrdered`, `Jacobi.ThinRing.Decomposition.IsSeparated`

## Main results

* `Jacobi.ThinRing.Decomposition.mem_lineSet_iff`
* `Jacobi.ThinRing.Decomposition.valid_pattern`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set

noncomputable section

namespace Jacobi.ThinRing

open Strands TangleDiagram Diagram
open Convergence (Config)

/-- A merge of two lists is ordered if both are, ties do not occur across and smaller keys come
first. -/
theorem pairwise_merge_of_key {α : Type*} (r : α → α → Prop) (f : α → ℝ)
    (hlt : ∀ x y, f x < f y → r x y) (hle : ∀ x y, r x y → f x ≤ f y) :
    ∀ l₁ l₂ : List α, (∀ x ∈ l₁, ∀ y ∈ l₂, f x ≠ f y) → l₁.Pairwise r → l₂.Pairwise r →
      (l₁.merge l₂ fun x y => decide (f x ≤ f y)).Pairwise r
  | [], l₂, _, _, h₂ => by simpa using h₂
  | x :: l₁, [], _, h₁, _ => by simpa using h₁
  | x :: l₁, y :: l₂, hne, h₁, h₂ => by
    have ih₁ := pairwise_merge_of_key r f hlt hle l₁ (y :: l₂)
      (fun a ha => hne a (List.mem_cons_of_mem _ ha)) h₁.of_cons h₂
    have ih₂ := pairwise_merge_of_key r f hlt hle (x :: l₁) l₂
      (fun a ha b hb => hne a ha b (List.mem_cons_of_mem _ hb)) h₁ h₂.of_cons
    have hxy := hne x List.mem_cons_self y List.mem_cons_self
    rw [List.cons_merge_cons]
    by_cases h : f x ≤ f y
    · rw [if_pos (decide_eq_true h)]
      refine List.pairwise_cons.2 ⟨fun w hw => ?_, ih₁⟩
      rcases List.mem_merge.1 hw with hw | hw
      · exact (List.pairwise_cons.1 h₁).1 w hw
      · have hxy' : f x < f y := lt_of_le_of_ne h hxy
        rcases List.mem_cons.1 hw with rfl | hw
        exacts [hlt _ _ hxy', hlt _ _ (hxy'.trans_le (hle _ _ ((List.pairwise_cons.1 h₂).1 w hw)))]
    · rw [if_neg (by simpa using lt_of_not_ge h)]
      refine List.pairwise_cons.2 ⟨fun w hw => ?_, ih₂⟩
      rcases List.mem_merge.1 hw with hw | hw
      · rcases List.mem_cons.1 hw with rfl | hw
        exacts [hlt _ _ (lt_of_not_ge h),
          hlt _ _ ((lt_of_not_ge h).trans_le (hle _ _ ((List.pairwise_cons.1 h₁).1 w hw)))]
      · exact (List.pairwise_cons.1 h₂).1 w hw

/-- Legs of one piece with one number are one leg. -/
theorem legNumber_inj : ∀ {n : ℕ} (Q : List (Piece n)) {l l'},
    pieceIndex Q (Sum.inr l) = pieceIndex Q (Sum.inr l') → legNumber Q l = legNumber Q l' → l = l'
  | _, [], l, _, _, _ => Empty.elim l
  | _, _ :: Q, Sum.inl l, Sum.inl l', _, h => congrArg Sum.inl (Fin.ext h)
  | _, _ :: _, Sum.inl _, Sum.inr _, e, _ => absurd e.symm (Fin.succ_ne_zero _)
  | _, _ :: _, Sum.inr _, Sum.inl _, e, _ => absurd e (Fin.succ_ne_zero _)
  | _, _ :: Q, Sum.inr _, Sum.inr _, e, h =>
    congrArg Sum.inr (legNumber_inj Q (Fin.succ_inj.mp e) h)

/-- The first leg of a piece has the number zero. -/
theorem legNumber_pieceRoot : ∀ {n : ℕ} (Q : List (Piece n)) v, legNumber Q (pieceRoot Q v) = 0
  | _, [], v => by rcases v with v | l <;> exact Empty.elim ‹_›
  | _, _ :: _, Sum.inl (Sum.inl _) => rfl
  | _, _ :: Q, Sum.inl (Sum.inr v) => legNumber_pieceRoot Q (Sum.inl v)
  | _, _ :: _, Sum.inr (Sum.inl _) => rfl
  | _, _ :: Q, Sum.inr (Sum.inr l) => legNumber_pieceRoot Q (Sum.inr l)

/-- The strands of a piece do not go down along the numbers of its legs. -/
theorem pieceColour_mono : ∀ {n : ℕ} (Q : List (Piece n)) {l l'},
    pieceIndex Q (Sum.inr l) = pieceIndex Q (Sum.inr l') → legNumber Q l ≤ legNumber Q l' →
      pieceColour Q l ≤ pieceColour Q l'
  | _, [], l, _, _, _ => Empty.elim l
  | _, P :: _, Sum.inl _, Sum.inl _, _, h => P.monotone (Fin.le_def.2 h)
  | _, _ :: _, Sum.inl _, Sum.inr _, e, _ => absurd e.symm (Fin.succ_ne_zero _)
  | _, _ :: _, Sum.inr _, Sum.inl _, e, _ => absurd e (Fin.succ_ne_zero _)
  | _, _ :: Q, Sum.inr _, Sum.inr _, e, h => pieceColour_mono Q (Fin.succ_inj.mp e) h

/-- Every piece has a leg. -/
theorem exists_pieceIndex : ∀ {n : ℕ} (Q : List (Piece n)) (i : Fin Q.length),
    ∃ l, pieceIndex Q (Sum.inr l) = i
  | _, [], i => i.elim0
  | _, P :: _, ⟨0, _⟩ => ⟨Sum.inl (0 : Fin (P.s + 1)), rfl⟩
  | _, _ :: Q, ⟨i + 1, h⟩ => by
    obtain ⟨l, hl⟩ := exists_pieceIndex Q ⟨i, Nat.lt_of_succ_lt_succ h⟩
    exact ⟨Sum.inr l, congrArg Fin.succ hl⟩

namespace Decomposition

variable {R : RingData} {t s : ℕ} (δ : Decomposition R.laps t s)

/-- The pieces in the order of their parameters, the diagram of one line in that of its legs and
the legs of each piece in that of their numbers. -/
structure IsOrdered (z : Config t s) : Prop where
  pieces : StrictMono (parameters (fun P => movingPieceParameter P) δ.pieces (δ.coordinates z).1)
  rest : StrictMono (δ.coordinates z).2.1
  legs : ∀ l l', pieceIndex δ.pieces (Sum.inr l) = pieceIndex δ.pieces (Sum.inr l') →
    legNumber δ.pieces l < legNumber δ.pieces l' →
      δ.legEquiv (Sum.inl l) < δ.legEquiv (Sum.inl l')

/-- Different anchors at different parameters, none at the cut, and lone vertices apart. -/
structure IsSeparated (P : Pattern t s R.laps) (z : Config t s) : Prop where
  param : ∀ a b, P.IsAnchor (Sum.inr a) → P.IsAnchor (Sum.inr b) → z.1 a = z.1 b → a = b
  ne_zero : ∀ a, z.1 a ≠ 0
  point : ∀ v w, P.IsLone v → P.IsLone w →
    Diagram.knotPosition R.base z v = Diagram.knotPosition R.base z w → v = w

variable {δ}

/-- An ordered decomposition gives a valid pattern. -/
theorem valid_pattern (h : ∀ l l', pieceIndex δ.pieces (Sum.inr l) = pieceIndex δ.pieces (Sum.inr l') →
    legNumber δ.pieces l < legNumber δ.pieces l' →
      δ.legEquiv (Sum.inl l) < δ.legEquiv (Sum.inl l')) : δ.pattern.Valid := by
  refine ⟨δ.idem_pattern, fun w => ?_, δ.lap_self_pattern⟩
  obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := δ.exists_vertexIndex_eq w
  · rw [δ.anchor_pieces]
    rcases v with v | l
    · exact (δ.legEquiv _).isLt.le.trans (Nat.le_add_right _ _)
    · rcases eq_or_ne (pieceRoot δ.pieces (Sum.inr l)) l with e | e
      · rw [e]
        exact le_rfl
      · have hi := (pieceIndex_pieceRoot δ.pieces (Sum.inr l)).1
        refine Fin.le_def.1 (h _ _ hi ?_).le
        rw [legNumber_pieceRoot]
        exact Nat.pos_of_ne_zero fun h0 => e (legNumber_inj δ.pieces hi
          (by rw [h0, legNumber_pieceRoot]))
  · rw [δ.anchor_rest]

theorem anchorParam_rest (z : Config t s) (l : Fin δ.legs) :
    δ.pattern.anchorParam z (δ.legEquiv (Sum.inr l)) = (δ.coordinates z).2.1 l := by
  rw [δ.coordinates_apply, δ.linePart_fst]
  exact congrArg (Sum.elim (fun _ => 0) z.1) (δ.anchor_rest (Sum.inr l))

/-- The parameters along the line are those of the anchors. -/
theorem legKey_coordinates (z : Config t s) (x : (pieceLine δ.pieces).L ⊕ Fin δ.legs) :
    legKey δ.pieces (δ.rest.toTangleDiagram δ.linked)
      (parameters (fun P => movingPieceParameter P) δ.pieces (δ.coordinates z).1)
      (δ.coordinates z).2.1 x = δ.pattern.anchorParam z (δ.legEquiv x) := by
  rcases x with l | l
  · rw [δ.anchorParam_pieces]
    refine Eq.trans ?_ (parameters_listSplit δ.pieces (δ.piecesPart z) (Sum.inr l))
    rw [δ.coordinates_apply]
    rfl
  · exact (anchorParam_rest z l).symm

/-- Legs come earlier: on an earlier strand, or before on their own, or earlier in their piece. -/
def EarlierLeg (z : Config t s) (x y : (pieceLine δ.pieces).L ⊕ Fin δ.legs) : Prop :=
  δ.pattern.anchorParam z (δ.legEquiv x) < δ.pattern.anchorParam z (δ.legEquiv y) ∨
    δ.pattern.anchorParam z (δ.legEquiv x) = δ.pattern.anchorParam z (δ.legEquiv y) ∧
      ∃ l l', x = Sum.inl l ∧ y = Sum.inl l' ∧
        pieceIndex δ.pieces (Sum.inr l) = pieceIndex δ.pieces (Sum.inr l') ∧
          legNumber δ.pieces l < legNumber δ.pieces l'

/-- The legs along the circle: strand by strand, then by parameter, then by the numbers. -/
theorem pairwise_circleLegs {z : Config t s} (hz : IsSeparated δ.pattern z)
    (hp : StrictMono (parameters (fun P => movingPieceParameter P) δ.pieces (δ.coordinates z).1))
    (hr : StrictMono (δ.coordinates z).2.1) :
    (circleLegs δ.pieces (δ.rest.toTangleDiagram δ.linked) (List.finRange R.laps)
      (parameters (fun P => movingPieceParameter P) δ.pieces (δ.coordinates z).1)
      (δ.coordinates z).2.1 δ.colour).Pairwise fun x y =>
        δ.legColour (δ.legEquiv x) < δ.legColour (δ.legEquiv y) ∨
          δ.legColour (δ.legEquiv x) = δ.legColour (δ.legEquiv y) ∧ EarlierLeg z x y := by
  set τ := parameters (fun P => movingPieceParameter P) δ.pieces (δ.coordinates z).1 with hτ
  set u := (δ.coordinates z).2.1
  have hcol : ∀ x : (pieceLine δ.pieces).L ⊕ Fin δ.legs, δ.legColour (δ.legEquiv x) =
      Sum.elim (pieceColour δ.pieces) δ.colour x :=
    fun x => congrArg (Sum.elim (pieceColour δ.pieces) δ.colour) (δ.legEquiv.symm_apply_apply x)
  have hkey : ∀ l, τ (pieceIndex δ.pieces (Sum.inr l)) =
      δ.pattern.anchorParam z (δ.legEquiv (Sum.inl l)) := fun l =>
    legKey_coordinates z (Sum.inl l)
  have hmerged : (mergedLegs δ.pieces (δ.rest.toTangleDiagram δ.linked) τ u).Pairwise
      (EarlierLeg z) := by
    have e : mergedLegs δ.pieces (δ.rest.toTangleDiagram δ.linked) τ u =
        (((pieceLine δ.pieces).legs ()).map Sum.inl).merge
          ((List.finRange δ.legs).map Sum.inr) fun x y =>
            decide (δ.pattern.anchorParam z (δ.legEquiv x) ≤
              δ.pattern.anchorParam z (δ.legEquiv y)) := by
      unfold mergedLegs
      refine congrArg (fun le => List.merge _ _ le) (funext fun x => funext fun y => ?_)
      exact congrArg₂ (fun a b : ℝ => decide (a ≤ b)) (legKey_coordinates z x) (legKey_coordinates z y)
    rw [e]
    refine pairwise_merge_of_key _ _ (fun x y h => Or.inl h) (fun x y h => ?_) _ _ ?_ ?_ ?_
    · rcases h with h | h
      exacts [h.le, h.1.le]
    · intro x hx y hy he
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hy
      have hx' := δ.anchor_pieces (Sum.inr x)
      have hy' := δ.anchor_rest (Sum.inr y)
      have hval := hz.param (δ.legEquiv (Sum.inl (pieceRoot δ.pieces (Sum.inr x))))
        (δ.legEquiv (Sum.inr y))
        (((δ.anchor_pieces (Sum.inr (pieceRoot δ.pieces (Sum.inr x)))).trans (by
          rw [(pieceIndex_pieceRoot δ.pieces (Sum.inr x)).2]))) hy' (by
          refine Eq.trans ?_ (he.trans (congrArg (Sum.elim (fun _ => 0) z.1) hy'))
          exact (congrArg (Sum.elim (fun _ => 0) z.1) hx').symm)
      exact Sum.inl_ne_inr (δ.legEquiv.injective hval)
    · refine List.pairwise_map.2 (((pairwise_pieceIndex δ.pieces).and
        (pairwise_legNumber δ.pieces)).imp fun {l l'} h => ?_)
      rcases h.1.lt_or_eq with hlt | heq
      · exact Or.inl (hkey l ▸ hkey l' ▸ hp hlt)
      · exact Or.inr ⟨by rw [← hkey, ← hkey, heq], l, l', rfl, rfl, heq, h.2 heq⟩
    · exact List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun {l l'} h =>
        Or.inl (by rw [anchorParam_rest, anchorParam_rest]; exact hr h))
  refine List.pairwise_flatMap.2 ⟨fun i _ => ?_, ?_⟩
  · refine (hmerged.filter _).imp_of_mem fun {x y} hx' hy' h => Or.inr ⟨?_, h⟩
    have hx := of_decide_eq_true (List.mem_filter.1 hx').2
    have hy := of_decide_eq_true (List.mem_filter.1 hy').2
    rw [hcol, hcol]
    exact hx.trans hy.symm
  · refine (List.pairwise_lt_finRange _).imp fun {i j} hij x hx y hy => Or.inl ?_
    rw [hcol, hcol]
    exact lt_of_eq_of_lt (of_decide_eq_true (List.mem_filter.1 hx).2)
      (lt_of_lt_of_eq hij (of_decide_eq_true (List.mem_filter.1 hy).2).symm)

/-- **The configurations of a decomposition are those of its cell in which it is ordered.** -/
theorem mem_lineSet_iff {z : Config t s} (hz : IsSeparated δ.pattern z) :
    z ∈ δ.lineSet ↔ δ.IsOrdered z ∧ z ∈ δ.pattern.lineDomain δ.legColour := by
  set τ := parameters (fun P => movingPieceParameter P) δ.pieces (δ.coordinates z).1
  set u := (δ.coordinates z).2.1
  set C := circleLegs δ.pieces (δ.rest.toTangleDiagram δ.linked) (List.finRange R.laps) τ u δ.colour
  have hmov := forall_mem_movingDomain_listSplit (Ioo 0 (2 * Real.pi)) δ.pieces (δ.piecesPart z)
  have hparam : ∀ i, ∃ l, pieceIndex δ.pieces (Sum.inr l) = i :=
    fun i => exists_pieceIndex δ.pieces i
  have hτ : ∀ l, τ (pieceIndex δ.pieces (Sum.inr l)) =
      δ.pattern.anchorParam z (δ.legEquiv (Sum.inl l)) := fun l =>
    legKey_coordinates z (Sum.inl l)
  constructor
  · rintro ⟨⟨⟨hτm, hτI⟩, hdom⟩, ⟨hU, hur⟩, hpl⟩
    rw [δ.coordinates_apply] at hdom
    obtain ⟨hI, hh⟩ := hmov.1 hdom
    have hC := pairwise_circleLegs hz hτm hur
    have hplaced : C.map δ.legEquiv = List.finRange s := hpl
    have hbefore : ∀ x y, δ.legEquiv x < δ.legEquiv y →
        δ.legColour (δ.legEquiv x) < δ.legColour (δ.legEquiv y) ∨
          δ.legColour (δ.legEquiv x) = δ.legColour (δ.legEquiv y) ∧ EarlierLeg z x y := by
      intro x y hxy
      have h1 : (List.finRange s).Pairwise fun a b =>
          δ.legColour a < δ.legColour b ∨
            δ.legColour a = δ.legColour b ∧
              EarlierLeg z (δ.legEquiv.symm a) (δ.legEquiv.symm b) := by
        rw [← hplaced]
        refine List.pairwise_map.2 (hC.imp fun {x y} h => ?_)
        simpa only [δ.legEquiv.symm_apply_apply x, δ.legEquiv.symm_apply_apply y] using h
      have h2 := List.pairwise_iff_getElem.1 h1 (δ.legEquiv x) (δ.legEquiv y) (by simp) (by simp) hxy
      simpa using h2
    refine ⟨⟨hτm, hur, fun l l' hi hn => ?_⟩, fun a _ => ?_, fun a b hab => ?_⟩
    · refine lt_of_le_of_ne (le_of_not_gt fun hlt => ?_) fun e => hn.ne
        (congrArg _ (Sum.inl_injective (δ.legEquiv.injective e)))
      rcases hbefore _ _ hlt with h | ⟨-, h | ⟨-, m, m', hm, hm', -, hnum⟩⟩
      · rw [δ.legColour_pieces, δ.legColour_pieces] at h
        exact h.not_ge (pieceColour_mono δ.pieces hi hn.le)
      · rw [← hτ, ← hτ, hi] at h
        exact lt_irrefl _ h
      · cases Sum.inl_injective hm
        cases Sum.inl_injective hm'
        exact lt_asymm hn hnum
    · obtain ⟨x | x, rfl⟩ := δ.legEquiv.surjective a
      · rename_i ha
        have h := hI x
        rwa [← δ.anchorParam_pieces, Pattern.anchorParam,
          show δ.pattern.anchor (Sum.inr (δ.legEquiv (Sum.inl x))) = _ from ha] at h
      · refine ⟨lt_of_le_of_ne ?_ (hz.ne_zero _).symm, ?_⟩
        · have := (hU.1 x).1
          rwa [δ.coordinates_apply, δ.linePart_fst] at this
        · have := (hU.1 x).2
          rwa [δ.coordinates_apply, δ.linePart_fst] at this
    · obtain ⟨x, rfl⟩ := δ.legEquiv.surjective a
      obtain ⟨y, rfl⟩ := δ.legEquiv.surjective b
      rcases hbefore x y hab with h | ⟨hc, h | ⟨he, l, l', rfl, rfl, hi, hn⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨hc, Or.inl h⟩
      · refine Or.inr ⟨hc, Or.inr ⟨he, ?_⟩⟩
        rw [δ.offset_pieces, δ.offset_pieces]
        exact hh l l' hi (by rwa [δ.legColour_pieces, δ.legColour_pieces] at hc) hn
  · rintro ⟨⟨hτm, hur, hlegs⟩, hI, hord⟩
    have hV := valid_pattern hlegs
    have hu : ∀ a, δ.pattern.anchorParam z a ∈ Ioo 0 (2 * Real.pi) := fun a => by
      obtain ⟨b, hb⟩ := Pattern.exists_anchor_leg hV a
      simpa [Pattern.anchorParam, hb] using hI b (hb ▸ hV.idem _)
    have hdom : ∀ i, (δ.coordinates z).1 i ∈
        movingDomain (δ.pieces.get i).col 0 (Ioo 0 (2 * Real.pi)) := by
      rw [δ.coordinates_apply]
      refine hmov.2 ⟨fun l => δ.anchorParam_pieces z l ▸ hu _, fun l l' hi hc hn => ?_⟩
      rcases hord _ _ (hlegs l l' hi hn) with h | ⟨-, h | ⟨-, h⟩⟩
      · rw [δ.legColour_pieces, δ.legColour_pieces, hc] at h
        exact absurd h (lt_irrefl _)
      · rw [← hτ, ← hτ, hi] at h
        exact absurd h (lt_irrefl _)
      · rwa [δ.offset_pieces, δ.offset_pieces] at h
    refine ⟨⟨⟨hτm, fun i => ?_⟩, hdom⟩, ⟨⟨fun l => ?_, ?_, ?_⟩, hur⟩, ?_⟩
    · obtain ⟨l, rfl⟩ := hparam i
      exact mem_of_eq_of_mem (hτ l) (hu _)
    · rw [← anchorParam_rest]
      exact ⟨(hu _).1.le, (hu _).2⟩
    · exact ⟨_, List.IsRotated.refl _, (List.pairwise_lt_finRange _).imp fun h => hur h⟩
    · intro v w e
      refine Sum.inr_injective.sumMap Sum.inr_injective (δ.vertexIndex_injective
        (hz.point _ _ (δ.isLone_rest v) (δ.isLone_rest w) ?_))
      have hpt : ∀ v, Diagram.knotPosition R.base z (δ.vertexIndex (Sum.map Sum.inr Sum.inr v)) =
          Diagram.knotPosition R.base (δ.linePart z) v := fun v => by
        rcases v with v | l
        · ext i
          rfl
        · rfl
      rw [hpt, hpt]
      rw [δ.coordinates_apply] at e
      exact e
    · have hC := pairwise_circleLegs hz hτm hur
      have hlt : C.Pairwise fun x y => δ.legEquiv x < δ.legEquiv y := hC.imp fun {x y} h => by
        rcases lt_trichotomy (δ.legEquiv x) (δ.legEquiv y) with hxy | hxy | hxy
        · exact hxy
        · cases δ.legEquiv.injective hxy
          rcases h with h | ⟨-, h | ⟨-, l, l', rfl, e, -, hn⟩⟩
          · exact absurd h (lt_irrefl _)
          · exact absurd h (lt_irrefl _)
          · cases Sum.inl_injective e
            exact absurd hn (lt_irrefl _)
        · rcases hord _ _ hxy with h' | ⟨hc', h'⟩
          · rcases h with h | ⟨hc, -⟩
            exacts [absurd h h'.not_gt, absurd hc h'.ne']
          · rcases h with h | ⟨-, h | ⟨he, l, l', rfl, rfl, hi, hn⟩⟩
            · exact absurd hc' h.ne'
            · rcases h' with h' | ⟨h', -⟩
              exacts [absurd h h'.not_gt, absurd h' h.ne']
            · exact hlegs l l' hi hn
      refine List.Perm.eq_of_pairwise' (r := (· < ·)) ?_ (List.pairwise_lt_finRange s) ?_
      · exact List.pairwise_map.2 hlt
      · refine (List.perm_ext_iff_of_nodup ((nodup_circleLegs δ.pieces
          (δ.rest.toTangleDiagram δ.linked) τ u δ.colour
          (List.nodup_finRange R.laps)).map δ.legEquiv.injective) (List.nodup_finRange s)).2
            fun a => iff_of_true ?_ (List.mem_finRange a)
        exact List.mem_map.2 ⟨δ.legEquiv.symm a, mem_circleLegs δ.pieces (δ.rest.toTangleDiagram δ.linked) τ u δ.colour
          List.mem_finRange _,
          δ.legEquiv.apply_symm_apply a⟩

end Decomposition

end Jacobi.ThinRing

end
