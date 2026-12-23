/-
The potential and the exactness of the glued web of a stage.
-/
import Canon.Lemmas.FoamCategories.Comparison.StagePieces

/-!
# The factorization of a stage at a tuple of states

In a marked web the segments inside cancel from the potential, so the glued web of a stage has
the potential of the word of its two ends.  Its segments have ranks, falling from the bottom to
the top, so its rows are exact.

* `FoamCat.MarkedWeb.sum_rowLeft_mul_rowRight_eq_boundary`: the potential of a web whose ends
  are known to leave or to enter it.
* `FoamCat.sum_rowLeft_mul_rowRight_stage`: **the potential of a stage**.
* `FoamCat.isExact_rowRight_stage`: **the rows of a stage are exact**.
-/

noncomputable section

namespace FoamCat

open MvPolynomial

/-- The sum over a list with the segments inside and some ends is the sum over those. -/
theorem sum_map_of_mem_iff {α β M : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
    [AddCommMonoid M] {S : List (α ⊕ β)} (hS : S.Nodup) (p : α → Prop) [DecidablePred p]
    (hp : ∀ a, Sum.inl a ∈ S ↔ p a) (hr : ∀ b, Sum.inr b ∈ S) (f : α ⊕ β → M) :
    (S.map f).sum = (∑ a with p a, f (Sum.inl a)) + ∑ b, f (Sum.inr b) := by
  rw [← List.sum_toFinset f hS, ← Finset.sum_disjSum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext (a | b) <;> simp [hp, hr]

/-- **The potential of a web sees only its ends**: those that leave it minus those that enter
it. -/
theorem MarkedWeb.sum_rowLeft_mul_rowRight_eq_boundary {B : Type} {col : B → ℕ} [Fintype B]
    (W : MarkedWeb B col) [Fintype W.Inner] (K : Type) [Field K] [CharZero K] (N : ℕ)
    (p : B → Prop) [DecidablePred p]
    (hp : ∀ b, Sum.inl b ∈ (List.ofFn W.outs).flatten ↔ p b) :
    ∑ r, W.rowLeft K N r * W.rowRight K r = W.boundaryInclusion K
      ((∑ b with p b, boundaryPower K col N b) - ∑ b with ¬p b, boundaryPower K col N b) := by
  classical
  rw [W.sum_rowLeft_mul_rowRight_eq_flatten, sum_map_of_mem_iff W.outs_nodup p hp
    (fun s => (W.inner_mem s).1), sum_map_of_mem_iff W.ins_nodup (fun b => ¬p b)
    (fun b => by rw [← hp b, W.boundary_mem b, not_not]) (fun s => (W.inner_mem s).2),
    add_sub_add_right_eq_sub, map_sub, map_sum, map_sum]
  simp only [W.boundaryInclusion_boundaryPower]

namespace IsGluing

variable {E I : Type} {colE : E → ℕ} {colI : I → ℕ} {m : ℕ} {B : Fin m → Type}
  {col : ∀ i, B i → ℕ} {W : ∀ i, MarkedWeb (B i) (col i)} {φ : ∀ i, B i → E ⊕ I}
  [Fintype I]

/-- An end leaves the glued web exactly if it leaves a piece. -/
theorem inl_mem_outs_web_iff (h : IsGluing colE colI W φ) (e : E) :
    Sum.inl e ∈ (List.ofFn h.web.outs).flatten ↔
      ∃ x ∈ leavingEnds W, φ x.1 x.2 = Sum.inl e := by
  refine (mem_flatten_glued (fun i => (W i).outs) _).trans ⟨?_, ?_⟩
  · rintro ⟨i, b | s, hx, he⟩
    · refine ⟨⟨i, b⟩, hx, ?_⟩
      rcases hb : φ i b <;> simp_all [glueSegment]
      exact Sum.inl.inj he
    · cases he
  · rintro ⟨⟨i, b⟩, hx, he⟩
    exact ⟨i, Sum.inl b, hx, by
      show Sum.map id Sum.inl (φ i b) = Sum.inl e
      rw [show φ i b = _ from he]
      rfl⟩

end IsGluing

open Diagram.Layered

variable {n : ℕ}

namespace TokenLayer

/-- The rank of a place at the top of a layer, above the base of the layer: `1` at the top of
the strand of a crossing that leaves it first. -/
def topOffset : TokenLayer n → ℕ → ℕ
  | (_, .inl f, _), _ => f.elim
  | (p, .inr (.inr (.inr _)), _), a => if a = p.length + 1 then 1 else 0
  | (_, .inr _, _), _ => 0

/-- The ranks at the top of a layer stay below the base of the layer under it. -/
theorem topOffset_lt : ∀ (l : TokenLayer n) (a : ℕ), topOffset l a < 4
  | (_, .inl f, _), _ => f.elim
  | (_, .inr (.inl _), _), _ => by simp [topOffset]
  | (_, .inr (.inr (.inl _)), _), _ => by simp [topOffset]
  | (p, .inr (.inr (.inr _)), _), a => by
    simp only [topOffset]
    split_ifs <;> omega

/-- The rank of a segment inside a piece, above the base of its layer. -/
def innerOffset (l : TokenLayer n) (t : State l) : ∀ j : Index l, (pieceWeb l t j).Inner → ℕ
  | .inl _ => Empty.elim
  | .inr (.inl _) => Empty.elim
  | .inr (.inr ()) =>
    match l, t with
    | (_, .inl f, _), _ => f.elim
    | (_, .inr (.inl _), _), _ => Empty.elim
    | (_, .inr (.inr (.inl _)), _), _ => Empty.elim
    | (_, .inr (.inr (.inr _)), _), _ => ![3, 2, 3, 1]

/-- The rank of a segment of a piece, from the ranks of the places of its layer. -/
def pieceRank (l : TokenLayer n) (t : State l) (base : ℕ) (g : End l → ℕ) (j : Index l) :
    Fin (pieceEnds l j) ⊕ (pieceWeb l t j).Inner → ℕ :=
  Sum.elim (fun b => g (pieceEnd l j b)) fun s => base + innerOffset l t j s

/-- If the places at the top of a layer are just above its base and those at its bottom well
above, the segments that leave a vertex of a piece have one rank, below those that enter it. -/
theorem pieceRank_vertex (l : TokenLayer n) (t : State l) (base : ℕ) (g : End l → ℕ)
    (hr : ∀ a, g (.inr a) = base + topOffset l a) (hl : ∀ a, base + 4 ≤ g (.inl a))
    (j : Index l) (v : Fin (pieceWeb l t j).numVertices) :
    (∀ s ∈ (pieceWeb l t j).outs v, ∀ r ∈ (pieceWeb l t j).outs v,
        pieceRank l t base g j s = pieceRank l t base g j r) ∧
      ∀ s ∈ (pieceWeb l t j).outs v, ∀ r ∈ (pieceWeb l t j).ins v,
        pieceRank l t base g j s < pieceRank l t base g j r := by
  have hlt : ∀ a b, g (.inr a) < g (.inl b) := fun a b => by
    have := hl b
    have := topOffset_lt l a
    rw [hr]
    omega
  rcases j with i | i | ⟨⟩
  · change (∀ s ∈ [(Sum.inl 0 : Fin 2 ⊕ Empty)], ∀ r ∈ [(Sum.inl 0 : Fin 2 ⊕ Empty)], _) ∧
      ∀ s ∈ [(Sum.inl 0 : Fin 2 ⊕ Empty)], ∀ r ∈ [(Sum.inl 1 : Fin 2 ⊕ Empty)], _
    simp only [List.forall_mem_singleton, true_and]
    exact hlt _ _
  · change (∀ s ∈ [(Sum.inl 0 : Fin 2 ⊕ Empty)], ∀ r ∈ [(Sum.inl 0 : Fin 2 ⊕ Empty)], _) ∧
      ∀ s ∈ [(Sum.inl 0 : Fin 2 ⊕ Empty)], ∀ r ∈ [(Sum.inl 1 : Fin 2 ⊕ Empty)], _
    simp only [List.forall_mem_singleton, true_and]
    exact hlt _ _
  · obtain ⟨p, f | z | z | ⟨x, y, over⟩, q⟩ := l
    · exact f.elim
    · change (∀ s ∈ [(Sum.inl 2 : Fin 3 ⊕ Empty)], ∀ r ∈ [(Sum.inl 2 : Fin 3 ⊕ Empty)], _) ∧
        ∀ s ∈ [(Sum.inl 2 : Fin 3 ⊕ Empty)], ∀ r ∈ [(Sum.inl 0 : Fin 3 ⊕ Empty), Sum.inl 1], _
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
        true_and]
      exact ⟨hlt _ _, hlt _ _⟩
    · change (∀ s ∈ [(Sum.inl 0 : Fin 3 ⊕ Empty), Sum.inl 1],
          ∀ r ∈ [(Sum.inl 0 : Fin 3 ⊕ Empty), Sum.inl 1], _) ∧
        ∀ s ∈ [(Sum.inl 0 : Fin 3 ⊕ Empty), Sum.inl 1], ∀ r ∈ [(Sum.inl 2 : Fin 3 ⊕ Empty)], _
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
        true_and]
      have h0 : ∀ a, g (.inr a) = base := fun a => (hr a).trans (Nat.add_zero base)
      exact ⟨⟨(h0 ⟨p.length, _⟩).trans (h0 ⟨p.length + 1, _⟩).symm,
        (h0 ⟨p.length + 1, _⟩).trans (h0 ⟨p.length, _⟩).symm⟩, hlt _ _, hlt _ _⟩
    · let R : Fin 4 ⊕ Fin 4 → ℕ :=
        pieceRank (p, .inr (.inr (.inr (x, y, over))), q) t base g (.inr (.inr ()))
      let O : Fin 4 → List (Fin 4 ⊕ Fin 4) :=
        ![[Sum.inr 1], [Sum.inr 0, Sum.inr 2], [Sum.inl 2, Sum.inr 3], [Sum.inl 3]]
      let I : Fin 4 → List (Fin 4 ⊕ Fin 4) :=
        ![[Sum.inl 0, Sum.inr 0], [Sum.inl 1], [Sum.inr 1], [Sum.inr 3, Sum.inr 2]]
      have e₀ : base + 4 ≤ R (.inl 0) := hl ⟨p.length + 1, by simp [dom, tokensIn]⟩
      have e₁ : base + 4 ≤ R (.inl 1) := hl ⟨p.length, by simp [dom, tokensIn]⟩
      have e₂ : R (.inl 2) = base + 1 :=
        (hr ⟨p.length + 1, by simp [cod, tokensOut]⟩).trans (by simp [topOffset])
      have e₃ : R (.inl 3) = base :=
        (hr ⟨p.length, by simp [cod, tokensOut]⟩).trans (by simp [topOffset])
      have f₀ : R (.inr 0) = base + 3 := rfl
      have f₁ : R (.inr 1) = base + 2 := rfl
      have f₂ : R (.inr 2) = base + 3 := rfl
      have f₃ : R (.inr 3) = base + 1 := rfl
      change Fin 4 at v
      change (∀ s ∈ O v, ∀ r ∈ O v, R s = R r) ∧ ∀ s ∈ O v, ∀ r ∈ I v, R s < R r
      fin_cases v <;> simp [O, I, e₂, e₃, f₀, f₁, f₂, f₃] <;> omega

end TokenLayer

variable {u v : List (Option (Strand n))} {ls : List (TokenLayer n)}

/-- The rank of a mark: the distance of its region from the top, refined at crossings. -/
def markRank (u : List (Option (Strand n))) (ls : List (TokenLayer n)) (x : StageMark u ls) : ℕ :=
  4 * (ls.length - x.1) + if _h : (x.1 : ℕ) = 0 then 0
    else TokenLayer.topOffset (ls[(x.1 : ℕ) - 1]'(by omega)) x.2

variable (h : IsTokenPath u ls v) (hL : 0 < ls.length) (τ : StageStates ls)
  (hτ : ∀ i, TokenLayer.Fitting _ (τ i))

/-- The rank of a segment of the glued web of a stage. -/
def stageRank : StageEnd u v ⊕ (InnerMark u ls ⊕ Σ j, (stagePieces ls τ j).Inner) → ℕ :=
  Sum.elim (fun e => markRank u ls ((markEquiv h hL).symm (.inl e)))
    (Sum.elim (fun s => markRank u ls ((markEquiv h hL).symm (.inr s))) fun x =>
      4 * (ls.length - ((stagePieceEquiv ls x.1).1 + 1)) +
        TokenLayer.innerOffset _ _ _ x.2)

/-- The rank in the glued web is the rank in the piece. -/
theorem stageRank_glueSegment (j : Fin (pieceCount ls))
    (s : Fin (stagePieceEnds ls j) ⊕ (stagePieces ls τ j).Inner) :
    stageRank h hL τ (glueSegment (stagePieces ls τ) (stageMarks h hL) j s) =
      TokenLayer.pieceRank _ _ (4 * (ls.length - ((stagePieceEquiv ls j).1 + 1)))
        (fun e => markRank u ls (layerMark h (stagePieceEquiv ls j).1 e))
        (stagePieceEquiv ls j).2 s := by
  rcases s with b | s
  · obtain ⟨x, hx⟩ : ∃ x, x = layerMark h (stagePieceEquiv ls j).1
        (TokenLayer.pieceEnd _ (stagePieceEquiv ls j).2 b) := ⟨_, rfl⟩
    have e : stageMarks h hL j b = markEquiv h hL x := by rw [hx]; rfl
    show stageRank h hL τ (Sum.map id Sum.inl (stageMarks h hL j b)) = markRank u ls (layerMark h
      (stagePieceEquiv ls j).1 (TokenLayer.pieceEnd _ (stagePieceEquiv ls j).2 b))
    rw [e, ← hx]
    rcases hm : markEquiv h hL x with m | m
    · show markRank u ls ((markEquiv h hL).symm (Sum.inl m)) = markRank u ls x
      rw [← hm, Equiv.symm_apply_apply]
    · show markRank u ls ((markEquiv h hL).symm (Sum.inr m)) = markRank u ls x
      rw [← hm, Equiv.symm_apply_apply]
  · rfl

include hτ in
/-- **The rows of the glued web of a stage are exact.** -/
theorem isExact_rowRight_stage (K : Type) [Field K] [CharZero K] :
    Koszul.IsExact ((isGluing_stagePieces h hL τ hτ).web.rowRight K) := by
  have key := fun (j : Fin (pieceCount ls)) => TokenLayer.pieceRank_vertex _
    (τ (stagePieceEquiv ls j).1) (4 * (ls.length - ((stagePieceEquiv ls j).1 + 1)))
    (fun e => markRank u ls (layerMark h (stagePieceEquiv ls j).1 e))
    (fun a => by simp [markRank, layerMark])
    (fun a => by
      simp only [markRank, layerMark, Sum.elim_inl, Fin.val_castSucc]
      omega)
    (stagePieceEquiv ls j).2
  refine (isGluing_stagePieces h hL τ hτ).isExact_rowRight_web K (stageRank h hL τ)
    (fun j w s hs r hr => ?_) fun j w s hs r hr => ?_
  · rw [stageRank_glueSegment, stageRank_glueSegment]
    exact (key j w).1 s hs r hr
  · rw [stageRank_glueSegment, stageRank_glueSegment]
    exact (key j w).2 s hs r hr

include hτ in
/-- An end of a stage leaves its glued web exactly if it is at the top. -/
theorem inl_mem_outs_stage_iff (e : StageEnd u v) :
    Sum.inl e ∈ (List.ofFn (isGluing_stagePieces h hL τ hτ).web.outs).flatten ↔ e.isRight := by
  rw [IsGluing.inl_mem_outs_web_iff]
  have hout : ∀ j (b : Fin (stagePieceEnds ls j)),
      (⟨j, b⟩ : Σ j, Fin (stagePieceEnds ls j)) ∈ leavingEnds (stagePieces ls τ) ↔
        (TokenLayer.pieceEnd _ (stagePieceEquiv ls j).2 b).isRight :=
    fun j b => (TokenLayer.inl_mem_iff _ _ _ b).1
  have key : (((markEquiv h hL).symm (Sum.inl e)).1 : ℕ) ≠ 0 ↔ e.isRight := by
    rcases e with a | a
    · exact iff_of_false (not_not_intro rfl) (by simp)
    · exact iff_of_true (show (Fin.last ls.length : ℕ) ≠ 0 by simpa using hL.ne') rfl
  rw [← key, ← exists_isRight_iff h]
  constructor
  · rintro ⟨⟨j, b⟩, hy, hy'⟩
    exact ⟨⟨_, _⟩, (hout j b).1 hy,
      ((Equiv.symm_apply_apply _ _).symm.trans (congrArg (markEquiv h hL).symm hy') :)⟩
  · rintro ⟨⟨i, z⟩, hz, hz'⟩
    obtain ⟨⟨j, b⟩, hb⟩ := (TokenLayer.bijective_pieceEnd ls[(i : ℕ)]).2 z
    obtain ⟨c, hc⟩ := (stagePieceEquiv ls).surjective ⟨i, j⟩
    obtain ⟨b', hb₁, hb₂⟩ : ∃ b' : Fin (stagePieceEnds ls c),
        (TokenLayer.pieceEnd _ (stagePieceEquiv ls c).2 b').isRight ∧
          layerMark h (stagePieceEquiv ls c).1
            (TokenLayer.pieceEnd _ (stagePieceEquiv ls c).2 b') =
          (markEquiv h hL).symm (Sum.inl e) := by
      refine (?_ : ∀ x : StagePieceIndex ls, x = ⟨i, j⟩ →
        ∃ b' : Fin (TokenLayer.pieceEnds _ x.2), (TokenLayer.pieceEnd _ x.2 b').isRight ∧
          layerMark h x.1 (TokenLayer.pieceEnd _ x.2 b') = (markEquiv h hL).symm (Sum.inl e)) _ hc
      rintro x rfl
      refine ⟨b, ?_, ?_⟩
      · rw [show TokenLayer.pieceEnd _ j b = z from hb]
        exact hz
      · rw [show TokenLayer.pieceEnd _ j b = z from hb]
        exact hz'
    exact ⟨⟨c, b'⟩, (hout c b').2 hb₁,
      ((congrArg (markEquiv h hL) hb₂).trans (Equiv.apply_symm_apply _ _) :)⟩

include hτ in
/-- **The potential of the glued web of a stage is that of its two ends.** -/
theorem sum_rowLeft_mul_rowRight_stage (K : Type) [Field K] [CharZero K] (N : ℕ) :
    ∑ r, (isGluing_stagePieces h hL τ hτ).web.rowLeft K N r *
        (isGluing_stagePieces h hL τ hτ).web.rowRight K r =
      (isGluing_stagePieces h hL τ hτ).web.boundaryInclusion K
        (endPotential K (u.map tokenLabel) (v.map tokenLabel) N) := by
  classical
  have : Fintype (isGluing_stagePieces h hL τ hτ).web.Inner := Fintype.ofFinite _
  rw [(isGluing_stagePieces h hL τ hτ).web.sum_rowLeft_mul_rowRight_eq_boundary K N
    (fun e => e.isRight = true) (inl_mem_outs_stage_iff h hL τ hτ)]
  refine congrArg _ (congrArg₂ (· - ·) ?_ ?_) <;>
    rw [Finset.sum_filter, Fintype.sum_sum_type] <;> simp

end FoamCat

end
