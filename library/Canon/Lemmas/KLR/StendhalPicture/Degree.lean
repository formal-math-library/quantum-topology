import Canon.KLR.StendhalDegree
import Canon.Lemmas.KLR.StendhalDiagramQuotient
import Canon.Lemmas.KLR.StendhalPicture.Class

/-!
# The degree of a drawn Stendhal diagram

The degree of a picture is the sum of the degrees of its crossings and dots, and this is the degree
of its stack of pieces.
-/

universe u

namespace KLR

open KLRAlgebra (Seq lo hi)
open StendhalDiagram (Piece)
open StendhalAlgebra (Gen genDegree diagramDegree)
open WStendhalDiagram (genPieces)

variable {I : Type u} {l : ℕ} {ν : Multiset I}

/-- The degree of a crossing or dot, for the labels `i` of the black strands: a crossing of black
strands labelled `i` and `j` counts `-⟨α_i, α_j⟩`, a dot on a black strand labelled `i` counts
`⟨α_i, α_i⟩ = 2 d_i`, and a crossing of a black strand labelled `i` with the `m`-th red strand
counts `⟨α_i, λ_m⟩ = d_i λ_m^i`. -/
def eventDegree (C : QuantumGroup.CartanDatum I) (lam : Fin l → I → ℕ) (i : Seq ν) :
    Sym2 (Strand l ν) → ℤ :=
  Sym2.lift ⟨fun s t => match s, t with
    | Sum.inr a, Sum.inr b => if a = b then 2 * C.d (i a) else -C.pairing (i a) (i b)
    | Sum.inl m, Sum.inr a => C.d (i a) * lam m (i a)
    | Sum.inr a, Sum.inl m => C.d (i a) * lam m (i a)
    | Sum.inl _, Sum.inl _ => 0, by
      rintro (m | a) (m' | b)
      · rfl
      · rfl
      · rfl
      · rcases eq_or_ne a b with rfl | hab
        · rfl
        · simp only [if_neg hab, if_neg hab.symm, QuantumGroup.CartanDatum.pairing, C.symm]⟩

variable (C : QuantumGroup.CartanDatum I) {lam : Fin l → I → ℕ}

/-- The degree of an event is the degree of its piece. -/
theorem StrandRow.Draws.genDegree_eq {i : Seq ν} {r r' : StrandRow l ν} {e : Sym2 (Strand l ν)}
    {p : Piece lam ν} (h : Draws i r e p r') {g : Gen lam ν} (hg : genPieces lam g = [p]) :
    genDegree C.pairing (fun i => (C.d i : ℤ)) lam g = eventDegree C lam i e := by
  cases h with
  | dot j =>
    rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, hs⟩ | ⟨⟨m, s, t⟩, hs⟩ | ⟨⟨m, s, t⟩, hs⟩ <;>
      simp only [genPieces, StendhalDiagram.dot, StendhalDiagram.cross, StendhalDiagram.left,
        StendhalDiagram.right, Sum.elim_inl, Sum.elim_inr, List.cons.injEq, and_true, reduceCtorEq,
        Sum.inl.injEq, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl : s = r.triple i⟩ := hg
    exact (if_pos rfl).symm
  | cross j h =>
    rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, hs⟩ | ⟨⟨m, s, t⟩, hs⟩ | ⟨⟨m, s, t⟩, hs⟩ <;>
      simp only [genPieces, StendhalDiagram.dot, StendhalDiagram.cross, StendhalDiagram.left,
        StendhalDiagram.right, Sum.elim_inl, Sum.elim_inr, List.cons.injEq, and_true, reduceCtorEq,
        Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl : s = r.triple i⟩ := hg
    exact (if_neg fun e => by simpa [lo, hi] using r.order.injective e).symm
  | left m ho h =>
    rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, hs⟩ | ⟨⟨m, s, t⟩, hs⟩ | ⟨⟨m, s, t⟩, hs⟩ <;>
      simp only [genPieces, StendhalDiagram.dot, StendhalDiagram.cross, StendhalDiagram.left,
        StendhalDiagram.right, Sum.elim_inl, Sum.elim_inr, List.cons.injEq, and_true, reduceCtorEq,
        Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl : s = _, rfl : t = _⟩ := hg
    rfl
  | right m ho h =>
    rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, hs⟩ | ⟨⟨m, s, t⟩, hs⟩ | ⟨⟨m, s, t⟩, hs⟩ <;>
      simp only [genPieces, StendhalDiagram.dot, StendhalDiagram.cross, StendhalDiagram.left,
        StendhalDiagram.right, Sum.elim_inl, Sum.elim_inr, List.cons.injEq, and_true, reduceCtorEq,
        Sum.inr.injEq, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl : s = _, rfl : t = _⟩ := hg
    rfl

/-- The degree of a stack of pieces is the sum of the degrees of its events. -/
theorem StrandRow.Run.diagramDegree_eq {i : Seq ν} {r r' : StrandRow l ν}
    {M : List (Sym2 (Strand l ν))} {w : List (Piece lam ν)} (h : Run i r M w r')
    {D : List (Gen lam ν)} (hD : D.flatMap (genPieces lam) = w) :
    diagramDegree C lam D = (M.map (eventDegree C lam i)).sum := by
  induction D using List.reverseRecOn generalizing r M w with
  | nil =>
    cases h with
    | nil => rfl
    | cons hd hM =>
      exact absurd hD (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)).symm
  | append_singleton D g ih =>
    rw [List.flatMap_append, List.flatMap_singleton] at hD
    have hdeg : diagramDegree C lam (D ++ [g]) =
        diagramDegree C lam D + genDegree C.pairing (fun i => (C.d i : ℤ)) lam g := by
      simp [diagramDegree]
    obtain hg | ⟨q, hg⟩ : genDegree C.pairing (fun i => (C.d i : ℤ)) lam g = 0 ∧
        genPieces lam g = [] ∨ ∃ q, genPieces lam g = [q] := by
      rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, hs⟩ | ⟨⟨m, s, t⟩, hs⟩ | ⟨⟨m, s, t⟩, hs⟩
      exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩,
        Or.inr ⟨_, rfl⟩]
    · rw [hdeg, hg.1, add_zero]
      exact ih h (by rwa [hg.2, List.append_nil] at hD)
    · rw [hg] at hD
      cases h with
      | nil => exact absurd hD (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
      | cons hd hM =>
        obtain ⟨hD, hq⟩ := List.append_inj' hD rfl
        rw [hdeg, ih hM hD, hd.genDegree_eq C (hg.trans hq), List.map_cons, List.sum_cons, add_comm]

namespace StendhalPicture

variable {P : StendhalPicture lam ν}

/-- A sum over the crossings and dots of curves is the sum over a list of them. -/
theorem Lists.finsum_eq {M : Type*} [AddCommMonoid M] {c : Strand l ν → C(unitInterval, ℝ)}
    {d : Fin (Multiset.card ν) → Finset unitInterval} {L : List (unitInterval × Sym2 (Strand l ν))}
    (h : Lists c d L) (f : Sym2 (Strand l ν) → M) :
    ∑ᶠ p : {p : unitInterval × Sym2 (Strand l ν) // Event c d p.1 p.2}, f p.1.2 =
      (L.map fun p => f p.2).sum := by
  classical
  rw [← List.sum_toFinset _ h.1, ← finsum_mem_coe_finset]
  refine (finsum_subtype_eq_finsum_cond (f := fun p : unitInterval × Sym2 (Strand l ν) => f p.2)
    fun p => Event c d p.1 p.2).trans (finsum_congr fun p => finsum_congr_Prop ?_ fun _ => rfl)
  simp [h.2.2]

/-- The degree of a picture: the sum of the degrees of its crossings and dots. -/
noncomputable def degree (P : StendhalPicture lam ν) : ℤ :=
  ∑ᶠ p : {p : unitInterval × Sym2 (Strand l ν) // P.HasEvent p.1 p.2},
    eventDegree C lam P.label p.1.2

/-- The degree of a picture is the degree of the diagram that it shows. -/
theorem Shows.degree_eq {w : List (Piece lam ν)} {s t : StendhalTriple lam ν}
    {hw : StendhalDiagram.IsStack w s t} (h : P.Shows (StendhalDiagram.mk w hw)) :
    P.degree C = (w.map (StendhalDiagramAlgebra.degree C.pairing fun i => (C.d i : ℤ))).sum := by
  obtain ⟨P', L', h', hL', hr⟩ := exists_reads_stack hw
  have hP : P.Isotopic P' := (h.isotopic_iff h').2 rfl
  obtain ⟨L, hL⟩ := P.exists_weaklyReads
  have hp : (L.map Prod.snd).Perm (L'.map Prod.snd) :=
    StrandRow.perm_of_swaps (StrandRow.swaps_of_filter_eq (hP.filter_eq' hL hL'.weaklyReads))
  obtain ⟨D, rfl, -⟩ := StendhalDiagramAlgebra.exists_ofDiagram_eq (k := ℤ) hw
  rw [StendhalDiagramAlgebra.sum_degree_flatMap]
  refine Eq.trans ?_ (hr.diagramDegree_eq C rfl).symm
  refine (Lists.finsum_eq hL _).trans ?_
  rw [hP.label_eq, ← (hp.map _).sum_eq, List.map_map]
  rfl

end StendhalPicture

end KLR
