import Canon.KLR.WStendhalSpan
import Canon.Lemmas.KLR.StendhalPicture.Degree
import Canon.Lemmas.KLR.WStendhalPicture.Class

/-!
# The degree of a drawn `w`-Stendhal diagram

The degree of a picture is the sum of the degrees of its crossings and dots, and this is the degree
of the diagram that it shows.
-/

universe u

namespace KLR

open KLRAlgebra (Seq lo hi)
open WStendhalDiagram (Piece stackDegree)

variable {I : Type u} [Fintype I] {C : QuantumGroup.CartanDatum I} {h : Type*} [AddCommGroup h]
  [Module ℂ h] {Rz : QuantumGroup.Realization C h} (B : Rz.InvariantForm) {l : ℕ}
  {lam : Fin l → I → ℕ} (μ : RedWeights Rz lam) {w : Equiv.Perm (Fin l)} {ν : Multiset I}

/-- The degree of a crossing or dot, for the labels `i` of the black strands: a crossing of the
`m`-th and the `m'`-th red strand along the top counts `-⟨μ_m, μ_m'⟩`, the others are as in Stendhal
diagrams. -/
def wEventDegree (i : Seq ν) : Sym2 (Strand l ν) → ℂ :=
  Sym2.lift ⟨fun s t => match s, t with
    | Sum.inl m, Sum.inl m' => -B.form (μ.1 m) (μ.1 m')
    | s, t => (eventDegree C lam i s(s, t) : ℂ), by
      rintro (m | a) (m' | b)
      · exact congrArg Neg.neg (B.isSymm.eq _ _).symm
      all_goals exact congrArg (fun e => (eventDegree C lam i e : ℂ)) Sym2.eq_swap⟩

/-- The degree of an event is the degree of its piece. -/
theorem WStrandRow.Draws.degree_eq {i : Seq ν} {r r' : WStrandRow l ν} {e : Sym2 (Strand l ν)}
    {p : Piece lam ν} (h : Draws i r e p r') :
    Piece.degree C (weightPairing B μ) r'.red p = wEventDegree B μ i e := by
  cases h with
  | @inl r r' e p σ h =>
    cases h with
    | dot =>
      show (C.pairing _ _ : ℂ) = ((if _ then 2 * C.d _ else _ : ℤ) : ℂ)
      rw [if_pos rfl, QuantumGroup.CartanDatum.pairing, C.cartan_diag, mul_comm]
      rfl
    | cross =>
      show ((-C.pairing _ _ : ℤ) : ℂ) = ((if _ then _ else -C.pairing _ _ : ℤ) : ℂ)
      rw [if_neg fun e => by simpa [lo, hi] using r.order.injective e]
      rfl
    | left _ _ m ho h =>
      exact congrArg Int.cast (dif_pos (c := ((r.triple i : StendhalTriple lam ν).kappa m : ℕ) <
        Multiset.card ν) h.strand.isLt)
    | right _ _ m ho h =>
      exact congrArg Int.cast (dif_pos (c := ((r'.triple i : StendhalTriple lam ν).kappa m : ℕ) <
        Multiset.card ν) h.strand.isLt)
  | redCross r σ m h =>
    show -B.form (μ.1 (σ _)) (μ.1 (σ _)) = -B.form (μ.1 (σ _)) (μ.1 (σ _))
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact congrArg Neg.neg (B.isSymm.eq _ _)

/-- The degree of a stack of pieces is the sum of the degrees of its events. -/
theorem WStrandRow.Run.stackDegree_eq {i : Seq ν} {r r' : WStrandRow l ν}
    {M : List (Sym2 (Strand l ν))} {E : List (Piece lam ν)} (h : Run i r M E r') :
    stackDegree C (weightPairing B μ) r'.red E = (M.map (wEventDegree B μ i)).sum := by
  induction h with
  | nil r => rfl
  | cons h hM ih =>
    rw [WStendhalDiagram.stackDegree_append, ih, List.map_cons, List.sum_cons, add_comm,
      ← h.degree_eq B μ, hM.red_eq]
    simp [stackDegree]

namespace WStendhalPicture

variable {P : WStendhalPicture lam w ν}

/-- The degree of a picture: the sum of the degrees of its crossings and dots. -/
noncomputable def degree (P : WStendhalPicture lam w ν) : ℂ :=
  ∑ᶠ p : {p : unitInterval × Sym2 (Strand l ν) // StendhalPicture.Event P.curve P.dots p.1 p.2},
    wEventDegree B μ P.label p.1.2

/-- The degree of a picture is the degree of the diagram that it shows. -/
theorem Shows.degree_eq {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t : StendhalTriple lam ν}
    {D : WStendhalDiagram lam w s t} (h : P.Shows D) : P.degree B μ = D.degree B μ := by
  obtain ⟨-, -, L, E, hE, hw, hL, hr, rfl⟩ := h
  have h' := hr.stackDegree_eq B μ
  rw [P.red_row_one, List.map_map] at h'
  exact (StendhalPicture.Lists.finsum_eq hL _).trans h'.symm

end WStendhalPicture

end KLR
