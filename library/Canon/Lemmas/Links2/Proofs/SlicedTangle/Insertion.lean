import Canon.AlgebraicGeometry.CautisKamnitzer.Tangle
import Canon.Lemmas.Links2.Proofs.Diagram.TuraevMoves
import Canon.Lemmas.Links2.Proofs.SlicedTangle.Layers
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Insertion

/-!
# Curls put on a link diagram

`Canon.SlicedTangle.IsInsertion k p u u'` says that the sliced link diagram `u'` is `u` with a curl
put on a strand of colour `k`. In the official isotopy of oriented tangle diagrams,
`CautisKamnitzer.TangleDiagram.Isotopic`, the first Reidemeister move takes such a curl away. It
does so on either side of the strand, while the curls of the proofs lie on its right; those on its
left come from them by framed isotopy. So official isotopy of link diagrams is framed isotopy
together with the insertions of the proofs.

## Main results

* `Published2.Links.SlicedTangle.isInsertion_iff`: an insertion, in layers.
* `Published2.Links.SlicedTangle.isotopic_iff_insertion`: official isotopy by insertions.
-/

namespace Published2.Links.SlicedTangle

open _root_.Diagram.Layered (Piece Layer IsPath)
open _root_.Diagram.Layered.Piece (cup cap cross)
open _root_.Diagram.Layered.Layer (whisker)
open CautisKamnitzer (TangleLayer TangleDiagram IsTanglePath IsCurl opposite)
open Canon (TangleEnd)
open Canon.SlicedTangle (NoCoupon IsInsertion curlWord)
open Published2.Links.LayeredIsotopy

universe u v w

variable {κ : Type u} {Λ : Type v} {N : Type w} {τ : Λ → Λ} {d c : N → List Λ}

/-- The curl on the right of the strand `x`, with the strand from the lower left on top at its
crossing when `p` holds. -/
def rightCurl (τ : Λ → Λ) (x : Λ) (p : Bool) : List (Layer Λ N) :=
  [([x], cup x, []), ([], cross x x p, [τ x]), ([x], cap (τ x), [])]

/-- A part of a diagram may be replaced by one with the same ends. -/
theorem isPath_replace {s t s' t' p q : List Λ} {B C M M' : List (Layer Λ N)}
    (hM : IsPath τ d c s M t) (hM' : IsPath τ d c s M' t) (hne : M ≠ [])
    (h : IsPath τ d c s' (B ++ M.map (whisker p q) ++ C) t') :
    IsPath τ d c s' (B ++ M'.map (whisker p q) ++ C) t' := by
  obtain ⟨b, h₀, h₃⟩ := isPath_append.1 h
  obtain ⟨a, h₁, h₂⟩ := isPath_append.1 h₀
  have hMw := isPath_whisker p q hM
  obtain rfl : a = p ++ s ++ q := by
    cases M with
    | nil => exact absurd rfl hne
    | cons l M => exact h₂.1.trans hMw.1.symm
  obtain rfl := isPath_unique h₂ hMw
  exact isPath_append.2 ⟨_, isPath_append.2 ⟨_, h₁, isPath_whisker p q hM'⟩, h₃⟩

section Layers

variable {φ : TangleEnd κ ≃ Λ} {e : (Σ s t, NoCoupon κ s t) ≃ N}

/-- The slices of a curl of the proofs are the layers of a curl on the right of a strand. -/
theorem map_curlWord (hτ : ∀ a, φ a.flip = τ (φ a)) (a : TangleEnd κ) (p : Bool)
    (l r : List (TangleEnd κ)) :
    ((curlWord a p).map (Canon.SlicedTangle.Slice.whisker · l r)).map (layerEquiv φ e) =
      (rightCurl τ (φ a) p).map (whisker (l.map φ) (r.map φ)) := by
  simp [Canon.SlicedTangle.Slice.whisker, layerEquiv, pieceEquiv, rightCurl, whisker, hτ]

/-- **A curl is inserted in the sense of the proofs exactly when taking away the layers of a curl**
on the right of a strand, which has the given colour and crossing, gives the first diagram back. -/
theorem isInsertion_iff (hτ : ∀ a, φ a.flip = τ (φ a)) (hd : ∀ x, d (e x) = x.1.map φ)
    (hc : ∀ x, c (e x) = x.2.1.map φ) {D D' : Canon.SlicedTangle κ (NoCoupon κ) [] []} {k : κ}
    {p : Bool} : IsInsertion k p D.slices D'.slices ↔
      ∃ (B C : List (Layer Λ N)) (P Q : List Λ) (a : TangleEnd κ), a.1 = k ∧
        (diagramEquiv hτ hd hc [] [] D').1 =
          B ++ (rightCurl τ (φ a) p).map (whisker P Q) ++ C ∧
        (diagramEquiv hτ hd hc [] [] D).1 = B ++ C := by
  set L := layerEquiv φ e with hL
  constructor
  · rintro ⟨x, y, l, r, a, hD, -, -, ha, hD'⟩
    refine ⟨x.map L, y.map L, l.map φ, r.map φ, a, ha, ?_, ?_⟩
    · show D'.slices.map L = _
      rw [hD', List.map_append, List.map_append, map_curlWord hτ, List.append_assoc]
    · show D.slices.map L = _
      rw [hD, List.map_append]
  · rintro ⟨B, C, P, Q, a, ha, hD', hD⟩
    have hLL : ∀ A : List (Layer Λ N), (A.map L.symm).map L = A := fun A => by
      simp [Function.comp_def]
    have hφ : ∀ A : List Λ, (A.map φ.symm).map φ = A := fun A => by simp [Function.comp_def]
    have hu : D.slices = B.map L.symm ++ C.map L.symm := by
      refine L.injective.list_map ?_
      rw [List.map_append, hLL, hLL]
      exact hD
    have hu' : D'.slices = Canon.SlicedTangle.insertAt (B.map L.symm) (P.map φ.symm) a
        (Q.map φ.symm) (C.map L.symm) p := by
      refine L.injective.list_map ?_
      rw [List.map_append, List.map_append, hLL, hLL, map_curlWord hτ, hφ, hφ, ← List.append_assoc]
      exact hD'
    have hp := D'.isPath
    rw [hu'] at hp
    obtain ⟨m, h₁, h₂⟩ := Canon.SlicedTangle.isPath_append_iff.1 hp
    obtain ⟨m', h₃, h₄⟩ := Canon.SlicedTangle.isPath_append_iff.1 h₂
    have hw := (Canon.SlicedTangle.isPath_curlWord (Coupon := NoCoupon κ) a p).whisker
      (P.map φ.symm) (Q.map φ.symm)
    obtain rfl := hw.1.symm.trans h₃.1
    obtain rfl := h₃.tgt_unique hw
    exact ⟨_, _, _, _, a, hu, h₁, h₄, ha, hu'⟩

end Layers

/-- There are no coupons. -/
def noCoupon : (Σ s t : List (TangleEnd Unit), NoCoupon Unit s t) ≃ PEmpty.{1} :=
  ⟨fun x => x.2.2.elim, PEmpty.elim, fun x => x.2.2.elim, fun x => x.elim⟩

/-- The sliced link diagrams of the proofs with one colour are the official link diagrams, whose
strands carry directions only. -/
def official : Canon.SlicedTangle Unit (NoCoupon Unit) [] [] ≃ TangleDiagram [] [] :=
  diagramEquiv (φ := Equiv.punitProd Bool) (e := noCoupon) (τ := opposite)
    (fun _ => rfl) (fun x => x.2.2.elim) (fun x => x.2.2.elim) [] []

/-- **Official isotopy of link diagrams is framed isotopy together with the insertions of curls of
the proofs**: two diagrams are isotopic exactly when they are joined by a chain of diagrams in which
each step is a framed isotopy or puts a curl on a strand or takes it away. -/
theorem isotopic_iff_insertion {D D' : Canon.SlicedTangle Unit (NoCoupon Unit) [] []} :
    (official D).Isotopic (official D') ↔ Relation.EqvGen
      (fun E E' : Canon.SlicedTangle Unit (NoCoupon Unit) [] [] =>
        Generated opposite PEmpty.elim PEmpty.elim (Framed opposite PEmpty.elim PEmpty.elim) [] []
          (official E).1 (official E').1 ∨ ∃ p, IsInsertion () p E.slices E'.slices) D D' := by
  set R := fun E E' : Canon.SlicedTangle Unit (NoCoupon Unit) [] [] =>
    Generated opposite PEmpty.elim PEmpty.elim (Framed opposite PEmpty.elim PEmpty.elim) [] []
      (official E).1 (official E').1 ∨ ∃ p, IsInsertion () p E.slices E'.slices
  have hi : ∀ {E E' : Canon.SlicedTangle Unit (NoCoupon Unit) [] []} {p},
      IsInsertion () p E.slices E'.slices ↔ ∃ B C P Q x, (official E').1 =
        B ++ (rightCurl opposite x p).map (whisker P Q) ++ C ∧ (official E).1 = B ++ C := by
    intro E E' p
    refine (isInsertion_iff (φ := Equiv.punitProd Bool) (e := noCoupon) (τ := opposite)
      (d := PEmpty.elim) (c := PEmpty.elim) (fun _ => rfl) (fun x => x.2.2.elim)
      fun x => x.2.2.elim).trans ?_
    exact ⟨fun ⟨B, C, P, Q, a, _, h⟩ => ⟨B, C, P, Q, a.2, h⟩,
      fun ⟨B, C, P, Q, x, h⟩ => ⟨B, C, P, Q, ((), x), rfl, h⟩⟩
  have hr : ∀ x o : Bool, IsTanglePath [x] (rightCurl opposite x o) [x] := fun x o => by
    simp [rightCurl, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross]
  have hl : ∀ x o : Bool, IsTanglePath [x]
      [([], cup (!x), [x]), ([!x], cross x x o, []), ([], cap x, [x])] [x] := fun x o => by
    simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap, cross]
  constructor
  · intro h
    suffices ∀ X Y : TangleDiagram [] [], X.Isotopic Y →
        Relation.EqvGen R (official.symm X) (official.symm Y) by simpa using this _ _ h
    intro X Y h
    have ins : ∀ {X Y : TangleDiagram [] []} {B C P Q x o},
        X.1 = B ++ (rightCurl opposite x o).map (whisker P Q) ++ C → Y.1 = B ++ C →
        Relation.EqvGen R (official.symm X) (official.symm Y) := fun {X Y B C P Q x o} hX hY =>
      .symm _ _ (.rel _ _ (Or.inr ⟨o, hi.2 ⟨B, C, P, Q, x, by simpa using hX, by simpa using hY⟩⟩))
    have fra : ∀ {X Y : TangleDiagram [] []} {B C M M' P Q},
        Framed opposite PEmpty.elim PEmpty.elim M M' → X.1 = B ++ M.map (whisker P Q) ++ C →
        Y.1 = B ++ M'.map (whisker P Q) ++ C →
        Relation.EqvGen R (official.symm X) (official.symm Y) :=
      fun {X Y B C M M' P Q} hM hX hY => .rel _ _ (Or.inl (by
        simpa using Generated.of_replaces ⟨B, C, M, M', P, Q, hM, hX, hY⟩ X.2 Y.2))
    induction h with
    | refl X => exact .refl _
    | symm X Y _ ih => exact ih.symm
    | trans X Y Z _ _ ih ih' => exact ih.trans _ _ _ ih'
    | rel X Y h =>
      obtain ⟨B, C, M, M', P, Q, hM, hX, hY⟩ | ⟨B, C, M, P, Q, ⟨x, o, rfl | rfl⟩, hX, hY⟩ := h
      · exact fra (Or.inl hM) hX hY
      · exact ins hX hY
      · let Z : TangleDiagram [] [] := ⟨B ++ (rightCurl opposite x o).map (whisker P Q) ++ C,
          isPath_replace (hl x o) (hr x o) (by simp) (hX ▸ X.2)⟩
        exact (fra (X := Z) (Or.inr ⟨x, o, rfl, rfl⟩) rfl hX).symm.trans _ _ _ (ins rfl hY)
  · intro h
    have rem : ∀ {X Y : TangleDiagram [] []} {B C M P Q}, IsCurl M →
        X.1 = B ++ M.map (whisker P Q) ++ C → Y.1 = B ++ C → X.Isotopic Y :=
      fun {X Y B C M P Q} hM hX hY => .rel _ _ (Or.inr ⟨B, C, M, P, Q, hM, hX, hY⟩)
    have key : ∀ X Y : TangleDiagram [] [], Relation.EqvGen (fun X Y : TangleDiagram [] [] =>
        Replaces (Framed opposite PEmpty.elim PEmpty.elim) X.1 Y.1) X Y → X.Isotopic Y := by
      intro X Y h
      induction h with
      | refl X => exact .refl _
      | symm X Y _ ih => exact ih.symm
      | trans X Y Z _ _ ih ih' => exact ih.trans _ _ _ ih'
      | rel X Y h =>
        obtain ⟨B, C, M, M', P, Q, hM | ⟨x, o, rfl, rfl⟩, hX, hY⟩ := h
        · exact .rel _ _ (Or.inl ⟨B, C, M, M', P, Q, hM, hX, hY⟩)
        · let Z : TangleDiagram [] [] := ⟨B ++ ([] : List TangleLayer).map (whisker P Q) ++ C,
            isPath_replace (hr x o) rfl (by simp [rightCurl]) (hX ▸ X.2)⟩
          have hZ : Z.1 = B ++ C := by simp [Z]
          exact (rem ⟨x, o, Or.inl rfl⟩ hX hZ).trans _ _ _ (rem ⟨x, o, Or.inr rfl⟩ hY hZ).symm
    induction h with
    | refl X => exact .refl _
    | symm X Y _ ih => exact ih.symm
    | trans X Y Z _ _ ih ih' => exact ih.trans _ _ _ ih'
    | rel E E' h =>
      obtain ⟨_, _, h⟩ | ⟨p, h⟩ := h
      · exact key _ _ h
      · obtain ⟨B, C, P, Q, x, hX, hY⟩ := hi.1 h
        exact (rem ⟨x, p, Or.inl rfl⟩ hX hY).symm

end Published2.Links.SlicedTangle
