import Canon.Lemmas.KLR.BraidingBimoduleGrading

/-!
# Putting diagrams with crossing red strands on top of each other

A `u`-Stendhal diagram for the red labels `lam` at the top and a `v`-Stendhal diagram for the labels
`lam ∘ u⁻¹` that meet in the same triple make, one over the other, a `v * u`-Stendhal diagram when
the numbers of inversions add up. This file puts lists of pieces over and under a fixed diagram and
shows that both operations respect the local relations and the violated diagrams.

## Main definitions

* `FloerLinks.Webster.composeSpan`: the bilinear map that puts diagrams over diagrams.

## Main results

* `composeSpan_localRelation_left`, `composeSpan_localRelation_right`: it respects local relations.
* `composeSpan_violated_left`, `composeSpan_violated_right`: it respects violated diagrams.
-/

universe u v

open MulOpposite

namespace FloerLinks.Webster

open KLR KLR.WStendhalDiagram
open StendhalAlgebra (Gen genTop genBottom)

variable {I : Type u} {k : Type v} [CommRing k] {l : ℕ} {lam lam' : Fin l → I → ℕ}
  {ν : Multiset I}

/-- A piece of a Stendhal diagram, read for other red labels. -/
def relabelBlack (lam' : Fin l → I → ℕ) : StendhalDiagram.Piece lam ν → StendhalDiagram.Piece lam' ν :=
  Sum.map (fun x => (x.1, x.2.relabel lam'))
    (Sum.map (fun x => (x.1, x.2.relabel lam'))
      (Sum.map (fun x => (x.1, x.2.1.relabel lam', x.2.2.relabel lam'))
        (fun x => (x.1, x.2.1.relabel lam', x.2.2.relabel lam'))))

/-- A piece, read for other red labels. -/
def relabelPiece (lam' : Fin l → I → ℕ) : Piece lam ν → Piece lam' ν :=
  Sum.map (relabelBlack lam') fun x => (x.1, x.2.relabel lam')

/-- Reading for other labels and back changes nothing. -/
theorem relabelPiece_relabelPiece (p : Piece lam ν) :
    relabelPiece lam (relabelPiece lam' p) = p := by
  rcases p with (⟨a, s⟩ | ⟨a, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩) | ⟨m, s⟩ <;> rfl

/-- Reading for other labels keeps the local pictures. -/
theorem relabelPiece_isValid {p : Piece lam ν} :
    (relabelPiece lam' p).IsValid ↔ p.IsValid := by
  rcases p with (⟨a, s⟩ | ⟨a, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩) | ⟨m, s⟩ <;> rfl

/-- Reading for other labels keeps the arrangement at the bottom. -/
theorem relabelPiece_bottom (p : Piece lam ν) :
    (relabelPiece lam' p).bottom = p.bottom.relabel lam' := by
  rcases p with (⟨a, s⟩ | ⟨a, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩) | ⟨m, s⟩ <;> rfl

/-- Reading for other labels keeps the arrangement at the top. -/
theorem relabelPiece_top (p : Piece lam ν) :
    (relabelPiece lam' p).top = p.top.relabel lam' := by
  rcases p with (⟨a, s⟩ | ⟨a, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩) | ⟨m, s⟩ <;> rfl

/-- Two triples with the same reading for other labels are equal. -/
theorem relabel_inj {s t : StendhalTriple lam ν} :
    s.relabel lam' = t.relabel lam' ↔ s = t :=
  ⟨fun h => (congrArg (StendhalTriple.relabel lam) h :), fun h => h ▸ rfl⟩

/-- Reading for other labels keeps the stacks. -/
theorem isStack_relabel {D : List (Piece lam ν)} {s t : StendhalTriple lam ν} :
    IsStack (D.map (relabelPiece lam')) (s.relabel lam') (t.relabel lam') ↔ IsStack D s t := by
  induction D generalizing t with
  | nil => exact relabel_inj
  | cons p D ih =>
    show ((relabelPiece lam' p).IsValid ∧ (relabelPiece lam' p).top = t.relabel lam' ∧
      IsStack (D.map (relabelPiece lam')) (s.relabel lam') (relabelPiece lam' p).bottom) ↔ _
    rw [relabelPiece_isValid, relabelPiece_top, relabelPiece_bottom, ih, relabel_inj]
    rfl

/-- Reading for other labels keeps the permutation of the red strands. -/
theorem redPerm_relabel (D : List (Piece lam ν)) :
    redPerm (D.map (relabelPiece lam')) = redPerm D := by
  simp only [redPerm, List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => by
    rcases p with p | ⟨m, s⟩ <;> rfl

/-- Reading for other labels keeps the number of crossings of red strands. -/
theorem sum_redCount_relabel (D : List (Piece lam ν)) :
    ((D.map (relabelPiece lam')).map Piece.redCount).sum = (D.map Piece.redCount).sum := by
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => by
    rcases p with p | ⟨m, s⟩ <;> rfl

/-- Reading for other labels keeps reducedness. -/
theorem isReducedFor_relabel {w : Equiv.Perm (Fin l)} {D : List (Piece lam ν)} :
    IsReducedFor w (D.map (relabelPiece lam')) ↔ IsReducedFor w D := by
  rw [IsReducedFor, IsReducedFor, redPerm_relabel, sum_redCount_relabel]

/-- The pieces of a generating diagram, read for other labels. -/
theorem relabelBlack_genPieces {lam'' : Fin l → I → ℕ} (g : Gen lam'' ν) :
    (genPieces lam' g).map (relabelBlack lam) = genPieces lam g := by
  rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ <;> rfl

/-- The pieces of a generating diagram among all pieces, read for other labels. -/
theorem relabelPiece_genPieces {lam'' : Fin l → I → ℕ} (g : Gen lam'' ν) :
    ((genPieces lam' g).map Sum.inl).map (relabelPiece lam) =
      ((genPieces lam g).map Sum.inl : List (Piece lam ν)) := by
  rw [← relabelBlack_genPieces (lam := lam) (lam' := lam') g, List.map_map, List.map_map]
  rfl

/-- Reading for other labels keeps violation. -/
theorem isViolated_relabel {s : StendhalTriple lam ν} :
    (s.relabel lam').IsViolated ↔ s.IsViolated :=
  Iff.rfl

/-- Reading a move through a crossing of red strands for other labels gives one. -/
theorem crossingMove_relabel {p q : List (Piece lam ν)} (h : CrossingMove p q) :
    CrossingMove (p.map (relabelPiece lam')) (q.map (relabelPiece lam')) := by
  rcases h with ⟨m, s, u, t, h1, h2, rfl, rfl⟩ | ⟨m, s, u, t, h1, h2, rfl, rfl⟩ |
    ⟨m, s, u, t, h1, h2, rfl, rfl⟩ | ⟨m, m', s, e, h1, h2, rfl, rfl⟩
  · exact Or.inl ⟨m, s.relabel lam', u.relabel lam', t.relabel lam', h1, h2, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨m, s.relabel lam', u.relabel lam', t.relabel lam', h1, h2, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨m, s.relabel lam', u.relabel lam', t.relabel lam', h1, h2, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨m, m', s.relabel lam', e, h1, h2, rfl, rfl⟩))

/-- Reading an exchange of heights for other labels gives one. -/
theorem exchange_relabel {p q : List (Piece lam ν)} (h : Exchange p q) :
    Exchange (p.map (relabelPiece lam')) (q.map (relabelPiece lam')) := by
  let r : StendhalTriple lam ν → StendhalTriple lam' ν := StendhalTriple.relabel lam'
  rcases h with ⟨p', q', he, rfl, rfl⟩ | ⟨m, b, s, rfl, rfl⟩ | ⟨m, a, s, rfl, rfl⟩ |
    ⟨m, m', s, t, h1, h2, rfl, rfl⟩ | ⟨m, m', s, t, h1, h2, rfl, rfl⟩ |
    ⟨m, m', s, h1, h2, h3, rfl, rfl⟩
  · refine Or.inl ⟨p'.map (relabelBlack lam'), q'.map (relabelBlack lam'), ?_,
      by rw [List.map_map, List.map_map]; rfl, by rw [List.map_map, List.map_map]; rfl⟩
    rcases he with ⟨a, b, s, hab, rfl, rfl⟩ | ⟨a, b, s, h1, h2, rfl, rfl⟩ |
      ⟨a, b, s, h1, h2, h3, rfl, rfl⟩ | ⟨b, m, s, t, hb, rfl, rfl⟩ |
      ⟨b, m, s, t, hb, rfl, rfl⟩ | ⟨a, m, s, t, rfl, rfl⟩ | ⟨a, m, s, t, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, hm, rfl, rfl⟩ | ⟨m, m', s, t, t', u, hm, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, hm, rfl, rfl⟩
    · exact Or.inl ⟨a, b, r s, hab, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨a, b, r s, h1, h2, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, b, r s, h1, h2, h3, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, m, r s, r t, hb, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, m, r s, r t, hb, rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, m, r s, r t, rfl, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨a, m, r s, r t, rfl, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨m, m', r s, r t, r t', r u, hm, rfl, rfl⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨m, m', r s, r t, r t', r u, hm, rfl, rfl⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨m, m', r s, r t, r t', r u, hm, rfl, rfl⟩))))))))
  · exact Or.inr (Or.inl ⟨m, b, r s, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨m, a, r s, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, m', r s, r t, h1, h2, rfl, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, m', r s, r t, h1, h2, rfl, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m, m', r s, h1, h2, h3, rfl, rfl⟩))))

/-! ### A fixed list under and over lists of pieces -/

open Classical in
/-- The list `D'` from `a` to `c` put under lists of pieces with bottom `c`. -/
noncomputable def underRaw (a c : StendhalTriple lam ν) (D' : List (Piece lam ν)) :
    (Raw lam ν →₀ k) →ₗ[k] Raw lam ν →₀ k :=
  Finsupp.linearCombination k fun x =>
    if x.1 = c then Finsupp.single (a, x.2.1 ++ D', x.2.2) 1 else 0

/-- Its value on a list. -/
theorem underRaw_single (a c : StendhalTriple lam ν) (D' : List (Piece lam ν)) (x : Raw lam ν)
    [Decidable (x.1 = c)] :
    underRaw (k := k) a c D' (Finsupp.single x 1) =
      if x.1 = c then Finsupp.single (a, x.2.1 ++ D', x.2.2) 1 else 0 := by
  rw [underRaw, Finsupp.linearCombination_single, one_smul]
  congr 1

/-- Putting a list under commutes with generating diagrams on the top. -/
theorem underRaw_rawGen (a c : StendhalTriple lam ν) (D' : List (Piece lam ν)) (g : Gen lam' ν)
    (y : Raw lam ν →₀ k) :
    underRaw a c D' (rawGen g y) = rawGen g (underRaw a c D' y) := by
  classical
  refine LinearMap.congr_fun (raw_ext (f := underRaw a c D' ∘ₗ rawGen g)
    (g := rawGen g ∘ₗ underRaw a c D') fun ⟨b, D, t⟩ => ?_) y
  simp only [LinearMap.comp_apply, rawGen, underRaw, Finsupp.linearCombination_single, one_smul]
  split_ifs with h1 h2 h2 <;>
    simp [Finsupp.linearCombination_single, h1, h2, List.append_assoc]

/-- Putting a list under commutes with words on the top. -/
theorem underRaw_rawWord (a c : StendhalTriple lam ν) (D' : List (Piece lam ν))
    (p : FreeAlgebra k (Gen lam' ν)) (y : Raw lam ν →₀ k) :
    underRaw a c D' (rawWord p y) = rawWord p (underRaw a c D' y) := by
  induction p using FreeAlgebra.induction generalizing y with
  | grade0 r => simp
  | grade1 g => rw [rawWord, FreeAlgebra.lift_ι_apply]; exact underRaw_rawGen a c D' g y
  | mul p q hp hq => simp only [map_mul, Module.End.mul_apply, hp, hq]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]

/-- Putting a list under commutes with putting a list over. -/
theorem underRaw_prepend (a c : StendhalTriple lam ν) (D' u : List (Piece lam ν))
    (t : StendhalTriple lam ν) (y : Raw lam ν →₀ k) :
    underRaw a c D' (prepend u t y) = prepend u t (underRaw a c D' y) := by
  classical
  refine LinearMap.congr_fun (raw_ext (f := underRaw a c D' ∘ₗ prepend u t)
    (g := prepend u t ∘ₗ underRaw a c D') fun ⟨b, D, s⟩ => ?_) y
  simp only [LinearMap.comp_apply, prepend, underRaw, Finsupp.linearCombination_single, one_smul]
  split_ifs with h1 h2 h2 <;>
    simp [Finsupp.linearCombination_single, h1, h2, List.append_assoc]

open Classical in
/-- Lists of pieces read for other red labels. -/
noncomputable def relabelRaw (lam' : Fin l → I → ℕ) :
    (Raw lam ν →₀ k) →ₗ[k] Raw lam' ν →₀ k :=
  Finsupp.linearCombination k fun x =>
    Finsupp.single (x.1.relabel lam', x.2.1.map (relabelPiece lam'), x.2.2.relabel lam') 1

/-- Its value on a list. -/
theorem relabelRaw_single (x : Raw lam ν) :
    relabelRaw (k := k) lam' (Finsupp.single x 1) =
      Finsupp.single (x.1.relabel lam', x.2.1.map (relabelPiece lam'), x.2.2.relabel lam') 1 := by
  rw [relabelRaw, Finsupp.linearCombination_single, one_smul]

/-- Reading for other labels commutes with generating diagrams on the top. -/
theorem relabelRaw_rawGen {lam'' : Fin l → I → ℕ} (g : Gen lam'' ν) (y : Raw lam ν →₀ k) :
    relabelRaw lam' (rawGen g y) = rawGen g (relabelRaw lam' y) := by
  classical
  refine LinearMap.congr_fun (raw_ext (f := relabelRaw lam' ∘ₗ rawGen g)
    (g := rawGen g ∘ₗ relabelRaw lam') fun ⟨b, D, t⟩ => ?_) y
  simp only [LinearMap.comp_apply, rawGen, Finsupp.linearCombination_single, one_smul,
    relabelRaw_single]
  by_cases h : t = (genBottom g).relabel lam
  · rw [if_pos h, relabelRaw_single, if_pos (congrArg (StendhalTriple.relabel lam') h :),
      List.map_append, relabelPiece_genPieces]
  · rw [if_neg h, map_zero, if_neg fun e => h (congrArg (StendhalTriple.relabel lam) e :)]

/-- Reading for other labels commutes with words on the top. -/
theorem relabelRaw_rawWord {lam'' : Fin l → I → ℕ} (p : FreeAlgebra k (Gen lam'' ν))
    (y : Raw lam ν →₀ k) :
    relabelRaw lam' (rawWord p y) = rawWord p (relabelRaw lam' y) := by
  induction p using FreeAlgebra.induction generalizing y with
  | grade0 r => simp
  | grade1 g =>
    rw [rawWord, FreeAlgebra.lift_ι_apply, rawWord, FreeAlgebra.lift_ι_apply]
    exact relabelRaw_rawGen g y
  | mul p q hp hq => simp only [map_mul, Module.End.mul_apply, hp, hq]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]

/-- Reading for other labels commutes with putting a list over. -/
theorem relabelRaw_prepend (u : List (Piece lam ν)) (t : StendhalTriple lam ν)
    (y : Raw lam ν →₀ k) :
    relabelRaw lam' (prepend u t y) =
      prepend (u.map (relabelPiece lam')) (t.relabel lam') (relabelRaw lam' y) := by
  classical
  refine LinearMap.congr_fun (raw_ext (f := relabelRaw lam' ∘ₗ prepend u t)
    (g := prepend (u.map (relabelPiece lam')) (t.relabel lam') ∘ₗ relabelRaw lam')
    fun ⟨b, D, s⟩ => ?_) y
  simp only [LinearMap.comp_apply, prepend, Finsupp.linearCombination_single, one_smul,
    relabelRaw_single]
  by_cases h : IsStack u s t
  · rw [if_pos h, relabelRaw_single, if_pos (isStack_relabel.2 h), List.map_append]
  · rw [if_neg h, map_zero, if_neg fun e => h (isStack_relabel.1 e)]

/-- Two lists put over lists of pieces in turn are their concatenation put over them. -/
theorem prepend_prepend (D u : List (Piece lam ν)) (t s : StendhalTriple lam ν)
    (y : Raw lam ν →₀ k) [Decidable (IsStack D s t)] :
    prepend D t (prepend u s y) =
      if IsStack D s t then prepend (D ++ u) t y else 0 := by
  classical
  split_ifs with hD
  · refine LinearMap.congr_fun (raw_ext (f := prepend D t ∘ₗ prepend u s)
      (g := prepend (D ++ u) t) fun ⟨b, E, r⟩ => ?_) y
    simp only [LinearMap.comp_apply, prepend, Finsupp.linearCombination_single, one_smul]
    by_cases hu : IsStack u r s
    · rw [if_pos hu, Finsupp.linearCombination_single, one_smul, if_pos hD,
        if_pos (hD.append hu), List.append_assoc]
    · rw [if_neg hu, map_zero, if_neg]
      intro h
      obtain ⟨c, hc, hc'⟩ := IsStack.split h
      obtain rfl := hc.bottom_unique hD
      exact hu hc'
  · refine LinearMap.congr_fun (raw_ext (f := prepend D t ∘ₗ prepend u s) (g := 0)
      fun ⟨b, E, r⟩ => ?_) y
    simp only [LinearMap.comp_apply, prepend, Finsupp.linearCombination_single, one_smul]
    split_ifs <;> simp [Finsupp.linearCombination_single, hD]

open Classical in
/-- The list `D` with top `t` put over lists of pieces that are read for other red labels. -/
noncomputable def overRaw (D : List (Piece lam ν)) (t : StendhalTriple lam ν) :
    (Raw lam' ν →₀ k) →ₗ[k] Raw lam ν →₀ k :=
  prepend D t ∘ₗ relabelRaw lam

/-! ### Reducedness and stacks of concatenations -/

variable {σ τ : Equiv.Perm (Fin l)}

/-- Over a stack that is reduced for `τ`, a list is reduced for `τ * σ` exactly if it is
reduced for `σ`, when the inversions add up. -/
theorem isReducedFor_append_iff_left (hlen : inversions (τ * σ) = inversions σ + inversions τ)
    {D D' : List (Piece lam ν)} (h' : IsReducedFor τ D') :
    IsReducedFor (τ * σ) (D ++ D') ↔ IsReducedFor σ D := by
  rw [IsReducedFor, IsReducedFor, redPerm_append, List.map_append, List.sum_append, h'.1, h'.2,
    hlen, mul_inv_rev]
  exact and_congr mul_right_cancel_iff Nat.add_right_cancel_iff

/-- Under a stack that is reduced for `σ`, a list is reduced for `τ * σ` exactly if it is
reduced for `τ`, when the inversions add up. -/
theorem isReducedFor_append_iff_right (hlen : inversions (τ * σ) = inversions σ + inversions τ)
    {D D' : List (Piece lam ν)} (h : IsReducedFor σ D) :
    IsReducedFor (τ * σ) (D ++ D') ↔ IsReducedFor τ D' := by
  rw [IsReducedFor, IsReducedFor, redPerm_append, List.map_append, List.sum_append, h.1, h.2,
    hlen, mul_inv_rev]
  exact and_congr mul_left_cancel_iff Nat.add_left_cancel_iff

/-- Over a stack from `a` to `c`, a list with bottom `c` makes a stack exactly if it is one. -/
theorem isStack_append_iff_left {D D' : List (Piece lam ν)} {a c t : StendhalTriple lam ν}
    (h' : IsStack D' a c) : IsStack (D ++ D') a t ↔ IsStack D c t :=
  ⟨fun h => by
    obtain ⟨b, hb, hb'⟩ := IsStack.split h
    obtain rfl := hb'.top_unique h'
    exact hb, fun h => h.append h'⟩

/-- Under a stack from `b` to `t`, a list with top `b` makes a stack exactly if it is one. -/
theorem isStack_append_iff_right {D D' : List (Piece lam ν)} {a b t : StendhalTriple lam ν}
    (h : IsStack D b t) : IsStack (D ++ D') a t ↔ IsStack D' a b :=
  ⟨fun h' => by
    obtain ⟨c, hc, hc'⟩ := IsStack.split h'
    obtain rfl := hc.bottom_unique h
    exact hc', fun h' => h.append h'⟩

/-! ### One diagram over another -/

/-- Reading exchanged stacks for other labels gives exchanged stacks. -/
theorem slide_relabel {D E : List (Piece lam ν)} (h : Slide D E) :
    Slide (D.map (relabelPiece lam')) (E.map (relabelPiece lam')) := by
  obtain ⟨u, v, p, q, he, rfl, rfl⟩ := h
  exact ⟨u.map (relabelPiece lam'), v.map (relabelPiece lam'), _, _, exchange_relabel he,
    by simp, by simp⟩

variable (hlen : inversions (τ * σ) = inversions σ + inversions τ)

open Classical in
/-- A diagram over a diagram for the labels below it; it is `0` unless they meet in the same
triple. -/
noncomputable def composeDiagram (x : WStendhalModule.Index lam σ ν)
    (y : WStendhalModule.Index (lam ∘ ⇑σ⁻¹) τ ν) : WStendhalModule k lam (τ * σ) ν :=
  if h : x.1 = y.2.1 then
    WStendhalModule.of ⟨y.1, x.2.1, Quot.map₂
      (fun D D' => ⟨D.1 ++ D'.1.map (relabelPiece lam),
        (isStack_append_iff_right D.2.1).2
          (Eq.mpr (congrArg (IsStack _ _) (congrArg (StendhalTriple.relabel lam) h))
            ((isStack_relabel (lam' := lam)).2 D'.2.1)),
        (isReducedFor_append_iff_right hlen D.2.2).2 (isReducedFor_relabel.2 D'.2.2)⟩)
      (fun _ _ _ h => (slide_relabel h).append_left _) (fun _ _ _ h => h.append_right _)
      x.2.2 y.2.2⟩
  else 0

/-- The bilinear map that puts diagrams over diagrams. -/
noncomputable def composeSpan : WStendhalModule k lam σ ν →ₗ[k]
    WStendhalModule k (lam ∘ ⇑σ⁻¹) τ ν →ₗ[k] WStendhalModule k lam (τ * σ) ν :=
  Finsupp.linearCombination k fun x : WStendhalModule.Index lam σ ν =>
    Finsupp.linearCombination k fun y : WStendhalModule.Index (lam ∘ ⇑σ⁻¹) τ ν =>
      composeDiagram hlen x y

/-- Its value on two diagrams. -/
theorem composeSpan_of (x : WStendhalModule.Index lam σ ν)
    (y : WStendhalModule.Index (lam ∘ ⇑σ⁻¹) τ ν) :
    composeSpan (k := k) hlen (WStendhalModule.of x) (WStendhalModule.of y) =
      composeDiagram hlen x y := by
  unfold composeSpan WStendhalModule.of
  erw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul]

/-- Over a diagram of a stack, lists are put as lists. -/
theorem composeSpan_toSpan_left (a : StendhalTriple ((lam ∘ ⇑σ⁻¹) ∘ ⇑τ⁻¹) ν)
    (c : StendhalTriple (lam ∘ ⇑σ⁻¹) ν) (D' : List (Piece (lam ∘ ⇑σ⁻¹) ν))
    (hD : IsStack D' (a.relabel _) c) (hr : IsReducedFor τ D') (z : Raw lam ν →₀ k) :
    composeSpan hlen (toSpan σ z) (WStendhalModule.of ⟨a, c, WStendhalDiagram.mk D' hD hr⟩) =
      toSpan (τ * σ)
        (underRaw (a.relabel lam) (c.relabel lam) (D'.map (relabelPiece lam)) z) := by
  classical
  refine LinearMap.congr_fun (raw_ext
    (f := ((composeSpan hlen).flip (WStendhalModule.of ⟨a, c, WStendhalDiagram.mk D' hD hr⟩)) ∘ₗ
      toSpan σ)
    (g := toSpan (τ * σ) ∘ₗ
      underRaw (a.relabel lam) (c.relabel lam) (D'.map (relabelPiece lam)))
    fun ⟨b, D, t⟩ => ?_) z
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, underRaw_single]
  have hD' : IsStack (D'.map (relabelPiece lam)) (a.relabel lam) (c.relabel lam) :=
    (isStack_relabel (lam' := lam)).2 hD
  by_cases hv : IsStack D b t ∧ IsReducedFor σ D
  · rw [toSpan_of hv.1 hv.2, composeSpan_of, composeDiagram]
    by_cases hb : b = c.relabel lam
    · subst hb
      rw [dif_pos rfl, if_pos rfl, toSpan_of (hv.1.append hD')
        ((isReducedFor_append_iff_right hlen hv.2).2 (isReducedFor_relabel.2 hr))]
      rfl
    · rw [dif_neg fun e => hb (congrArg (StendhalTriple.relabel lam) e :), if_neg hb, map_zero]
  · rw [toSpan_of_not hv, map_zero, LinearMap.zero_apply]
    split_ifs with hb
    · subst hb
      rw [toSpan_of_not]
      exact fun ⟨h1, h2⟩ => hv ⟨(isStack_append_iff_left hD').1 h1,
        (isReducedFor_append_iff_left hlen (isReducedFor_relabel.2 hr)).1 h2⟩
    · rw [map_zero]

/-- Under a diagram of a stack, lists are put as lists. -/
theorem composeSpan_toSpan_right (b : StendhalTriple (lam ∘ ⇑σ⁻¹) ν) (t : StendhalTriple lam ν)
    (D : List (Piece lam ν)) (hD : IsStack D (b.relabel lam) t) (hr : IsReducedFor σ D)
    (z : Raw (lam ∘ ⇑σ⁻¹) ν →₀ k) :
    composeSpan hlen (WStendhalModule.of ⟨b, t, WStendhalDiagram.mk D hD hr⟩) (toSpan τ z) =
      toSpan (τ * σ) (overRaw D t z) := by
  classical
  refine LinearMap.congr_fun (raw_ext
    (f := composeSpan hlen (WStendhalModule.of ⟨b, t, WStendhalDiagram.mk D hD hr⟩) ∘ₗ toSpan τ)
    (g := toSpan (τ * σ) ∘ₗ overRaw D t)
    fun ⟨a, D', c⟩ => ?_) z
  simp only [LinearMap.comp_apply, overRaw, relabelRaw_single, prepend,
    Finsupp.linearCombination_single, one_smul]
  by_cases hv : IsStack D' a c ∧ IsReducedFor τ D'
  · rw [toSpan_of hv.1 hv.2, composeSpan_of, composeDiagram]
    by_cases hb : b = c
    · subst hb
      rw [dif_pos rfl, if_pos hD, toSpan_of (hD.append ((isStack_relabel (lam' := lam)).2 hv.1))
        ((isReducedFor_append_iff_right hlen hr).2 (isReducedFor_relabel.2 hv.2))]
      rfl
    · rw [dif_neg hb, if_neg fun h => hb (relabel_inj.1 (hD.bottom_unique h)), map_zero]
  · rw [toSpan_of_not hv, map_zero]
    split_ifs with hc
    · rw [toSpan_of_not]
      exact fun ⟨h1, h2⟩ => hv ⟨isStack_relabel.1 ((isStack_append_iff_right hc).1 h1),
        isReducedFor_relabel.1 ((isReducedFor_append_iff_right hlen hr).1 h2)⟩
    · rw [map_zero]

variable (Q : I → I → MvPolynomial (Fin 2) k)

include hlen

/-- Over any diagram, the local relations give local relations. -/
theorem composeSpan_localRelation_left (y : WStendhalModule k (lam ∘ ⇑σ⁻¹) τ ν) :
    localRelationSpan Q lam σ ν ≤
      (localRelationSpan Q lam (τ * σ) ν).comap ((composeSpan hlen).flip y) := by
  induction y using WStendhalModule.induction_linear with
  | zero => intro x _; simp
  | add y y' hy hy' =>
    intro x hx
    simp only [Submodule.mem_comap, map_add]
    exact add_mem (hy hx) (hy' hx)
  | smul y r =>
    intro x hx
    simp only [Submodule.mem_comap, map_smul]
    refine Submodule.smul_mem _ r ?_
    obtain ⟨a, c, d⟩ := y
    induction d using Quot.ind with
    | mk D' =>
      refine (?_ : localRelationSpan Q lam σ ν ≤ (localRelationSpan Q lam (τ * σ) ν).comap
        ((composeSpan hlen).flip
          (WStendhalModule.of ⟨a, c, WStendhalDiagram.mk D'.1 D'.2.1 D'.2.2⟩))) hx
      classical
      refine Submodule.span_le.2 ?_
      rintro z (⟨u, t, X, p, q, h, rfl⟩ | ⟨u, E, p, q, s, t, h, rfl⟩)
      · refine (SetLike.mem_coe.trans Submodule.mem_comap).2 ?_
        rw [LinearMap.flip_apply, composeSpan_toSpan_left, LinearMap.sub_apply, map_sub, map_sub,
          underRaw_prepend, underRaw_prepend, underRaw_rawWord, underRaw_rawWord, map_sub]
        exact mem_localRelationSpan u rfl t h _
      · refine (SetLike.mem_coe.trans Submodule.mem_comap).2 ?_
        rw [LinearMap.flip_apply, composeSpan_toSpan_left, map_sub, underRaw_single,
          underRaw_single]
        split_ifs
        · refine Submodule.subset_span (Or.inr
            ⟨u, E ++ D'.1.map (relabelPiece lam), p, q, a.relabel lam, t, h, ?_⟩)
          simp [List.append_assoc]
        · simp

/-- Under any diagram, the local relations give local relations. -/
theorem composeSpan_localRelation_right (x : WStendhalModule k lam σ ν) :
    localRelationSpan Q (lam ∘ ⇑σ⁻¹) τ ν ≤
      (localRelationSpan Q lam (τ * σ) ν).comap (composeSpan hlen x) := by
  induction x using WStendhalModule.induction_linear with
  | zero => intro y _; simp
  | add x x' hx hx' =>
    intro y hy
    simp only [Submodule.mem_comap, map_add, LinearMap.add_apply]
    exact add_mem (hx hy) (hx' hy)
  | smul x r =>
    intro y hy
    simp only [Submodule.mem_comap, map_smul, LinearMap.smul_apply]
    refine Submodule.smul_mem _ r ?_
    obtain ⟨b, t, d⟩ := x
    induction d using Quot.ind with
    | mk D =>
      refine (?_ : localRelationSpan Q (lam ∘ ⇑σ⁻¹) τ ν ≤
        (localRelationSpan Q lam (τ * σ) ν).comap (composeSpan hlen
          (WStendhalModule.of ⟨b, t, WStendhalDiagram.mk D.1 D.2.1 D.2.2⟩))) hy
      classical
      refine Submodule.span_le.2 ?_
      rintro z (⟨u, t', X, p, q, h, rfl⟩ | ⟨u, E, p, q, s, t', h, rfl⟩)
      · refine (SetLike.mem_coe.trans Submodule.mem_comap).2 ?_
        rw [composeSpan_toSpan_right, overRaw, LinearMap.comp_apply, LinearMap.sub_apply,
          map_sub, map_sub, relabelRaw_prepend, relabelRaw_prepend, relabelRaw_rawWord,
          relabelRaw_rawWord, map_sub, prepend_prepend, prepend_prepend]
        split_ifs
        · rw [map_sub]
          exact mem_localRelationSpan (σ := σ⁻¹ * redPerm u)
            (D.1 ++ u.map (relabelPiece lam))
            (by rw [redPerm_append, redPerm_relabel, D.2.2.1]) t h _
        · simp
      · refine (SetLike.mem_coe.trans Submodule.mem_comap).2 ?_
        rw [composeSpan_toSpan_right, overRaw, LinearMap.comp_apply, map_sub, map_sub,
          relabelRaw_single, relabelRaw_single]
        simp only [prepend, Finsupp.linearCombination_single, one_smul]
        split_ifs
        · refine Submodule.subset_span (Or.inr
            ⟨D.1 ++ u.map (relabelPiece lam), E.map (relabelPiece lam), _, _,
              s.relabel lam, t, crossingMove_relabel (lam' := lam) h, ?_⟩)
          simp [List.append_assoc]
        · simp

/-- Over any diagram, the violated diagrams give violated diagrams. -/
theorem composeSpan_violated_left (y : WStendhalModule k (lam ∘ ⇑σ⁻¹) τ ν) :
    violatedSubmodule k lam σ ν ≤
      (violatedSubmodule k lam (τ * σ) ν).comap ((composeSpan hlen).flip y) := by
  induction y using WStendhalModule.induction_linear with
  | zero => intro x _; simp
  | add y y' hy hy' =>
    intro x hx
    simp only [Submodule.mem_comap, map_add]
    exact add_mem (hy hx) (hy' hx)
  | smul y r =>
    intro x hx
    simp only [Submodule.mem_comap, map_smul]
    refine Submodule.smul_mem _ r ?_
    obtain ⟨a, c, d⟩ := y
    induction d using Quot.ind with
    | mk D' =>
      refine (?_ : violatedSubmodule k lam σ ν ≤ (violatedSubmodule k lam (τ * σ) ν).comap
        ((composeSpan hlen).flip
          (WStendhalModule.of ⟨a, c, WStendhalDiagram.mk D'.1 D'.2.1 D'.2.2⟩))) hx
      classical
      refine Submodule.span_le.2 ?_
      rintro z ⟨s, t, E, hv, rfl⟩
      refine (SetLike.mem_coe.trans Submodule.mem_comap).2 ?_
      rw [LinearMap.flip_apply, composeSpan_toSpan_left, underRaw_single]
      split_ifs with hs
      · refine Submodule.subset_span ⟨_, t, E ++ D'.1.map (relabelPiece lam), ?_, rfl⟩
        rcases hv with hv | ⟨p, hp, hv⟩
        · have hD := D'.2.1
          rcases hl : D'.1 with _ | ⟨p, D₀⟩
          · rw [hl] at hD
            exact Or.inl (by
              rw [show a.relabel lam = s from
                (congrArg (StendhalTriple.relabel lam) hD).trans hs.symm]
              exact hv)
          · rw [hl] at hD
            refine Or.inr ⟨relabelPiece lam p, by simp, ?_⟩
            rw [relabelPiece_top, hD.2.1]
            exact hs ▸ hv
        · exact Or.inr ⟨p, List.mem_append_left _ hp, hv⟩
      · simp

/-- Under any diagram, the violated diagrams give violated diagrams. -/
theorem composeSpan_violated_right (x : WStendhalModule k lam σ ν) :
    violatedSubmodule k (lam ∘ ⇑σ⁻¹) τ ν ≤
      (violatedSubmodule k lam (τ * σ) ν).comap (composeSpan hlen x) := by
  induction x using WStendhalModule.induction_linear with
  | zero => intro y _; simp
  | add x x' hx hx' =>
    intro y hy
    simp only [Submodule.mem_comap, map_add, LinearMap.add_apply]
    exact add_mem (hx hy) (hx' hy)
  | smul x r =>
    intro y hy
    simp only [Submodule.mem_comap, map_smul, LinearMap.smul_apply]
    refine Submodule.smul_mem _ r ?_
    obtain ⟨b, t, d⟩ := x
    induction d using Quot.ind with
    | mk D =>
      refine (?_ : violatedSubmodule k (lam ∘ ⇑σ⁻¹) τ ν ≤
        (violatedSubmodule k lam (τ * σ) ν).comap (composeSpan hlen
          (WStendhalModule.of ⟨b, t, WStendhalDiagram.mk D.1 D.2.1 D.2.2⟩))) hy
      classical
      refine Submodule.span_le.2 ?_
      rintro z ⟨s, t', E, hv, rfl⟩
      refine (SetLike.mem_coe.trans Submodule.mem_comap).2 ?_
      rw [composeSpan_toSpan_right, overRaw, LinearMap.comp_apply, relabelRaw_single]
      simp only [prepend, Finsupp.linearCombination_single, one_smul]
      split_ifs
      · refine Submodule.subset_span ⟨s.relabel lam, t, _, ?_, rfl⟩
        rcases hv with hv | ⟨p, hp, hv⟩
        · exact Or.inl hv
        · refine Or.inr ⟨relabelPiece lam p,
            List.mem_append_right _ (List.mem_map_of_mem hp), ?_⟩
          rw [relabelPiece_top]
          exact hv
      · simp

end FloerLinks.Webster
