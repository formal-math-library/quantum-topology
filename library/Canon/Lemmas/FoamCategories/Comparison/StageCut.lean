/-
The family of a stage with the labels `n` between its layers cut.
-/
import Canon.Lemmas.FoamCategories.Comparison.CutPieces
import Canon.Lemmas.FoamCategories.Comparison.PairReduction
import Canon.Lemmas.FoamCategories.Comparison.StagePoints

/-!
# A stage with its labels `n` cut

Between labels `n` at both ends, the family of a stage beside a block of zero rows for every inner
mark of label `n` has the homology of the arcs of the straight strands, the links of births and
deaths with their labels `n` at `0`, the crossings, and a block of zero rows for every straight
label `n`, all over the variables of the marks with strands.

* `FoamCat.sameTotal_stageCut`: **the cut**.
* `FoamCat.card_noneMark_add_length`: the numbers of labels `n`.
-/

noncomputable section

namespace FoamCat

open MvPolynomial ColouredKR Diagram.Layered

/-- A list read through a sum is, up to order, the list of its two parts. -/
theorem perm_map_elim {α β γ δ : Type*} (P : List α) (c : α → β ⊕ γ) (f : β → δ) (g : γ → δ) :
    (P.map fun x => (c x).elim f g).Perm ((P.filterMap fun x => (c x).getLeft?).map f ++
      (P.filterMap fun x => (c x).getRight?).map g) := by
  induction P with
  | nil => simp
  | cons x P ih =>
    rcases hx : c x with b | b <;> simp only [List.map_cons, List.filterMap_cons, hx,
      Sum.elim_inl, Sum.elim_inr, Sum.getLeft?_inl, Sum.getLeft?_inr, Sum.getRight?_inl,
      Sum.getRight?_inr, List.cons_append]
    · exact ih.cons _
    · exact (ih.cons _).trans List.perm_middle.symm

variable {n : ℕ}

/-- The number of labels `n` in a part of a word of tokens. -/
theorem card_getElem_eq_none (w : List (Option (Strand n))) :
    Fintype.card {i : Fin w.length // w[i] = none} = w.count none := by
  rw [Fintype.card_subtype, List.count, Fin.univ_def]
  conv_rhs => rw [← List.map_getElem_finRange w, List.countP_map]
  rw [List.countP_eq_length_filter]
  exact congrArg List.length (List.filter_congr fun i _ => by
    cases hi : w[(i : ℕ)] <;> simp [hi])

/-- The number of labels `n` that enter a layer. -/
theorem count_none_dom (l : TokenLayer n) :
    (TokenLayer.dom l).count none =
      TokenLayer.straightNones l + (TokenLayer.splitEnds l).length := by
  obtain ⟨p, f | z | z | c, q⟩ := l
  · exact f.elim
  all_goals
    simp [TokenLayer.dom, TokenLayer.tokensIn, TokenLayer.straightNones, TokenLayer.splitEnds,
      List.count_append, apply_ite List.length]
  all_goals omega

variable {u v : List (Option (Strand n))} {ls : List (TokenLayer n)}
  (h : IsTokenPath u ls v)

/-- A mark between two layers is at the top and at the bottom of a layer. -/
theorem exists_place_innerMark (s : InnerMark u ls) (r : Bool) :
    ∃ y : Σ i : Fin ls.length, TokenLayer.End ls[(i : ℕ)],
      y.2.isRight = r ∧ layerMark h y.1 y.2 = markPoint h (.inr s) := by
  cases r
  · obtain ⟨y, hy, e⟩ := (exists_isLeft_iff h (markPoint h (.inr s))).2
      (show (s.1 : ℕ) + 1 ≠ ls.length by omega)
    exact ⟨y, Sum.isRight_eq_false.2 hy, e⟩
  · exact (exists_isRight_iff h (markPoint h (.inr s))).2 (Nat.succ_ne_zero _)

omit h in
/-- The labels at the corners of a crossing whose strands run forwards are its colours. -/
theorem tokenLabel_crossEnds : ∀ (l : TokenLayer n) {t : TokenLayer.State l}
    (_ : TokenLayer.Fitting l t), ∀ D ∈ TokenLayer.crossEnds l, ∀ j,
    tokenLabel (TokenLayer.endToken l (D.2.2.2 j)) = cornerColour D.1 D.2.1 j
  | (_, .inl f, _), _, _, _, _, _ => f.elim
  | (_, .inr (.inl _), _), _, _, D, hD, _ => by simp [TokenLayer.crossEnds] at hD
  | (_, .inr (.inr (.inl _)), _), _, _, D, hD, _ => by simp [TokenLayer.crossEnds] at hD
  | (p, .inr (.inr (.inr (x, y, o))), q), t, ht, D, hD, j => by
    obtain rfl := List.mem_singleton.1 hD
    exact TokenLayer.tokenLabel_pieceEnd _ t ht (.inr (.inr ())) j

variable (hL : 0 < ls.length) (hf : ∀ i : Fin ls.length,
    ∃ t : TokenLayer.State ls[(i : ℕ)], TokenLayer.Fitting _ t)
  (hu : ∀ t ∈ u, t = none) (hv : ∀ t ∈ v, t = none)

include hL hu hv in
/-- The variables between the layers are those of strands and those of labels `n`. -/
theorem bijective_cutVar : Function.Bijective (cutVar h) := by
  constructor
  · rintro ⟨s, i⟩ ⟨s', i'⟩ e
    simp only [cutVar] at e
    split_ifs at e with h₁ h₂ h₂
    · have e' := Sum.inr.inj e
      obtain rfl : s = s' := congrArg (fun z => z.1.1) e'
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg (fun z => (z.2 : ℕ)) e')))
    · have e' := Sum.inl.inj e
      obtain rfl : s = s' := Sum.inr_injective ((bijective_markPoint h hL).1
        (congrArg (fun z => z.1.1) e'))
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg (fun z : MarkVar u ls => (z.2 : ℕ)) e')))
  · rintro (⟨⟨y, hy⟩, i⟩ | ⟨⟨s, hs⟩, i⟩)
    · obtain ⟨s, rfl⟩ := exists_innerMark h hL hu hv ⟨y, hy⟩
      refine ⟨⟨s, Fin.cast (tokenLabel_markToken ⟨markPoint h (.inr s), hy⟩).symm i⟩, ?_⟩
      have hne : ¬(tokensAt u ls (s.1 + 1))[s.2] = none := Option.isSome_iff_ne_none.1 hy
      exact (dif_neg hne).trans rfl
    · exact ⟨⟨s, Fin.cast (by rw [innerColour, hs]; rfl) i⟩, by rw [cutVar, dif_pos hs]; rfl⟩

variable {k : Type} [Field k] [CharZero k]
  {χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
    (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}
  (hχ : ∀ a b positive t t', CrossingStep positive t t' →
    MarkedWeb.IsMorphism n (χ a b positive t t') 1)

include hu hv hχ in
/-- **A stage with its labels `n` cut.** -/
theorem sameTotal_stageCut :
    SameTotal MarkedWeb.varDegree MarkedWeb.varDegree ((n : ℤ) + 1)
      (listFamily (List.replicate (Fintype.card (NoneMark u ls))
          (Factor.link n 0 (0 : Fin n → MvPolynomial (Σ s, Fin (innerColour u ls s)) k) 0) ++
        List.ofFn (mappedFamily n χ (killEnds k (endColour (u.map tokenLabel) (v.map tokenLabel))
          (innerColour u ls)).toRingHom (stagePlaces h hL hf k n))))
      (listFamily (List.replicate (ls.map TokenLayer.straightNones).sum
          (Factor.link n 0 (0 : Fin n → MvPolynomial (MarkVar u ls) k) 0) ++
        ((pairArcs (fun x : SomeMark u ls => (markStrand x).label)
              (stageMarkPairs h TokenLayer.straightEnds)).map (Arc.factor k n) ++
          (stageMarkPairs h TokenLayer.splitEnds).map
            (splitLink n k fun x => (markStrand x).label) ++
          (stageMarkPairs h TokenLayer.mergeEnds).map
            (mergeLink n k fun x => (markStrand x).label) ++
          (stageCorners h fun x => (markStrand x).label).map fun C =>
            Factor.ofCrossing n C.1 C.2.1 C.2.2.1 (χ C.1 C.2.1 C.2.2.1) C.2.2.2.1
              C.2.2.2.2))) := by
  choose t ht using id hf
  let lab := fun x : SomeMark u ls => (markStrand x).label
  let Z : Factor k (MarkVar u ls) := Factor.link n 0 (0 : Fin n → _) 0
  let Ga : StageMark u ls × StageMark u ls → Factor k (MarkVar u ls) := fun p =>
    if hp : (markToken p.1).isSome ∧ (markToken p.2).isSome then
      if he : lab ⟨p.1, hp.1⟩ = lab ⟨p.2, hp.2⟩ then
        Arc.factor k n (colP := lab) ⟨(⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩), he⟩ else Z
    else Z
  let Gs : StageMark u ls × StageMark u ls → Factor k (MarkVar u ls) := fun p =>
    if hp : (markToken p.1).isSome ∧ (markToken p.2).isSome then
      splitLink n k lab (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) else Z
  let Gm : StageMark u ls × StageMark u ls → Factor k (MarkVar u ls) := fun p =>
    if hp : (markToken p.1).isSome ∧ (markToken p.2).isSome then
      mergeLink n k lab (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) else Z
  let Gc : ℕ × ℕ × Bool × (Fin 4 → StageMark u ls) → Factor k (MarkVar u ls) := fun C =>
    if hC : ∀ j, (markToken (C.2.2.2 j)).isSome then
      if hg : ∀ j, lab ⟨C.2.2.2 j, hC j⟩ = cornerColour C.1 C.2.1 j then
        Factor.ofCrossing n C.1 C.2.1 C.2.2.1 (χ C.1 C.2.1 C.2.2.1)
          (fun j => (⟨C.2.2.2 j, hC j⟩ : SomeMark u ls)) hg else Z
    else Z
  have hGa : ∀ A : Arc lab, Ga (A.1.1.1, A.1.2.1) = A.factor k n := fun A =>
    (dif_pos (And.intro A.1.1.2 A.1.2.2)).trans (dif_pos A.2)
  have hGs : ∀ y z : SomeMark u ls, Gs (y.1, z.1) = splitLink n k lab (y, z) := fun y z =>
    dif_pos (And.intro y.2 z.2)
  have hGm : ∀ y z : SomeMark u ls, Gm (y.1, z.1) = mergeLink n k lab (y, z) := fun y z =>
    dif_pos (And.intro y.2 z.2)
  have hGc : ∀ C : Corners lab, Gc (C.1, C.2.1, C.2.2.1, fun j => (C.2.2.2.1 j).1) =
      Factor.ofCrossing n C.1 C.2.1 C.2.2.1 (χ C.1 C.2.1 C.2.2.1) C.2.2.2.1 C.2.2.2.2 := fun C =>
    (dif_pos fun j => (C.2.2.2.1 j).2).trans (dif_pos C.2.2.2.2)
  choose c hc hlayer using fun i : Fin ls.length => exists_layerCut h hL (χ := χ) hu hv
    ls[(i : ℕ)] (layerMark h i) (markToken_layerMark h i)
    (fun j b => colour_pieceMark h hL hf ⟨i, j⟩ b) Ga Gs Gm Gc hGa hGs hGm hGc
  let P : List (StagePieceIndex ls) := (List.finRange ls.length).sigma fun i : Fin ls.length =>
    (Finset.univ : Finset (TokenLayer.Index ls[(i : ℕ)])).toList
  have hPnd : P.Nodup := (List.nodup_finRange _).sigma fun i => Finset.nodup_toList _
  have hPmem : ∀ x, x ∈ P := fun x => List.mem_sigma.2 ⟨List.mem_finRange _, by simp⟩
  let G : StagePieceIndex ls → Factor k (Σ s, Fin (innerColour u ls s)) := fun x =>
    (stagePieceAt h hL hf k n x).factor n χ (killEnds k (endColour (u.map tokenLabel)
      (v.map tokenLabel)) (innerColour u ls)).toRingHom
  let C := fun x : StagePieceIndex ls => c x.1 x.2
  have hC : ∀ x, IsPieceCut h hL (G x) (fun b => layerMark h x.1 (TokenLayer.pieceEnd _ x.2 b))
      (fun b => (TokenLayer.pieceEnd _ x.2 b).isRight) (C x) := fun x => hc x.1 x.2
  let Q := P.filterMap fun x => (C x).getLeft?
  let L := P.filterMap fun x => (C x).getRight?
  let z : ℤ × LinkSide k (MarkVar u ls) n (NoneMark u ls) ×
      LinkSide k (MarkVar u ls) n (NoneMark u ls) := (0, Sum.inl 0, Sum.inl 0)
  let ρ : MvPolynomial (Σ s, Fin (innerColour u ls s)) k →ₐ[k]
      MvPolynomial (MarkVar u ls ⊕ NoneMark u ls × Fin n) k := rename (cutVar h)
  -- degrees
  have hρ : ∀ p j, IsWeightedHomogeneous MarkedWeb.varDegree p j →
      IsWeightedHomogeneous (markWeight MarkedWeb.varDegree) (ρ p) j := fun p j hp => by
    have e : ρ = aeval fun x : Σ s, Fin (innerColour u ls s) =>
        (X (cutVar h x) : MvPolynomial (MarkVar u ls ⊕ NoneMark u ls × Fin n) k) :=
      algHom_ext fun x => by simp [ρ]
    rw [e]
    refine isWeightedHomogeneous_aeval (fun x => ?_) hp
    have hw : markWeight (MarkedWeb.varDegree : MarkVar u ls → ℤ) (cutVar h x) =
        MarkedWeb.varDegree x := by
      unfold cutVar
      split_ifs <;> rfl
    exact hw ▸ isWeightedHomogeneous_X k _ _
  let ψ : MvPolynomial (MarkVar u ls ⊕ NoneMark u ls × Fin n) k →ₐ[k]
      MvPolynomial (MarkVar u ls) k := aeval (Sum.elim X 0)
  have hψ : ∀ p j, IsWeightedHomogeneous (markWeight MarkedWeb.varDegree) p j →
      IsWeightedHomogeneous MarkedWeb.varDegree (ψ p) j := fun p j hp => by
    refine isWeightedHomogeneous_aeval (fun x => ?_) hp
    rcases x with x | x
    · exact isWeightedHomogeneous_X k MarkedWeb.varDegree x
    · exact isWeightedHomogeneous_zero k _ _
  have hψι : ψ.toRingHom.comp (markIncl (n := n) (N := NoneMark u ls)).toRingHom =
      RingHom.id (MvPolynomial (MarkVar u ls) k) :=
    RingHom.ext fun p => AlgHom.congr_fun
      (show ψ.comp markIncl = AlgHom.id k _ from algHom_ext fun x => by simp [ψ]) p
  -- the factors are morphic
  have hz : ∀ {σ : Type} (w : σ → ℤ), ∃ e,
      (Factor.link n 0 (0 : Fin n → MvPolynomial σ k) 0).IsMorphic w ((n : ℤ) + 1) e := fun w =>
    ⟨_, Factor.isMorphic_link (fun _ => isWeightedHomogeneous_zero k w _)
      fun _ => isWeightedHomogeneous_zero k w _⟩
  have hG : ∀ x, ∃ e, (G x).IsMorphic MarkedWeb.varDegree ((n : ℤ) + 1) e := fun x =>
    ⟨_, TokenLayer.isMorphic_piecePlace n (fun _ _ => isWeightedHomogeneous_killEnds) hχ _
      (t x.1) x.2 (pieceMark h hL x) (colour_pieceMark h hL hf x)⟩
  have hQ : ∀ q ∈ Q, q.2.1.IsHomogeneous MarkedWeb.varDegree ∧
      q.2.2.IsHomogeneous MarkedWeb.varDegree := fun q hq => by
    obtain ⟨x, -, hx⟩ := List.mem_filterMap.1 hq
    exact ((hC x).1 q (Sum.getLeft?_eq_some_iff.1 hx)).2
  have hLm : ∀ F ∈ L, ∃ e, F.IsMorphic MarkedWeb.varDegree ((n : ℤ) + 1) e := fun F hF => by
    obtain ⟨x, -, hx⟩ := List.mem_filterMap.1 hF
    obtain ⟨e, he⟩ := hG x
    have := (he.map hρ).map hψ
    rw [(hC x).2.1 F (Sum.getRight?_eq_some_iff.1 hx), Factor.map_map, hψι, Factor.map_id] at this
    exact ⟨_, this⟩
  -- every mark of label `n` is left by one link and entered by one
  have hside : ∀ r : Bool, (Q.filterMap fun q => (if r then q.2.1 else q.2.2).getRight?).Nodup ∧
      ∀ e, e ∈ Q.filterMap fun q => (if r then q.2.1 else q.2.2).getRight? := fun r => by
    let F : (Σ x : StagePieceIndex ls, Fin (TokenLayer.pieceEnds _ x.2)) → Option (NoneMark u ls) :=
      fun a => if (TokenLayer.pieceEnd _ a.1.2 a.2).isRight = r then
        (markSide h hL k (layerMark h a.1.1 (TokenLayer.pieceEnd _ a.1.2 a.2))).getRight? else none
    have e : (Q.filterMap fun q => (if r then q.2.1 else q.2.2).getRight?) =
        (P.sigma fun x => List.finRange (TokenLayer.pieceEnds _ x.2)).filterMap F := by
      rw [List.sigma, List.filterMap_flatMap, List.filterMap_filterMap,
        List.filterMap_eq_flatMap_toList]
      refine List.flatMap_congr fun x _ => ?_
      rw [List.filterMap_map]
      refine Eq.trans ?_ ((hC x).2.2 r)
      rcases C x with q | G' <;> rfl
    rw [e]
    have hmark : ∀ a e, F a = some e → (TokenLayer.pieceEnd _ a.1.2 a.2).isRight = r ∧
        markPoint h (.inr e.1) = layerMark h a.1.1 (TokenLayer.pieceEnd _ a.1.2 a.2) := by
      intro a e ha
      simp only [F] at ha
      split_ifs at ha with hr
      exact ⟨hr, (getRight?_markSide_eq_some_iff h hL _ e).1 ha⟩
    refine ⟨List.Nodup.filterMap ?_ (hPnd.sigma fun x => List.nodup_finRange _), fun e => ?_⟩
    · rintro ⟨⟨i, j⟩, b⟩ ⟨⟨i', j'⟩, b'⟩ e ha ha'
      obtain ⟨h₁, h₂⟩ := hmark _ e ha
      obtain ⟨h₁', h₂'⟩ := hmark _ e ha'
      have q := layerMark_injective h (x := ⟨i, TokenLayer.pieceEnd _ j b⟩)
        (y := ⟨i', TokenLayer.pieceEnd _ j' b'⟩) (h₂.symm.trans h₂') (h₁.trans h₁'.symm)
      obtain rfl : i = i' := congrArg Sigma.fst q
      obtain ⟨rfl, q⟩ := Sigma.mk.inj_iff.1 ((TokenLayer.bijective_pieceEnd _).1
        (a₁ := ⟨j, b⟩) (a₂ := ⟨j', b'⟩) (eq_of_heq (Sigma.mk.inj_iff.1 q).2))
      rw [eq_of_heq q]
    · obtain ⟨⟨i, y⟩, hy, he⟩ := exists_place_innerMark h e.1 r
      obtain ⟨⟨j, b⟩, rfl⟩ := (TokenLayer.bijective_pieceEnd ls[(i : ℕ)]).2 y
      refine List.mem_filterMap.2 ⟨⟨⟨i, j⟩, b⟩,
        List.mem_sigma.2 ⟨hPmem _, List.mem_finRange _⟩, ?_⟩
      exact (if_pos hy).trans ((getRight?_markSide_eq_some_iff h hL _ e).2 he.symm)
  have hloop : ∀ q ∈ Q, ∀ e, q.2.1 = Sum.inr e → q.2.2 ≠ Sum.inr e := fun q hq e h₁ h₂ => by
    obtain ⟨x, -, hx⟩ := List.mem_filterMap.1 hq
    have key : ∀ r : Bool, (if r then q.2.1 else q.2.2) = Sum.inr e → ∃ b,
        (TokenLayer.pieceEnd _ x.2 b).isRight = r ∧
          markPoint h (.inr e.1) = layerMark h x.1 (TokenLayer.pieceEnd _ x.2 b) := by
      intro r hr
      have hs := (hC x).2.2 r
      rw [Sum.getLeft?_eq_some_iff.1 hx, Sum.elim_inl, hr] at hs
      have he : e ∈ ((Sum.inr e : LinkSide k (MarkVar u ls) n (NoneMark u ls)).getRight?).toList :=
        by simp
      rw [hs] at he
      obtain ⟨b, -, hb⟩ := List.mem_filterMap.1 he
      split_ifs at hb with hr'
      exact ⟨b, hr', (getRight?_markSide_eq_some_iff h hL _ e).1 hb⟩
    obtain ⟨b, hb, eb⟩ := key true h₁
    obtain ⟨b', hb', eb'⟩ := key false h₂
    have q := congrArg (fun m : StageMark u ls => (m.1 : ℕ)) (eb.symm.trans eb')
    rcases he : TokenLayer.pieceEnd _ x.2 b with a | a <;> rw [he] at hb q <;>
      rcases he' : TokenLayer.pieceEnd _ x.2 b' with a' | a' <;> rw [he'] at hb' q <;>
      simp [layerMark] at hb hb' q
  -- the pieces, renamed
  refine (sameTotal_perm (L' := List.replicate (Fintype.card (NoneMark u ls))
    (Factor.link n 0 0 0) ++ P.map G) (List.Perm.append_left _ ?_) fun F hF => ?_).trans ?_
  · refine (List.Perm.of_eq (List.map_ofFn (f := stagePieceEquiv ls) (g := G)).symm).trans
      (List.Perm.map _ ?_)
    exact (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 (stagePieceEquiv ls).injective) hPnd).2
      fun x => iff_of_true ((List.mem_ofFn' _ _).2 ((stagePieceEquiv ls).surjective x)) (hPmem x)
  · rcases List.mem_append.1 hF with hF | hF
    · exact List.eq_of_mem_replicate hF ▸ hz _
    · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hF
      exact hG (stagePieceEquiv ls j)
  refine (sameTotal_map _ ρ (renameEquiv k (Equiv.ofBijective _
    (bijective_cutVar h hL hu hv))).bijective hρ).trans ?_
  refine (sameTotal_forall₂ (L' := List.replicate (Fintype.card (NoneMark u ls))
    (Factor.markLink z) ++ P.map fun x => (C x).elim Factor.markLink
      (Factor.map · markIncl.toRingHom)) ?_).1.trans ?_
  · simp only [List.map_append, List.map_replicate, List.map_map]
    have e : (Factor.link n 0 (0 : Fin n → MvPolynomial (Σ s, Fin (innerColour u ls s)) k) 0).map
        ρ.toRingHom = Factor.markLink z := by
      rw [Factor.map_link]
      simp only [z, Factor.markLink]
      congr 1
    rw [e]
    refine List.rel_append (List.forall₂_same.2 fun _ _ => Factor.Renames.refl _)
      (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
        (List.forall₂_same.2 fun x _ => ?_)))
    rcases hx : C x with q | G'
    · exact ((hC x).1 q hx).1
    · rw [Function.comp_apply, (hC x).2.1 G' hx]
      exact Factor.Renames.refl _
  -- the marks cut
  refine (sameTotal_perm (L' := (List.replicate (Fintype.card (NoneMark u ls)) z ++ Q).map
    Factor.markLink ++ L.map (Factor.map · markIncl.toRingHom)) ?_ fun F hF => ?_).trans
    ((sameTotal_cutMarks Q hQ (hside true) (hside false) hloop L hLm).trans
      (sameTotal_perm ?_ fun F hF => ?_))
  · rw [List.map_append, List.map_replicate, List.append_assoc]
    exact (perm_map_elim P C _ _).append_left _
  · rcases List.mem_append.1 hF with hF | hF
    · obtain rfl := List.eq_of_mem_replicate hF
      exact exists_isMorphic_markLink
        (fun x hx i => Sum.inl.inj hx ▸ isWeightedHomogeneous_zero k _ _)
        fun x hx i => Sum.inl.inj hx ▸ isWeightedHomogeneous_zero k _ _
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hF
      rcases hx : C x with q | G'
      · exact exists_isMorphic_markLink ((hC x).1 q hx).2.1 ((hC x).1 q hx).2.2
      · obtain ⟨e, he⟩ := hG x
        rw [Sum.elim_inr, ← (hC x).2.1 G' hx]
        exact ⟨_, he.map hρ⟩
  · have hA : (List.finRange ls.length).flatMap (fun i : Fin ls.length =>
        List.replicate (TokenLayer.straightNones ls[(i : ℕ)]) Z) =
          List.replicate (ls.map TokenLayer.straightNones).sum Z := by
      refine List.eq_replicate_iff.2 ⟨?_, fun F hF => ?_⟩
      · rw [List.length_flatMap]
        conv_rhs => rw [← List.map_getElem_finRange ls, List.map_map]
        simp [Function.comp_def]
      · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hF
        exact List.eq_of_mem_replicate hi
    have ha : (pairArcs lab (stageMarkPairs h TokenLayer.straightEnds)).map (Arc.factor k n) =
        (List.finRange ls.length).flatMap fun i : Fin ls.length =>
          (TokenLayer.straightEnds ls[(i : ℕ)]).map
            (Ga ∘ Prod.map (layerMark h i) (layerMark h i)) := by
      rw [pairArcs, stageMarkPairs, List.map_filterMap, List.filterMap_filterMap,
        List.filterMap_flatMap]
      refine List.flatMap_congr fun i _ => ?_
      rw [List.filterMap_map, ← List.filterMap_eq_map]
      refine List.filterMap_congr fun a ha => ?_
      obtain ⟨w, h₁, h₂⟩ := TokenLayer.endToken_straightEnds ha
      rw [← markToken_layerMark h] at h₁ h₂
      have hs : (markToken (layerMark h i a.1)).isSome ∧ (markToken (layerMark h i a.2)).isSome :=
        ⟨by simp [h₁], by simp [h₂]⟩
      have he : lab ⟨_, hs.1⟩ = lab ⟨_, hs.2⟩ :=
        (tokenLabel_markToken ⟨_, hs.1⟩).symm.trans ((congrArg tokenLabel (h₁.trans h₂.symm)).trans
          (tokenLabel_markToken ⟨_, hs.2⟩))
      simp only [Function.comp_apply, dif_pos hs, Option.bind_some]
      rw [dif_pos he, Option.map_some]
      exact congrArg some (hGa ⟨(⟨_, hs.1⟩, ⟨_, hs.2⟩), he⟩).symm
    have hs : (stageMarkPairs h TokenLayer.splitEnds).map (splitLink n k lab) =
        (List.finRange ls.length).flatMap fun i : Fin ls.length =>
          (TokenLayer.splitEnds ls[(i : ℕ)]).map
            (Gs ∘ Prod.map (layerMark h i) (layerMark h i)) :=
      map_stageMarkPairs_eq_flatMap h (fun l a ha => by
        obtain ⟨w, -, h₁, h₂⟩ := TokenLayer.endToken_splitEnds ha
        simp [h₁, h₂]) _ _ fun i a h₁ h₂ => (hGs ⟨_, h₁⟩ ⟨_, h₂⟩).symm
    have hm : (stageMarkPairs h TokenLayer.mergeEnds).map (mergeLink n k lab) =
        (List.finRange ls.length).flatMap fun i : Fin ls.length =>
          (TokenLayer.mergeEnds ls[(i : ℕ)]).map
            (Gm ∘ Prod.map (layerMark h i) (layerMark h i)) :=
      map_stageMarkPairs_eq_flatMap h (fun l a ha => by
        obtain ⟨w, -, h₁, h₂⟩ := TokenLayer.endToken_mergeEnds ha
        simp [h₁, h₂]) _ _ fun i a h₁ h₂ => (hGm ⟨_, h₁⟩ ⟨_, h₂⟩).symm
    have hX : ((stageCorners h lab).map fun C => Factor.ofCrossing n C.1 C.2.1 C.2.2.1
          (χ C.1 C.2.1 C.2.2.1) C.2.2.2.1 C.2.2.2.2) =
        (List.finRange ls.length).flatMap fun i : Fin ls.length =>
          (TokenLayer.crossEnds ls[(i : ℕ)]).map
            fun C => Gc (C.1, C.2.1, C.2.2.1, layerMark h i ∘ C.2.2.2) := by
      rw [stageCorners, List.map_filterMap, List.filterMap_flatMap]
      refine List.flatMap_congr fun i _ => ?_
      rw [List.filterMap_map, ← List.filterMap_eq_map]
      refine List.filterMap_congr fun D hD => ?_
      have hS : ∀ j, (markToken (layerMark h i (D.2.2.2 j))).isSome := fun j => by
        obtain ⟨w, hw, -⟩ := TokenLayer.endToken_crossEnds _ D hD j
        rw [markToken_layerMark h, hw]
        rfl
      have hg : ∀ j, lab ⟨_, hS j⟩ = cornerColour D.1 D.2.1 j := fun j => by
        refine (tokenLabel_markToken ⟨_, hS j⟩).symm.trans ?_
        rw [markToken_layerMark h]
        exact tokenLabel_crossEnds _ (ht i) D hD j
      simp only [Function.comp_apply, dif_pos hS, dif_pos hg, Option.map_some]
      exact congrArg some (hGc ⟨D.1, D.2.1, D.2.2.1, fun j => ⟨_, hS j⟩, hg⟩).symm
    refine List.Perm.trans (l₂ := P.map fun x => (C x).elim Factor.cutLink id) ?_ ?_
    · exact (List.Perm.of_eq (congrArg _ (List.map_id L).symm)).trans
        (perm_map_elim P C Factor.cutLink id).symm
    have eP : (P.map fun x => (C x).elim Factor.cutLink id) =
        (List.finRange ls.length).flatMap fun i : Fin ls.length =>
          (Finset.univ : Finset (TokenLayer.Index ls[(i : ℕ)])).toList.map
            fun j => (c i j).elim Factor.cutLink id := by
      simp [P, C, List.sigma, List.map_flatMap, Function.comp_def]
    rw [eP, ha, hs, hm, hX, ← hA, List.append_assoc, List.append_assoc]
    refine (List.Perm.flatMap_left _ fun i _ => hlayer i).trans ?_
    refine (List.flatMap_append_perm _ _ _).symm.trans (List.Perm.append_left _ ?_)
    refine (List.flatMap_append_perm _ _ _).symm.trans (List.Perm.append_left _ ?_)
    refine (List.flatMap_append_perm _ _ _).symm.trans (List.Perm.append_left _ ?_)
    exact (List.flatMap_append_perm _ _ _).symm
  · have hh : ∀ p : LinkSide k (MarkVar u ls) n (NoneMark u ls),
        p.IsHomogeneous MarkedWeb.varDegree → ∀ i : Fin n, IsWeightedHomogeneous
          MarkedWeb.varDegree (p.elim id 0 i) (2 * (((i : ℕ) : ℤ) + 1)) := fun p hp i => by
      rcases p with x | e
      · exact hp x rfl i
      · exact isWeightedHomogeneous_zero k _ _
    rcases List.mem_append.1 hF with hF | hF
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hF
      exact ⟨_, Factor.isMorphic_link (hh _ (hQ q hq).1) (hh _ (hQ q hq).2)⟩
    · exact hLm F hF

include h hL hu in
/-- **The numbers of labels `n`**: each between the layers or at the bottom is a straight one or
that of a birth in the layer above it. -/
theorem card_noneMark_add_length :
    Fintype.card (NoneMark u ls) + u.length =
      (stageMarkPairs h TokenLayer.splitEnds).length +
        (ls.map TokenLayer.straightNones).sum := by
  have hsplit : (stageMarkPairs h TokenLayer.splitEnds).length =
      ∑ i : Fin ls.length, (TokenLayer.splitEnds ls[(i : ℕ)]).length := by
    rw [← List.length_map (f := fun _ => ()), map_stageMarkPairs_eq_flatMap h
      (fun l a ha => by
        obtain ⟨w, -, h₁, h₂⟩ := TokenLayer.endToken_splitEnds ha
        simp [h₁, h₂]) (fun _ => ()) (fun _ _ => ()) fun _ _ _ _ => rfl,
      List.length_flatMap, Fin.sum_univ_def]
    simp
  have hA : (ls.map TokenLayer.straightNones).sum =
      ∑ i : Fin ls.length, TokenLayer.straightNones ls[(i : ℕ)] := by
    conv_lhs => rw [← List.map_getElem_finRange ls, List.map_map]
    rw [Fin.sum_univ_def]
    rfl
  have hM : Fintype.card (NoneMark u ls) =
      ∑ r ∈ Finset.range (ls.length - 1), (tokensAt u ls (r + 1)).count none := by
    rw [Fintype.card_congr (show NoneMark u ls ≃ Σ r : Fin (ls.length - 1),
        {a : Fin (tokensAt u ls (r + 1)).length // (tokensAt u ls (r + 1))[a] = none} from
      ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun _ => rfl,
        fun _ => rfl⟩), Fintype.card_sigma, Finset.sum_range]
    exact Finset.sum_congr rfl fun r _ => card_getElem_eq_none _
  rw [hM, hsplit, hA, ← Finset.sum_add_distrib,
    ← List.count_eq_length.2 fun b hb => (hu b hb).symm]
  obtain ⟨m, hm⟩ : ∃ m, ls.length = m + 1 := ⟨ls.length - 1, by omega⟩
  have e : ∀ i : Fin ls.length, (TokenLayer.splitEnds ls[(i : ℕ)]).length +
      TokenLayer.straightNones ls[(i : ℕ)] = (tokensAt u ls i).count none := fun i => by
    rw [tokensAt_eq_dom h i i.isLt, count_none_dom, Nat.add_comm]
  rw [Fintype.sum_congr _ _ e, ← Finset.sum_range fun i => (tokensAt u ls i).count none, hm,
    Finset.sum_range_succ', Nat.add_sub_cancel]
  simp [tokensAt]

end FoamCat

end
