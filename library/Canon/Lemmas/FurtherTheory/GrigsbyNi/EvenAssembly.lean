/-
Lemmas only: a copy of the development in Detection/Balance/EvenAssembly
over the quick check of stars.
-/
import Canon.Lemmas.FurtherTheory.GrigsbyNi.RefinedPieces
import Canon.Lemmas.FloerLinks.Detection.Balance.RefinedWindows
import Canon.Lemmas.FloerLinks.Detection.Forest.RefinedPatch
import Canon.Lemmas.FloerLinks.Detection.Tongue.FinsetChain

/-!
# Even owners from moves at coarse edges

A sampled chain is refined `13` times.  Some coarse edges, every one with three squares and every
one on the curve among them, have moves in their windows, each adding one to the pieces of the
squares at a piece of the edge.  Then some of these moves, made one after the other, give a chain
with even owners.

## Main results

* `FurtherTheory.GrigsbyNi.IsSampledChain.exists_evenOwners_of_edgeMoves`
-/

open Grid.Cubical Finset Relation

namespace FurtherTheory.GrigsbyNi

open FloerLinks FloerLinks.Detection

/-- A vertex off a window shows a square to be outside of any part of it. -/
theorem IsOutside.mono {W W' : Finset Vertex} {s : Square} (h : IsOutside W' s) (hW : W ⊆ W') :
    IsOutside W s :=
  let ⟨v, hv, hv'⟩ := h
  ⟨v, hv, fun hv'' => hv' (hW hv'')⟩

variable {ι : Type*} [Fintype ι] {lo hi : Vertex} {sq : ι → Square} {a : TongueState ι}

open Classical in
/-- **Moves at coarse edges give even owners.**  Windows inside those of different coarse edges
carry moves that add one to the pieces at pieces of all junction edges and all edges of the
curve; so some of them lead from the refined chain to one with even owners. -/
theorem IsSampledChain.exists_evenOwners_of_edgeMoves
    (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev) (hne : a.S.Nonempty)
    {κ : Type*} [Fintype κ] {edge : κ → Vertex × Plane} (hedge : Function.Injective edge)
    (win : κ → Finset Vertex) (hwin : ∀ i, win i ⊆ edgeWindow (edge i))
    (l : κ → List (ι × Fin 13 × Fin 13))
    (hout : ∀ i, ∀ y ∈ l i, ∀ j, IsOutside (win j) (refinedSquare 13 sq y))
    (good : Finset Square → TongueState Square → Prop)
    (hgood : good (univ.image (refinedSquare 13 sq))
      (squareState (refinedSquare 13 sq) (refinedState 13 a h.curve)))
    (hrim : ∀ u v, curveChain a.S a.next u v = 0 →
      (univ.filter fun t => edgeSign sq a.τ t u v ≠ 0).card = 3 →
        ∃ i p p', (IsPiece 13 u v p p' ∨ IsPiece 13 v u p p') ∧
          ∀ q : ι × Fin 13 × Fin 13 → ZMod 2,
          (∀ y y', IsPieceStep (refinedCurve 13 a.S a.next) (refinedNext 13 h.curve)
            (refinedSquare 13 sq) (fun x => a.τ x.1) y y' → q y = q y') →
          ((l i).map q).sum = ∑ y ∈ univ.filter fun y =>
            edgeSign (refinedSquare 13 sq) (fun x => a.τ x.1) y p p' ≠ 0, q y)
    (hbend : ∀ u ∈ a.S, ∃ i p p',
      (IsPiece 13 u (a.next u) p p' ∨ IsPiece 13 (a.next u) u p p') ∧
      ∀ q : ι × Fin 13 × Fin 13 → ZMod 2,
        (∀ y y', IsPieceStep (refinedCurve 13 a.S a.next) (refinedNext 13 h.curve)
          (refinedSquare 13 sq) (fun x => a.τ x.1) y y' → q y = q y') →
        ((l i).map q).sum = ∑ y ∈ univ.filter fun y =>
          edgeSign (refinedSquare 13 sq) (fun x => a.τ x.1) y p p' ≠ 0, q y)
    (hmove : ∀ i X c own, good X c → IsOwning X c own →
      (∀ v ∈ win i, AgreeAt (univ.image (refinedSquare 13 sq))
        (squareState (refinedSquare 13 sq) (refinedState 13 a h.curve)) X c v) →
      ∃ X' c' own', good X' c' ∧ IsOwning X' c' own' ∧
        IsWindowMove (win i) ((l i).map (refinedSquare 13 sq)) X c own X' c' own') :
    ∃ X c, good X c ∧
      HasEvenOwners c.S c.next (Subtype.val : X → Square) fun s => c.τ s.1 := by
  have h' := h.refined_of_odd (k := 13) rfl
  obtain ⟨y₀⟩ : Nonempty (ι × Fin 13 × Fin 13) := by
    obtain ⟨v, hv⟩ := hne
    have hc : curveChain a.S a.next v (a.next v) ≠ 0 := by
      simp [curveChain, hv, h.curve.not_back v hv]
    obtain ⟨t, -⟩ := h.knot v (a.next v) hc
    exact ⟨(t, 0, 0)⟩
  set sq' := refinedSquare 13 sq with hsq'
  set b := refinedState 13 a h.curve with hb
  have hinj : Function.Injective sq' := h'.injective
  have hmem : ∀ y, sq' y ∈ univ.image sq' := fun y => mem_image_of_mem _ (mem_univ y)
  -- an owner of every vertex off the curve
  set W := (univ.biUnion fun r => squareVertices (sq' r)) \ b.S with hW
  have hex : ∀ v, ∃ r, v ∈ W → IsSoleFreeAt sq' b.τ r v := fun v => by
    by_cases hv : v ∈ W
    · obtain ⟨hv₁, hv₂⟩ := mem_sdiff.1 hv
      obtain ⟨t, -, ht⟩ := mem_biUnion.1 hv₁
      obtain ⟨r, hr⟩ := h'.free t v ht hv₂
      exact ⟨r, fun _ => hr⟩
    · exact ⟨y₀, fun e => absurd e hv⟩
  choose own hown using hex
  obtain ⟨x, hx⟩ := exists_even_moves_refined h.injective h.curve (by norm_num) h' own
    (fun v hv => hown v hv) l hrim hbend
  let own₀ : Vertex → Option Square := fun v => if v ∈ W then some (sq' (own v)) else none
  have hbi : (univ.image sq').biUnion squareVertices =
      univ.biUnion fun r => squareVertices (sq' r) := image_biUnion
  have hpiece : ∀ y y', SamePiece (univ.image sq') (squareState sq' b) (sq' y) (sq' y') ↔
      ReflTransGen (IsPieceStep b.S b.next sq' b.τ) y y' := fun y y' =>
    ⟨fun ⟨_, _, hr⟩ => (reflTransGen_isPieceStep_squareState hinj b (hmem y) (hmem y')).1 hr,
      fun hr => ⟨hmem y, hmem y',
        (reflTransGen_isPieceStep_squareState hinj b (hmem y) (hmem y')).2 hr⟩⟩
  refine exists_evenOwners_of_windowMoves win (fun i => (l i).map sq') good hgood (own₀ := own₀)
    ⟨fun v r hr => ?_, fun s hs v hv hvS => ?_⟩ (fun i j hij => ?_) (fun i r hr => ?_)
    (fun s hs => ?_) hmove (univ.filter fun i => x i = true) fun s hs _ => ?_
  · by_cases hv : v ∈ W
    · obtain rfl : sq' (own v) = r := by simpa [own₀, hv] using hr
      exact ⟨(mem_sdiff.1 hv).2, hmem _,
        (isSoleFreeAt_squareState hinj b (hmem _)).2 (hown v hv)⟩
    · simp [own₀, hv] at hr
  · obtain ⟨y, -, rfl⟩ := mem_image.1 hs
    simp [own₀, show v ∈ W from mem_sdiff.2 ⟨mem_biUnion.2 ⟨y, mem_univ _, hv⟩, hvS⟩]
  · exact (disjoint_edgeWindow fun e => hij (hedge e)).mono (hwin i) (hwin j)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
    exact ⟨hmem y, hout i y hy⟩
  · obtain ⟨y, -, rfl⟩ := mem_image.1 hs
    refine ⟨_, hmem (y.1, 6, 6), fun j => IsOutside.mono (isOutside_centre y.1 _) (hwin j),
      (hpiece _ _).2 ?_⟩
    let q : ι × Fin 13 × Fin 13 → ZMod 2 :=
      fun z => if ReflTransGen (IsPieceStep b.S b.next sq' b.τ) y z then 1 else 0
    have hconst : q y = q (y.1, 6, 6) := refined_const h.injective h.curve
      (fun z z' hz => if_congr ⟨fun e => e.tail hz, fun e => e.tail hz.symm⟩ rfl rfl) rfl
    by_contra hn
    simp only [q, if_pos ReflTransGen.refl, if_neg hn] at hconst
    exact one_ne_zero hconst
  · obtain ⟨y, -, rfl⟩ := mem_image.1 hs
    have e₁ : ownedParity (univ.image sq') (squareState sq' b) own₀ (sq' y) =
        ((W.filter fun v => ReflTransGen (IsPieceStep b.S b.next sq' b.τ) y (own v)).card :
          ZMod 2) := by
      unfold ownedParity
      rw [hbi]
      refine congrArg Nat.cast (congrArg card (filter_congr fun v hv => ?_))
      have hv' : v ∈ W := hv
      simp [own₀, if_pos hv', hpiece]
    have e₂ : ∀ i, pieceParity (univ.image sq') (squareState sq' b) ((l i).map sq') (sq' y) =
        (((l i).filter fun r => decide (ReflTransGen (IsPieceStep b.S b.next sq' b.τ) y r)).length :
          ZMod 2) := fun i => by
      unfold pieceParity
      rw [List.countP_map, List.countP_eq_length_filter]
      simp only [Function.comp_def, hpiece]
    rw [e₁, sum_congr rfl fun i _ => e₂ i, sum_filter]
    have heven := ZMod.natCast_eq_zero_iff_even.2 (hx y)
    push_cast at heven
    exact heven

end FurtherTheory.GrigsbyNi
