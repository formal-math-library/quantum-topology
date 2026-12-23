/-
The edges at a vertex of the tree of a cut are the planes over the ends in its piece.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceEdges

/-!
# The ends in a piece and the edges at its vertex

A manifold with boundary is cut along a collared surface in its interior.  A piece is bounded by
ends of the collar and by parts of the boundary of the manifold, and only the planes over the ends
are edges at its vertex.

## Main definitions

* `UniversalPairing.pieceEnds`: the ends in a piece.

## Main results

* `UniversalPairing.exists_endPlanes`: their planes are the edges.
-/

noncomputable section

open Set Topology
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)
open Canon (Piece TwoSidedCut)
open NormalSurfaces.TorusUniqueness (cutSet)
open LowDimensionalTopology.Chambers

namespace UniversalPairing

variable {M : Type*} [TopologicalSpace M] {C : TwoSidedCut M} {x₀ x : M}

/-- The ends of the collar in a piece. -/
def pieceEnds (C : TwoSidedCut M) (x : M) : Set ↥(piece C x) :=
  Subtype.val ⁻¹' (C.collar '' {p | p.2 = 1 ∨ p.2 = -1})

variable [T2Space M] (hx : x ∈ cutSet C.collar)

/-- **The planes over the ends in a piece are the edges at its vertex**; the piece may have other
boundary components, in the boundary of the manifold. -/
theorem exists_endPlanes [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (hinj : Canon.IsPi1Injective (piece C x)) (γ : Path x₀ x) :
    ∃ f : Piece (pieceBase hx) (pieceEnds C x) → Piece x₀ C.surfaceᶜ,
      (∀ w, (C.graph x₀).Adj (Piece.of (cutSet_subset_compl C hx) (qmk γ)) (f w)) ∧
      Function.Injective f ∧
      (∀ a, (C.graph x₀).Adj (Piece.of (cutSet_subset_compl C hx) (qmk γ)) a → ∃ w, f w = a) ∧
      ∀ g w, f (g • w) = pieceHom hx γ g • f w := by
  classical
  set v := Piece.of (cutSet_subset_compl C hx) (qmk γ)
  let val : C(↥(piece C x), M) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the coordinates of a boundary point
  have hz : ∀ {z : ↥(piece C x)}, z ∈ pieceEnds C x →
      ∃ p : C.surface × ℝ, (p.2 = 1 ∨ p.2 = -1) ∧ C.collar p = z := fun {z} hz => hz
  have hzr : ∀ {z : ↥(piece C x)}, z ∈ pieceEnds C x →
      (z : M) ∈ range C.collar := fun h => let ⟨p, _, e⟩ := hz h; ⟨p, e⟩
  let height : ∀ z, z ∈ pieceEnds C x → ℝ :=
    fun z h => (C.coord ⟨(z : M), hzr h⟩).2
  have hcoord : ∀ {z} (h : z ∈ pieceEnds C x) {p : C.surface × ℝ},
      C.collar p = z → C.coord ⟨(z : M), hzr h⟩ = p := fun h p e =>
    C.isOpenEmbedding.injective ((C.collar_coord _).trans e.symm)
  have hpm : ∀ z h, height z h = 1 ∨ height z h = -1 := fun z h => by
    obtain ⟨p, hp, e⟩ := hz h
    rw [show height z h = p.2 from congrArg Prod.snd (hcoord h e)]
    exact hp
  -- the near end is the vertex
  have hnear : ∀ z (h : z ∈ pieceEnds C x)
      (p : Quotient (pieceBase hx) z) {a : ℝ} (ha : a ≠ 0), 0 < a * height z h →
      C.side ha (C.collarLabelling.toFun (z : M) (hzr h) ((qmk γ).trans (p.map val))) = v :=
    fun z h p a ha hpos => by
      have h1 := C.endLabelling_eq_of ha (hzr h)
        (cutSet_subset_compl C (connectedComponentIn_subset _ _ z.2)) hpos
        ((qmk γ).trans (p.map val))
      rw [C.endLabelling_apply] at h1
      refine h1.trans ?_
      obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
      exact Piece.of_trans (cutSet_subset_compl C hx) _ _ (p.map continuous_subtype_val)
        fun t => cutSet_subset_compl C (connectedComponentIn_subset _ _ (p t).2)
  let edge : ∀ z, z ∈ pieceEnds C x → Quotient (pieceBase hx) z →
      Piece x₀ C.surface :=
    fun z h p => C.collarLabelling.toFun (z : M) (hzr h) ((qmk γ).trans (p.map val))
  have hedge : ∀ z h p, (0 < height z h → C.plus (edge z h p) = v) ∧
      (¬ 0 < height z h → C.minus (edge z h p) = v) := fun z h p =>
    ⟨fun hp => hnear z h p one_ne_zero (by simpa using hp), fun hp => hnear z h p _ (by
      rcases hpm z h with e | e
      · exact absurd (e ▸ one_pos) hp
      · rw [e]; norm_num)⟩
  let _ := MulAction.compHom (Piece x₀ C.surfaceᶜ) (pieceHom hx γ)
  let L : Canon.Labelling (fun (g : FundamentalGroup ↥(piece C x) (pieceBase hx))
      (u : Piece x₀ C.surfaceᶜ) => g • u) (pieceEnds C x) :=
    { toFun := fun z h p => farEnd (height z h) (edge z h p)
      map_loop := fun z h g p => by
        show _ = pieceHom hx γ g⁻¹ • farEnd (height z h) (edge z h p)
        rw [← farEnd_smul, map_inv]
        congr 1
        show _ = _ • C.collarLabelling.toFun _ _ _
        rw [← C.collarLabelling.map_loop, toPath_pieceHom]
        refine congrArg (C.collarLabelling.toFun _ _) ?_
        induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
        induction p using Path.Homotopic.Quotient.ind with | mk q => ?_
        simp only [Path.Homotopic.Quotient.trans_assoc]
        rw [← Path.Homotopic.Quotient.trans_assoc (qmk γ).symm,
          Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
        congr 1
        exact congrArg qmk (Path.map_trans l q continuous_subtype_val)
      map_path := fun z w h h' p η hη => by
        have hconst : height w h' = height z h := by
          let hgt : I → ℝ := fun t => height (η t) (hη t)
          have hc : Continuous hgt := continuous_snd.comp
            (C.continuous_coord.comp (((continuous_subtype_val.comp η.continuous)).subtype_mk _))
          have hcongr : ∀ {z z'} (e : z = z') (h : z ∈ pieceEnds C x) h',
              height z h = height z' h' := fun {z z'} e h h' => by subst e; rfl
          by_contra hne
          have h0 : ∀ r, r ∈ uIcc (height z h) (height w h') → r = 1 ∨ r = -1 := fun r hr => by
            have := (isPreconnected_range hc).ordConnected.uIcc_subset
              ⟨0, hcongr η.source (hη 0) h⟩ ⟨1, hcongr η.target (hη 1) h'⟩ hr
            obtain ⟨t, rfl⟩ := this
            exact hpm (η t) (hη t)
          rcases hpm z h with e | e <;> rcases hpm w h' with e' | e' <;>
            first | exact hne (e'.trans e.symm) | simpa [e, e'] using h0 0 (by simp [e, e'])
        show farEnd (height w h') _ = farEnd (height z h) _
        rw [hconst]
        congr 1
        show C.collarLabelling.toFun _ _ _ = _
        rw [show (qmk γ).trans ((p.trans (qmk η)).map val) =
          ((qmk γ).trans (p.map val)).trans (qmk (η.map continuous_subtype_val)) by
            induction p using Path.Homotopic.Quotient.ind with | mk q => ?_
            rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans,
              ← Path.Homotopic.Quotient.mk_map, Path.map_trans, Path.Homotopic.Quotient.mk_trans]
            rfl]
        exact C.collarLabelling.map_path _ _ (hzr h) (hzr h') _ _ fun t => hzr (hη t) }
  -- every edge at the vertex comes from a plane
  have hsurj : ∀ (e : Piece x₀ C.surface) {a : ℝ} (ha : a = 1 ∨ a = -1),
      C.side (show a ≠ 0 by rcases ha with rfl | rfl <;> norm_num) e = v →
        ∃ w, Piece.lift L w = farEnd a e := fun e a ha he => by
    obtain ⟨y, hy, d, rfl⟩ := e.exists_of
    rw [C.side_of, eq_comm, Piece.of_eq_of_iff] at he
    obtain ⟨η, hη, hd⟩ := he
    have hzc : C.collar (⟨y, hy⟩, a) ∈ cutSet C.collar := by
      rintro ⟨q, hq, eq⟩
      rw [C.isOpenEmbedding.injective eq] at hq
      rcases ha with rfl | rfl <;> simp at hq
    obtain ⟨η', hη', hh⟩ := exists_pushed C η hη hx hzc
    have hP := mem_piece_of_path (mem_connectedComponentIn hx) η' hη'
    let z : ↥(piece C x) := ⟨C.collar (⟨y, hy⟩, a), η'.target ▸ hP 1⟩
    have hzb : z ∈ pieceEnds C x := ⟨(⟨y, hy⟩, a), ha, rfl⟩
    let P : Path (pieceBase hx) z := ⟨⟨fun t => ⟨η' t, hP t⟩, η'.continuous.subtype_mk _⟩,
      Subtype.ext η'.source, Subtype.ext η'.target⟩
    refine ⟨Piece.of hzb (qmk P), ?_⟩
    rw [Piece.lift_of]
    show farEnd (height z hzb) _ = _
    rw [show height z hzb = a from congrArg Prod.snd (hcoord hzb rfl)]
    congr 1
    show C.collarLabelling.toFun _ _ _ = _
    refine (collarLabelling_eq _ _ (⟨y, hy⟩, a) rfl).trans ?_
    congr 1
    rw [Path.Homotopic.Quotient.cast_rfl_rfl, ← Path.Homotopic.Quotient.mk_map,
      show P.map continuous_subtype_val = η' from Path.ext rfl,
      Path.Homotopic.Quotient.eq.2 hh, ← hd, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  refine ⟨Piece.lift L, fun w => ?_, fun w w' hww => ?_, fun a ha => ?_,
    fun g w => Piece.lift_smul L g w⟩
  · obtain ⟨z, h, p, rfl⟩ := w.exists_of
    rw [Piece.lift_of]
    show (C.graph x₀).Adj v (farEnd (height z h) (edge z h p))
    unfold farEnd
    split
    · rename_i hp
      rw [← (hedge z h p).1 hp]
      exact (C.adj_ends hloc _).symm
    · rename_i hp
      rw [← (hedge z h p).2 hp]
      exact C.adj_ends hloc _
  · obtain ⟨z, h, p, rfl⟩ := w.exists_of
    obtain ⟨z', h', p', rfl⟩ := w'.exists_of
    rw [Piece.lift_of, Piece.lift_of] at hww
    change farEnd (height z h) (edge z h p) = farEnd (height z' h') (edge z' h' p') at hww
    have hsame : edge z h p = edge z' h' p' ∧ height z h = height z' h' := by
      unfold farEnd at hww
      rcases hpm z h with e | e <;> rcases hpm z' h' with e' | e' <;> rw [e, e'] at hww <;>
        norm_num at hww
      · exact ⟨C.ends_injective hloc hww (((hedge z h p).1 (by rw [e]; norm_num)).trans
          ((hedge z' h' p').1 (by rw [e']; norm_num)).symm), e.trans e'.symm⟩
      · exact absurd ⟨hww, ((hedge z h p).1 (by rw [e]; norm_num)).trans
          ((hedge z' h' p').2 (by rw [e']; norm_num)).symm⟩ (C.minus_ne_plus hloc _ _)
      · exact absurd ⟨((hedge z h p).2 (by rw [e]; norm_num)).trans
          ((hedge z' h' p').1 (by rw [e']; norm_num)).symm, hww⟩ (C.minus_ne_plus hloc _ _)
      · exact ⟨C.ends_injective hloc (((hedge z h p).2 (by rw [e]; norm_num)).trans
          ((hedge z' h' p').2 (by rw [e']; norm_num)).symm) hww, e.trans e'.symm⟩
    obtain ⟨⟨s, a⟩, ha, hs⟩ := hz h
    obtain ⟨⟨s', a'⟩, ha', hs'⟩ := hz h'
    obtain ⟨he, hh⟩ := hsame
    have ea : height z h = a := congrArg Prod.snd (hcoord h hs)
    have ea' : height z' h' = a' := congrArg Prod.snd (hcoord h' hs')
    obtain rfl : a' = a := ea'.symm.trans (hh.symm.trans ea)
    simp only [edge, collarLabelling_eq _ _ _ hs, collarLabelling_eq _ _ _ hs',
      Piece.of_eq_of_iff] at he
    obtain ⟨η, hη, he⟩ := he
    -- the path in the surface at the height of the two points
    let ηS : Path s s' := ⟨⟨fun t => ⟨η t, hη t⟩, η.continuous.subtype_mk _⟩,
      Subtype.ext η.source, Subtype.ext η.target⟩
    let l : Path (z : M) (z' : M) :=
      ((ηS.prod (Path.refl a')).map C.isOpenEmbedding.continuous).cast hs.symm hs'.symm
    have hlcut : ∀ t, l t ∈ cutSet C.collar := fun t => by
      rintro ⟨q, hq, eq⟩
      have : q = (ηS t, a') := C.isOpenEmbedding.injective eq
      rw [this] at hq
      rcases ha with ha | ha <;> simp only at ha <;> simp [ha] at hq
    have hlP := mem_piece_of_path z.2 l hlcut
    let L' : Path z z' := ⟨⟨fun t => ⟨l t, hlP t⟩, l.continuous.subtype_mk _⟩,
      Subtype.ext l.source, Subtype.ext l.target⟩
    refine Piece.of_eq_of_iff.2 ⟨L', fun t => ?_, eq_of_map_eq hinj _ _ ?_⟩
    · exact ⟨(ηS t, a'), ha', rfl⟩
    have key := C.out_trans_collar (ηS.prod (Path.refl a'))
    rw [show (ηS.prod (Path.refl a')).map continuous_fst = ηS from Path.ext rfl,
      show ηS.map continuous_subtype_val = η from Path.ext rfl] at key
    have he' := congrArg (fun r => r.trans (C.out s' a')) he
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl] at he'
    rw [← key, ← Path.Homotopic.Quotient.trans_assoc (C.out s a').symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] at he'
    refine trans_left_cancel (qmk γ) ?_
    refine cast_right_injective hs' (he'.trans ?_)
    induction p using Path.Homotopic.Quotient.ind with | mk q => ?_
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map]
    rw [show (q.trans L').map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(piece C x), M)).continuous =
      (q.map continuous_subtype_val).trans (L'.map continuous_subtype_val) from
        Path.map_trans _ _ _,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans]
    exact cast_trans_cast _ _ _ _ hs hs' (congrArg qmk (Path.ext rfl))
  · obtain ⟨e, he⟩ | ⟨e, he⟩ := (C.graph_adj_iff hloc).1 ha
    · obtain ⟨w, hw⟩ := hsurj e (a := -1) (.inr rfl) he.1
      exact ⟨w, hw.trans (by rw [farEnd, if_neg (by norm_num)]; exact he.2)⟩
    · obtain ⟨w, hw⟩ := hsurj e (a := 1) (.inl rfl) he.2
      exact ⟨w, hw.trans (by simpa [farEnd] using he.1)⟩

end UniversalPairing
