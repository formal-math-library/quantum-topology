/-
The matrices of the first Reidemeister moves, entry by entry.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.RightCurlOne

/-!
# The source's matrices of a first move

A strand is replaced by a standard curl, turning left or right and positive or negative, whatever
lies outside the disc.  The source gives the chain maps as matrices.  For a positive curl the entry
between the strand and the smoothed curl is the cup and, back, the decorated cap; for a negative one
it is the decorated cup and, back, the cap.  There are no others.  The chain maps with these
matrices are maps of the move, and inverse up to homotopy.

* `FoamCat.IsDecoratedMap`: the map of a foam decorated with dots on the strand and in the loop.
* `FoamCat.HasFirstMatrix`: two maps have the source's matrices.
* `FoamCat.exists_hasFirstMatrix`: there are such maps.
* `FoamCat.HasFirstMatrix.isReidemeisterMap`: **they are maps of the move.**
* `FoamCat.HasFirstMatrix.isHomotopyInverse`: they are inverse up to homotopy.
-/

open GlFoam GlFoam.DrawnDiagram FloerLinks

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

open StandardCurl (disc centre strandDot curlDots curlDots_eq plainTerms dottedTerms)

variable {N : ℕ}

section Loop

variable {Γ Γ' : PlaneWeb} {P : Fin 5 → ℝ × ℝ} {z : ℝ}

/-- **The map of a decorated foam.**  Let `Y` be a dot in the middle of the loop and `X` one on the
strand, at height `z`.  The map `F` is that of `W` decorated with minus the sum of the `Y ^ i X ^ k`
with `i + k = N - 1`, up to terms with fewer dots that vanish at `xⱼ = 0`: the coefficient of
`Y ^ i X ^ k` is minus that of `T ^ (i + 1 + k)` in `∏ⱼ (T - xⱼ)`. -/
def IsDecoratedMap (W : FoamBetween Γ Γ') (z : ℝ)
    (F : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ') : Prop :=
  ∃ V : ℕ → ℕ → FoamBetween Γ Γ',
    (∀ i k, (V i k).toFoam = W.toFoam ∧ HasDots (V i k) (curlDots i k z)) ∧
    F = -∑ i ∈ Finset.range N, ∑ k ∈ Finset.range (N - i),
      CurlMaps.rootSym N (i + 1 + k) • StateSpace.foamMap N ℤ (V i k)

/-- The pieces `T` are the foam with a disc in the loop, and dots on this disc and on the strand. -/
def ArePiecesOf (T : SymPoly N ℤ → ℕ → ℕ → LocalTerm N) (h : IsPolygonStep Γ Γ' 1 P centre)
    (z : ℝ) : Prop :=
  (∀ a i k, (T a i k).coeff = a) ∧
    (∀ (W : FoamBetween Γ Γ') (a : SymPoly N ℤ) (i k : ℕ), IsPolygonShaped W P centre 1 →
      HasDots W (curlDots i k z) → (T a i k).IsRealizedBy disc W) ∧
    ∃ wall, (strandDot, z) ∈ foamSupport (FoamBetween.polygonStep h 1) ∧
      ∀ t, (strandDot, z) ∈ convexHull ℝ (Set.range (polygonVertex Γ Γ' P centre t)) →
        h.foam.facet t = wall

/-- The map is the combination of the pieces. -/
def IsSumOfPieces (L : List (LocalTerm N))
    (F : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ') : Prop :=
  ∃ W : Fin L.length → FoamBetween Γ Γ', (∀ k, (L.get k).IsRealizedBy disc (W k)) ∧
    F = ∑ k, (L.get k).coeff • StateSpace.foamMap N ℤ (W k)

variable {F : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ'}

/-- **The combination of pieces** is given by any foams that are these pieces. -/
theorem isSumOfPieces_ofFn {n : ℕ} {T : Fin n → LocalTerm N} {V : Fin n → FoamBetween Γ Γ'}
    (hV : ∀ k, (T k).IsRealizedBy disc (V k)) :
    IsSumOfPieces (List.ofFn T) F ↔ F = ∑ k, (T k).coeff • StateSpace.foamMap N ℤ (V k) := by
  have hU := strictConvex_roundDisc (4 / 3, 2) (10 / 3)
  have hUc := (isCompact_roundDisc (4 / 3, 2) (10 / 3)).isClosed
  have sum : ∀ W : Fin (List.ofFn T).length → FoamBetween Γ Γ',
      (∀ k, ((List.ofFn T).get k).IsRealizedBy disc (W k)) →
        ∑ k, ((List.ofFn T).get k).coeff • StateSpace.foamMap N ℤ (W k) =
          ∑ k, (T k).coeff • StateSpace.foamMap N ℤ (V k) := fun W hW => by
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) ((finCongr List.length_ofFn).sum_comp
      fun k => (T k).coeff • StateSpace.foamMap N ℤ (V k))
    have hk := hW k
    rw [List.get_ofFn] at hk ⊢
    rw [TangleMaps.foamMap_eq_of_isRealizedBy hU hUc hk (hV _)]
    rfl
  constructor
  · rintro ⟨W, hW, rfl⟩
    exact sum W hW
  · intro h
    have hW : ∀ k, ((List.ofFn T).get k).IsRealizedBy disc (V (Fin.cast List.length_ofFn k)) :=
      fun k => by rw [List.get_ofFn]; exact hV _
    exact ⟨_, hW, h.trans (sum _ hW).symm⟩

variable {T : SymPoly N ℤ → ℕ → ℕ → LocalTerm N} {h : IsPolygonStep Γ Γ' 1 P centre}

/-- **The plain piece** is the foam without dots. -/
theorem ArePiecesOf.isSumOfPieces_plainTerms (hT : ArePiecesOf T h z) :
    IsSumOfPieces (List.ofFn (plainTerms T)) F ↔
      F = StateSpace.foamMap N ℤ (.polygonStep h 1) := by
  rw [isSumOfPieces_ofFn (T := plainTerms T) (V := fun _ => .polygonStep h 1) fun _ =>
    hT.2.1 _ 1 0 0 (isPolygonShaped_polygonStep h 1) ?_, Fin.sum_univ_one,
    show (plainTerms T 0).coeff = 1 from hT.1 1 0 0, one_smul]
  rw [curlDots_eq]
  exact ⟨fun k => k.elim0, fun k => k.elim0, fun f => by
    rw [isUndecorated_polygonStep h f]; simp⟩

/-- The shape of a foam does not depend on its decorations. -/
theorem isPolygonShaped_congr {C : ℝ × ℝ} {n : ℕ} {W V : FoamBetween Γ Γ'}
    (h : W.toFoam = V.toFoam) (hV : IsPolygonShaped V P C n) : IsPolygonShaped W P C n := by
  obtain ⟨⟨F, δ⟩, _, _, _, _, _⟩ := W
  obtain rfl : F = V.toFoam := h
  exact ⟨hV.exists_numbering⟩

/-- **The dotted pieces** are the decorated foam. -/
theorem ArePiecesOf.isSumOfPieces_dottedTerms (hT : ArePiecesOf T h z) :
    IsSumOfPieces (List.ofFn (dottedTerms T)) F ↔ IsDecoratedMap (.polygonStep h 1) z F := by
  have key : ∀ V : ℕ → ℕ → FoamBetween Γ Γ',
      (∀ i k, (V i k).toFoam = (FoamBetween.polygonStep h 1).toFoam ∧
        HasDots (V i k) (curlDots i k z)) →
      (IsSumOfPieces (List.ofFn (dottedTerms T)) F ↔
        F = -∑ i ∈ Finset.range N, ∑ k ∈ Finset.range (N - i),
          CurlMaps.rootSym N (i + 1 + k) • StateSpace.foamMap N ℤ (V i k)) := fun V hV => by
    rw [isSumOfPieces_ofFn (T := dottedTerms T)
      (V := fun j => V (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2)
      fun j => hT.2.1 _ _ _ _
        (isPolygonShaped_congr (hV _ _).1 (isPolygonShaped_polygonStep h 1)) (hV _ _).2]
    refine iff_of_eq (congrArg _ ?_)
    simp_rw [show ∀ j, (dottedTerms T j).coeff = -CurlMaps.rootSym N _ from fun j => hT.1 _ _ _,
      neg_smul, Finset.sum_neg_distrib]
    refine congrArg _ ?_
    rw [finSigmaFinEquiv.symm.sum_comp fun p : (i : Fin N) × Fin (N - (i : ℕ)) =>
      CurlMaps.rootSym N (p.1 + 1 + p.2) • StateSpace.foamMap N ℤ (V p.1 p.2), Fintype.sum_sigma,
      ← Fin.sum_univ_eq_sum_range fun i => ∑ k ∈ Finset.range (N - i),
        CurlMaps.rootSym N (i + 1 + k) • StateSpace.foamMap N ℤ (V i k)]
    exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range
      (fun k => CurlMaps.rootSym N (i + 1 + k) • StateSpace.foamMap N ℤ (V i k)) _
  obtain ⟨wall, hwall⟩ := hT.2.2
  have dots : ∀ i k, ∃ W : FoamBetween Γ Γ',
      W.toFoam = (FoamBetween.polygonStep h 1).toFoam ∧ HasDots W (curlDots i k z) := fun i k => by
    have mem : ∀ d ∈ curlDots i k z, d = ((centre, 1 / 2), 1) ∨ d = ((strandDot, z), 1) :=
      fun d hd => by
        rw [curlDots_eq] at hd
        exact (List.mem_append.1 hd).imp List.eq_of_mem_replicate List.eq_of_mem_replicate
    have hd : ∀ j : Fin (curlDots i k z).length, ∃ f,
        (curlDots i k z)[j].1 ∈ foamSupport (FoamBetween.polygonStep h 1) ∧
          ∀ t, (curlDots i k z)[j].1 ∈ convexHull ℝ (Set.range (polygonVertex Γ Γ' P centre t)) →
            h.foam.facet t = f := fun j => by
      rcases mem _ (List.getElem_mem j.2) with hj | hj
      · rw [show (curlDots i k z)[j] = _ from hj]
        exact ⟨_, centre_dot h 1⟩
      · rw [show (curlDots i k z)[j] = _ from hj]
        exact ⟨_, hwall⟩
    choose site hsite using hd
    exact ⟨dotted (FoamBetween.polygonStep h 1) _ site, rfl, hasDots_dotted _ _ _ hsite⟩
  choose V hV using dots
  exact ⟨fun hF => ⟨V, hV, (key V hV).1 hF⟩, fun ⟨V', hV', hF⟩ => (key V' hV').2 hF⟩

end Loop

section Matrix

variable {E E' : DrawnDiagram} {m : ℕ} {P : Fin 5 → ℝ × ℝ} {pos : Bool}
  {f : GradedChainMap N E E' 0} {g : GradedChainMap N E' E 0}

/-- **The entries of a first move.**  The map `f` goes to a diagram whose last crossing is a curl,
with the corners `P` of its loop, and `g` goes back.  They have entries only between resolutions
that agree outside the disc and smooth the curl.  These differ by a circle round the loop, and the
foam with a disc in the loop and walls over the rest is a cup, and read backwards a cap.  For a
positive curl the entries are the cup and, back, the decorated cap; for a negative one the decorated
cup and, back, the cap. -/
def HasCurlEntries (P : Fin 5 → ℝ × ℝ) (m : ℕ) (pos : Bool) (f : GradedChainMap N E E' 0)
    (g : GradedChainMap N E' E 0) : Prop :=
  ∀ r s,
    (¬(SameOuter E E' m r s ∧ innerState E' m s 0 = 0) →
      f.component r s = 0 ∧ g.component s r = 0) ∧
    (SameOuter E E' m r s ∧ innerState E' m s 0 = 0 →
      ∃ h : IsPolygonStep (E.resolution r) (E'.resolution s) 1 P centre,
        if pos then
          f.component r s = StateSpace.foamMap N ℤ (.polygonStep h 1) ∧
            IsDecoratedMap (.polygonStep h.symm 1) (1 / 4) (g.component s r)
        else
          IsDecoratedMap (.polygonStep h 1) (3 / 4) (f.component r s) ∧
            g.component s r = StateSpace.foamMap N ℤ (.polygonStep h.symm 1))

/-- **The entries are made of the pieces of the loop.** -/
theorem hasCurlEntries_iff {cup cap : SymPoly N ℤ → ℕ → ℕ → LocalTerm N}
    (hP : ∀ r s, SameOuter E E' m r s → innerState E' m s 0 = 0 →
      ∃ h : IsPolygonStep (E.resolution r) (E'.resolution s) 1 P centre,
        ArePiecesOf cup h (3 / 4) ∧ ArePiecesOf cap h.symm (1 / 4)) :
    HasCurlEntries P m pos f g ↔
      IsLocalMapWith disc m (fun _ b => if b 0 = 0 then
        bif pos then List.ofFn (plainTerms cup) else List.ofFn (dottedTerms cup) else []) f ∧
      IsLocalMapWith disc m (fun a _ => if a 0 = 0 then
        bif pos then List.ofFn (dottedTerms cap) else List.ofFn (plainTerms cap) else []) g := by
  have nil : ∀ {Γ Γ' : PlaneWeb} {F : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ'},
      IsSumOfPieces [] F ↔ F = 0 :=
    ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨fun k => k.elim0, fun k => k.elim0, h⟩⟩
  have both : ∀ {A B : E.State → E'.State → Prop},
      (∀ r s, A r s ∧ B r s) ↔ (∀ r s, A r s) ∧ ∀ s r, B r s :=
    ⟨fun h => ⟨fun r s => (h r s).1, fun s r => (h r s).2⟩, fun h r s => ⟨h.1 r s, h.2 s r⟩⟩
  refine Iff.trans (forall₂_congr fun r s => ?_) both
  have symm : SameOuter E' E m s r ↔ SameOuter E E' m r s :=
    ⟨fun h d d' e hd => (h d' d e.symm (e ▸ hd)).symm,
      fun h d d' e hd => (h d' d e.symm (e ▸ hd)).symm⟩
  change _ ↔ ((¬SameOuter E E' m r s → _) ∧ (SameOuter E E' m r s → IsSumOfPieces
      (if innerState E' m s 0 = 0 then _ else _) (f.component r s))) ∧
    (¬SameOuter E' E m s r → _) ∧ (SameOuter E' E m s r → IsSumOfPieces
      (if innerState E' m s 0 = 0 then _ else _) (g.component s r))
  rw [symm]
  by_cases hr : SameOuter E E' m r s
  · by_cases hs : innerState E' m s 0 = 0
    · obtain ⟨h, hcup, hcap⟩ := hP r s hr hs
      rw [if_pos hs, if_pos hs]
      cases pos
      · rw [cond_false, cond_false, hcup.isSumOfPieces_dottedTerms, hcap.isSumOfPieces_plainTerms]
        simp [hr, hs, h]
      · rw [cond_true, cond_true, hcup.isSumOfPieces_plainTerms, hcap.isSumOfPieces_dottedTerms]
        simp [hr, hs, h]
    · rw [if_neg hs, if_neg hs, nil, nil]
      simp [hr, hs]
  · simp [hr]

end Matrix

section Curls

/-- **The pieces of one step round the loop** are those of any other step round it between webs that
are the same in the disc. -/
theorem arePiecesOf_of_step {Γ Γ' Δ Δ' : PlaneWeb} {P : Fin 5 → ℝ × ℝ} (hP : ∀ j, P j ∈ disc)
    (h₀ : IsPolygonStep Δ Δ' 1 P centre) (h : IsPolygonStep Γ Γ' 1 P centre)
    (hin : IsClearOutside disc Γ ∧ IsClearOutside disc Γ' ∧ IsClearOutside disc Δ ∧
      IsClearOutside disc Δ' ∧ innerSegments disc Δ = innerSegments disc Γ ∧
      innerSegments disc Δ' = innerSegments disc Γ' ∧ outerSegments disc Γ = outerSegments disc Γ')
    {e : Fin Γ'.numEdges} (he : (1 / 2 : ℝ) • (Γ'.tail e + Γ'.head e) = strandDot) :
    ArePiecesOf (N := N) (fun a i k => (a, localPieces disc (.polygonStep h₀ 1),
        curlDots i k (3 / 4))) h (3 / 4) ∧
      ArePiecesOf (N := N) (fun a i k => (a, localPieces disc (.polygonStep h₀.symm 1),
        curlDots i k (1 / 4))) h.symm (1 / 4) := by
  obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇⟩ := hin
  exact ⟨⟨fun _ _ _ => rfl, fun W _ _ _ hW hd => StandardCurl.isRealizedBy_of_shape hP
      (isPolygonShaped_polygonStep h₀ 1) hW rfl rfl hd q₁ q₂ q₃ q₄ q₅ q₆ q₇,
      _, he ▸ upper_dot h 1 e⟩,
    ⟨fun _ _ _ => rfl, fun W _ _ _ hW hd => StandardCurl.isRealizedBy_of_shape (fun j => hP _)
      (isPolygonShaped_polygonStep h₀.symm 1) hW rfl rfl hd q₂ q₁ q₄ q₃ q₆ q₅ q₇.symm,
      _, he ▸ lower_dot h.symm 1 e⟩⟩

variable {E E' : DrawnDiagram} {m : ℕ} {pos : Bool} {f : GradedChainMap N E E' 0}
  {g : GradedChainMap N E' E 0} (hA : AgreeOutside E E' disc m)
include hA

/-- At a curl turning left the entries are made of the pieces of that curl. -/
theorem hasCurlEntries_iff_left (hs : SameInside StandardCurl.strand E disc 0 m)
    (hs' : SameInside (StandardCurl.curl pos) E' disc 0 m) :
    HasCurlEntries StandardCurl.corners m pos f g ↔
      IsLocalMapWith disc m (StandardCurl.forth N pos) f ∧
        IsLocalMapWith disc m (StandardCurl.back N pos) g := by
  obtain ⟨S, hS⟩ := StandardCurl.exists_curlStraightening hA hs hs'
  have hm := StandardCurl.numCrossings_eq hs
  refine hasCurlEntries_iff fun r s hr h0 => ?_
  have h : S.Agrees r s 0 := ⟨fun d => (hr d _ (hS d).symm (hm ▸ d.2)).symm, by
    rw [innerState, dif_pos (show m + 0 < _ from (StandardCurl.crossingIndex hs').2)] at h0
    exact h0⟩
  have hp := StandardCurl.isPolygonStep_loop hA hs' S h
  obtain ⟨hn, -⟩ := StandardCurl.exists_crossing hs'
  obtain ⟨e, he⟩ := E'.exists_pieceAt (r := s) (x := .inr (StandardCurl.crossingIndex hs', 1)) (by
    rw [pieceThickness_ladder (fun e => hA.2.2.2.2.1 e), h.2]; decide)
  refine ⟨hp, arePiecesOf_of_step (fun k => interior_subset
    (StandardCurl.hull_corners_subset (subset_convexHull ℝ _ ⟨k, rfl⟩)).1)
    (StandardCurl.isPolygonStep_standard pos) hp
    (StandardCurl.resolutions_in_disc hA hs hs' S hS h) (e := e) ?_⟩
  show (1 / 2 : ℝ) • (E'.pieceTail (E'.pieceAt s e) + E'.pieceHead (E'.pieceAt s e)) = _
  rw [he]
  simp [pieceTail, pieceHead, hn, StandardCurl.nodePoints, ladderSource, ladderTarget,
    Witness.intPoint, strandDot]
  norm_num

/-- At a curl turning right they are made of the pieces of that one. -/
theorem hasCurlEntries_iff_right (hs : SameInside RightCurl.strand E disc 0 m)
    (hs' : SameInside (RightCurl.curl pos) E' disc 0 m) :
    HasCurlEntries RightCurl.corners m pos f g ↔
      IsLocalMapWith disc m (RightCurl.forth N pos) f ∧
        IsLocalMapWith disc m (RightCurl.back N pos) g := by
  obtain ⟨S, hS⟩ := RightCurl.exists_curlStraightening hA hs hs'
  have hm := RightCurl.numCrossings_eq hs
  refine hasCurlEntries_iff fun r s hr h0 => ?_
  have h : S.Agrees r s 0 := ⟨fun d => (hr d _ (hS d).symm (hm ▸ d.2)).symm, by
    rw [innerState, dif_pos (show m + 0 < _ from (RightCurl.crossingIndex hs').2)] at h0
    exact h0⟩
  have hp := RightCurl.isPolygonStep_loop hA hs' S h
  obtain ⟨hn, -⟩ := RightCurl.exists_crossing hs'
  obtain ⟨e, he⟩ := E'.exists_pieceAt (r := s) (x := .inr (RightCurl.crossingIndex hs', 7)) (by
    rw [pieceThickness_ladder (fun e => hA.2.2.2.2.1 e), h.2]; decide)
  refine ⟨hp, arePiecesOf_of_step (fun k => interior_subset
    (RightCurl.hull_corners_subset (subset_convexHull ℝ _ ⟨k, rfl⟩)).1)
    (RightCurl.isPolygonStep_standard pos) hp
    (RightCurl.resolutions_in_disc hA hs hs' S hS h) (e := e) ?_⟩
  show (1 / 2 : ℝ) • (E'.pieceTail (E'.pieceAt s e) + E'.pieceHead (E'.pieceAt s e)) = _
  rw [he]
  simp [pieceTail, pieceHead, hn, RightCurl.nodePoints, ladderSource, ladderTarget,
    Witness.intPoint, strandDot]
  norm_num

omit hA

/-- The standard strand in the disc, in the direction in which its curl turns left or right. -/
noncomputable abbrev firstStrand (left : Bool) : DrawnDiagram :=
  bif left then StandardCurl.strand else RightCurl.strand

/-- The standard curl in the disc, turning left or right and positive or negative. -/
noncomputable abbrev firstCurl (left pos : Bool) : DrawnDiagram :=
  bif left then StandardCurl.curl pos else RightCurl.curl pos

/-- The corners of its loop. -/
noncomputable abbrev firstLoop (left : Bool) : Fin 5 → ℝ × ℝ :=
  bif left then StandardCurl.corners else RightCurl.corners

/-- **The source's matrices of a first move.**  Outside the disc the diagrams agree, and inside the
first is a strand and the second a curl, turning left or right.  If the curl is positive then the
map `f` to it is the cup and `g`, back, the decorated cap; if it is negative then `f` is the
decorated cup and `g` the cap.  There are no other entries. -/
def HasFirstMatrix (f : GradedChainMap N E E' 0) (g : GradedChainMap N E' E 0) : Prop :=
  ∃ (m : ℕ) (left pos : Bool), AgreeOutside E E' disc m ∧ SameInside (firstStrand left) E disc 0 m ∧
    SameInside (firstCurl left pos) E' disc 0 m ∧ HasCurlEntries (firstLoop left) m pos f g

/-- The strand and the curl agree outside the disc. -/
theorem agreeOutside_firstCurl (left pos : Bool) :
    AgreeOutside (firstStrand left) (firstCurl left pos) disc 0 := by
  cases left
  exacts [RightCurl.agreeOutside pos, StandardCurl.agreeOutside pos]

/-- **The pieces of the source's matrices** are entries of a first move and give equivalences. -/
theorem exists_firstPieces (N : ℕ) [NeZero N] (left pos : Bool) :
    ∃ tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N),
      IsTangleEquivalence (firstStrand left) (firstCurl left pos) disc 0 tf tg ∧
      IsMoveMatrix (firstStrand left) (firstCurl left pos) disc 0 tf tg ∧
      ∀ {E E' : DrawnDiagram} {m : ℕ} (f : GradedChainMap N E E' 0) (g : GradedChainMap N E' E 0),
        AgreeOutside E E' disc m → SameInside (firstStrand left) E disc 0 m →
          SameInside (firstCurl left pos) E' disc 0 m →
            (HasCurlEntries (firstLoop left) m pos f g ↔
              IsLocalMapWith disc m tf f ∧ IsLocalMapWith disc m tg g) := by
  have hN : N = 1 ∨ 2 ≤ N := by have := NeZero.pos N; omega
  cases left
  · refine ⟨RightCurl.forth N pos, RightCurl.back N pos,
      fun E E' m hA hs hs' => ?_, .inl ⟨⟨RightCurl.isMoveShape_strand,
        RightCurl.isMoveShape_curl pos⟩,
        StandardCurl.hasFirstEntries_of_loopPieces pos (RightCurl.isPositive_curl pos)
          (fun _ _ _ => rfl) (fun _ _ _ => rfl) (RightCurl.support_cupTerm pos)
          (RightCurl.support_capTerm pos) rfl rfl fun _ h => ⟨if_neg h, if_neg h⟩⟩,
      fun f g hA hs hs' => hasCurlEntries_iff_right hA hs hs'⟩
    rcases hN with rfl | hN
    exacts [RightCurl.exists_isHomotopyInverse_one hA hs hs',
      RightCurl.exists_isHomotopyInverse hA hs hs' hN]
  · refine ⟨StandardCurl.forth N pos, StandardCurl.back N pos, fun E E' m hA hs hs' => ?_,
      .inl ⟨StandardCurl.isFirstMove pos, StandardCurl.hasFirstEntries N pos⟩,
      fun f g hA hs hs' => hasCurlEntries_iff_left hA hs hs'⟩
    rcases hN with rfl | hN
    exacts [StandardCurl.exists_isHomotopyInverse_one hA hs hs',
      StandardCurl.exists_isHomotopyInverse hA hs hs' hN]

/-- **There are maps with the source's matrices**, whatever lies outside. -/
theorem exists_hasFirstMatrix (N : ℕ) [NeZero N] {left : Bool} (hA : AgreeOutside E E' disc m)
    (hs : SameInside (firstStrand left) E disc 0 m)
    (hs' : SameInside (firstCurl left pos) E' disc 0 m) :
    ∃ (f : GradedChainMap N E E' 0) (g : GradedChainMap N E' E 0), HasFirstMatrix f g := by
  obtain ⟨_, _, ht, -, key⟩ := exists_firstPieces N left pos
  obtain ⟨f, g, hf, hg, -⟩ := ht E E' m hA hs hs'
  exact ⟨f, g, m, left, pos, hA, hs, hs', (key f g hA hs hs').2 ⟨hf, hg⟩⟩

variable [NeZero N]

/-- **The source's matrices of a first move are maps of the move**, whatever lies outside: the cup
to a positive curl and the decorated cap back, the decorated cup to a negative one and the cap
back. -/
theorem HasFirstMatrix.isReidemeisterMap (h : HasFirstMatrix f g) :
    IsReidemeisterMap disc f ∧ IsReidemeisterMap disc g := by
  obtain ⟨m, left, pos, hA, hs, hs', h⟩ := h
  obtain ⟨_, _, ht, hm, key⟩ := exists_firstPieces N left pos
  obtain ⟨hf, hg⟩ := (key f g hA hs hs').1 h
  have hS := agreeOutside_firstCurl left pos
  exact ⟨isReidemeisterMap_of_isMoveMatrix hs hs' hS ht hm hA hf,
    isReidemeisterMap_of_isMoveMatrix hs' hs hS.symm ht.symm hm.symm hA.symm hg⟩

/-- **They are inverse up to homotopy.** -/
theorem HasFirstMatrix.isHomotopyInverse (h : HasFirstMatrix f g) : f.IsHomotopyInverse g := by
  obtain ⟨m, left, pos, hA, hs, hs', h⟩ := h
  obtain ⟨_, _, ht, -, key⟩ := exists_firstPieces N left pos
  obtain ⟨F, G, hF, hG, hFG⟩ := ht E E' m hA hs hs'
  obtain ⟨hf, hg⟩ := (key f g hA hs hs').1 h
  rwa [eq_of_isLocalMapWith hA.1 hA.2.1.isClosed hf hF,
    eq_of_isLocalMapWith hA.1 hA.2.1.isClosed hg hG]

end Curls

end FoamCat
