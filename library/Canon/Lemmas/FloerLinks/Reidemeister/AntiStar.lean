/-
Steps round star-shaped cycles in the disc of a standard antiparallel bigon as pieces of foam.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.AntiWebs
import Canon.Lemmas.FloerLinks.Reidemeister.StackedPieces
import Canon.Lemmas.FloerLinks.Reidemeister.StarPolygon
import Canon.Lemmas.FloerLinks.Reidemeister.StarStep

/-!
# Star steps in the disc of a bigon

A step round a cycle with integer corners that is seen whole from the middle `(12, 16)` of the
disc, clear of the segments of the two webs there, is a fan about the middle, walls outside the
disc and dots at the middle.  This is decided from a finite list of segments.

* `FloerLinks.StandardAntiBigon.IsStarred`: the criterion.
* `FloerLinks.StandardAntiBigon.exists_starredFoam`: the foam of such a step.
* `FloerLinks.StandardAntiBigon.isPieceSum_starTerm`: one piece gives its map wherever the
  segments inside are the same.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram LinkPoly.FoamEvaluation

namespace FloerLinks

open FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

namespace StandardAntiBigon

open FoamCat.StandardBigon (disc convex_disc intPoint_mem_interior)

/-- The middle of the disc. -/
def centre : ℤ × ℤ := (12, 16)

/-- The middle is interior. -/
theorem centre_mem_interior : intPoint centre ∈ interior disc :=
  intPoint_mem_interior (by norm_num [centre])

/-- A side of a polygon, which is on its left. -/
def polygonSide (left : Bool) {n : ℕ} [NeZero n] (P : Fin n → ℤ × ℤ) (k : Fin n) :
    (ℕ × ℕ) × ℕ × ℕ :=
  bif left then (quarters (P k), quarters (P (k + 1))) else (quarters (P (k + 1)), quarters (P k))

/-- The cycle is seen whole from the middle, inside the disc and clear of the segments. -/
def IsStarred (left : Bool) {n : ℕ} [NeZero n] (P : Fin n → ℤ × ℤ)
    (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) : Prop :=
  isFan (quarters centre) (List.ofFn (polygonSide left P)) = true ∧
  (∀ k, ((P k).1 - 12) ^ 2 + ((P k).2 - 16) ^ 2 < 400 ∧ (-16, -16) ≤ P k) ∧
  ∀ s ∈ S, (centre ≠ s.1 ∧ centre ≠ s.2) ∧ ((-16, -16) ≤ s.1 ∧ (-16, -16) ≤ s.2) ∧
    (List.ofFn (polygonSide left P)).all
      (isClear (quarters centre) (quarters s.1, quarters s.2)) = true

instance (left : Bool) {n : ℕ} [NeZero n] (P : Fin n → ℤ × ℤ)
    (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) : Decidable (IsStarred left P S) := by
  unfold IsStarred; infer_instance

/-- The segments of a web in the disc run between ends of the list. -/
def HasEnds (Γ : PlaneWeb) (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) : Prop :=
  ∀ s ∈ innerSegments disc Γ, ∃ z ∈ S, s.1 = intPoint z.1 ∧ s.2.1 = intPoint z.2

variable {Γ Γ' : PlaneWeb} {n n' d : ℕ} [NeZero n] [NeZero n'] {P : Fin n → ℝ × ℝ}
  {Q : Fin n' → ℤ × ℤ} {left : Bool} {S : Finset ((ℤ × ℤ) × (ℤ × ℤ))}

open Classical in
/-- **The foam of a starred step**: the fan about the middle, with dots there. -/
theorem exists_starredFoam (hq : IsStarred left Q S) (e : n = n')
    (hP : ∀ j, P j = intPoint (Q (Fin.cast e j))) (h : IsCycleStep Γ Γ' d P left)
    (ex : HasExits Γ Γ' P) (hΓ : IsClearOutside disc Γ) (hΓ' : IsClearOutside disc Γ')
    (hS : HasEnds Γ S) (hS' : HasEnds Γ' S) (D : MvPolynomial.symmetricSubalgebra (Fin d) ℤ)
    (dots : List (((ℝ × ℝ) × ℝ) × ℕ))
    (hdots : ∀ k : Fin dots.length, dots[k].1 = (intPoint centre, 1 / 2))
    (hD : D.1 = ∏ k : Fin dots.length, MvPolynomial.esymm (Fin d) ℤ dots[k].2) :
    ∃ W : FoamBetween Γ Γ', IsPolygonShaped W (fun j => intPoint (Q j)) (intPoint centre) d ∧
      HasDots W dots ∧
      ∀ N, SlabFoam.colourMatrix N W.toSlab = SlabFoam.colourMatrix N (h.slab D) := by
  subst e
  obtain rfl : P = fun j => intPoint (Q j) := funext hP
  obtain ⟨hfan, hint, hseg⟩ := hq
  have hQ : ∀ j, intPoint (Q j) = quarterPoint (quarters (Q j)) := fun j =>
    intPoint_eq_quarterPoint (hint j).2
  have hC : intPoint centre = quarterPoint (quarters centre) :=
    intPoint_eq_quarterPoint (by decide)
  have hT : ∀ j, polygonSide left Q j ∈ List.ofFn (polygonSide left Q) := fun j =>
    List.mem_ofFn.2 ⟨j, rfl⟩
  have hrange : ∀ j, Set.range ![intPoint (Q j), intPoint (Q (j + 1)), intPoint centre] =
      triangle (quarters centre) (polygonSide left Q j) := fun j => by
    ext x
    cases left <;> simp [hQ, hC, triangle, polygonSide] <;> tauto
  have hin : ∀ k, GlFoam.IsInner (fun j => intPoint (Q j)) left (intPoint centre) k := fun k => by
    have hk := isLeft_iff.1 (isLeft_of_isFan hfan _ (hT k))
    cases left <;>
      simp only [polygonSide, cond_true, cond_false, ← hQ, ← hC, det2, Prod.fst_sub,
        Prod.snd_sub] at hk <;>
      simp only [GlFoam.IsInner, innerSign, det2, Prod.fst_sub, Prod.snd_sub, if_true,
        Bool.false_eq_true, if_false] <;> linarith
  have hmem : ∀ x, (∃ z ∈ S, unionTail Γ Γ' x = intPoint z.1 ∧ unionHead Γ Γ' x = intPoint z.2) ∨
      segment ℝ (unionTail Γ Γ' x) (unionHead Γ Γ' x) ∩ interior disc = ∅ := by
    rintro (i | i)
    · exact (hΓ i).imp (fun q => hS _ ⟨i, q.1, q.2, rfl⟩) And.left
    · exact (hΓ' i).imp (fun q => hS' _ ⟨i, q.1, q.2, rfl⟩) And.left
  have hflow : IsFlowStep Γ Γ' d (fun j => intPoint (Q j)) (intPoint centre) := by
    refine h.toFlowStep (fun k h0 => ?_) fun x => ?_
    · have := hin k
      rw [GlFoam.IsInner, h0, mul_zero] at this
      exact lt_irrefl 0 this
    · rcases hmem x with ⟨z, hz, ht, hh⟩ | hout
      · rw [ht, hh]
        exact ⟨intPoint_injective.ne (hseg z hz).1.1, intPoint_injective.ne (hseg z hz).1.2⟩
      · constructor <;> intro e <;>
          refine Set.eq_empty_iff_forall_notMem.1 hout _ ⟨?_, centre_mem_interior⟩ <;>
          rw [e] <;> first | exact left_mem_segment ℝ _ _ | exact right_mem_segment ℝ _ _
  refine StarStep.exists_dottedStarFoam h hflow hin (fun i j => ?_) (fun x j => ?_) ex D dots hdots
    hD
  · rw [hrange, hrange]
    exact hull_inter_of_isFan hfan _ (hT i) _ (hT j)
  · rw [hrange]
    rcases hmem x with ⟨z, hz, ht, hh⟩ | hout
    · obtain ⟨-, hle, hz'⟩ := hseg z hz
      rw [ht, hh, intPoint_eq_quarterPoint hle.1, intPoint_eq_quarterPoint hle.2]
      exact hull_inter_of_isClear (y := (quarters z.1, quarters z.2))
        (isLeft_of_isFan hfan _ (hT j)) (List.all_eq_true.1 hz' _ (hT j))
    · rintro w ⟨hw, hws⟩
      refine absurd ?_ (fun hi => Set.eq_empty_iff_forall_notMem.1 hout w ⟨hws, hi⟩)
      refine convexHull_min ?_ convex_disc.interior hw
      rw [← hrange]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      exacts [intPoint_mem_interior (hint j).1, intPoint_mem_interior (hint (j + 1)).1,
        centre_mem_interior]

variable {N : ℕ}

/-- The piece of a foam with given dots, with coefficient one. -/
noncomputable def starTerm (N : ℕ) {Δ Δ' : PlaneWeb} (W₀ : FoamBetween Δ Δ')
    (dots : List (((ℝ × ℝ) × ℝ) × ℕ)) : LocalTerm N :=
  (1, localPieces disc W₀, dots)

open Classical in
/-- **The map of a starred step is one piece**, that of any foam shaped the same way between webs
with the same segments inside. -/
theorem isPieceSum_starTerm (hq : IsStarred left Q S) (e : n = n')
    (hP : ∀ j, P j = intPoint (Q (Fin.cast e j))) (h : IsCycleStep Γ Γ' d P left)
    (ex : HasExits Γ Γ' P) (hΓ : IsClearOutside disc Γ) (hΓ' : IsClearOutside disc Γ')
    (hS : HasEnds Γ S) (hS' : HasEnds Γ' S) (D : MvPolynomial.symmetricSubalgebra (Fin d) ℤ)
    (dots : List (((ℝ × ℝ) × ℝ) × ℕ))
    (hdots : ∀ k : Fin dots.length, dots[k].1 = (intPoint centre, 1 / 2))
    (hD : D.1 = ∏ k : Fin dots.length, MvPolynomial.esymm (Fin d) ℤ dots[k].2)
    {Δ Δ' : PlaneWeb} {W₀ : FoamBetween Δ Δ'}
    (hW₀ : IsPolygonShaped W₀ (fun j => intPoint (Q j)) (intPoint centre) d)
    (hΔ : IsClearOutside disc Δ) (hΔ' : IsClearOutside disc Δ')
    (hbot : innerSegments disc Δ = innerSegments disc Γ)
    (htop : innerSegments disc Δ' = innerSegments disc Γ')
    (hsame : outerSegments disc Γ = outerSegments disc Γ')
    (hN : IsDualWeb N Γ) (hN' : IsDualWeb N Γ') :
    IsPieceSum disc [starTerm N W₀ dots] ((h.slab D).map hN hN') := by
  obtain ⟨W, hW, hd, hM⟩ := exists_starredFoam hq e hP h ex hΓ hΓ' hS hS' D dots hdots hD
  have hmap : StateSpace.foamMap N ℤ W = (h.slab D).map hN hN' := by
    rw [← SlabFoam.map_toSlab hN hN']
    exact SlabFoam.map_congr _ _ fun γ γ' _ _ => by rw [hM]
  have hmem : ∀ d ∈ dots, d.1 = (intPoint centre, (1 / 2 : ℝ)) := fun d hd => by
    obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hd
    exact hdots k
  have hwall := hW.isWallsOutside convex_disc
    (fun j => interior_subset (intPoint_mem_interior (hq.2.1 j).1))
    (interior_subset centre_mem_interior) hΓ hΓ' hsame
  have hreal : (starTerm N W₀ dots).IsRealizedBy disc W := by
    refine ⟨hW₀.localPieces_congr hW convex_disc hΔ hΔ' hΓ hΓ' hbot htop,
      fun t ht => (hwall.subset_walls t ht).trans (Set.prod_mono ?_ subset_rfl), hwall.walls_subset,
      fun d hd' => by rw [hmem d hd']; exact centre_mem_interior, hd⟩
    refine Set.sdiff_subset_sdiff_left (Set.iUnion₂_subset ?_)
    rintro _ ⟨i, -, rfl⟩
    exact fun x hx => Set.mem_iUnion.2 ⟨i, hx⟩
  have key := IsPieceSum.single (fun d hd => by rw [hmem d hd]; norm_num) hreal
  rw [show (starTerm N W₀ dots).coeff = 1 from rfl, one_smul, hmap] at key
  exact key

end StandardAntiBigon

end FloerLinks
