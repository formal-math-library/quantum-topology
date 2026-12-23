/-
Tubes of different lengths between the ends of a half.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TubeJoint

/-!
# Tubes of different lengths

The ends of a half are joined by tubes, along necks of different lengths.  The two spaces are the
same up to the frame, and the middle of the long tube is mapped linearly to that of the short one.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_number_tube`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {N Q E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace Q] [ChartedSpace H' Q] [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) Q]
  {f : Fin 3 → (y : Q) → TangentSpace J y} {A : Q → Matrix (Fin 4) (Fin 4) ℝ} {c : Q → ℍ[ℝ]}
  {e : Fin 3 → (y : N) → TangentSpace J y} {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]}
  {O : TwistedHalf e B b} {R R' : TwistedHalf (fun i y => -e i y) (fun y => -B y) b}
  {φ : ℤˣ → Q → N} {τ : R.toPiece → ℝ} {j : OpenPartialHomeomorph (ℝ × Q) R.toPiece}
  {τ' : R'.toPiece → ℝ} {j' : OpenPartialHomeomorph (ℝ × Q) R'.toPiece} {X X' : TwistedSpace}
  {i : OpenPartialHomeomorph O.toPiece X} {k : OpenPartialHomeomorph R.toPiece X}
  {i' : OpenPartialHomeomorph O.toPiece X'} {k' : OpenPartialHomeomorph R'.toPiece X'} {T T' : ℝ}

/-- A point of the half which is a point of the tube lies on the neck. -/
private theorem IsUnion.exists_tube_eq (h : O.IsUnion R X i k T) (hR : R.IsTube f A c φ τ j)
    {x : O.toPiece} {t : ℝ} {y : Q} (hx : O.neckTime x < 2 * T) (ht : |t| < 2 * T + 2)
    (hxt : i x = k (j (t, y))) :
    ∃ u s, 0 < u ∧ t = -((s : ℤˣ) : ℤ) * (2 * T + 2 - u) ∧ x = O.neck (u, φ s y) := by
  have hT := h.one_le
  have hz : R.neckTime (j (t, y)) < 2 * T := by
    rwa [hR.neckTime_coord, lineEndTime_lt_iff (by linarith)]
  obtain ⟨u, hu, y', rfl, h1⟩ := h.exists_neck_eq hx hz hxt
  obtain ⟨s, y', rfl⟩ := hR.exists_end_eq y'
  rw [hR.neck_eq _ _ _ (by linarith [hu.2])] at h1
  have h2 := congrArg j.symm h1
  rw [hR.symm_coord, hR.symm_coord, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨u, s, hu.1, by ring, rfl⟩

/-- **The length of a tube is changed**, and its middle is mapped linearly. -/
theorem IsUnion.exists_number_tube [Nonempty N] (h : O.IsUnion R X i k T)
    (h' : O.IsUnion R' X' i' k' T') (hX' : X'.IsConnected) (hR : R.IsTube f A c φ τ j)
    (hR' : R'.IsTube f A c φ τ' j') (hT : T' ≤ T) :
    ∃ (F : X.toPiece → X'.toPiece) (ε : ℤˣ), Piece.IsPart F ∧ Surjective F ∧
      (∀ x, O.neckTime x < 1 → F (i x) = i' x) ∧
      (∀ t y, |t| ≤ 2 * (T - T') →
        F (k (j (t, y))) = k' (j' (2 / (2 * (T - T') + 1) * t, y))) ∧
      ∀ a a', IsSeparated a → List.Forall₂ (Place.IsImage F) a a' →
        number X' a' = ε * number X a := by
  have hT' := h'.one_le
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  obtain ⟨σ', hσ'⟩ := h'.exists_isLongNeck
  obtain ⟨g, hg⟩ := exists_isChainMap (n := 2 * (T - T')) (T := T') (by linarith) hT'
  -- the tube
  obtain ⟨C, hC, hCj⟩ : ∃ C : R.toPiece → R'.toPiece, Piece.IsPart C ∧
      ∀ t y, C (j (t, y)) = j' (g t, y) :=
    ⟨_, (hR'.isProductPart.isPart_time hR.isProductPart isOpen_univ g.contDiff hg.deriv_pos
      fun _ => mem_univ _).1, fun t y => by rw [hR.symm_coord]⟩
  have hgt {t : ℝ} (ht : |t| < 2 * T + 3 / 2) : |g t| < 2 * T' + 2 :=
    (hg.abs_le (r := 2 * T' + 3 / 2) (by linarith) (by linarith)).trans_lt (by linarith)
  have hb (t y) : R.neckTime (j (t, y)) < 2 * T - 1 / 2 ↔ |t| < 2 * T + 3 / 2 := by
    rw [hR.neckTime_coord, lineEndTime_lt_iff (by linarith)]
    constructor <;> intro <;> linarith
  have hψ : Piece.IsPartOn (Y := X'.toPiece) (k' ∘ C) {x | R.neckTime x < 2 * T - 1 / 2} :=
    (IsLongNeck.isPartOn (L := R'.toPiece) (R := O.toPiece) (X := X'.toPiece) hσ'.symm le_rfl).comp
      ((Piece.isPartOn_univ.2 hC).mono
        (isOpen_lt R.isNeckTimeFunction.contMDiff.continuous continuous_const)
        (fun g x hx => (R.isNeckTimeFunction.smul g x).trans_lt hx) (subset_univ _)) fun x hx => by
      obtain ⟨t, y, rfl⟩ := hR.coord_surjective x
      rw [hCj, mem_ofPred, hR'.neckTime_coord, lineEndTime_lt_iff (by linarith)]
      linarith [hgt ((hb t y).1 hx)]
  have hgs {u : ℝ} (s : ℤˣ) (hu : u < 1) :
      g (-((s : ℤ) : ℝ) * (2 * T + 2 - u)) = -((s : ℤ) : ℝ) * (2 * T' + 2 - u) := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [hg.eq_add _ (by push_cast; linarith)]
      push_cast
      ring
    · rw [hg.eq_sub _ (by push_cast; linarith)]
      push_cast
      ring
  have hp : Piece.IsPartOn (Y := X'.toPiece) i' {x | O.neckTime x < 2 * T - (2 * T - 1)} :=
    (IsLongNeck.isPartOn (L := O.toPiece) (R := R'.toPiece) (X := X'.toPiece) hσ' le_rfl).mono
      (isOpen_lt O.isNeckTimeFunction.contMDiff.continuous continuous_const)
      (fun g x hx => (O.isNeckTimeFunction.smul g x).trans_lt hx)
      fun x (hx : O.neckTime x < _) => show O.neckTime x < _ by linarith
  -- the half and the tube have the same common points in both spaces
  have hij {x t y} (hx : O.neckTime x < 1) (ht : |t| < 2 * T + 3 / 2) :
      i x = k (j (t, y)) ↔ i' x = k' (j' (g t, y)) := by
    constructor <;> intro h1
    · obtain ⟨u, s, hu, rfl, rfl⟩ := h.exists_tube_eq hR (by linarith) (by linarith) h1
      rw [show O.neckTime _ = u from O.isProductEnd.height (u, _) hu] at hx
      rw [hgs s hx, h'.apply_neck_eq hR' hu (by linarith)]
    · obtain ⟨u, s, hu, h2, rfl⟩ := h'.exists_tube_eq hR' (by linarith) (hgt ht) h1
      rw [show O.neckTime _ = u from O.isProductEnd.height (u, _) hu] at hx
      rw [← hgs s hx] at h2
      rw [g.injective h2, h.apply_neck_eq hR hu (by linarith)]
  obtain ⟨F, hF, hFi, hFk⟩ := h.exists_isPart_glue (by linarith) (by linarith) (by linarith) hp hψ
    fun x z hx hz => by
      obtain ⟨t, y, rfl⟩ := hR.coord_surjective z
      exact (hij (by linarith) ((hb t y).1 hz)).trans (by rw [← hCj]; rfl)
  have hFi' (x) (hx : O.neckTime x < 1) : F (i x) = i' x := hFi x (by linarith)
  have hFj {t : ℝ} (y) (ht : |t| < 2 * T + 3 / 2) : F (k (j (t, y))) = k' (j' (g t, y)) :=
    (hFk _ ((hb t y).2 ht)).trans (congrArg k' (hCj t y))
  have hFs : Surjective F := fun z => by
    rcases h'.exists_eq_or_coord hR' (r := 3 / 4) (by norm_num) (by linarith) z with
      ⟨x, hx, rfl⟩ | ⟨t, y, ht, rfl⟩
    · exact ⟨_, hFi' x (by linarith)⟩
    · obtain ⟨u, hu, rfl⟩ := hg.exists_eq (r := 2 * T' + 5 / 4) (s := t) (by linarith) (by linarith)
      exact ⟨_, hFj y (by linarith)⟩
  obtain ⟨ε, hε⟩ := h.exists_number_of_card_eq_zero hR.card_eq
    ((hF.isConnected_iff hFs).2 hX') hF hFs one_pos fun x hx m => by
    have h3 := Piece.hasFrameMatrixAt_of_identification (L := O.toPiece) (X := X.toPiece)
      hσ.left.identification (hσ.left.mem_source_iff.2 (by linarith : O.neckTime x < 2 * T))
    have h4 := Piece.hasFrameMatrixAt_of_identification (L := O.toPiece) (X := X'.toPiece)
      hσ'.left.identification (hσ'.left.mem_source_iff.2 (by linarith : O.neckTime x < 2 * T'))
    refine ((h3.of_eventuallyEq h4 ?_).mfderiv_eq m).trans (by simp [Matrix.one_apply]; rfl)
    filter_upwards [(isOpen_lt O.isNeckTimeFunction.contMDiff.continuous
      continuous_const).mem_nhds hx] with x hx using hFi' x hx
  exact ⟨F, ε, hF, hFs, hFi', fun t y ht => by rw [hFj y (by linarith), hg.eq_mul t ht], hε⟩

end FurtherProofs.PropertyP.TwistedHalf
