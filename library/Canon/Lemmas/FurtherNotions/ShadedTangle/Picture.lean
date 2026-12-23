/-
Planar isotopy of pictures and diffeomorphisms of shaded planar tangles.
-/
import Canon.Lemmas.Checks.ShadedTangle.Mirror
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.AllTangles
import Canon.Lemmas.FurtherNotions.ShadedTangle.Basic

/-!
# Planar isotopy and diffeomorphisms of shaded planar tangles

The planar isotopy of pictures in standard form is defined by moves. Every picture stands for a
shaded planar tangle, every shaded planar tangle is the tangle of a picture, and two pictures are
isotopic exactly when a diffeomorphism carries the tangle of the one onto the tangle of the other.

## Main definitions

* `FurtherNotions.ShadedTangle.IsCarriedBy`: a diffeomorphism carries one tangle onto another one.
* `FurtherNotions.ShadedTangle.IsCutOut`, `FurtherNotions.ShadedTangle.IsTangleOf`: the tangle of a drawing
  and of a picture.

## Main results

* `FurtherNotions.ShadedTangle.exists_isTangleOf`: every picture has a tangle.
* `FurtherNotions.ShadedTangle.IsTangleOf.colour_zero`, `FurtherNotions.ShadedTangle.IsTangleOf.colour_eq`:
  its discs have the colours of the picture.
* `FurtherNotions.ShadedTangle.IsTangleOf.isotopic_iff`: isotopy of pictures and diffeomorphism of their
  tangles.
* `FurtherNotions.ShadedTangle.IsCutOut.exists_isCarriedBy`: for tangles of drawings the diffeomorphism
  may be chosen to fix the boundary of the outer disc.
* `FurtherNotions.ShadedTangle.exists_picture`, `FurtherNotions.ShadedTangle.exists_picture_forall_iff`:
  every tangle is the tangle of exactly one picture up to isotopy.
-/

open Set Metric Filter Topology ShadedPlanar FurtherNotions.PlanarIsotopy
open PlanarAlgebra hiding Colour

noncomputable section

namespace FurtherNotions.ShadedTangle

/-! ### The tangle of a drawing

A drawing of a picture consists of strings and of points for the discs. Round discs about these
points are cut out of it; the distinguished intervals are those with the lowest points. -/

section CutOut

variable {ι : Type} {X : ι → Colour} {Y : Colour} {n : ℕ} {T T' : Picture X Y} {e : ι ≃ Fin n}
  {v v' : ι → ℂ} {ρ ρ' : ι → ℝ} {S S' : Set ℂ} {D : PlanarDiagram} {B : Set ℂ}
  {R R' : ShadedTangle} {z : ℂ}

/-- The orientation-preserving diffeomorphism `φ` of the plane carries the shaded planar tangle `R`
onto the shaded planar tangle `R'`. Two tangles are diffeomorphic when there is such a `φ`. -/
def IsCarriedBy (R R' : ShadedTangle) (φ : ℂ ≃ₜ ℂ) : Prop :=
  IsOrientedDiffeo φ ∧ R.diagram.n = R'.diagram.n ∧
    (∀ (i : Fin (R.diagram.n + 1)) (j : Fin (R'.diagram.n + 1)), (i : ℕ) = (j : ℕ) →
      φ '' R.diagram.disc i = R'.diagram.disc j ∧
        φ '' ↑(R.diagram.marks i) = ↑(R'.diagram.marks j) ∧ φ '' R.interval i = R'.interval j) ∧
    φ '' R.diagram.curves.support = R'.diagram.curves.support ∧ φ '' R.shaded = R'.shaded

/-- The shaded planar tangle `R` is cut out of the drawing `S` of the picture `T`, the disc `i`
being the disc number `e i`. The distinguished interval of every disc is the one with its lowest
point. -/
structure IsCutOut (T : Picture X Y) (e : ι ≃ Fin n) (v : ι → ℂ) (ρ : ι → ℝ) (S : Set ℂ)
    (R : ShadedTangle) : Prop extends IsDiagramCutOut T e v ρ S R.diagram R.shaded where
  outer_interval : -Complex.I ∈ R.interval 0
  interval : ∀ (i : ι) (j : Fin (R.diagram.n + 1)), (j : ℕ) = e i + 1 →
    v i - ρ i * Complex.I ∈ R.interval j

/-- The distinguished interval of a disc is the interval of any of its points. -/
theorem interval_eq {j : Fin (R.diagram.n + 1)} (hz : z ∈ R.interval j) :
    z ∈ R.diagram.chart j '' sphere 0 1 \ ↑(R.diagram.marks j) ∧ R.interval j =
      connectedComponentIn (R.diagram.chart j '' sphere 0 1 \ ↑(R.diagram.marks j)) z := by
  obtain ⟨w, -, hw⟩ := R.interval_spec j
  rw [hw] at hz ⊢
  exact ⟨connectedComponentIn_subset _ _ hz, connectedComponentIn_eq hz⟩

/-- A homeomorphism that carries strings onto strings, a disc onto a disc and a point of its
distinguished interval into the distinguished interval carries all data of the disc onto the other
ones. -/
theorem image_disc_data {φ : ℂ ≃ₜ ℂ} {j : Fin (R.diagram.n + 1)}
    {j' : Fin (R'.diagram.n + 1)} (hs : φ '' R.diagram.curves.support = R'.diagram.curves.support)
    (hd : φ '' R.diagram.disc j = R'.diagram.disc j') (hz : z ∈ R.interval j)
    (hz' : φ z ∈ R'.interval j') : φ '' R.diagram.disc j = R'.diagram.disc j' ∧
      φ '' ↑(R.diagram.marks j) = ↑(R'.diagram.marks j') ∧ φ '' R.interval j = R'.interval j' := by
  obtain ⟨h1, hm⟩ := image_circle hs hd
  refine ⟨hd, hm, ?_⟩
  rw [(interval_eq hz).2, (interval_eq hz').2, φ.image_connectedComponentIn (interval_eq hz).1,
    image_sdiff φ.injective, h1, hm]

/-- A disc of a tangle that is cut out of a drawing is the unit disc or a disc about a vertex. -/
theorem eq_zero_or_eq_succ (h : IsDiagramCutOut T e v ρ S D B) (j : Fin (D.n + 1)) :
    j = 0 ∨ ∃ i, (j : ℕ) = e i + 1 := by
  refine or_iff_not_imp_left.2 fun hj => ?_
  have h1 : (j : ℕ) ≠ 0 := fun h1 => hj (Fin.ext h1)
  have h2 : (j : ℕ) < n + 1 := j.2.trans_eq (congrArg (· + 1) h.card_eq)
  refine ⟨e.symm ⟨j - 1, by omega⟩, ?_⟩
  rw [e.apply_symm_apply]
  simp only
  omega

/-- The circles of a tangle that is cut out of a drawing, without their marked points. -/
theorem circle_subset (h : IsDiagramCutOut T e v ρ S D B) (j : Fin (D.n + 1)) :
    D.chart j '' sphere 0 1 \ ↑(D.marks j) ⊆ closure (punctured v ρ) \ S := by
  have : Finite ι := .of_equiv _ e.symm
  rcases eq_zero_or_eq_succ h j with rfl | ⟨i, hi⟩
  · rw [IsSameDisc.image_sphere one_pos (disc_zero D), h.outer_marks_eq, sdiff_inter_self_eq_sdiff]
    exact sdiff_subset_sdiff_left h.sphere_zero_subset_closure
  · rw [IsSameDisc.image_sphere (h.pos i) (h.disc_eq i j hi), h.marks_eq hi,
      sdiff_inter_self_eq_sdiff]
    exact sdiff_subset_sdiff_left (h.sphere_subset_closure i)

namespace IsCutOut

variable (h : IsCutOut T e v ρ S R)
include h

/-- The distinguished interval of a disc lies next to a shaded region when the picture is shaded
there. -/
theorem colour_fst_eq_true_iff {j : Fin (R.diagram.n + 1)} (hz : z ∈ R.interval j) :
    (R.colour j).1 = true ↔ IsShadedAt Y.1 S z := by
  have h1 := h.isDrawing.eventually_isShadedAt (valid_iff.1 T.valid).2
    (circle_subset h.toIsDiagramCutOut j (interval_eq hz).1).2
  constructor
  · intro h2
    obtain ⟨a, ha, ha'⟩ := mem_closure_iff_nhds.1 ((R.colour_fst_eq_true_iff j).1 h2 hz) _ h1
    exact ha.1 ((h.mem_black a (R.shaded_sub ha')).1 ha')
  · intro h2
    by_contra h3
    obtain ⟨a, ha, ha'⟩ := mem_closure_iff_nhds.1
      ((R.colour_fst_eq_false_iff j).1 (Bool.eq_false_iff.2 h3) hz) _ h1
    exact ha'.2 ((h.mem_black a ha'.1).2 (ha.2 h2))

/-- The colour of the unit disc. -/
theorem colour_zero : R.colour 0 = Y := by
  refine Prod.ext (Bool.eq_iff_iff.2 ?_) ?_
  · rw [h.colour_fst_eq_true_iff h.outer_interval, h.isDrawing.isShadedAt_of_im_lt (by norm_num)]
  · have h1 := R.diagram.card_marks 0
    rw [← ncard_coe_finset, h.outer_marks_eq, h.ncard_inter_unit_sphere] at h1
    exact (Nat.eq_of_mul_eq_mul_left two_pos h1).symm

/-- The colour of a disc about a vertex. -/
theorem colour_eq {i : ι} {j : Fin (R.diagram.n + 1)} (hj : (j : ℕ) = e i + 1) :
    R.colour j = X i := by
  refine Prod.ext (Bool.eq_iff_iff.2 ?_) ?_
  · rw [h.colour_fst_eq_true_iff (h.interval i j hj), h.isShadedAt_bottom]
  · have h1 := R.diagram.card_marks j
    rw [← ncard_coe_finset, h.marks_eq hj, h.ncard_inter_sphere] at h1
    exact (Nat.eq_of_mul_eq_mul_left two_pos h1).symm

end IsCutOut

/-- **Every drawing of a picture has a tangle.** -/
theorem exists_isCutOut (h : IsRoundDrawing T v ρ S) (e : ι ≃ Fin n) :
    ∃ R, IsCutOut T e v ρ S R := by
  obtain ⟨Q, hQ⟩ := h.exists_isCutOut e
  have hp : ∀ j, ∃ p ∈ Q.diagram.chart j '' sphere 0 1 \ ↑(Q.diagram.marks j),
      (j = 0 → p = -Complex.I) ∧ ∀ i, (j : ℕ) = e i + 1 → p = v i - ρ i * Complex.I := fun j => by
    rcases eq_zero_or_eq_succ hQ.toIsDiagramCutOut j with rfl | ⟨i, hi⟩
    · rw [IsSameDisc.image_sphere one_pos (disc_zero _), hQ.outer_marks_eq,
        sdiff_inter_self_eq_sdiff]
      exact ⟨-Complex.I, ⟨by simp, fun h1 => (h.isDrawing.below _ (by norm_num)).1 h1⟩,
        fun _ => rfl, fun i hi => absurd hi (Nat.succ_ne_zero _).symm⟩
    · rw [IsSameDisc.image_sphere (h.pos i) (hQ.disc_eq i j hi), hQ.marks_eq hi,
        sdiff_inter_self_eq_sdiff]
      refine ⟨v i - ρ i * Complex.I, ⟨by simp [abs_of_pos (h.pos i)], h.bottom_notMem i⟩,
        fun h0 => ?_, fun k hk => ?_⟩
      · rw [h0] at hi
        exact absurd hi (Nat.succ_ne_zero _).symm
      · rw [e.injective (Fin.ext (Nat.succ_injective (hi.symm.trans hk)))]
  choose p hp hp0 hpi using hp
  refine ⟨⟨Q.diagram, Q.black, Q.black_sub, Q.black_union, Q.alternate, fun j =>
    connectedComponentIn (Q.diagram.chart j '' sphere 0 1 \ ↑(Q.diagram.marks j)) (p j),
    fun j => ⟨p j, hp j, rfl⟩⟩, hQ.toIsDiagramCutOut, ?_, fun i j hj => ?_⟩
  · rw [← hp0 0 rfl]
    exact mem_connectedComponentIn (hp 0)
  · rw [← hpi j i hj]
    exact mem_connectedComponentIn (hp j)

namespace IsCutOut

/-- The distinguished interval of the unit disc. -/
theorem interval_zero_eq (h : IsCutOut T e v ρ S R) :
    R.interval 0 = connectedComponentIn (sphere 0 1 \ S) (-Complex.I) := by
  rw [(interval_eq h.outer_interval).2, IsSameDisc.image_sphere one_pos (disc_zero _),
    h.outer_marks_eq, sdiff_inter_self_eq_sdiff]

/-- The distinguished interval of a disc about a vertex. -/
theorem interval_succ_eq (h : IsCutOut T e v ρ S R) {i : ι} {j : Fin (R.diagram.n + 1)}
    (hj : (j : ℕ) = e i + 1) : R.interval j =
      connectedComponentIn (sphere (v i) (ρ i) \ S) (v i - ρ i * Complex.I) := by
  rw [(interval_eq (h.interval i j hj)).2, IsSameDisc.image_sphere (h.pos i) (h.disc_eq i j hj),
    h.marks_eq hj, sdiff_inter_self_eq_sdiff]

/-- **Tangles of isotopic pictures are diffeomorphic**, by a diffeomorphism that fixes all points of
the boundary of the outer disc. -/
theorem exists_isCarriedBy (h : IsCutOut T e v ρ S R) (h' : IsCutOut T' e v' ρ' S' R')
    (hT : Isotopic T T') : ∃ φ, IsCarriedBy R R' φ ∧ ∀ z ∈ sphere (0 : ℂ) 1, φ z = z := by
  obtain ⟨φ, hφ, hφ1, hs, hb, hd⟩ := h.exists_image_eq h'.toIsDiagramCutOut R.shaded_sub
    R'.shaded_sub hT
  refine ⟨φ, ⟨hφ, h.card_eq.trans h'.card_eq.symm, fun j j' hj => ?_, hs, hb⟩,
    fun z hz => hφ1 z (mem_sphere_zero_iff_norm.1 hz).ge⟩
  rcases eq_zero_or_eq_succ h.toIsDiagramCutOut j with rfl | ⟨i, hi⟩
  · obtain rfl : j' = 0 := Fin.ext hj.symm
    refine image_disc_data hs ?_ h.outer_interval ?_
    · rw [disc_zero, disc_zero, (image_ball_of_forall_eq hφ1).2]
    · rw [hφ1 _ (by simp)]
      exact h'.outer_interval
  · refine image_disc_data hs ?_ (h.interval i j hi) ?_
    · rw [h.disc_eq i j hi, h'.disc_eq i j' (hj ▸ hi), (hd i).1]
    · have h1 := (hd i).2 (-Complex.I) (by simp)
      rw [mul_neg, mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at h1
      rw [h1]
      exact h'.interval i j' (hj ▸ hi)

/-- **Pictures with diffeomorphic tangles are isotopic.** -/
theorem isotopic_of_diffeomorphic (h : IsCutOut T e v ρ S R) (h' : IsCutOut T' e v' ρ' S' R')
    (hR : R.Diffeomorphic R') : Isotopic T T' := by
  obtain ⟨φ, hφ, -, hd, hs, -⟩ := hR
  have hlt : ∀ i, (e i : ℕ) + 1 < R.diagram.n + 1 := fun i => by
    rw [h.card_eq]
    exact Nat.succ_lt_succ (e i).2
  have hlt' : ∀ i, (e i : ℕ) + 1 < R'.diagram.n + 1 := fun i => by
    rw [h'.card_eq]
    exact Nat.succ_lt_succ (e i).2
  refine (Checks.ShadedTangle.isotopic_iff_exists_isShadedMap h.toIsRoundDrawing
    h'.toIsRoundDrawing).2 ⟨φ, hφ, ?_, fun i => ?_, ?_, ?_, fun i => ?_⟩
  · rw [← disc_zero R.diagram, (hd 0 0 rfl).1, disc_zero, disc_zero]
  · rw [← h.disc_eq i ⟨_, hlt i⟩ rfl, ← h'.disc_eq i ⟨_, hlt' i⟩ rfl]
    exact (hd _ _ rfl).1
  · rw [← h.support_eq, hs, h'.support_eq]
  · rw [← h.interval_zero_eq, (hd 0 0 rfl).2.2, h'.interval_zero_eq]
  · rw [← h.interval_succ_eq (j := ⟨_, hlt i⟩) rfl, ← h'.interval_succ_eq (j := ⟨_, hlt' i⟩) rfl]
    exact (hd _ _ rfl).2.2

end IsCutOut

end CutOut

/-! ### Pictures up to isotopy and tangles up to diffeomorphism -/

section Agreement

variable {ι : Type} {X : ι → Colour} {Y : Colour} {n : ℕ} {T T' : Picture X Y} {e : ι ≃ Fin n}
  {R R' : ShadedTangle}

/-- The shaded planar tangle `R` is the tangle of the picture `T`, the disc `i` being the disc
number `e i`: it is diffeomorphic to a tangle that is cut out of a drawing of `T`. -/
def IsTangleOf (R : ShadedTangle) (T : Picture X Y) (e : ι ≃ Fin n) : Prop :=
  ∃ v ρ S R', IsCutOut T e v ρ S R' ∧ R'.Diffeomorphic R

/-- **Every picture stands for a shaded planar tangle.** -/
theorem exists_isTangleOf (T : Picture X Y) (e : ι ≃ Fin n) :
    ∃ R : ShadedTangle, R.IsTangleOf T e :=
  have ⟨v, ρ, S, h⟩ := exists_isRoundDrawing T
  have ⟨R, hR⟩ := exists_isCutOut h e
  ⟨R, v, ρ, S, R, hR, .refl R⟩

namespace IsTangleOf

/-- The tangle of a picture has as many internal discs as the picture. -/
theorem card_eq (h : R.IsTangleOf T e) : R.diagram.n = n := by
  obtain ⟨v, ρ, S, R', hR', φ, -, hn, -⟩ := h
  exact hn.symm.trans hR'.card_eq

/-- The outer disc of the tangle of a picture has the colour of the picture. -/
theorem colour_zero (h : R.IsTangleOf T e) : R.colour 0 = Y := by
  obtain ⟨v, ρ, S, R', hR', hR⟩ := h
  rw [← hR.colour_eq (i := 0) rfl, hR'.colour_zero]

/-- The discs of the tangle of a picture have the colours of the discs of the picture. -/
theorem colour_eq (h : R.IsTangleOf T e) {i : ι} {j : Fin (R.diagram.n + 1)}
    (hj : (j : ℕ) = e i + 1) : R.colour j = X i := by
  obtain ⟨v, ρ, S, R', hR', hR⟩ := h
  obtain ⟨φ, -, hn, -⟩ := id hR
  rw [← hR.colour_eq (i := j.cast (congrArg (· + 1) hn.symm)) rfl, hR'.colour_eq hj]

/-- **Planar isotopy of pictures in standard form is diffeomorphism of shaded planar tangles.** -/
theorem isotopic_iff (h : R.IsTangleOf T e) (h' : R'.IsTangleOf T' e) :
    Isotopic T T' ↔ R.Diffeomorphic R' := by
  obtain ⟨v, ρ, S, Q, hQ, hR⟩ := h
  obtain ⟨v', ρ', S', Q', hQ', hR'⟩ := h'
  constructor
  · intro hT
    obtain ⟨φ, hφ, -⟩ := hQ.exists_isCarriedBy hQ' hT
    exact (hR.symm.trans ⟨φ, hφ⟩).trans hR'
  · exact fun h => hQ.isotopic_of_diffeomorphic hQ' ((hR.trans h).trans hR'.symm)

end IsTangleOf

/-- **Every shaded planar tangle is the tangle of a picture in standard form.** -/
theorem exists_picture (R : ShadedTangle) (e : ι ≃ Fin R.diagram.n) :
    ∃ T : Picture (fun i => R.colour (e i).succ) (R.colour 0), R.IsTangleOf T e := by
  choose p hp hpI using R.interval_spec
  obtain ⟨X, Y, T, v, ρ, S, φ, hT, h, -, -, hp0, hpi, hblack⟩ :=
    exists_isPlacement R.diagram e R.shaded_sub R.shaded_union R.alternate hp
  obtain ⟨R', hR'⟩ := exists_isCutOut hT e
  have hpI' : ∀ j, p j ∈ R.interval j := fun j => hpI j ▸ mem_connectedComponentIn (hp j)
  have hs : φ '' R.diagram.curves.support = R'.diagram.curves.support := by
    rw [h.image_support, hR'.support_eq]
  have hcompl : φ '' R.diagram.complement = punctured v ρ \ S := by
    rw [h.image_complement, sdiff_inter,
      sdiff_eq_empty.2 (punctured_subset_holed v ρ), union_empty]
  have hRR' : R.Diffeomorphic R' := by
    refine ⟨φ, h.isOrientedDiffeo, hR'.card_eq.symm, fun j j' hj => ?_, hs, ?_⟩
    · cases j using Fin.cases with
      | zero =>
        obtain rfl : j' = 0 := Fin.ext hj.symm
        exact image_disc_data hs (by rw [disc_zero, disc_zero, h.image_closedBall]) (hpI' 0)
          (hp0 ▸ hR'.outer_interval)
      | succ i =>
        obtain ⟨i, rfl⟩ := e.surjective i
        exact image_disc_data hs ((h.image_disc i).trans (hR'.disc_eq i j' hj.symm).symm) (hpI' _)
          (hpi i ▸ hR'.interval i j' hj.symm)
    · have h1 : R'.diagram.complement = punctured v ρ \ S := by
        rw [hR'.complement_eq, union_comm, ← Set.sdiff_sdiff, punctured]
      ext q
      by_cases hq : q ∈ punctured v ρ \ S
      · rw [hblack q hq, hR'.mem_black q (h1 ▸ hq)]
      · refine iff_of_false (fun h2 => hq ?_) fun h2 => hq (h1 ▸ R'.shaded_sub h2)
        exact hcompl ▸ image_mono R.shaded_sub h2
  have hT' : R.IsTangleOf T e := ⟨v, ρ, S, R', hR', hRR'.symm⟩
  obtain rfl : Y = R.colour 0 := hT'.colour_zero.symm
  obtain rfl : X = fun i => R.colour (e i).succ := funext fun i => (hT'.colour_eq rfl).symm
  exact ⟨T, hT'⟩

/-- **Pictures up to isotopy are shaded planar tangles up to diffeomorphism**: a tangle is the
tangle of exactly one picture up to isotopy. -/
theorem exists_picture_forall_iff (R : ShadedTangle) (e : ι ≃ Fin R.diagram.n) :
    ∃ T : Picture (fun i => R.colour (e i).succ) (R.colour 0),
      ∀ T', R.IsTangleOf T' e ↔ Isotopic T T' := by
  obtain ⟨T, hT⟩ := R.exists_picture e
  refine ⟨T, fun T' => ⟨fun hT' => (hT.isotopic_iff hT').2 (.refl R), fun h => ?_⟩⟩
  obtain ⟨R', hR'⟩ := exists_isTangleOf T' e
  obtain ⟨v, ρ, S, Q, hQ, hQR'⟩ := hR'
  exact ⟨v, ρ, S, Q, hQ, hQR'.trans ((hT.isotopic_iff ⟨v, ρ, S, Q, hQ, hQR'⟩).1 h).symm⟩

end Agreement

end FurtherNotions.ShadedTangle
