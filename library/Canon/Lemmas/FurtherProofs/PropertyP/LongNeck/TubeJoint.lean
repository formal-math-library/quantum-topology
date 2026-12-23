/-
Two halves of a twisted space which are joined by tubes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ClosedRest
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CutTubes
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionPart

/-!
# Halves which are joined by tubes

Two halves whose ends are joined by tubes are the union of the two halves along a longer neck.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_number_of_card_eq_zero`: maps of unions
  which keep the frame on one half.
* `FurtherProofs.PropertyP.TwistedHalf.IsSum.exists_isPartOn`: maps of disjoint unions.
* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_number_joined`: two halves and tubes.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

section Number

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} {R : TwistedHalf f' A' c} {X Y : TwistedSpace}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ}

/-- **A map of a union keeps the numbers** up to a sign if it keeps the frame on one half and the
other half has no torus ends. -/
theorem IsUnion.exists_number_of_card_eq_zero (h : L.IsUnion R X i k T) (hR : R.card = 0)
    (hX : X.IsConnected) {F : X.toPiece → Y.toPiece} (hF : Piece.IsPart F) (hFs : Surjective F)
    {r : ℝ} (hr : 0 < r) (hFi : ∀ x, L.neckTime x < r → ∀ m,
      mfderiv (𝓡 4) (𝓡 4) F (i x) (X.toPiece.frame m (i x)) = Y.toPiece.frame m (F (i x))) :
    ∃ ε : ℤˣ, ∀ l l', IsSeparated l → List.Forall₂ (Place.IsImage F) l l' →
      number Y l' = ε * number X l := by
  have hT := h.one_le
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  refine isInvariant_number.part hX hF hFs ⟨k '' {x | R.neckTime x ≤ 2 * T - min r T}, ?_,
    fun z hz => ⟨1, one_mem _, fun m => ?_⟩⟩
  · refine (R.isCompact_neckTime_le hR _).image_of_continuousOn (k.continuousOn.mono fun x hx => ?_)
    exact hσ.right.mem_source_iff.2 (lt_of_le_of_lt hx (by simp [hr]; linarith))
  rcases h.exists_eq (r := min r T) (by simp [hr]; linarith) z with
    ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨t, y, ht, htT, rfl⟩
  · simpa [Matrix.one_apply] using hFi x (hx.trans_le (min_le_left _ _)) m
  · exact (hz ⟨x, by simp only [mem_ofPred]; linarith [min_le_right r T], rfl⟩).elim
  · rcases lt_or_ge t r with h1 | h1
    · simpa [Matrix.one_apply] using hFi _ ((L.isProductEnd.height _ ht).trans_lt h1) m
    · refine (hz ⟨R.neck (2 * T - t, y), ?_, (h.apply_neck t y ht htT).symm⟩).elim
      exact (R.isProductEnd.height _ (by simpa using htT)).trans_le
        (by simp only; linarith [min_le_left r T])

end Number

section Sum

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {α : Type} {K : α → Type} [∀ a, TopologicalSpace (K a)] [∀ a, ChartedSpace H' (K a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K a)] {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y}
  {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, K a → ℍ[ℝ]}
  {L : TwistedHalf f A c} {M : ∀ a, TwistedHalf (e a) (B a) (b a)} {φ : ∀ a, K a → N}
  {j : ∀ a, (M a).toPiece → L.toPiece} {Y : Piece (Fin 2 → ℤˣ) pairTwist}

/-- **Maps on the parts of a disjoint union**, up to a time on the necks. -/
theorem IsSum.exists_isPartOn (h : L.IsSum M φ j) {q : ∀ a, (M a).toPiece → Y} {r : ℝ}
    (hq : ∀ a, Piece.IsPartOn (q a) {x | (M a).neckTime x < r})
    (hd : ∀ a a' x x', (M a).neckTime x < r → (M a').neckTime x' < r → q a x = q a' x' → a = a') :
    ∃ p : L.toPiece → Y, Piece.IsPartOn p {x | L.neckTime x < r} ∧ ∀ a x, p (j a x) = q a x := by
  let E := Equiv.ofBijective _ h.bijective
  let p (z : L.toPiece) : Y := q (E.symm z).1 (E.symm z).2
  have hp (a x) : p (j a x) = q a x :=
    congrArg (fun p : Σ a, (M a).toPiece => q p.1 p.2) (E.symm_apply_apply ⟨a, x⟩)
  have h1 : {x | L.neckTime x < r} = ⋃ a, j a '' {x | (M a).neckTime x < r} := by
    ext z
    obtain ⟨⟨a, x⟩, rfl⟩ := h.bijective.2 z
    simp only [mem_iUnion]
    exact ⟨fun hx => ⟨a, x, (h.neckTime_eq a x).symm.trans_lt hx, rfl⟩,
      fun ⟨a', x', hx', hxx'⟩ => (congrArg L.neckTime hxx').symm.trans_lt
        ((h.neckTime_eq a' x').trans_lt hx')⟩
  refine ⟨p, h1 ▸ Piece.IsPartOn.iUnion (fun a => ?_) ?_, hp⟩
  · rcases isEmpty_or_nonempty (M a).toPiece with h2 | h2
    · rw [eq_empty_of_isEmpty {x | (M a).neckTime x < r}, image_empty]
      exact ⟨isOpen_empty, fun _ _ => False.elim, injOn_empty _, fun _ => False.elim,
        fun _ _ => False.elim, fun {_} => False.elim⟩
    obtain ⟨g, hg, hgj⟩ := ((Piece.isPartOn_univ.2 (h.isEmbedding a).isPart).mono (hq a).isOpen
      (fun k _ => (hq a).smul_mem k) (subset_univ _)).exists_inverse
    refine ((hq a).comp hg ?_).congr ?_
    · rintro _ ⟨x, hx, rfl⟩
      rwa [hgj x hx]
    · rintro _ ⟨x, hx, rfl⟩
      exact (hp a x).trans (congrArg (q a) (hgj x hx)).symm
  · rintro z hz z' hz' hzz'
    simp only [mem_iUnion] at hz hz'
    obtain ⟨a, x, hx, rfl⟩ := hz
    obtain ⟨a', x', hx', rfl⟩ := hz'
    rw [hp, hp] at hzz'
    obtain rfl := hd a a' x x' hx hx' hzz'
    rw [(hq a).injOn hx hx' hzz']

end Sum

section Tubes

variable {Q S E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Q] [ChartedSpace H' Q] [TopologicalSpace S]
  [ChartedSpace H' S] [MulAction (Fin 2 → ℤˣ) Q] [MulAction (Fin 2 → ℤˣ) S]

section Joined

variable {g : ℤˣ → Fin 3 → (y : Q) → TangentSpace J y} {D : ℤˣ → Q → Matrix (Fin 4) (Fin 4) ℝ}
  {c : Q → ℍ[ℝ]} {P : ∀ s, TwistedHalf (g s) (D s) c} {e : Fin 3 → (y : S) → TangentSpace J y}
  {B : S → Matrix (Fin 4) (Fin 4) ℝ} {b : S → ℍ[ℝ]} {U : TwistedHalf e B b} {χ : ℤˣ → Q → S}
  {l : ∀ s, (P s).toPiece → U.toPiece} {R : TwistedHalf (fun i y => -e i y) (fun y => -B y) b}
  {τ : R.toPiece → ℝ} {j : OpenPartialHomeomorph (ℝ × Q) R.toPiece} {X X₁ : TwistedSpace}
  {i : OpenPartialHomeomorph U.toPiece X} {k : OpenPartialHomeomorph R.toPiece X}
  {i₁ : OpenPartialHomeomorph (P 1).toPiece X₁} {k₁ : OpenPartialHomeomorph (P (-1)).toPiece X₁}
  {T : ℝ}

/-- A function of a sign is given by its two values. -/
private theorem exists_forall_units {Z : ℤˣ → Type} (a : Z 1) (b : Z (-1)) :
    ∃ q : ∀ s, Z s, q 1 = a ∧ q (-1) = b :=
  ⟨fun s => if hs : s = 1 then hs ▸ a else (Int.units_eq_one_or s).resolve_left hs ▸ b,
    dif_pos rfl, dif_neg (by decide)⟩

/-- **Two halves which are joined by tubes** are the union of the two halves along a longer neck. -/
theorem IsUnion.exists_number_joined [Nonempty S] (h : U.IsUnion R X i k T) (hX : X.IsConnected)
    (hU : U.IsSum P χ l) (hR : R.IsTube (g 1) (D 1) c χ τ j)
    (h₁ : (P 1).IsUnion (P (-1)) X₁ i₁ k₁ (2 * T + 2)) :
    ∃ (F : X.toPiece → X₁.toPiece) (ε : ℤˣ), Piece.IsPart F ∧ Surjective F ∧
      (∀ t y, |t| < 3 → F (k (j (t, y))) = i₁ ((P 1).neck (t + (2 * T + 2), y))) ∧
      (∀ x, (P 1).neckTime x < 2 * T → F (i (l 1 x)) = i₁ x) ∧
      (∀ x, (P (-1)).neckTime x < 2 * T → F (i (l (-1) x)) = k₁ x) ∧
      ∀ a a', IsSeparated a → List.Forall₂ (Place.IsImage F) a a' →
        number X₁ a' = ε * number X a := by
  have hT := h.one_le
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  obtain ⟨σ₁, hσ₁⟩ := h₁.exists_isLongNeck
  -- both halves in the union
  obtain ⟨q, hq1, hq2⟩ := exists_forall_units (Z := fun s => (P s).toPiece → X₁.toPiece) i₁ k₁
  have hqp (s) : Piece.IsPartOn (q s) {x | (P s).neckTime x < 2 * (2 * T + 2) - 0} := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact (IsLongNeck.isPartOn (L := (P 1).toPiece) (R := (P (-1)).toPiece) (X := X₁.toPiece) hσ₁
        le_rfl).congr fun x _ => congrFun hq1 x
    · exact (IsLongNeck.isPartOn (L := (P (-1)).toPiece) (R := (P 1).toPiece) (X := X₁.toPiece)
        hσ₁.symm le_rfl).congr fun x _ => congrFun hq2 x
  have hh (s) {t : ℝ} (y : Q) (ht : 0 < t) : (P s).neckTime ((P s).neck (t, y)) = t :=
    (P s).isProductEnd.height (t, y) ht
  have hd {x x'} (hx : (P 1).neckTime x < 2 * T) (hx' : (P (-1)).neckTime x' < 2 * T) :
      i₁ x ≠ k₁ x' := fun hxx' => by
    obtain ⟨t, ht, y, rfl, rfl⟩ := h₁.exists_neck_eq (by linarith) (by linarith) hxx'
    rw [hh 1 y ht.1] at hx
    rw [hh (-1) y (by linarith [ht.2])] at hx'
    linarith
  obtain ⟨p, hp, hpq⟩ := hU.exists_isPartOn (q := q) (r := 2 * T) (fun s => (hqp s).mono
    (isOpen_lt (P s).isNeckTimeFunction.contMDiff.continuous continuous_const)
    (fun g x hx => ((P s).isNeckTimeFunction.smul g x).trans_lt hx)
    fun x (hx : _ < 2 * T) => show _ < 2 * (2 * T + 2) - 0 by linarith)
    fun s s' x x' hx hx' h3 => by
      rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or s' with rfl | rfl
      · rfl
      · exact (hd hx hx' (by rwa [← hq1, ← hq2])).elim
      · exact (hd hx' hx (by rw [← hq1, ← hq2, h3])).elim
      · rfl
  -- the tubes
  obtain ⟨hC, -⟩ := (P 1).isProductEnd.isProductPart.isPart_time hR.isProductPart isOpen_Ioi
    (θ := fun t => tubeTime t + (2 * T + 2)) (contDiff_tubeTime.add contDiff_const)
    (fun t => by rw [deriv_add_const]; exact deriv_tubeTime_pos t) fun t => by
      have := (abs_lt.1 (abs_tubeTime_lt t)).1
      exact mem_Ioi.2 (by linarith)
  have hψ := ((hqp 1).comp (Piece.isPartOn_univ.2 hC) fun x _ => by
    have h3 := abs_lt.1 (abs_tubeTime_lt (j.symm x).1)
    exact (hh 1 _ (by linarith)).trans_lt (by linarith)).mono
      (isOpen_lt R.isNeckTimeFunction.contMDiff.continuous (continuous_const (y := (1 : ℝ))))
      (fun g x hx => (R.isNeckTimeFunction.smul g x).trans_lt hx) (subset_univ _)
  have hψj {t : ℝ} (y : Q) (ht : |t| < 3) : (q 1 ∘ fun x => (P 1).neck (tubeTime (j.symm x).1 +
      (2 * T + 2), (j.symm x).2)) (j (t, y)) = i₁ ((P 1).neck (t + (2 * T + 2), y)) := by
    rw [comp_apply, hR.symm_coord, tubeTime_eq_self ht.le, hq1]
  have hqt (s : ℤˣ) {t : ℝ} (y : Q) (ht : |t| < 3) : q s ((P s).neck (((s : ℤ) : ℝ) * t +
      (2 * T + 2), y)) = i₁ ((P 1).neck (t + (2 * T + 2), y)) := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [hq1]
      exact congrArg (fun u => i₁ ((P 1).neck (u, y))) (by simp)
    · rw [hq2, h₁.apply_neck _ _ (by linarith [(abs_lt.1 ht).1]) (by linarith [(abs_lt.1 ht).2])]
      congr 3
      push_cast
      ring
  have hst (s : ℤˣ) {t : ℝ} (ht : |t| < 3) : |((s : ℤ) : ℝ) * t| < 3 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simpa using ht
  have hs2 (s : ℤˣ) : ((s : ℤ) : ℝ) * ((s : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  obtain ⟨F, hF, hFi, hFk⟩ := h.exists_isPart_glue (a := 0) (b := 1) le_rfl one_pos (by linarith)
    (by simpa using hp) hψ fun x z hx hz => by
      obtain ⟨⟨s, v⟩, rfl⟩ := hU.bijective.2 x
      obtain ⟨t, y, rfl⟩ := hR.coord_surjective z
      have hv : (P s).neckTime v < 2 * T := by simpa [hU.neckTime_eq] using hx
      have ht : |t| < 3 := by
        rw [hR.neckTime_coord, lineEndTime_lt_iff one_pos] at hz
        linarith
      have hs := abs_lt.1 (hst s ht)
      have h3 : i (l s v) = k (j (t, y)) ↔
          v = (P s).neck (((s : ℤ) : ℝ) * t + (2 * T + 2), y) := by
        constructor
        · intro h3
          obtain ⟨u, hu, y', h4, h5⟩ := h.exists_neck_eq (hx.trans_eq (sub_zero _))
            (hz.trans (by linarith)) h3
          obtain ⟨s', y', rfl⟩ := hR.exists_end_eq y'
          rw [hU.neck_eq _ _ _ hu.1] at h4
          cases hU.bijective.1 (a₁ := ⟨s', _⟩) (a₂ := ⟨s, _⟩) h4
          rw [hR.neck_eq _ _ _ (by linarith [hu.2])] at h5
          have h6 := congrArg j.symm h5
          rw [hR.symm_coord, hR.symm_coord, Prod.mk.injEq] at h6
          obtain ⟨rfl, rfl⟩ := h6
          refine congrArg (fun u => (P s).neck (u, y')) ?_
          linear_combination (2 * T - u + 2) * hs2 s
        · rintro rfl
          have h4 : 0 < ((s : ℤ) : ℝ) * t + (2 * T + 2) := by linarith
          rw [hh s y h4] at hv
          rw [← hU.neck_eq s _ y h4, h.apply_neck_eq hR h4 hv]
          refine congrArg (fun u => k (j (u, y))) ?_
          linear_combination t * hs2 s
      refine h3.trans ?_
      rw [hψj y ht, ← hqt s y ht, hpq]
      refine ⟨congrArg _, fun h4 => (hqp s).injOn ?_ ?_ h4⟩
      · exact (by linarith : (P s).neckTime v < 2 * (2 * T + 2) - 0)
      · exact (hh s _ (by linarith)).trans_lt (by linarith)
  have hFl (s) (v) (hv : (P s).neckTime v < 2 * T) : F (i (l s v)) = q s v :=
    (hFi _ (by simpa [hU.neckTime_eq] using hv)).trans (hpq s v)
  have hFj (t : ℝ) (y) (ht : |t| < 3) :
      F (k (j (t, y))) = i₁ ((P 1).neck (t + (2 * T + 2), y)) := by
    refine (hFk _ ?_).trans (hψj y ht)
    rw [hR.neckTime_coord, lineEndTime_lt_iff one_pos]
    linarith
  have hFs : Surjective F := fun z => by
    rcases h₁.exists_eq (r := 2 * T) (by linarith) z with
      ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨t, y, ht, htT, rfl⟩
    · exact ⟨_, (hFl 1 x hx).trans (congrFun hq1 x)⟩
    · exact ⟨_, (hFl (-1) x hx).trans (congrFun hq2 x)⟩
    rcases lt_or_ge t (2 * T) with h3 | h3
    · exact ⟨_, (hFl 1 _ ((hh 1 y ht).trans_lt h3)).trans (congrFun hq1 _)⟩
    rcases lt_or_ge (2 * T + 4) t with h4 | h4
    · refine ⟨i (l (-1) ((P (-1)).neck (2 * (2 * T + 2) - t, y))), ?_⟩
      rw [hFl _ _ ((hh (-1) y (by linarith)).trans_lt (by linarith)), hq2]
      exact (h₁.apply_neck t y ht htT).symm
    · refine ⟨k (j (t - (2 * T + 2), y)), (hFj _ y ?_).trans (by rw [sub_add_cancel])⟩
      rw [abs_lt]
      constructor <;> linarith
  obtain ⟨ε, hε⟩ := h.exists_number_of_card_eq_zero hR.card_eq hX hF hFs (r := 2 * T) (by linarith)
    fun x hx m => by
      obtain ⟨⟨s, v⟩, rfl⟩ := hU.bijective.2 x
      have hv : (P s).neckTime v < 2 * T := (hU.neckTime_eq s v).symm.trans_lt hx
      have h3 := HasFrameMatrixAt.comp (Piece.hasFrameMatrixAt_of_identification (L := U.toPiece)
        (X := X.toPiece) hσ.left.identification (hσ.left.mem_source_iff.2 hx))
        ((hU.isEmbedding s).hasFrameMatrixAt v)
      rw [mul_one] at h3
      have h4 : HasFrameMatrixAt (P s).toPiece.frame X₁.toPiece.frame (q s) 1 v := by
        rcases Int.units_eq_one_or s with rfl | rfl
        · rw [hq1]
          exact Piece.hasFrameMatrixAt_of_identification (L := (P 1).toPiece) (X := X₁.toPiece)
            hσ₁.left.identification (hσ₁.left.mem_source_iff.2 (by linarith))
        · rw [hq2]
          exact Piece.hasFrameMatrixAt_of_identification (L := (P (-1)).toPiece) (X := X₁.toPiece)
            hσ₁.right.identification (hσ₁.right.mem_source_iff.2 (by linarith))
      refine ((h3.of_eventuallyEq h4 ?_).mfderiv_eq m).trans (by simp [Matrix.one_apply]; rfl)
      filter_upwards [(isOpen_lt (P s).isNeckTimeFunction.contMDiff.continuous
        continuous_const).mem_nhds hv] with x hx using hFl s x hx
  exact ⟨F, ε, hF, hFs, hFj, fun x hx => (hFl 1 x hx).trans (congrFun hq1 x),
    fun x hx => (hFl (-1) x hx).trans (congrFun hq2 x), hε⟩

end Joined

end Tubes

end FurtherProofs.PropertyP.TwistedHalf
