/-
A thin knot with a point of its axis and coordinates for the chords between them.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisFraming
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisStrands
import Canon.Lemmas.FurtherProofs.KnotContact.Point.OfficialTriple
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BlocksKnot
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CovectorAngle
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ExistsFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Family

/-!
# Thin knots round the origin

The strands of a thin knot that follow a braid word are moved along the axis, so that no chord goes
through the origin.  The chords of the knot and those to the origin get names and coordinates, and
the official data of a regular structure give the values of a triple.

## Main definitions

* `KnotContact.Thin.AxisKnot n m`: a knot with names and coordinates for the chords.
* `KnotContact.Thin.AxisKnot.IsThin`: it follows a braid word in blocks.
* `KnotContact.Thin.AxisKnot.choice`, `KnotContact.Thin.AxisKnot.IsThin.names`,
  `KnotContact.Thin.AxisKnot.IsThin.data`: its choices, names and official data.

## Main results

* `KnotContact.Thin.AxisKnot.exists_isThin`: these knots exist for all words in blocks.
-/

open Braid Filter Set Topology

noncomputable section

namespace KnotContact.Thin

variable {n m M q : ℕ}

/-- A knot with names and coordinates for its chords and those between it and the origin. -/
structure AxisKnot (n m : ℕ) where
  /-- The knot. -/
  knot : SpaceKnot
  /-- Coordinates along the knot. -/
  coordinates : LinkCoordinates knot 0
  /-- The angle of the covectors in the normal plane. -/
  angle : (Fin 3 → ℝ) → ℝ
  /-- The names of the chords of the knot. -/
  name : SlicedChord n m → ReebChord knot
  /-- The names of the chords between the knot and the origin. -/
  axisName : AxisChord n m → LinkChord knot 0
  /-- The coordinates of the ends of the chords. -/
  coord : LinkChord knot 0 → Bool → ℝ × ℝ
  /-- The framed chords. -/
  framing : LinkChord knot 0 → coordinates.FramedChord

namespace AxisKnot

/-- The knot follows the strands of `β` with the phase `δ` and with waves of the depth `b`, moved by
`c` along the axis, near the unit circle for small `ε`.  It is cut on the strand `0` in the step
`1`. -/
structure IsThin (A : AxisKnot n m) (β : Blocks n) (q : ℕ) (δ b c ε : ℝ) : Prop where
  /-- There are strands. -/
  pos : 0 < n
  /-- The strands have slices. -/
  isSliced : IsSliced m (β.slot β.length) (ripple m b (b ^ 2) (β.radius δ))
    (ripple m b 0 fun i θ => β.height δ i θ + c)
  /-- At the slices they are nearest to the axis or farthest from it. -/
  isWave : ∀ i, IsWave m (ripple m b (b ^ 2) (β.radius δ) i)
  /-- No long chord goes through the origin. -/
  height_add_ne_zero : ∀ i j θ, Real.sin (2 * m * θ) = 0 →
    ripple m b 0 (fun i θ => β.height δ i θ + c) i θ +
      ripple m b 0 (fun i θ => β.height δ i θ + c) j (θ + Real.pi) ≠ 0
  /-- The knot follows them. -/
  knot_eq : ∀ a, A.knot 0 a = point (ripple m b (b ^ 2) (β.radius δ))
    (ripple m b 0 fun i θ => β.height δ i θ + c) ε ⟨0, pos⟩ (n * a)
  /-- The names are those of the slices. -/
  isNaming : IsNaming (ripple m b (b ^ 2) (β.radius δ))
    (ripple m b 0 fun i θ => β.height δ i θ + c) ε (β.strandAt q) A.name
  /-- So are those of the chords between the knot and the origin. -/
  isAxisNaming : IsAxisNaming (ripple m b (b ^ 2) (β.radius δ))
    (ripple m b 0 fun i θ => β.height δ i θ + c) ε (β.strandAt q) A.axisName
  /-- The angle is continuous. -/
  continuous_angle : Continuous A.angle
  /-- It is the angle of the covectors. -/
  hasAngle : ∀ v, HasAngle (n * v 0) (A.angle v)
    (torusPoint A.knot A.coordinates.normal (v 0) (v 1)).2
  /-- It changes with the coordinates. -/
  angle_add_turns : ∀ v a, A.angle (v + turns a) = A.angle v +
    2 * Real.pi * (β.loopClass 1 * a 0 - a 1)
  /-- The ends of the chords have their coordinates. -/
  isEndCoordinates : IsEndCoordinates A.knot A.coordinates.normal 0 A.coord
  /-- The framed chords have them, too. -/
  isChordFraming : A.coordinates.IsChordFraming A.coord A.framing
  /-- They are those of the cut knot. -/
  isAxisFraming : IsAxisFraming n (9 * Real.pi / (4 * m)) A.angle A.framing

end AxisKnot

/-- Strands may be moved along the axis. -/
theorem confHomotopic_add_height {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}
    (h : IsConfLoop ρ r z) (c : ℝ) : ConfHomotopic ρ r z r fun i θ => z i θ + c := by
  refine .of_pattern h h.contDiff_r (fun i => (h.contDiff_z i).add contDiff_const) h.pos h.shift_r
    (fun i θ => by simp only [h.shift_z]) fun θ i j hij => ?_
  obtain h1 | h1 := h.ne_or_ne θ hij
  · exact .inl (mul_self_pos.2 (sub_ne_zero.2 h1))
  · exact .inr (by simpa using sub_ne_zero.2 h1)

/-- The strands of all words can be moved so that no two of them have opposite heights on the two
sides of the axis. -/
private theorem exists_height (n : ℕ) (δ : ℝ) :
    ∃ c : ℝ, ∀ (β : Blocks n) (m : ℕ) (i j : Fin n) (θ), 0 < m → Real.sin (2 * m * θ) = 0 →
      β.height δ i θ + c + (β.height δ j (θ + Real.pi) + c) ≠ 0 := by
  have h1 : (⋃ (β : Blocks n) (m : ℕ) (i : Fin n) (j : Fin n), range fun k : ℤ =>
      -(β.height δ i (k * Real.pi / (2 * m)) +
        β.height δ j (k * Real.pi / (2 * m) + Real.pi)) / 2).Countable :=
    countable_iUnion fun β => countable_iUnion fun m => countable_iUnion fun i =>
      countable_iUnion fun j => countable_range _
  obtain ⟨c, hc⟩ := (h1.dense_compl ℝ).nonempty
  refine ⟨c, fun β m i j θ hm hθ h0 => hc ?_⟩
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hθ
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hk' : k * Real.pi / (2 * m) = θ := by
    rw [hk, mul_div_cancel_left₀ _ (by positivity)]
  simp only [mem_iUnion]
  refine ⟨β, m, i, j, k, ?_⟩
  simp only [hk']
  linarith

/-- The strands of all words with `M` blocks are sliced, and none of their chords goes through the
origin. -/
private theorem exists_strands {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : δ ∈ Icc (1 / 2) (3 / 2))
    (hg : ∀ (β : Blocks n) (x : ℚ), IsGeneralAt (β.radius δ) (β.height δ) (x * Real.pi)) :
    ∃ c b₀ : ℝ, ∀ b ≥ b₀, ∀ᶠ q : ℕ in atTop, ∀ β : Blocks n,
      β.length = M → let r := ripple (M * q) b (b ^ 2) (β.radius δ)
        let z := ripple (M * q) b 0 fun i θ => β.height δ i θ + c
        IsSliced (M * q) (β.slot M) r z ∧ (∀ i, IsWave (M * q) (r i)) ∧
          (∀ i j θ, Real.sin (2 * (M * q : ℕ) * θ) = 0 → z i θ + z j (θ + Real.pi) ≠ 0) ∧
          ConfHomotopic (β.slot M) (β.radius δ) (β.height δ) r z := by
  obtain ⟨c, hc⟩ := exists_height n δ
  have hfin : {β : Blocks n | β.length = M}.Finite := List.finite_length_eq _ M
  have hloop (β : Blocks n) := confHomotopic_add_height (β.isConfLoop hδ) c
  choose a₀ ha₀ using fun β : Blocks n => exists_isSliced (hloop β).isConfLoop_right fun x =>
    ⟨fun i j hij => (hg β x).injective (add_right_cancel hij),
      fun i j k hij hjk hki => by simpa using (hg β x).line i j k hij hjk hki⟩
  choose a₁ ha₁ using fun β : Blocks n => exists_isWave_ripple (β.isConfLoop hδ)
  obtain ⟨A₀, hA₀⟩ := (hfin.image a₀).bddAbove
  obtain ⟨A₁, hA₁⟩ := (hfin.image a₁).bddAbove
  have hMq : Tendsto (fun q => M * q) atTop atTop := tendsto_id.const_mul_atTop' hM
  refine ⟨c, max A₀ A₁, fun b hb => ?_⟩
  filter_upwards [hMq.eventually ((eventually_all_finite hfin).2 fun β hβ => ha₀ β b
      ((hA₀ (mem_image_of_mem _ hβ)).trans ((le_max_left _ _).trans hb))),
    hMq.eventually ((eventually_all_finite hfin).2 fun β hβ => ha₁ β b
      ((hA₁ (mem_image_of_mem _ hβ)).trans ((le_max_right _ _).trans hb))),
    hMq.eventually ((eventually_all_finite hfin).2 fun β _ =>
      confHomotopic_ripple (hloop β).isConfLoop_right b (b ^ 2)),
    hMq.eventually (tendsto_natCast_atTop_atTop.eventually_gt_atTop |b|)]
    with q h1 h2 h3 (h4 : |b| < (M * q : ℕ)) β hβ
  subst hβ
  refine ⟨h1 β rfl, h2 β rfl, fun i j θ hθ => ?_, (hloop β).trans (h3 β rfl)⟩
  have hm : (0 : ℝ) < (β.length * q : ℕ) := (abs_nonneg b).trans_lt h4
  generalize β.length * q = m at hm h4 hθ ⊢
  have h5 (θ : ℝ) (hθ : Real.sin (2 * m * θ) = 0) : Real.sin (4 * m * θ) = 0 := by
    rw [show 4 * m * θ = 2 * (2 * m * θ) by ring, Real.sin_two_mul, hθ, mul_zero, zero_mul]
  have h6 : 0 < 1 + b / m * Real.cos (2 * m * θ) := by
    have h7 : |b / m * Real.cos (2 * m * θ)| < 1 := by
      rw [abs_mul, abs_div, abs_of_pos hm]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans_lt
        ((div_lt_one hm).2 h4)
    linarith [(abs_lt.1 h7).1]
  have h7 := mul_ne_zero h6.ne' (hc β m i j θ (Nat.cast_pos.1 hm) hθ)
  rw [ripple, ripple, cos_two_mul_add_pi, h5 θ hθ, h5 _ ((sin_two_mul_add_pi m θ).trans hθ)]
  simpa [mul_add] using h7

/-- **Thin knots round the origin exist** for all words with `M` blocks, for each phase with which
the strands are in general position at the rational angles.  They also have the framed paths of
thin knots without the origin. -/
theorem AxisKnot.exists_isThin (hn : 0 < n) (hM : 0 < M) {δ : ℝ} (hδ : δ ∈ Icc (1 / 2) (3 / 2))
    (hg : ∀ (β : Blocks n) (x : ℚ), IsGeneralAt (β.radius δ) (β.height δ) (x * Real.pi)) :
    ∃ c b₀ : ℝ, ∀ b ≥ b₀, ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ β : Blocks n, β.IsClosed M → ∃ A : AxisKnot n (M * q), A.IsThin β q δ b c ε ∧
        IsClosure (BraidGroup.mk n (FreeGroup.mk β.reduceOption)) A.knot ∧
        HasMorseLinkChords A.knot 0 ∧
        HasSimpleLines (unitConormal A.knot ∪ unitFibre 0) ∧ (∀ s, ‖A.knot 0 s‖ < 2) ∧
        ∃ (γ : ℝ × ℝ → ℝ) (path : ∀ c, FramedPath A.knot A.coordinates.normal c),
          A.coordinates.IsFibreAngle (β.loopClass 2) γ ∧
          IsCutFraming (9 * Real.pi / (4 * (M * q : ℕ))) A.angle γ fun x =>
            (path (A.name x)).framedChord A.coordinates := by
  obtain ⟨c, b₀, h⟩ := exists_strands hM hδ hg
  have hfin : {β : Blocks n | β.length = M}.Finite := List.finite_length_eq _ M
  refine ⟨c, b₀, fun b hb => ?_⟩
  filter_upwards [h b hb, eventually_gt_atTop 0] with q hq hq0
  have hm : 0 < M * q := Nat.mul_pos hM hq0
  have h0 : Real.sin (2 * (M * q : ℕ) * (9 * Real.pi / (4 * (M * q : ℕ)))) ≠ 0 := by
    have h3 : ((M * q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have h4 : 2 * (M * q : ℕ) * (9 * Real.pi / (4 * (M * q : ℕ))) =
        Real.pi / 2 + (2 : ℕ) * (2 * Real.pi) := by
      field_simp
      norm_num
    rw [h4, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    exact one_ne_zero
  suffices h' : ∀ β ∈ {β : Blocks n | β.length = M}, ∀ᶠ ε : ℝ in 𝓝[>] 0, β.IsClosed M →
      ∃ A : AxisKnot n (M * q), A.IsThin β q δ b c ε ∧
        IsClosure (BraidGroup.mk n (FreeGroup.mk β.reduceOption)) A.knot ∧
        HasMorseLinkChords A.knot 0 ∧
        HasSimpleLines (unitConormal A.knot ∪ unitFibre 0) ∧ (∀ s, ‖A.knot 0 s‖ < 2) ∧
        ∃ (γ : ℝ × ℝ → ℝ) (path : ∀ c, FramedPath A.knot A.coordinates.normal c),
          A.coordinates.IsFibreAngle (β.loopClass 2) γ ∧
          IsCutFraming (9 * Real.pi / (4 * (M * q : ℕ))) A.angle γ fun x =>
            (path (A.name x)).framedChord A.coordinates by
    filter_upwards [(eventually_all_finite hfin).2 h'] with ε hε β hβ using hε β hβ.length_eq hβ
  intro β hβM
  refine eventually_imp_distrib_left.2 fun hβ => ?_
  obtain ⟨h1, h2, h3, hh⟩ := hq β hβM
  obtain rfl : β.length = M := hβM
  have hρ := hβ.sameCycle
  filter_upwards [self_mem_nhdsWithin, h1.exists_isNaming hm hρ (β.strandAt q),
    h1.exists_isAxisNaming hm hρ h2 h3 (β.strandAt q),
    eventually_exists_isFibreAngle h1.toIsConfLoop, h1.eventually_exists_framedPath hm h0,
    eventually_norm_lt h1.toIsConfLoop]
    with ε hε h4 h5 h6 h7 h8
  obtain ⟨K, hK⟩ :=
    exists_knot (confHomotopic_shrink h1.toIsConfLoop hε).symm.isConfLoop_right hρ ⟨0, hn⟩
  obtain ⟨N, hN⟩ := h4 K ⟨_, hK⟩
  obtain ⟨hpK, hl, N', hN'⟩ := h5 K ⟨_, hK⟩
  obtain ⟨ν, hν⟩ := exists_isSeifertNormal K
  obtain ⟨R, hR⟩ := hν.exists_isTorusFrame
  let S : LinkCoordinates K 0 := ⟨ν, hν, R, hR, hpK.1⟩
  obtain ⟨r', z', hh', hw⟩ := β.exists_readsOn hδ
  obtain ⟨Θ, hΘ, hΘ', hΘt⟩ := exists_covectorAngle (hh.symm.trans hh') hw hρ hε hK hν
  obtain ⟨κ, γ, hκ, hγ⟩ := h6 K 0 _ hK S Θ hΘ hΘ' _ hΘt
  obtain ⟨path, hpath⟩ := h7 K 0 _ hK _ N hN S Θ _ hΘ hΘ' hΘt κ γ hγ
  obtain ⟨coord, F, hcoord, hF, hF'⟩ := exists_isAxisFraming (S := S) hn hΘ hΘ' hΘt
    (9 * Real.pi / (4 * (β.length * q : ℕ)))
  have hκ' : β.loopClass 2 = κ := Int.ediv_eq_of_eq_mul_right two_ne_zero hκ.symm
  exact ⟨⟨K, S, Θ, N, N', coord, F⟩,
    ⟨hn, h1, h2, h3, hK, hN, hN', hΘ, hΘ', hΘt, hcoord, hF, hF'⟩,
    β.isClosure_of_isKnot hδ hρ hh hε ⟨_, hK⟩, hpK, hl, fun s => hK s ▸ h8 _ _, γ, path, hκ' ▸ hγ,
    hpath⟩

/-- Capping and cocapping operators for official data. -/
structure LinkCaps (K : SpaceKnot) (p : Space) (J : Phase → Phase →L[ℝ] Phase) where
  /-- The capping operators. -/
  cap : LinkChord K p → EndOperator
  /-- They are capping operators. -/
  isCapping : ∀ c, IsCapping J c (cap c)
  /-- The cocapping operators. -/
  cocap : AnyFromKnotChord K p → EndOperator
  /-- They are cocapping operators, coherent with the capping ones. -/
  isCocapping : ∀ c, IsCocapping J c.1 (cocap c) ∧ AreCoherent J c.1 (cap c.1) (cocap c)

namespace AxisKnot

/-- The choices of the triple, with the signs `σ`. -/
def choice (A : AxisKnot n m) (β : Blocks n) (σ : ZMod (2 * m) → Fin n → ℤˣ) : AxisChoice n m :=
  axisChoice β A.angle (fun s x => A.framing ((A.name (.a s x)).toLinkChord 0)) σ

variable {A : AxisKnot n m} {β : Blocks n} {δ b c ε : ℝ} (hA : A.IsThin β q δ b c ε)

/-- The names of the chords that enter in the triple. -/
def IsThin.names : AxisNames n m (PureChord A.knot 0 0) (PureChord A.knot 0 1)
    (ToKnotChord A.knot 0 0) (ToKnotChord A.knot 0 1) (FromKnotChord A.knot 0 1)
    (FromKnotChord A.knot 0 2) :=
  axisNames A.coordinates.ne hA.isNaming hA.isAxisNaming

/-- The official data of a regular structure, with these coordinates. -/
def IsThin.data {J : Phase → Phase →L[ℝ] Phase} (hJ : IsRegularLinkStructure A.knot 0 J)
    (C : LinkCaps A.knot 0 J) : LinkChoices A.knot where
  point := 0
  acs := J
  isRegular := hJ
  normal := A.coordinates.normal
  coord := A.coord
  isEndCoordinates := hA.isEndCoordinates
  cap := C.cap
  isCapping := C.isCapping
  cocap := C.cocap
  isCocapping := C.isCocapping

end AxisKnot

end KnotContact.Thin

end
