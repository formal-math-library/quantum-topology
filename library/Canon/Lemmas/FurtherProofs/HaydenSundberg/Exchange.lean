import Canon.Lemmas.FurtherProofs.HaydenSundberg.BoxPush
import Canon.Lemmas.FurtherProofs.HaydenSundberg.RadialPlane
import Canon.Lemmas.TopologicalFour.NullShrink

/-!
# Exchanging two compressing discs whose rims cross once

A compressing disc of a subset `F` of a space `M` is given by a tube: a homeomorphism `c` from
part of `ℝ⁴`, with coordinates `(z, v)` of `ℝ² × ℝ²` and the norm of the maximum in both planes,
such that the disc consists of the points `c (z, 0)` with `‖z‖ ≤ 1` and the tube meets `F` in the
strip `‖z‖ = 1`, `v.2 = 0` about the rim of the disc.  To compress `F` along the disc one cuts out
the part `|v.1| < ε` of the strip and glues in the two copies `v = (±ε, 0)` of the disc.

If the rims of two compressing discs cross once and the discs do not meet elsewhere, then the two
compressed sets differ by a homeomorphism of `M`.  Both are compared with the set in which `F` is
compressed along both discs and the square where the strips cross is put back: the product of one
of the discs with an interval is a ball, and part of its boundary is pushed across the ball to the
rest of the boundary.

* `compress`: the compressed set;
* `IsExchangePair`: two compressing discs whose rims cross once;
* `IsDiscTube.exists_width`: the width `ε` does not matter;
* `IsExchangePair.exists_homeomorph_compress`: the exchange.
-/

noncomputable section

open Set Filter Topology Metric

namespace FurtherProofs.HaydenSundberg

/-- The push of the model: with the disc `‖z‖ ≤ 1` as the base of a ball of height `|v.1| ≤ ε`, the
part of the side of the ball over the rim outside the gap `z.2 = -1`, `|z.1| < ε` is carried to the
rest of the boundary.  The rim outside the gap at greater heights and the half planes at the ends of
the gap are fixed. -/
theorem exists_rimPush {ε η : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) :
    ∃ g : (ℝ × ℝ) × ℝ × ℝ ≃ₜ (ℝ × ℝ) × ℝ × ℝ,
      (∀ p, g p ≠ p → ‖p.1‖ < 1 + η ∧ |p.2.1| < 2 * ε ∧ |p.2.2| < η) ∧
      ∀ p, ((‖(g p).1‖ = 1 ∧ ¬ ((g p).1.2 = -1 ∧ |(g p).1.1| < ε)) ∧ ε ≤ |(g p).2.1| ∧
            (g p).2.2 = 0 ∨
          ((g p).1.2 = -1 ∧ |(g p).1.1| < ε) ∧ |(g p).2.1| < ε ∧ (g p).2.2 = 0 ∨
          ‖(g p).1‖ ≤ 1 ∧ |(g p).2.1| = ε ∧ (g p).2.2 = 0 ∨
          ((g p).1.2 = -1 ∧ |(g p).1.1| = ε) ∧ 0 ≤ (g p).2.2) ↔
        ((‖p.1‖ = 1 ∧ ¬ (p.1.2 = -1 ∧ |p.1.1| < ε)) ∧ p.2.2 = 0 ∨
          (p.1.2 = -1 ∧ |p.1.1| = ε) ∧ 0 ≤ p.2.2) := by
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := exists_squareToGraph hε hε1
  obtain ⟨g, hg1, hg2⟩ := exists_boxPush hε hη
  set F : (ℝ × ℝ) × ℝ × ℝ ≃ₜ (ℝ × ℝ) × ℝ × ℝ := f.prodCongr (Homeomorph.refl _) with hF
  have hFp : ∀ p, F p = (f p.1, p.2) := fun p => rfl
  refine ⟨(F.trans g).trans F.symm, fun p hp => ?_, fun p => ?_⟩
  · have hne : g (F p) ≠ F p := fun h => hp (by
      change F.symm (g (F p)) = p
      rw [h, Homeomorph.symm_apply_apply])
    obtain ⟨a1, a2, a3, a4, a5⟩ := hg1 _ hne
    exact ⟨h5 η p.1 hη a1 a2 a3, a4, a5⟩
  · obtain ⟨q, hq⟩ : ∃ q, q = ((F.trans g).trans F.symm) p := ⟨_, rfl⟩
    have hq' : g (F p) = F q := by
      rw [hq]
      exact (Homeomorph.apply_symm_apply F _).symm
    have := hg2 (F p)
    rw [hq', hFp, hFp] at this
    dsimp only at this
    rw [← hq, ← h1, ← h1, ← h2, ← h3, ← h4, ← h4]
    simp only [and_assoc] at this ⊢
    exact this

variable {η : ℝ}

/-- The model of a tube of size `η`. -/
def tubeModel (η : ℝ) : Set ((ℝ × ℝ) × ℝ × ℝ) := closedBall 0 (1 + η) ×ˢ closedBall 0 η

/-- The points of the model of a tube. -/
theorem mem_tubeModel {p : (ℝ × ℝ) × ℝ × ℝ} : p ∈ tubeModel η ↔ ‖p.1‖ ≤ 1 + η ∧ ‖p.2‖ ≤ η := by
  rw [tubeModel, mem_prod, mem_closedBall_zero_iff, mem_closedBall_zero_iff]

/-- The model of a tube is compact. -/
theorem isCompact_tubeModel (η : ℝ) : IsCompact (tubeModel η) :=
  (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

/-- Thinner tubes are smaller. -/
theorem tubeModel_mono {δ : ℝ} (h : δ ≤ η) : tubeModel δ ⊆ tubeModel η :=
  prod_mono (closedBall_subset_closedBall (by linarith)) (closedBall_subset_closedBall h)

/-- The coordinates of the model with the third one at the end. -/
def widthLast : (ℝ × ℝ) × ℝ × ℝ ≃ₜ ((ℝ × ℝ) × ℝ) × ℝ where
  toFun p := ((p.1, p.2.2), p.2.1)
  invFun p := (p.1.1, p.2, p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The model homeomorphism that changes the width of a compression. -/
theorem exists_widthPush {ε ε' η : ℝ} (hε : 0 < ε) (hεη : ε < η) (hε' : 0 < ε') (hεη' : ε' < η) :
    ∃ g : (ℝ × ℝ) × ℝ × ℝ ≃ₜ (ℝ × ℝ) × ℝ × ℝ, (∀ p, p ∉ tubeModel η → g p = p) ∧
      (∀ p, (g p).1 = p.1 ∧ (g p).2.2 = p.2.2) ∧ ∀ p, ‖p.1‖ ≤ 1 → p.2.2 = 0 →
        (|(g p).2.1| = ε' ↔ |p.2.1| = ε) ∧ (|(g p).2.1| < ε' ↔ |p.2.1| < ε) := by
  have hη : 0 < η := hε.trans hεη
  set r : (ℝ × ℝ) × ℝ → ℝ := fun τ => max 0 (1 - max (‖τ.1‖ - 1) |τ.2| / η) with hr
  have hr0 : ∀ τ, 0 ≤ r τ := fun τ => le_max_left _ _
  have hr1 : ∀ τ, r τ ≤ 1 := fun τ => max_le zero_le_one (by
    have : 0 ≤ max (‖τ.1‖ - 1) |τ.2| / η := div_nonneg (le_max_of_le_right (abs_nonneg _)) hη.le
    linarith)
  have hmem : ∀ τ, ε + (ε' - ε) * r τ ∈ Ioo 0 η := fun τ => by
    convert (convex_Ioo 0 η) ⟨hε, hεη⟩ ⟨hε', hεη'⟩ (sub_nonneg.2 (hr1 τ)) (hr0 τ)
      (sub_add_cancel _ _) using 1
    rw [smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨P, hP1, hP2, hP3, hP4⟩ := exists_oddPush (η := η) (d := fun τ => (ε' - ε) * r τ)
    (by rw [hr]; fun_prop) hε hεη (fun τ => (hmem τ).1) (fun τ => (hmem τ).2)
  refine ⟨(widthLast.trans P).trans widthLast.symm, fun p hp => ?_, fun p => ?_, fun p h1 h2 => ?_⟩
  · have h3 : P (widthLast p) = widthLast p := hP4 _ (by
      have h4 : η ≤ max (‖p.1‖ - 1) |p.2.2| → (ε' - ε) * r (p.1, p.2.2) = 0 := fun h => by
        have h5 : r (p.1, p.2.2) = 0 := max_eq_left (sub_nonpos.2 ((one_le_div hη).2 h))
        rw [h5, mul_zero]
      rw [mem_tubeModel, not_and_or, not_le, not_le] at hp
      rcases hp with hp | hp
      · exact Or.inl (h4 (le_max_of_le_left (by linarith)))
      · rcases lt_max_iff.1 hp with hp | hp
        · exact Or.inr hp.le
        · exact Or.inl (h4 (le_max_of_le_right hp.le)))
    change widthLast.symm (P (widthLast p)) = p
    rw [h3, Homeomorph.symm_apply_apply]
  · have := hP1 (widthLast p)
    exact ⟨(congrArg Prod.fst this :), (congrArg Prod.snd this :)⟩
  · have h3 : r (widthLast p).1 = 1 := by
      change max 0 (1 - max (‖p.1‖ - 1) |p.2.2| / η) = 1
      rw [h2, abs_zero, max_eq_right (sub_nonpos.2 h1), zero_div, sub_zero,
        max_eq_right zero_le_one]
    have h4 := hP2 (widthLast p)
    have h5 := hP3 (widthLast p)
    rw [h3, mul_one, add_sub_cancel] at h4 h5
    exact ⟨h4, not_le.symm.trans ((not_congr h5).trans not_le)⟩

variable {M : Type*} [TopologicalSpace M]

/-- The strip of width `2 ε` about the rim of the disc `c (z, 0)`, `‖z‖ ≤ 1`, that is cut out of the
surface when the surface is compressed along the disc. -/
def rimStrip (c : (ℝ × ℝ) × ℝ × ℝ → M) (ε : ℝ) : Set M :=
  c '' {p | ‖p.1‖ = 1 ∧ |p.2.1| < ε ∧ p.2.2 = 0}

/-- The two parallel copies of the disc `c (z, 0)`, `‖z‖ ≤ 1`, that are glued in when a surface is
compressed along the disc. -/
def parallelDiscs (c : (ℝ × ℝ) × ℝ × ℝ → M) (ε : ℝ) : Set M :=
  c '' {p | ‖p.1‖ ≤ 1 ∧ |p.2.1| = ε ∧ p.2.2 = 0}

/-- The surface `F` compressed along the disc `c (z, 0)`, `‖z‖ ≤ 1`, with the width `2 ε`. -/
def compress (F : Set M) (c : (ℝ × ℝ) × ℝ × ℝ → M) (ε : ℝ) : Set M :=
  F \ rimStrip c ε ∪ parallelDiscs c ε

/-- The set `c (z, v)`, `‖z‖ ≤ 1 + η`, `‖v‖ ≤ η`, is a tube about the compressing disc `c (z, 0)`,
`‖z‖ ≤ 1`, of `F`: the map `c` is a homeomorphism near these points, and the tube meets `F` in the
strip `‖z‖ = 1`, `v.2 = 0` about the rim of the disc. -/
structure IsDiscTube (F : Set M) (c : OpenPartialHomeomorph ((ℝ × ℝ) × ℝ × ℝ) M) (η : ℝ) :
    Prop where
  /-- The tube lies in the domain of the homeomorphism. -/
  mem_source : ∀ p, ‖p.1‖ ≤ 1 + η → ‖p.2‖ ≤ η → p ∈ c.source
  /-- The tube meets `F` in the strip about the rim. -/
  mem_iff : ∀ p, ‖p.1‖ ≤ 1 + η → ‖p.2‖ ≤ η → (c p ∈ F ↔ ‖p.1‖ = 1 ∧ p.2.2 = 0)

/-- The change of coordinates between the tubes of two compressing discs whose rims cross in the
middle of their lower sides: along each rim the position on the rim and the distance from the
other rim are exchanged, and so are the depth in one disc and the distance from the other. -/
def exchangeCoord (p : (ℝ × ℝ) × ℝ × ℝ) : (ℝ × ℝ) × ℝ × ℝ :=
  ((p.2.1, p.2.2 - 1), p.1.1, p.1.2 + 1)

/-- The change of coordinates is an involution. -/
theorem exchangeCoord_exchangeCoord (p : (ℝ × ℝ) × ℝ × ℝ) :
    exchangeCoord (exchangeCoord p) = p := by
  simp [exchangeCoord]

/-- Two compressing discs of `F` with tubes of size `η`, whose rims cross once and which do not
meet elsewhere. -/
structure IsExchangePair (F : Set M) (c c' : OpenPartialHomeomorph ((ℝ × ℝ) × ℝ × ℝ) M) (η : ℝ) :
    Prop where
  /-- The size of the tubes is positive. -/
  pos : 0 < η
  /-- The tube of the first disc. -/
  left : IsDiscTube F c η
  /-- The tube of the second disc. -/
  right : IsDiscTube F c' η
  /-- The coordinates near the crossing. -/
  eq_exchangeCoord : ∀ p, |p.1.1| ≤ η → |p.1.2 + 1| ≤ η → ‖p.2‖ ≤ η → c p = c' (exchangeCoord p)
  /-- The discs meet only at the crossing. -/
  eq_of_eq : ∀ z z', ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 → c (z, 0) = c' (z', 0) → z = (0, -1)

/-- The strip about the rim lies in the tube. -/
theorem rimModel_subset {ε : ℝ} (hε : 0 ≤ ε) (h : ε ≤ η) :
    {p : (ℝ × ℝ) × ℝ × ℝ | ‖p.1‖ = 1 ∧ |p.2.1| < ε ∧ p.2.2 = 0} ⊆ tubeModel η := by
  rintro p ⟨h1, h2, h3⟩
  refine mem_tubeModel.2 ⟨by linarith, max_le (h2.le.trans h) ?_⟩
  rw [h3, norm_zero]
  exact hε.trans h

/-- The parallel copies of the disc lie in the tube. -/
theorem parallelModel_subset {ε : ℝ} (hε : 0 ≤ ε) (h : ε ≤ η) :
    {p : (ℝ × ℝ) × ℝ × ℝ | ‖p.1‖ ≤ 1 ∧ |p.2.1| = ε ∧ p.2.2 = 0} ⊆ tubeModel η := by
  rintro p ⟨h1, h2, h3⟩
  refine mem_tubeModel.2 ⟨by linarith, max_le (h2.le.trans h) ?_⟩
  rw [h3, norm_zero]
  exact hε.trans h

variable {F : Set M} {c c' : OpenPartialHomeomorph ((ℝ × ℝ) × ℝ × ℝ) M}

/-- The roles of the discs can be exchanged. -/
theorem IsExchangePair.symm (h : IsExchangePair F c c' η) : IsExchangePair F c' c η where
  pos := h.pos
  left := h.right
  right := h.left
  eq_exchangeCoord p h1 h2 h3 := by
    have h4 := max_le_iff.1 h3
    have := h.eq_exchangeCoord (exchangeCoord p) h4.1
      (by simpa [exchangeCoord] using h4.2) (max_le h1 h2)
    rw [exchangeCoord_exchangeCoord] at this
    exact this.symm
  eq_of_eq z z' hz hz' hzz' := by
    have h1 := h.eq_of_eq z' z hz' hz hzz'.symm
    have h2 := h.eq_exchangeCoord ((0, -1), 0) (by simpa using h.pos.le) (by simpa using h.pos.le)
      (by simpa using h.pos.le)
    rw [← h1, ← hzz'] at h2
    have h3 : ((z, 0) : (ℝ × ℝ) × ℝ × ℝ) = exchangeCoord (z', 0) :=
      c'.injOn (h.right.mem_source _ (by linarith [h.pos]) (by simpa using h.pos.le))
        (h.right.mem_source _ (by simp [exchangeCoord, Prod.norm_def]; linarith [h.pos])
          (by simp [exchangeCoord, h1]; exact h.pos.le)) h2
    rw [h1] at h3
    simpa [exchangeCoord] using congrArg Prod.fst h3

/-- Thin tubes of the two discs overlap only near the crossing, where the change of coordinates
compares them. -/
theorem IsExchangePair.exists_tubeModel [T2Space M] (h : IsExchangePair F c c' η) :
    ∃ δ > 0, δ ≤ η ∧ δ < 1 ∧
      ∀ p ∈ tubeModel δ, ∀ p' ∈ tubeModel δ, c p = c' p' → p' = exchangeCoord p := by
  have hc : ContinuousOn c (tubeModel η) := c.continuousOn.mono fun p hp =>
    h.left.mem_source p (mem_tubeModel.1 hp).1 (mem_tubeModel.1 hp).2
  have hc' : ContinuousOn c' (tubeModel η) := c'.continuousOn.mono fun p hp =>
    h.right.mem_source p (mem_tubeModel.1 hp).1 (mem_tubeModel.1 hp).2
  set T : Set (((ℝ × ℝ) × ℝ × ℝ) × ((ℝ × ℝ) × ℝ × ℝ)) :=
    {x | x ∈ tubeModel η ×ˢ tubeModel η ∧ (c x.1, c' x.2) ∈ diagonal M} ∩
      {x | η ≤ max |x.1.1.1| |x.1.1.2 + 1|} with hT
  have hTc : IsCompact T := by
    refine IsCompact.inter_right ?_ (isClosed_le continuous_const (by fun_prop))
    refine ((isCompact_tubeModel η).prod (isCompact_tubeModel η)).of_isClosed_subset ?_
      fun x hx => hx.1
    exact ContinuousOn.preimage_isClosed_of_isClosed
      ((hc.comp continuousOn_fst fun x hx => hx.1).prodMk
        (hc'.comp continuousOn_snd fun x hx => hx.2))
      ((isCompact_tubeModel η).isClosed.prod (isCompact_tubeModel η).isClosed) isClosed_diagonal
  set f : (((ℝ × ℝ) × ℝ × ℝ) × ((ℝ × ℝ) × ℝ × ℝ)) → ℝ := fun x =>
    max (max (‖x.1.1‖ - 1) ‖x.1.2‖) (max (‖x.2.1‖ - 1) ‖x.2.2‖) with hf
  have hfc : Continuous f := by
    rw [hf]
    fun_prop
  obtain ⟨δ, hδ, hδT⟩ := hTc.exists_forall_le' (a := 0) hfc.continuousOn fun x hx => by
    by_contra hn
    rw [not_lt, hf, max_le_iff, max_le_iff, max_le_iff] at hn
    obtain ⟨⟨-, hx3⟩, hx4⟩ := hx
    obtain ⟨⟨z, v⟩, z', v'⟩ := x
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hn
    have hv : v = 0 := norm_le_zero_iff.1 h2
    have hv' : v' = 0 := norm_le_zero_iff.1 h4
    subst hv hv'
    have h5 := h.eq_of_eq z z' (sub_nonpos.1 h1) (sub_nonpos.1 h3) hx3
    subst h5
    have h6 : η ≤ max |(0 : ℝ)| |-1 + 1| := hx4
    rw [neg_add_cancel, abs_zero, max_self] at h6
    exact h.pos.not_ge h6
  refine ⟨min (δ / 2) (min η (1 / 2)), by have := h.pos; positivity,
    (min_le_right _ _).trans (min_le_left _ _),
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num),
    fun p hp p' hp' hpp => ?_⟩
  have h1 := tubeModel_mono ((min_le_right _ _).trans (min_le_left _ _)) hp
  have h1' := tubeModel_mono ((min_le_right _ _).trans (min_le_left _ _)) hp'
  have h2 := mem_tubeModel.1 (tubeModel_mono (min_le_left _ _) hp)
  have h2' := mem_tubeModel.1 (tubeModel_mono (min_le_left _ _) hp')
  have h3 : max |p.1.1| |p.1.2 + 1| < η := by
    by_contra hn
    have h4 := hδT (p, p') ⟨⟨⟨h1, h1'⟩, hpp⟩, not_lt.1 hn⟩
    have h5 : f (p, p') ≤ δ / 2 := max_le (max_le (by linarith [h2.1]) h2.2)
      (max_le (by linarith [h2'.1]) h2'.2)
    linarith
  have h4 := h.eq_exchangeCoord p (le_of_lt ((le_max_left _ _).trans_lt h3))
    (le_of_lt ((le_max_right _ _).trans_lt h3)) (mem_tubeModel.1 h1).2
  have h5 := max_le_iff.1 (mem_tubeModel.1 h1).2
  refine c'.injOn (h.right.mem_source _ (mem_tubeModel.1 h1').1 (mem_tubeModel.1 h1').2)
    (h.right.mem_source _ ?_ h3.le) (hpp.symm.trans h4)
  refine max_le (h5.1.trans (by linarith)) ?_
  have h6 := abs_le.1 h5.2
  change |p.2.2 - 1| ≤ 1 + η
  exact abs_le.2 ⟨by linarith [h6.1], by linarith [h6.2, h.pos]⟩

/-- The surface `F` compressed along both of two discs whose rims cross, with the square in which
the strips about the rims cross put back. -/
def compressBoth (F : Set M) (c c' : (ℝ × ℝ) × ℝ × ℝ → M) (ε : ℝ) : Set M :=
  F \ (rimStrip c ε ∪ rimStrip c' ε) ∪ rimStrip c ε ∩ rimStrip c' ε ∪
    (parallelDiscs c ε ∪ parallelDiscs c' ε)

omit [TopologicalSpace M] in
/-- The discs play the same part in `compressBoth`. -/
theorem compressBoth_comm (F : Set M) (c c' : (ℝ × ℝ) × ℝ × ℝ → M) (ε : ℝ) :
    compressBoth F c c' ε = compressBoth F c' c ε := by
  rw [compressBoth, compressBoth, union_comm (rimStrip c ε), inter_comm (rimStrip c ε),
    union_comm (parallelDiscs c ε)]

/-- The pieces of `compressBoth` in the coordinates of one tube. -/
theorem pieces_iff {N W G V S Q : Prop} (h : G → N) :
    ((N ∧ W) ∧ ¬ (G ∧ W ∨ N ∧ V ∧ W) ∨ (G ∧ W) ∧ N ∧ V ∧ W) ∨ S ∨ Q ↔
      (N ∧ ¬ G) ∧ ¬ V ∧ W ∨ G ∧ V ∧ W ∨ Q ∨ S := by
  by_cases hG : G
  · simp only [hG, h hG]
    tauto
  · simp only [hG]
    tauto

/-- The surface compressed along one of two discs whose rims cross once is carried to the surface
compressed along both by a homeomorphism supported near the other disc. -/
theorem IsExchangePair.exists_compressBoth [T2Space M] (h : IsExchangePair F c c' η) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ → ∃ H : M ≃ₜ M,
      (∀ x, H x ∈ compressBoth F c c' ε ↔ x ∈ compress F c ε) ∧
      ∀ x, x ∉ c' '' tubeModel η → H x = x := by
  obtain ⟨δ, hδ, hδη, hδ1, hthin⟩ := h.exists_tubeModel
  refine ⟨δ / 2, half_pos hδ, fun ε hε hεδ => ?_⟩
  obtain ⟨g, hg1, hg2⟩ := exists_rimPush (ε := ε) (η := δ) hε (by linarith) hδ
  have hgfix : ∀ p, p ∉ tubeModel δ → g p = p := fun p hp => by
    by_contra hne
    obtain ⟨h1, h2, h3⟩ := hg1 p hne
    exact hp (mem_tubeModel.2 ⟨h1.le, max_le (h2.le.trans (by linarith)) h3.le⟩)
  have hsrc : ∀ p ∈ tubeModel δ, p ∈ c'.source := fun p hp =>
    have := mem_tubeModel.1 (tubeModel_mono hδη hp)
    h.right.mem_source p this.1 this.2
  obtain ⟨H, hH1, hH2⟩ := TopologicalFour.exists_homeomorph_extend c'.symm g (isCompact_tubeModel δ)
    hsrc hgfix
  rw [OpenPartialHomeomorph.symm_symm] at hH1 hH2
  -- the pieces of the sets in the coordinates of the second tube
  have e1 : ∀ p ∈ tubeModel δ, (c' p ∈ F ↔ ‖p.1‖ = 1 ∧ p.2.2 = 0) := fun p hp =>
    have := mem_tubeModel.1 (tubeModel_mono hδη hp)
    h.right.mem_iff p this.1 this.2
  have hS1 := rimModel_subset hε.le (show ε ≤ δ by linarith)
  have hS2 := parallelModel_subset hε.le (show ε ≤ δ by linarith)
  have hinj : InjOn c' (tubeModel δ) := c'.injOn.mono hsrc
  have e2 : ∀ p ∈ tubeModel δ, (c' p ∈ rimStrip c' ε ↔ ‖p.1‖ = 1 ∧ |p.2.1| < ε ∧ p.2.2 = 0) :=
    fun p hp => hinj.mem_image_iff hS1 hp
  have e3 : ∀ p ∈ tubeModel δ,
      (c' p ∈ parallelDiscs c' ε ↔ ‖p.1‖ ≤ 1 ∧ |p.2.1| = ε ∧ p.2.2 = 0) :=
    fun p hp => hinj.mem_image_iff hS2 hp
  have hcoord : ∀ p ∈ tubeModel δ, p.1.2 = -1 → |p.1.1| ≤ ε → c (exchangeCoord p) = c' p := by
    intro p hp h1 h2
    have h3 := max_le_iff.1 (mem_tubeModel.1 (tubeModel_mono hδη hp)).2
    have h4 := h.eq_exchangeCoord (exchangeCoord p) h3.1
      (by simpa [exchangeCoord] using h3.2) (max_le (h2.trans (by linarith)) (by
        change |p.1.2 + 1| ≤ η
        rw [h1, neg_add_cancel, abs_zero]
        exact h.pos.le))
    rwa [exchangeCoord_exchangeCoord] at h4
  have e4 : ∀ p ∈ tubeModel δ, (c' p ∈ rimStrip c ε ↔ (p.1.2 = -1 ∧ |p.1.1| < ε) ∧ p.2.2 = 0) := by
    intro p hp
    have h0 := max_le_iff.1 (mem_tubeModel.1 hp).2
    constructor
    · rintro ⟨q, hq, hqp⟩
      have h1 := hthin q (hS1 hq) p hp hqp
      subst h1
      obtain ⟨h2, h3, h4⟩ := hq
      refine ⟨⟨by simp [exchangeCoord, h4], h3⟩, ?_⟩
      have h5 : |q.1.1| ≤ δ := h0.1
      have h6 := abs_le.1 (show |q.1.2 + 1| ≤ δ from h0.2)
      have h7 : |q.1.2| = 1 := by
        rcases max_choice |q.1.1| |q.1.2| with h | h
        · have := h.symm.trans h2
          linarith
        · exact h.symm.trans h2
      change q.1.2 + 1 = 0
      rcases eq_or_eq_neg_of_abs_eq h7 with h | h <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨exchangeCoord p, ⟨?_, h2, ?_⟩, hcoord p hp h1 h2.le⟩
      · have h4 : |p.2.1| ≤ δ := h0.1
        change max |p.2.1| |p.2.2 - 1| = 1
        rw [h3, zero_sub, abs_neg, abs_one]
        exact max_eq_right (by linarith)
      · change p.1.2 + 1 = 0
        rw [h1, neg_add_cancel]
  have e5 : ∀ p ∈ tubeModel δ,
      (c' p ∈ parallelDiscs c ε ↔ (p.1.2 = -1 ∧ |p.1.1| = ε) ∧ 0 ≤ p.2.2) := by
    intro p hp
    have h0 := max_le_iff.1 (mem_tubeModel.1 hp).2
    constructor
    · rintro ⟨q, hq, hqp⟩
      have h1 := hthin q (hS2 hq) p hp hqp
      subst h1
      obtain ⟨h2, h3, h4⟩ := hq
      refine ⟨⟨by simp [exchangeCoord, h4], h3⟩, ?_⟩
      have h5 := abs_le.1 ((le_max_right _ _).trans h2 : |q.1.2| ≤ 1)
      change 0 ≤ q.1.2 + 1
      linarith [h5.1]
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨exchangeCoord p, ⟨?_, h2, ?_⟩, hcoord p hp h1 h2.le⟩
      · have h4 : |p.2.1| ≤ δ := h0.1
        have h5 : |p.2.2| ≤ δ := h0.2
        rw [abs_of_nonneg h3] at h5
        exact max_le (h4.trans hδ1.le) (abs_le.2 ⟨by change -1 ≤ p.2.2 - 1; linarith,
          by change p.2.2 - 1 ≤ 1; linarith⟩)
      · change p.1.2 + 1 = 0
        rw [h1, neg_add_cancel]
  have hgap : ∀ z : ℝ × ℝ, z.2 = -1 → |z.1| < ε → ‖z‖ = 1 := fun z h1 h2 => by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, h1, abs_neg, abs_one]
    exact max_eq_right (by linarith)
  refine ⟨H, fun x => ?_, fun x hx => hH2 x fun hx' => hx (image_mono (tubeModel_mono hδη) hx')⟩
  by_cases hx : x ∈ c' '' tubeModel δ
  · obtain ⟨p, hp, rfl⟩ := hx
    have h1 : H (c' p) = c' (g p) := by
      rw [hH1 _ (c'.map_source (hsrc p hp)), c'.left_inv (hsrc p hp)]
    have hgp : g p ∈ tubeModel δ := TopologicalFour.apply_mem_of_fixed_outside g hgfix hp
    have h3 := hgap (g p).1
    rw [h1]
    refine Iff.trans ?_ ((hg2 p).trans ?_)
    · rw [compressBoth, mem_union, mem_union, mem_union, Set.mem_sdiff, mem_union, mem_inter_iff,
        e1 _ hgp, e2 _ hgp, e3 _ hgp, e4 _ hgp, e5 _ hgp, ← not_lt (b := ε)]
      exact pieces_iff fun h => h3 h.1 h.2
    · rw [compress, mem_union, Set.mem_sdiff, e1 _ hp, e4 _ hp, e5 _ hp]
      exact or_congr ⟨fun h => ⟨⟨h.1.1, h.2⟩, fun h' => h.1.2 h'.1⟩,
        fun h => ⟨⟨h.1.1, fun h' => h.2 ⟨h', h.1.2⟩⟩, h.1.2⟩⟩ Iff.rfl
  · have h1 : x ∉ rimStrip c' ε := fun h => hx (image_mono hS1 h)
    have h2 : x ∉ parallelDiscs c' ε := fun h => hx (image_mono hS2 h)
    rw [hH2 x hx]
    simp [compressBoth, compress, h1, h2]

/-- The compressed surface in the coordinates of the tube. -/
theorem IsDiscTube.mem_compress_iff (h : IsDiscTube F c η) {ε : ℝ} (hε : 0 ≤ ε) (hεη : ε ≤ η)
    {p : (ℝ × ℝ) × ℝ × ℝ} (hp : p ∈ tubeModel η) : c p ∈ compress F c ε ↔
      ‖p.1‖ = 1 ∧ p.2.2 = 0 ∧ ¬ |p.2.1| < ε ∨ ‖p.1‖ ≤ 1 ∧ |p.2.1| = ε ∧ p.2.2 = 0 := by
  have hinj : InjOn c (tubeModel η) := c.injOn.mono fun p hp =>
    h.mem_source p (mem_tubeModel.1 hp).1 (mem_tubeModel.1 hp).2
  rw [compress, mem_union, Set.mem_sdiff, rimStrip, parallelDiscs,
    hinj.mem_image_iff (rimModel_subset hε hεη) hp,
    hinj.mem_image_iff (parallelModel_subset hε hεη) hp,
    h.mem_iff p (mem_tubeModel.1 hp).1 (mem_tubeModel.1 hp).2]
  refine or_congr ?_ Iff.rfl
  exact ⟨fun h => ⟨h.1.1, h.1.2, fun h' => h.2 ⟨h.1.1, h', h.1.2⟩⟩,
    fun h => ⟨⟨h.1, h.2.1⟩, fun h' => h.2.2 h'.2.1⟩⟩

/-- The width of a compression does not matter: a homeomorphism supported in the tube changes it. -/
theorem IsDiscTube.exists_width [T2Space M] (h : IsDiscTube F c η) {ε ε' : ℝ} (hε : 0 < ε)
    (hεη : ε < η) (hε' : 0 < ε') (hεη' : ε' < η) : ∃ H : M ≃ₜ M,
      (∀ x, H x ∈ compress F c ε' ↔ x ∈ compress F c ε) ∧
      ∀ x, x ∉ c '' tubeModel η → H x = x := by
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_widthPush hε hεη hε' hεη'
  have hsrc : ∀ p ∈ tubeModel η, p ∈ c.source := fun p hp =>
    h.mem_source p (mem_tubeModel.1 hp).1 (mem_tubeModel.1 hp).2
  obtain ⟨H, hH1, hH2⟩ := TopologicalFour.exists_homeomorph_extend c.symm g (isCompact_tubeModel η)
    hsrc hg1
  rw [OpenPartialHomeomorph.symm_symm] at hH1 hH2
  refine ⟨H, fun x => ?_, hH2⟩
  by_cases hx : x ∈ c '' tubeModel η
  · obtain ⟨p, hp, rfl⟩ := hx
    have h1 : H (c p) = c (g p) := by
      rw [hH1 _ (c.map_source (hsrc p hp)), c.left_inv (hsrc p hp)]
    have hgp : g p ∈ tubeModel η := TopologicalFour.apply_mem_of_fixed_outside g hg1 hp
    rw [h1, h.mem_compress_iff hε'.le hεη'.le hgp, h.mem_compress_iff hε.le hεη.le hp,
      (hg2 p).1, (hg2 p).2]
    constructor
    · rintro (⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩)
      · exact Or.inl ⟨h2, h3, (not_congr (hg3 p h2.le h3).2).1 h4⟩
      · exact Or.inr ⟨h2, (hg3 p h2 h4).1.1 h3, h4⟩
    · rintro (⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩)
      · exact Or.inl ⟨h2, h3, (not_congr (hg3 p h2.le h3).2).2 h4⟩
      · exact Or.inr ⟨h2, (hg3 p h2 h4).1.2 h3, h4⟩
  · have h1 : x ∉ rimStrip c ε := fun h => hx (image_mono (rimModel_subset hε.le hεη.le) h)
    have h2 : x ∉ parallelDiscs c ε := fun h =>
      hx (image_mono (parallelModel_subset hε.le hεη.le) h)
    have h3 : x ∉ rimStrip c ε' := fun h => hx (image_mono (rimModel_subset hε'.le hεη'.le) h)
    have h4 : x ∉ parallelDiscs c ε' := fun h =>
      hx (image_mono (parallelModel_subset hε'.le hεη'.le) h)
    rw [hH2 x hx]
    simp [compress, h1, h2, h3, h4]

/-- The exchange of compressing discs: if the rims of two compressing discs of `F` cross once and
the discs do not meet elsewhere, then a homeomorphism supported in the tubes of the discs carries
the surface compressed along one of them to the surface compressed along the other. -/
theorem IsExchangePair.exists_homeomorph_compress [T2Space M] (h : IsExchangePair F c c' η)
    {ε ε' : ℝ} (hε : 0 < ε) (hεη : ε < η) (hε' : 0 < ε') (hεη' : ε' < η) : ∃ H : M ≃ₜ M,
      H '' compress F c ε = compress F c' ε' ∧
      ∀ x, x ∉ c '' tubeModel η → x ∉ c' '' tubeModel η → H x = x := by
  obtain ⟨δ, hδ, h1⟩ := h.exists_compressBoth
  obtain ⟨δ', hδ', h1'⟩ := h.symm.exists_compressBoth
  obtain ⟨κ, hκ, hκm⟩ := exists_between (lt_min h.pos (lt_min hδ hδ'))
  rw [lt_min_iff, lt_min_iff] at hκm
  obtain ⟨A, hA, hA'⟩ := h.left.exists_width hε hεη hκ hκm.1
  obtain ⟨B, hB, hB'⟩ := h1 κ hκ hκm.2.1
  obtain ⟨C, hC, hC'⟩ := h1' κ hκ hκm.2.2
  obtain ⟨D, hD, hD'⟩ := h.right.exists_width hκ hκm.1 hε' hεη'
  refine ⟨((A.trans B).trans C.symm).trans D, ?_, fun x hx hx' => ?_⟩
  · ext y
    obtain ⟨x, rfl⟩ := (((A.trans B).trans C.symm).trans D).surjective y
    rw [(((A.trans B).trans C.symm).trans D).injective.mem_set_image]
    change _ ↔ D (C.symm (B (A x))) ∈ _
    rw [hD, ← hC, C.apply_symm_apply, compressBoth_comm, hB, hA]
  · change D (C.symm (B (A x))) = x
    have h2 : C.symm x = x := C.injective (by rw [C.apply_symm_apply, hC' x hx])
    rw [hA' x hx, hB' x hx', h2, hD' x hx']

end FurtherProofs.HaydenSundberg
