/-
Charts of the front boundary along a cable that runs through a 1-handle.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherNotions.KirbySteps.ChartIsotopy
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Point

/-!
# Cables through a 1-handle

A cable that runs through a 1-handle is drawn in space as two pieces, one at each foot.  Both are
parametrised by the points `(x, t)` with `x` in a plane domain and `-l < t < h`; near the feet, for
`|t| < l`, the point `(x, t)` of the one piece is identified with the point `(x, -t)` of the other.
So together they are a chart of the front boundary, with `-h < t < h`, and every family of
diffeomorphisms with compact support in it moves framed links by isotopies.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Region.IsCable R O l h ℓ`: the maps `ℓ b` parametrise the two
  pieces of a cable.
* `FurtherNotions.RelativeHandlebody.Region.cableChart`: the chart of the front boundary.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.IsCable.exists_isotopicB`: a framed link may be moved by a
  family of diffeomorphisms of the cable.
-/

open Set Function Manifold Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Region

variable {R : Region} {O : Set (ℝ × ℝ)} {l h : ℝ} {ℓ : Bool → (ℝ × ℝ) × ℝ → Space}

/-- The maps `ℓ b` parametrise the two pieces of a cable that runs through a 1-handle. -/
structure IsCable (R : Region) (O : Set (ℝ × ℝ)) (l h : ℝ) (ℓ : Bool → (ℝ × ℝ) × ℝ → Space) :
    Prop where
  isOpen : IsOpen O
  pos : 0 < l
  le : l ≤ h
  contDiffOn : ∀ b, ContDiffOn ℝ ∞ (ℓ b) (O ×ˢ Ioo (-l) h)
  bijective_fderiv : ∀ b, ∀ q ∈ O ×ˢ Ioo (-l) h, Bijective (fderiv ℝ (ℓ b) q)
  mem_outside : ∀ b, ∀ q ∈ O ×ˢ Ioo (-l) h, ℓ b q ∈ R.outside
  injective : ∀ b c, ∀ q ∈ O ×ˢ Ioo (-l) h, ∀ q' ∈ O ×ˢ Ioo (-l) h, ℓ b q = ℓ c q' →
    b = c ∧ q = q'
  rel_iff : ∀ b, ∀ q ∈ O ×ˢ Ioo (-l) h, ∀ p, R.Rel (ℓ b q) p ↔
    p = ℓ b q ∨ q.2 < l ∧ p = ℓ (!b) (q.1, -q.2)

/-- The coordinate of a cable that belongs to the point `q` of the piece at the foot `b`. -/
def cableTurn : Bool → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ
  | false, q => q
  | true, q => (q.1, -q.2)

variable (x₀ : R.Front)

/-- The chart of the front boundary along a cable. -/
def cableChart (ℓ : Bool → (ℝ × ℝ) × ℝ → Space) (q : (ℝ × ℝ) × ℝ) : R.Front :=
  if 0 ≤ q.2 then R.point x₀ (ℓ false q) else R.point x₀ (ℓ true (q.1, -q.2))

/-- The change between the coordinates of a piece and those of the cable is smooth. -/
theorem contDiff_cableTurn (b : Bool) : ContDiff ℝ ∞ (cableTurn b) := by
  cases b
  · exact contDiff_id
  · exact contDiff_fst.prodMk contDiff_snd.neg

/-- The change between the coordinates of a piece and those of the cable is its own inverse. -/
theorem cableTurn_cableTurn (b : Bool) (q : (ℝ × ℝ) × ℝ) : cableTurn b (cableTurn b q) = q := by
  cases b
  · rfl
  · exact Prod.ext rfl (neg_neg q.2)

namespace IsCable

variable (hℓ : R.IsCable O l h ℓ) {q q' : (ℝ × ℝ) × ℝ}

include hℓ

/-- The domain of the coordinates of a piece is open. -/
theorem isOpen_prod : IsOpen (O ×ˢ Ioo (-l) h) :=
  hℓ.isOpen.prod isOpen_Ioo

/-- Where the two pieces are identified, the opposite coordinates belong to the domain, too. -/
theorem neg_mem (hq : q ∈ O ×ˢ Ioo (-l) h) (hq' : q.2 < l) : (q.1, -q.2) ∈ O ×ˢ Ioo (-l) h :=
  ⟨hq.1, neg_lt_neg hq', by linarith [hℓ.le, hq.2.1]⟩

/-- The chart of the cable takes the coordinates of a point of a piece to this point of the front
boundary. -/
theorem cableChart_cableTurn (b : Bool) (hq : q ∈ O ×ˢ Ioo (-l) h) :
    R.cableChart x₀ ℓ (cableTurn b q) = R.point x₀ (ℓ b q) := by
  have key : ∀ c, q.2 ≤ 0 → R.point x₀ (ℓ (!c) (q.1, -q.2)) = R.point x₀ (ℓ c q) := fun c h0 => by
    have hl : q.2 < l := h0.trans_lt hℓ.pos
    exact ((point_eq_point_iff (hℓ.mem_outside _ _ hq) (hℓ.mem_outside _ _ (hℓ.neg_mem hq hl))).2
      ((hℓ.rel_iff c _ hq _).2 (Or.inr ⟨hl, rfl⟩))).symm
  rw [cableChart]
  cases b <;> split_ifs with h0
  · rfl
  · exact key false (not_le.1 h0).le
  · exact key true (neg_nonneg.1 h0)
  · exact congrArg (fun q => R.point x₀ (ℓ true q)) (cableTurn_cableTurn true q)

/-- The coordinates of the points of a piece belong to the domain of the cable. -/
theorem cableTurn_mem (b : Bool) (hq : q ∈ O ×ˢ Ioo (-l) h) :
    cableTurn b q ∈ O ×ˢ Ioo (-h) h := by
  cases b
  · exact ⟨hq.1, (neg_le_neg hℓ.le).trans_lt hq.2.1, hq.2.2⟩
  · exact ⟨hq.1, neg_lt_neg hq.2.2, (neg_lt.1 hq.2.1).trans_le hℓ.le⟩

/-- Every point of the domain of the cable comes from one of the two pieces. -/
theorem exists_eq_cableTurn (hq : q ∈ O ×ˢ Ioo (-h) h) :
    ∃ b, cableTurn b q ∈ O ×ˢ Ioo (-l) h := by
  rcases lt_or_ge (-l) q.2 with h0 | h0
  · exact ⟨false, hq.1, h0, hq.2.2⟩
  · exact ⟨true, hq.1, by
      show -l < -q.2
      linarith [hℓ.pos], by
      show -q.2 < h
      linarith [hq.2.1]⟩

/-- Each piece is a local diffeomorphism into the front boundary. -/
theorem isLocalDiffeomorphAt_point_comp (b : Bool) (hq : q ∈ O ×ˢ Ioo (-l) h) :
    IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) ∞ (fun q => R.point x₀ (ℓ b q)) q := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) ∞ (ℓ b) q :=
    isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      ((hℓ.isOpen_prod.eventually_mem hq).mono fun y hy =>
        (hℓ.contDiffOn b).contDiffAt (hℓ.isOpen_prod.mem_nhds hy))
      (((hℓ.contDiffOn b).contDiffAt (hℓ.isOpen_prod.mem_nhds hq)).differentiableAt hn).hasFDerivAt
      (hℓ.bijective_fderiv b q hq)
  exact IsLocalDiffeomorphAt.comp (𝓡 3) _ h1
    (Region.isLocalDiffeomorphAt_point (hℓ.mem_outside b q hq))

/-- The chart of the cable is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_cableChart (hq : q ∈ O ×ˢ Ioo (-h) h) :
    IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) ∞ (R.cableChart x₀ ℓ) q := by
  obtain ⟨b, hb⟩ := hℓ.exists_eq_cableTurn hq
  let e : ((ℝ × ℝ) × ℝ) ≃ₘ^∞⟮𝓘(ℝ, (ℝ × ℝ) × ℝ), 𝓘(ℝ, (ℝ × ℝ) × ℝ)⟯ ((ℝ × ℝ) × ℝ) :=
    { toFun := cableTurn b
      invFun := cableTurn b
      left_inv := cableTurn_cableTurn b
      right_inv := cableTurn_cableTurn b
      contMDiff_toFun := (contDiff_cableTurn b).contMDiff
      contMDiff_invFun := (contDiff_cableTurn b).contMDiff }
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp (𝓡 3) _
    (e.isLocalDiffeomorph q) (hℓ.isLocalDiffeomorphAt_point_comp x₀ b hb)) ?_
  filter_upwards [(contDiff_cableTurn b).continuous.continuousAt.preimage_mem_nhds
    (hℓ.isOpen_prod.mem_nhds hb)] with y hy
  have := hℓ.cableChart_cableTurn x₀ b hy
  rw [cableTurn_cableTurn] at this
  exact this.symm

/-- The chart of the cable is injective. -/
theorem injOn_cableChart : InjOn (R.cableChart x₀ ℓ) (O ×ˢ Ioo (-h) h) := by
  intro q hq q' hq' e
  obtain ⟨b, hb⟩ := hℓ.exists_eq_cableTurn hq
  obtain ⟨c, hc⟩ := hℓ.exists_eq_cableTurn hq'
  rw [← cableTurn_cableTurn b q, ← cableTurn_cableTurn c q', hℓ.cableChart_cableTurn x₀ b hb,
    hℓ.cableChart_cableTurn x₀ c hc, point_eq_point_iff (hℓ.mem_outside b _ hb)
      (hℓ.mem_outside c _ hc), hℓ.rel_iff b _ hb] at e
  rw [← cableTurn_cableTurn b q, ← cableTurn_cableTurn c q']
  obtain e | ⟨h1, e⟩ := e
  · obtain ⟨rfl, e⟩ := hℓ.injective c b _ hc _ hb e
    rw [e]
  · obtain ⟨rfl, e⟩ := hℓ.injective c (!b) _ hc _ (hℓ.neg_mem hb h1) e
    rw [e]
    cases b
    · exact (cableTurn_cableTurn true _).symm
    · rfl

/-- **Isotopies along a cable.**  A framed link may be moved by a family of diffeomorphisms with
compact support in a cable. -/
theorem exists_isotopicB {Θ : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}
    (hΘ : IsSupportedFamily (O ×ˢ Ioo (-h) h) Θ) (L : FramedLink (𝓡 3) R.Front) :
    ∃ L' : FramedLink (𝓡 3) R.Front, L.IsotopicB L' ∧
      (∀ b c, ∀ q ∈ O ×ˢ Ioo (-l) h, ∀ q' ∈ O ×ˢ Ioo (-l) h,
        Θ 1 (cableTurn b q) = cableTurn c q' → (ℓ c q' ∈ R.trace L' ↔ ℓ b q ∈ R.trace L)) ∧
      ∀ p, (∀ b, p ∉ ℓ b '' (O ×ˢ Ioo (-l) h)) → (p ∈ R.trace L' ↔ p ∈ R.trace L) := by
  rcases isEmpty_or_nonempty R.Front with he | ⟨⟨x₀⟩⟩
  · exact ⟨L, .refl _, fun b _ q hq => (he.false (R.toFront ⟨_, hℓ.mem_outside b q hq⟩)).elim,
      fun _ _ => Iff.rfl⟩
  obtain ⟨L', h1, h2, h3⟩ := exists_isotopicB_of_isSupportedFamily hΘ
    (hℓ.isOpen.prod isOpen_Ioo) (fun q hq => hℓ.isLocalDiffeomorphAt_cableChart x₀ hq)
    (hℓ.injOn_cableChart x₀) L
  have key : ∀ (N : FramedLink (𝓡 3) R.Front) (b), ∀ q ∈ O ×ˢ Ioo (-l) h,
      ℓ b q ∈ R.trace N ↔ R.cableChart x₀ ℓ (cableTurn b q) ∈ N := fun N b q hq => by
    rw [hℓ.cableChart_cableTurn x₀ b hq]
    exact mem_trace_iff_point (hℓ.mem_outside b q hq)
  refine ⟨L', h1, fun b c q hq q' hq' e => ?_, fun p hp => ?_⟩
  · rw [key L' c q' hq', ← e, h2 _ (hℓ.cableTurn_mem b hq), key L b q hq]
  · by_cases ho : p ∈ R.outside
    · rw [mem_trace_iff_point (x₀ := x₀) ho, mem_trace_iff_point (x₀ := x₀) ho]
      refine h3 _ ?_
      rintro ⟨q, hq, e⟩
      obtain ⟨b, hb⟩ := hℓ.exists_eq_cableTurn hq
      rw [← cableTurn_cableTurn b q, hℓ.cableChart_cableTurn x₀ b hb,
        point_eq_point_iff (hℓ.mem_outside b _ hb) ho, hℓ.rel_iff b _ hb] at e
      obtain e | ⟨hl, e⟩ := e
      · exact hp b ⟨_, hb, e.symm⟩
      · exact hp (!b) ⟨_, hℓ.neg_mem hb hl, e.symm⟩
    · exact ⟨fun h => (ho (trace_subset _ h)).elim, fun h => (ho (trace_subset _ h)).elim⟩

end IsCable

end FurtherNotions.RelativeHandlebody.Region

end
