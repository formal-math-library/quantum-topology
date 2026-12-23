/-
One renaming for all resolutions of corresponding cut diagrams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CutMatch
import Canon.Lemmas.LinkPoly.FoamEvaluation.CutWebs
import Canon.Lemmas.LinkPoly.FoamEvaluation.RenamingOfMatch

/-!
# Renaming cut resolutions

The marks of corresponding cut diagrams differ in both, so one bijection of the plane takes the
marks of the one to those of the other.  It renames every cut resolution of the first diagram into
that of the corresponding choice of the second, with the smoothed crossings at `0`.

* `GlFoam.DrawnDiagram.CutMatch.Agrees`: corresponding choices.
* `GlFoam.DrawnDiagram.CutMatch.Carries`: the bijection.
* `GlFoam.DrawnDiagram.CutMatch.isRenaming`: it renames the cut resolutions.
-/

namespace GlFoam

/-- Triples that turn left keep this under the same rearrangement. -/
theorem turnsLeft_comp_iff {v w : Fin 3 → ℝ × ℝ} (hv : TurnsLeft (v 0) (v 1) (v 2))
    (hw : TurnsLeft (w 0) (w 1) (w 2)) {σ : Fin 3 → Fin 3} (hσ : Function.Injective σ) :
    TurnsLeft (v (σ 0)) (v (σ 1)) (v (σ 2)) ↔ TurnsLeft (w (σ 0)) (w (σ 1)) (w (σ 2)) := by
  have odd : ∀ {a b c : ℝ × ℝ}, TurnsLeft a b c →
      TurnsLeft b c a ∧ TurnsLeft c a b ∧ ¬ TurnsLeft a c b ∧ ¬ TurnsLeft c b a ∧
        ¬ TurnsLeft b a c := fun {a b c} h =>
    ⟨(turnsLeft_rotate a b c).2 h, (turnsLeft_rotate c a b).1 h, h.not_swap,
      fun h' => h.not_swap ((turnsLeft_rotate b a c).2 ((turnsLeft_rotate c b a).2 h')),
      fun h' => h.not_swap ((turnsLeft_rotate b a c).2 h')⟩
  obtain ⟨v₁, v₂, v₃, v₄, v₅⟩ := odd hv
  obtain ⟨w₁, w₂, w₃, w₄, w₅⟩ := odd hw
  have h01 : σ 0 ≠ σ 1 := hσ.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := hσ.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := hσ.ne (by decide)
  revert h01 h02 h12
  generalize σ 0 = a
  generalize σ 1 = b
  generalize σ 2 = c
  intro h01 h02 h12
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp_all only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq,
      not_true_eq_false]

namespace DrawnDiagram

namespace CutMatch

variable {D D' : DrawnDiagram} {S : Set (Fin D'.numCrossings)} (m : CutMatch D D' S)

/-- The choices agree at corresponding crossings and smooth the crossings of `S`. -/
structure Agrees (r : D.State) (R : D'.State) : Prop where
  /-- At corresponding crossings the choices are equal. -/
  eq_crossing : ∀ c, (R (m.crossing c).1 : ℕ) = r c
  /-- The crossings of `S` are smoothed. -/
  eq_zero : ∀ c ∈ S, (R c : ℕ) = 0

/-- The bijection of the plane takes the marks to the corresponding marks. -/
structure Carries (π : ℝ × ℝ ≃ ℝ × ℝ) : Prop where
  /-- Spots go to spots. -/
  spot : ∀ s, π (D.spotPoint m.cuts s) = D'.spotPoint m.cuts' (m.spot s)
  /-- Middles go to middles. -/
  middle : ∀ b, π (D.bitMiddle m.cuts b) = D'.bitMiddle m.cuts' (m.bit b)
  /-- Centres go to centres. -/
  centre : ∀ c, π (D.ladderMid c) = D'.ladderMid (m.crossing c).1

/-- **One bijection for all resolutions.** -/
theorem exists_carries : ∃ π, m.Carries π := by
  let f : D.Mark m.cuts → D'.Mark m.cuts' :=
    Sum.map m.spot (Sum.map m.bit fun c => (m.crossing c).1)
  have hf : Function.Injective f := Sum.map_injective.2 ⟨m.spot.injective,
    Sum.map_injective.2 ⟨m.bit_injective, Subtype.val_injective.comp m.crossing.injective⟩⟩
  obtain ⟨π, hπ⟩ := exists_equiv_comp_eq (D.markPoint m.cuts) (D'.markPoint m.cuts' ∘ f)
    fun i j => by
      simp only [(D.markPoint_injective m.cuts).eq_iff, Function.comp_apply,
        (D'.markPoint_injective m.cuts').eq_iff, hf.eq_iff]
  exact ⟨π, fun s => hπ (.inl s), fun b => hπ (.inr (.inl b)), fun c => hπ (.inr (.inr c))⟩

variable {m} {π : ℝ × ℝ ≃ ℝ × ℝ}

/-- The bijection takes ends of bits to those of their images. -/
theorem Carries.ends (hπ : m.Carries π) (b : D.Bit m.cuts) :
    π (D.bitTail m.cuts b) = D'.bitTail m.cuts' (m.bit b) ∧
      π (D.bitHead m.cuts b) = D'.bitHead m.cuts' (m.bit b) :=
  ⟨by rw [← D.spotPoint_srcSpot, hπ.spot, m.spot_src, D'.spotPoint_srcSpot],
    by rw [← D.spotPoint_tgtSpot, hπ.spot, m.spot_tgt, D'.spotPoint_tgtSpot]⟩

/-- The bijection takes the inner points of a ladder to those of the corresponding one. -/
theorem Carries.node (hπ : m.Carries π) (c : Fin D.numCrossings) (k : Fin 4) :
    π (D.node c (Fin.natAdd 4 k)) = D'.node (m.crossing c).1 (Fin.natAdd 4 k) :=
  (hπ.spot (.inl (c, k))).trans (by rw [m.spot_inner]; rfl)

variable (m)

/-- The first bit after a crossing goes to the first bit after the corresponding one. -/
theorem bit_startBit (x : Fin D.numCrossings × Bool) :
    m.bit (.inr (D.startBit m.cuts x)) =
      .inr (D'.startBit m.cuts' ((m.crossing x.1).1, x.2)) := by
  obtain ⟨c, l⟩ := x
  have hs : D'.srcSpot m.cuts' (m.bit (.inr (D.startBit m.cuts (c, l)))) =
      .inl ((m.crossing c).1, bif l then 2 else 3) := by
    rw [← m.spot_src, D.srcSpot_startBit, m.spot_inner]
  obtain ⟨i, hi⟩ := D'.exists_incidence m.cuts' (.inl hs)
  have hne : ∀ j, m.bit (.inr (D.startBit m.cuts (c, l))) ≠ .inl ((m.crossing c).1, j) := fun j h =>
    by simpa using m.bit_injective (h.trans (m.bit_inner c j).symm)
  cases l <;> fin_cases i <;> simp [incidence] at hi <;>
    first
      | exact hi.symm
      | exact absurd hi.symm (hne _)

/-- The bits at an inner point go to those at the corresponding point, in their order. -/
theorem bit_incidence (c : Fin D.numCrossings) (k : Fin 4) (i : Fin 3) :
    m.bit (D.incidence m.cuts c k i) = D'.incidence m.cuts' (m.crossing c).1 k i := by
  fin_cases k <;> fin_cases i <;>
    simp [incidence, m.bit_inner, m.bit_startBit]

/-- The other end of a bit goes to that of its image. -/
theorem spot_otherSpot (s : D.Spot m.cuts) (b : D.Bit m.cuts) :
    m.spot (D.otherSpot m.cuts s b) = D'.otherSpot m.cuts' (m.spot s) (m.bit b) := by
  unfold otherSpot
  rw [← m.spot_src, ← m.spot_tgt]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  split_ifs <;> rfl

variable (hD : ∀ e, D.colour e = 1) (hD' : ∀ e, D'.colour e = 1) {r : D.State} {R : D'.State}

include hD hD' in
/-- A bit shows as much as its image. -/
theorem bitThickness_bit (h : m.Agrees r R) (b : D.Bit m.cuts) :
    D'.bitThickness m.cuts' R (m.bit b) = D.bitThickness m.cuts r b := by
  rcases b with ⟨c, i⟩ | b
  · simp [bitThickness, bitPiece, m.bit_inner, pieceThickness, rung, leftColour, rightColour, hD,
      hD', h.eq_crossing c]
  · have e : D.bitThickness m.cuts r (.inr b) = 1 := by
      simp [bitThickness, bitPiece, D.pieceThickness_carrier, hD]
    rw [e]
    rcases hb : m.bit (.inr b) with ⟨c, i⟩ | b'
    · by_cases hc : c ∈ S
      · have hi := m.keeps_bit (.inr b) c i hb hc
        simp [bitThickness, bitPiece, pieceThickness, rung, leftColour, rightColour, hD',
          h.eq_zero c hc]
        fin_cases i <;> simp_all [ladderLabel]
      · obtain ⟨c', hc'⟩ := m.crossing.surjective ⟨c, hc⟩
        have hb' := m.bit_inner c' i
        rw [hc'] at hb'
        simpa using m.bit_injective (hb.trans hb'.symm)
    · simp [bitThickness, bitPiece, D'.pieceThickness_carrier, hD']

include hD' in
/-- A bit that shows in a resolution with `S` smoothed is an image. -/
theorem exists_bit_of_shows (h : m.Agrees r R) {b' : D'.Bit m.cuts'}
    (hb' : D'.bitThickness m.cuts' R b' ≠ 0) : ∃ b, m.bit b = b' := by
  refine m.exists_bit b' fun c i hci hc => ?_
  subst hci
  simp [bitThickness, bitPiece, pieceThickness, rung, leftColour, rightColour, hD',
    h.eq_zero c hc] at hb'
  constructor <;> rintro rfl <;> simp [ladderLabel] at hb'

include hD hD' in
/-- **Renamed resolutions.**  The bijection renames every cut resolution into that of a
corresponding choice. -/
theorem isRenaming (hπ : m.Carries π) (h : m.Agrees r R) :
    PlaneWeb.IsRenaming π (D.cutResolution m.cuts r) (D'.cutResolution m.cuts' R) where
  exists_image e := by
    obtain ⟨b, hb, ht, hh, hth⟩ := D.exists_bit_of_segment m.cuts r e
    obtain ⟨e', ht', hh', hth'⟩ := D'.exists_segment_of_bit m.cuts' R (m.bit b)
      (by rwa [m.bitThickness_bit hD hD' h])
    exact ⟨e', by rw [ht', ht, (hπ.ends b).1], by rw [hh', hh, (hπ.ends b).2],
      by rw [hth', hth, m.bitThickness_bit hD hD' h]⟩
  exists_preimage e' := by
    obtain ⟨b', hb', ht', hh', hth'⟩ := D'.exists_bit_of_segment m.cuts' R e'
    obtain ⟨b, rfl⟩ := m.exists_bit_of_shows hD' h hb'
    rw [m.bitThickness_bit hD hD' h] at hb' hth'
    obtain ⟨e, ht, hh, hth⟩ := D.exists_segment_of_bit m.cuts r b hb'
    exact ⟨e, by rw [ht', ht, (hπ.ends b).1], by rw [hh', hh, (hπ.ends b).2], hth'.trans hth.symm⟩
  middle e := by
    obtain ⟨b, -, ht, hh, -⟩ := D.exists_bit_of_segment m.cuts r e
    rw [ht, hh, (hπ.ends b).1, (hπ.ends b).2, PlaneWeb.segmentMiddle, ht, hh]
    exact hπ.middle b
  order p a₀ a₁ a₂ h01 h12 h20 := by
    classical
    let a : Fin 3 → (D.cutResolution m.cuts r).SegmentsAt p := ![a₀, a₁, a₂]
    choose b hb ht hh hth using fun i => D.exists_bit_of_segment m.cuts r (a i).1
    have hinj : Function.Injective b := by
      intro i j e
      have he : a i = a j := Subtype.ext ((D.cutResolution m.cuts r).eq_of_ends
        (by rw [ht i, hh i, ht j, hh j, e]))
      fin_cases i <;> fin_cases j <;> simp_all [a]
    obtain ⟨s, hs⟩ : ∃ s, D.spotPoint m.cuts s = p := by
      rcases (a 0).2 with he | he
      · exact ⟨D.srcSpot m.cuts (b 0), by rw [D.spotPoint_srcSpot, ← ht 0, he]⟩
      · exact ⟨D.tgtSpot m.cuts (b 0), by rw [D.spotPoint_tgtSpot, ← hh 0, he]⟩
    have hat : ∀ i, D.srcSpot m.cuts (b i) = s ∨ D.tgtSpot m.cuts (b i) = s := fun i =>
      (a i).2.imp
        (fun he => D.spotPoint_injective m.cuts
          (by rw [D.spotPoint_srcSpot, ← ht i, he, hs]))
        (fun he => D.spotPoint_injective m.cuts
          (by rw [D.spotPoint_tgtSpot, ← hh i, he, hs]))
    have hfar : ∀ i, (D.cutResolution m.cuts r).farEnd (a i) =
        D.spotPoint m.cuts (D.otherSpot m.cuts s (b i)) := fun i => by
      unfold PlaneWeb.farEnd otherSpot
      by_cases he : D.srcSpot m.cuts (b i) = s
      · rw [if_pos he, if_pos (by rw [ht i, ← D.spotPoint_srcSpot, he, hs]), hh i,
          D.spotPoint_tgtSpot]
      · rw [if_neg he, if_neg fun hp => he (D.spotPoint_injective m.cuts
          (by rw [D.spotPoint_srcSpot, ← ht i, hp, hs])), ht i, D.spotPoint_srcSpot]
    obtain ⟨c, k, hk, rfl, σ, hσ, hbσ⟩ :=
      D.exists_incidence_of_three m.cuts hD b hinj hb hat
    have hvec : ∀ i, (D.cutResolution m.cuts r).farEnd (a i) - p = D.arm m.cuts c k (σ i) ∧
        π ((D.cutResolution m.cuts r).farEnd (a i)) - π p =
          D'.arm m.cuts' (m.crossing c).1 k (σ i) := fun i => by
      rw [hfar, ← hs]
      refine ⟨by rw [hbσ i]; rfl, ?_⟩
      rw [hπ.spot, hπ.spot, m.spot_otherSpot, m.spot_inner, hbσ i, m.bit_incidence]
      rfl
    have key := turnsLeft_comp_iff (D.turnsLeft_arm m.cuts c hk)
      (D'.turnsLeft_arm m.cuts' (m.crossing c).1 hk) hσ
    rwa [← (hvec 0).1, ← (hvec 1).1, ← (hvec 2).1, ← (hvec 0).2, ← (hvec 1).2, ← (hvec 2).2]
      at key

end CutMatch

end DrawnDiagram

end GlFoam
