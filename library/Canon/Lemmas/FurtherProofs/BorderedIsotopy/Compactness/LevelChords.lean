/-
The chords of the levels of twisted curves without excess.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.EdgeRadius
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.LimitLevels

/-!
# The chords of the levels

Where the late twisted curves are unbranched near a limit of heights the level carries there the
chords of the only height with that limit, or the join of the only two.

## Main results

* `BorderedFloer.Isotopy.LimitLevels.exists_full`: no excess, full fibres.
* `BorderedFloer.Isotopy.LimitLevels.mem_iff_of_full`, `join_of_full`: the chords.
* `BorderedFloer.Isotopy.LimitLevels.chordList_eq`, `mem_tautMaps_level`: a level as a curve.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis
open BorderedFloer.Strips.East (eastPoint)

noncomputable section

namespace BorderedFloer.Isotopy.LimitLevels

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {J : H.StructureFamily} {V : H.Surface → ℂ} {x y : H.Generator} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {G : Type*} [MetricSpace G]
  {e : SymmetricProductSpace H.Surface H.genus → G}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {U : Set H.Surface}

/-- Without excess the late curves are unbranched near every limit of a height. -/
theorem exists_full (D : LimitLevels H J V x y n ρs e w) (hex : D.excess = 0)
    (l : Fin ρs.length) : ∃ R : ℝ, 0 < R ∧ ∀ᶠ j in atTop, ∀ ζ : ℂ, ‖ζ‖ < R → 0 < ζ.im →
      {q | q ∉ D.Pm j ∪ D.Pp j ∧ D.v j q = eastPoint (D.τ l + D.c j (D.blk l)) ζ}.ncard =
        H.genus := by
  obtain ⟨R, hR, hfree⟩ := D.exists_half_disc l
  refine ⟨R, hR, ?_⟩
  filter_upwards [hfree, D.eventually_ramification_eq] with j hj hram ζ hζ hi
  exact (isSimpleCurve_of_isCurve (D.isCurve j)).ncard_eq_of_ramification_eq_zero
    (fun a ha => Ioo_subset_Icc_self (D.free_subset j ha)) (hram.trans hex) (hj ζ hζ hi)

/-- **One height.**  Where late curves are unbranched the level carries the chords of the only
height with that limit. -/
theorem mem_iff_of_full (D : LimitLevels H J V x y n ρs e w) (hU : IsOpen U)
    (hpU : H.puncture ∈ U)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver U)
    {l : Fin ρs.length} (huniq : ∀ l', D.blk l' = D.blk l → D.τ l' = D.τ l → l' = l)
    (hfull : ∃ R : ℝ, 0 < R ∧ ∀ᶠ j in atTop, ∀ ζ : ℂ, ‖ζ‖ < R → 0 < ζ.im →
      {q | q ∉ D.Pm j ∪ D.Pp j ∧ D.v j q = eastPoint (D.τ l + D.c j (D.blk l)) ζ}.ncard =
        H.genus)
    (d : Fin (4 * k) × Fin (4 * k)) :
    d ∈ ρs[(l : ℕ)] ↔ ∃ q ∈ D.El (D.blk l),
      D.vl (D.blk l) q = 1 + D.τ l * Complex.I ∧ H.HasChord (D.ul (D.blk l)) q d := by
  obtain ⟨R, hR, hfull⟩ := hfull
  obtain ⟨R', hR', hnear⟩ := exists_near_height D.system.chain.gap D.tendsto_height
    (D.blk l) (D.τ l)
  exact mem_chords_iff_of_full (D.system.limit (D.blk l)) hJ hU hpU
    (fun j => (isSimpleCurve_of_isCurve (D.isCurve j)).isTwistedCurve) D.isTautological D.cover
    D.mem_iff (D.isSimpleCurve _) (D.isTautological_level _) (D.stripForm_eq _) (lt_min hR hR')
    (hfull.mono fun j hj ζ hζ => hj ζ (hζ.trans_le (min_le_left _ _))) (D.tendsto_height l)
    (hnear.mono fun j hj l' hl' =>
      have h' := hj l' (hl'.trans_le (min_le_right _ _))
      huniq l' h'.1 h'.2) d

/-- **Two heights.**  Where late curves are unbranched the level carries the join of the sets of
the only two heights with that limit, and no chord is lost. -/
theorem join_of_full (D : LimitLevels H J V x y n ρs e w) (hU : IsOpen U) (hpU : H.puncture ∈ U)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver U)
    {l l' : Fin ρs.length} (hll : l < l') (hb : D.blk l' = D.blk l) (hτ : D.τ l' = D.τ l)
    (huniq : ∀ l'', D.blk l'' = D.blk l → D.τ l'' = D.τ l → l'' = l ∨ l'' = l')
    (hfull : ∃ R : ℝ, 0 < R ∧ ∀ᶠ j in atTop, ∀ ζ : ℂ, ‖ζ‖ < R → 0 < ζ.im →
      {q | q ∉ D.Pm j ∪ D.Pp j ∧ D.v j q = eastPoint (D.τ l + D.c j (D.blk l)) ζ}.ncard =
        H.genus) :
    (∀ d, d ∈ joinChordSets ρs[(l : ℕ)] ρs[(l' : ℕ)] ↔ ∃ q ∈ D.El (D.blk l),
      D.vl (D.blk l) q = 1 + D.τ l * Complex.I ∧ H.HasChord (D.ul (D.blk l)) q d) ∧
      (joinChordSets ρs[(l : ℕ)] ρs[(l' : ℕ)]).card +
        (composablePairs ρs[(l : ℕ)] ρs[(l' : ℕ)]).card =
          ρs[(l : ℕ)].card + ρs[(l' : ℕ)].card := by
  obtain ⟨R, hR, hfull⟩ := hfull
  obtain ⟨R', hR', hnear⟩ := exists_near_height D.system.chain.gap D.tendsto_height
    (D.blk l) (D.τ l)
  exact joinChordSets_eq_of_full (D.system.limit (D.blk l)) hJ hU hpU
    (fun j => (isSimpleCurve_of_isCurve (D.isCurve j)).isTwistedCurve) D.isTautological D.strictMono
    D.cover D.mem_iff (D.isSimpleCurve _) (D.isTautological_level _) (D.stripForm_eq _)
    (lt_min hR hR') (hfull.mono fun j hj ζ hζ => hj ζ (hζ.trans_le (min_le_left _ _))) hll
    (D.tendsto_height l) (by simpa [hb, hτ] using D.tendsto_height l')
    (hnear.mono fun j hj l'' hl'' =>
      have h' := hj l'' (hl''.trans_le (min_le_right _ _))
      huniq l'' h'.1 h'.2)

/-- **The chords of a level.**  A list giving the chords at increasing heights that are exactly
the limits of the heights in the level is the list of the level. -/
theorem chordList_eq (D : LimitLevels H J V x y n ρs e w) (i : Fin D.m)
    {ρ : List (Finset (Fin (4 * k) × Fin (4 * k)))} {t : Fin ρ.length → ℝ} (ht : StrictMono t)
    (hrange : ∀ s, (∃ l, t l = s) ↔ ∃ l, D.blk l = i ∧ D.τ l = s)
    (hiff : ∀ (l : Fin ρ.length) d, d ∈ ρ[(l : ℕ)] ↔
      ∃ q ∈ D.El i, D.vl i q = 1 + t l * Complex.I ∧ H.HasChord (D.ul i) q d) :
    D.ρl i = ρ := by
  have hr : range t = range (D.tl i) := Set.ext fun s => (hrange s).trans (D.exists_iff i s).symm
  have hlen : (D.ρl i).length = ρ.length := by
    have h1 := congrArg Set.ncard hr
    rwa [ncard_range_of_injective ht.injective,
      ncard_range_of_injective (D.strictMono_level i).injective, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin, eq_comm] at h1
  have htt : (fun l => t (Fin.cast hlen l)) = D.tl i :=
    (StrictMono.range_inj (fun a b hab => ht ((Fin.cast_lt_cast hlen).2 hab))
      (D.strictMono_level i)).1 (Set.ext fun s =>
        ⟨fun ⟨l, hl⟩ => hr ▸ ⟨_, hl⟩, fun hs => by
          obtain ⟨l, hl⟩ := hr.symm ▸ hs
          exact ⟨l.cast hlen.symm, by simpa using hl⟩⟩)
  refine List.ext_getElem hlen fun l h1 h2 => Finset.ext fun d => ?_
  rw [D.mem_iff_level i ⟨l, h1⟩, ← congrFun htt ⟨l, h1⟩]
  exact (hiff ⟨l, h2⟩ d).symm

/-- A level without defect is an embedded curve. -/
theorem isCurve_level (D : LimitLevels H J V x y n ρs e w) (i : Fin D.m) (hδ : D.δ i = 0) :
    (H.stage (compare i D.i₀)).IsCurve J (D.z i.castSucc) (D.z i.succ) (D.ρl i) (D.Pml i) (D.Ppl i)
      (D.El i) (D.ul i) (D.vl i) :=
  (D.isSimpleCurve i).isCurve ((D.δ_eq_zero i).1 hδ).1 ((D.δ_eq_zero i).1 hδ).2 (D.nonempty i)

/-- A level without defect gives a tautological map of its class. -/
theorem mem_tautMaps_level (D : LimitLevels H J V x y n ρs e w) {i : Fin D.m} {o : Ordering}
    (ho : compare i D.i₀ = o) (hδ : D.δ i = 0) :
    D.wl i ∈ tautMaps (H.stage o) J (D.z i.castSucc) (D.z i.succ) (D.nl i) (D.ρl i) :=
  ⟨fun _ ha => Adjunction.hasWindingAt_domain (D.isTautological_level i) (D.isDomain_level i) ha,
    D.Xl i, inferInstance, inferInstance, D.Pml i, D.Ppl i, D.El i, D.ul i, D.vl i,
    ho ▸ D.isCurve_level i hδ, D.isTautological_level i⟩

end BorderedFloer.Isotopy.LimitLevels

end
