/-
Round circles side by side are capped off by a movie of deaths.
-/
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.CappingTracks
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.RelabelledFrame
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.RibbonTime

/-!
# Movies of deaths

Round circles with disjoint projections die one after the other, and the last frame shows the
diagram without crossings and circles.

## Main results

* `FurtherProofs.DiscPair.exists_cappingDeaths`.
-/

noncomputable section

open Diagram
open Knot Knot.HaydenSundberg FarFloer.HaydenSundberg Set
open scoped Manifold ContDiff

namespace FurtherProofs.DiscPair

variable {X Y : Σ P : PD, P.Orientation}

/-- A death after which nothing is left ends at a frame of the diagram of the empty link. -/
theorem exists_isDeathStep_emptyCode {F : Frame X} {G : Frame Y} (hn : G.n = 0)
    (hc : Y.1.numCrossings = 0) {D : LinkCobordism F.link G.link} {s : MovieStep X Y}
    (h : IsDeathStep F G D s) :
    ∃ (Z : Frame emptyCode) (D' : LinkCobordism F.link Z.link) (s' : MovieStep X emptyCode),
      Z.n = 0 ∧ s'.kind = .death ∧ IsDeathStep F Z D' s' ∧ D'.carrier = D.carrier := by
  have : IsEmpty Y.1.Crossing := (finCongr hc).isEmpty
  have : IsEmpty (Fin G.n) := (finCongr hn).isEmpty
  have hl : Y.1.loops = 0 := by
    have := G.loop.isEmpty
    exact (Fintype.card_fin _).symm.trans (Fintype.card_eq_zero (α := Fin Y.1.loops))
  have hv : Y.1.IsIsoVia emptyCode.1 (finCongr hc) (fun _ => 0) :=
    ⟨hl, fun c => isEmptyElim c, fun c => isEmptyElim c⟩
  let Z : Frame emptyCode := relabelledFrame G hv fun d => isEmptyElim d.1
  obtain ⟨c, r, h', τ, ρ, hr, hτ, hτ', hout, hin, hρ, -⟩ := h
  exact ⟨Z, D, (.death, fun d d' => F.dartPoint d = Z.dartPoint d' ∧
      SameRay ℝ (F.dartDir d) (Z.dartDir d'),
    fun j j' => range (F.diagram (F.loop j)) = range (Z.diagram (Z.loop j')),
    fun j d' => (range (F.diagram (F.loop j)) ∩ Z.strand d').Nonempty,
    fun d j' => (F.strand d ∩ range (Z.diagram (Z.loop j'))).Nonempty), hn, rfl,
    ⟨c, r, h', τ, ρ, hr, hτ, hτ', hout, hin, hρ,
      fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩, rfl⟩

/-- A death is presented by the movie of its step. -/
theorem represents_of_isDeathStep {F : Frame X} {G : Frame Y} {D : LinkCobordism F.link G.link}
    {s : MovieStep X Y} (hs : s.kind = .death) (h : IsDeathStep F G D s) :
    ((Movie.nil X).snoc s).Represents F [] G D :=
  (Movie.represents_single s _ _ _ _).2 ⟨rfl, MovieStep.isShownBy_of_isRealizedBy (by
    rw [MovieStep.IsRealizedBy, hs]
    exact h)⟩

/-- **Round circles side by side are capped off** by a movie of deaths, and the time on its surface
is ribbon. -/
theorem exists_cappingDeaths : ∀ (m : ℕ) {X : Σ P : PD, P.Orientation} (F : Frame X),
    F.n = m + 1 → ∀ c : Fin F.n → EuclideanSpace ℝ (Fin 3),
    (∀ i j, i ≠ j → 4 ≤ |c i 0 - c j 0|) → (∀ i s, F.link i s = roundCircle (c i) 1 1 s) →
    ∃ (Z : Frame emptyCode) (J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y))
      (μ : Movie X emptyCode) (D : LinkCobordism F.link Z.link),
      Z.n = 0 ∧ IsCappingMovie μ ∧ μ.Represents F J Z D ∧ IsRibbonTime D.carrier := by
  intro m
  induction m with
  | zero =>
    intro X F hn c hc hlink
    obtain ⟨Y, G, e, D, s, φ, R, hGn, hY, -, -, hs, hR, hD⟩ :=
      exists_roundDeath F hn c (fun _ => 1) one_pos (fun _ => .inl rfl)
        (by simpa using hc) hlink
    obtain ⟨Z, D', s', hZ, hk, hs', hD'⟩ := exists_isDeathStep_emptyCode hGn hY hs
    exact ⟨Z, _, _, D', hZ, isCappingMovie_single (.inr (.inr hk)),
      represents_of_isDeathStep hk hs', hD' ▸ (isRibbonTime_death hR).place φ hD⟩
  | succ m ih =>
    intro X F hn c hc hlink
    obtain ⟨Y, G, e, D, s, φ, R, hGn, -, hG, hk, hs, hR, hD⟩ :=
      exists_roundDeath F hn c (fun _ => 1) one_pos (fun _ => .inl rfl)
        (by simpa using hc) hlink
    obtain ⟨Z, J, μ, D', hZ, hμ, hr, hD'⟩ := ih G hGn (fun i => c (e i))
      (fun i j h => hc _ _ (e.injective.ne h)) fun i s => (hG i s).trans (hlink _ s)
    obtain ⟨J', h⟩ := (represents_of_isDeathStep hk hs).comp μ hr
    exact ⟨Z, J', _, _, hZ, isCappingMovie_comp (isCappingMovie_single (.inr (.inr hk))) μ hμ, h,
      isRibbonTime_stack ((isRibbonTime_death hR).place φ hD) hD'⟩

end FurtherProofs.DiscPair

end
