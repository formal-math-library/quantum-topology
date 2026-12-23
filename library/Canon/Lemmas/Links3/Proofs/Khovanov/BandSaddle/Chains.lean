import Canon.Lemmas.Khovanov.Resolution
import Canon.Lemmas.Khovanov.SaddleMap
import Canon.Lemmas.Links3.Proofs.Khovanov.BandSaddle.Reading
import Canon.Lemmas.Links3.Proofs.Khovanov.Cube
import Canon.Other.Proofs.Lemmas.LinkHomology.Saddle.Move
import Canon.Published3.Khovanov.RankTwoSaddle

/-!
# The chain map of a saddle, at a band and at a crossing

The proofs put a band between two points of a diagram `D`, the official chain map replaces the
first smoothing of a crossing `c` by the second one. The two chain maps have the same matrix when
the two smoothings of `c` are read as `D` and as the diagram after the saddle in such a way that
the two arcs at `c` lie on the circles at the ends of the band, before, and on those at its sides,
after.

## Main results

* `Published3.Links.IsBandCrossing`: the two smoothings of a crossing are a saddle along a band.
* `Published3.Links.IsBandCrossing.saddleChains_single`: then the chain maps have the same entries.
-/

open Diagram Diagram.PD KhovanovB Canon.LinkHomology

namespace Published3.Links

namespace CodeReading

variable {Q : PD} {c : Q.Crossing} {e : Bool} {U : Canon.UnorientedDiagram}
  (ρ : CodeReading (Q.resolve c e) U)

/-- The circles of a state of `Q` that smooths `c` as `e` says, read in the smoothed diagram. -/
noncomputable def throughEquiv {s : Q.State} (hs : s c = e) :
    Q.Circle s ≃ U.Circle (ρ.state fun k => s (PD.skip c k)) :=
  (Equiv.ofBijective _ ⟨resolveCircle_injective hs, resolveCircle_surjective hs⟩).symm.trans
    (ρ.circleEquiv _)

/-- A circle of the smoothed diagram, taken in `Q`, is read as before. -/
theorem throughEquiv_resolveCircle {s : Q.State} (hs : s c = e)
    (C : (Q.resolve c e).Circle fun k => s (PD.skip c k)) :
    ρ.throughEquiv hs (resolveCircle Q c e s C) = ρ.circleEquiv _ C :=
  congrArg (ρ.circleEquiv _) (Equiv.ofBijective_symm_apply_apply _ _ C)

/-- The circle through a dart away from `c` is read as the circle through the slot. -/
theorem throughEquiv_resolveDart {s : Q.State} (hs : s c = e) (d : (Q.resolve c e).Dart) :
    ρ.throughEquiv hs (Q.dartCircle s (Q.resolveDart c e d)) = U.circleThrough _ (ρ.slot d) := by
  rw [← resolveCircle_dartCircle hs, throughEquiv_resolveCircle]
  exact ρ.circleEquiv_dartCircle _ d

/-- The circles without crossings of `Q` are read as the reading says. -/
theorem throughEquiv_loopCircle {s : Q.State} (hs : s c = e) (l : Fin Q.loops) :
    ρ.throughEquiv hs (Q.loopCircle s l) = .inr (ρ.loop (l.castAdd _)) :=
  (congrArg (ρ.throughEquiv hs) (resolveCircle_loopCircle_of_lt s (l.castAdd _) l.2).symm).trans
    (ρ.throughEquiv_resolveCircle hs _)

/-- A circle that closes up at the smoothed crossing passes through its end `0` or `2`. -/
theorem throughEquiv_closed {s : Q.State} (hs : s c = e) (l : Fin (Q.resolve c e).loops)
    (hl : ¬ l.1 < Q.loops) :
    ρ.throughEquiv hs (if l.1 = Q.loops ∧ Q.edge (c, 0) = Q.smooth (fun _ => e) (c, 0) then
      Q.dartCircle s (c, 0) else Q.dartCircle s (c, 2)) = .inr (ρ.loop l) :=
  (congrArg (ρ.throughEquiv hs) (dif_neg hl).symm).trans
    (ρ.throughEquiv_resolveCircle hs ((Q.resolve c e).loopCircle _ l))

/-- A reading keeps the labels of the circles of `Q`. -/
theorem label_throughEquiv {S : EnhancedState Q} (hS : S.state c = e) (C : Q.Circle S.state) :
    (ρ.generatorEquiv (S.restrict c e)).label (ρ.throughEquiv hS C) = labelEquiv (S.label C) := by
  obtain ⟨C, rfl⟩ := resolveCircle_surjective hS C
  rw [throughEquiv_resolveCircle]
  exact ρ.label_generatorEquiv (S.restrict c e) C

end CodeReading

variable {D : Canon.LinkDiagram} {b : D.SaddleBand} {Q : PD} {c : Q.Crossing}
  {ρ₀ : CodeReading (Q.resolve c false) D.toUnorientedDiagram}
  {ρ₁ : CodeReading (Q.resolve c true) (D.saddle b).toUnorientedDiagram}

/-- The two smoothings of the crossing `c`, read as `D` and as the diagram after the saddle along
`b`, are the saddle along `b`: the crossings and the circles that avoid the band are read alike, and
the two arcs at `c` lie on the circles at the two ends of the band before the saddle, and on those
at its two sides after it, in one order or the other. -/
structure IsBandCrossing (b : D.SaddleBand) (c : Q.Crossing)
    (ρ₀ : CodeReading (Q.resolve c false) D.toUnorientedDiagram)
    (ρ₁ : CodeReading (Q.resolve c true) (D.saddle b).toUnorientedDiagram) : Prop where
  /-- The crossings are read alike. -/
  crossing_eq : ∀ k : Fin (Q.numCrossings - 1), @Eq (Fin D.numCrossings) (ρ₁.crossing k)
    (ρ₀.crossing k)
  /-- The circles without crossings of `Q` are read as circles that the saddle keeps. -/
  point_loop : ∀ l : Fin Q.loops,
    b.point (.inr (ρ₀.loop (l.castAdd _))) = .inr (ρ₁.loop (l.castAdd _))
  /-- The arcs at `c` before the saddle. -/
  ends : ∀ (s : Q.State) (hs : s c = false),
    (ρ₀.throughEquiv hs (Q.dartCircle s (c, 0)) = markedCircle b.ends.1 _ ∧
      ρ₀.throughEquiv hs (Q.dartCircle s (c, 2)) = markedCircle b.ends.2 _) ∨
    (ρ₀.throughEquiv hs (Q.dartCircle s (c, 0)) = markedCircle b.ends.2 _ ∧
      ρ₀.throughEquiv hs (Q.dartCircle s (c, 2)) = markedCircle b.ends.1 _)
  /-- The arcs at `c` after the saddle. -/
  newEnds : ∀ (s : Q.State) (hs : s c = true),
    (ρ₁.throughEquiv hs (Q.dartCircle s (c, 0)) = markedCircle b.newEnds.1 _ ∧
      ρ₁.throughEquiv hs (Q.dartCircle s (c, 2)) = markedCircle b.newEnds.2 _) ∨
    (ρ₁.throughEquiv hs (Q.dartCircle s (c, 0)) = markedCircle b.newEnds.2 _ ∧
      ρ₁.throughEquiv hs (Q.dartCircle s (c, 2)) = markedCircle b.newEnds.1 _)

namespace IsBandCrossing

variable {R : Type*} [CommRing R]

/-- Two enhanced states of `Q` with the two smoothings at `c` agree at the other crossings exactly
when the generators that they are read as have one state. -/
theorem state_eq_iff (H : IsBandCrossing b c ρ₀ ρ₁) {S₀ S₁ : EnhancedState Q}
    (h₁ : S₁.state c = true) :
    @Eq (Finset (Fin D.numCrossings)) (ρ₁.generatorEquiv (S₁.restrict c true)).state
        (ρ₀.generatorEquiv (S₀.restrict c false)).state ↔
      S₁.state = Function.update S₀.state c true := by
  have key : ∀ k : Fin (Q.numCrossings - 1),
      (ρ₁.crossing k ∈ (ρ₁.generatorEquiv (S₁.restrict c true)).state ↔
        S₁.state (PD.skip c k) = true) ∧
      (ρ₀.crossing k ∈ (ρ₀.generatorEquiv (S₀.restrict c false)).state ↔
        S₀.state (PD.skip c k) = true) := fun k =>
    ⟨ρ₁.crossing_mem_state_iff _ k, ρ₀.crossing_mem_state_iff _ k⟩
  constructor
  · intro h
    funext k
    by_cases hk : k = c
    · rw [hk, h₁, Function.update_self]
    rw [Function.update_of_ne hk, ← PD.skip_unskip c k hk, Bool.eq_iff_iff, ← (key _).1,
      ← (key _).2, ← h]
    exact iff_of_eq (congrArg (· ∈ _) (H.crossing_eq _))
  · intro h
    refine Finset.ext fun k => ?_
    obtain ⟨k, rfl⟩ := ρ₀.crossing.surjective k
    refine (iff_of_eq (congrArg (fun j : Fin D.numCrossings => j ∈
      (ρ₁.generatorEquiv (S₁.restrict c true)).state) (H.crossing_eq k).symm)).trans
        ((key k).1.trans (Iff.trans ?_ (key k).2.symm))
    rw [h, Function.update_of_ne (PD.skip_ne c k)]

/-- Labels agree off the band exactly when they agree on the circles that avoid the crossing. -/
theorem agree_iff (H : IsBandCrossing b c ρ₀ ρ₁) {S₀ S₁ : EnhancedState Q}
    (h₀ : S₀.state c = false) (h₁ : S₁.state c = true) :
    AgreeOffBand b (ρ₀.generatorEquiv (S₀.restrict c false))
        (ρ₁.generatorEquiv (S₁.restrict c true)) ↔
      S₁.state = Function.update S₀.state c true ∧
      (∀ d : Q.Dart, Q.dartCircle S₀.state d ≠ Q.dartCircle S₀.state (c, 0) →
        Q.dartCircle S₀.state d ≠ Q.dartCircle S₀.state (c, 2) →
        S₁.label (Q.dartCircle S₁.state d) = S₀.label (Q.dartCircle S₀.state d)) ∧
      ∀ l : Fin Q.loops,
        S₁.label (Q.loopCircle S₁.state l) = S₀.label (Q.loopCircle S₀.state l) := by
  -- the circles at the ends of the band are those through the crossing
  have hends : ∀ C : Q.Circle S₀.state,
      (ρ₀.throughEquiv h₀ C ≠ markedCircle b.ends.1 _ ∧
        ρ₀.throughEquiv h₀ C ≠ markedCircle b.ends.2 _) ↔
      C ≠ Q.dartCircle S₀.state (c, 0) ∧ C ≠ Q.dartCircle S₀.state (c, 2) := fun C => by
    rcases H.ends S₀.state h₀ with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
      rw [← e₁, ← e₂, Ne, Ne, EmbeddingLike.apply_eq_iff_eq, EmbeddingLike.apply_eq_iff_eq]
    exact and_comm
  -- the labels at the darts and at the circles without crossings
  have hdart : ∀ d : (Q.resolve c false).Dart,
      markedCircle (.inl (ρ₀.slot d)) _ =
        ρ₀.throughEquiv h₀ (Q.dartCircle S₀.state (Q.resolveDart c false d)) ∧
      ((ρ₁.generatorEquiv (S₁.restrict c true)).label
          (markedCircle (D := (D.saddle b).toUnorientedDiagram) (b.point (.inl (ρ₀.slot d))) _) =
        (ρ₀.generatorEquiv (S₀.restrict c false)).label (markedCircle (.inl (ρ₀.slot d)) _) ↔
      S₁.label (Q.dartCircle S₁.state (Q.resolveDart c false d)) =
        S₀.label (Q.dartCircle S₀.state (Q.resolveDart c false d))) := fun d => by
    have e₀ := (ρ₀.throughEquiv_resolveDart h₀ d).symm
    refine ⟨e₀, ?_⟩
    have e₁ : markedCircle (D := (D.saddle b).toUnorientedDiagram) (b.point (.inl (ρ₀.slot d))) _ =
        ρ₁.throughEquiv h₁ (Q.dartCircle S₁.state (Q.resolveDart c true d)) := by
      rw [ρ₁.throughEquiv_resolveDart h₁ d, point_inl]
      exact congrArg (fun j : Fin D.numCrossings =>
        (D.saddle b).toUnorientedDiagram.circleThrough _ (j, d.2)) (H.crossing_eq d.1).symm
    rw [← labelEquiv.injective.eq_iff, ← ρ₀.label_throughEquiv h₀, ← ρ₁.label_throughEquiv h₁]
    exact iff_of_eq (congrArg₂ (· = ·) (congrArg _ e₁) (congrArg _ e₀))
  have hloop : ∀ l : Fin Q.loops,
      markedCircle (.inr (ρ₀.loop (l.castAdd _))) _ =
        ρ₀.throughEquiv h₀ (Q.loopCircle S₀.state l) ∧
      ((ρ₁.generatorEquiv (S₁.restrict c true)).label (markedCircle
          (D := (D.saddle b).toUnorientedDiagram) (b.point (.inr (ρ₀.loop (l.castAdd _)))) _) =
        (ρ₀.generatorEquiv (S₀.restrict c false)).label
          (markedCircle (.inr (ρ₀.loop (l.castAdd _))) _) ↔
      S₁.label (Q.loopCircle S₁.state l) = S₀.label (Q.loopCircle S₀.state l)) := fun l => by
    have e₀ := (ρ₀.throughEquiv_loopCircle h₀ l).symm
    refine ⟨e₀, ?_⟩
    have e₁ : markedCircle (D := (D.saddle b).toUnorientedDiagram)
        (b.point (.inr (ρ₀.loop (l.castAdd _)))) _ =
        ρ₁.throughEquiv h₁ (Q.loopCircle S₁.state l) := by
      rw [ρ₁.throughEquiv_loopCircle h₁ l, H.point_loop]
      rfl
    rw [← labelEquiv.injective.eq_iff, ← ρ₀.label_throughEquiv h₀, ← ρ₁.label_throughEquiv h₁]
    exact iff_of_eq (congrArg₂ (· = ·) (congrArg _ e₁) (congrArg _ e₀))
  refine and_congr (H.state_eq_iff h₁) ⟨fun h => ⟨fun d hd hd' => ?_, fun l => ?_⟩,
    fun h z hz hz' => ?_⟩
  · have hdc : d.1 ≠ c := fun hdc => by
      have hm := fun i => Q.dartCircle_smooth S₀.state (c, i)
      rcases Q.eq_zero_or_smooth S₀.state c d.2 with h' | h' | h' | h' <;>
        rw [← hdc, Prod.mk.eta, hdc] at h' <;> rw [h'] at hd hd'
      exacts [hd rfl, hd (hm 0), hd' rfl, hd' (hm 2)]
    obtain ⟨d, rfl⟩ : ∃ d', Q.resolveDart c false d' = d :=
      ⟨(PD.unskip c d.1 hdc, d.2), Prod.ext (PD.skip_unskip c d.1 hdc) rfl⟩
    obtain ⟨e₀, e⟩ := hdart d
    have hne := (hends _).2 ⟨hd, hd'⟩
    rw [← e₀] at hne
    exact e.1 (h _ hne.1 hne.2)
  · obtain ⟨e₀, e⟩ := hloop l
    have hne := (hends _).2 ⟨(Q.dartCircle_ne_loopCircle S₀.state (c, 0) l).symm,
      (Q.dartCircle_ne_loopCircle S₀.state (c, 2) l).symm⟩
    rw [← e₀] at hne
    exact e.1 (h _ hne.1 hne.2)
  · rcases z with x | k
    · obtain ⟨d, rfl⟩ := ρ₀.slot.surjective x
      obtain ⟨e₀, e⟩ := hdart d
      have hne := (hends _).1 (by rw [← e₀]; exact ⟨hz, hz'⟩)
      exact e.2 (h.1 _ hne.1 hne.2)
    · obtain ⟨l, rfl⟩ := ρ₀.loop.surjective k
      by_cases hl : l.1 < Q.loops
      · obtain ⟨e₀, e⟩ := hloop ⟨l.1, hl⟩
        exact e.2 (h.2 _)
      · -- a circle closed up at the crossing is at an end of the band
        have e₀ : markedCircle (.inr (ρ₀.loop l)) _ = ρ₀.throughEquiv h₀
            (resolveCircle Q c false S₀.state ((Q.resolve c false).loopCircle _ l)) := by
          rw [ρ₀.throughEquiv_resolveCircle]
          rfl
        have hne := (hends _).1 (by rw [← e₀]; exact ⟨hz, hz'⟩)
        exact ((resolveCircle_loopCircle_of_not_lt S₀.state l hl).elim hne.1 hne.2).elim

/-- **The entries agree.** At a crossing whose two smoothings are the saddle along a band, the chain
map of the saddle has the entries of the official maps of the edges that change the crossing. -/
theorem saddleChains_single (H : IsBandCrossing b c ρ₀ ρ₁) (h t : R) {S₀ S₁ : EnhancedState Q}
    (h₀ : S₀.state c = false) (h₁ : S₁.state c = true) :
    saddleChains R h t b (Pi.single (ρ₀.generatorEquiv (S₀.restrict c false)) 1)
        (ρ₁.generatorEquiv (S₁.restrict c true)) =
      rankTwoEdgeCoeff h t Q c S₀ S₁ := by
  refine (mulVecLin_single _ _ _).trans ?_
  have hA := H.agree_iff h₀ h₁
  by_cases hag : AgreeOffBand b (ρ₀.generatorEquiv (S₀.restrict c false))
      (ρ₁.generatorEquiv (S₁.restrict c true))
  swap
  · exact (if_neg hag).trans (if_neg fun h' => hag (hA.2 h'.2)).symm
  refine (if_pos hag).trans (Eq.trans ?_ (if_pos ⟨h₀, hA.1 hag⟩).symm)
  have hms := Q.isPlanar.circleOf_merge_or_split S₀.state c h₀
  rw [← (hA.1 hag).1] at hms
  simp only [circleOf_edgeOf] at hms
  have hmul : ∀ x y z : Bool, rankTwoMulCoeff h t x y z = rankTwoMulCoeff h t y x z := by
    intro x y z
    cases x <;> cases y <;> rfl
  have hcomul : ∀ x y z : Bool, rankTwoComulCoeff h t x y z = rankTwoComulCoeff h t x z y := by
    intro x y z
    cases x <;> cases y <;> cases z <;> rfl
  -- the coefficient of a saddle at the circles `a`, `a'` before and `n`, `n'` after it
  have key : ∀ {a a' : D.Circle (ρ₀.state fun k => S₀.state (PD.skip c k))}
      {n n' : (D.saddle b).Circle (ρ₁.state fun k => S₁.state (PD.skip c k))},
      (ρ₀.throughEquiv h₀ (Q.dartCircle S₀.state (c, 0)) = a ∧
          ρ₀.throughEquiv h₀ (Q.dartCircle S₀.state (c, 2)) = a') ∨
        (ρ₀.throughEquiv h₀ (Q.dartCircle S₀.state (c, 0)) = a' ∧
          ρ₀.throughEquiv h₀ (Q.dartCircle S₀.state (c, 2)) = a) →
      (ρ₁.throughEquiv h₁ (Q.dartCircle S₁.state (c, 0)) = n ∧
          ρ₁.throughEquiv h₁ (Q.dartCircle S₁.state (c, 2)) = n') ∨
        (ρ₁.throughEquiv h₁ (Q.dartCircle S₁.state (c, 0)) = n' ∧
          ρ₁.throughEquiv h₁ (Q.dartCircle S₁.state (c, 2)) = n) →
      (if a ≠ a' then frobeniusMul h t ((ρ₀.generatorEquiv (S₀.restrict c false)).label a)
          ((ρ₀.generatorEquiv (S₀.restrict c false)).label a')
          ((ρ₁.generatorEquiv (S₁.restrict c true)).label n)
        else if n ≠ n' then frobeniusComul h t ((ρ₀.generatorEquiv (S₀.restrict c false)).label a)
          ((ρ₁.generatorEquiv (S₁.restrict c true)).label n)
          ((ρ₁.generatorEquiv (S₁.restrict c true)).label n') else 0) =
      if Q.dartCircle S₀.state (c, 0) ≠ Q.dartCircle S₀.state (c, 2) ∧
          Q.dartCircle S₁.state (c, 0) = Q.dartCircle S₁.state (c, 2) then
        rankTwoMulCoeff h t (S₀.label (Q.dartCircle S₀.state (c, 0)))
          (S₀.label (Q.dartCircle S₀.state (c, 2))) (S₁.label (Q.dartCircle S₁.state (c, 0)))
      else if Q.dartCircle S₀.state (c, 0) = Q.dartCircle S₀.state (c, 2) ∧
          Q.dartCircle S₁.state (c, 0) ≠ Q.dartCircle S₁.state (c, 2) then
        rankTwoComulCoeff h t (S₀.label (Q.dartCircle S₀.state (c, 0)))
          (S₁.label (Q.dartCircle S₁.state (c, 0))) (S₁.label (Q.dartCircle S₁.state (c, 2)))
      else 0 := by
    rintro a a' n n' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      rw [ρ₀.label_throughEquiv h₀, ρ₀.label_throughEquiv h₀, ρ₁.label_throughEquiv h₁,
        ρ₁.label_throughEquiv h₁, KhovanovCube.frobeniusMul_labelEquiv,
        KhovanovCube.frobeniusComul_labelEquiv] <;>
      simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq] <;>
      rcases hms with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    all_goals first
      | simp [h1, h2, Ne.symm h1, hmul (S₀.label (Q.dartCircle S₀.state (c, 2)))]
      | simp [h1, h2, Ne.symm h2, hcomul _ (S₁.label (Q.dartCircle S₁.state (c, 2)))]
  exact key (H.ends _ h₀) (H.newEnds _ h₁)

/-- The official chain map of a saddle, as a sum over the enhanced states before it. -/
theorem rankTwoSaddleMap_apply (h t : R) (y : EnhancedState (Q.resolve c false) → R)
    (x₁ : EnhancedState (Q.resolve c true)) :
    rankTwoSaddleMap h t Q c y x₁ =
      ∑ x₀ : EnhancedState (Q.resolve c false),
        y x₀ * rankTwoEdgeCoeff h t Q c x₀.lift x₁.lift := by
  have h1 : ∀ S : EnhancedState Q,
      resolveIncl R Q c false y S * rankTwoEdgeCoeff h t Q c S x₁.lift =
        if S.state c = false then
          y (S.restrict c false) * rankTwoEdgeCoeff h t Q c S x₁.lift else 0 := fun S => by
    rw [resolveIncl_apply, ite_mul, zero_mul]
  refine (resolvePart_apply R _ x₁).trans ((Finset.sum_congr rfl fun S _ => h1 S).trans ?_)
  rw [sum_ite_state_eq fun S => y (S.restrict c false) * rankTwoEdgeCoeff h t Q c S x₁.lift]
  exact Finset.sum_congr rfl fun x _ => by rw [x.restrict_lift]

/-- **The chain maps agree.** At a crossing whose two smoothings are the saddle along a band, the
chain map of the saddle is the official one. -/
theorem saddleChains_apply (H : IsBandCrossing b c ρ₀ ρ₁) (h t : R)
    (v : KhovanovGenerator D.toUnorientedDiagram → R) (x : EnhancedState (Q.resolve c true)) :
    saddleChains R h t b v (ρ₁.generatorEquiv x) =
      rankTwoSaddleMap h t Q c (fun y => v (ρ₀.generatorEquiv y)) x := by
  rw [apply_eq_sum_single, rankTwoSaddleMap_apply, ← ρ₀.generatorEquiv.sum_comp]
  refine Finset.sum_congr rfl fun y _ => congrArg (v (ρ₀.generatorEquiv y) * ·) ?_
  rw [← H.saddleChains_single h t y.lift_state_self x.lift_state_self, y.restrict_lift,
    x.restrict_lift]

end IsBandCrossing

end Published3.Links
