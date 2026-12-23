/-
The seams of a saddle and the circles in the hole of an interaction.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ActSeams
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ActSpherical
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.DiscComponents
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.HoleDiscs

/-!
# The seams of a saddle

The seams of the saddle between two states of a diagram are vertical or turn back at the crossing
at which the states differ, so they stay on the joined pictures.  A saddle outside the hole of a
third move thus leads the small circle to itself by an annulus.

## Main results

* `FurtherTheory.staysOnPictures_saddleMate`
* `FurtherTheory.hasDiscAt_comp_outsideSaddle`: a saddle outside keeps the disc at the small circle.
-/

noncomputable section

open BarNatan CategoryTheory ClarkMorrisonWalker Diagram Diagram.PD DisorientedSurface Function Sum

namespace FurtherTheory

section Saddle

variable {P : PD} {o : P.Orientation} {s t : P.State}

/-- The seams of a saddle stay on the pictures. -/
theorem staysOnPictures_saddleMate :
    StaysOnPictures (fun p q => ∃ x, p = inl x ∧ q = inr x) (P.saddleMate o s t) := by
  have same : ∀ x : P.Dart ⊕ Fin P.loops, Quot.mk (PictureStep s t fun p q => ∃ x, p = inl x ∧
      q = inr x) (inl x) = Quot.mk _ (inr x) := fun x => Quot.sound (.inr (.inr ⟨x, rfl, rfl⟩))
  have turn : ∀ (u : P.State) (c k b), ¬P.IsDisorientedAt o u c →
      P.smooth u (P.sideDart o c k b) = P.sideDart o c (!k) b := fun u c k b hc => by
    rw [← P.smooth_sideDart o c k b, smooth, smooth, P.sideDart_fst, not_not.1 hc]
  refine staysOnPictures_of_markPoint fun m b => ?_
  rcases m with ⟨⟨c, hc⟩, k⟩ | ⟨⟨c, hc⟩, k⟩
  · by_cases h : P.IsDisorientedAt o t c
    · simp only [saddleMate, h, dif_pos, markPoint, Sum.elim_inl, Sum.elim_inr,
        markDart_eq_sideDart]
      exact same _
    · simp only [saddleMate, h, dif_neg, not_false_eq_true, markPoint, Sum.elim_inl,
        markDart_eq_sideDart]
      rw [same, same, ← turn t c k b h]
      exact Quot.sound (.inr (.inl rfl))
  · by_cases h : P.IsDisorientedAt o s c
    · simp only [saddleMate, h, dif_pos, markPoint, Sum.elim_inl, Sum.elim_inr,
        markDart_eq_sideDart]
      exact (same _).symm
    · simp only [saddleMate, h, dif_neg, not_false_eq_true, markPoint, Sum.elim_inr,
        markDart_eq_sideDart]
      rw [← same, ← same, ← turn s c k b h]
      exact Quot.sound (.inr (.inl rfl))

/-- A function of the points that the edges and both smoothings keep is one of the components of the
saddle. -/
theorem apply_eq_of_endComp_saddleSurface {β : Type*} (F : P.Dart ⊕ Fin P.loops → β)
    (he : ∀ x, F (inl (P.edge x)) = F (inl x)) (hs : ∀ x, F (inl (P.smooth s x)) = F (inl x))
    (ht : ∀ x, F (inl (P.smooth t x)) = F (inl x)) {p q : TwoPoint P P}
    (h : (P.saddleSurface o s t).endComp (Sum.map (cycleAt P o s) (cycleAt P o t) p) =
      (P.saddleSurface o s t).endComp (Sum.map (cycleAt P o s) (cycleAt P o t) q)) :
    Sum.elim F F p = Sum.elim F F q := by
  have hsmooth : ∀ p, Sum.elim F F (pointSmooth s t p) = Sum.elim F F p := by
    rintro ((x | l) | (x | l))
    exacts [hs x, rfl, ht x, rfl]
  obtain ⟨G, hG⟩ := exists_apply_pointComponent (P.isSeamPairing_saddleMate o s t) (Sum.elim F F)
    (fun _ _ => staysOnPictures_saddleMate.apply_eq (by
      rintro p q (rfl | rfl | ⟨x, rfl, rfl⟩)
      · rcases p with (x | l) | (x | l)
        exacts [(he x).symm, rfl, (he x).symm, rfl]
      · exact (hsmooth p).symm
      · rfl)) hsmooth
  exact (hG p).symm.trans ((congrArg G ((endComp_cycleAt _ p).symm.trans
    (h.trans (endComp_cycleAt _ q)))).trans (hG q))

variable {Q : P.Dart → Prop} (he : ∀ x, Q (P.edge x) ↔ Q x) (hs : ∀ x, Q (P.smooth s x) ↔ Q x)
  (ht : ∀ x, Q (P.smooth t x) ↔ Q x) {x₀ : P.Dart} (h₀ : Q x₀)
  (h₁ : ∀ x, Q x → cycleAt P o s (inl x) = cycleAt P o s (inl x₀))
  (h₂ : ∀ x, Q x → cycleAt P o t (inl x) = cycleAt P o t (inl x₀))

include he hs ht h₀ h₁ h₂

/-- A saddle leads a circle of both states to itself only. -/
theorem endComp_saddleSurface_eq_iff (c) :
    (P.saddleSurface o s t).endComp c =
      (P.saddleSurface o s t).lowerComp (cycleAt P o s (inl x₀)) ↔
        c = inl (cycleAt P o s (inl x₀)) ∨ c = inr (cycleAt P o t (inl x₀)) := by
  constructor
  · intro h
    obtain ⟨p, rfl⟩ := (surjective_cycleAt.sumMap surjective_cycleAt) c
    have key := (apply_eq_of_endComp_saddleSurface (Sum.elim Q fun _ => False)
      (fun x => propext (he x)) (fun x => propext (hs x)) (fun x => propext (ht x))
      (q := inl (inl x₀)) h).mpr h₀
    rcases p with (x | l) | (x | l)
    exacts [.inl (congrArg inl (h₁ x key)), key.elim, .inr (congrArg inr (h₂ x key)), key.elim]
  · rintro (rfl | rfl)
    · rfl
    · exact (endComp_cycleAt _ (inr (inl _))).trans ((pointComponent_saddleSurface _).symm.trans
        (endComp_cycleAt _ (inl (inl _))).symm)

/-- A saddle keeps a disc at a circle of both states. -/
theorem hasDiscAt_comp_saddleSurface {k : P.Crossing} (hk : s k = false) (hst : update s k true = t)
    {A : DisorientedSmoothing} {f : DisorientedSurface A (P.disorientedSmoothing o s)}
    (hf : f.HasDiscAt (inr (cycleAt P o s (inl x₀)))) :
    (f.comp (P.saddleSurface o s t)).HasDiscAt (inr (cycleAt P o t (inl x₀))) := by
  have key := endComp_saddleSurface_eq_iff he hs ht h₀ h₁ h₂
  have hY : (P.saddleSurface o s t).IsSpherical :=
    (hst ▸ isTight_saddleSurface P o s k hk).isSpherical
  have e : (P.saddleSurface o s t).upperComp (cycleAt P o t (inl x₀)) =
      (P.saddleSurface o s t).lowerComp (cycleAt P o s (inl x₀)) := (key (inr _)).2 (.inr rfl)
  have hl : ∀ c, (P.saddleSurface o s t).lowerComp c =
      (P.saddleSurface o s t).lowerComp (cycleAt P o s (inl x₀)) → c = cycleAt P o s (inl x₀) :=
    fun c hc => inl_injective (((key (inl c)).1 hc).resolve_right inl_ne_inr)
  have hu : ∀ c, (P.saddleSurface o s t).upperComp c =
      (P.saddleSurface o s t).lowerComp (cycleAt P o s (inl x₀)) → c = cycleAt P o t (inl x₀) :=
    fun c hc => inr_injective (((key (inr c)).1 hc).resolve_left inr_ne_inl)
  refine hf.comp_annulus ⟨e, ?_, ?_, ?_, ?_⟩
  · have h := hY.componentEuler_add ((P.saddleSurface o s t).lowerComp (cycleAt P o s (inl x₀)))
    have h₂ :
        Nat.card {c // c = inl (cycleAt P o s (inl x₀)) ∨ c = inr (cycleAt P o t (inl x₀))} = 2 :=
      (Nat.card_coe_set_eq {inl _, inr _}).trans (Set.ncard_pair inl_ne_inr)
    rw [Nat.card_congr (Equiv.subtypeEquivRight key), h₂] at h
    exact add_eq_right.1 h
  · exact finsum_eq_zero_of_forall_eq_zero fun r => by simp [hY.dots]
  · first
      | exact hl
      | grind
  · first
      | exact hu
      | exact fun c hc => hu c (hc.trans e)
      | grind

end Saddle

variable {d : ℕ} {h : Equiv.Perm (Fin 3)} {a b c : Bool} {ss : Fin d → List Bool} {side : Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive (Triangle.moveSide h a b c side).1 T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive (Triangle.moveSide h a b c side).1 T))) ≃
    D.SeamLoop (withActive (Triangle.moveSide h a b c side).1 T)}
  {hJ : D.IsRegionGluing (withActive (Triangle.moveSide h a b c side).1 T) J}
  {v w : Fin (D.composite (withActive (Triangle.moveSide h a b c side).1 T)
    J ν hJ).numCrossings → Bool}

/-- **A saddle outside the hole of a third move keeps the disc at the small circle.** -/
theorem hasDiscAt_comp_outsideSaddle
    (hv : Nonempty ((Triangle.moveSide h a b c side).1.smoothing (holeState _ T v)).Loop) {y}
    (hy : v ((holeCrossing (Triangle.moveSide h a b c side).1 T).symm (inr y)) = false)
    (hw : update v ((holeCrossing (Triangle.moveSide h a b c side).1 T).symm (inr y)) true = w)
    {e e'}
    (he : ∃ u, IsInnerDart (Triangle.moveSide h a b c side).1 u ∧ holeCycle D T J ν hJ v u = e)
    (he' : ∃ u, IsInnerDart (Triangle.moveSide h a b c side).1 u ∧ holeCycle D T J ν hJ w u = e')
    {A : DisorientedSmoothing} {f : DisorientedSurface A _} (hf : f.HasDiscAt (inr e)) :
    (f.comp ((D.composite (withActive _ T) J ν hJ).toCode.1.saddleSurface
      (D.composite (withActive _ T) J ν hJ).toCode.2 v w)).HasDiscAt (inr e') := by
  have hvw : holeState _ T w = holeState _ T v := by
    subst hw
    exact funext fun k =>
      update_of_ne (fun e => inl_ne_inr ((holeCrossing _ T).symm.injective e)) _ _
  have hring := Triangle.isInnerCircle_moveSide h a b c side hv
  have hring' : IsInnerCircle _ (holeState _ T w) := hvw ▸ hring
  obtain ⟨u₀, hu₀, rfl⟩ := he
  obtain ⟨u₁, hu₁, h₁⟩ := he'
  obtain rfl := h₁.symm.trans (holeCycle_eq hring' hu₁ hu₀)
  have key : ∀ g : (D.composite (withActive _ T) J ν hJ).toCode.1.Dart →
      (D.composite (withActive _ T) J ν hJ).toCode.1.Dart, Function.Involutive g →
      (∀ u, IsInnerDart (Triangle.moveSide h a b c side).1 u →
        ∃ u', IsInnerDart (Triangle.moveSide h a b c side).1 u' ∧
          holeDart D T J ν hJ u' = g (holeDart D T J ν hJ u)) →
      ∀ x, (∃ u, IsInnerDart (Triangle.moveSide h a b c side).1 u ∧
          holeDart D T J ν hJ u = g x) ↔
        ∃ u, IsInnerDart (Triangle.moveSide h a b c side).1 u ∧ holeDart D T J ν hJ u = x := by
    intro g hg hQ x
    constructor
    · rintro ⟨u, hu, e⟩
      obtain ⟨u', hu', e'⟩ := hQ u hu
      exact ⟨u', hu', e'.trans ((congrArg g e).trans (hg x))⟩
    · rintro ⟨u, hu, rfl⟩
      exact hQ u hu
  refine hasDiscAt_comp_saddleSurface (x₀ := holeDart D T J ν hJ u₀)
    (Q := fun x => ∃ u, IsInnerDart (Triangle.moveSide h a b c side).1 u ∧
      holeDart D T J ν hJ u = x) ?_ ?_ ?_ ⟨u₀, hu₀, rfl⟩ ?_ ?_ hy hw hf
  · exact key (D.composite (withActive _ T) J ν hJ).toCode.1.edge (fun _ => by simp [edge_edge])
      fun u hu => ⟨_, isInnerDart_innerMate _ hu, (edge_holeDart D T J ν hJ hu).symm⟩
  · exact key ((D.composite (withActive _ T) J ν hJ).toCode.1.smooth v) (smooth_involutive _ _)
      fun u hu => ⟨_, hring.1 u hu, (smooth_holeDart D T J ν hJ u).symm⟩
  · exact key ((D.composite (withActive _ T) J ν hJ).toCode.1.smooth w) (smooth_involutive _ _)
      fun u hu => ⟨_, hring'.1 u hu, (smooth_holeDart D T J ν hJ u).symm⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact holeCycle_eq hring hu hu₀
  · rintro _ ⟨u, hu, rfl⟩
    exact holeCycle_eq hring' hu hu₀

end FurtherTheory
