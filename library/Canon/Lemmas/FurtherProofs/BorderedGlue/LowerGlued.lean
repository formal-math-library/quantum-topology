/-
The glued lower circles of different α-curves of the right piece.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Curves
import Canon.Lemmas.FurtherProofs.BorderedGlue.Isotopy

/-!
# Glued lower circles of different α-curves

The glued lower circles of α-curves on one chart differ only off the fixed side, as the curves
do: where the curves agree so do the glued circles, and a map of the surface that is the identity
on the closure of the chart carries the glued circles of some curves to those of the carried
curves.  A witness is carried to one of the carried circles and may be enlarged off the circles.

## Main results

* `FurtherProofs.BorderedGlue.range_lower_eq_image`: the carried circles.
* `FurtherProofs.BorderedGlue.mem_lower_of_agree`: where the curves agree.
* `FurtherProofs.BorderedGlue.isCircleWitness_image`, `isCircleWitness_mono`: witnesses.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsCircleWitness CutFamily IsWitness)
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)

open FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FurtherProofs.BorderedGlue

/-! ### Witnesses -/

section Witness

variable {X : Type*} [TopologicalSpace X] {n m : ℕ} {b Q Q' : Set X} {a a' : Fin n → Circle → X}
  {c c' : Fin m → Circle → X}

/-- A larger set off the circles is still a witness. -/
theorem isCircleWitness_mono (h : IsCircleWitness b Q a c) (hQ : Q ⊆ Q')
    (hd : Disjoint Q' (circleSet a ∪ circleSet c)) : IsCircleWitness b Q' a c := by
  obtain ⟨h0, F, G, hF, hG, hw⟩ := h
  exact ⟨disjoint_union_left.2 ⟨(disjoint_union_left.1 h0).1, hd⟩, F, G, hF, hG, hw.mono hQ⟩

/-- A homeomorphism that fixes the base points carries a witness of circles to one of the carried
circles. -/
theorem isCircleWitness_image (e : X ≃ₜ X) (hb : ∀ y ∈ b, e y = y)
    (h : IsCircleWitness b Q a c) (ha : range (range ∘ a') = range fun i => e '' range (a i))
    (hc : range (range ∘ c') = range fun i => e '' range (c i)) :
    IsCircleWitness b (e '' Q) a' c' := by
  obtain ⟨h0, F, G, hF, hG, hw⟩ := h
  have hb' : ∀ y ∈ b, e.symm y = y := fun y hy => e.symm_apply_eq.2 (hb y hy).symm
  have hcurve : ∀ {k : ℕ} {d d' : Fin k → Circle → X} (K : CutFamily X (Fin k)),
      range K.curve = range (range ∘ d) → range (range ∘ d') = (range fun i => e '' range (d i)) →
      range (K.comap e.symm).curve = range (range ∘ d') := fun {k d d'} K hK hd => by
    rw [hd, show (fun i => e '' range (d i)) = image e ∘ (range ∘ d) from rfl, range_comp, ← hK,
      ← range_comp]
    exact congrArg range (funext fun i => (e.image_eq_preimage_symm _).symm)
  have hset : ∀ {k : ℕ} {d d' : Fin k → Circle → X},
      range (range ∘ d') = (range fun i => e '' range (d i)) → circleSet d' = e '' circleSet d :=
    fun {k d d'} hd => by
      rw [circleSet, circleSet, image_iUnion, ← sUnion_range, ← sUnion_range]
      exact congrArg sUnion hd
  refine ⟨?_, F.comap e.symm, G.comap e.symm, hcurve F hF ha, hcurve G hG hc,
    fun k l K hK hpos => ?_⟩
  · rw [hset ha, hset hc, ← image_union,
      show b = e '' b from ((EqOn.image_eq fun y hy => hb y hy).trans (image_id b)).symm,
      ← image_union]
    exact disjoint_image_of_injective e.injective h0
  · refine hw k l (K.comp ⟨e, e.continuous⟩) ⟨fun x => ?_, fun y hy => ?_⟩ fun q hq => ?_
    · have h1 := hK.1 (e x)
      rwa [CutFamily.combo_comap, CutFamily.combo_comap, e.symm_apply_apply] at h1
    · have h1 := hK.2 y hy
      simp only [Isotopy.liftValue, CutFamily.combo_comap, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, hb' y hy, hb y hy] at h1 ⊢
      exact h1
    · have h1 := hpos _ (mem_image_of_mem e hq)
      simp only [Isotopy.liftValue, CutFamily.combo_comap, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, e.symm_apply_apply] at h1 ⊢
      exact h1

end Witness

/-! ### The glued circles -/

variable {k : ℕ} {W : PointedMatchedCircle k}
  {L : AnalyticBorderedDiagram W.reverse} [NeZero L.genus]
  {H : AnalyticBorderedDiagram W}

omit [NeZero L.genus] in
/-- The neck is on the fixed side. -/
theorem left_symm_mem_fixedSide {z : ℂ} (hz : 1 / 16 < ‖z‖) (hz' : ‖z‖ < 1) :
    left L H (L.endChart.symm z) ∈ fixedSide L H := by
  rw [left_symm_eq_right L H hz hz']
  have hn : ‖1 / (16 * z)‖ = 1 / (16 * ‖z‖) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
  have hn1 : 1 / (16 * ‖z‖) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hb : 1 / (16 * z) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hn ▸ hn1)
  rintro ⟨y, hy, he⟩
  refine hy (subset_closure ?_)
  rw [(right L H).injOn (mem_source_of_notMem_closure L H hy) ?_ he]
  · exact H.endChart.map_target (mem_endChart_target H (hn ▸ hn1))
  · rw [right_source, symm_notMem_disc_iff H hb, hn, lt_div_iff₀ (by linarith)]
    linarith

omit [NeZero L.genus] in
/-- The first piece outside the disc of radius `1/2` is on the fixed side. -/
theorem left_mem_fixedSide_of_notMem {x : L.Surface}
    (hx : x ∉ L.endChart.symm '' ball 0 (1 / 2)) : left L H x ∈ fixedSide L H := by
  by_cases hs : x ∈ L.endChart.source
  · have hz : L.endChart x ∈ ball (0 : ℂ) 1 := L.endChart_spec.2.2.1 ▸ L.endChart.map_source hs
    rw [← L.endChart.left_inv hs] at hx ⊢
    refine left_symm_mem_fixedSide ?_ (mem_ball_zero_iff.1 hz)
    have : ¬‖L.endChart x‖ < 1 / 2 := fun h => hx ⟨_, mem_ball_zero_iff.2 h, rfl⟩
    linarith
  · exact left_mem_fixedSide L H hs

omit [NeZero L.genus] in
/-- The connecting segments of the glued arcs are on the fixed side. -/
theorem neckPoint_mem_fixedSide {q : Fin (4 * k)} {r : ℝ} (hr : r ∈ Icc (1 / 8 : ℝ) (1 / 2)) :
    neckPoint L H q r ∈ fixedSide L H :=
  left_symm_mem_fixedSide (by rw [norm_neckAt (by linarith [hr.1])]; linarith [hr.1])
    (by rw [norm_neckAt (by linarith [hr.1])]; linarith [hr.2])

variable {A₁ A₂ : AlphaCurves H 1} {B₁ B₂ : BetaCurves H 1} {hx₁ : A₁.Crosses B₁}
  {hx₂ : A₂.Crosses B₂}

/-- **Carried glued circles.**  A map of the glued surface that is the identity on the fixed side
and elsewhere a map of the piece, the identity on the closure of the chart, carries the glued
lower circles of some α-curves to those of the carried curves. -/
theorem range_lower_eq_image (Ψ : GluedSurface L H → GluedSurface L H)
    (g : H.Surface → H.Surface) (hg : Injective g)
    (hΨ : ∀ y ∈ (right L H).source, Ψ (right L H y) = right L H (g y))
    (hfix : EqOn Ψ id (fixedSide L H)) (hgfix : EqOn g id (closure H.endChart.source))
    (hα : range (range ∘ A₂.alpha) = range fun i => g '' range (A₁.alpha i))
    (hc : ∀ i, range (A₂.arc i) = g '' range (A₁.arc i)) :
    range (range ∘ (gluedBased L (curvesDiagram A₂ B₂ hx₂)).lower) =
      range fun i => Ψ '' range ((gluedBased L (curvesDiagram A₁ B₁ hx₁)).lower i) := by
  set D₁ := curvesDiagram A₁ B₁ hx₁
  set D₂ := curvesDiagram A₂ B₂ hx₂
  have hl : range (range ∘ lowerCircle L D₂) =
      range fun p => Ψ '' range (lowerCircle L D₁ p) := by
    have hrt : ∀ i, range (right L H ∘ A₂.alpha i) = right L H '' range (A₂.alpha i) :=
      fun i => range_comp _ _
    have hrs : ∀ {S : Set H.Surface}, S ⊆ (right L H).source →
        Ψ '' (right L H '' S) = right L H '' (g '' S) := fun {S} hS => by
      rw [image_image, image_image]
      exact image_congr fun y hy => hΨ y (hS hy)
    have hleft : ∀ i, Ψ '' range (left L H ∘ L.alpha i) = range (left L H ∘ L.alpha i) := fun i =>
      ((hfix.mono (range_subset_iff.2 fun s =>
        left_mem_fixedSide L H (alpha_notMem L i s))).image_eq).trans (image_id _)
    have hhalf : g '' (H.endChart.symm '' ball 0 (1 / 2)) = H.endChart.symm '' ball 0 (1 / 2) := by
      refine ((hgfix.mono ?_).image_eq).trans (image_id _)
      refine subset_trans ?_ subset_closure
      rintro _ ⟨z, hz, rfl⟩
      exact H.endChart.map_target (mem_endChart_target H
        ((mem_ball_zero_iff.1 hz).trans (by norm_num)))
    have harc : ∀ i, gluedArc L D₂ i = Ψ '' gluedArc L D₁ i := fun i => by
      show left L H '' _ ∪ right L H '' (range (A₂.arc i) \ H.endChart.symm '' ball 0 (1 / 2)) ∪ _ =
        Ψ '' (left L H '' _ ∪
          right L H '' (range (A₁.arc i) \ H.endChart.symm '' ball 0 (1 / 2)) ∪ _)
      erw [image_union, image_union, hrs fun y hy => mem_piece' L H hy.2, image_sdiff hg, hhalf,
        ← hc i]
      refine congrArg₂ (· ∪ ·) (congrArg (· ∪ _) ?_) ?_
      · refine (((hfix.mono ?_).image_eq).trans (image_id _)).symm
        rintro _ ⟨x, hx, rfl⟩
        exact left_mem_fixedSide_of_notMem hx.2
      · refine (((hfix.mono ?_).image_eq).trans (image_id _)).symm
        rintro _ ⟨q, -, r, hr, rfl⟩
        exact neckPoint_mem_fixedSide hr
    have hcirc : range (fun i => range (right L H ∘ A₂.alpha i)) =
        range fun i => Ψ '' range (right L H ∘ A₁.alpha i) := by
      rw [show (fun i => range (right L H ∘ A₂.alpha i)) = image (right L H) ∘ (range ∘ A₂.alpha)
        from funext hrt, range_comp, hα, ← range_comp]
      refine congrArg range (funext fun i => ?_)
      rw [range_comp (right L H), hrs (range_subset_iff.2 fun s => mem_piece' L H (notMem_disc H
        (by rw [← endDisc_one H]; exact disjoint_left.1 (A₁.circle_spec.1 i).2 (mem_range_self s))
        (ball_subset_ball (by norm_num))))]
      rfl
    rw [← Sum.elim_comp_inl_inr (range ∘ lowerCircle L D₂),
      ← Sum.elim_comp_inl_inr (fun p => Ψ '' range (lowerCircle L D₁ p)), Set.Sum.elim_range,
      Set.Sum.elim_range, ← Sum.elim_comp_inl_inr ((range ∘ lowerCircle L D₂) ∘ Sum.inl),
      ← Sum.elim_comp_inl_inr ((fun p => Ψ '' range (lowerCircle L D₁ p)) ∘ Sum.inl),
      Set.Sum.elim_range, Set.Sum.elim_range]
    refine congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) ?_ hcirc) ?_
    · exact congrArg range (funext fun i => (hleft i).symm)
    · refine congrArg range (funext fun i => ?_)
      show range (gluedArcCircle L D₂ i) = Ψ '' range (gluedArcCircle L D₁ i)
      rw [range_gluedArcCircle]
      exact (harc i).trans (congrArg (image Ψ) (range_gluedArcCircle L D₁ i).symm)
  refine ((lowerIndex L D₂).surjective.range_comp (range ∘ lowerCircle L D₂)).trans (hl.trans ?_)
  exact ((lowerIndex L D₁).surjective.range_comp fun p => Ψ '' range (lowerCircle L D₁ p)).symm

/-- **Where the curves agree so do the glued circles.** -/
theorem mem_lower_of_agree {S : Set H.Surface}
    (hα : circleSet A₁.alpha ∩ S ⊆ circleSet A₂.alpha)
    (hc : ∀ i, range (A₁.arc i) ∩ S ⊆ range (A₂.arc i)) {p : GluedSurface L H}
    (hp : p ∉ right L H '' Sᶜ)
    (h : p ∈ circleSet (gluedBased L (curvesDiagram A₁ B₁ hx₁)).lower) :
    p ∈ circleSet (gluedBased L (curvesDiagram A₂ B₂ hx₂)).lower := by
  set D₁ := curvesDiagram A₁ B₁ hx₁
  set D₂ := curvesDiagram A₂ B₂ hx₂
  have e : ∀ D : AnalyticBorderedDiagram W,
      circleSet (gluedBased L D).lower = circleSet (lowerCircle L D) := fun D =>
    circleSet_comp _ (lowerIndex L D)
  rw [e D₁] at h
  rw [e D₂]
  have hS : ∀ {y : H.Surface}, right L H y = p → y ∈ S := fun {y} hy =>
    not_not.1 fun hy' => hp ⟨y, hy', hy⟩
  obtain ⟨(i | i) | i, hi⟩ := mem_iUnion.1 h
  · exact mem_iUnion.2 ⟨.inl (.inl i), hi⟩
  · obtain ⟨s, hs⟩ := hi
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 (hα ⟨mem_iUnion.2 ⟨i, s, rfl⟩, hS hs⟩)
    exact mem_iUnion.2 ⟨.inl (.inr j), t, (congrArg (right L H) ht).trans hs⟩
  · refine mem_iUnion.2 ⟨.inr i, ?_⟩
    change p ∈ range (gluedArcCircle L D₁ i) at hi
    show p ∈ range (gluedArcCircle L D₂ i)
    rw [range_gluedArcCircle] at hi ⊢
    erw [mem_gluedArc_iff] at hi ⊢
    rcases hi with hi | ⟨y, ⟨hy, hy'⟩, he⟩ | hi
    · exact Or.inl hi
    · exact Or.inr (Or.inl ⟨y, ⟨hc i ⟨hy, hS he⟩, hy'⟩, he⟩)
    · exact Or.inr (Or.inr hi)

end FurtherProofs.BorderedGlue

end
