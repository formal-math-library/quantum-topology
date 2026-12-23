/-
A matching of marks that move along an isotopy of the plane is made by the isotopy.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.Everything
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.Proofs.CrossingPaths

/-!
# Marks that move along an isotopy of the plane

When the marks of a frame move along with an isotopy of the plane, never at a crossing and never two
at one place, their order on the link is kept, and the matching with the marks at the end is made by
the isotopy.

## Main definitions

* `FurtherTheorems.TangleCobordism.CarriesMarks`: the marks of a frame move along a family of links.

## Main results

* `FurtherTheorems.TangleCobordism.isMadeBy_of_isTrace`.
-/

open scoped Manifold ContDiff
open Set Diagram Knot KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link}
  {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
  {e : Fin F.n ≃ Fin G.n} {s : MovieStep X Y}

/-- An isotopy step gives a correspondence of the ends at the crossings, which are carried to each
other, and of the components without crossings. -/
theorem exists_isRelabelling (hE : IsTrace F G E Φ e)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : PlaneDiagram F.n, D.IsProjectionOf (Φ t))
    (hT : TracksFamily F G Φ e s) :
    ∃ (κ : X.1.Dart ≃ Y.1.Dart) (ρ : Fin X.1.loops ≃ Fin Y.1.loops), IsRelabelling κ ∧
      (∀ d, s.dart d (κ d)) ∧ ∀ l, s.loop l (ρ l) := by
  obtain ⟨M, -, h1, h2, -⟩ := IsIsotopyStep.exists_relabelling ⟨Φ, e, hE, hD, hT⟩
  let f : Fin X.1.numCrossings × Fin 4 ≃ Fin Y.1.numCrossings × Fin 4 :=
    M.crossing.prodCongr (Equiv.refl _)
  have h3 : ∀ d, s.dart d (Y.1.slotDart Y.2 (f ((X.1.slotDart X.2).symm d))) := fun d => by
    have h4 := (h1 ((X.1.slotDart X.2).symm d) (f ((X.1.slotDart X.2).symm d))).2 rfl
    rwa [Equiv.apply_symm_apply] at h4
  refine ⟨(X.1.slotDart X.2).symm.trans (f.trans (Y.1.slotDart Y.2)), M.circle,
    ⟨fun d => ?_, fun d => ((hT.1 _ _).1 (h3 d)).2.2.1,
      fun d => hE.isOver_eq_of_carriesDart ((hT.1 _ _).1 (h3 d))⟩, h3, fun l => (h2 _ _).2 rfl⟩
  refine Prod.ext rfl ?_
  show Y.1.underInPos Y.2 (M.crossing d.1) +
      (ZMod.finEquiv 4) ((ZMod.finEquiv 4).symm (d.2 + 1 - X.1.underInPos X.2 d.1)) =
    Y.1.underInPos Y.2 (M.crossing d.1) +
      (ZMod.finEquiv 4) ((ZMod.finEquiv 4).symm (d.2 - X.1.underInPos X.2 d.1)) + 1
  rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  ring

/-- The two darts of a strand through a crossing have one place. -/
theorem dartPoint_opp (F : Frame X) (d : X.1.Dart) :
    dartPoint F (.inl (X.1.opp d)) = dartPoint F (.inl d) := by
  show circlePoint _ _ = circlePoint _ _
  rw [(F.isMarking.1 d).1, (F.isMarking.1 d).2]

/-- The points of a link over the crossings are the places of the darts along which the link leaves
them. -/
theorem mem_range_dartPoint_iff {x : CirclePoint F.n} : x ∈ range (dartPoint F) ↔
    ∃ d, X.2.out d = true ∧ dartPoint F (.inl d) = x := by
  refine ⟨?_, fun ⟨d, _, hd⟩ => ⟨_, hd⟩⟩
  rintro ⟨d | p, rfl⟩
  · cases hd : X.2.out d
    · exact ⟨X.1.opp d, (X.2.out_opp d).trans (by rw [hd]; rfl), dartPoint_opp F d⟩
    · exact ⟨d, hd, rfl⟩
  · exact isEmptyElim p

variable {ι ι' : Type*} [Finite ι] [Finite ι'] {M : PlacedMarks (framePlacement F) ι}
  {M' : PlacedMarks (framePlacement G) ι'} {τ : M.linkMarking.MarkVar ≃. M'.linkMarking.MarkVar}

/-- The marks of a frame move along the family `Φ` of links: the mark `x` has the parameter `w x` on
the component `i x`, it is never at a crossing, different marks never meet, and at the end it is at
the place of the mark that `τ` matches with it. -/
structure CarriesMarks (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n)
    (e : Fin F.n ≃ Fin G.n) (M : PlacedMarks (framePlacement F) ι)
    (M' : PlacedMarks (framePlacement G) ι') (τ : M.linkMarking.MarkVar ≃. M'.linkMarking.MarkVar)
    (i : M.linkMarking.MarkVar → Fin F.n) (w : M.linkMarking.MarkVar → ℝ → ℝ) : Prop where
  /-- The parameters are continuous. -/
  continuousOn : ∀ x, ContinuousOn (w x) (Icc 0 1)
  /-- At the start the marks are at their places. -/
  apply_zero : ∀ x, circlePoint (i x) (w x 0) = M.mark (M.linkIndex x)
  /-- At the end the marks are at the places of the matched marks. -/
  mem_iff : ∀ x x', x' ∈ τ x ↔ circlePoint (e (i x)) (w x 1) = M'.mark (M'.linkIndex x')
  /-- No mark is at a crossing. -/
  sameParam : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x j θ, vertProj (Φ t (i x) (w x t)) = vertProj (Φ t j θ) →
    SameParam (i x) j (w x t) θ
  /-- Different marks are at different places. -/
  injective : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective fun x => circlePoint (i x) (w x t)

/-- A matching of all marks along which they move with an isotopy of the plane is made by the
isotopy. -/
theorem isMadeBy_of_isTrace (hE : IsTrace F G E Φ e)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : PlaneDiagram F.n, D.IsProjectionOf (Φ t))
    (hT : TracksFamily F G Φ e s) (hs : s.kind = .isotopy)
    (hl : ∀ l, 0 < M.linkMarking.loopMarks l) (hl' : ∀ l, 0 < M'.linkMarking.loopMarks l)
    {i : M.linkMarking.MarkVar → Fin F.n} {w : M.linkMarking.MarkVar → ℝ → ℝ}
    (h : CarriesMarks Φ e M M' τ i w) (h1 : ∀ x, ∃ x', x' ∈ τ x) (h2 : ∀ x', ∃ x, x' ∈ τ x) :
    (ofMarks τ).IsMadeBy s := by
  obtain ⟨κ, ρ, hκ, hd, hρ⟩ := exists_isRelabelling hE hD hT
  have hc : ∀ d, ∃ u v, IsCrossingPath F Φ d u v ∧
      circlePoint (e (F.comp d)) (u 1) = dartPoint G (.inl (κ d)) := by
    intro d
    obtain ⟨h3, -, -, u, v, hu, hv, hu₀, hv₀, hu₁, -, huv⟩ := (hT.1 _ _).1 (hd d)
    refine ⟨u, v, ⟨hu, hv, hu₀, hv₀, fun t ht => (huv t ht).1, fun t ht => (huv t ht).2⟩, ?_⟩
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hu₁
    exact circlePoint_eq_iff.2 ⟨h3.symm, k, by linarith⟩
  choose u v hu hu₁ using hc
  let c : {d // X.2.out d = true} ⊕ M.linkMarking.MarkVar → Fin F.n :=
    Sum.elim (fun d => F.comp d) i
  let p : {d // X.2.out d = true} ⊕ M.linkMarking.MarkVar → ℝ → ℝ := Sum.elim (fun d => u d) w
  have hp : ∀ a, ContinuousOn (p a) (Icc 0 1) := by
    rintro (d | x)
    · exact (hu d).continuousOn
    · exact h.continuousOn x
  have hinj : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective fun a => circlePoint (c a) (p a t) := by
    intro t ht
    have h3 : ∀ d x, circlePoint (F.comp d) (u d t) ≠ circlePoint (i x) (w x t) := by
      intro d x h4
      have h5 := h.sameParam t ht x _ _
        ((congrArg vertProj (link_apply_eq (Φ t) h4.symm)).trans ((hu d).vertProj_eq t ht))
      exact (hu d).not_sameParam t ht (circlePoint_eq_iff.1 (h4.trans (circlePoint_eq_iff.2 h5)))
    rintro (d | x) (d' | x') h4
    · exact congrArg Sum.inl (Subtype.ext ((hu d).eq_of_meet (hu d') hE hD d.2 d'.2 ht h4))
    · exact absurd h4 (h3 d x')
    · exact absurd h4.symm (h3 d' x)
    · exact congrArg Sum.inr (h.injective t ht h4)
  have hd₀ : ∀ d, circlePoint (c (.inl d)) (p (.inl d) 0) = dartPoint F (.inl d) := fun d =>
    congrArg (circlePoint _) (hu d).apply_zero
  have hd₁ : ∀ d, renumber e (circlePoint (c (.inl d)) (p (.inl d) 1)) =
    dartPoint G (.inl (κ d)) := fun d => hu₁ d
  have hx₀ : ∀ x, circlePoint (c (.inr x)) (p (.inr x) 0) = M.mark (M.linkIndex x) := h.apply_zero
  have hx₁ : ∀ x x', x' ∈ τ x → renumber e (circlePoint (c (.inr x)) (p (.inr x) 1)) =
    M'.mark (M'.linkIndex x') := fun x x' => (h.mem_iff x x').1
  have hstops : M.stops = range fun a => circlePoint (c a) (p a 0) := by
    ext x
    constructor
    · rintro (h3 | ⟨j, rfl⟩)
      · obtain ⟨d, h4, rfl⟩ := mem_range_dartPoint_iff.1 h3
        exact ⟨_, hd₀ ⟨d, h4⟩⟩
      · obtain ⟨x, rfl⟩ := M.linkIndex.surjective j
        exact ⟨_, hx₀ x⟩
    · rintro ⟨d | x, rfl⟩
      · exact Or.inl ⟨.inl d, (hd₀ d).symm⟩
      · exact Or.inr ⟨_, (hx₀ x).symm⟩
  have hstops' : ∀ x, renumber e x ∈ M'.stops ↔ x ∈ range fun a => circlePoint (c a) (p a 1) := by
    intro x
    constructor
    · rintro (h3 | ⟨j, h3⟩)
      · obtain ⟨d', h4, h5⟩ := mem_range_dartPoint_iff.1 h3
        obtain ⟨d, rfl⟩ := κ.surjective d'
        exact ⟨_, renumber_injective e ((hd₁ ⟨d, (hκ.out d).symm.trans h4⟩).trans h5)⟩
      · obtain ⟨x', rfl⟩ := M'.linkIndex.surjective j
        obtain ⟨x, hx⟩ := h2 x'
        exact ⟨_, renumber_injective e ((hx₁ x x' hx).trans h3)⟩
    · rintro ⟨d | x, rfl⟩
      · exact Or.inl ⟨.inl (κ d), (hd₁ d).symm⟩
      · obtain ⟨x', hx⟩ := h1 x
        exact Or.inr ⟨_, (hx₁ x x' hx).symm⟩
  have hruns : ∀ a b, Runs M.stops (circlePoint (c a) (p a 0)) (circlePoint (c b) (p b 0)) ↔
      Runs M'.stops (renumber e (circlePoint (c a) (p a 1)))
        (renumber e (circlePoint (c b) (p b 1))) := by
    intro a b
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have h0' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    rw [runs_map_iff (renumber_injective e) (fun _ _ => rfl) hstops', hstops]
    exact ⟨runs_of_moving hp hinj h0 h0', runs_of_moving hp hinj h0' h0⟩
  have hτ : IsCarried κ τ := by
    refine ⟨h1, h2, fun d => ?_, fun x x' y y' hx hy => ?_⟩
    · obtain ⟨x', hx⟩ := h1 (M.linkMarking.markAt d)
      cases hd : X.2.out d
      · have h3 := (M.linkIndex_markAt_eq_iff_of_not_out hd).1 rfl
        have h4 := hruns (.inr (M.linkMarking.markAt d))
          (.inl ⟨X.1.opp d, (X.2.out_opp d).trans (by rw [hd]; rfl)⟩)
        rw [hd₀, hx₀, hd₁, hx₁ _ _ hx, dartPoint_opp, hκ.opp, dartPoint_opp] at h4
        have h5 := (M'.linkIndex_markAt_eq_iff_of_not_out ((hκ.out d).trans hd)).2 (h4.1 h3)
        rwa [M'.linkIndex.injective h5]
      · have h3 := (M.linkIndex_markAt_eq_iff_of_out hd).1 rfl
        have h4 := hruns (.inl ⟨d, hd⟩) (.inr (M.linkMarking.markAt d))
        rw [hd₀, hx₀, hd₁, hx₁ _ _ hx] at h4
        have h5 := (M'.linkIndex_markAt_eq_iff_of_out ((hκ.out d).trans hd)).2 (h4.1 h3)
        rwa [M'.linkIndex.injective h5]
    · have h3 := hruns (.inr x) (.inr y)
      rw [hx₀, hx₀, hx₁ _ _ hx, hx₁ _ _ hy] at h3
      rw [M.mem_linkArcs_iff_runs, M'.mem_linkArcs_iff_runs, h3]
  refine hτ.isMadeBy hκ hs hd hl hl' fun x x' hx => ?_
  have h3 : i x = (M.mark (M.linkIndex x)).1 := congrArg Sigma.fst (h.apply_zero x)
  have h4 : e (i x) = (M'.mark (M'.linkIndex x')).1 := congrArg Sigma.fst ((h.mem_iff x x').1 hx)
  have h5 : ∀ l, M.linkMarking.markLocation x = .inr l ↔
      M'.linkMarking.markLocation x' = .inr (ρ l) := fun l => by
    rw [M.markLocation_eq_inr_iff, M'.markLocation_eq_inr_iff, ← h3, ← h4, (hT.2.1 _ _).1 (hρ l),
      e.injective.eq_iff]
  rcases h6 : M.linkMarking.markLocation x with d | l
  · rcases h7 : M'.linkMarking.markLocation x' with d' | l'
    · trivial
    · obtain ⟨l, rfl⟩ := ρ.surjective l'
      rw [(h5 l).2 h7] at h6
      simp at h6
  · rw [(h5 l).1 h6]
    exact Or.inl (hρ l)

end FurtherTheorems.TangleCobordism
