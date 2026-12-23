/-
The names of the crossings and of the closed curves around the birth of a circle.
-/
import Canon.Lemmas.BarNatan.Assembly.StepCurves
import Canon.Lemmas.BarNatan.RelabelledFrame
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.Grown

/-!
# Names around the birth of a circle

A circle is born inside a link diagram, and the records before and after are relabelled.  The curves
that stay tell how: a curve has two ends, and its direction tells them apart.  So the names that the
darts and the closed curves have in the end are determined, and likewise when the circle dies.

## Main definitions and results

* `FurtherNotions.IsCarried`: a function of the curves, in terms of their ends.
* `FurtherNotions.names_birth`, `FurtherNotions.names_death`: the names after a birth and after a death.
* `FurtherNotions.exists_relabel`, `FurtherNotions.exists_act`: the steps with a given interaction.
-/

open BarNatan

namespace FurtherNotions

open BarNatan.OrientedTangleDiagram (dartOf)
open BarNatan.TangleDiagram (relabel)

/-! ### Names -/

section Names

variable {s : List Bool} {X Y Z : OrientedTangleDiagram s}

/-- The function `f` of the curves is `φ` on their ends, with the directions there, and `π` on the
closed curves. -/
structure IsCarried (f : X.Strand → Y.Strand)
    (φ : ArcEnd (Fin X.numCrossings) (fun _ => 4) s.length →
      ArcEnd (Fin Y.numCrossings) (fun _ => 4) s.length)
    (π : Fin X.arcs.loops → Fin Y.arcs.loops) : Prop where
  thru : ∀ x, f (Curves.thru x) = Curves.thru (φ x)
  closed : ∀ l, f (Curves.closed l) = Curves.closed (π l)
  start : ∀ x, Y.start (φ x) = X.start x

theorem IsCarried.comp {f : X.Strand → Y.Strand} {φ π} (h : IsCarried f φ π)
    {g : Y.Strand → Z.Strand} {ψ σ} (h' : IsCarried g ψ σ) : IsCarried (g ∘ f) (ψ ∘ φ) (σ ∘ π) where
  thru x := (congrArg g (h.thru x)).trans (h'.thru _)
  closed l := (congrArg g (h.closed l)).trans (h'.closed _)
  start x := (h'.start _).trans (h.start x)

/-- The curves determine the ends, as their directions tell the two ends of a curve apart. -/
theorem IsCarried.unique {f : X.Strand → Y.Strand} {φ π} (h : IsCarried f φ π) {ψ σ}
    (h' : IsCarried f ψ σ) : φ = ψ ∧ π = σ := by
  refine ⟨funext fun x => ?_,
    funext fun l => Curves.closed_injective ((h.closed l).symm.trans (h'.closed l))⟩
  rcases Curves.eq_or_eq_of_thru Y.arcs.pair_pair ((h'.thru x).symm.trans (h.thru x)) with e | e
  · exact e
  · have h1 := Y.start_pair (ψ x)
    rw [← e, h.start, h'.start] at h1
    exact absurd h1 (by cases X.start x <;> decide)

/-- A relabelling carries the curves. -/
theorem exists_isCarried {e r π} (h : X.IsRelabelling Y e r π) :
    ∃ f : X.Strand → Y.Strand, IsCarried f (relabel e r) π ∧ Function.Injective f ∧
      ∀ u u', (TangleStep.relabel e r π h).Keeps u u' ↔ f (X.curve u) = Y.curve u' := by
  obtain ⟨R, rfl, rfl, hπ⟩ := h.exists_renaming
  exact ⟨R.strand, ⟨R.strand_thru, hπ, R.start_relabel⟩, R.bijective.1,
    TangleStep.keeps_relabel_iff R h hπ⟩

end Names

section Darts

variable {X Y : OrientedTangleDiagram []}

theorem dartOf_relabel {e r π} (h : X.IsRelabelling Y e r π) (x) :
    dartOf (relabel e r x) = h.mapDart (dartOf x) := by
  rcases x with q | x
  · exact q.elim0
  · rfl

variable {b : Bool} {r : Fin X.regions} (G : Grown b X Y r)

theorem Grown.isCarried :
    IsCarried G.strand (relabel G.cross fun _ => 0) fun l => G.loop (.inr l) :=
  ⟨fun _ => rfl, fun _ => rfl, G.start⟩

theorem Grown.dartOf_relabel (x) :
    dartOf (relabel G.cross (fun _ => 0) x) = G.dart (dartOf x) := by
  rcases x with q | ⟨c, p⟩
  · exact q.elim0
  · exact congrArg dartOf (G.relabel_inr c p)

end Darts

section Event

variable {b : Bool} {P Q A B : OrientedTangleDiagram []} {r₀ : Fin P.regions} (G : Grown b P Q r₀)

/-- **The names at a birth.**  The step `τ` is the birth of a circle, between two relabellings.  If
the three steps keep the curves that were there before the new circle of `G`, then they keep the
names. -/
theorem names_birth {r₁ : Fin A.regions} (G₁ : Grown b A B r₁) {e r π}
    (h : P.IsRelabelling A e r π) {e' r' π'} (h' : B.IsRelabelling Q e' r' π') {τ : TangleStep A B}
    (hτ : ∀ v v', τ.Keeps v v' ↔ G₁.strand (A.curve v) = B.curve v')
    (hK : ∀ u u', (∃ v v', (TangleStep.relabel e r π h).Keeps u v ∧ τ.Keeps v v' ∧
      (TangleStep.relabel e' r' π' h').Keeps v' u') ↔ G.strand (P.curve u) = Q.curve u') :
    (∀ x, h'.mapDart (G₁.dart (h.mapDart x)) = G.dart x) ∧
      ∀ l, π' (G₁.loop (.inr (π l))) = G.loop (.inr l) := by
  obtain ⟨f, hf, -, hk⟩ := exists_isCarried h
  obtain ⟨f', hf', -, hk'⟩ := exists_isCarried h'
  have key : f' ∘ G₁.strand ∘ f = G.strand := funext fun x => by
    obtain ⟨u, rfl⟩ := P.curve_surjective x
    obtain ⟨u', hu'⟩ := Q.curve_surjective (G.strand (P.curve u))
    obtain ⟨v, v', h1, h2, h3⟩ := (hK u u').2 hu'.symm
    rw [← hu', ← (hk' v' u').1 h3, ← (hτ v v').1 h2, ← (hk u v).1 h1]
    rfl
  obtain ⟨h1, h2⟩ := (key ▸ (hf.comp G₁.isCarried).comp hf' :).unique G.isCarried
  refine ⟨fun x => ?_, congrFun h2⟩
  have h3 := congrArg dartOf (congrFun h1 (Sum.inr ⟨x.1, x.2⟩))
  exact (((dartOf_relabel h' _).trans (congrArg h'.mapDart ((G₁.dartOf_relabel _).trans
    (congrArg G₁.dart (dartOf_relabel h _))))).symm.trans h3).trans (G.dartOf_relabel _)

/-- **The names at a death.**  The step `τ` is the death of a circle, between two relabellings.  If
the three steps keep the curves other than the circle of `G`, then they keep the names. -/
theorem names_death {r₁ : Fin B.regions} (G₁ : Grown b B A r₁) {e r π}
    (h : Q.IsRelabelling A e r π) {e' r' π'} (h' : B.IsRelabelling P e' r' π') {τ : TangleStep A B}
    (hτ : ∀ v v', τ.Keeps v v' ↔ G₁.strand (B.curve v') = A.curve v)
    (hK : ∀ u u', (∃ v v', (TangleStep.relabel e r π h).Keeps u v ∧ τ.Keeps v v' ∧
      (TangleStep.relabel e' r' π' h').Keeps v' u') ↔ G.strand (P.curve u') = Q.curve u) :
    (∀ x, h.mapDart (G.dart (h'.mapDart x)) = G₁.dart x) ∧
      ∀ l, π (G.loop (.inr (π' l))) = G₁.loop (.inr l) := by
  obtain ⟨f, hf, -, hk⟩ := exists_isCarried h
  obtain ⟨f', hf', hi, hk'⟩ := exists_isCarried h'
  have key : f ∘ G.strand ∘ f' = G₁.strand := funext fun x => by
    obtain ⟨u', hu'⟩ := P.curve_surjective (f' x)
    obtain ⟨u, hu⟩ := Q.curve_surjective (G.strand (P.curve u'))
    obtain ⟨v, v', h1, h2, h3⟩ := (hK u u').2 hu.symm
    obtain rfl : B.curve v' = x := hi (((hk' v' u').1 h3).trans hu')
    rw [(hτ v v').1 h2, ← (hk u v).1 h1, hu, hu']
    rfl
  obtain ⟨h1, h2⟩ := (key ▸ (hf'.comp G.isCarried).comp hf :).unique G₁.isCarried
  refine ⟨fun x => ?_, congrFun h2⟩
  have h3 := congrArg dartOf (congrFun h1 (Sum.inr ⟨x.1, x.2⟩))
  exact (((dartOf_relabel h _).trans (congrArg h.mapDart ((G.dartOf_relabel _).trans
    (congrArg G.dart (dartOf_relabel h' _))))).symm.trans h3).trans (G₁.dartOf_relabel _)

end Event

/-! ### Common parts of curves -/

theorem share_comm {d : ℕ} {s₀ s : List Bool} {ss : Fin d → List Bool}
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) s}
    {T : ∀ j, OrientedTangleDiagram (ss j)} {X X' : OrientedTangleDiagram s₀}
    {U U' : OrientedTangleDiagram s} (A : D.Assembly (withActive X T) U)
    (A' : D.Assembly (withActive X' T) U') (u v) :
    A.Share A' (Fin.cases (fun _ _ => False) fun _ => Eq) u v ↔
      A'.Share A (Fin.cases (fun _ _ => False) fun _ => Eq) v u := by
  have h : ∀ i c c', Fin.cases (motive := fun i => (withActive X T i).Strand →
      (withActive X' T i).Strand → Prop) (fun _ _ => False) (fun _ => Eq) i c c' ↔
      Fin.cases (motive := fun i => (withActive X' T i).Strand → (withActive X T i).Strand → Prop)
        (fun _ _ => False) (fun _ => Eq) i c' c :=
    Fin.cases (fun _ _ => Iff.rfl) fun _ _ _ => eq_comm
  exact or_congr (exists_congr fun _ => and_comm) (exists_congr fun i => exists_comm.trans
    (exists_congr fun c => exists_congr fun c' => and_congr (h i c' c) and_comm))

/-! ### Steps -/

/-- A step without an interaction is a relabelling. -/
theorem exists_relabel {s : List Bool} : ∀ {X Y : OrientedTangleDiagram s} (ρ : TangleStep X Y),
    ρ.interaction = none → ∃ e r π h, ρ = .relabel e r π h
  | _, _, .act .., h => nomatch h
  | _, _, .relabel e r π h, _ => ⟨e, r, π, h, rfl⟩

/-- A step with an interaction is this interaction, inside a larger diagram. -/
theorem exists_act {s s₀ : List Bool} {L L' : OrientedTangleDiagram s₀} {σ : LocalStep L L'}
    {A B : OrientedTangleDiagram s} (τ : TangleStep A B) (h : τ.interaction = some ⟨s₀, L, L', σ⟩) :
    ∃ (d : ℕ) (ss : Fin d → List Bool)
      (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) s)
      (T : ∀ j, OrientedTangleDiagram (ss j)) (m : ℕ) (J : D.PieceRegion (withActive L T) → Fin m)
      (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
      (hJ : D.IsRegionGluing (withActive L T) J)
      (m' : ℕ) (J' : D.PieceRegion (withActive L' T) → Fin m')
      (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
      (hJ' : D.IsRegionGluing (withActive L' T) J'),
      (⟨A, B, τ⟩ : Σ A B : OrientedTangleDiagram s, TangleStep A B) =
        ⟨_, _, .act D σ T J ν hJ J' ν' hJ'⟩ := by
  cases τ with
  | relabel => exact nomatch h
  | act D σ' T J ν hJ J' ν' hJ' =>
    cases h
    exact ⟨_, _, D, T, _, J, ν, hJ, _, J', ν', hJ', rfl⟩

end FurtherNotions
