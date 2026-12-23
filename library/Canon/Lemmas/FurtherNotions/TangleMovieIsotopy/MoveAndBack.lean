/-
A Reidemeister move and its inverse, in all surroundings.
-/
import Canon.Lemmas.BarNatan.RingsApart.OverAndBack
import Canon.Lemmas.BarNatan.Union.IslandRegions
import Canon.Lemmas.BarNatan.Union.IslandStep
import Canon.Lemmas.Knot.Beside.Step
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.MoveFrames
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.Sphere
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.ThereAndBack

/-!
# A Reidemeister move and its inverse

A link diagram without crossings lies in a hole of a larger diagram.  A Reidemeister move and its
inverse present there the cobordism in which nothing moves: the rest of the diagram is drawn outside
a large disc, and inside it the link moves and comes back the same way.

## Main results

* `FurtherNotions.exists_isMovieOf_there_back`: the movie of a move and its inverse in any surroundings.
* `FurtherNotions.presentIsotopic_there_back`: it presents the cobordism in which nothing moves.
* `FurtherNotions.presentIsotopic_overAndBack`: a ring is moved over the ring beside it and back.
-/

open BarNatan Diagram Knot Set
open scoped Manifold ContDiff

namespace FurtherNotions

variable {s s₀ : List Bool} {X Y : OrientedTangleDiagram s} {L L' : OrientedTangleDiagram s₀}

/-- **The movie of a move and its inverse**, placed into the surroundings `E`. -/
theorem exists_isMovieOf_there_back {E : TangleContext s []} {t : TangleStep X Y}
    {t' : TangleStep Y X} {σ : LocalStep L L'} {σ' : LocalStep L' L}
    (ht : t.interaction = some ⟨s₀, L, L', σ⟩) (ht' : t'.interaction = some ⟨s₀, L', L, σ'⟩)
    (hσ : σ.kind = .reidemeister) (hσ' : σ'.kind = .reidemeister) (hL : L.numCrossings = 0)
    (hL' : ∀ q, ∃ y, L'.arcs.pair (Sum.inl q) = Sum.inr y)
    (hk : ∀ v v', t'.Keeps v' v ↔ t.Keeps v v')
    {κ : (E.fill X).Strand → (E.fill Y).Strand → Prop}
    (hK : ∀ u u', E.arcs.Share (E.seam X) (E.seam Y) (Fin.cases t.Keeps fun _ => Eq) u u' ↔
      κ ((E.fill X).curve u) ((E.fill Y).curve u'))
    (hκ : ∀ x c c', κ (Curves.thru (Sum.inr x)) c → κ (Curves.thru (Sum.inr x)) c' → c = c')
    {Z₀ : Frame (E.fill X).toCode} {Z₁ : Frame (E.fill Y).toCode}
    (h₀ : (E.fill X).IsPlaneRecord Z₀) (h₁ : (E.fill Y).IsPlaneRecord Z₁)
    {C : LinkCobordism Z₀.link Z₁.link} (hC : IsReidemeisterStep Z₀ Z₁ C (stepOfCurves κ))
    {M : TangleMovie (E.fill X) (E.fill X)}
    (hM : E.IsPlaced (((TangleMovie.nil X).snoc t).snoc t') M) :
    ∃ (N : BarNatan.Movie (E.fill X) (E.fill X))
      (J : List (Σ Z : Σ P : PD, P.Orientation, Frame Z)) (S : LinkCobordism Z₀.link Z₀.link),
      N.toTangle = M ∧ IsMovieOf N.toKnot Z₀ J Z₀ S ∧ N.HasPlaneFrames J ∧
        ∀ x r, (x, r) ∈ S.carrier ↔ (x, sphereTime r) ∈ C.carrier := by
  cases hM with | snoc hM _ ρ₂ τ₂ ρ₂' hρ₂ hτ₂ hρ₂' hK₂ =>
  cases hM with | snoc hM _ ρ₁ τ₁ ρ₁' hρ₁ hτ₁ hρ₁' hK₁ =>
  cases hM
  obtain ⟨e₁, q₁, π₁, r₁, rfl⟩ := exists_relabel ρ₁ hρ₁
  obtain ⟨e₁', q₁', π₁', r₁', rfl⟩ := exists_relabel ρ₁' hρ₁'
  obtain ⟨e₂, q₂, π₂, r₂, rfl⟩ := exists_relabel ρ₂ hρ₂
  obtain ⟨e₂', q₂', π₂', r₂', rfl⟩ := exists_relabel ρ₂' hρ₂'
  obtain ⟨τ₁, rfl, b₁⟩ := exists_isRealizedBy_of_made hL hL' hκ hC hσ (hτ₁.1.trans ht) r₁ r₁'
    fun u u' => (hK₁ u u').trans (hK u u')
  obtain ⟨τ₂, rfl, b₂⟩ := exists_isRealizedBy_of_removed hL hL' hκ hC hσ' (hτ₂.1.trans ht') r₂ r₂'
    fun u u' => (hK₂ u u').trans ((share_swap E hk u' u).trans (hK u' u))
  obtain ⟨J, k, k'⟩ := exists_isMovieOf_snoc (exists_isMovieOf_snoc (exists_isMovieOf_snoc
    (exists_isMovieOf_snoc (exists_isMovieOf_snoc (N := BarNatan.Movie.nil _)
      (σ' := .relabel e₁ q₁ π₁ r₁) ⟨[], (isMovieOf_single _ _ _ _ _).2
        ⟨rfl, isPiece_still (isRealizedBy_frame r₁ Z₀)⟩, (Movie.hasPlaneFrames_single _).2 rfl⟩
      (r₁.isPlaneRecord_frame h₀) b₁) (r₁'.symm.isPlaneRecord_frame h₁)
      (isRealizedBy_symm_frame r₁' Z₁)) h₁ (isRealizedBy_frame r₂ Z₁))
      (r₂.isPlaneRecord_frame h₁) b₂) (r₂'.symm.isPlaneRecord_frame h₀)
      (isRealizedBy_symm_frame r₂' Z₀)
  refine ⟨_, J, _, rfl, k, k', ?_⟩
  let Ψ : ℝ → Set (EuclideanSpace ℝ (Fin 3)) := fun r => {x | (x, r) ∈ C.carrier}
  have l₀ : HasLevels Ψ (LinkCobordism.cylinder Z₀.link) fun _ => 0 := fun x _ =>
    (C.mem_carrier_zero x).symm
  have l₁ : HasLevels Ψ (LinkCobordism.cylinder Z₁.link) fun _ => 1 := fun x _ =>
    (C.mem_carrier_one x).symm
  have l : HasLevels Ψ C id := fun _ _ => Iff.rfl
  have l' : HasLevels Ψ C.reverse fun t => 1 - t := fun _ _ => Iff.rfl
  have key := ((((l₀.still.stack l.still).stack l₁.still).stack l₁.still).stack l'.still).stack
    l₀.still
  simp only [inTurn_const, id, sub_zero, sub_self] at key
  exact key

section Island

variable {d : ℕ} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)} {X Y P W V : OrientedTangleDiagram []}

/-- **A move on an island.**  A link diagram `X` without crossings lies in a hole of a larger
diagram, and a Reidemeister move changes it.  The same move is shown by frames of the larger diagram
in which the rest is drawn outside a large disc. -/
theorem exists_isReidemeisterStep_island
    (A₀ : D.Assembly (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) P)
    (A : D.Assembly (withActive X T) W) (A' : D.Assembly (withActive Y T) V)
    (hX : X.numCrossings = 0) {K : X.Strand → Y.Strand → Prop} {F : Frame X.toCode}
    {G : Frame Y.toCode}
    (hF : X.IsPlaneRecord F) (hG : Y.IsPlaneRecord G) {C : LinkCobordism F.link G.link}
    (hC : IsReidemeisterStep F G C (stepOfCurves K)) {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : Bornology.IsBounded B) :
    ∃ (Z : Frame P.toCode) (Z₀ : Frame W.toCode) (Z₁ : Frame V.toCode)
      (C' : LinkCobordism Z₀.link Z₁.link) (R : ℝ), 0 < R ∧ (∀ x ∈ B, ‖x‖ < R) ∧
      (∀ x ∈ Z.link.carrier, R < ‖vertProj x‖) ∧ W.IsPlaneRecord Z₀ ∧ V.IsPlaneRecord Z₁ ∧
      IsReidemeisterStep Z₀ Z₁ C' (stepOfCurves (A.Share A' (Fin.cases K fun _ => Eq))) ∧
      (∀ x r, (x, r) ∈ C'.carrier ↔ (x, r) ∈ C.carrier ∨ x ∈ Z.link.carrier) ∧
      (∀ c, R < ‖Z₀.dartPoint (c, 0)‖) ∧
      ∀ x c c', A.Share A' (Fin.cases K fun _ => Eq) (Curves.thru (Sum.inr x)) c →
        A.Share A' (Fin.cases K fun _ => Eq) (Curves.thru (Sum.inr x)) c' → c = c' := by
  obtain ⟨u, v, hu, hv, huv, hκ⟩ := A₀.exists_stepOfCurves_eq_beside A A' K
  obtain ⟨A₁, hA₁, hbeside⟩ := hC.exists_beside
  obtain ⟨A₂, hA₂, hCA⟩ := C.exists_isCompact_vertProj
  -- the rest lies outside a large disc
  obtain ⟨R, hR₀, hR⟩ := (hB.union (hA₁.union hA₂).isBounded).exists_pos_norm_lt
  obtain ⟨Z, CZ, hZ, hr⟩ :=
    exists_showsRegions_closedBall P (A₀.innerRegion ⟨0, (0 : Fin 1)⟩) (R + 1)
  have hZR : ∀ j θ, R < ‖Z.diagram j θ‖ := fun j θ => by
    by_contra! h
    exact hZ.diagram_notMem j θ (hr (mem_closedBall_zero_iff.2 (h.trans (by linarith))))
  have hCR : ∀ x r, (x, r) ∈ C.carrier → ‖vertProj x‖ < R := fun x r h =>
    hR _ (.inr (.inr (hCA (x, r) h)))
  have hFR : ∀ i θ, ‖F.diagram i θ‖ < R := fun i θ => by
    obtain ⟨_, hc⟩ := C.exists_mem_carrier_of_apply.1 i θ
    rw [F.isProjectionOf.1]
    exact hCR _ _ hc
  have hGR : ∀ i θ, ‖G.diagram i θ‖ < R := fun i θ => by
    obtain ⟨_, hc⟩ := C.exists_mem_carrier_of_apply.2 i θ
    rw [G.isProjectionOf.1]
    exact hCR _ _ hc
  have hZ' : ∀ x ∈ Z.link.carrier, R < ‖vertProj x‖ := fun x hx => by
    obtain ⟨j, θ, rfl⟩ := mem_iUnion.1 hx
    exact Z.isProjectionOf.1 j θ ▸ hZR j θ
  have hav : C.AvoidsLink Z.link := fun p hp hx => (hCR p.1 p.2 hp).not_gt (hZ' _ hx)
  have hFZ : F.diagram.Apart Z.diagram := fun i j θ θ' h => (hFR i θ).not_gt (h ▸ hZR j θ')
  have hGZ : G.diagram.Apart Z.diagram := fun i j θ θ' h => (hGR i θ).not_gt (h ▸ hZR j θ')
  have hP := And.intro hZ.1 (And.intro hZ.2.1 (And.intro hZ.2.2.1 hZ.2.2.2.2))
  refine ⟨Z, F.beside u.toCodeUnion Z hFZ, G.beside v.toCodeUnion Z hGZ, C.beside Z.link hav, R,
    hR₀, fun x hx => hR x (.inl hx), hZ',
    hF.beside_of_closedBall hP hZ.2.2.2.1 u hu hFZ hR₀ (lt_add_one R) hFR hr,
    hG.beside_of_closedBall hP hZ.2.2.2.1 v hv hGZ hR₀ (lt_add_one R) hGR hr, ?_,
    fun x r => Iff.rfl, fun c => ?_, fun x c c' h h' => ?_⟩
  · rw [huv]
    exact hbeside u.toCodeUnion v.toCodeUnion Z hFZ hGZ hav
      (fun p hp j θ h => (hCR p.1 p.2 hp).not_gt (h ▸ hZR j θ))
      fun j θ h => (hR _ (.inr (.inl h))).not_gt (hZR j θ)
  · obtain ⟨a | q, rfl⟩ := u.crossing.surjective c
    · exact (Fin.cast hX a).elim0
    · exact (hZR _ _).trans_eq
        (congrArg norm (Frame.beside_dartPoint_inr u.toCodeUnion F Z hFZ (q, 0)).symm)
  · obtain ⟨q, p⟩ := x
    obtain ⟨a | q, rfl⟩ := u.crossing.surjective q
    · exact (Fin.cast hX a).elim0
    · exact (hκ (Curves.thru (Sum.inr ⟨q, p⟩)) c h).trans
        (hκ (Curves.thru (Sum.inr ⟨q, p⟩)) c' h').symm

end Island

/-- **A Reidemeister move and its inverse** present the cobordism in which nothing moves.  Here a
link diagram without crossings changes in a small disk, where all crossings are made and removed. -/
theorem presentIsotopic_there_back {X Y : OrientedTangleDiagram []} (hX : X.numCrossings = 0)
    {t : TangleStep X Y} {t' : TangleStep Y X} {σ : LocalStep L L'} {σ' : LocalStep L' L}
    (ht : t.interaction = some ⟨s₀, L, L', σ⟩) (ht' : t'.interaction = some ⟨s₀, L', L, σ'⟩)
    (hσ : σ.kind = .reidemeister) (hσ' : σ'.kind = .reidemeister) (hL : L.numCrossings = 0)
    (hL' : ∀ q, ∃ y, L'.arcs.pair (Sum.inl q) = Sum.inr y)
    (hk : ∀ v v', t'.Keeps v' v ↔ t.Keeps v v') {F : Frame X.toCode} {G : Frame Y.toCode}
    (hF : X.IsPlaneRecord F) (hG : Y.IsPlaneRecord G) {C : LinkCobordism F.link G.link}
    (hC : IsReidemeisterStep F G C (stepOfCurves t.Common)) :
    PresentIsotopic (((TangleMovie.nil X).snoc t).snoc t') (.nil X) := by
  intro E M M' hM hM'
  cases hM'
  -- the movie of the island, beside the rest of the diagram
  obtain ⟨Φ, e, -, -, -, -, hT, -⟩ := id hC
  obtain ⟨_, f, hf⟩ := LinkCobordism.isTrack_of_levels hT.1 hT.2.2.2
  obtain ⟨B, hB, hiso⟩ := exists_isotopicOver_there_back hf
  obtain ⟨Z, Z₀, Z₁, C', R, hR, hBR, hZR, h₀, h₁, hC', hl, hd, hκ⟩ :=
    exists_isReidemeisterStep_island (fillAssembly E (.circles 0 Fin.elim0)) (fillAssembly E X)
      (fillAssembly E Y) hX hF hG hC (hB.image contDiff_vertProj.continuous).isBounded
  obtain ⟨N, J, S, rfl, hm, hp, hS⟩ := exists_isMovieOf_there_back ht ht' hσ hσ' hL hL' hk
    (fun u u' => E.arcs.share_iff (E.region X) (E.seam X) (E.isRegionGluing X) (E.region Y)
      (E.seam Y) (E.isRegionGluing Y) (fun i => Fin.cases (fun _ _ => Iff.rfl)
        (fun j => (E.piece j).eq_iff_marks) i) u u') hκ h₀ h₁ hC' hM
  have hD : IsDiscAround Z₀ (innerCrossings E X) (Metric.closedBall 0 R) :=
    ⟨exists_image_closedBall_eq hR, fun c => iff_of_false
      (fun h => (hd c).not_ge (mem_closedBall_zero_iff.1 h)) (notMem_innerCrossings hX E c)⟩
  refine ⟨N, .nil _, Metric.closedBall 0 R, Z₀, Z₀, S, .cylinder _, J, [], rfl, rfl, hD, hD, h₀, h₀,
    hm, hp, (isMovieOf_nil _ _ _ _).2 ⟨rfl, rfl, rfl⟩, Movie.hasPlaneFrames_nil.2 rfl,
    hiso (fun x hx => ?_) (fun x hx h => ?_) (fun x t => (hS x t).trans (hl _ _))
      fun x t => (C'.mem_carrier_zero x).symm.trans (hl x 0)⟩
  · exact mem_closedBall_zero_iff.2 (hBR _ ⟨x, hx, rfl⟩).le
  · exact (hZR x hx).not_ge (mem_closedBall_zero_iff.1 h)

section Rings

open AdditionalLemmas.Rings

set_option synthInstance.maxSize 1024

/-- **A ring is moved over the ring beside it and back.** -/
theorem presentIsotopic_overAndBack : PresentIsotopic overAndBack.toTangle (.nil _) := by
  have hk := TangleStep.keeps_act_iff (arcs true false 2) (.r2Inv true false) others
    (apartRegion true false 2) (apartSeam true false 2) (isRegionGluing_apart true false 2)
    (crossedRegion true false 2) (crossedSeam true false 2) (isRegionGluing_crossed true false 2)
  have hL : ∀ q, ∃ y, (OrientedTangleDiagram.bigon true false).arcs.pair (Sum.inl q) =
    Sum.inr y := by decide +kernel
  refine presentIsotopic_there_back (numCrossings_apart _ _ _) (t := (cross true false 2).toTangle)
    (t' := (separate true false 2).toTangle) rfl rfl rfl rfl rfl hL
    (fun v v' => OrientedPlanarArcCode.share_swap _ (Fin.cases (fun _ _ => Iff.rfl)
      fun _ _ _ => eq_comm) v v') isPlaneRecord_beside isPlaneRecord_crossed
    (C := bigonTrace) ?_
  have h := toKnot_act_of_made (arcs true false 2) others (apartRegion true false 2)
    (apartSeam true false 2) (isRegionGluing_apart true false 2) (crossedRegion true false 2)
    (crossedSeam true false 2) (isRegionGluing_crossed true false 2)
    (σ := .r2Inv true false) rfl rfl hL hk fun x => (Fin.cast (numCrossings_apart _ _ _) x.1).elim0
  have h' : (cross true false 2).toKnot.IsRealizedBy (besideFrame true false 2) crossedFrame
    bigonTrace := isRealizedBy_finger (loops_crossed _ _ _) rfl (loopDart_cross _ _ _)
  exact (h.trans (congrArg stepOfCurves (TangleStep.common_eq hk).symm)) ▸ h'

end Rings

end FurtherNotions
