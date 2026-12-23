/-
A circle that is born and dies presents the same cobordism, whichever way it runs.
-/
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.GrownFill
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.Room
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.SphereMovie
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.SphereTurned

/-!
# Spheres, whichever way they are directed

Between its birth and its death a circle sweeps out a sphere.  If it runs the other way, then the
sphere has the other orientation, and half a turn carries the one to the other.

## Main results

* `FurtherNotions.presentIsotopic_of_interaction`: the two movies present isotopic cobordisms between
  tangles.
-/

open BarNatan Diagram Knot Set
open scoped Manifold ContDiff

namespace FurtherNotions

/-- A round disc is the image of the unit disc. -/
theorem exists_image_closedBall_eq {r : ℝ} (hr : 0 < r) :
    ∃ g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2),
      g '' Metric.closedBall 0 1 = Metric.closedBall 0 r := by
  refine ⟨(ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')).toDiffeomorph, ?_⟩
  show (fun x => r • x) '' _ = _
  rw [image_smul, smul_closedBall r 0 zero_le_one, smul_zero, mul_one, Real.norm_of_nonneg hr.le]

variable {s : List Bool} {X X' : OrientedTangleDiagram s} {b : Bool}

/-- **The movie of a sphere.**  A circle is born and dies in a region of the tangle diagram `X`,
which has room for it in the frame `Z` of the whole diagram. -/
theorem showsLevels_sphere {E : TangleContext s []} {t : TangleStep X X'} {t' : TangleStep X' X}
    (ht : t.interaction = some ⟨[], _, _, .birth b⟩)
    (ht' : t'.interaction = some ⟨[], _, _, .death b⟩)
    (hk : ∀ v v', t'.Keeps v' v ↔ t.Keeps v v') {r : Fin X.regions} (G₀ : Grown b X X' r)
    (hG₀ : ∀ v v', t.Keeps v v' ↔ G₀.strand (X.curve v) = X'.curve v')
    {M : TangleMovie (E.fill X) (E.fill X)}
    (hM : E.IsPlaced (((TangleMovie.nil X).snoc t).snoc t') M) {Z : Frame (E.fill X).toCode}
    {C : Fin (E.fill X).regions → Set (EuclideanSpace ℝ (Fin 2))}
    (hC : ShowsRegions (E.fill X) Z C)
    (hr : Metric.closedBall 0 2 ⊆ C ((fillAssembly E X).innerRegion ⟨0, r⟩)) :
    ShowsLevels M Z Z Z.link 0 sphereTime fun _ => 0 := by
  obtain ⟨G, -, hG⟩ := exists_grown_fill E G₀ hG₀
  obtain ⟨K, hap, C', B, hC', -, hB⟩ := G.exists_birth hC hr
  have hL := hasTwoLevels_of_birth (c := 0) hB
  cases hM with | snoc hM _ ρ₂ τ₂ ρ₂' hρ₂ hτ₂ hρ₂' hK₂ =>
  cases hM with | snoc hM _ ρ₁ τ₁ ρ₁' hρ₁ hτ₁ hρ₁' hK₁ =>
  cases hM
  obtain ⟨e₁, q₁, π₁, h₁, rfl⟩ := exists_relabel ρ₁ hρ₁
  obtain ⟨e₂, q₂, π₂, h₂, rfl⟩ := exists_relabel ρ₂ hρ₂
  have k1 := ShowsLevels.birth G hC hr hC' hB (hτ₁.1.trans ht) hρ₁'
    (fun v v' => (hK₁ v v').trans (hG v v')) (showsLevels_single h₁ fun x =>
      (B.mem_carrier_zero x).symm.trans (hL x 0)) hL
  have k2 := ShowsLevels.death G hC hr hC' hB (hτ₂.1.trans ht') hρ₂'
    (fun v v' => (hK₂ v v').trans ((share_swap E hk v' v).trans (hG v' v)))
    (k1.relabel ⟨C', hC'⟩ h₂ fun x => (B.mem_carrier_one x).symm.trans (hL x 1))
    fun x t => hL x (1 - t)
  simp only [id, sub_zero, sub_self, inTurn_const] at k2
  exact k2

/-- A tangle diagram without crossings has none inside its surroundings. -/
theorem notMem_innerCrossings (hX : X.numCrossings = 0) (E : TangleContext s []) (c) :
    c ∉ innerCrossings E X := fun h => by
  obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective c
  obtain rfl : i = 0 := (congrArg Sigma.fst (Equiv.symm_apply_apply _ _)).symm.trans h
  exact (Fin.cast hX c).elim0

/-- **A sphere turned over.**  Movies in which a circle is born in an empty diagram and dies present
isotopic cobordisms between tangles, whichever way the circle runs. -/
theorem presentIsotopic_of_interaction {X X₁ X₂ : OrientedTangleDiagram []}
    (hX : X.numCrossings = 0 ∧ X.arcs.loops = 0 ∧ X.regions = 1)
    {t₁ : TangleStep X X₁} {t₁' : TangleStep X₁ X} {t₂ : TangleStep X X₂} {t₂' : TangleStep X₂ X}
    (h₁ : t₁.interaction = some ⟨[], _, _, .birth true⟩)
    (h₁' : t₁'.interaction = some ⟨[], _, _, .death true⟩)
    (h₂ : t₂.interaction = some ⟨[], _, _, .birth false⟩)
    (h₂' : t₂'.interaction = some ⟨[], _, _, .death false⟩) :
    PresentIsotopic (((TangleMovie.nil X).snoc t₁).snoc t₁')
      (((TangleMovie.nil X).snoc t₂).snoc t₂') := by
  intro E M M' hM hM'
  have he : IsEmpty X.arcs.Mark := by
    refine ⟨fun c => ?_⟩
    rcases c with (q | c) | l
    · exact q.elim0
    · exact (Fin.cast hX.1 c.1).elim0
    · exact (Fin.cast hX.2.1 l).elim0
  obtain ⟨r, G, hG⟩ := exists_grown_of_birth h₁
  obtain ⟨r', G', hG'⟩ := exists_grown_of_birth h₂
  obtain rfl : r = r' := Fin.cast_injective hX.2.2 (Subsingleton.elim _ _)
  -- a frame with room for the circle
  obtain ⟨Z, C, hC, hr⟩ := exists_showsRegions_closedBall (E.fill X)
    ((fillAssembly E X).innerRegion ⟨0, r⟩) 2
  have hD : IsDiscAround Z (innerCrossings E X) (Metric.closedBall 0 2) :=
    ⟨exists_image_closedBall_eq two_pos, fun c => iff_of_false
      (fun h => hC.diagram_notMem _ _ (hr h)) (notMem_innerCrossings hX.1 E c)⟩
  -- the two cobordisms
  obtain ⟨W, N, σ, J, S, h1, h2, h3, h4⟩ :=
    showsLevels_sphere h₁ h₁' (fun v => (he.false v).elim) G hG hM hC hr
  obtain ⟨W', N', σ', J', S', h1', h2', h3', h4'⟩ :=
    showsLevels_sphere h₂ h₂' (fun v => (he.false v).elim) G' hG' hM' hC hr
  refine ⟨N.snoc σ, N'.snoc σ', _, Z, Z, S, S', J, J', h1, h1', hD, hD, ⟨C, hC⟩, ⟨C, hC⟩, h2, h3,
    h2', h3', ?_⟩
  have hl : ∀ x t, (x, t) ∈ S.carrier ↔
      x ∈ Z.link.carrier ∨ IsLevel (capProfile (sphereTime t)) x := fun x t => by
    rw [h4, or_iff_left (not_isLevel_zero _)]
  have hc : ∀ t, capProfile (sphereTime t) ≤ 2 := fun t => capProfile_le _
  exact isotopicOver_of_sphere_turned (q := fun t => capProfile (sphereTime t))
    (contDiff_capProfile.continuous.comp continuous_sphereTime) (t₁ := 11 / 256) (t₂ := 11 / 32)
    (by norm_num) (by norm_num) (by norm_num) (fun t ht => capProfile_neg (sphereTime_lt ht))
    (fun t ht => capProfile_pos (lt_sphereTime ht)) two_pos (fun t => by linarith [hc t])
    (Set.ext fun ⟨x, t⟩ => (h4 x t).trans (h4' x t).symm)
    (fun x hx t => (hl x t).trans (or_iff_left fun h => hx (h.mem_vertCylinder (hc t))))
    fun x hx t => (hl x t).trans (or_iff_right fun h => hC.link_notMem h (hr hx))

end FurtherNotions
