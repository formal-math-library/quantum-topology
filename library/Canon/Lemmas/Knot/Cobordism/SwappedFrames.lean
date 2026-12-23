/-
Two circles that change places, as isotopies of the plane.
-/
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Knot.Cobordism.Shift
import Canon.Lemmas.Knot.Cobordism.SwapTrack
import Canon.Lemmas.Knot.FlatLink
import Canon.Lemmas.Knot.FrameRename

/-!
# Frames of two circles that change places

Two round circles lie side by side in the plane.  In one isotopy of the plane they change places, in
another one they turn around themselves, and both end at the same frame.  A step of a movie that
gives the two free loops of a code their old names is shown by the first one, and a step that
exchanges them by the second one.

## Main results

* `Knot.SwapTrack.exists_isShownBy`: the two isotopies between the two frames.
-/

open Diagram
open scoped Manifold ContDiff

noncomputable section

namespace Knot.SwapTrack

variable {X : Σ P : PD, P.Orientation} (hX : X.1.numCrossings = 0) (p : Fin X.1.loops ≃ Fin 2)
  (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2)
  (hL : ∀ i t, L i t 2 = 0)

/-- The plane diagram of two curves in the plane `x₂ = 0`. -/
def flatDiagram : PlaneDiagram 2 :=
  PlaneDiagram.ofLinkInjective L (vertProj_deriv_ne_zero_of_flat L hL)
    (sameParam_of_vertProj_eq_of_flat L hL)

theorem crossings_flatDiagram : (flatDiagram L hL).crossings = ∅ :=
  PlaneDiagram.crossings_ofLinkInjective _ _ _

theorem isProjectionOf_flatDiagram : (flatDiagram L hL).IsProjectionOf L :=
  PlaneDiagram.isProjectionOf_ofLinkInjective _ _ _

/-- Two curves in the plane `x₂ = 0` as a frame of a code without crossings. -/
def flatFrame : Frame X where
  n := 2
  link := L
  diagram := flatDiagram L hL
  isProjectionOf := isProjectionOf_flatDiagram L hL
  comp d := (Fin.cast hX d.1).elim0
  par d := (Fin.cast hX d.1).elim0
  isMarking := by
    refine ⟨fun d => (Fin.cast hX d.1).elim0, fun c => (Fin.cast hX c).elim0,
      fun c => (Fin.cast hX c).elim0, fun c => (Fin.cast hX c).elim0, ?_,
      fun d => (Fin.cast hX d.1).elim0, ?_⟩
    · rw [crossings_flatDiagram]
      exact ⟨fun c _ => (Fin.cast hX c).elim0, fun c _ => (Fin.cast hX c).elim0,
        fun p hp => hp.elim⟩
    · simpa [crossings_flatDiagram] using Fintype.card_congr p
  loop := p.trans (Equiv.subtypeUnivEquiv fun i θ => by
    rw [crossings_flatDiagram]
    exact Set.notMem_empty _).symm

variable {L} {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2}
  {hL} {hL' : ∀ i t, L' i t 2 = 0}

/-- A family of links in the plane `x₂ = 0` is an isotopy of the plane. -/
theorem isShownBy_of_isTrace {E : LinkCobordism L L'}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2}
    {e : Equiv.Perm (Fin 2)} (hE : IsTrace (flatFrame hX p L hL) (flatFrame hX p L' hL') E Φ e)
    (hΦ : ∀ t i θ, Φ t i θ 2 = 0) {s : MovieStep X X} (hs : s.kind = .isotopy)
    (hl : ∀ j j', s.loop j j' ↔ p j' = e (p j)) :
    s.IsShownBy (flatFrame hX p L hL) (flatFrame hX p L' hL') E := by
  refine ⟨flatFrame hX p L hL, flatFrame hX p L' hL', .cylinder _, E, .cylinder _,
    Frame.isPlanarIsotopy_cylinder _, ?_, Frame.isPlanarIsotopy_cylinder _,
    FurtherTheory.isotopicB_compose (LinkCobordism.isotopic_cylinder_stack _)
      (LinkCobordism.isotopic_stack_cylinder _)⟩
  unfold MovieStep.IsRealizedBy
  rw [hs]
  exact ⟨Φ, e, hE, fun t _ => ⟨_, isProjectionOf_flatDiagram (Φ t) (hΦ t)⟩,
    fun d => (Fin.cast hX d.1).elim0, hl, fun _ d => (Fin.cast hX d.1).elim0,
    fun d => (Fin.cast hX d.1).elim0⟩

/-- The circles after the half turn are the circles before it, with other numbers and starting
points. -/
theorem trivialLink_add_pi (i : Fin 2) (θ : ℝ) :
    trivialLink 2 i (θ + Real.pi) = swapped (Equiv.swap 0 1 i) θ := by
  have h := turn_one_trivialLink (Equiv.swap 0 1 i) θ
  rw [Equiv.swap_apply_self] at h
  exact h.symm

include hX in
/-- **Two circles change places, or turn around themselves.**  There are two cobordisms between the
same frames of two circles: the first one shows every step that keeps the names of the circles, and
the second one every step that exchanges them.  A homeomorphism of space-time carries the second
cobordism onto the first one. -/
theorem exists_isShownBy : ∃ (F G : Frame X) (S T : LinkCobordism F.link G.link),
    (∀ s : MovieStep X X, s.kind = .isotopy → (∀ j j', s.loop j j' ↔ p j' = p j) →
      s.IsShownBy F G S) ∧
    (∀ s : MovieStep X X, s.kind = .isotopy →
      (∀ j j', s.loop j j' ↔ p j' = Equiv.swap 0 1 (p j)) → s.IsShownBy F G T) ∧
    ∃ ψ : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3) × ℝ,
      ψ '' T.carrier = S.carrier := by
  have h0 : LinkCobordism.trackProfile 0 = 0 := LinkCobordism.trackProfile_of_le (by norm_num)
  have h1 : LinkCobordism.trackProfile 1 = 1 := LinkCobordism.trackProfile_of_ge (by norm_num)
  refine ⟨flatFrame hX p (trivialLink 2) fun _ _ => rfl, flatFrame hX p swapped fun _ _ => rfl,
    turned, straight, fun s hs hl => isShownBy_of_isTrace hX p
      (Φ := fun t => motion.moveLink (trivialLink 2) (LinkCobordism.trackProfile t))
      (e := Equiv.refl _) ⟨motion.contDiff_moveLink _ LinkCobordism.contDiff_trackProfile, ?_,
        fun i θ => ?_, fun _ _ _ => Iff.rfl⟩ (fun _ _ _ => rfl) hs hl,
    fun s hs hl => isShownBy_of_isTrace hX p
      (Φ := fun t => (trivialLink 2).shift fun _ => LinkCobordism.trackProfile t * Real.pi)
      (e := Equiv.swap 0 1) ⟨fun i => ((trivialLink 2).contDiff i).comp (contDiff_snd.add
        ((LinkCobordism.contDiff_trackProfile.comp contDiff_fst).mul contDiff_const)), ?_,
        fun i θ => ?_, fun _ _ x => ?_⟩ (fun _ _ _ => rfl) hs hl,
    (motion.levelDiffeo LinkCobordism.contDiff_trackProfile 1).toHomeomorph,
    motion.image_levelDiffeo _ LinkCobordism.contDiff_trackProfile⟩
  · exact (congrArg _ h0).trans (motion.moveLink_zero _)
  · exact congrArg (fun a => motion.moveLink (trivialLink 2) a i θ) h1
  · ext i θ : 2
    rw [Link.shift_apply, h0, zero_mul, add_zero]
    rfl
  · exact (congrArg (fun a => trivialLink 2 i (θ + a)) ((congrArg (· * Real.pi) h1).trans
      (one_mul _))).trans (trivialLink_add_pi i θ)
  · exact (Set.ext_iff.1 (Link.carrier_shift _ _) x).symm

end Knot.SwapTrack
