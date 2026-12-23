/-
A surface without births from a positive diagram of a torus knot to the empty link.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.FramedPresentations
import Canon.Knot.BallSurface.Proofs.BottomMeeting
import Canon.Knot.BallSurface.Proofs.StackEuler
import Canon.Lasagna.KhovanovTheory.Proofs.DrawnRecord
import Canon.Lemmas.FloerApplications.HaydenSundberg.ReverseHessian
import Canon.Lemmas.FloerLinks.MovieDegree.Euler
import Canon.Lemmas.Knot.TorusKnotDiagram
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.ReachingBottom
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TorusSurface.Branches
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TorusSurface.Euler

/-!
# The surface of a torus knot, upside down

The surface of two discs with `k` half-twisted bands, upside down, leads from a torus knot to the
empty link.  Joined to the drawn link of the positive diagram with `k` crossings it has no births
and the Euler characteristic of Seifert's algorithm.

## Main result

* `FurtherProofs.HaydenSundberg.exists_torusKnot_cobordism`.
-/

noncomputable section

open scoped Manifold
open AlgebraicTopology FarFloer.HaydenSundberg Knot
open Lasagna (DrawnRecord)

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The link of a frame is, with its diagram, that of a record. -/
theorem exists_record_of_frame {P : Diagram.PD} {o : P.Orientation} (F : Frame ⟨P, o⟩) :
    ∃ (R : DrawnRecord) (σ : Fin F.n ≃ Fin R.frame.n), (∀ i s, F.link i s = R.link (σ i) s) ∧
      R.diagram.toCode.1 = P ∧
      ((∀ c, P.sign o c = 1) → ∀ c, R.diagram.toCode.1.sign R.diagram.toCode.2 c = 1) := by
  obtain ⟨T, hT⟩ := BarNatan.OrientedTangleDiagram.exists_toCode_eq P o
  suffices key : ∀ (C : Σ P : Diagram.PD, P.Orientation) (G : Frame C), C = T.toCode →
      ∀ σ : Fin F.n ≃ Fin G.n, (∀ i s, F.link i s = G.link (σ i) s) →
        ∃ (R : DrawnRecord) (σ : Fin F.n ≃ Fin R.frame.n),
          (∀ i s, F.link i s = R.link (σ i) s) ∧ R.diagram.toCode = C by
    obtain ⟨R, σ, hσ, hR⟩ := key _ (BarNatan.normFrame F) hT.symm (Equiv.refl _) fun _ _ => rfl
    refine ⟨R, σ, hσ, congrArg Sigma.fst hR, fun h => ?_⟩
    rw [hR]
    exact h
  intro C G hC σ hσ
  subst hC
  exact ⟨⟨T.ofFrame G, T.frameOfFrame G, BarNatan.OrientedTangleDiagram.isPlaneRecord_ofFrame T G⟩,
    σ, hσ, rfl⟩

/-- A diagram of a link is that of a drawn link to which a track leads from it. -/
theorem exists_record_of_isDiagramOf {n : ℕ} {P : Diagram.PD} {o : P.Orientation}
    {L : Link 𝓘(ℝ, E3) E3 n} (h : P.IsDiagramOf o L) :
    ∃ (R : DrawnRecord) (M : Link 𝓘(ℝ, E3) E3 n) (σ : Fin n ≃ Fin R.frame.n), L.IsotopicB M ∧
      (∀ i s, M i s = R.link (σ i) s) ∧ R.diagram.toCode.1 = P ∧
      ((∀ c, P.sign o c = 1) → ∀ c, R.diagram.toCode.1.sign R.diagram.toCode.2 c = 1) := by
  obtain ⟨D, ⟨comp, par, hm⟩, M, h1, h2⟩ := h
  obtain ⟨R, σ, hσ, h3⟩ := exists_record_of_frame
    ⟨n, M, D, h2, comp, par, hm, (finCongr hm.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  exact ⟨R, M, σ, h1, hσ, h3⟩

variable {n₀ n₁ k : ℕ} {L₀ : Link 𝓘(ℝ, E3) E3 n₀} {L₁ : Link 𝓘(ℝ, E3) E3 n₁}
  {S : Knot.LinkCobordism L₀ L₁}

/-- Every component of two discs with bands, upside down, reaches the time zero. -/
theorem exists_snd_eq_zero_reverse_of_isBandSurface (hS : IsBandSurface k S) :
    ∀ p : S.reverse.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0 := by
  rintro ⟨p, hp⟩
  obtain ⟨p', hp', e⟩ := S.reverse_surface.subset hp
  obtain ⟨C, hCS, hC, hpC, q, hq, h1⟩ := exists_isPreconnected_of_isBandSurface hS hp'
  refine exists_snd_eq_zero_of_isPreconnected (hC.image timeFlip timeFlip.continuous.continuousOn)
    ((Set.image_mono hCS).trans S.reverse_surface.superset) ⟨p, hp⟩ ⟨p', hpC, e⟩ ⟨q, hq, rfl⟩ ?_
  rw [timeFlip_apply, h1, sub_self]

/-- **A surface without births from a torus knot to the empty link**, on the drawn link of a
positive diagram. -/
theorem exists_torusKnot_cobordism (hk : Odd k) (hgcd : Int.gcd k 2 = 1) :
    ∃ (A B : DrawnRecord) (C : Knot.LinkCobordism A.link B.link), A.frame.n = 1 ∧
      (∀ c, A.diagram.toCode.1.sign A.diagram.toCode.2 c = 1) ∧
      B.diagram.numCrossings = 0 ∧ B.frame.n = 0 ∧ C.reverse.HasPosHessian ∧
      (∀ p : C.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0) ∧
      eulerCharacteristic C.surface = 2 - k ∧
      eulerCharacteristic C.surface =
        A.diagram.toCode.1.numCircles (fun _ => false) - A.diagram.toCode.1.numCrossings ∧
      ∀ {T : Link 𝓘(ℝ, E3) E3 1}, T.toSphere.IsotopicB (torusKnot k 2 hgcd) →
        ∃ Q : Knot.LinkCobordism T A.link, Q.IsTrack := by
  obtain ⟨P, o, ⟨L, hL, hD⟩, -, -, hpos, hcr, hcirc⟩ :=
    exists_isDiagramOfSphere_torusKnot_isPositive (p := k) (q := 2) hk.pos le_rfl hgcd
  obtain ⟨A, M, σ, hLM, hM, hP, hA⟩ := exists_record_of_isDiagramOf hD
  have htrack : ∀ {T : Link 𝓘(ℝ, E3) E3 1}, T.toSphere.IsotopicB (torusKnot k 2 hgcd) →
      ∃ (Q : Knot.LinkCobordism T A.link) (f : T.Isotopy M), Q.IsTrackOf f := fun hT => by
    obtain ⟨f, -⟩ := ((Link.isotopic_of_isotopic_toSphere (hT.trans hL)).trans hLM).exists_isotopy
    exact ⟨f.track σ hM, f, f.isTrackOf_track _ _⟩
  obtain ⟨Y, G, hG, -⟩ := Link.exists_isotopicB_frame
    (Link.ofContDiff (F := E3) Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      fun i => i.elim0)
  have hE : IsEmpty (Fin G.n) := by
    rw [hG]
    infer_instance
  let B : DrawnRecord :=
    ⟨Y.ofFrame G, Y.frameOfFrame G, BarNatan.OrientedTangleDiagram.isPlaneRecord_ofFrame Y G⟩
  have : IsEmpty (Fin B.frame.n) := hE
  obtain ⟨S, hS⟩ := exists_bandCobordism hk B.link
  obtain ⟨Q, f, hQ⟩ := htrack (isotopicB_bandKnot hk hgcd)
  have hχ : eulerCharacteristic (Q.reverse.stack S.reverse).surface = 2 - k := by
    rw [LinkCobordism.eulerCharacteristic_surface_stack, eulerCharacteristic_reverse_surface,
      eulerCharacteristic_reverse_surface,
      Q.eulerCharacteristic_of_traced f.toFun f.contDiff_apply fun t _ x => hQ.2 t x,
      eulerCharacteristic_of_isBandSurface hk hS, zero_add]
  refine ⟨A, B, Q.reverse.stack S.reverse, ?_, hA hpos, ?_, hG, ?_, ?_, hχ, ?_,
    fun hT => (htrack hT).imp fun _ ⟨f, hf⟩ => ⟨_, f, hf⟩⟩
  · exact (Fin.equiv_iff_eq.1 ⟨σ⟩).symm
  · by_contra h
    exact isEmptyElim (G.comp (⟨0, Nat.pos_of_ne_zero h⟩, 0))
  · refine hasPosHessian_reverse_stack ?_ ?_
    · rw [LinkCobordism.reverse_reverse]
      exact hQ.hasPosHessian
    · rw [LinkCobordism.reverse_reverse]
      exact hasPosHessian_of_isBandSurface hS
  · exact exists_snd_eq_zero_of_stack (exists_snd_eq_zero_of_levels (fun t => f.toFun (1 - t))
      (fun i => (f.contDiff_apply i).comp
        (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).prodMk contDiff_snd))
      fun t _ x => (Q.mem_reverse_carrier x t).trans (hQ.2 _ x))
      (exists_snd_eq_zero_reverse_of_isBandSurface hS)
  · rw [hχ, hP, hcr, hcirc]
    push_cast
    ring

end FurtherProofs.HaydenSundberg

end
