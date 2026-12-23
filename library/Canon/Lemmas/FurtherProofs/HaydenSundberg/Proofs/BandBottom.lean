/-
Components of the surface of a band disc reach the knot.
-/
import Canon.Knot.BallSurface.Proofs.BottomMeeting
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.MoviePieces
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.ReachingBottom

/-!
# The surface of a band disc has no component away from the knot

Every step of a movie but a birth has only components that reach the time zero, and isotopies
relative to the boundary and stacks keep this.  So every component of the surface presented by a
saddle along a band and a capping movie meets the knot.

## Main results

* `FurtherProofs.HaydenSundberg.exists_snd_eq_zero_of_isShownBy`;
* `FurtherProofs.HaydenSundberg.exists_snd_eq_zero_of_isCappingMovie`;
* `FurtherProofs.HaydenSundberg.exists_snd_eq_zero_of_bandMovie`.
-/

noncomputable section

open Set Knot Knot.HaydenSundberg FarFloer.HaydenSundberg
open scoped Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

section

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- An isotopy relative to the boundary keeps the property that every component reaches the time
zero. -/
theorem exists_snd_eq_zero_of_isotopicB {S T : LinkCobordism L₀ L₁} (h : S.IsotopicB T)
    (hT : ∀ p : T.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0) (p : S.surface) :
    ∃ q ∈ connectedComponent p, q.1.2 = 0 := by
  obtain ⟨ψ, -, -, hfix, him, -⟩ := h.symm
  have hslab : ∀ q : EuclideanSpace ℝ (Fin 3) × ℝ,
      (0 ≤ (ψ 1 q).2 ∧ (ψ 1 q).2 ≤ 1) ↔ 0 ≤ q.2 ∧ q.2 ≤ 1 := fun q => by
    by_cases hq : q.2 ≤ 0 ∨ 1 ≤ q.2
    · rw [hfix 1 q hq]
    · have hq' : ¬((ψ 1 q).2 ≤ 0 ∨ 1 ≤ (ψ 1 q).2) := fun hq' =>
        hq (by rwa [(ψ 1).injective (hfix 1 (ψ 1 q) hq')] at hq')
      push Not at hq hq'
      exact iff_of_true ⟨hq'.1.le, hq'.2.le⟩ ⟨hq.1.le, hq.2.le⟩
  let f : T.surface → S.surface := fun q =>
    ⟨ψ 1 q, him ▸ mem_image_of_mem _ q.2.1, (hslab q).2 q.2.2⟩
  have hf : Continuous f := ((ψ 1).continuous.comp continuous_subtype_val).subtype_mk _
  obtain ⟨r, hr, hrp⟩ := him.symm.subset p.2.1
  let r' : T.surface := ⟨r, hr, (hslab r).1 (by rw [hrp]; exact p.2.2)⟩
  obtain ⟨q, hq, h0⟩ := hT r'
  refine ⟨f q, ?_, show (ψ 1 q.1).2 = 0 by rw [hfix 1 _ (.inl h0.le), h0]⟩
  rw [← show f r' = p from Subtype.ext hrp]
  exact hf.image_connectedComponent_subset _ (mem_image_of_mem f hq)

end

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {S E : LinkCobordism F.link G.link} {s : MovieStep X Y}
  {J : List (Σ W : Σ P : Diagram.PD, P.Orientation, Frame W)}

/-- Every component of the surface of a trace reaches the time zero. -/
theorem exists_snd_eq_zero_of_isTrace
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    {e : Fin F.n ≃ Fin G.n} (h : IsTrace F G E Φ e) (p : E.surface) :
    ∃ q ∈ connectedComponent p, q.1.2 = 0 :=
  exists_snd_eq_zero_of_levels Φ h.1 h.2.2.2 p

/-- Every component of the surface of an elementary cobordism reaches the time zero, unless it is
a birth. -/
theorem exists_snd_eq_zero_of_isRealizedBy (hs : s.kind ≠ .birth) (h : s.IsRealizedBy F G E)
    (p : E.surface) : ∃ q ∈ connectedComponent p, q.1.2 = 0 := by
  unfold MovieStep.IsRealizedBy at h
  split at h
  · obtain ⟨Φ, e, hΦ, -⟩ := h
    exact exists_snd_eq_zero_of_isTrace hΦ p
  · obtain ⟨Φ, e, -, -, -, -, hΦ, -⟩ := h
    exact exists_snd_eq_zero_of_isTrace hΦ p
  · exact absurd ‹_› hs
  · exact exists_snd_eq_zero_of_isDeathStep h p
  · exact exists_snd_eq_zero_of_isSaddleStep h p

/-- Every component of the surface that shows a step reaches the time zero, unless the step is a
birth. -/
theorem exists_snd_eq_zero_of_isShownBy (hs : s.kind ≠ .birth) (h : s.IsShownBy F G E) :
    ∀ p : E.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0 := by
  obtain ⟨F', G', I, E', I', ⟨Φ, e, hI, -⟩, hE, ⟨Φ', e', hI', -⟩, hiso⟩ := h
  exact exists_snd_eq_zero_of_isotopicB hiso (exists_snd_eq_zero_of_stack
    (exists_snd_eq_zero_of_stack (exists_snd_eq_zero_of_isTrace hI)
      (exists_snd_eq_zero_of_isRealizedBy hs hE)) (exists_snd_eq_zero_of_isTrace hI'))

/-- Every component of a surface presented by a capping movie reaches the time zero. -/
theorem exists_snd_eq_zero_of_isCappingMovie {m : Knot.Movie X Y} (hm : IsCappingMovie m)
    (h : m.Represents F J G S) : ∀ p : S.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0 :=
  induction_of_isCappingMovie
    (P := fun _ _ S => ∀ p : S.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0)
    (fun F => exists_snd_eq_zero_of_levels (fun _ => F.link)
      (fun i => (F.link.contDiff i).comp contDiff_snd) fun _ _ _ => Iff.rfl)
    (fun hs h => exists_snd_eq_zero_of_isRealizedBy (by rcases hs with h | h | h <;> simp [h]) h)
    (fun h h' => exists_snd_eq_zero_of_stack h h')
    (fun hiso h => exists_snd_eq_zero_of_isotopicB hiso h) hm h

/-- **Every component of the surface of a band disc reaches the time zero**, where the surface
has the knot as its boundary. -/
theorem exists_snd_eq_zero_of_bandMovie {i : Fin 2} {F : Frame knotCode} {Z : Frame emptyCode}
    {m : Knot.Movie (bandCode i) emptyCode} {S : LinkCobordism F.link Z.link}
    (hm : IsCappingMovie m) (h : (bandMovie i m).Represents F J Z S) :
    ∀ p : S.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0 := by
  obtain ⟨J₁, J₂, G, S₁, S₂, h₁, h₂, hiso⟩ := exists_of_represents_comp m h
  exact exists_snd_eq_zero_of_isotopicB hiso (exists_snd_eq_zero_of_stack
    (exists_snd_eq_zero_of_isShownBy (by simp [bandStep, MovieStep.kind])
      ((Movie.represents_single _ F J₁ G S₁).1 h₁).2)
    (exists_snd_eq_zero_of_isCappingMovie hm h₂))

end FurtherProofs.HaydenSundberg

end
