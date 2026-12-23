/-
Connected sums of links and prime links of `ℝ³` up to the numbering and the orientations.
-/
import Canon.Lemmas.JonesUnknot.SumLinking
import Canon.Lemmas.Knot.Menasco.UnknotSummand
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.Translate

/-!
# Prime links of `ℝ³`

A link of the 3-sphere is prime if every link of `ℝ³` that represents it has no proper
decomposition.  These links differ in the numbering and the orientations of their components, so it
is enough to look at one of them.

## Main results

* `JonesUnknot.exists_isConnectedSum_reorient`: a decomposition after a renumbering and a reversal
  of components.
* `JonesUnknot.isPrime_toSphere`: a link of `ℝ³` is prime in the 3-sphere if the link itself has no
  proper decomposition.
* `JonesUnknot.component_isotopic_unknot`: the components of a trivial link are unknots.
-/

open scoped Manifold
open Knot Knot.Link

namespace JonesUnknot

variable {n₁ n₂ n : ℕ} {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A link that is a connected sum of two links is one after a renumbering of its components and a
reversal of some of them, with the same components of the summands reversed. -/
theorem exists_isConnectedSum_reorient (h : L₁.IsConnectedSum L₂ L) (σ : Equiv.Perm (Fin n))
    (ε : Fin n → Bool) : ∃ (ε₁ : Fin n₁ → Bool) (ε₂ : Fin n₂ → Bool),
      (L₁.reorient ε₁).IsConnectedSum (L₂.reorient ε₂) ((L.reindex σ).reorient ε) := by
  obtain ⟨l₁, l₂, l, e₁, e₂, i₁, i₂, h₁, h₂, hl, he, hsum, hleft, hright, -, hcover, -⟩ :=
    exists_isSumPosition_of_isConnectedSum h
  -- a half turn puts the caps back if the common component is reversed
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, IsSumPosition
      (fun t => Knot.rotX θ (l₁ i₁ (flip (ε (σ.symm (e₁ i₁))) t)))
      (fun t => Knot.rotX θ (l₂ i₂ (flip (ε (σ.symm (e₁ i₁))) t)))
      (fun t => Knot.rotX θ (l (e₁ i₁) (flip (ε (σ.symm (e₁ i₁))) t))) := by
    cases ε (σ.symm (e₁ i₁))
    · exact ⟨0, by simpa [flip_false, rotX_zero] using hsum⟩
    · exact ⟨Real.pi, hsum.reverse⟩
  -- the three links, reversed and turned
  have hrot : ∀ {m : ℕ} (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (δ : Fin m → Bool)
      (a : Fin m), (K.reorient δ).mapEquiv (Knot.rotX θ) a =
        fun t => Knot.rotX θ (K a (flip (δ a) t)) :=
    fun _ _ _ => rfl
  have hσ : ∀ k, ((l.reindex σ).reorient ε).mapEquiv (Knot.rotX θ) (σ.symm k) =
      fun t => Knot.rotX θ (l k (flip (ε (σ.symm k)) t)) := fun k => by
    rw [hrot]
    show (fun t => Knot.rotX θ (l (σ (σ.symm k)) _)) = _
    rw [σ.apply_symm_apply]
  refine ⟨fun a => ε (σ.symm (e₁ a)), fun b => ε (σ.symm (e₂ b)), _, _, _, i₁, i₂,
    σ.symm (e₁ i₁), (isotopic_mapEquiv_rotX _ θ).symm.trans (h₁.reorient _),
    (isotopic_mapEquiv_rotX _ θ).symm.trans (h₂.reorient _),
    (isotopic_mapEquiv_rotX _ θ).symm.trans ((hl.reindex σ).reorient ε), ?_,
    fun a ha => ⟨fun t => (hleft a ha).2 _, σ.symm (e₁ a), fun h => ha ?_, ?_⟩,
    fun b hb => ⟨fun t => (hright b hb).2 _, σ.symm (e₂ b), fun h => hb ?_, ?_⟩, fun k hk => ?_⟩
  · rw [hrot, hrot, hσ, ← he]
    exact hθ
  · exact e₁.injective (σ.symm.injective h)
  · rw [hσ, hrot, (hleft a ha).1]
  · exact e₂.injective ((σ.symm.injective h).trans he)
  · rw [hσ, hrot, (hright b hb).1]
  · obtain ⟨k, rfl⟩ := σ.symm.surjective k
    rcases hcover k with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have ha : a ≠ i₁ := fun h => hk (h ▸ rfl)
      exact .inl ⟨a, ha, by rw [hσ, hrot, (hleft a ha).1]⟩
    · have hb : b ≠ i₂ := fun h => hk (by rw [h, he])
      exact .inr ⟨b, hb, by rw [hσ, hrot, (hright b hb).1]⟩

/-- **Prime links of `ℝ³`.**  A link of `ℝ³` is prime in the 3-sphere if it is no trivial link with
at most two components and if in every decomposition of the link itself one summand is an unknot:
the other links of `ℝ³` that represent it differ from it in the numbering and the orientations of
the components. -/
theorem isPrime_toSphere (h : ¬(n ≤ 2 ∧ L.UnorientedEquivalent (trivialLink n)))
    (hs : ∀ (n₁ n₂ : ℕ) (L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁)
      (L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂), L₁.IsConnectedSum L₂ L →
        (n₁ = 1 ∧ L₁.UnorientedEquivalent (trivialLink n₁)) ∨
          (n₂ = 1 ∧ L₂.UnorientedEquivalent (trivialLink n₂))) : L.toSphere.IsPrime := by
  refine ⟨fun ht => h ⟨ht.2.1, unorientedEquivalent_toSphere_iff.1 ht.2.2⟩,
    fun n₁ n₂ L₁ L₂ l hl hsum => ?_⟩
  obtain ⟨σ, ε, hiso⟩ := unorientedEquivalent_toSphere_iff.1 hl
  obtain ⟨ε₁, ε₂, l₁, l₂, l', i₁, i₂, i, h₁, h₂, h', hrest⟩ :=
    exists_isConnectedSum_reorient hsum σ ε
  exact (hs n₁ n₂ _ _ ⟨l₁, l₂, l', i₁, i₂, i, h₁, h₂, h'.trans hiso, hrest⟩).imp
    (fun h => ⟨h.1, (unorientedEquivalent_reorient L₁ ε₁).trans h.2⟩)
    fun h => ⟨h.1, (unorientedEquivalent_reorient L₂ ε₂).trans h.2⟩

/-- The components of a trivial link, unoriented and in any order, are unknots. -/
theorem component_isotopic_unknot (h : L.UnorientedEquivalent (trivialLink n)) (i : Fin n) :
    (L.component i).IsotopicB unknot := by
  obtain ⟨σ, ε, e⟩ := h.symm
  have h₁ : ((trivialLink n).component (σ i)).translate !₂[-((σ i : ℕ) : ℝ), 0, 0] =
      trivialLink 1 := by
    ext j t k
    rw [Link.translate_apply, trivialLink_apply, Subsingleton.elim j 0]
    show (latticeCircle (σ i) t + (!₂[-((σ i : ℕ) : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3))) k = _
    fin_cases k <;> simp [latticeCircle]
  have h₂ : ((trivialLink n).component (σ i)).UnorientedEquivalent
      ((((trivialLink n).reindex σ).reorient ε).component i) := by
    convert unorientedEquivalent_reorient ((trivialLink n).component (σ i)) fun _ => ε i using 1
    exact Link.ext fun _ _ => rfl
  refine isotopicB_unknot_of_unorientedEquivalent ?_
  rw [← h₁]
  exact (h₂.trans (e.component i).equivalent.unorientedEquivalent).symm.trans
    (translate_isotopic _ _).symm.equivalent.unorientedEquivalent

end JonesUnknot
