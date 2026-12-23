/-
A circle that bounds in a handlebody belongs to a system of the handlebody.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.CappedDisc
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SewnReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SystemsOff

/-!
# Systems with a given circle

A circle which does not separate the surface bounds in a handlebody. Some system of the handlebody
is off the circle, and after surgery on the system the circle bounds a disc. The disc holds one of
the two new points of some circle of the system without the other one, and the given circle is
exchanged for that circle.

## Main results

* `FurtherProofs.FloerNaturality.Body.IsOfSystem.exists_zero_range_eq`;
* `FurtherProofs.FloerNaturality.Body.IsCompleteSystem.exists_zero_range_eq`.
-/

noncomputable section

open Set Function Metric Canon FloerAnalysis Sutured.Slides FloerTheory.BorderedSides
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

variable {F : BasedSurface} {V : Body F} {n : ℕ} {a : Fin (n + 1) → SimpleClosedCurve (𝓡 2) F}

/-- **Systems with a given circle.** A circle that does not separate the surface and bounds in the
handlebody of a system belongs to a system of it. -/
theorem Body.IsOfSystem.exists_zero_range_eq (h : V.IsOfSystem a) (K : Cut F)
    (hK : V.Bounds K.curve) : ∃ a' : Fin (n + 1) → SimpleClosedCurve (𝓡 2) F,
      V.IsOfSystem a' ∧ (a' 0).range = K.curve.range := by
  classical
  obtain ⟨b, hb, hoff⟩ := h.exists_disjoint K hK
  obtain ⟨S, _, _, _, _, _, ⟨Φ⟩⟩ := F.exists_complexStructure
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  choose γ hγs hγ using fun i => exists_circle_of_curve Φ (b i)
  obtain ⟨c, hcs, hc⟩ := exists_circle_of_curve Φ K.curve
  have hpre : ∀ {g : Circle → S} {z : SimpleClosedCurve (𝓡 2) F}, Φ '' range g = z.range →
      Φ.toHomeomorph ⁻¹' z.range = range g := fun {g z} e =>
    e ▸ preimage_image_eq (range g) Φ.injective
  have hsys := hb.isSystem Φ.symm hγs fun i => by
    rw [← hγ i, image_image]
    simp
  have hsys : MOV.IsSystem ∅ γ := ⟨hsys.isSmoothEmbedding, hsys.disjoint, fun _ => disjoint_empty _,
    hsys.isPreconnected_compl⟩
  have hk : IsKilledBy (fun i => range (γ i)) (range c) := by
    simpa only [hpre (hγ _), hpre hc] using (hb.isKilledBy hK).preimage Φ.toHomeomorph
  have hcd : range c ⊆ (⋃ i, range (γ i))ᶜ := fun x hx hx' => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
    exact disjoint_left.1 (hoff i) ((hγ i).subset (mem_image_of_mem Φ hi))
      (hc.subset (mem_image_of_mem Φ hx))
  -- the disc and the exchange
  obtain ⟨C⟩ := nonempty_capping hsys.isSmoothEmbedding hsys.disjoint
  obtain ⟨g, hg, hgr⟩ := C.exists_disc_of_isKilledBy hcs.isEmbedding hcd hk
  obtain ⟨i, s, -, hin, hout⟩ := exists_separated_twin_closed (δ := fun _ : Fin 1 => c)
    ⟨fun _ => hcs, fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => disjoint_empty _, by
      rw [iUnion_const, ← hpre hc, ← preimage_compl]
      exact Φ.toHomeomorph.isPreconnected_preimage.2 K.isConnected.isPreconnected⟩ C hg (by
        rw [hgr, range_comp, iUnion_const, inter_eq_right.2 hcd])
  obtain ⟨hnew, hkill⟩ := exists_exchange_closed hsys C hcs hcd hg hgr hin hout
  obtain ⟨w, hw, hwg⟩ := exists_notMem_disc C hg
  have hback := isKilledBy_of_compl_singleton (fun h => hw (mem_iUnion.2 ⟨i, h⟩)) (hkill w hw hwg).2
  -- the new system
  have hr : ∀ l, Φ '' range (update γ i c l) = (update b i K.curve l).range := fun l => by
    rcases eq_or_ne l i with rfl | hl
    · simpa only [update_self] using hc
    · simpa only [update_of_ne hl] using hγ l
  have hbi : IsKilledBy (fun l => (update b i K.curve l).range) (b i).range := by
    have h := hback.preimage Φ.symm.toHomeomorph
    have e : ∀ A : Set S, Φ.symm.toHomeomorph ⁻¹' A = Φ '' A := fun A =>
      (Φ.toHomeomorph.image_eq_preimage_symm A).symm
    simpa only [e, hr, hγ] using h
  obtain ⟨h1, h2, -, hV, hbd, hmin⟩ := hb
  have hw' : ∀ l, F.point ∉ (update b i K.curve l).range := fun l => by
    rcases eq_or_ne l i with rfl | hl
    · rw [update_self]
      exact K.notMem
    · rw [update_of_ne hl]
      exact h2 l
  refine ⟨update b i K.curve ∘ Equiv.swap 0 i, .comp_equiv ⟨fun l l' hll' => ?_, hw',
    ⟨⟨F.point, fun h => ?_⟩, ?_⟩, hV, fun l => ?_, fun W hW hWb => hmin W hW fun l => ?_⟩ _,
      by simp⟩
  · show Disjoint (update b i K.curve l).range (update b i K.curve l').range
    rw [← hr, ← hr]
    exact disjoint_image_of_injective Φ.injective (hnew.disjoint hll')
  · obtain ⟨l, hl⟩ := mem_iUnion.1 h
    exact hw' l hl
  · simp only [← hr, ← image_iUnion]
    exact (image_compl_eq (f := Φ) Φ.bijective) ▸
      hnew.isPreconnected_compl.image _ Φ.continuous.continuousOn
  · rcases eq_or_ne l i with rfl | hl
    · rwa [update_self]
    · rw [update_of_ne hl]
      exact hbd l
  · rcases eq_or_ne l i with rfl | hl
    · exact .of_isKilledBy hW hWb hbi
    · exact update_of_ne hl K.curve b ▸ hWb l

/-- **Complete systems with a given circle.** -/
theorem Body.IsCompleteSystem.exists_zero_range_eq (h : V.IsCompleteSystem a) (K : Cut F)
    (hK : V.Bounds K.curve) : ∃ a' : Fin (n + 1) → SimpleClosedCurve (𝓡 2) F,
      V.IsCompleteSystem a' ∧ (a' 0).range = K.curve.range := by
  obtain ⟨a', h1, h2⟩ := h.isOfSystem.exists_zero_range_eq K hK
  exact ⟨a', ⟨h.pos, h.isOfType, h1⟩, h2⟩

end FurtherProofs.FloerNaturality

end
