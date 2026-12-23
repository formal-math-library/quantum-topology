/-
The homology of a trisected four-manifold and the parameters of the trisection.
-/
import Canon.Lemmas.FurtherTheory.TrisectionParameters
import Canon.Lemmas.HandleCalculus.Euler.SecondBetti
import Canon.Lemmas.HandleCalculus.Trisection.Basic

/-!
# The homology of a trisected four-manifold

A four-manifold with a trisection of genus `g` and parameters `k 0`, `k 1`, `k 2` has Euler
characteristic `2 + g - k 0 - k 1 - k 2` and second Betti number at most `g`.  No parameter exceeds
the genus.

## Main results

* `HandleCalculus.IsTrisection.eulerCharacteristic_eq`.
* `HandleCalculus.IsTrisection.bettiNumber_two_le`.
* `HandleCalculus.IsTrisection.exists_isHeegaardSplitting`.
* `HandleCalculus.IsTrisection.parameter_le_genus`.
-/

open Set Topology AlgebraicTopology Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.IsTrisection

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M}

/-- A trisection cuts the space into three pieces. -/
theorem isCutInThree (h : IsTrisection g k T) : IsCutInThree g k T where
  iUnion_eq := h.iUnion_eq
  piece c := by
    obtain ⟨f, hf, hi, he, hfl, hcorner⟩ := h.piece c
    have : CompactSpace (Trisection.model (k c)) :=
      isCompact_iff_compactSpace.1 (Model.isCompact_model _)
    have hK : IsEmbedding ((Trisection.model (k c)).domRestrict f) :=
      (hf.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hi)).isEmbedding
    exact ⟨hK.toHomeomorph.trans (Homeomorph.setCongr (by rw [range_domRestrict, he])),
      fun q => (h.mem_frontier_model_iff hf hi he hfl hcorner q.2).symm⟩
  face c := by
    obtain ⟨f, U, -, hU, hf, -, hi, he, hfr⟩ := h.inter c
    obtain ⟨e, hef⟩ := exists_homeomorph_smoothHandlebody_handlebody g
    have : CompactSpace (smoothHandlebody g) :=
      isCompact_iff_compactSpace.1 (isCompact_smoothHandlebody g)
    have hK : IsEmbedding ((smoothHandlebody g).domRestrict f) :=
      ((hf.continuousOn.mono hU).domRestrict.isClosedEmbedding
        (injOn_iff_injective.1 hi)).isEmbedding
    let u : smoothHandlebody g ≃ₜ ↥(T (c + 2) ∩ T c) :=
      hK.toHomeomorph.trans (Homeomorph.setCongr (by rw [range_domRestrict, he]))
    refine ⟨u.symm.trans e, u.surjective.forall.2 fun q => ?_⟩
    have hue : (u.symm.trans e) (u q) = e q := congrArg e (u.symm_apply_apply q)
    rw [hue, ← hef]
    have hq : f q ∈ T (c + 2) ∩ T c := (u q).2
    have hs : f q ∈ T (c + 1) ↔ f q ∈ ⋂ c', T c' := by
      refine ⟨fun hx => mem_iInter.2 fun d => ?_, fun hx => mem_iInter.1 hx _⟩
      rcases (by decide : ∀ c d : Fin 3, d = c ∨ d = c + 1 ∨ d = c + 2) c d with rfl | rfl | rfl
      exacts [hq.2, hx, hq.1]
    show f q ∈ T (c + 1) ↔ _
    rw [hs, ← hfr]
    refine ⟨?_, mem_image_of_mem f⟩
    rintro ⟨p, hp, hpq⟩
    exact hi ((isClosed_smoothHandlebody g).frontier_subset hp) q.2 hpq ▸ hp

/-- **The Euler characteristic of a trisected four-manifold** is `2 + g - k 0 - k 1 - k 2`. -/
theorem eulerCharacteristic_eq (h : IsTrisection g k T) :
    eulerCharacteristic M = 2 + g - k 0 - k 1 - k 2 :=
  h.isCutInThree.hasFiniteEuler.eq

/-- **The second Betti number of a trisected four-manifold** is at most the genus. -/
theorem bettiNumber_two_le (h : IsTrisection g k T) : bettiNumber 2 M ≤ g :=
  h.isCutInThree.bettiNumber_two_le

/-- **The two faces of a piece are a Heegaard splitting** of the boundary of its model. -/
theorem exists_isHeegaardSplitting (h : IsTrisection g k T) (c : Fin 3) :
    ∃ ε : frontier (Trisection.model (k c)) → M, IsEmbedding ε ∧
      range ε = T c ∩ (T (c + 1) ∪ T (c + 2)) ∧
      IsHeegaardSplitting g (ε ⁻¹' T (c + 1)) (ε ⁻¹' T (c + 2)) := by
  obtain ⟨e, he⟩ := h.isCutInThree.piece c
  obtain ⟨f₁, hf₁⟩ := h.isCutInThree.face (c + 1)
  obtain ⟨f₂, hf₂⟩ := h.isCutInThree.face c
  have hsub := (Model.isClosed_model (k c)).frontier_subset
  let ε : frontier (Trisection.model (k c)) → M := fun y => e ⟨y, hsub y.2⟩
  have hε : IsEmbedding ε :=
    IsEmbedding.subtypeVal.comp (e.isEmbedding.comp (IsEmbedding.inclusion hsub))
  have hεc : ∀ y, ε y ∈ T c := fun y => (e ⟨y, hsub y.2⟩).2
  have hεr : range ε = T c ∩ (T (c + 1) ∪ T (c + 2)) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨hεc y, (he _).2 y.2⟩
    · rintro ⟨hx, hx'⟩
      obtain ⟨q, hq⟩ := e.surjective ⟨x, hx⟩
      have hqx : (e q : M) = x := congrArg Subtype.val hq
      exact ⟨⟨q, (he q).1 (hqx ▸ hx')⟩, hqx⟩
  have hc := (by decide : ∀ c : Fin 3, c + 1 + 2 = c ∧ c + 1 + 1 = c + 2) c
  have u : ∀ (A : Set M) (F : Set M), F = T c ∩ A → A ⊆ T (c + 1) ∪ T (c + 2) →
      ∃ v : ε ⁻¹' A ≃ₜ F, ∀ x, (v x : M) = ε x := fun A F hF hA => by
    have himg : ε '' (ε ⁻¹' A) = F := by
      rw [image_preimage_eq_inter_range, hεr, hF]
      ext x
      have := @hA x
      simp only [mem_inter_iff]
      tauto
    exact ⟨(hε.homeomorphImage _).trans (Homeomorph.setCongr himg), fun _ => rfl⟩
  obtain ⟨v₁, hv₁⟩ := u (T (c + 1)) (T (c + 1 + 2) ∩ T (c + 1)) (by rw [hc.1]) subset_union_left
  obtain ⟨v₂, hv₂⟩ := u (T (c + 2)) (T (c + 2) ∩ T c) (inter_comm _ _) subset_union_right
  refine ⟨ε, hε, hεr, eq_univ_of_forall fun y => (he ⟨y, hsub y.2⟩).2 y.2,
    ⟨v₁.trans f₁, fun x => ?_⟩, ⟨v₂.trans f₂, fun x => ?_⟩⟩
  · have := hf₁ (v₁ x)
    rwa [hv₁, hc.2] at this
  · have := hf₂ (v₂ x)
    rwa [hv₂] at this

/-- **No parameter of a trisection exceeds the genus.** -/
theorem parameter_le_genus (h : IsTrisection g k T) (c : Fin 3) : k c ≤ g := by
  obtain ⟨_, -, -, hs⟩ := h.exists_isHeegaardSplitting c
  exact FurtherTheory.le_of_isHeegaardSplitting_frontier_model hs

end HandleCalculus.IsTrisection

end
