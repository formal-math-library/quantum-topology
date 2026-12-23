/-
Nodes with the same handles as a node of a Morse function.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Defs
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LevelIsotopy
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.Transport

/-!
# Nodes with the same closed tubes

A node with the same handles as a node of a Morse function has, up to numbering and parameters, the
closed tubes of a node of another Morse function on the manifold: an isotopy in the level is the
end of an ambient one.

## Main definitions

* `HandleCalculus.HaveSameTubes`: the sides and the closed tubes agree up to parameters.

## Main results

* `HandleCalculus.HaveSameHandles.exists_flowMap`: the flow map.
* `HandleCalculus.HaveSameHandles.exists_haveSameTubes`: the node of another function.
-/

noncomputable section

open Set Canon
open scoped Manifold ContDiff

namespace HandleCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {A B C : Cerf.Node M}

/-- The lower sides and the levels agree, and the closed tubes up to numbering, rotations and
reflections of the parameters. -/
def HaveSameTubes (A B : Cerf.Node M) : Prop :=
  B.low = A.low ∧ B.level = A.level ∧ ∃ e : Fin A.count ≃ Fin B.count, ∀ i,
    ∃ (a ε : ℝ) (σ : ℂ → ℂ), (ε = 1 ∨ ε = -1) ∧ (σ = id ∨ σ = starRingEnd ℂ) ∧
      ∀ s w, ‖w‖ ≤ 1 → B.tube (e i) (s, w) = A.tube i (a + ε * s, σ w)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] in
/-- A node has its own tubes. -/
theorem HaveSameTubes.refl (A : Cerf.Node M) : HaveSameTubes A A :=
  ⟨rfl, rfl, Equiv.refl _, fun _ => ⟨0, 1, id, .inl rfl, .inl rfl, fun s w _ => by simp⟩⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] in
/-- Having the same tubes is symmetric. -/
theorem HaveSameTubes.symm (h : HaveSameTubes A B) : HaveSameTubes B A := by
  obtain ⟨hl, hv, e, he⟩ := h
  refine ⟨hl.symm, hv.symm, e.symm, fun i => ?_⟩
  obtain ⟨a, ε, σ, hε, hσ, h⟩ := he (e.symm i)
  rw [e.apply_symm_apply] at h
  refine ⟨-(ε * a), ε, σ, hε, hσ, fun s w hw => ?_⟩
  have hw' : ‖σ w‖ ≤ 1 := by rcases hσ with rfl | rfl <;> simpa using hw
  rw [h _ _ hw']
  congr 1
  refine Prod.ext ?_ (by rcases hσ with rfl | rfl <;> simp)
  rcases hε with rfl | rfl <;> simp

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] in
/-- Having the same tubes is transitive. -/
theorem HaveSameTubes.trans (h : HaveSameTubes A B) (h' : HaveSameTubes B C) :
    HaveSameTubes A C := by
  obtain ⟨hl, hv, e, he⟩ := h
  obtain ⟨hl', hv', e', he'⟩ := h'
  refine ⟨hl'.trans hl, hv'.trans hv, e.trans e', fun i => ?_⟩
  obtain ⟨a, ε, σ, hε, hσ, h1⟩ := he i
  obtain ⟨a', ε', σ', hε', hσ', h2⟩ := he' (e i)
  refine ⟨a + ε * a', ε * ε', σ ∘ σ', ?_, ?_, fun s w hw => ?_⟩
  · rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num
  · rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
    exacts [.inl rfl, .inr rfl, .inr rfl, .inl (funext Complex.conj_conj)]
  · rw [Equiv.trans_apply, h2 s w hw, h1 _ _ (by rcases hσ' with rfl | rfl <;> simpa using hw)]
    congr 1
    exact Prod.ext (by ring) rfl

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] in
/-- A change of parameters keeps the tubes. -/
theorem HaveSameTubes.of_isReparam (h : A.IsReparam B) : HaveSameTubes A B := by
  obtain ⟨hl, hv, e, he⟩ := h
  refine ⟨hl, hv, e, fun i => ?_⟩
  obtain ⟨a, ε, σ, hε, hσ, h⟩ := he i
  exact ⟨a, ε, σ, hε, hσ, fun s w _ => h s w⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- Images under one diffeomorphism of nodes with the same tubes have the same tubes. -/
theorem HaveSameTubes.map (h : HaveSameTubes A B) (ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M) :
    HaveSameTubes (A.map ψ) (B.map ψ) := by
  obtain ⟨hl, hv, e, he⟩ := h
  refine ⟨?_, ?_, e, fun i => ?_⟩
  · rw [Cerf.Node.low_map, Cerf.Node.low_map, hl]
  · rw [Cerf.Node.level_map, Cerf.Node.level_map, hv]
  obtain ⟨a, ε, σ, hε, hσ, h⟩ := he i
  exact ⟨a, ε, σ, hε, hσ, fun s w hw => congrArg ψ (h s w hw)⟩

variable [T2Space M] [CompactSpace M]

/-- **Nodes with the same handles** have the same closed tubes after a flow map which keeps the
sides. -/
theorem HaveSameHandles.exists_flowMap (h : HaveSameHandles A B) :
    ∃ ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, Cerf.IsFlowMap ψ ∧ ψ '' A.low = A.low ∧ ψ '' A.level = A.level ∧
      HaveSameTubes (A.map ψ) B := by
  induction h with
  | rel A B h =>
    obtain ⟨hA, -, h | h⟩ := h
    · obtain ⟨ψ, e, hψ, hkeep, htube⟩ := h.exists_isFlowMap hA
      obtain ⟨Φ, rfl⟩ := Canon.IsIsotopicToIdIn.exists_diffeomorph hψ
      obtain ⟨hl, hv, -⟩ := h
      have himg : ∀ P : ℝ → Prop, Φ '' {x | P (A.cut x)} = {x | P (A.cut x)} := fun P => by
        refine Set.ext fun y => ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ ?_, fun hy => ?_⟩
        · show P _
          rwa [hkeep]
        · refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
          have := hkeep (Φ.symm y)
          rw [Φ.apply_symm_apply] at this
          show P _
          rwa [← this]
      refine ⟨Φ, hψ, himg (· < 0), himg (· = 0), ?_, ?_, e,
        fun i => ⟨0, 1, id, .inl rfl, .inl rfl, fun s w hw => ?_⟩⟩
      · rw [Cerf.Node.low_map, hl]
        exact (himg (· < 0)).symm
      · rw [Cerf.Node.level_map, hv]
        exact (himg (· = 0)).symm
      · refine (htube i s w hw).symm.trans ?_
        show Φ (A.tube i (s, w)) = Φ (A.tube i (0 + 1 * s, w))
        rw [zero_add, one_mul]
    · refine ⟨Diffeomorph.refl (𝓡 4) M ∞, Canon.IsIsotopicToIdIn.id, image_id _, image_id _, ?_⟩
      obtain ⟨hl, hv, hr⟩ := HaveSameTubes.of_isReparam h
      refine ⟨?_, ?_, hr⟩
      · rw [Cerf.Node.low_map, hl]
        exact (image_id _).symm
      · rw [Cerf.Node.level_map, hv]
        exact (image_id _).symm
  | refl A =>
    exact ⟨Diffeomorph.refl (𝓡 4) M ∞, Canon.IsIsotopicToIdIn.id, image_id _, image_id _,
      ((Cerf.Node.low_map _).trans (image_id _)).symm,
      ((Cerf.Node.level_map _).trans (image_id _)).symm, Equiv.refl _,
      fun i => ⟨0, 1, id, .inl rfl, .inl rfl, fun s w _ => by
        show A.tube i (s, w) = A.tube i (0 + 1 * s, w)
        rw [zero_add, one_mul]⟩⟩
  | symm A B _ ih =>
    obtain ⟨ψ, hψ, hl, hv, ht⟩ := ih
    obtain ⟨g, hg, hgl, -⟩ := Canon.IsIsotopicToIdIn.exists_inverse hψ
    have e : g = ψ.symm := funext fun x => by
      conv_lhs => rw [← ψ.apply_symm_apply x]
      exact hgl _
    subst e
    obtain ⟨hl', hv', -⟩ := id ht
    rw [Cerf.Node.low_map, hl] at hl'
    rw [Cerf.Node.level_map, hv] at hv'
    have hinv : ∀ S : Set M, ψ '' S = S → ψ.symm '' S = S := fun S hS => by
      conv_lhs => rw [← hS, ← image_comp]
      simp
    refine ⟨ψ.symm, hg, by rw [hl']; exact hinv _ hl, by rw [hv']; exact hinv _ hv,
      (HaveSameTubes.trans ?_ (ht.map ψ.symm)).symm⟩
    refine ⟨?_, ?_, Equiv.refl _, fun i => ⟨0, 1, id, .inl rfl, .inl rfl, fun s w _ => ?_⟩⟩
    · rw [Cerf.Node.low_map, Cerf.Node.low_map, hl, hinv _ hl]
    · rw [Cerf.Node.level_map, Cerf.Node.level_map, hv, hinv _ hv]
    · show ψ.symm (ψ (A.tube i (s, w))) = A.tube i (0 + 1 * s, w)
      rw [ψ.symm_apply_apply, zero_add, one_mul]
  | trans A B C _ _ ih ih' =>
    obtain ⟨ψ, hψ, hl, hv, ht⟩ := ih
    obtain ⟨χ, hχ, hl', hv', ht'⟩ := ih'
    obtain ⟨hBl, hBv, -⟩ := id ht
    rw [Cerf.Node.low_map, hl] at hBl
    rw [Cerf.Node.level_map, hv] at hBv
    rw [hBl] at hl'
    rw [hBv] at hv'
    refine ⟨ψ.trans χ, by
      rw [Cerf.IsFlowMap, Diffeomorph.coe_trans]
      exact Canon.IsIsotopicToIdIn.comp hχ hψ, ?_, ?_,
      (HaveSameTubes.trans ?_ (ht.map χ)).trans ht'⟩
    · rw [Diffeomorph.coe_trans, image_comp, hl, hl']
    · rw [Diffeomorph.coe_trans, image_comp, hv, hv']
    refine ⟨?_, ?_, Equiv.refl _, fun i => ⟨0, 1, id, .inl rfl, .inl rfl, fun s w _ => ?_⟩⟩
    · simp only [Cerf.Node.low_map, Diffeomorph.coe_trans, image_comp]
    · simp only [Cerf.Node.level_map, Diffeomorph.coe_trans, image_comp]
    · show χ (ψ (A.tube i (s, w))) = χ (ψ (A.tube i (0 + 1 * s, w)))
      rw [zero_add, one_mul]

/-- A node with the same handles as a node of a Morse function has the closed tubes of a node of
such a function. -/
theorem HaveSameHandles.exists_haveSameTubes (h : HaveSameHandles A B) {f : M → ℝ}
    {N : Cerf.Node M} (hf : IsMorseFunction (𝓡 4) f) (hN : Cerf.IsNodeOf f N)
    (hNA : HaveSameTubes N A) :
    ∃ (g : M → ℝ) (N' : Cerf.Node M),
      IsMorseFunction (𝓡 4) g ∧ Cerf.IsNodeOf g N' ∧ HaveSameTubes N' B := by
  obtain ⟨ψ, -, -, -, ht⟩ := h.exists_flowMap
  have hcomp : IsMorseFunction (𝓡 4) (f ∘ ψ.symm) :=
    ⟨hf.1.comp ψ.symm.contMDiff, fun x hx =>
      (hf.2 _ ((isCriticalPoint_comp_diffeomorph_iff ψ.symm).1 hx)).comp_diffeomorph ψ.symm⟩
  have he : (f ∘ ψ.symm) ∘ ψ = f := funext fun x => by simp
  exact ⟨_, N.map ψ, hcomp, (he.symm ▸ hN : Cerf.IsNodeOf _ N).map ψ hcomp.1,
    (hNA.map ψ).trans ht⟩

end HandleCalculus

end
