/-
Nodes with slide related levels give diffeomorphic four-manifolds.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Cap.Preserves
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Carried
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.LevelMatch
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.SlideSteps
import Canon.Manifold.OrientedDiffeomorphic

/-!
# Rigidity of slide related nodes

Two nodes of Morse functions on closed connected oriented four-manifolds whose levels correspond
with the framed cores, possibly after one slide, give orientation preservingly diffeomorphic
manifolds.

## Main results

* `HandleCalculus.diffeomorphic_of_areSlideRelated`.
-/

noncomputable section

open Set Function Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff
open Canon (IsMorseFunction IsPseudoGradient IsLinearZero)

namespace HandleCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {M' : Type}
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M'] [IsManifold (𝓡 4) ∞ M']
  [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
  {o : Manifold.Orientation (𝓡 4) M} {o' : Manifold.Orientation (𝓡 4) M'}
  {f : M → ℝ} {f' : M' → ℝ} {N : Node M} {N' : Node M'}

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- Nodes with the same handles as a regular one are regular. -/
theorem HaveSameHandles.isRegular_iff {A B : Node M} (h : HaveSameHandles A B) :
    A.IsRegular ↔ B.IsRegular := by
  induction h with
  | rel A B h => exact ⟨fun _ => h.2.1, fun _ => h.1⟩
  | refl A => rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih ih' => exact ih.trans ih'

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- A level copy with a map in front parametrises the level of a field node. -/
theorem IsLevelCopy.isCutParam {A : Node M} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
    {Y : Canon.ClosedOrientedManifold 3} {j : Y.carrier → M} (hj : IsLevelCopy A o Y j)
    (hN : IsFieldNode X φ N) (ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M) (hlev : ψ '' A.level = N.level) :
    IsCutParam X φ N.cut (ψ ∘ j) where
  isFlow := hN.isFlow
  isFlowCut := hN.isFlowCut
  contMDiff := ψ.contMDiff.comp hj.1
  injective := ψ.injective.comp hj.2.1.injective
  injective_mfderiv y := by
    rw [mfderiv_comp y (ψ.mdifferentiable (by simp) _) (hj.1.mdifferentiableAt (by simp))]
    exact (ψ.mfderivToContinuousLinearEquiv (by simp) (j y)).injective.comp (hj.2.2.2.1 y)
  range_eq := by rw [range_comp, hj.2.2.1, hlev]; rfl

/-- **Rigidity**: nodes of Morse functions with slide related levels give diffeomorphic oriented
manifolds. -/
theorem diffeomorphic_of_areSlideRelated (hLP : BoundaryMapsExtend)
    (hf : IsMorseFunction (𝓡 4) f) (hN : IsNodeOf f N) (hf' : IsMorseFunction (𝓡 4) f')
    (hN' : IsNodeOf f' N') (h : AreSlideRelated N o N' o') : o.Diffeomorphic o' := by
  obtain ⟨N₁, N₂, N₃, h01, hN₁, hN₂, hslide, h23, hmap⟩ := h
  obtain ⟨X', φ', hX', hFN'⟩ := hN'
  obtain ⟨A, Y, j, j', hA, -, h3A, hj, hj', hmatch⟩ :=
    hmap.exists_matched (h23.isRegular_iff.1 hN₂) hFN'.isRegular
  obtain ⟨g, P, hg, ⟨X, φ, hX, hP⟩, hP1⟩ := h01.exists_haveSameTubes hf hN (.refl N)
  obtain ⟨χ, -, hχl, hχv, he, hv, eχ, hχ⟩ := 
    HaveSameHandles.exists_flowMap (Relation.EqvGen.trans _ _ _ h23 h3A)
  rw [Node.low_map, hχl] at he
  rw [Node.level_map, hχv] at hv
  have hinvl : χ.symm '' A.low = N₂.low := by
    rw [he]; conv_lhs => rw [← hχl, ← image_comp]
    simp
  have hinvv : χ.symm '' A.level = N₂.level := by
    rw [hv]; conv_lhs => rw [← hχv, ← image_comp]
    simp
  -- the tubes of the second node are matched through the moved parametrisation
  have hmatch₂ : AreTubesMatched (χ.symm ∘ j) j' N₂ N' := by
    obtain ⟨e, hm⟩ := AreTubesMatched.of_haveSameTubes
      (⟨by rw [Node.low_map, hχl, he], by rw [Node.level_map, hχv, hv], eχ, hχ⟩ :
        HaveSameTubes (N₂.map χ) A) hmatch
    refine ⟨e, fun i => ?_⟩
    obtain ⟨a, ε, σ, hε, hσ, h⟩ := hm i
    refine ⟨a, ε, σ, hε, hσ, fun s w hw => ?_⟩
    obtain ⟨y, hy, hy'⟩ := h s w hw
    exact ⟨y, by rw [comp_apply, hy]; exact χ.symm_apply_apply _, hy'⟩
  have hcp' : IsCutParam X' φ' N'.cut j' :=
    hj'.isCutParam hFN' (Diffeomorph.refl (𝓡 4) M' ∞) (image_id _)
  suffices hG : ∃ G : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M', G '' N₂.low = N'.low ∧ ∀ y, G (χ.symm (j y)) = j' y by
    obtain ⟨G, hGl, hGj⟩ := hG
    have : Nonempty Y.carrier := hcp'.nonempty o' hf' hX' hFN'
    refine ⟨χ.symm.trans G, preserves_of_levelMap hA hFN'.isRegular hj hj'
      (φ := Diffeomorph.refl (𝓡 3) Y.carrier ∞) (Manifold.Orientation.preserves_diffeomorph_refl _)
      ?_ hGj⟩
    rw [Diffeomorph.coe_trans, image_comp, hinvl, hGl]
  obtain ⟨hl1, hv1, -⟩ := id hP1
  rcases hslide with rfl | hsl
  · obtain ⟨G, hGl, hGj⟩ := hP.exists_diffeomorph_of_matched hLP o o' hg hX hf' hX' hFN'
      (hj.isCutParam hP χ.symm (hinvv.trans hv1)) hcp' (hmatch₂.of_haveSameTubes hP1)
    exact ⟨G, by rwa [hl1], hGj⟩
  · obtain ⟨hlow, hlev, e, i, hkeep, hiso⟩ :=
      exists_isotopic_of_isSlide hg hX hP hN₁ hN₂ hP1 hsl
    obtain ⟨e', he'⟩ := hmatch₂
    obtain ⟨a', ε', σ', hε', hσ', hT⟩ := he' (e i)
    obtain ⟨a, ε, σ, hε, hσ, hI⟩ := hiso a' ε' σ' hε' hσ'
    refine (hP.exists_diffeomorph_of_twist hLP o o' hg hX hf' hX' hFN'
      (hj.isCutParam hP χ.symm (hinvv.trans hlev)) hcp' (e.trans e') i (fun k hk => ?_) hε hσ
      (T := fun p => N₂.tube (e i) (a' + ε' * p.1, σ' p.2))
      (fun p => hlev.subset (hN₂.isTubeSystem.mem _ _)) hT hI).imp
        fun G hG => ⟨by rw [hlow]; exact hG.1, hG.2⟩
    obtain ⟨a, ε, σ, hε, hσ, hk'⟩ := hkeep k hk
    obtain ⟨a₂, ε₂, σ₂, hε₂, hσ₂, hm⟩ := he' (e k)
    refine ⟨a + ε * a₂, ε * ε₂, σ ∘ σ₂, ?_, ?_, fun s w hw => ?_⟩
    · rcases hε with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> norm_num
    · rcases hσ with rfl | rfl <;> rcases hσ₂ with rfl | rfl
      exacts [.inl rfl, .inr rfl, .inr rfl, .inl (funext Complex.conj_conj)]
    · obtain ⟨y, hy, hy'⟩ := hm s w hw
      refine ⟨y, ?_, hy'⟩
      rw [hy, hk' _ _ (by rcases hσ₂ with rfl | rfl <;> simpa using hw)]
      congr 1
      exact Prod.ext (by ring) rfl

end HandleCalculus

end
