/-
From the tubes of one node of a field to those of another with the same cut.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Unique
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.IsotopicTubes
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Tubed

/-!
# Tubes of two nodes of one field with one cut

Two nodes of one field with one cut have, after renumbering and reflections, tubes which are
isotopic in the level by systems of tubes whose cores always hold the points of the level running
to zeros of index two: shrink the tubes of the first node, move them by the germs of the boxes to
turned narrow tubes of the second, turn these back and enlarge them.

## Main results

* `HandleCalculus.Trisect.exists_reparam_isotopy`: the isotopy.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- Tubes shrunk and turned by smooth functions of the time are a moving system of tubes. -/
theorem isTubeSystem_shrink_turn {m : ℕ} {S : Set M} {T : Fin m → ℝ × ℂ → M}
    (hT : IsTubeSystem S T) {r : Fin m → ℝ → ℝ} (hr : ∀ i, ContDiff ℝ ∞ (r i)) {l : ℝ → ℝ}
    (hl : ContDiff ℝ ∞ l) (hl01 : ∀ u, 0 < l u ∧ l u ≤ 1) :
    (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun q : ℝ × ℝ × ℂ => T i (r i q.1 + q.2.1, shrinkDisc (l q.1) q.2.2)) ∧
    ∀ u, IsTubeSystem S fun i p => T i (r i u + p.1, shrinkDisc (l u) p.2) := by
  refine ⟨fun i => (hT.contMDiff i).comp (contMDiff_triple_of_contDiff
    ((((hr i).comp contDiff_fst).add contDiff_snd.fst).prodMk (contDiff_iff_contDiffAt.2
      fun q => ContDiffAt.comp (g := fun p : ℝ × ℂ => shrinkDisc p.1 p.2)
        (f := fun q : ℝ × ℝ × ℂ => (l q.1, q.2.2)) q
        (contDiffAt_shrinkDisc (pow_le_one₀ (hl01 q.1).1.le (hl01 q.1).2))
        ((hl.comp contDiff_fst).prodMk contDiff_snd.snd).contDiffAt))),
    fun u => (hT.comp (G := fun i p => (r i u + p.1, p.2))
      (fun i => (contDiff_const.add contDiff_fst).prodMk contDiff_snd) (fun i p => ?_)
      (fun i t w => ⟨rfl, 1, by simp [add_assoc]⟩) fun i s t w w' h ⟨k, hk⟩ =>
        ⟨h, k, by simpa using hk⟩).comp_normal (contDiff_shrinkDisc (hl01 u).1.le (hl01 u).2)
      (shrinkDisc_injective (hl01 u).1 (hl01 u).2)
      (fderiv_shrinkDisc_injective (hl01 u).1 (hl01 u).2)⟩
  refine injective_fderiv_of_leftInverse (K := fun q : ℝ × ℂ => (q.1 - r i u, q.2))
    (by fun_prop) (by fun_prop) (Eventually.of_forall fun q => ?_)
  simp

variable [T2Space M]

/-- Two nodes of one field with one cut have, up to numbering and reflections, tubes isotopic in
the level, with cores which always hold the orbits ending at zeros of index two. -/
theorem exists_reparam_isotopy {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {N N' : Node M}
    (hN : IsFieldNode X φ N) (hN' : IsFieldNode X φ N') (hcut : N'.cut = N.cut) :
    ∃ (e : Fin N.count ≃ Fin N'.count) (ε : Fin N.count → ℝ) (σ : Fin N.count → ℂ → ℂ)
      (H : ℝ → Fin N.count → ℝ × ℂ → M),
      (∀ i, (ε i = 1 ∨ ε i = -1) ∧ (σ i = id ∨ σ i = starRingEnd ℂ)) ∧
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
        fun q : ℝ × ℝ × ℂ => H q.1 i q.2) ∧
      (∀ u, IsTubeSystem N.level (H u)) ∧
      (∀ u, twoSet X φ N.cut ⊆ ⋃ i, H u i '' (univ ×ˢ {0})) ∧
      (∀ i s w, H 0 i (s, w) = N.tube i (ε i * s, σ i w)) ∧ ∀ i, H 1 i = N'.tube (e i) := by
  obtain ⟨e, ε, θ, τ, δ, F, hετ, hT, hδ, hδ1, hFs, hF, hF0, hF1, hFc⟩ := exists_track hN hN' hcut
  have hlev : N'.level = N.level := by simp only [Node.level, hcut]
  set χ := Real.smoothTransition
  set l : ℝ → ℝ := fun u => 1 - (1 - δ) * χ u
  have hl : ∀ u, 0 < l u ∧ l u ≤ 1 := fun u => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    constructor <;> simp only [l, χ] <;> nlinarith
  have hls : ContDiff ℝ ∞ l :=
    contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff)
  have hl0 : l 0 = 1 := by simp [l, χ]
  have hl1 : l 1 = δ := by simp [l, χ]
  -- shrink the reflected tubes
  obtain ⟨hAs, hA⟩ := isTubeSystem_shrink_turn hT (r := fun _ _ => 0) (fun _ => contDiff_const)
    hls hl
  -- turn back and enlarge the tubes of the second node
  obtain ⟨hBs, hB⟩ := isTubeSystem_shrink_turn (hlev ▸ hN'.isTubeSystem.reindex e)
    (r := fun i u => θ i * χ (1 - u)) (l := fun u => l (1 - u))
    (fun i => contDiff_const.mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)))
    (hls.comp (contDiff_const.sub contDiff_id)) fun u => hl _
  obtain ⟨J, hJs, hJ, hJ0, hJ1, hJm⟩ := exists_concat_tubes hAs hA hFs hF
    (funext fun i => funext fun p => by rw [hF0]; simp [hl1])
  obtain ⟨H, hHs, hH, hH0, hH1, hHm⟩ := exists_concat_tubes hJs hJ hBs hB
    (hJ1.trans (funext fun i => funext fun p => by rw [hF1]; simp [hl1, χ]))
  refine ⟨e, ε, τ, H, hετ, hHs, hH, fun u => ?_, fun i s w => ?_, fun i => ?_⟩
  · -- all stages keep the cores
    have hτ0 : ∀ i, τ i 0 = 0 := fun i => by rcases (hετ i).2 with h | h <;> simp [h]
    have hsh : ∀ r, shrinkDisc r 0 = 0 := fun r => by simp [shrinkDisc]
    intro x hx
    rcases hHm u with ⟨v, hv⟩ | ⟨v, hv⟩
    · rcases hJm v with ⟨w, hw⟩ | ⟨w, hw⟩ <;> rw [hv, hw]
      · obtain ⟨i, ⟨s, -⟩, ⟨-, rfl⟩, rfl⟩ := mem_iUnion.1 (twoSet_subset_core hN hx)
        refine mem_iUnion.2 ⟨i, (ε i * s, 0), ⟨trivial, rfl⟩, ?_⟩
        have : ε i * (ε i * s) = s := by rcases (hετ i).1 with h | h <;> simp [h]
        simp [hsh, hτ0, this]
      · obtain ⟨j, ⟨s, -⟩, ⟨-, rfl⟩, rfl⟩ :=
          mem_iUnion.1 (twoSet_subset_core hN' (hcut ▸ hx : x ∈ twoSet X φ N'.cut))
        obtain ⟨i, rfl⟩ := e.surjective j
        obtain ⟨t, ht⟩ := hFc w i s
        exact mem_iUnion.2 ⟨i, (t, 0), ⟨trivial, rfl⟩, ht⟩
    · obtain ⟨j, ⟨s, -⟩, ⟨-, rfl⟩, rfl⟩ :=
        mem_iUnion.1 (twoSet_subset_core hN' (hcut ▸ hx : x ∈ twoSet X φ N'.cut))
      obtain ⟨i, rfl⟩ := e.surjective j
      rw [hv]
      exact mem_iUnion.2 ⟨i, (s - θ i * χ (1 - v), 0), ⟨trivial, rfl⟩, by simp [hsh]⟩
  · rw [hH0, hJ0]
    simp [hl0, shrinkDisc_one]
  · rw [hH1]
    funext p
    simp [χ, hl0, shrinkDisc_one]

end HandleCalculus.Trisect

end
