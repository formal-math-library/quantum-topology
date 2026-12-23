/-
Standard generators for Heegaard splittings, and a value of the symplectic form of the twisted
character variety.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.TorusBlock
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.StandardMarking
import Canon.Lemmas.FurtherTheory.SkeinFloer.FramedWords
import Canon.Lemmas.Surface.StandardGroup

/-!
# Standard generators for Heegaard splittings

Every Heegaard surface has standard generators of its group at every base point.  For the splitting
of the three-sphere into two solid tori they can be the meridians of the two solid tori.

## Main results

* `FurtherTheory.LagrangianFloer.nonempty_generators`
* `FurtherTheory.LagrangianFloer.exists_meridians_clifford`
* `FurtherTheory.LagrangianFloer.twistedSurfaceForm_one_value`
-/

open Set Matrix FarTopology.SkeinFloer Manifold3

noncomputable section

namespace FurtherTheory.LagrangianFloer

universe u

/-- The group of a Heegaard surface has standard generators at every base point. -/
theorem nonempty_generators {Y : Type u} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y}
    (h : IsHeegaardSplitting g U₀ U₁) (p : ↥(U₀ ∩ U₁)) :
    Nonempty (PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃*
      FundamentalGroup ↥(U₀ ∩ U₁) p) := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_inter_standard
  obtain ⟨ψ⟩ := Surface.nonempty_fundamentalGroup_standard_mulEquiv g (e p)
  exact ⟨((MulEquiv.ofBijective (FundamentalGroup.map (e : C(_, _)) p)
    (FundamentalGroup.map_homeomorph_bijective e p)).trans ψ).symm⟩

/-- For the splitting of the three-sphere into two solid tori there are generators `a`, dying in the
first and a generator of the group of the second, and `b`, dying in the second and a generator of
the group of the first. -/
theorem exists_meridians_clifford :
    ∃ μ : SplittingMarking 1
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖},
      (∀ i, inclusionMap inter_subset_left μ.base
        (μ.surfaceGroup (PresentedGroup.of (Sum.inl i))) = 1) ∧
      (∀ i, inclusionMap inter_subset_right μ.base
        (μ.surfaceGroup (PresentedGroup.of (Sum.inr i))) = 1) ∧
      (∀ i, μ.fstWord i = FreeGroup.of (Sum.inr i)) ∧
      ∀ i, μ.sndWord i = FreeGroup.of (Sum.inl i) := by
  obtain ⟨x, γ, hb, hk⟩ := Splitting.exists_clifford_meridian
  obtain ⟨σ⟩ := nonempty_generators isHeegaardSplitting_clifford x
  obtain ⟨v, w, hv, hw⟩ := SkeinFloer.exists_words isHeegaardSplitting_clifford x σ
  exact Splitting.exists_dual_marking_one ⟨x, σ, v, w, hv, hw⟩ γ hb hk

/-- In genus one, at the trivial representation, the symplectic form takes the value `2` on the
tangent vectors `!![1, 0; 0, -1]` at the two generators. -/
theorem twistedSurfaceForm_one_value :
    twistedSurfaceForm (stabilise (g := 1)) (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (Sum.elim (fun _ => !![1, 0; 0, -1]) 0) (Sum.elim 0 fun _ => !![1, 0; 0, -1]) = 2 := by
  set x : SurfaceTuple 1 := fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)
  set v : SurfaceTuple 1 := Sum.elim (fun _ => !![1, 0; 0, -1]) 0
  set w : SurfaceTuple 1 := Sum.elim 0 fun _ => !![1, 0; 0, -1]
  have h1 : ∀ s, matrixAt x s = 1 := fun _ => rfl
  have hx : ∀ s, (matrixAt x s).det = 1 := fun _ => det_one
  have hC : commutatorProduct x ∈ sliceDomain := by
    rw [show commutatorProduct x = 1 by
      simp [commutatorProduct, surfaceLetters, commutatorLetters, h1]]
    exact one_mem_sliceDomain
  have hl : ∀ (u : SurfaceTuple 1) s, letterVariation x u s = Matrix.of (u s) := fun u s => by
    rw [letterVariation, h1, adjugate_one, mul_one]
  have h0 : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := by simp [trace_fin_two]
  have hv : ∀ s, (letterVariation x v s).trace = 0 := fun s => by
    rw [hl]
    exact s.rec (fun _ => h0) fun _ => trace_zero (Fin 2) ℂ
  have hw : ∀ s, (letterVariation x w s).trace = 0 := fun s => by
    rw [hl]
    exact s.rec (fun _ => trace_zero (Fin 2) ℂ) fun _ => h0
  have hs : ∀ s, specialAt hx s = 1 := fun s => rfl
  have hp : ∀ {u : SurfaceTuple 1}, (∀ s, (letterVariation x u s).trace = 0) →
      prefixDeriv (4 * 1) x u = 0 := fun {u} hu => by
    have h := prefixDeriv_succ hx (0 : Fin 1) hu
    simp [hs, blockCocycle, prefixDeriv_zero] at h
    exact h
  have hD : traceForm₂ (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) !![1, 0; 0, -1] = 2 := by
    simp [traceForm₂, trace_fin_two]
    norm_num
  have h := twistedSurfaceForm_eq_sum_blocks hx hC hv hw
  rw [hp hv, hp hw] at h
  simp [surfacePairing, torusPairing, blockPairing, hs, hl, prefixDeriv_zero,
    show Matrix.of (v (Sum.inl 0)) = !![1, 0; 0, -1] from rfl,
    show Matrix.of (v (Sum.inr 0)) = 0 from rfl, show Matrix.of (w (Sum.inl 0)) = 0 from rfl,
    show Matrix.of (w (Sum.inr 0)) = !![1, 0; 0, -1] from rfl, Finset.sum_range_succ,
    blockCocycle] at h
  rw [show Matrix.of (v (Sum.inl 0) + v (Sum.inr 0)) = !![1, 0; 0, -1] from add_zero _,
    show Matrix.of (w (Sum.inl 0) + w (Sum.inr 0)) = !![1, 0; 0, -1] from zero_add _, hD] at h
  linear_combination h / 2

end FurtherTheory.LagrangianFloer

end
