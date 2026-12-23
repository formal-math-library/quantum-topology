/-
A slide, in either direction, above the other handles of a field node with the same tubes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Matching
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.SlideLevel
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Bend.InnerTube
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.ShrinkTubes

/-!
# Slides in either direction

If a field node has the closed tubes of one of two nodes which differ by a slide, the other node
has all closed tubes but one in common with it, and the one left is isotopic to its partner in the
level above the other handles, in any parameters and narrowed.

## Main results

* `HandleCalculus.exists_isotopic_of_isSlide`.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

/-- Shrinking commutes with reflection. -/
theorem shrinkDisc_conj_commute {σ : ℂ → ℂ} (hσ : σ = id ∨ σ = starRingEnd ℂ) (l : ℝ) (w : ℂ) :
    shrinkDisc l (σ w) = σ (shrinkDisc l w) := by
  rcases hσ with rfl | rfl
  · rfl
  · simp [shrinkDisc, Complex.real_smul]

/-- Reflections are immersions. -/
theorem reflection_immersion {σ : ℂ → ℂ} (hσ : σ = id ∨ σ = starRingEnd ℂ) :
    ContDiff ℝ ∞ σ ∧ Injective σ ∧ ∀ w, Injective (fderiv ℝ σ w) := by
  obtain ⟨L, rfl⟩ : ∃ L : ℂ ≃L[ℝ] ℂ, σ = ⇑L := by
    rcases hσ with h | h
    · exact ⟨.refl ℝ ℂ, h⟩
    · exact ⟨Complex.conjCLE, h.trans (funext fun z => rfl)⟩
  exact ⟨L.contDiff, L.injective, fun w => by rw [L.fderiv]; exact L.injective⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {m : ℕ} {S : Set M} {T T' : Fin m → ℝ × ℂ → M}

omit [IsManifold (𝓡 4) ∞ M] in
/-- An isotopy in changed parameters and narrowed normal coordinates. -/
theorem Cerf.AreIsotopicTubes.comp_normals (h : AreIsotopicTubes S T T') (a : ℝ) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (hinj : Injective g)
    (hd : ∀ w, Injective (fderiv ℝ g w)) :
    AreIsotopicTubes S (fun i p => T i (a + ε * p.1, g p.2))
      fun i p => T' i (a + ε * p.1, g p.2) := by
  obtain ⟨H, hs, ht, rfl, rfl⟩ := h
  refine ⟨fun u i p => H u i (a + ε * p.1, g p.2), fun i => ?_, fun u =>
    (ht u).comp_normals (fun _ => a) (fun _ => hε) (fun _ => hg) (fun _ => hinj) fun _ => hd,
    rfl, rfl⟩
  exact (hs i).comp (contMDiff_fst.prodMk
    ((contMDiff_const.add (contMDiff_const.mul (contMDiff_fst.comp contMDiff_snd))).prodMk
      (hg.contMDiff.comp (contMDiff_snd.comp contMDiff_snd))))

variable [T2Space M] [CompactSpace M] {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)}
  {φ : ℝ → M → M} {N P Q : Node M}

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] in
/-- The isotopy of one slide, read in parameters and narrowed. -/
theorem exists_isotopic_reparam {b : M → ℝ} {U V : ℝ × ℂ → M} {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (hcr : ∀ p : ℝ × ℂ, U (p.1, shrinkDisc l p.2) ∈ IsFlowCut.crossed φ b ∧
      V (p.1, shrinkDisc l p.2) ∈ IsFlowCut.crossed φ b)
    (hI : AreIsotopicTubes {x | b x = 0}
      (fun _ : Fin 1 => fun p => crossPoint φ b (U (p.1, shrinkDisc l p.2)))
      (fun _ : Fin 1 => fun p => crossPoint φ b (V (p.1, shrinkDisc l p.2))))
    {U' : ℝ × ℂ → M} {a₀ ε₀ : ℝ} {σ₀ : ℂ → ℂ}
    (hU : ∀ s w, ‖w‖ ≤ 1 → U (s, w) = U' (a₀ + ε₀ * s, σ₀ w))
    (a : ℝ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {σ : ℂ → ℂ} (hσ : σ = id ∨ σ = starRingEnd ℂ) :
    ∃ l' : ℝ, 0 < l' ∧ l' ≤ 1 ∧
      (∀ p : ℝ × ℂ,
        U' (a₀ + ε₀ * a + ε₀ * ε * p.1, σ₀ (σ (shrinkDisc l' p.2))) ∈ IsFlowCut.crossed φ b ∧
          V (a + ε * p.1, σ (shrinkDisc l' p.2)) ∈ IsFlowCut.crossed φ b) ∧
      AreIsotopicTubes {x | b x = 0}
        (fun _ : Fin 1 => fun p =>
          crossPoint φ b (U' (a₀ + ε₀ * a + ε₀ * ε * p.1, σ₀ (σ (shrinkDisc l' p.2)))))
        (fun _ : Fin 1 => fun p => crossPoint φ b (V (a + ε * p.1, σ (shrinkDisc l' p.2)))) := by
  have hh : (0 : ℝ) < 1 / 2 := one_half_pos
  have hg : ∀ w, shrinkDisc l (shrinkDisc (1 / 2) (σ w)) = σ (shrinkDisc (l * (1 / 2)) w) :=
    fun w => by
      rw [shrinkDisc_shrinkDisc hl hl1 hh (by norm_num), shrinkDisc_conj_commute hσ]
  have hU' : ∀ p : ℝ × ℂ,
      U (a + ε * p.1, σ (shrinkDisc (l * (1 / 2)) p.2)) =
        U' (a₀ + ε₀ * a + ε₀ * ε * p.1, σ₀ (σ (shrinkDisc (l * (1 / 2)) p.2))) := fun p => by
    rw [hU _ _ ?_]
    · congr 1
      exact Prod.ext (by ring) rfl
    · refine le_trans (le_of_eq ?_) ((norm_shrinkDisc_le (mul_pos hl hh) (by linarith) p.2).trans
        (by linarith : 2 * (l * (1 / 2)) ≤ 1))
      rcases hσ with rfl | rfl <;> simp
  obtain ⟨hσs, hσi, hσd⟩ := reflection_immersion hσ
  refine ⟨l * (1 / 2), mul_pos hl hh, by linarith, fun p => ?_, ?_⟩
  · have := hcr (a + ε * p.1, shrinkDisc (1 / 2) (σ p.2))
    simp only [hg] at this
    exact ⟨hU' p ▸ this.1, this.2⟩
  · have h2 : ContDiff ℝ ∞ fun w => shrinkDisc (1 / 2) (σ w) :=
      (contDiff_shrinkDisc hh.le (by norm_num)).comp hσs
    have := hI.comp_normals a hε (g := fun w => shrinkDisc (1 / 2) (σ w)) h2
      ((shrinkDisc_injective hh (by norm_num)).comp hσi) fun w => by
        rw [fderiv_fun_comp (f := σ) w ((contDiff_shrinkDisc hh.le (by norm_num)).differentiable
          (by simp) _) (hσs.differentiable (by simp) _)]
        exact (fderiv_shrinkDisc_injective hh (by norm_num) _).comp (hσd w)
    simp only [hg, hU'] at this
    exact this

/-- **A slide in either direction** leaves all but one of the closed tubes of a field node with
those of one side, and that one is isotopic above the other handles to its partner on the other
side. -/
theorem exists_isotopic_of_isSlide (hf : IsMorseFunction (𝓡 4) f) (hX : IsPseudoGradient f X)
    (hN : IsFieldNode X φ N) (hP : P.IsRegular) (hQ : Q.IsRegular) (hNP : HaveSameTubes N P)
    (h : P.IsSlide Q ∨ Q.IsSlide P) :
    Q.low = N.low ∧ Q.level = N.level ∧
    ∃ (e : Fin N.count ≃ Fin Q.count) (i : Fin N.count),
      (∀ k, k ≠ i → ∃ (a ε : ℝ) (σ : ℂ → ℂ), (ε = 1 ∨ ε = -1) ∧
        (σ = id ∨ σ = starRingEnd ℂ) ∧
        ∀ s w, ‖w‖ ≤ 1 → Q.tube (e k) (s, w) = N.tube k (a + ε * s, σ w)) ∧
      ∀ (a' ε' : ℝ) (σ' : ℂ → ℂ), (ε' = 1 ∨ ε' = -1) → (σ' = id ∨ σ' = starRingEnd ℂ) →
        ∃ (a ε : ℝ) (σ : ℂ → ℂ), (ε = 1 ∨ ε = -1) ∧ (σ = id ∨ σ = starRingEnd ℂ) ∧
          ∀ b, IsFlowCut X b → (∀ p k, IsLinearZero X p k → (b p < 0 ↔
              k ≤ 2 ∧ ¬Tendsto (fun t => φ t (N.tube i (0, 0))) atTop (𝓝 p))) →
            ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧
              (∀ p : ℝ × ℂ,
                N.tube i (a + ε * p.1, σ (shrinkDisc l p.2)) ∈ IsFlowCut.crossed φ b ∧
                Q.tube (e i) (a' + ε' * p.1, σ' (shrinkDisc l p.2)) ∈ IsFlowCut.crossed φ b) ∧
              AreIsotopicTubes {x | b x = 0}
                (fun _ : Fin 1 => fun p =>
                  crossPoint φ b (N.tube i (a + ε * p.1, σ (shrinkDisc l p.2))))
                (fun _ : Fin 1 => fun p =>
                  crossPoint φ b (Q.tube (e i) (a' + ε' * p.1, σ' (shrinkDisc l p.2)))) := by
  have hcomb : ∀ {ε ε' : ℝ} {σ σ' : ℂ → ℂ}, (ε = 1 ∨ ε = -1) → (ε' = 1 ∨ ε' = -1) →
      (σ = id ∨ σ = starRingEnd ℂ) → (σ' = id ∨ σ' = starRingEnd ℂ) →
      (ε * ε' = 1 ∨ ε * ε' = -1) ∧ (σ ∘ σ' = id ∨ σ ∘ σ' = starRingEnd ℂ) := by
    intro ε ε' σ σ' hε hε' hσ hσ'
    refine ⟨by rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num, ?_⟩
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
    exacts [.inl rfl, .inr rfl, .inr rfl, .inl (funext Complex.conj_conj)]
  obtain ⟨hlow, hlev, e₀, he₀⟩ := hNP
  rcases h with ⟨hlow', hlev', e₁, i₁, j, Φ, hs⟩ | ⟨hlow', hlev', e₁, i₁, j, Φ, hs⟩
  · have hkeep := hs.2.2.2.2.2.2.1
    refine ⟨hlow'.trans hlow, hlev'.trans hlev, e₀.trans e₁, e₀.symm i₁, fun k hk => ?_,
      fun a' ε' σ' hε' hσ' => ?_⟩
    · obtain ⟨a, ε, σ, hε, hσ, h⟩ := he₀ k
      refine ⟨a, ε, σ, hε, hσ, fun s w hw => ?_⟩
      rw [Equiv.trans_apply, hkeep _ (fun e => hk (by simp [← e])), h s w hw]
    · obtain ⟨a₀, ε₀, σ₀, hε₀, hσ₀, h₀⟩ := he₀ (e₀.symm i₁)
      rw [e₀.apply_symm_apply] at h₀
      obtain ⟨h1, h2⟩ := hcomb hε₀ hε' hσ₀ hσ'
      refine ⟨a₀ + ε₀ * a', ε₀ * ε', σ₀ ∘ σ', h1, h2, fun b hb hneg => ?_⟩
      obtain ⟨l, hl, hl1, hcr, hI⟩ := exists_isotopic_crossPoint_of_isSlideAlong hf hX hN hP hQ
        hlev hs e₀.symm (fun k _ => by
          obtain ⟨a, ε, σ, hε, hσ, h⟩ := he₀ (e₀.symm k)
          rw [e₀.apply_symm_apply] at h
          exact ⟨a, ε, σ, hε, hσ, h⟩) hb hneg
      simp only [Equiv.trans_apply, e₀.apply_symm_apply]
      exact exists_isotopic_reparam hl hl1 hcr hI h₀ a' hε' hσ'
  · have hkeep := hs.2.2.2.2.2.2.1
    refine ⟨hlow'.symm.trans hlow, hlev'.symm.trans hlev, e₀.trans e₁.symm, e₀.symm (e₁ i₁),
      fun k hk => ?_, fun a' ε' σ' hε' hσ' => ?_⟩
    · obtain ⟨a, ε, σ, hε, hσ, h⟩ := he₀ k
      refine ⟨a, ε, σ, hε, hσ, fun s w hw => ?_⟩
      rw [Equiv.trans_apply, ← hkeep _ (fun e => hk (by simp [← e])), e₁.apply_symm_apply,
        h s w hw]
    · obtain ⟨a₀, ε₀, σ₀, hε₀, hσ₀, h₀⟩ := he₀ (e₀.symm (e₁ i₁))
      rw [e₀.apply_symm_apply] at h₀
      obtain ⟨h1, h2⟩ := hcomb hε₀ hε' hσ₀ hσ'
      refine ⟨a₀ + ε₀ * a', ε₀ * ε', σ₀ ∘ σ', h1, h2, fun b hb hneg => ?_⟩
      obtain ⟨l, hl, hl1, hcr, hI⟩ := exists_isotopic_crossPoint_of_isSlideAlong hf hX hN hQ hP
        (hlev'.symm.trans hlev) hs (e₁.trans e₀.symm) (fun k hk => by
          obtain ⟨a, ε, σ, hε, hσ, h⟩ := he₀ (e₀.symm (e₁ k))
          rw [e₀.apply_symm_apply] at h
          refine ⟨a, ε, σ, hε, hσ, fun s w hw => ?_⟩
          rw [Equiv.trans_apply, ← hkeep k hk]
          exact h s w hw) hb hneg
      simp only [Equiv.trans_apply, e₀.apply_symm_apply, e₁.symm_apply_apply]
      exact exists_isotopic_reparam hl hl1 (fun p => (hcr p).symm) hI.symm h₀ a' hε' hσ'

end HandleCalculus

end
