/-
The self-indexing Morse functions of the Heegaard diagrams of gradient-like flows.
-/
import Canon.Export.Invariant.FlowDiagram
import Canon.Export.Manifold.PseudoGradient
import Canon.Lemmas.Export.Manifold.DiagonalQuadratic
import Canon.Lemmas.Manifold.ChartLinearChange
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Morse functions of diagrams of flows

At a point at which a function and a field are in normal form with `k` minus signs the function has
a non-degenerate critical point of index `k`.  So twice the field of a self-indexing pair is a
pseudo-gradient of the function, and the value of the function at a critical point is its index.

## Main results

* `Published3.HeegaardDiagram.morseIndexB_eq_of_hasMorseZero`: the index in a normal form.
* `Published3.HeegaardDiagram.setOf_isCriticalPoint_of_pair`: the critical points of a self-indexing
  pair, by their index.
* `Published3.HeegaardDiagram.isPseudoGradient_two_smul`,
  `Published3.HeegaardDiagram.hasMorseZero_of_isPseudoGradient`: the field of a self-indexing pair
  is half of a pseudo-gradient.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology
open Export Export.IsDiagramOfFlow Export.Manifold.DiagQuadratic

noncomputable section

namespace Published3.HeegaardDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {f : M → ℝ} {v : ∀ q : M, TangentSpace (𝓡 3) q} {p : M} {k g : ℕ}

/-- The signs of the normal form with `k` minus signs. -/
def sign (k : ℕ) (i : Fin 3) : ℝ := if (i : ℕ) < k then -1 else 1

theorem sign_ne_zero (k : ℕ) (i : Fin 3) : sign k i ≠ 0 := by
  rw [sign]
  split_ifs <;> norm_num

/-- If a function is in some chart a constant plus a sum of squares with `k` minus signs, then the
centre of the chart is a non-degenerate critical point of index `k`. -/
theorem morseIndexB_eq_of_chart {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hp : p ∈ e.source) (h0 : e p = 0) {c : ℝ}
    (hq : ∀ q ∈ e.source, f q = c + ∑ i, sign k i * e q i ^ 2) (hk : k ≤ 3) :
    IsNondegenerateCriticalPointB (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = k := by
  have hd : e.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have hs : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 e p :=
    ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hp)).of_le
      (by norm_cast)
  have hg : ContDiff ℝ ∞ fun y => c + quad (sign k) y := contDiff_const.add (contDiff_quad (sign k))
  have hfd : fderiv ℝ (fun y => c + quad (sign k) y) = fderiv ℝ (quad (sign k)) :=
    funext fun y => fderiv_const_add c
  have hfe : f =ᶠ[𝓝 p] (fun y => c + quad (sign k) y) ∘ e :=
    eventually_of_mem (e.open_source.mem_nhds hp) fun x hx => by
      simp [quad_apply, hq x hx]
  have hnd := isNondegenerateCriticalPointB_quad (sign k) (sign_ne_zero k)
  rw [isNondegenerateCriticalPoint_iff_fderiv] at hnd
  have hi : (𝓡 3).IsInteriorPoint p := BoundarylessManifold.isInteriorPoint
  have h1 : fderiv ℝ (fun y => c + quad (sign k) y) (e p) = 0 := by rw [hfd, h0, hnd.1.2]
  refine ⟨isNondegenerateCriticalPoint_of_eventuallyEq_comp hi hs (hd.mfderiv_bijective hp)
    (hg.contDiffAt.of_le (by norm_cast)) h1 (by rw [hfd, h0]; exact hnd.2) hfe, ?_⟩
  rw [morseIndex_of_eventuallyEq_comp hi hs (hd.mfderiv_bijective hp)
    (hg.contDiffAt.of_le (by norm_cast)) h1 hfe, hfd, h0, ← morseIndex_eq_sigNeg_fderiv,
    morseIndexB_quad]
  have hneg : {i : Fin 3 | sign k i < 0} = range (Fin.castLE hk) := by
    rw [Fin.range_castLE]
    ext i
    by_cases hl : (i : ℕ) < k <;> simp [sign, hl]
  rw [hneg, ← image_univ, ncard_image_of_injective _ (Fin.castLE_injective hk), ncard_univ,
    Nat.card_fin]

/-- In a normal form with `k` minus signs the point is a non-degenerate critical point of index
`k`. -/
theorem morseIndexB_eq_of_hasMorseZero (h : HasMorseZero f v p k) (hk : k ≤ 3) :
    IsNondegenerateCriticalPointB (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = k := by
  obtain ⟨e, he, hp, h0, hq⟩ := h
  exact morseIndexB_eq_of_chart he hp h0 (fun q hqe => (hq q hqe).1) hk

omit [IsManifold (𝓡 3) ∞ M] in
/-- In a normal form the value is the number of minus signs. -/
theorem eq_of_hasMorseZero (h : HasMorseZero f v p k) : f p = k := by
  obtain ⟨e, -, hp, h0, hq⟩ := h
  simpa [h0] using (hq p hp).1

variable {a₀ b₀ : M} {a b : Fin g → M}

/-- The critical points of the function of a self-indexing pair. -/
theorem isCriticalPoint_iff_of_pair (h : IsSelfIndexingPair f v a₀ b₀ a b) :
    IsCriticalPoint (𝓡 3) f p ↔ p ∈ insert a₀ (range a) ∪ insert b₀ (range b) := by
  obtain ⟨-, -, -, -, h0, h1, h2, h3, hpos⟩ := h
  refine ⟨fun hp => by_contra fun hn => ?_, ?_⟩
  · have := hpos p hn
    rw [hp.2] at this
    exact lt_irrefl _ this
  · rintro ((rfl | ⟨i, rfl⟩) | rfl | ⟨i, rfl⟩)
    exacts [(morseIndexB_eq_of_hasMorseZero h0 (by norm_num)).1.2.1,
      (morseIndexB_eq_of_hasMorseZero (h1 i) (by norm_num)).1.2.1,
      (morseIndexB_eq_of_hasMorseZero h3 le_rfl).1.2.1,
      (morseIndexB_eq_of_hasMorseZero (h2 i) (by norm_num)).1.2.1]

/-- At a critical point the pair is in normal form, with the index as the number of minus signs. -/
theorem exists_hasMorseZero_of_pair (h : IsSelfIndexingPair f v a₀ b₀ a b)
    (hp : IsCriticalPoint (𝓡 3) f p) : ∃ k ≤ 3, HasMorseZero f v p k := by
  have hp' := (isCriticalPoint_iff_of_pair h).1 hp
  obtain ⟨-, -, -, -, h0, h1, h2, h3, -⟩ := h
  rcases hp' with (rfl | ⟨i, rfl⟩) | rfl | ⟨i, rfl⟩
  exacts [⟨0, by norm_num, h0⟩, ⟨1, by norm_num, h1 i⟩, ⟨3, le_rfl, h3⟩, ⟨2, by norm_num, h2 i⟩]

/-- The function of a self-indexing pair is self-indexing. -/
theorem eq_morseIndexB_of_pair (h : IsSelfIndexingPair f v a₀ b₀ a b)
    (hp : IsCriticalPoint (𝓡 3) f p) : f p = morseIndexB (𝓡 3) f p := by
  obtain ⟨k, hk, hz⟩ := exists_hasMorseZero_of_pair h hp
  rw [(morseIndexB_eq_of_hasMorseZero hz hk).2, eq_of_hasMorseZero hz]

/-- The critical points of a given index. -/
theorem setOf_isCriticalPoint_of_pair (h : IsSelfIndexingPair f v a₀ b₀ a b) :
    {p | IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 0} = {a₀} ∧
      {p | IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 1} = range a ∧
      {p | IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 2} = range b ∧
      {p | IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 3} = {b₀} := by
  have hc := fun p => isCriticalPoint_iff_of_pair (p := p) h
  obtain ⟨-, -, -, -, h0, h1, h2, h3, -⟩ := h
  have e0 := (morseIndexB_eq_of_hasMorseZero h0 (by norm_num)).2
  have e1 := fun i => (morseIndexB_eq_of_hasMorseZero (h1 i) (by norm_num)).2
  have e2 := fun i => (morseIndexB_eq_of_hasMorseZero (h2 i) (by norm_num)).2
  have e3 := (morseIndexB_eq_of_hasMorseZero h3 le_rfl).2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext p <;> refine (and_congr_left fun _ => hc p).trans ⟨?_, ?_⟩
  · rintro ⟨(hp | ⟨i, rfl⟩) | rfl | ⟨i, rfl⟩, hf⟩
    exacts [hp, absurd ((e1 i).symm.trans hf) (by norm_num),
      absurd (e3.symm.trans hf) (by norm_num), absurd ((e2 i).symm.trans hf) (by norm_num)]
  · rintro rfl
    exact ⟨Or.inl (Or.inl rfl), e0⟩
  · rintro ⟨(rfl | hp) | rfl | ⟨i, rfl⟩, hf⟩
    exacts [absurd (e0.symm.trans hf) (by norm_num), hp, absurd (e3.symm.trans hf) (by norm_num),
      absurd ((e2 i).symm.trans hf) (by norm_num)]
  · rintro ⟨i, rfl⟩
    exact ⟨Or.inl (Or.inr ⟨i, rfl⟩), e1 i⟩
  · rintro ⟨(rfl | ⟨i, rfl⟩) | rfl | hp, hf⟩
    exacts [absurd (e0.symm.trans hf) (by norm_num), absurd ((e1 i).symm.trans hf) (by norm_num),
      absurd (e3.symm.trans hf) (by norm_num), hp]
  · rintro ⟨i, rfl⟩
    exact ⟨Or.inr (Or.inr ⟨i, rfl⟩), e2 i⟩
  · rintro ⟨(rfl | ⟨i, rfl⟩) | hp | ⟨i, rfl⟩, hf⟩
    exacts [absurd (e0.symm.trans hf) (by norm_num), absurd ((e1 i).symm.trans hf) (by norm_num),
      hp, absurd ((e2 i).symm.trans hf) (by norm_num)]
  · rintro rfl
    exact ⟨Or.inr (Or.inl rfl), e3⟩

/-- Twice the field of a self-indexing pair is a pseudo-gradient of the function. -/
theorem isPseudoGradient_two_smul (h : IsSelfIndexingPair f v a₀ b₀ a b) :
    Export.Manifold.IsPseudoGradient 3 f fun q => (2 : ℝ) • v q := by
  refine ⟨⟨h.1, fun p hp => ?_⟩, ContMDiff.const_smul_section h.2.1, fun q hq => ?_, fun p hp => ?_⟩
  · obtain ⟨k, hk, hz⟩ := exists_hasMorseZero_of_pair h hp
    exact (morseIndexB_eq_of_hasMorseZero hz hk).1
  · have hpos := h.2.2.2.2.2.2.2.2 q fun hm => hq ((isCriticalPoint_iff_of_pair h).2 hm)
    rw [map_smul]
    exact mul_pos two_pos hpos
  · obtain ⟨k, hk, hz⟩ := exists_hasMorseZero_of_pair h hp
    have hfp := eq_of_hasMorseZero hz
    obtain ⟨e, he, hpe, h0, hq⟩ := hz
    refine ⟨e, he, sign k, hpe, h0, fun i => ?_, fun x hx => ⟨?_, ?_⟩⟩
    · rw [sign]
      split_ifs <;> simp
    · rw [hfp, (hq x hx).1]
      rfl
    · refine (map_smul _ _ _).trans ((congrArg ((2 : ℝ) • ·) (hq x hx).2).trans ?_)
      refine PiLp.ext fun i => ?_
      exact (mul_assoc _ _ _).symm

/-- Three signs can be put in order, the minus signs first. -/
theorem exists_perm_eq_sign {ε : Fin 3 → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    ∃ (k : ℕ) (σ : Equiv.Perm (Fin 3)), k ≤ 3 ∧ ∀ i, ε (σ i) = sign k i := by
  have key : ∀ b : Fin 3 → Bool, ∃ σ : Equiv.Perm (Fin 3), ∀ i : Fin 3,
      b (σ i) = decide ((i : ℕ) < (Finset.univ.filter fun j => b j = true).card) := by decide
  obtain ⟨σ, hσ⟩ := key fun i => decide (ε i = -1)
  refine ⟨_, σ, (Finset.card_le_univ (Finset.univ.filter fun j => decide (ε j = -1) = true)),
    fun i => ?_⟩
  have := hσ i
  rw [decide_eq_decide] at this
  rw [sign]
  split_ifs with h
  · exact this.2 h
  · exact (hε _).resolve_right fun h' => h (this.1 h')

/-- Half of a pseudo-gradient of a self-indexing function is in normal form with the function at
every critical point. -/
theorem hasMorseZero_of_isPseudoGradient (h : Export.Manifold.IsPseudoGradient 3 f v)
    (hp : IsCriticalPoint (𝓡 3) f p) (hk : f p = k) (hi : morseIndexB (𝓡 3) f p = k) :
    HasMorseZero f (fun q => (2 : ℝ)⁻¹ • v q) p k := by
  obtain ⟨e, he, ε, hpe, h0, hε, hq⟩ := h.normal_form p hp
  obtain ⟨j, σ, hj, hσ⟩ := exists_perm_eq_sign hε
  let R := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm).toContinuousLinearEquiv
  have hR : ∀ (y : EuclideanSpace ℝ (Fin 3)) i, R y i = y (σ i) := fun y i => rfl
  let e' := e.trans R.toHomeomorph.toOpenPartialHomeomorph
  have he' : e' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M :=
    trans_continuousLinearEquiv_mem_maximalAtlas he R
  have hs : e'.source = e.source := by simp [e']
  have h0' : e' p = 0 := (congrArg R h0).trans (map_zero R)
  have hf : ∀ q ∈ e'.source, f q = f p + ∑ i, sign j i * e' q i ^ 2 := fun q hqe => by
    rw [(hq q (hs ▸ hqe)).1, ← Equiv.sum_comp σ]
    exact congrArg (f p + ·) (Finset.sum_congr rfl fun i _ => by rw [hσ]; rfl)
  obtain rfl : j = k := (morseIndexB_eq_of_chart he' (hs ▸ hpe) h0' hf hj).2.symm.trans hi
  refine ⟨e', he', hs ▸ hpe, h0', fun q hqe => ⟨hk ▸ hf q hqe, ?_⟩⟩
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) e q :=
    ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
      (e.open_source.mem_nhds (hs ▸ hqe))).mdifferentiableAt (by simp)
  have hm : mfderiv (𝓡 3) (𝓡 3) e' q (v q) = R (mfderiv (𝓡 3) (𝓡 3) e q (v q)) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L (v q))
      (R.toContinuousLinearMap.hasMFDerivAt.comp q hd.hasMFDerivAt).mfderiv
  refine (map_smul _ _ _).trans ((congrArg ((2 : ℝ)⁻¹ • ·) (hm.trans (congrArg R
    (hq q (hs ▸ hqe)).2))).trans ?_)
  refine PiLp.ext fun i => ?_
  show (2 : ℝ)⁻¹ * (2 * ε (σ i) * e q (σ i)) = sign j i * e q (σ i)
  rw [hσ, mul_assoc, inv_mul_cancel_left₀ two_ne_zero]

end Published3.HeegaardDiagram
