/-
The shift of a class of triangles in a two-handle triple with a unimodular form of rank one.
-/
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.Degrees.PolygonParity
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Periodic
import Canon.Lemmas.Inertia.Diagonal
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Translates

/-!
# Shifts for a unimodular form of rank one

In a triple of a two-handle between homology spheres the intersection number of two triply
periodic domains is `ε` times the product of their coefficients at the framing circle, `ε = ±1`,
and some domain has coefficient one there.  The Chern pairing of a class of triangles that
vanishes on the domains of coefficient zero then has the square `ε l²`, `l` being its value on
that domain, and the signature is `ε`.  All classes of triangles with given vertices have indices
of one parity, so `l` is characteristic, hence odd, and the shift `(ε l² - 2 - 3 ε) / 4` is an
integer.

## Main results

* `FloerTheory.InvolutiveCobordism.even_pairing_add_square`: the pairing is characteristic.
* `FloerTheory.InvolutiveCobordism.isTripleSignature_of_rankOne`: the signature.
* `FloerTheory.InvolutiveCobordism.hasTriangleChernSquare_of_rankOne`: the square of a class.
* `FloerTheory.InvolutiveCobordism.exists_int_triangleShift`: the shift is an integer.
-/

open scoped Manifold Matrix
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.InvolutiveCobordism

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {L₀ : Fin d} {ε : ℤ} {P : S → ℤ}
  {pa pb pc : Fin d → ℤ}

/-- A multiple of a boundary is a boundary. -/
theorem hasPeriodicBoundary_zsmul (m : ℤ) (hP : HasPeriodicBoundary a b c z P pa pb pc) :
    HasPeriodicBoundary a b c z (m • P) (m • pa) (m • pb) (m • pc) := by
  simpa using hP.combination m 0 hP

/-- **The signature of a form of rank one** is the sign of its coefficient. -/
theorem isTripleSignature_of_rankOne (h : IsPointedTriple a b c z) (hε : ε = 1 ∨ ε = -1)
    (hP : HasPeriodicBoundary a b c z P pa pb pc) (hP₁ : pc L₀ = 1)
    (hform : ∀ R R' ja jb jc ja' jb' jc', HasPeriodicBoundary a b c z R ja jb jc →
      HasPeriodicBoundary a b c z R' ja' jb' jc' →
      ∑ i, ∑ j, jb i * jc' j * algebraicIntersection (b i) (c j) = ε * jc L₀ * jc' L₀) :
    IsTripleSignature a b c z ε := by
  obtain ⟨N, R, hR, hspan⟩ := h.exists_spanning
  choose ja jb jc hb using hR
  -- `P` and the domains less their multiples of `P`
  set A : Fin (N + 1) → Fin d → ℤ := Fin.cons pa fun i => ja i + (-jc i L₀) • pa
  set B : Fin (N + 1) → Fin d → ℤ := Fin.cons pb fun i => jb i + (-jc i L₀) • pb
  set C : Fin (N + 1) → Fin d → ℤ := Fin.cons pc fun i => jc i + (-jc i L₀) • pc
  set Q : Fin (N + 1) → S → ℤ := Fin.cons P fun i => R i + (-jc i L₀) • P
  have hQ : ∀ i, HasPeriodicBoundary a b c z (Q i) (A i) (B i) (C i) := by
    refine Fin.cases ?_ fun i => ?_
    · exact hP
    · simpa [A, B, C, Q] using (hb i).combination 1 (-jc i L₀) hP
  have hC : ∀ i, C i L₀ = (Fin.cons 1 0 : Fin (N + 1) → ℤ) i := by
    refine Fin.cases ?_ fun i => ?_ <;> simp [C, hP₁]
  set M : Fin (N + 1) → ℤ := Fin.cons ε 0
  refine ⟨N + 1, Q, Matrix.diagonal M, fun i => ⟨_, _, _, hQ i⟩, fun T hT => ?_, fun i j => ?_, ?_⟩
  · obtain ⟨r, hr⟩ := hspan T hT
    refine ⟨1, Fin.cons (∑ i, r i * jc i L₀) r, one_ne_zero, fun p hp => ?_⟩
    rw [one_mul, hr p hp, Fin.sum_univ_succ]
    simp only [Q, Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · refine ⟨_, _, _, _, _, _, hQ i, hQ j, ?_⟩
    rw [hform _ _ _ _ _ _ _ _ (hQ i) (hQ j), hC, hC]
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [M, Matrix.diagonal_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
  · rw [Matrix.diagonal_map (by simp), Matrix.signature_diagonal, Fin.sum_univ_succ]
    rcases hε with rfl | rfl <;> simp [M]

variable [Nonempty S] {x y v : SymmetricProductSpace S d}
  {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v} {l q : ℤ}

/-- The numbers `μ - 2 n_z` of two classes with the same vertices differ by an even number. -/
theorem even_shiftedIndex_sub (h : IsPointedTriple a b c z)
    {ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    {F F' : ℤ} (hF : HasShiftedIndex z ψ F) (hF' : HasShiftedIndex z ψ' F') : Even (F' - F) := by
  obtain ⟨μ, n, hμ, -, rfl⟩ := hF
  obtain ⟨μ', n', hμ', -, rfl⟩ := hF'
  have e := Polygon.negOnePow_eq_of_isTriangleIndex
    (Diag.isCurveFamily_of_isSmoothEmbedding h.2.1.1 h.2.1.2.1)
    (Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.1.1 h.2.2.1.2.1)
    (Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.2.1.1 h.2.2.2.1.2.1)
    (fun i j s t e h0 => h.2.2.2.2.1 i j s t e (by simp [crossingSign, h0]))
    (fun i j s t e h0 => h.2.2.2.2.2.2.1 i j s t e (by simp [crossingSign, h0]))
    (fun i j s t e h0 => h.2.2.2.2.2.1 i j s t e (by simp [crossingSign, h0]))
    hμ' hμ
  have := (Int.negOnePow_eq_iff _ _).1 e
  rw [show μ' - 2 * n' - (μ - 2 * n) = (μ' - μ) + 2 * (n - n') by ring]
  exact this.add (even_two_mul _)

/-- **The Chern pairing is characteristic.**  Its value on `P` has the parity of `P`'s square. -/
theorem even_pairing_add_square (h : IsPointedTriple a b c z)
    (hQ : HasQuadraticIndex a b c z x y v) (hP : IsTriplyPeriodicDomain a b c z P)
    (hq : HasIntersectionPairing a b c z P P q) (hl : HasTriangleChernPairing z ψ P l) :
    Even (l + q) := by
  obtain ⟨ψ₁, ψ₂, F₁, F₂, t₁, t₂, f₁, f₂, e⟩ := hl
  obtain ⟨L, hadd, -, hL⟩ := hQ.quadratic ψ
  obtain ⟨F, hF⟩ := hQ.exists_index ψ
  obtain ⟨ja, jb, jc, ja', jb', jc', hb, hb', rfl⟩ := id hq
  have hqn : HasIntersectionPairing a b c z (-P) (-P)
      (∑ i, ∑ j, jb i * jc' j * algebraicIntersection (b i) (c j)) := by
    refine ⟨-ja, -jb, -jc, -ja', -jb', -jc', ?_, ?_, by simp⟩
    · simpa using hasPeriodicBoundary_zsmul (-1) hb
    · simpa using hasPeriodicBoundary_zsmul (-1) hb'
  have e₁ := hL ψ₁ P _ F F₁ hP t₁ hq hF f₁
  have e₂ := hL ψ₂ (-P) _ F F₂ hP.neg t₂ hqn hF f₂
  have h0 : IsTriplyPeriodicDomain a b c z 0 := by simpa using hP.combination 0 0 hP
  have hz := hadd 0 0 h0 h0
  have hs := hadd P (-P) hP hP.neg
  rw [add_zero] at hz
  rw [add_neg_cancel] at hs
  have := even_shiftedIndex_sub h hF f₁
  rwa [show F₁ - F = l + ∑ i, ∑ j, jb i * jc' j * algebraicIntersection (b i) (c j) by linarith]
    at this

/-- **The square of a class for a form of rank one**, when the domains of coefficient zero at
the framing circle pair to zero with it. -/
theorem hasTriangleChernSquare_of_rankOne (hε : ε = 1 ∨ ε = -1)
    (hQ : HasQuadraticIndex a b c z x y v)
    (hP : HasPeriodicBoundary a b c z P pa pb pc) (hP₁ : pc L₀ = 1)
    (hform : ∀ R R' ja jb jc ja' jb' jc', HasPeriodicBoundary a b c z R ja jb jc →
      HasPeriodicBoundary a b c z R' ja' jb' jc' →
      ∑ i, ∑ j, jb i * jc' j * algebraicIntersection (b i) (c j) = ε * jc L₀ * jc' L₀)
    (hnull : ∀ R ja jb jc, HasPeriodicBoundary a b c z R ja jb jc → jc L₀ = 0 →
      HasTriangleChernPairing z ψ R 0)
    (hl : HasTriangleChernPairing z ψ P l) :
    HasTriangleChernSquare z ψ (ε * l ^ 2 : ℤ) := by
  obtain ⟨L, hadd, -, hL⟩ := hQ.exists_pairing ψ
  have hlP : l = L P := (hL _ ⟨_, _, _, hP⟩ l).1 hl
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hsm : ∀ m : ℤ, L (m • P) = m * L P := by
    have hper : ∀ m : ℤ, IsTriplyPeriodicDomain a b c z (m • P) :=
      fun m => ⟨_, _, _, hasPeriodicBoundary_zsmul m hP⟩
    have h0 : L ((0 : ℤ) • P) = 0 := by
      have := hadd _ _ (hper 0) (hper 0)
      rw [zero_smul, add_zero] at this
      rw [zero_smul]
      linarith
    have hstep : ∀ m : ℤ, L ((m + 1) • P) = L (m • P) + L P := fun m => by
      rw [add_smul, one_smul, hadd _ _ (hper m) ⟨_, _, _, hP⟩]
    intro m
    induction m using Int.induction_on with
    | zero => rw [h0, zero_mul]
    | succ i ih => rw [hstep, ih]; ring
    | pred i ih =>
      have := hstep (-(i : ℤ) - 1)
      rw [sub_add_cancel, ih] at this
      linarith
  refine ⟨(ε * l) • P, 1, ε * l ^ 2, one_pos, ?_, fun R hR => ?_, by simp⟩
  · refine ⟨_, _, _, _, _, _, hasPeriodicBoundary_zsmul _ hP, hasPeriodicBoundary_zsmul _ hP, ?_⟩
    rw [hform _ _ _ _ _ _ _ _ (hasPeriodicBoundary_zsmul _ hP) (hasPeriodicBoundary_zsmul _ hP)]
    simp only [Pi.smul_apply, smul_eq_mul, hP₁, mul_one]
    linear_combination (-(ε * l ^ 2)) * hεε
  · obtain ⟨ja, jb, jc, hb⟩ := id hR
    have hn : HasPeriodicBoundary a b c z (R + (-jc L₀) • P) (ja + (-jc L₀) • pa)
        (jb + (-jc L₀) • pb) (jc + (-jc L₀) • pc) := by
      simpa using hb.combination 1 (-jc L₀) hP
    have h0 : L (R + (-jc L₀) • P) = 0 :=
      ((hL _ ⟨_, _, _, hn⟩ 0).1 (hnull _ _ _ _ hn (by simp [hP₁]))).symm
    rw [hadd _ _ hR ⟨_, _, _, hasPeriodicBoundary_zsmul _ hP⟩, hsm, ← hlP] at h0
    refine ⟨L R, (hL R hR _).2 rfl, _, _, _, _, _, _, hasPeriodicBoundary_zsmul _ hP, hb, ?_⟩
    rw [hform _ _ _ _ _ _ _ _ (hasPeriodicBoundary_zsmul _ hP) hb]
    simp only [Pi.smul_apply, smul_eq_mul, hP₁, mul_one]
    linear_combination h0 - (l * jc L₀) * hεε

/-- **The shift of a class in a triple with a unimodular form of rank one is an integer.** -/
theorem exists_int_triangleShift (hT : IsTwoHandleTriple a b c z 1) (hε : ε = 1 ∨ ε = -1)
    (hQ : HasQuadraticIndex a b c z x y v)
    (hP : HasPeriodicBoundary a b c z P pa pb pc) (hP₁ : pc L₀ = 1)
    (hform : ∀ R R' ja jb jc ja' jb' jc', HasPeriodicBoundary a b c z R ja jb jc →
      HasPeriodicBoundary a b c z R' ja' jb' jc' →
      ∑ i, ∑ j, jb i * jc' j * algebraicIntersection (b i) (c j) = ε * jc L₀ * jc' L₀)
    (hnull : ∀ R ja jb jc, HasPeriodicBoundary a b c z R ja jb jc → jc L₀ = 0 →
      HasTriangleChernPairing z ψ R 0) :
    ∃ k : ℤ, HasTriangleShift z 1 ψ k := by
  obtain ⟨L, -, -, hL⟩ := hQ.exists_pairing ψ
  have hl := (hL _ ⟨_, _, _, hP⟩ _).2 rfl
  have hev := even_pairing_add_square hT.1 hQ ⟨_, _, _, hP⟩
    ⟨_, _, _, _, _, _, hP, hP, rfl⟩ hl
  rw [hform _ _ _ _ _ _ _ _ hP hP, hP₁, mul_one, mul_one] at hev
  obtain ⟨j, hj⟩ := hev
  refine ⟨if ε = 1 then j * j - j - 1 else -(j * j + j), hT, _, ε,
    hasTriangleChernSquare_of_rankOne hε hQ hP hP₁ hform hnull hl,
    isTripleSignature_of_rankOne hT.1 hε hP hP₁ hform, ?_⟩
  have hj' : L P = 2 * j - ε := by linarith
  rcases hε with rfl | rfl <;> simp [hj'] <;> ring

end FloerTheory.InvolutiveCobordism

end
