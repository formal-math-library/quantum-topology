/-
The conjugate of a regular disc is regular.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Transport.Regular
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.HeegaardFloer.Conjugation.Disk
import Canon.Lemmas.HeegaardFloer.Conjugation.PathTransfer
import Canon.Lemmas.HeegaardFloer.Conjugation.StripMirror

/-!
# Regular discs under conjugation

A chart family along a disc, composed with the reflection `(s, t) ↦ (1 - s, t)` of the strip, is
one along the reflected disc for the tori in the other order.  For the path `-J_{1-s}` its two
coefficients are the reflected ones with the opposite sign, so the reflected disc is regular for
this path when the disc is regular for `J`.  With a diffeomorphism of symmetric products this says
that the conjugate of a regular disc is regular for the conjugate path, and conversely.

## Main results

* `HeegaardFloer.Conjugation.isDiscChart_mirror`: the reflected chart family.
* `HeegaardFloer.Conjugation.isRegularDisc_reflect`: regularity under reflection.
* `HeegaardFloer.Conjugation.isRegularDisc_conjPath_iff`: regularity under conjugation.
-/

open scoped Manifold ContDiff Topology ENNReal ComplexConjugate
open Set Metric FloerAnalysis

noncomputable section

namespace HeegaardFloer.Conjugation

open ModuliTransport NearlySymmetricTransport

/-- Reflecting the strip in its middle line is the reflection `z ↦ -z̄` of the disc. -/
theorem stripMap_one_sub_conj {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1) :
    HeegaardFloer.stripMap (1 - conj w) = -conj (HeegaardFloer.stripMap w) := by
  have hc : HeegaardFloer.stripMap (conj w) = conj (HeegaardFloer.stripMap w) := by
    have hE := exp_pi_I_mul_add_I_ne_zero h0 h1
    have hE' := exp_pi_I_mul_add_I_ne_zero (w := conj w) (by simpa using h0) (by simpa using h1)
    have hinv : conj (Complex.exp (Real.pi * Complex.I * w)) =
        (Complex.exp (Real.pi * Complex.I * conj w))⁻¹ := by
      rw [← Complex.exp_conj, ← Complex.exp_neg]
      simp
    have hne := Complex.exp_ne_zero ((Real.pi : ℂ) * Complex.I * conj w)
    have hcE : conj (Complex.exp (Real.pi * Complex.I * w) + Complex.I) ≠ 0 := by
      simpa [-map_add] using (starRingEnd ℂ).injective.ne hE
    unfold HeegaardFloer.stripMap
    simp only [map_div₀, map_mul, map_neg, map_sub, map_add, Complex.conj_I, hinv] at hcE ⊢
    generalize Complex.exp (Real.pi * Complex.I * conj w) = e at hE' hcE hne ⊢
    rw [div_eq_div_iff hE' hcE]
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [StripDisc.stripMap_one_sub
    (exp_pi_I_mul_add_I_ne_zero (w := conj w) (by simpa using h0) (by simpa using h1)), hc]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- A chart family composed with the reflection of the strip. -/
def mirrorFamily {Y F : Type*} (Φ : (ℝ × ℝ) × Y → F) : (ℝ × ℝ) × Y → F :=
  fun q => Φ (mirror q.1, q.2)

/-- The derivative of the reflected family. -/
theorem flatDeriv_mirrorFamily (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (q : (ℝ × ℝ) × (Fin d → ℂ)) :
    GLUB.flatDeriv (E := Fin d → ℂ) (mirrorFamily Φ) q =
      (GLUB.flatDeriv (E := Fin d → ℂ) Φ (mirror q.1, q.2)).comp
      (mirrorLinear.prodMap (ContinuousLinearMap.id ℝ (Fin d → ℂ))) := by
  set g : (ℝ × ℝ) × (Fin d → ℂ) → (ℝ × ℝ) × (Fin d → ℂ) := fun q => (mirror q.1, q.2) with hg
  have hd : ∀ q, HasFDerivAt g
      (mirrorLinear.prodMap (ContinuousLinearMap.id ℝ (Fin d → ℂ))) q :=
    fun q => ((hasFDerivAt_mirror q.1).comp q hasFDerivAt_fst).prodMk hasFDerivAt_snd
  by_cases h : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (g q)
  · have hc := mfderiv_comp (I := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
      (I' := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ))) (I'' := 𝓘(ℝ, Fin d → ℂ)) q h
      (hd q).differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, (hd q).fderiv] at hc
    exact hc
  · have h' : ¬MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ)
        (mirrorFamily Φ) q := fun h' => h <| by
      have hgg : g (g q) = q := Prod.ext (mirror_mirror q.1) rfl
      have hΦ : Φ = mirrorFamily Φ ∘ g :=
        funext fun x => congrArg Φ (Prod.ext (mirror_mirror x.1).symm rfl)
      rw [hΦ]
      exact (hgg.symm ▸ h').comp (g q) (hd (g q)).differentiableAt.mdifferentiableAt
    show mfderiv 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) (mirrorFamily Φ) q =
      (mfderiv 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (g q)).comp _
    rw [mfderiv_zero_of_not_mdifferentiableAt h', mfderiv_zero_of_not_mdifferentiableAt h]
    exact (ContinuousLinearMap.zero_comp _).symm

/-- The derivative of the reflected family along the fibre. -/
theorem fibreDeriv_mirrorFamily (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (q : (ℝ × ℝ) × (Fin d → ℂ)) :
    GLUB.fibreDeriv (mirrorFamily Φ) q = GLUB.fibreDeriv Φ (mirror q.1, q.2) :=
  ContinuousLinearMap.ext fun v => by
    simp [GLUB.fibreDeriv, flatDeriv_mirrorFamily]

/-- The derivative of the reflected family along the strip. -/
theorem baseDeriv_mirrorFamily (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (q : (ℝ × ℝ) × (Fin d → ℂ))
    (w : ℝ × ℝ) :
    GLUB.baseDeriv (mirrorFamily Φ) q w =
      GLUB.baseDeriv Φ (mirror q.1, q.2) (mirrorLinear w) := by
  simp [GLUB.baseDeriv, flatDeriv_mirrorFamily]

/-- The path `s ↦ -J_{1-s}`. -/
def mirrorPath (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X :=
  fun s x => -J (1 - s) x

variable (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)

/-- The structure of the reflected path at a point of the reflected family. -/
theorem flatPath_mirrorFamily (q : (ℝ × ℝ) × (Fin d → ℂ)) :
    GLUB.flatPath (mirrorPath J) q.1.1 (mirrorFamily Φ q) =
      -GLUB.flatPath J (mirror q.1).1 (Φ (mirror q.1, q.2)) :=
  rfl

/-- The reflected family has the reflected coefficient of `∂ξ/∂t`, with the opposite sign. -/
theorem chartA_mirrorFamily (q : (ℝ × ℝ) × (Fin d → ℂ)) :
    GLUB.chartA (mirrorFamily Φ) (mirrorPath J) q = -GLUB.chartA Φ J (mirror q.1, q.2) := by
  simp only [GLUB.chartA, fibreDeriv_mirrorFamily, flatPath_mirrorFamily,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg]

/-- The reflected family has the reflected term of order zero, with the opposite sign. -/
theorem chartB_mirrorFamily (q : (ℝ × ℝ) × (Fin d → ℂ)) :
    GLUB.chartB (mirrorFamily Φ) (mirrorPath J) q = -GLUB.chartB Φ J (mirror q.1, q.2) := by
  have h1 : mirrorLinear (1, 0) = -((1, 0) : ℝ × ℝ) := by simp [mirrorLinear]
  have h2 : mirrorLinear (0, 1) = ((0, 1) : ℝ × ℝ) := by simp [mirrorLinear]
  simp only [GLUB.chartB, fibreDeriv_mirrorFamily, baseDeriv_mirrorFamily, flatPath_mirrorFamily,
    h1, h2, map_neg, _root_.neg_apply, ← neg_add]

variable {Φ J} {Tα Tβ : Set X} {x y : X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- The reflected chart family, for the tori in the other order and the same ends. -/
theorem isDiscChart_mirror (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) :
    TR.IsDiscChart Tβ Tα x y (mirrorFamily Φ) (mirrorFamily Ψ)
      ((fun q => (mirror q.1, q.2)) ⁻¹' V) ((fun q => (mirror q.1, q.2)) ⁻¹' W) ρ R where
  radius_pos := h.radius_pos
  time_nonneg := h.time_nonneg
  isOpen_source := h.isOpen_source.preimage
    ((contDiff_mirror.continuous (n := 0)).comp continuous_fst |>.prodMk continuous_snd)
  isOpen_target := h.isOpen_target.preimage
    ((contDiff_mirror.continuous (n := 0)).comp continuous_fst |>.prodMk continuous_snd)
  subset_source q hq := h.subset_source ⟨mirror_mem_strip_iff.2 hq.1, hq.2⟩
  contMDiffOn := h.contMDiffOn.comp
    ((contDiff_mirror.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn fun _ hq => hq
  isInvertible q hq := by
    rw [fibreDeriv_mirrorFamily]
    exact h.isInvertible _ hq
  contMDiffOn_inverse := h.contMDiffOn_inverse.comp
    ((contDiff_mirror.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
    fun _ hq => hq
  left_inv q hq := by
    obtain ⟨h1, h2⟩ := h.left_inv _ hq
    exact ⟨h1, h2⟩
  right_inv q hq := by
    obtain ⟨h1, h2⟩ := h.right_inv _ hq
    exact ⟨h1, h2⟩
  static_pos q t hq hR ht := h.static_pos (mirror q.1, q.2) t hq hR ht
  static_neg q t hq hR ht := h.static_neg (mirror q.1, q.2) t hq hR ht
  zero_pos q hq hR := h.zero_pos (mirror q) hq hR
  zero_neg q hq hR := h.zero_neg (mirror q) hq hR
  edge_zero t v hv := by
    simp only [mirrorFamily, mirror_apply, sub_zero]
    exact h.edge_one t v hv
  edge_one t v hv := by
    simp only [mirrorFamily, mirror_apply, sub_self]
    exact h.edge_zero t v hv

omit [ChartedSpace (Fin d → ℂ) X] in
/-- The strip form of a reflected map is the reflected strip form. -/
theorem stripForm_reflect (u : C(closedBall (0 : ℂ) 1, X)) {q : ℝ × ℝ} (hq : q ∈ strip) :
    stripForm (u.comp reflect) q = stripForm u (mirror q) := by
  have e : ((mirror q).1 : ℂ) + (mirror q).2 * Complex.I =
      1 - conj ((q.1 : ℂ) + q.2 * Complex.I) := by
    simp [mirror_apply]
    ring
  unfold stripForm
  rw [show u.comp reflect = conjDisk (ContinuousMap.id X) u from rfl, diskExtension_conjDisk, e,
    stripMap_one_sub_conj (by simpa using hq.1.1) (by simpa using hq.1.2)]
  rfl

/-- **A reflected disc is regular for the path `-J_{1-s}`.** -/
theorem isRegularDisc_reflect {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : C(closedBall (0 : ℂ) 1, X)}
    (h : TR.IsRegularDisc p J Tα Tβ x y u) :
    TR.IsRegularDisc p (mirrorPath J) Tβ Tα x y (u.comp reflect) := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, ⟨⟨r, hr, hle⟩, hξ⟩, hreg⟩ := h
  refine ⟨_, _, _, _, ρ, R, isDiscChart_mirror hc, mirrorSection d p ξ, ⟨⟨r, hr, fun q => ?_⟩,
    fun q hq => ?_⟩, isRegularZero_mirror (fun x z => ?_) (fun x z => ?_) hreg⟩
  · rw [rep_mirrorSection]
    exact hle _
  · rw [stripForm_reflect u hq, hξ _ (mirror_mem_strip_iff.2 hq), rep_mirrorSection]
    rfl
  · exact chartA_mirrorFamily Φ J (x, z.2)
  · exact chartB_mirrorFamily Φ J (x, z.2)

section SymmetricProduct

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {n : ℕ}
  {h : S ≃ₜ S'}

/-- The conjugate of a regular disc is regular for the conjugate path. -/
theorem isRegularDisc_conjPath (hh : IsAntiBiholomorphic h) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {K : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace S n)}
    {A B : Set (SymmetricProductSpace S n)} {A' B' : Set (SymmetricProductSpace S' n)}
    (hA : ∀ z, symHomeomorph h n z ∈ A' ↔ z ∈ B) (hB : ∀ z, symHomeomorph h n z ∈ B' ↔ z ∈ A)
    {a b : SymmetricProductSpace S n} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S n)}
    (hu : TR.IsRegularDisc p K A B a b u) :
    TR.IsRegularDisc p (conjPath hh K) A' B' (symHomeomorph h n a) (symHomeomorph h n b)
      (conjDisk (symHomeomorph h n : C(_, _)) u) :=
  isRegularDisc_reflect
    (hu.comp_diffeomorph (intertwines_transport (symDiffeomorph hh n) K) hB hA)

/-- **A disc is regular exactly when its conjugate is, for the conjugate path.** -/
theorem isRegularDisc_conjPath_iff (hh : IsAntiBiholomorphic h) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {K : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace S n)}
    {A B : Set (SymmetricProductSpace S n)} {A' B' : Set (SymmetricProductSpace S' n)}
    (hA : ∀ z, symHomeomorph h n z ∈ A' ↔ z ∈ B) (hB : ∀ z, symHomeomorph h n z ∈ B' ↔ z ∈ A)
    {a b : SymmetricProductSpace S n} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S n)} :
    TR.IsRegularDisc p (conjPath hh K) A' B' (symHomeomorph h n a) (symHomeomorph h n b)
        (conjDisk (symHomeomorph h n : C(_, _)) u) ↔
      TR.IsRegularDisc p K A B a b u := by
  refine ⟨fun hu => ?_, isRegularDisc_conjPath hh hA hB⟩
  have hinv : ∀ z, symHomeomorph h.symm n z = (symHomeomorph h n).symm z := fun _ => rfl
  have hA2 : ∀ z, symHomeomorph h.symm n z ∈ A ↔ z ∈ B' := fun z => by
    rw [hinv, ← hB, Homeomorph.apply_symm_apply]
  have hB2 : ∀ z, symHomeomorph h.symm n z ∈ B ↔ z ∈ A' := fun z => by
    rw [hinv, ← hA, Homeomorph.apply_symm_apply]
  have key : ∀ (J : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace S n)) a' b' u',
      J = K → a' = a → b' = b → u' = u → TR.IsRegularDisc p J A B a' b' u' →
        TR.IsRegularDisc p K A B a b u := by
    rintro _ _ _ _ rfl rfl rfl rfl hreg
    exact hreg
  exact key _ _ _ _ (conjPath_symm_conjPath hh K) ((symHomeomorph h n).symm_apply_apply a)
    ((symHomeomorph h n).symm_apply_apply b) (conjDisk_conjDisk (symHomeomorph h n) u)
    (isRegularDisc_conjPath hh.symm hA2 hB2 hu)

end SymmetricProduct

end HeegaardFloer.Conjugation
