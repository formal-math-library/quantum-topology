/-
The pairing of Atiyah and Bott is invariant under the rotation of harmonic forms.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Positivity

/-!
# The pairing of two rotated harmonic classes

The periods of two twisted holomorphic forms `f dz`, `f' dz` pair as those of their rotations: the
difference is four times the real part of the pairing of their holomorphic primitives, the integral
round the relator polygon of a form `dz ∧ dz`, which is zero by Cauchy's theorem.

## Main results

* `FurtherTheory.Faithful.atiyahBottPairing_negStar`
-/

open Complex Matrix Set FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {ι : RelatorGroup g →* SL(2, ℝ)}

/-- A function of the sides of the relator polygon has sum zero if, up to the difference of the
values of a function at the ends, it is antisymmetric and invariant under the group. -/
theorem sum_relatorCorner_eq_zero {A : Type*} [AddCommGroup A]
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) {K E : ℂ → ℂ → A} {W : ℂ → A}
    (hK : ∀ a ∈ upperHalfPlaneSet, ∀ b ∈ upperHalfPlaneSet, K a b = E a b + (W a - W b))
    (hanti : ∀ a ∈ upperHalfPlaneSet, ∀ b ∈ upperHalfPlaneSet, E b a = -E a b)
    (hinv : ∀ γ, ∀ a ∈ upperHalfPlaneSet, ∀ b ∈ upperHalfPlaneSet,
      E (moebius (ι γ) a) (moebius (ι γ) b) = E a b) :
    ∑ l : Fin (surfaceWord g).length, K (relatorCorner ι l) (relatorCorner ι (l + 1)) = 0 := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hc : ∀ j, relatorCorner ι j ∈ upperHalfPlaneSet := fun j => moebius_mem _ hI
  simp only [hK _ (hc _) _ (hc _), Finset.sum_add_distrib, sum_relatorCorner_sub, add_zero]
  rw [← sum_letterSign_eq_zero fun x => E I (moebius (markedGenerator h x) I)]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold letterSign relatorCorner
  rw [relatorPrefix_succ]
  cases ((surfaceWord g).get l).2
  · have h1 : moebius (markedGenerator h ((surfaceWord g).get l).1) I ∈ upperHalfPlaneSet :=
      moebius_mem _ hI
    simp only [cond_false]
    rw [← hanti I hI _ h1, ← hinv (relatorPrefix g l * (PresentedGroup.of
      ((surfaceWord g).get l).1)⁻¹) _ h1 I hI, ← moebius_mul _ _ hI, ← hι, ← map_mul,
      inv_mul_cancel_right]
  · simp only [cond_true]
    rw [map_mul, moebius_mul _ _ hI, hinv _ I hI _ (moebius_mem _ hI), hι]

/-- The trace of the product of two matrices given as vectors. -/
def traceForm (p q : EuclideanSpace ℂ (Fin n × Fin n)) : ℂ :=
  Matrix.trace (toVec.symm p * toVec.symm q)

/-- The trace form in coordinates. -/
theorem traceForm_eq_sum (p q : EuclideanSpace ℂ (Fin n × Fin n)) :
    traceForm p q = ∑ i, ∑ j, p (i, j) * q (j, i) := by
  simp [traceForm, Matrix.trace, Matrix.mul_apply]

/-- The trace form is symmetric. -/
theorem traceForm_comm (p q : EuclideanSpace ℂ (Fin n × Fin n)) :
    traceForm p q = traceForm q p :=
  Matrix.trace_mul_comm _ _

/-- The trace form is additive in the first argument. -/
theorem traceForm_sub_left (p p' q : EuclideanSpace ℂ (Fin n × Fin n)) :
    traceForm (p - p') q = traceForm p q - traceForm p' q := by
  simp [traceForm, sub_mul]

/-- The trace form vanishes if the first argument does. -/
theorem traceForm_zero_left (q : EuclideanSpace ℂ (Fin n × Fin n)) : traceForm 0 q = 0 := by
  simp [traceForm]

/-- The trace form is linear in the second argument. -/
theorem traceForm_smul_right (a : ℂ) (p q : EuclideanSpace ℂ (Fin n × Fin n)) :
    traceForm p (a • q) = a * traceForm p q := by
  simp [traceForm]

/-- The derivative of the trace form of two functions. -/
theorem hasDerivAt_traceForm {F G : ℂ → EuclideanSpace ℂ (Fin n × Fin n)}
    {F' G' : EuclideanSpace ℂ (Fin n × Fin n)} {z : ℂ} (hF : HasDerivAt F F' z)
    (hG : HasDerivAt G G' z) :
    HasDerivAt (fun w => traceForm (F w) (G w)) (traceForm F' (G z) + traceForm (F z) G') z := by
  have hc : ∀ {P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)} {P'}, HasDerivAt P P' z → ∀ p,
      HasDerivAt (fun w => P w p) (P' p) z := fun hP p =>
    (EuclideanSpace.proj (𝕜 := ℂ) p).hasFDerivAt.comp_hasDerivAt z hP
  simp only [traceForm_eq_sum, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (hc hF (i, j)).mul (hc hG (j, i))

/-- **Cauchy's theorem for the relator polygon.**  The pairing of two equivariant holomorphic
functions is zero. -/
theorem sum_traceForm_eq_zero (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    {ρ : IrreducibleRep g n d} {F G F' G' : ℂ → EuclideanSpace ℂ (Fin n × Fin n)}
    (hF : ∀ z ∈ upperHalfPlaneSet, HasDerivAt F (F' z) z)
    (hG : ∀ z ∈ upperHalfPlaneSet, HasDerivAt G (G' z) z)
    (hF' : DifferentiableOn ℂ F' upperHalfPlaneSet) (hG' : DifferentiableOn ℂ G' upperHalfPlaneSet)
    (hFe : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      F (moebius (ι γ) z) = F (moebius (ι γ) I) + adjointRep ρ γ (F z))
    (hGe : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      G (moebius (ι γ) z) = G (moebius (ι γ) I) + adjointRep ρ γ (G z))
    (hFe' : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      deriv (moebius (ι γ)) z • F' (moebius (ι γ) z) = adjointRep ρ γ (F' z))
    (hGe' : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      deriv (moebius (ι γ)) z • G' (moebius (ι γ) z) = adjointRep ρ γ (G' z)) :
    ∑ l : Fin (surfaceWord g).length,
      (traceForm (F (relatorCorner ι l)) (G (relatorCorner ι (l + 1))) -
        traceForm (G (relatorCorner ι l)) (F (relatorCorner ι (l + 1)))) = 0 := by
  have hdiff : DifferentiableOn ℂ (fun z => traceForm (G z) (F' z) - traceForm (F z) (G' z))
      upperHalfPlaneSet := fun z hz => by
    have hn := isOpen_upperHalfPlaneSet.mem_nhds hz
    exact (((hasDerivAt_traceForm (hG z hz) (hF'.differentiableAt hn).hasDerivAt).sub
      (hasDerivAt_traceForm (hF z hz)
        (hG'.differentiableAt hn).hasDerivAt)).differentiableAt).differentiableWithinAt
  obtain ⟨W, hW⟩ := (convex_halfSpace_im_gt 0).exists_forall_hasDerivWithinAt hdiff
  have hWd : ∀ z ∈ upperHalfPlaneSet, HasDerivAt W (traceForm (G z) (F' z) - traceForm (F z) (G' z))
      z := fun z hz => (hW z hz).hasDerivAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  set E : ℂ → ℂ → ℂ := fun a b =>
    traceForm (F a) (G b) - traceForm (G a) (F b) - (W a - W b) with hE
  refine sum_relatorCorner_eq_zero hι
    (K := fun a b => traceForm (F a) (G b) - traceForm (G a) (F b)) (E := E) (W := W)
    (fun a _ b _ => by simp [hE]) (fun a _ b _ => ?_) fun γ a ha b hb => ?_
  · simp only [hE, traceForm_comm (F b), traceForm_comm (G b)]
    ring
  -- the derivative in the second end
  have hd : ∀ a, ∀ z ∈ upperHalfPlaneSet, HasDerivAt (E a)
      (traceForm (G z - G a) (F' z) - traceForm (F z - F a) (G' z)) z := fun a z hz => by
    refine (((hasDerivAt_traceForm (hasDerivAt_const z (F a)) (hG z hz)).sub
      (hasDerivAt_traceForm (hasDerivAt_const z (G a)) (hF z hz))).sub
        ((hasDerivAt_const z (W a)).sub (hWd z hz))).congr_deriv ?_
    simp only [traceForm_sub_left, traceForm_zero_left]
    ring
  have hmove : ∀ z ∈ upperHalfPlaneSet, HasDerivAt (fun z => E (moebius (ι γ) a) (moebius (ι γ) z) -
      E a z) 0 z := fun z hz => by
    refine (((hd (moebius (ι γ) a) _ (moebius_mem (ι γ) hz)).comp z
      (differentiableAt_moebius (ι γ) hz).hasDerivAt).sub (hd a z hz)).congr_deriv ?_
    have hR : ∀ p q : EuclideanSpace ℂ (Fin n × Fin n),
        traceForm (adjointRep ρ γ p) (adjointRep ρ γ q) = traceForm p q := trace_adjointRep γ
    rw [mul_comm, mul_sub, ← traceForm_smul_right, ← traceForm_smul_right, hFe' γ z hz, hGe' γ z hz,
      hFe γ z hz, hFe γ a ha, hGe γ z hz, hGe γ a ha, add_sub_add_left_eq_sub,
      add_sub_add_left_eq_sub, ← map_sub, ← map_sub, hR, hR, sub_self]
  have hconst := (convex_halfSpace_im_gt 0).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
    (fun u hu => (hmove u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [fderivWithin_of_isOpen isOpen_upperHalfPlaneSet hu, (hmove u hu).hasFDerivAt.fderiv]
      ext; simp) hb ha
  have h0 : ∀ a, E a a = 0 := fun a => by simp [hE, traceForm_comm (F a)]
  simpa [h0, sub_eq_zero] using hconst

variable {ρ : IrreducibleRep g n d}

/-- The holomorphic primitive of a twisted form, from its skew primitive `Φ` and that `Φ₁` of its
rotation: it is `(Φ - √-1 Φ₁) / 2`. -/
def holomorphicPart (Φ Φ₁ : ℂ → EuclideanSpace ℂ (Fin n × Fin n)) (z : ℂ) :
    EuclideanSpace ℂ (Fin n × Fin n) :=
  (2⁻¹ : ℂ) • (Φ z - I • Φ₁ z)

/-- The holomorphic primitive has the form as derivative. -/
theorem hasDerivAt_holomorphicPart {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {Φ Φ₁ : ℂ → EuclideanSpace ℂ (Fin n × Fin n)} (hΦs : ContDiffOn ℝ ∞ Φ upperHalfPlaneSet)
    (hΦs' : ContDiffOn ℝ ∞ Φ₁ upperHalfPlaneSet)
    (hΦd : ∀ w ∈ upperHalfPlaneSet, dz Φ w = toVec (f w) ∧ dzbar Φ w = -toVec (star (f w)))
    (hΦd' : ∀ w ∈ upperHalfPlaneSet, dz Φ₁ w = toVec (negStarDifferential f w) ∧
      dzbar Φ₁ w = -toVec (star (negStarDifferential f w))) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    HasDerivAt (holomorphicPart Φ Φ₁) (toVec (f z)) z := by
  have hd : ∀ {P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)}, ContDiffOn ℝ ∞ P upperHalfPlaneSet →
      HasFDerivAt P (fderiv ℝ P z) z := fun hP => ((hP.differentiableOn (by simp)).differentiableAt
    (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasFDerivAt
  refine (hasFDerivAt_of_restrictScalars ℝ (((hd hΦs).sub ((hd hΦs').const_smul I)).const_smul
    (2⁻¹ : ℂ)) (f' := (ContinuousLinearMap.id ℂ ℂ).smulRight (toVec (f z)))
      (ContinuousLinearMap.ext fun v => ?_)).hasDerivAt.congr_deriv (by simp)
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, _root_.smul_apply, _root_.sub_apply, fderiv_apply_eq_dz,
    (hΦd z hz).1, (hΦd z hz).2, (hΦd' z hz).1, (hΦd' z hz).2, negStarDifferential, star_smul,
    map_smul, RCLike.star_def, conj_I]
  match_scalars <;> apply Complex.ext <;> simp <;> ring

/-- The trace of the product of two skew-Hermitian matrices is real. -/
theorem im_traceForm_eq_zero {p q : EuclideanSpace ℂ (Fin n × Fin n)}
    (hp : star (toVec.symm p) = -toVec.symm p) (hq : star (toVec.symm q) = -toVec.symm q) :
    (traceForm p q).im = 0 := by
  refine conj_eq_iff_im.1 ?_
  rw [traceForm, ← RCLike.star_def, ← trace_conjTranspose, ← star_eq_conjTranspose, star_mul, hp,
    hq, neg_mul_neg, trace_mul_comm]

/-- The pairing along a chord, less that of the rotated forms, is the pairing of the holomorphic
primitives. -/
theorem chordPairing_sub {Φ Φ₁ Ψ Ψ₁ : ℂ → EuclideanSpace ℂ (Fin n × Fin n)}
    (hΦ : ∀ w, star (toVec.symm (Φ w)) = -toVec.symm (Φ w))
    (hΦ₁ : ∀ w, star (toVec.symm (Φ₁ w)) = -toVec.symm (Φ₁ w))
    (hΨ : ∀ w, star (toVec.symm (Ψ w)) = -toVec.symm (Ψ w))
    (hΨ₁ : ∀ w, star (toVec.symm (Ψ₁ w)) = -toVec.symm (Ψ₁ w)) (a z : ℂ) :
    chordPairing Φ Ψ a z - chordPairing Φ₁ Ψ₁ a z =
      4 * (traceForm (holomorphicPart Φ Φ₁ a) (holomorphicPart Ψ Ψ₁ z) -
        traceForm (holomorphicPart Ψ Ψ₁ a) (holomorphicPart Φ Φ₁ z)).re := by
  have key : ∀ {P P₁ Q Q₁ : ℂ → EuclideanSpace ℂ (Fin n × Fin n)},
      (∀ w, star (toVec.symm (P w)) = -toVec.symm (P w)) →
      (∀ w, star (toVec.symm (P₁ w)) = -toVec.symm (P₁ w)) →
      (∀ w, star (toVec.symm (Q w)) = -toVec.symm (Q w)) →
      (∀ w, star (toVec.symm (Q₁ w)) = -toVec.symm (Q₁ w)) →
      4 * (traceForm (holomorphicPart P P₁ a) (holomorphicPart Q Q₁ z)).re =
        (traceForm (P a) (Q z)).re - (traceForm (P₁ a) (Q₁ z)).re := fun hP hP₁ hQ hQ₁ => by
    have h1 := im_traceForm_eq_zero (hP a) (hQ₁ z)
    have h2 := im_traceForm_eq_zero (hP₁ a) (hQ z)
    simp only [traceForm] at h1 h2 ⊢
    simp only [holomorphicPart, map_smul, map_sub, Matrix.smul_mul, Matrix.mul_smul, sub_mul,
      mul_sub, trace_smul, trace_sub, smul_eq_mul, mul_re, mul_im, sub_re, I_re, I_im,
      h1, h2, inv_re, inv_im, re_ofNat, im_ofNat, normSq_ofNat]
    ring
  rw [sub_re, mul_sub, key hΦ hΦ₁ hΨ hΨ₁, key hΨ hΨ₁ hΦ hΦ₁]
  simp only [chordPairing, trace_sub, sub_re, traceForm]
  ring

/-- **The pairing of Atiyah and Bott is invariant under the rotation**: the periods of two twisted
forms pair as those of their images under `-*`. -/
theorem atiyahBottPairing_negStar (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {f f' : ℂ → Matrix (Fin n) (Fin n) ℂ} (hf : IsAdjointDifferential h ρ f)
    (hf' : IsAdjointDifferential h ρ f') {c c₁ c' c₁' : ρ.tangentCocycles}
    (hc : ∀ x, c.1 (FreeGroup.of x) = harmonicPeriod h hh hf (PresentedGroup.of (some x)))
    (hc₁ : ∀ x, c₁.1 (FreeGroup.of x) =
      harmonicPeriod h hh hf.negStar (PresentedGroup.of (some x)))
    (hc' : ∀ x, c'.1 (FreeGroup.of x) = harmonicPeriod h hh hf' (PresentedGroup.of (some x)))
    (hc₁' : ∀ x, c₁'.1 (FreeGroup.of x) =
      harmonicPeriod h hh hf'.negStar (PresentedGroup.of (some x))) :
    atiyahBottPairing c₁ c₁' = atiyahBottPairing c c' := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨ι, hι, -⟩ := exists_surfaceHom hg hh
  obtain ⟨Φ, hΦs, hΦ0, hΦk, hΦd, hΦe⟩ := exists_skewPrimitive hh hf
  obtain ⟨Φ₁, hΦs₁, hΦ0₁, hΦk₁, hΦd₁, hΦe₁⟩ := exists_skewPrimitive hh hf.negStar
  obtain ⟨Ψ, hΨs, hΨ0, hΨk, hΨd, hΨe⟩ := exists_skewPrimitive hh hf'
  obtain ⟨Ψ₁, hΨs₁, hΨ0₁, hΨk₁, hΨd₁, hΨe₁⟩ := exists_skewPrimitive hh hf'.negStar
  have haff : ∀ {P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)} {k : ℂ → Matrix (Fin n) (Fin n) ℂ}
      (hk : IsAdjointDifferential h ρ k), P I = 0 →
      (∀ x, ∀ w ∈ upperHalfPlaneSet, P (moebius (markedGenerator h x) w) =
        toVec (harmonicPeriod h hh hk (PresentedGroup.of (some x))) +
          adjointRep ρ (PresentedGroup.of x) (P w)) →
      ∀ γ, ∀ z ∈ upperHalfPlaneSet,
        P (moebius (ι γ) z) = P (moebius (ι γ) I) + adjointRep ρ γ (P z) := fun hk h0 he =>
    affine_of_generators (ι := ι) (ρ := ρ) h0 fun x z hz => by rw [hι]; exact he x z hz
  have hcoc : ∀ {P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)} {k : ℂ → Matrix (Fin n) (Fin n) ℂ}
      (hk : IsAdjointDifferential h ρ k), P I = 0 →
      (∀ x, ∀ w ∈ upperHalfPlaneSet, P (moebius (markedGenerator h x) w) =
        toVec (harmonicPeriod h hh hk (PresentedGroup.of (some x))) +
          adjointRep ρ (PresentedGroup.of x) (P w)) → ∀ b : ρ.tangentCocycles,
      (∀ x, b.1 (FreeGroup.of x) = harmonicPeriod h hh hk (PresentedGroup.of (some x))) →
      ∀ j, toVec (b.1 (FreeGroup.mk ((surfaceWord g).take j))) = P (relatorCorner ι j) :=
    fun hk h0 he b hb j => cocycle_eq_primitive h0 (haff hk h0 he) b (fun x => by
      rw [hb, hι, he x I hI, h0, map_zero, add_zero]) _
  have hpair : ∀ {P Q : ℂ → EuclideanSpace ℂ (Fin n × Fin n)} {b b' : ρ.tangentCocycles},
      (∀ j, toVec (b.1 (FreeGroup.mk ((surfaceWord g).take j))) = P (relatorCorner ι j)) →
      (∀ j, toVec (b'.1 (FreeGroup.mk ((surfaceWord g).take j))) = Q (relatorCorner ι j)) →
      atiyahBottPairing b b' = 1 / (16 * π ^ 2) *
        ∑ l : Fin (surfaceWord g).length,
          chordPairing P Q (relatorCorner ι l) (relatorCorner ι (l + 1)) := fun hb hb' => by
    simp only [atiyahBottPairing, Finset.sum_range, re_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [chordPairing, ← hb, ← hb', LinearEquiv.symm_apply_apply]
  rw [hpair (hcoc hf.negStar hΦ0₁ hΦe₁ c₁ hc₁) (hcoc hf'.negStar hΨ0₁ hΨe₁ c₁' hc₁'),
    hpair (hcoc hf hΦ0 hΦe c hc) (hcoc hf' hΨ0 hΨe c' hc'), eq_comm, ← sub_eq_zero, ← mul_sub,
    ← Finset.sum_sub_distrib]
  simp only [chordPairing_sub hΦk hΦk₁ hΨk hΨk₁, ← Finset.mul_sum, ← re_sum]
  have hhol : ∀ {k : ℂ → Matrix (Fin n) (Fin n) ℂ}, IsAdjointDifferential h ρ k →
      DifferentiableOn ℂ (fun z => toVec (k z)) upperHalfPlaneSet := fun hk =>
    differentiableOn_euclidean.2 fun p => hk.1 p.1 p.2
  have hpart : ∀ {P P₁ : ℂ → EuclideanSpace ℂ (Fin n × Fin n)},
      (∀ γ, ∀ z ∈ upperHalfPlaneSet,
        P (moebius (ι γ) z) = P (moebius (ι γ) I) + adjointRep ρ γ (P z)) →
      (∀ γ, ∀ z ∈ upperHalfPlaneSet,
        P₁ (moebius (ι γ) z) = P₁ (moebius (ι γ) I) + adjointRep ρ γ (P₁ z)) →
      ∀ γ, ∀ z ∈ upperHalfPlaneSet, holomorphicPart P P₁ (moebius (ι γ) z) =
        holomorphicPart P P₁ (moebius (ι γ) I) + adjointRep ρ γ (holomorphicPart P P₁ z) :=
    fun hP hP₁ γ z hz => by
      simp only [holomorphicPart, hP γ z hz, hP₁ γ z hz, map_smul, map_sub]
      module
  rw [sum_traceForm_eq_zero hι (fun z hz => hasDerivAt_holomorphicPart hΦs hΦs₁ hΦd hΦd₁ hz)
    (fun z hz => hasDerivAt_holomorphicPart hΨs hΨs₁ hΨd hΨd₁ hz) (hhol hf) (hhol hf')
    (hpart (haff hf hΦ0 hΦe) (haff hf.negStar hΦ0₁ hΦe₁))
    (hpart (haff hf' hΨ0 hΨe) (haff hf'.negStar hΨ0₁ hΨe₁))
    (toVec_smul_moebius hι hf) (toVec_smul_moebius hι hf')]
  simp

end FurtherTheory.Faithful
