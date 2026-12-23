/-
The sign of two families of closed curves on a Heegaard surface: codes and changes of the classes.
-/
import Canon.Lemmas.Hennings.SignOrder.SmoothCode
import Canon.Lemmas.Kuperberg.SurfaceCircles
import Canon.Lemmas.Manifold3.CodeUnique

/-!
# The sign of two families of curves on a Heegaard surface

Two families of closed curves on a Heegaard surface have a sign when they have the homology classes
of the circles of a smooth diagram. It can be computed from the code of any such diagram. When the
classes are replaced by combinations of them, it is multiplied by the sign of the determinants of
the coefficients.

## Main results

* `AdditionalLemmas.SignOrder.HasSmoothCode.isPositivePair_iff`: it is the sign of every code.
* `AdditionalLemmas.SignOrder.isPositivePair_iff_of_areHomologous`: the sign after a change of the
  classes.
* `AdditionalLemmas.SignOrder.isSignOrdered_iff_isPositivePair`: for the circles of a diagram it is the
  canonical sign-ordering.
-/

open Kuperberg Set HeegaardFloer Manifold3
open FloerAnalysis hiding intersectionMatrix
open scoped Manifold ContDiff Real Matrix

namespace AdditionalLemmas.SignOrder

section Classes

variable {M : Type*} [TopologicalSpace M] {g : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] {ι : S → M}

/-- Combinations of circles on a Riemann surface in `M` are homologous when their classes are
equal. -/
theorem areHomologous_iff_classSum (hι : Topology.IsEmbedding ι) {a b : Fin g → Circle → S}
    {x y : S} (ha : IsAttachingFamily a x) (hb : IsAttachingFamily b y) {u v : Fin g → ℝ} :
    AreHomologous (range ι) (fun i => ι ∘ a i) (fun i => ι ∘ b i) u v ↔
      classSum ha u = classSum hb v := by
  have hw : ∀ {c : Fin g → Circle → S} {y : S} (hc : IsAttachingFamily c y) i {f : M → Circle}
      {w : C(S, Circle)}, (∀ x, f (ι x) = w x) → ∀ {n}, HasWinding f (ι ∘ c i) n ↔
        n = Circle.degree (w.comp (FloerTheory.AbsoluteGrading.circleMap (hc.1 i))) :=
    fun {c y} hc i {f w} hf n => by
    rw [hasWinding_iff_exists]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact congrArg _ (ContinuousMap.ext fun z => (hu z).trans (hf _))
    · rintro rfl
      exact ⟨_, fun z => (hf _).symm, rfl⟩
  rw [classSum_eq_classSum_iff]
  constructor
  · intro h w
    have hf : ∀ x, Function.extend ι w (fun _ => 1) (ι x) = w x := hι.injective.extend_apply _ _
    refine h (Function.extend ι w fun _ => 1) _ _ ?_ (fun j => (hw ha j hf).2 rfl)
      fun j => (hw hb j hf).2 rfl
    rw [← image_univ, hι.isInducing.continuousOn_image_iff, continuousOn_univ]
    exact w.continuous.congr fun x => (hf x).symm
  · intro h f a' b' hf ha' hb'
    have hc : Continuous (f ∘ ι) := hf.comp_continuous hι.continuous fun x => mem_range_self x
    simpa only [← (hw ha _ (w := ⟨f ∘ ι, hc⟩) fun _ => rfl).1 (ha' _),
      ← (hw hb _ (w := ⟨f ∘ ι, hc⟩) fun _ => rfl).1 (hb' _)] using h ⟨f ∘ ι, hc⟩

end Classes

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {o : Manifold.Orientation 𝓘(ℝ, E) M} {g c c' : ℕ} {H₁ H₂ : Set M}
  {α β α' β' : Fin g → Circle → M} {lower upper : Fin g → List (Fin c)} {ε : Fin c → ℤˣ}
  {lower' upper' : Fin g → List (Fin c')} {ε' : Fin c' → ℤˣ}

/-- The smooth circles of a code on the Riemann surface, with their intersection matrix. -/
private theorem exists_isAttachingFamily_code {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {ι : S → M} (hι : IsSurfaceComplexStructure o g H₁ H₂ ι)
    (h : HasSmoothCode o H₁ H₂ α β lower upper ε) : ∃ (a b : Fin g → Circle → S) (x y : S),
      IsAttachingFamily a x ∧ IsAttachingFamily b y ∧ (∀ i, TurnAlike (range ι) (α i) (ι ∘ a i)) ∧
      (∀ j, TurnAlike (range ι) (β j) (ι ∘ b j)) ∧ IsTransversePair a b ∧
      ∀ i j, intersectionMatrix lower upper ε i j =
        algebraicIntersection (a i) (b j) := by
  obtain ⟨-, a, b, ha₀, hb₀, hαa, hβb, hc⟩ := h
  obtain ⟨a, b, x, y, ha, hb, rfl, rfl, hab, hA⟩ := exists_isAttachingFamily_pair hc hι ha₀ hb₀
  rw [← hι.range_eq] at hαa hβb
  refine ⟨a, b, x, y, ha, hb, hαa, hβb, hab, fun i j => ?_⟩
  rw [intersectionMatrix, Matrix.of_apply, ← hA, Int.cast_sum]

/-- **The homology relations match the kernels of the intersection matrix.** -/
theorem HasSmoothCode.exists_matchesKernels (h : HasSmoothCode o H₁ H₂ α β lower upper ε) :
    ∃ N : Submodule ℝ ((Fin g → ℝ) × (Fin g → ℝ)),
      MatchesKernels (intersectionMatrix lower upper ε) N ∧ relations (H₁ ∩ H₂) α β = N := by
  obtain ⟨S, _, _, _, ι, hι⟩ := h.exists_surface
  have hS := isOfType_of_isSurfaceComplexStructure hι
  have := hS.compactSpace
  obtain ⟨a, b, x, y, ha, hb, hαa, hβb, hab, hA⟩ := exists_isAttachingFamily_code hι h
  refine ⟨homologousPairs ha hb, matchesKernels_homologousPairs hS ha hb hab hA, ?_⟩
  rw [← hι.range_eq, relations_congr hαa hβb]
  exact Set.ext fun p => areHomologous_iff_classSum hι.isEmbedding ha hb

/-- **The intersection matrix after a change of the classes**, whose coefficients are regular
matrices. -/
theorem HasSmoothCode.eq_mul (h : HasSmoothCode o H₁ H₂ α β lower upper ε)
    (h' : HasSmoothCode o H₁ H₂ α' β' lower' upper' ε') {P Q : Matrix (Fin g) (Fin g) ℝ}
    (hP : ∀ i, AreHomologous (H₁ ∩ H₂) α' α (Pi.single i 1) (P i))
    (hQ : ∀ j, AreHomologous (H₁ ∩ H₂) β' β (Pi.single j 1) (Q j)) :
    P.det ≠ 0 ∧ Q.det ≠ 0 ∧
      intersectionMatrix lower' upper' ε' = P * intersectionMatrix lower upper ε * Qᵀ ∧
      ∀ p, p ∈ relations (H₁ ∩ H₂) α' β' ↔ (p.1 ᵥ* P, p.2 ᵥ* Q) ∈ relations (H₁ ∩ H₂) α β := by
  obtain ⟨S, _, _, _, ι, hι⟩ := h.exists_surface
  have hS := isOfType_of_isSurfaceComplexStructure hι
  have := hS.compactSpace
  obtain ⟨a, b, x, y, ha, hb, hαa, hβb, hab, hA⟩ := exists_isAttachingFamily_code hι h
  obtain ⟨a', b', x', y', ha', hb', hαa', hβb', hab', hA'⟩ := exists_isAttachingFamily_code hι h'
  simp only [← hι.range_eq, TurnAlike.areHomologous_iff hαa' hαa,
    TurnAlike.areHomologous_iff hβb' hβb, areHomologous_iff_classSum hι.isEmbedding ha' ha,
    areHomologous_iff_classSum hι.isEmbedding hb' hb] at hP hQ
  refine ⟨det_ne_zero_of_classSum ha ha' hP, det_ne_zero_of_classSum hb hb' hQ,
    eq_mul_of_classSum hS ha hb hab hA ha' hb' hab' hA' hP hQ, fun p => ?_⟩
  rw [← hι.range_eq, relations_congr hαa hβb, relations_congr hαa' hβb']
  refine (areHomologous_iff_classSum hι.isEmbedding ha' hb').trans ?_
  rw [← classSum_vecMul ha ha' hP, ← classSum_vecMul hb hb' hQ]
  exact (areHomologous_iff_classSum hι.isEmbedding ha hb).symm

/-- The curves of a family express themselves. -/
theorem areHomologous_self {M : Type*} [TopologicalSpace M] {R : Set M} (γ : Fin g → Circle → M)
    (i : Fin g) : AreHomologous R γ γ (Pi.single i 1) ((1 : Matrix (Fin g) (Fin g) ℝ) i) :=
  fun f a b _ ha hb => by
    simp [Matrix.one_apply, Pi.single_apply, eq_of_hasWinding (ha i) (hb i)]

/-- **The sign is that of every code.** -/
theorem HasSmoothCode.isPositivePair_iff (h : HasSmoothCode o H₁ H₂ α β lower upper ε) :
    IsPositivePair o H₁ H₂ α β ↔
      HasKernelSign (intersectionMatrix lower upper ε) (relations (H₁ ∩ H₂) α β) 1 := by
  refine ⟨fun ⟨c', lower', upper', ε', h', hs⟩ => ?_, fun hs => ⟨c, lower, upper, ε, h, hs⟩⟩
  obtain ⟨-, -, hA, -⟩ := h.eq_mul h' (areHomologous_self α) (areHomologous_self β)
  rwa [hA, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hs

/-- **The sign after a change of the classes.** If the curves of another pair of families are
homologous to combinations of the old ones, the signs agree exactly when the determinants of the
coefficients do. -/
theorem isPositivePair_iff_of_areHomologous (h : HasSmoothCode o H₁ H₂ α β lower upper ε)
    (h' : HasSmoothCode o H₁ H₂ α' β' lower' upper' ε') {P Q : Matrix (Fin g) (Fin g) ℝ}
    (hP : ∀ i, AreHomologous (H₁ ∩ H₂) α' α (Pi.single i 1) (P i))
    (hQ : ∀ j, AreHomologous (H₁ ∩ H₂) β' β (Pi.single j 1) (Q j)) :
    IsPositivePair o H₁ H₂ α' β' ↔ (IsPositivePair o H₁ H₂ α β ↔ 0 < P.det * Q.det) := by
  obtain ⟨hPd, hQd, hA, hN'⟩ := h.eq_mul h' hP hQ
  obtain ⟨N, hN, e⟩ := h.exists_matchesKernels
  rw [h'.isPositivePair_iff, hA, hasKernelSign_changeBases_iff hPd hQd hN', e,
    hN.hasKernelSign_mul_iff one_ne_zero (mul_ne_zero hPd hQd), h.isPositivePair_iff, e]

omit [FiniteDimensional ℝ E] in
/-- The intersection numbers of the circles of a diagram do not depend on the names of the
crossings. -/
theorem intersectionMatrix_eq_of_isHeegaardCode (h : IsHeegaardCode o H₁ H₂ α β lower upper ε)
    (h' : IsHeegaardCode o H₁ H₂ α β lower' upper' ε') :
    intersectionMatrix lower' upper' ε' = intersectionMatrix lower upper ε := by
  obtain ⟨e, hl, hu, hε⟩ := h.exists_equiv h'
  ext i j
  rw [intersectionMatrix, intersectionMatrix, Matrix.of_apply, Matrix.of_apply]
  refine (Finset.sum_equiv e (fun x => ?_) fun x _ => ?_).symm
  · simp [hl, hu]
  · rw [hε]

/-- **The sign-ordering of the circles of a diagram**, which need not be smooth, is the sign of
their classes. -/
theorem isSignOrdered_iff_isPositivePair (h : IsHeegaardCode o H₁ H₂ α β lower upper ε)
    (hs : HasSmoothCode o H₁ H₂ α β lower upper ε) :
    IsSignOrdered o H₁ H₂ α β ↔ IsPositivePair o H₁ H₂ α β := by
  rw [hs.isPositivePair_iff]
  constructor
  · rintro ⟨c', lower', upper', ε', K, U, V, h', hUV, hK, hd⟩
    rw [intersectionMatrix_eq_of_isHeegaardCode h h'] at hd
    exact ⟨K, U, V, by rwa [one_mul], hK, hd⟩
  · rintro ⟨K, U, V, hUV, hK, hd⟩
    exact ⟨c, lower, upper, ε, K, U, V, h, by rwa [one_mul] at hUV, hK, hd⟩

end Smooth

end AdditionalLemmas.SignOrder
