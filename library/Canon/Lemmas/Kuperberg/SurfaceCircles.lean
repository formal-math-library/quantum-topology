/-
The homology relations between the circles of a Heegaard diagram.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.SystemLagrangian
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.Kuperberg.KernelSign
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.HeegaardCode

/-!
# Homology relations between the circles of a Heegaard diagram

The circles of the two handlebodies of a Heegaard diagram span two Lagrangian subspaces of the first
homology of the Heegaard surface. So a combination of the lower circles is homologous to a
combination of the upper circles exactly when it has no intersection with them: the homologous pairs
match the kernels of the intersection matrix.

## Main definitions

* `Kuperberg.classSum ha u`: the homology class of a combination of circles.
* `Kuperberg.homologousPairs ha hb`: the pairs of homologous combinations of two families.

## Main results

* `Kuperberg.matchesKernels_homologousPairs`: the homologous pairs match the kernels of the
  intersection matrix.
* `Kuperberg.eq_mul_of_classSum`: the intersection matrix after a change of the circles.
* `Kuperberg.exists_isAttachingFamily_pair`: the circles of a Heegaard diagram of smooth circles.
-/

open scoped Manifold ContDiff Real Matrix
open Set Function Topology Bruschlinsky HeegaardFloer FloerAnalysis FloerTheory.AbsoluteGrading

noncomputable section

namespace Kuperberg

section Classes

variable {g : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {a b a' b' : Fin g → Circle → S} {x y x' y' : S}

/-- The homology class of the combination with coefficients `u` of a family of circles. -/
def classSum (ha : IsAttachingFamily a x) : (Fin g → ℝ) →ₗ[ℝ] H1 S →ₗ[ℤ] ℝ :=
  Fintype.linearCombination ℝ fun j => circleClass ℝ (circleMap (ha.1 j))

/-- The pairs of coefficients for which the combinations of two families of circles are
homologous. -/
def homologousPairs (ha : IsAttachingFamily a x) (hb : IsAttachingFamily b y) :
    Submodule ℝ ((Fin g → ℝ) × (Fin g → ℝ)) :=
  LinearMap.eqLocus (classSum ha ∘ₗ LinearMap.fst ℝ _ _) (classSum hb ∘ₗ LinearMap.snd ℝ _ _)

/-- Two combinations of circles have the same class when all functions on the surface with values in
the circle have the same total degrees along them. -/
theorem classSum_eq_classSum_iff (ha : IsAttachingFamily a x) (hb : IsAttachingFamily b y)
    {u v : Fin g → ℝ} : classSum ha u = classSum hb v ↔ ∀ f : C(S, Circle),
      ∑ j, u j * Circle.degree (f.comp (circleMap (ha.1 j))) =
        ∑ j, v j * Circle.degree (f.comp (circleMap (hb.1 j))) := by
  have h1 : ∀ {c : Fin g → Circle → S} {z : S} (hc : IsAttachingFamily c z) (w : Fin g → ℝ)
      (f : C(S, Circle)), classSum hc w (cls f) =
        ∑ j, w j * Circle.degree (f.comp (circleMap (hc.1 j))) := fun hc w f => by
    simp only [classSum, Fintype.linearCombination_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      circleClass_apply, smul_eq_mul]
    rfl
  refine ⟨fun h f => (h1 ha u f).symm.trans ((LinearMap.congr_fun h _).trans (h1 hb v f)),
    fun h => LinearMap.ext fun q => ?_⟩
  obtain ⟨f, rfl⟩ := cls_surjective q
  exact (h1 ha u f).trans ((h f).trans (h1 hb v f).symm)

/-- The class of a combination of combinations of circles. -/
theorem classSum_vecMul (ha : IsAttachingFamily a x) (ha' : IsAttachingFamily a' x')
    {P : Matrix (Fin g) (Fin g) ℝ} (hP : ∀ i, classSum ha' (Pi.single i 1) = classSum ha (P i))
    (u : Fin g → ℝ) : classSum ha (u ᵥ* P) = classSum ha' u := by
  refine LinearMap.congr_fun (f := classSum ha ∘ₗ P.vecMulLinear) (LinearMap.pi_ext' fun i =>
    LinearMap.ext_ring ?_) u
  simpa [Matrix.row] using (hP i).symm

variable [CompactSpace S]

/-- A family of attaching circles is independent. -/
theorem classSum_injective (ha : IsAttachingFamily a x) : Injective (classSum ha) :=
  (linearIndependent_circleClass ℝ ha).fintypeLinearCombination_injective

/-- The coefficients of a change of attaching circles are a regular matrix. -/
theorem det_ne_zero_of_classSum (ha : IsAttachingFamily a x) (ha' : IsAttachingFamily a' x')
    {P : Matrix (Fin g) (Fin g) ℝ} (hP : ∀ i, classSum ha' (Pi.single i 1) = classSum ha (P i)) :
    P.det ≠ 0 := fun h => by
  obtain ⟨u, hu, hu0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  refine hu (classSum_injective ha' ?_)
  rw [← classSum_vecMul ha ha' hP, hu0, map_zero, map_zero]

/-- The intersection form in the coordinates of two families of circles. -/
theorem intersectionForm_classSum {Q : LinearMap.BilinForm ℝ (H1 S →ₗ[ℤ] ℝ)}
    (hQ : IsIntersectionForm ℝ Q) (ha : IsAttachingFamily a x) (hb : IsAttachingFamily b y)
    (hab : IsTransversePair a b) {A : Matrix (Fin g) (Fin g) ℝ}
    (hA : ∀ i j, A i j = algebraicIntersection (a i) (b j)) (u v : Fin g → ℝ) :
    Q (classSum ha u) (classSum hb v) = u ⬝ᵥ A *ᵥ v := by
  simp only [classSum, Fintype.linearCombination_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum, ← hA,
    fun i j => hQ.apply_eq_algebraicIntersection (ha.1 i) (hb.1 j) (hab i j)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **The homologous pairs match the kernels of the intersection matrix.** -/
theorem matchesKernels_homologousPairs (hS : Surface.IsOfType S g 0 0) (ha : IsAttachingFamily a x)
    (hb : IsAttachingFamily b y) (hab : IsTransversePair a b) {A : Matrix (Fin g) (Fin g) ℝ}
    (hA : ∀ i j, A i j = algebraicIntersection (a i) (b j)) :
    MatchesKernels A (homologousPairs ha hb) := by
  obtain ⟨Q, hQ, halt, hn, hfd, hdim⟩ := exists_intersectionForm_of_system ℝ hS ha
  have hspan : ∀ {c : Fin g → Circle → S} {z : S} (hc : IsAttachingFamily c z) (r : Fin g → ℝ),
      classSum hc r ∈ systemSpan ℝ hc := fun hc r =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨r, rfl⟩
  have hQA := intersectionForm_classSum hQ ha hb hab hA
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun u hu => ?_⟩
  · refine dotProduct_eq_zero _ fun v => ?_
    rw [← Matrix.dotProduct_mulVec, ← hQA, show classSum ha p.1 = classSum hb p.2 from hp]
    exact hQ.systemSpan_isotropic hb _ (hspan hb _) _ (hspan hb _)
  · refine dotProduct_eq_zero _ fun u => ?_
    rw [dotProduct_comm, ← hQA, ← show classSum ha p.1 = classSum hb p.2 from hp]
    exact hQ.systemSpan_isotropic ha _ (hspan ha _) _ (hspan ha _)
  · rw [← (classSum_injective ha).eq_iff, show classSum ha p.1 = classSum hb p.2 from hp, map_zero,
      ← map_zero (classSum hb), (classSum_injective hb).eq_iff]
  · have h1 : classSum ha u ∈ systemSpan ℝ hb := by
      rw [← hQ.orthogonal_systemSpan hn hdim hb, LinearMap.BilinForm.mem_orthogonal_iff]
      intro φ hφ
      obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hφ
      refine halt.isRefl _ _ ((hQA u r).trans ?_)
      rw [Matrix.dotProduct_mulVec, hu, zero_dotProduct]
    obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h1
    exact ⟨v, hv.symm⟩

/-- **The intersection matrix after a change of the circles.** -/
theorem eq_mul_of_classSum (hS : Surface.IsOfType S g 0 0) (ha : IsAttachingFamily a x)
    (hb : IsAttachingFamily b y) (hab : IsTransversePair a b) {A : Matrix (Fin g) (Fin g) ℝ}
    (hA : ∀ i j, A i j = algebraicIntersection (a i) (b j)) (ha' : IsAttachingFamily a' x')
    (hb' : IsAttachingFamily b' y') (hab' : IsTransversePair a' b') {A' : Matrix (Fin g) (Fin g) ℝ}
    (hA' : ∀ i j, A' i j = algebraicIntersection (a' i) (b' j)) {P Q : Matrix (Fin g) (Fin g) ℝ}
    (hP : ∀ i, classSum ha' (Pi.single i 1) = classSum ha (P i))
    (hQ : ∀ j, classSum hb' (Pi.single j 1) = classSum hb (Q j)) : A' = P * A * Qᵀ := by
  obtain ⟨q, hq, -⟩ := exists_intersectionForm_of_system ℝ hS ha
  have h1 : ∀ u v, u ⬝ᵥ A' *ᵥ v = u ⬝ᵥ (P * A * Qᵀ) *ᵥ v := fun u v => by
    rw [← intersectionForm_classSum hq ha' hb' hab' hA', ← classSum_vecMul ha ha' hP,
      ← classSum_vecMul hb hb' hQ, intersectionForm_classSum hq ha hb hab hA,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec u P]
  ext i j
  simpa using h1 (Pi.single i 1) (Pi.single j 1)

end Classes

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {o : Manifold.Orientation 𝓘(ℝ, E) M} {g c : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
  {lower upper : Fin g → List (Fin c)} {ε : Fin c → ℤˣ} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}

omit [T2Space M] in
/-- A smooth circle of the manifold on an embedded Riemann surface is a smooth circle of this. -/
theorem exists_isSmoothEmbedding (hι : IsEmbedding ι) (hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ ι)
    (hd : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ι x)) {α : Circle → M}
    (hα : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ α) (hr : range α ⊆ range ι) :
    ∃ a : Circle → S, ι ∘ a = α ∧ Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a := by
  have := SmoothEmbedding.isManifold_real S
  choose a ha using fun u => hr (mem_range_self u)
  obtain rfl : ι ∘ a = α := funext ha
  have hc : Continuous a := hι.continuous_iff.2 hα.isEmbedding.continuous
  have hsm : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ a := (ContMDiff.iff_comp_isImmersion
    (Manifold.isImmersion_of_injective_mfderiv (by simp) hs hd)).2 ⟨hc, hα.contMDiff⟩
  refine ⟨a, rfl, Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hsm
    hα.isEmbedding.injective.of_comp fun u => ?_⟩
  have h := hα.isImmersion.injective_mfderiv (by simp) u
  rw [mfderiv_comp u ((hs _).mdifferentiableAt (by simp)) ((hsm u).mdifferentiableAt (by simp))]
    at h
  exact Injective.of_comp h

omit [FiniteDimensional ℝ E] in
/-- The circles of a code are transverse on the Heegaard surface, and their intersection numbers are
the sums of the signs of the crossings. -/
theorem sum_sign_eq_algebraicIntersection {a b : Fin g → Circle → S}
    (h : Manifold3.IsHeegaardCode o H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) lower upper ε)
    (hι : IsSurfaceComplexStructure o g H₁ H₂ ι)
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i)) :
    IsTransversePair a b ∧
      ∀ i j, ∑ x with x ∈ lower i ∧ x ∈ upper j, (ε x : ℤ) = algebraicIntersection (a i) (b j) := by
  obtain ⟨hd, i', j', s, t, hst, hcr, hinj, hall, hlow, hupp⟩ := h
  have hv : ∀ {c : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      ∀ u, velocity c u ≠ 0 := fun {c} hc => (Diag.isCurveFamily_of_isSmoothEmbedding
    (c := fun _ : Fin 1 => c) (fun _ => hc) (Subsingleton.pairwise)).velocity_ne_zero 0
  have hsign : ∀ x, crossingSign (a (i' x)) (b (j' x)) (Circle.exp (s x)) (Circle.exp (t x)) =
      ε x := fun x => by
    have h := hι.frame (a (i' x)) (b (j' x)) _ _ (ε x) (hv (ha _) (Circle.exp (s x)))
      (hv (hb _) (Circle.exp (t x))) (hcr x)
    rw [crossingSign]
    rcases Int.units_eq_one_or (ε x) with e | e
    · rw [e] at h ⊢
      rw [sign_pos (by simpa using h)]
      rfl
    · rw [e] at h ⊢
      rw [sign_neg (by simpa using h)]
      rfl
  have hmeet : ∀ i j u v, a i u = b j v →
      ∃ x, i' x = i ∧ j' x = j ∧ Circle.exp (s x) = u ∧ Circle.exp (t x) = v := by
    have key : ∀ {γ : Fin g → Circle → M}, (∀ i, IsEmbedding (γ i)) →
        (Pairwise fun i i' => Disjoint (range (γ i)) (range (γ i'))) → ∀ {i k u w}, γ k w = γ i u →
          k = i ∧ w = u := fun {γ} hγ hγd {i k u w} e => by
      obtain rfl : k = i := by
        by_contra hki
        exact disjoint_left.1 (hγd hki) (mem_range_self w) (e ▸ mem_range_self u)
      exact ⟨rfl, (hγ k).injective e⟩
    intro i j u v huv
    obtain ⟨x, hx⟩ := hall i j u v (congrArg ι huv)
    obtain ⟨h1, h2⟩ := key hd.lower_isEmbedding hd.lower_disjoint hx
    obtain ⟨h3, h4⟩ := key hd.upper_isEmbedding hd.upper_disjoint
      ((hcr x).eq.symm.trans (hx.trans (congrArg ι huv)))
    exact ⟨x, h1, h3, h2, h4⟩
  refine ⟨fun i j u v huv => ?_, fun i j => ?_⟩
  · obtain ⟨x, rfl, rfl, rfl, rfl⟩ := hmeet i j u v huv
    rw [hsign]
    exact (ε x).ne_zero
  · have hbij : BijOn (fun x => (Circle.exp (s x), Circle.exp (t x)))
        (({x | x ∈ lower i ∧ x ∈ upper j} : Finset (Fin c)) : Set (Fin c))
        {p : Circle × Circle | a i p.1 = b j p.2} := by
      have hmem : ∀ x, x ∈ (({x | x ∈ lower i ∧ x ∈ upper j} : Finset (Fin c)) : Set (Fin c)) ↔
          i' x = i ∧ j' x = j := fun x => by simp [hlow, hupp]
      refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun p hp => ?_⟩
      · obtain ⟨rfl, rfl⟩ := (hmem x).1 hx
        exact hι.isEmbedding.injective (hcr x).eq
      · refine hinj x y ?_
        rw [((hmem x).1 hx).1, ((hmem y).1 hy).1, show Circle.exp (s x) = Circle.exp (s y) from
          congrArg Prod.fst hxy]
      · obtain ⟨x, h1, h2, h3, h4⟩ := hmeet i j p.1 p.2 hp
        exact ⟨x, (hmem x).2 ⟨h1, h2⟩, Prod.ext h3 h4⟩
    rw [algebraicIntersection, ← finsum_mem_eq_of_bijOn _ hbij fun x hx => rfl,
      finsum_mem_coe_finset]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hx
    obtain rfl := ((hlow i).2 x).1 h1
    obtain rfl := ((hupp j).2 x).1 h2
    rw [hsign]

/-- The smooth circles of one handlebody of a diagram are attaching circles of the surface. -/
theorem exists_isAttachingFamily (hι : IsSurfaceComplexStructure o g H₁ H₂ ι)
    {γ : Fin g → Circle → M} (hγ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (γ i))
    (hs : ∀ i, range (γ i) ⊆ H₁ ∩ H₂)
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hcon : IsConnected ((H₁ ∩ H₂) \ ⋃ i, range (γ i))) :
    ∃ (c : Fin g → Circle → S) (z : S), IsAttachingFamily c z ∧ (fun i => ι ∘ c i) = γ := by
  choose c hc hsm using fun i => exists_isSmoothEmbedding hι.isEmbedding hι.contMDiff
    hι.injective_mfderiv (hγ i) (hι.range_eq ▸ hs i)
  obtain rfl : (fun i => ι ∘ c i) = γ := funext hc
  simp only [range_comp, ← image_iUnion, ← hι.range_eq] at hcon
  rw [← image_univ, ← image_sdiff hι.isEmbedding.injective, ← compl_eq_univ_sdiff] at hcon
  obtain ⟨z, hz⟩ := hcon.nonempty.of_image
  refine ⟨c, z, ⟨hsm, fun i j hij => ?_, hι.isEmbedding.isInducing.isPreconnected_image.1
    hcon.isPreconnected, hz⟩, rfl⟩
  have h := hd hij
  simp only [range_comp] at h
  exact (disjoint_image_iff hι.isEmbedding.injective).1 h

/-- The circles of a smooth diagram on the surface, with their intersection numbers. -/
theorem exists_isAttachingFamily_pair (h : Manifold3.IsHeegaardCode o H₁ H₂ α β lower upper ε)
    (hι : IsSurfaceComplexStructure o g H₁ H₂ ι)
    (hα : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (α i))
    (hβ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (β i)) :
    ∃ (a b : Fin g → Circle → S) (z z' : S), IsAttachingFamily a z ∧ IsAttachingFamily b z' ∧
      (fun i => ι ∘ a i) = α ∧ (fun i => ι ∘ b i) = β ∧ IsTransversePair a b ∧
      ∀ i j, ∑ x with x ∈ lower i ∧ x ∈ upper j, (ε x : ℤ) = algebraicIntersection (a i) (b j) := by
  obtain ⟨a, z, ha, rfl⟩ := exists_isAttachingFamily hι hα h.1.lower_subset h.1.lower_disjoint
    h.1.lower_connected
  obtain ⟨b, z', hb, rfl⟩ := exists_isAttachingFamily hι hβ h.1.upper_subset h.1.upper_disjoint
    h.1.upper_connected
  exact ⟨a, b, z, z', ha, hb, rfl, rfl, sum_sign_eq_algebraicIntersection h hι ha.1 hb.1⟩

omit [FiniteDimensional ℝ E] in
/-- The Riemann surface has the genus of the splitting. -/
theorem isOfType_of_isSurfaceComplexStructure (hι : IsSurfaceComplexStructure o g H₁ H₂ ι) :
    Surface.IsOfType S g 0 0 :=
  hι.isHeegaardSplitting.isOfType_inter.of_homeomorph
    (hι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hι.range_eq)).symm

end Smooth

end Kuperberg
