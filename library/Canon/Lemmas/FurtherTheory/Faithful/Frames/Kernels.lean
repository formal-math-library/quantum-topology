/-
Smooth frames of the kernels of a smooth family of elliptic operators.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Frames.ParametricInverse

/-!
# Kernels of smooth families of elliptic operators

Let `T y` be a smooth family of elliptic operators on a closed manifold that are their own formal
adjoints.  If the dimension of the kernel does not drop at points near `y₀`, then the kernels have
a frame near `y₀` that depends smoothly on the parameter and the point together, and the equations
`T y f = h` with smooth right hand sides orthogonal to the kernels have smooth families of
solutions.

## Main results

* `FurtherTheory.Faithful.IsSmoothOperatorFamily.exists_kernelFrame`: frames and solutions.
-/

open Bundle Set Filter Manifold Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

section Linear

/-- A finite-dimensional subspace is spanned by independent vectors. -/
theorem exists_linearIndependent_span_eq {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (p : Submodule 𝕜 V) [FiniteDimensional 𝕜 p] :
    ∃ κ : Fin (finrank 𝕜 p) → V, LinearIndependent 𝕜 κ ∧ Submodule.span 𝕜 (range κ) = p := by
  refine ⟨fun i => (finBasis 𝕜 p i : V),
    (finBasis 𝕜 p).linearIndependent.map' p.subtype p.ker_subtype, ?_⟩
  have h := congrArg (Submodule.map p.subtype) (finBasis 𝕜 p).span_eq
  rwa [Submodule.map_span, ← range_comp, Submodule.map_subtype_top] at h

/-- Vectors sent by an injection to independent ones form a basis of a subspace whose image lies
in the span of these, if its dimension is large enough. -/
theorem linearIndependent_and_span_eq {𝕜 V W : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W] {A : V →ₗ[𝕜] W} (hA : Function.Injective A) {N : ℕ}
    {κ : Fin N → W} (hκ : LinearIndependent 𝕜 κ) {e : Fin N → V} (he : ∀ i, A (e i) = κ i)
    {q : Submodule 𝕜 V} (hq : N ≤ finrank 𝕜 q) (h : ∀ v ∈ q, A v ∈ Submodule.span 𝕜 (range κ)) :
    LinearIndependent 𝕜 e ∧ Submodule.span 𝕜 (range e) = q := by
  have hκe : A ∘ e = κ := funext he
  have hi : LinearIndependent 𝕜 e := LinearIndependent.of_comp A (by rwa [hκe])
  have hle : q ≤ Submodule.span 𝕜 (range e) := fun v hv => by
    have h1 := h v hv
    rw [← hκe, range_comp, ← Submodule.map_span] at h1
    obtain ⟨w, hw, hwv⟩ := h1
    exact hA hwv ▸ hw
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (range e)) :=
    FiniteDimensional.span_of_finite 𝕜 (finite_range e)
  exact ⟨hi, (Submodule.eq_of_le_of_finrank_le hle
    ((finrank_span_eq_card hi).trans_le ((Fintype.card_fin N).trans_le hq))).symm⟩

/-- A subspace that a linear injection maps into a finite-dimensional one is finite-dimensional. -/
theorem finiteDimensional_of_map_le {𝕜 V W : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W] {f : V →ₗ[𝕜] W} (hf : Function.Injective f) {p : Submodule 𝕜 V}
    {q : Submodule 𝕜 W} [FiniteDimensional 𝕜 q] (h : p.map f ≤ q) : FiniteDimensional 𝕜 p := by
  have := Submodule.finiteDimensional_of_le h
  exact (p.equivMapOfInjective f hf).symm.finiteDimensional

end Linear

universe u v

variable {n : ℕ} {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {𝕜 : Type u} [RCLike 𝕜] {m : ℕ}

section Single

variable {D : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
  contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}

/-- The kernel of an elliptic operator that is its own formal adjoint is finite-dimensional. -/
theorem finiteDimensional_ker (hm : 1 ≤ m) (hD : IsEllipticOperator m D)
    (hadj : IsFormalAdjoint g D D) : FiniteDimensional 𝕜 (LinearMap.ker D) := by
  have := (isFredholm_modelExtension g hm hD hadj 0).1.finite_ker
  refine finiteDimensional_of_map_le (toModel_injective g (0 + m))
    (q := LinearMap.ker (modelExtension g 0 hD.1).toLinearMap) ?_
  rintro _ ⟨s, hs, rfl⟩
  show modelExtension g 0 hD.1 (toModel g (0 + m) s) = 0
  rw [modelExtension_toModel, show D s = 0 from hs, map_zero]

/-- An operator that is its own formal adjoint is injective together with the finite rank operator
of a basis of its kernel. -/
theorem injective_add_finiteRank (hadj : IsFormalAdjoint g D D) {N : ℕ}
    {κ : Fin N → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)} (hκ : LinearIndependent 𝕜 κ)
    (hspan : Submodule.span 𝕜 (range κ) = LinearMap.ker D) :
    Function.Injective (D + finiteRank g κ) := by
  refine (injective_iff_map_eq_zero _).2 fun s hs => ?_
  have hk : ∀ i, κ i ∈ LinearMap.ker D := fun i =>
    hspan ▸ Submodule.subset_span (mem_range_self i)
  have hP : finiteRank g κ s ∈ LinearMap.ker D :=
    show ∑ i, sectionInner g (κ i) s • κ i ∈ LinearMap.ker D from
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hk i)
  have h1 : ∀ v ∈ LinearMap.ker D, sectionInner g v (finiteRank g κ s) = 0 := fun v hv => by
    have h := sectionInner_add_right (g := g) v (D s) (finiteRank g κ s)
    rw [← LinearMap.add_apply, hs, ← hadj, show D v = 0 from hv] at h
    simpa [sectionInner] using h.symm
  have h2 : finiteRank g κ s = 0 := eq_zero_of_sectionInner_self g _ (h1 _ hP)
  have h3 : s ∈ LinearMap.ker D := by
    rw [LinearMap.add_apply, h2, add_zero] at hs
    exact hs
  rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at h3
  obtain ⟨c, hc⟩ := h3
  have h4 : ∀ i, sectionInner g (κ i) s = 0 := Fintype.linearIndependent_iff.1 hκ _ h2
  have h5 : sectionInner g s (∑ i, c i • κ i) = 0 := by
    rw [sectionInner_sum_right]
    exact Finset.sum_eq_zero fun i _ => by
      rw [sectionInner_smul_right, ← sectionInner_conj_symm, h4, map_zero, mul_zero]
  rw [hc] at h5
  exact eq_zero_of_sectionInner_self g _ h5

/-- The finite rank operators are nonnegative, and definite modulo their kernels. -/
theorem finiteRank_eq_zero_of_sectionInner {N : ℕ}
    {κ : Fin N → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}
    {s : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}
    (h : sectionInner g s (finiteRank g κ s) = 0) : finiteRank g κ s = 0 := by
  have h1 : sectionInner g s (finiteRank g κ s) =
      ((∑ i, ‖sectionInner g (κ i) s‖ ^ 2 : ℝ) : 𝕜) := by
    show sectionInner g s (∑ i, sectionInner g (κ i) s • κ i) = _
    rw [sectionInner_sum_right, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sectionInner_smul_right, ← sectionInner_conj_symm g (κ i) s, RCLike.mul_conj,
      RCLike.ofReal_pow]
  rw [h1, RCLike.ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at h
  show ∑ i, sectionInner g (κ i) s • κ i = 0
  exact Finset.sum_eq_zero fun i hi => by
    rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h i hi)), zero_smul]

end Single

variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {O : Set Y}
  {T : Y → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
    contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}

/-- **Kernels of smooth families of elliptic operators.**  Where the dimension of the kernel does
not drop, the kernels have a smooth frame, and the equations with smooth right hand sides
orthogonal to the kernels have smooth solutions. -/
theorem IsSmoothOperatorFamily.exists_kernelFrame (hO : IsOpen O)
    (hT : IsSmoothOperatorFamily m O T) (hm : 1 ≤ m) (hell : ∀ y ∈ O, IsEllipticOperator m (T y))
    (hadj : ∀ y ∈ O, IsFormalAdjoint g (T y) (T y)) {y₀ : Y} (hy₀ : y₀ ∈ O)
    (hdim : ∀ᶠ y in 𝓝 y₀, finrank 𝕜 (LinearMap.ker (T y₀)) ≤ finrank 𝕜 (LinearMap.ker (T y))) :
    ∃ O' ⊆ O, IsOpen O' ∧ y₀ ∈ O' ∧
      (∃ e : Fin (finrank 𝕜 (LinearMap.ker (T y₀))) → Y →
          contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜),
        (∀ i, IsSmoothFamily (M := M) (W := 𝕜) n O' fun y => (e i y).1) ∧
        ∀ y ∈ O', LinearIndependent 𝕜 (fun i => e i y) ∧
          Submodule.span 𝕜 (range fun i => e i y) = LinearMap.ker (T y)) ∧
      ∀ h : Y → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜),
        IsSmoothFamily (M := M) (W := 𝕜) n O' (fun y => (h y).1) →
        (∀ y ∈ O', ∀ v ∈ LinearMap.ker (T y), sectionInner g v (h y) = 0) →
        ∃ f : Y → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜),
          IsSmoothFamily (M := M) (W := 𝕜) n O' (fun y => (f y).1) ∧
          ∀ y ∈ O', T y (f y) = h y := by
  have := finiteDimensional_ker g hm (hell y₀ hy₀) (hadj y₀ hy₀)
  obtain ⟨κ, hκ, hspan⟩ := exists_linearIndependent_span_eq (LinearMap.ker (T y₀))
  have hev := hT.eventually_injective g hO hm hell hadj hy₀
    (injective_add_finiteRank g (hadj y₀ hy₀) hκ hspan)
  obtain ⟨O', hO'i, hO', hy₀'⟩ := eventually_nhds_iff.1
    ((hev.and hdim).and (hO.mem_nhds hy₀))
  have hsub : O' ⊆ O := fun y hy => (hO'i y hy).2
  have hT' : IsSmoothOperatorFamily m O' T := ⟨fun y hy => hT.1 y (hsub hy), fun s =>
    (hT.2 s).mono (prod_mono hsub Subset.rfl)⟩
  choose! R hR using fun y (hy : y ∈ O') => (bijective_add_finiteRank g hm (hell y (hsub hy))
    (hadj y (hsub hy)) (hO'i y hy).1.1).2
  have hsm := fun f h => hT'.isSmoothFamily_of_apply_eq g hO' hm (fun y hy => hell y (hsub hy))
    (fun y hy => hadj y (hsub hy)) (fun y hy => (hO'i y hy).1.1) (f := f) (h := h)
  have hmem : ∀ s, finiteRank g κ s ∈ Submodule.span 𝕜 (range κ) := fun s =>
    show ∑ i, sectionInner g (κ i) s • κ i ∈ Submodule.span 𝕜 (range κ) from
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hframe : ∀ y ∈ O', LinearIndependent 𝕜 (fun i => R y (κ i)) ∧
      Submodule.span 𝕜 (range fun i => R y (κ i)) = LinearMap.ker (T y) := fun y hy =>
    linearIndependent_and_span_eq (hO'i y hy).1.1 hκ (fun i => hR y hy (κ i)) (hO'i y hy).1.2
      fun v hv => by
        rw [LinearMap.add_apply, show T y v = 0 from hv, zero_add]
        exact hmem v
  refine ⟨O', hsub, hO', hy₀', ⟨fun i y => R y (κ i), fun i => hsm _ (fun _ => κ i)
    ((mem_contMDiffSections_trivial_iff.1 (κ i).2).comp contMDiff_snd).contMDiffOn
    fun y hy => hR y hy _, hframe⟩, fun h hh hperp => ⟨fun y => R y (h y), hsm _ h hh
      fun y hy => hR y hy _, fun y hy => ?_⟩⟩
  set f := R y (h y)
  have hf : (T y + finiteRank g κ) f = h y := hR y hy _
  set v := ∑ i, sectionInner g (κ i) f • R y (κ i)
  have hv : v ∈ LinearMap.ker (T y) := (hframe y hy).2 ▸
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hvf : finiteRank g κ v = finiteRank g κ f := by
    have h1 : (T y + finiteRank g κ) v = finiteRank g κ f := by
      simp only [v, map_sum, map_smul, hR y hy]
      rfl
    rwa [LinearMap.add_apply, show T y v = 0 from hv, zero_add] at h1
  have h2 : finiteRank g κ f = 0 := by
    rw [← hvf]
    refine finiteRank_eq_zero_of_sectionInner g ?_
    have h3 := sectionInner_add_right (g := g) v (T y f) (finiteRank g κ f)
    rw [← LinearMap.add_apply, hf, hperp y hy v hv, ← hadj y (hsub hy), show T y v = 0 from hv,
      ← hvf] at h3
    simpa [sectionInner] using h3.symm
  rwa [LinearMap.add_apply, h2, add_zero] at hf

end FurtherTheory.Faithful

end
