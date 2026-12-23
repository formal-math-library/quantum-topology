/-
The diagonal part of a kernel with given boundary value on vertical vectors.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.SectionChange
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.BoundaryValueFace
import Canon.Lemmas.Gauge.AxelrodSinger.ParallelSection
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle

/-!
# The diagonal part of a polar kernel

An equivariant, smooth, closed and antisymmetric kernel whose polar extensions have, as soon as
one of the vectors on the face is vertical, the inner product times the angular form as boundary
value is a polar kernel: the rest of the boundary value is pulled back from the total space.

## Main results

* `Gauge.AxelrodSinger.extDeriv_eq_zero_of_pullback`: polar extensions are closed at positive
  depth.
* `Gauge.AxelrodSinger.exists_isPolarKernel_of_face`: the kernel is a polar kernel.
-/

open MulOpposite Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {B : LinearMap.BilinForm ℝ E}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) univ}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- A polar extension of a component of a closed kernel is closed at positive depth. -/
theorem extDeriv_eq_zero_of_pullback {U : Set M} {s : M → P.E} (hs : IsParallelSection Θ U s)
    (hsmooth : ∀ p₀ : M × M, ContDiffOn ℝ ∞
      (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) ((𝓡 3).prod (𝓡 3)) p₀
        (kernelSectionForm L s s))
      ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩ (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹'
        {z | z.1 ∈ U ∧ z.2 ∈ U ∧ z.1 ≠ z.2}))
    (hclosed : ∀ z : M × M, z.1 ∈ U → z.2 ∈ U → z.1 ≠ z.2 →
      Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2)
        (kernelSectionForm L s s) z = 0)
    (x₀ : M) (ξ ζ : E) {F : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] ℝ}
    (hF : ∀ q ∈ chartPairDomain x₀ U, 0 < q.2.1 →
      F q = Manifold.pullback 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀)
        (kernelComponent L s ξ ζ) q) :
    ∀ q ∈ chartPairDomain x₀ U, 0 < q.2.1 → _root_.extDeriv F q = 0 := by
  intro q hq hr
  set J := (𝓡 3).prod (𝓡 3)
  set Q := chartPair x₀ q with hQ
  have hmaps : ∀ x ∈ chartPairDomain x₀ U,
      ContMDiffAt 𝓘(ℝ, PolarSpace) J ∞ (chartPair x₀) x := by
    intro x hx
    have hpm : ContDiff ℝ ∞ fun q : PolarSpace => (Manifold.polarMap q).2 := by
      simp only [Manifold.polarMap]; fun_prop
    exact (((contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hx.1)).comp x contDiffAt_fst.contMDiffAt).prodMk
      (((contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hx.2.1)).comp x hpm.contDiffAt.contMDiffAt)
  have hne : Q.1 ≠ Q.2 := fun h => by
    have h' := (extChartAt (𝓡 3) x₀).symm.injOn hq.1 hq.2.1 h
    simp [Manifold.polarMap, hr.ne', hq.2.2.2.2] at h'
  have hO : IsOpen {z : M × M | z.1 ∈ U ∧ z.2 ∈ U ∧ z.1 ≠ z.2} :=
    (hs.1.preimage continuous_fst).inter
      ((hs.1.preimage continuous_snd).inter (isClosed_diagonal.isOpen_compl))
  have hQO : Q ∈ {z : M × M | z.1 ∈ U ∧ z.2 ∈ U ∧ z.1 ≠ z.2} := ⟨hq.2.2.1, hq.2.2.2.1, hne⟩
  have hd : DifferentiableWithinAt ℝ (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) J Q
      (kernelSectionForm L s s)) (range J) (extChartAt J Q Q) := by
    refine (((hsmooth Q) _ ⟨mem_extChartAt_target Q, ?_⟩).differentiableWithinAt
      (by simp)).mono_of_mem_nhdsWithin (inter_mem (extChartAt_target_mem_nhdsWithin Q) ?_)
    · show (extChartAt J Q).symm (extChartAt J Q Q) ∈ {z : M × M | z.1 ∈ U ∧ z.2 ∈ U ∧ z.1 ≠ z.2}
      rw [extChartAt_to_inv]; exact hQO
    · refine mem_nhdsWithin_of_mem_nhds ((continuousAt_extChartAt_symm Q).preimage_mem_nhds ?_)
      rw [extChartAt_to_inv]; exact hO.mem_nhds hQO
  set T : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ ζ).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ξ)
  have hform : Manifold.formInChartB J Q (kernelComponent L s ξ ζ) = fun z =>
      ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (E₃ × E₃) (E →L[ℝ] E →L[ℝ] ℝ) ℝ (Fin 2)
        T (Manifold.formInChartB J Q (kernelSectionForm L s s) z) := by
    funext z
    ext v
    rfl
  have hdiff : DifferentiableWithinAt ℝ (Manifold.formInChartB J Q (kernelComponent L s ξ ζ))
      (range J) (extChartAt J Q Q) := by
    rw [hform]
    exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (E₃ × E₃) (E →L[ℝ] E →L[ℝ] ℝ) ℝ
      (Fin 2) T).differentiableAt.comp_differentiableWithinAt _ hd
  have hzero : Manifold.extDeriv J (kernelComponent L s ξ ζ) Q = 0 := by
    have h2 := ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (E₃ × E₃)
      (E →L[ℝ] E →L[ℝ] ℝ) ℝ (Fin 2) T).hasFDerivAt.comp_hasFDerivWithinAt _
        hd.hasFDerivWithinAt).fderivWithin
      (J.uniqueDiffOn _ (mem_range_self _))
    have h0 := hclosed Q hq.2.2.1 hq.2.2.2.1 hne
    show extDerivWithin (Manifold.formInChartB J Q (kernelComponent L s ξ ζ)) (range J)
      (extChartAt J Q Q) = 0
    rw [hform]
    ext v
    have h1 := congrArg (fun A : (E₃ × E₃) [⋀^Fin 3]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) => T (A v)) h0
    refine Eq.trans ?_ (h1.trans (map_zero T))
    show extDerivWithin _ _ _ v = T (extDerivWithin (Manifold.formInChartB J Q
      (kernelSectionForm L s s)) (range J) (extChartAt J Q Q) v)
    simp only [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply, map_sum,
      map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact congrArg (fun A : E₃ × E₃ →L[ℝ] (E₃ × E₃) [⋀^Fin 2]→L[ℝ] ℝ => A (v i) (i.removeNth v)) h2
  have hev : F =ᶠ[𝓝 q]
      Manifold.pullback 𝓘(ℝ, PolarSpace) J (chartPair x₀) (kernelComponent L s ξ ζ) := by
    filter_upwards [(isOpen_chartPairDomain x₀ hs.1).mem_nhds hq,
      ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).mem_nhds
        (show q ∈ {x : PolarSpace | 0 < x.2.1} from hr))] with x hx hx'
    exact hF x hx hx'
  rw [hev.extDeriv_eq]
  refine (congrFun (Manifold.extDeriv_self (V := ℝ) (k := 2)
    (Manifold.pullback 𝓘(ℝ, PolarSpace) J (chartPair x₀) (kernelComponent L s ξ ζ))) q).symm.trans
    ((Manifold.extDeriv_pullback_apply
      (eventually_of_mem ((isOpen_chartPairDomain x₀ hs.1).mem_nhds hq) hmaps) hdiff).trans ?_)
  show (Manifold.extDeriv J (kernelComponent L s ξ ζ) Q).compContinuousLinearMap _ = 0
  rw [hzero]
  rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
private theorem eventually_prod {x : M} {p : M → Prop} (h : ∀ᶠ y in 𝓝 x, p y) :
    ∀ᶠ z : M × M in 𝓝 (x, x), p z.1 ∧ p z.2 := by
  rw [nhds_prod_eq]
  exact h.prod_mk h

/-- **The diagonal part.**  An equivariant, smooth, closed and antisymmetric kernel with smooth
polar extensions whose value on the face is, as soon as one of the vectors is vertical, the inner
product times the angular form is a polar kernel. -/
theorem exists_isPolarKernel_of_face (hB : B.IsSymm) (hBi : IsInvariantUnderAdjointAction I G B)
    (hequiv : ∀ (a b : G) (p q : P.E) (v : Fin 2 → EuclideanSpace ℝ (Fin 3)
        × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      L (op a • p) (op b • q) v ξ ζ =
        L p q v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ))
    (hsmooth : ∀ (U W : Set M) (s t : M → P.E), IsParallelSection Θ U s →
      IsParallelSection Θ W t → ∀ p₀ : M × M, ContDiffOn ℝ ∞
        (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) ((𝓡 3).prod (𝓡 3)) p₀
          (kernelSectionForm L s t))
        ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩ (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹'
          {z | z.1 ∈ U ∧ z.2 ∈ W ∧ z.1 ≠ z.2}))
    (hclosed : ∀ (U W : Set M) (s t : M → P.E), IsParallelSection Θ U s →
      IsParallelSection Θ W t → ∀ z : M × M, z.1 ∈ U → z.2 ∈ W → z.1 ≠ z.2 →
        Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2)
          (kernelSectionForm L s t) z = 0)
    (hanti : ∀ p q : P.E, P.proj p ≠ P.proj q → ∀ (v : Fin 2 → EuclideanSpace ℝ (Fin 3)
        × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      L q p (fun i => (v i).swap) ζ ξ = -L p q v ξ ζ)
    (hface : ∀ (x₀ : M) (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ ξ ζ : E,
      ∃ F : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] ℝ,
        ContDiffOn ℝ ∞ F (chartPairDomain x₀ U) ∧
        (∀ q ∈ chartPairDomain x₀ U, 0 < q.2.1 →
          F q = Manifold.pullback 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀)
            (kernelComponent L s ξ ζ) q) ∧
        ∀ q ∈ chartPairDomain x₀ U, q.2.1 = 0 → ∀ a b : PolarSpace,
          a.2.1 = 0 → b.2.1 = 0 → b.1 = 0 →
            F q ![a, b] = -(B ξ ζ * angularForm
              (fun q => Manifold.framedDirection x₀ τ (q.1, q.2.2))
              (polarConnection hτ x₀) q ![a, b])) :
    ∃ ρ, IsPolarKernel Θ B τ hτ L ρ := by
  choose F hFc hFpos hFface using hface
  choose W t _ hWp ht htp using
    fun p : P.E => exists_isParallelSection Θ p isOpen_univ (mem_univ (P.proj p))
  set e₀ : E₃ := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := by simp [e₀]
  have hcl : ∀ x₀ U s (hs : IsParallelSection Θ U s) ξ ζ, ∀ q ∈ chartPairDomain x₀ U,
      0 < q.2.1 → _root_.extDeriv (F x₀ U s hs ξ ζ) q = 0 := fun x₀ U s hs ξ ζ =>
    extDeriv_eq_zero_of_pullback hs (hsmooth U U s s hs hs) (hclosed U U s s hs hs) x₀ ξ ζ
      (hFpos x₀ U s hs ξ ζ)
  let R : P.E → E → E → E₃ [⋀^Fin 2]→L[ℝ] ℝ := fun p ξ ζ =>
    horizontalPart hτ (P.proj p) (B ξ ζ) (F (P.proj p) (W p) (t p) (ht p) ξ ζ)
      (extChartAt (𝓡 3) (P.proj p) (P.proj p)) e₀
  let b := Module.finBasis ℝ E
  let cf : Fin (finrank ℝ E) → E →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  let ρ : P.E → E₃ [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) := fun p => ∑ i, ∑ j,
    ((ContinuousLinearMap.id ℝ ℝ).smulRight
      ((cf i).smulRight (cf j))).compContinuousAlternatingMap (R p (b i) (b j))
  have hsum : ∀ (f : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (ξ ζ : E),
      f ξ ζ = ∑ i, ∑ j, b.repr ξ i * b.repr ζ j * f (b i) (b j) := by
    intro f ξ ζ
    conv_lhs => rw [← b.sum_repr ξ, ← b.sum_repr ζ]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hcenter : ∀ p, (extChartAt (𝓡 3) (P.proj p)).symm
      (extChartAt (𝓡 3) (P.proj p) (P.proj p)) = P.proj p := fun p => extChartAt_to_inv _
  have hρ : ∀ p v ξ ζ, ρ p v ξ ζ = R p ξ ζ v := by
    intro p v ξ ζ
    obtain ⟨a, a', rfl⟩ : ∃ a a', v = ![a, a'] :=
      ⟨v 0, v 1, funext fun i => by fin_cases i <;> rfl⟩
    set y := extChartAt (𝓡 3) (P.proj p) (P.proj p) with hy
    set q₀ : PolarSpace := (y, 0, e₀) with hq₀
    set ha : PolarSpace := (a, 0, 0)
    set ha' : PolarSpace := (a', 0, 0)
    have hq : q₀ ∈ chartPairDomain (P.proj p) (W p) :=
      mem_chartPairDomain_face (mem_extChartAt_target _) (by rw [hcenter]; exact hWp p) he₀
    have hc : ∀ ξ ζ, ContinuousAt
        (fun q => F (P.proj p) (W p) (t p) (ht p) ξ ζ q ![ha, ha']) q₀ := fun ξ ζ =>
      ((ContinuousAlternatingMap.apply ℝ PolarSpace ℝ _).continuous.comp_continuousOn
        (hFc _ _ _ (ht p) ξ ζ).continuousOn).continuousAt
          ((isOpen_chartPairDomain _ (ht p).1).mem_nhds hq)
    have hlin : F (P.proj p) (W p) (t p) (ht p) ξ ζ q₀ ![ha, ha'] = ∑ i, ∑ j,
        b.repr ξ i * b.repr ζ j * F (P.proj p) (W p) (t p) (ht p) (b i) (b j) q₀ ![ha, ha'] := by
      refine eq_of_eq_pos (ht p).1
        (g := fun q => ∑ i, ∑ j, b.repr ξ i * b.repr ζ j *
          F (P.proj p) (W p) (t p) (ht p) (b i) (b j) q ![ha, ha']) hq rfl (hc ξ ζ) ?_ ?_
      · exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
          ((hc (b i) (b j)).tendsto.const_mul _)
      · intro q hq hr
        simp only [hFpos _ _ _ (ht p) _ _ q hq hr]
        exact hsum (ContinuousLinearMap.coeLM ℝ ∘ₗ (L _ _ _).toLinearMap) ξ ζ
    have happ : ρ p ![a, a'] ξ ζ = ∑ i, ∑ j,
        b.repr ξ i * b.repr ζ j * R p (b i) (b j) ![a, a'] := by
      simp [ρ, cf, mul_comm, ContinuousAlternatingMap.sum_apply]
    rw [happ]
    simp only [R, horizontalPart_apply]
    show _ = F (P.proj p) (W p) (t p) (ht p) ξ ζ q₀ ![ha, ha'] + _
    rw [hlin, hsum B ξ ζ, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsection : ∀ (x₀ : M) (U : Set M) (s : M → P.E) (hs : IsParallelSection Θ U s) (p : P.E)
      (y : E₃), y ∈ (extChartAt (𝓡 3) x₀).target → (extChartAt (𝓡 3) x₀).symm y ∈ U →
      (extChartAt (𝓡 3) x₀).symm y = P.proj p → ∀ ξ ζ ξ' ζ' : E, B ξ' ζ' = B ξ ζ →
      (∀ᶠ z in 𝓝 (P.proj p, P.proj p), z.1 ≠ z.2 →
        kernelComponent L s ξ' ζ' z = kernelComponent L (t p) ξ ζ z) →
      ∀ u, u ≠ 0 → ∀ a a' : E₃, horizontalPart hτ x₀ (B ξ' ζ') (F x₀ U s hs ξ' ζ') y u ![a, a'] =
        ρ p ![tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm y)
            ((extChartAt (𝓡 3) x₀).symm y) a,
          tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm y)
            ((extChartAt (𝓡 3) x₀).symm y) a'] ξ ζ := by
    intro x₀ U s hs p y hy hyU hx ξ ζ ξ' ζ' hc hev u hu a a'
    rw [hρ]
    simp only [R, hc]
    rw [horizontalPart_eq_comp hτ (ht p).1 hs.1 (hFc x₀ U s hs ξ' ζ').continuousOn
      (hFpos x₀ U s hs ξ' ζ') (hFc _ _ _ (ht p) ξ ζ) (hFpos _ _ _ (ht p) ξ ζ)
      (hcl _ _ _ (ht p) ξ ζ) (hFface _ _ _ (ht p) ξ ζ) hy hyU (by rw [hx]; exact hWp p)
      (by rw [hx]; exact mem_extChartAt_source _) (by rw [hx]; exact hev) hu he₀, hx]
  refine ⟨ρ, hequiv, hsmooth, hclosed, hanti, fun a p v ξ ζ => ?_, fun p v ξ ζ => ?_,
    fun x₀ U s hs ξ ζ => ⟨F x₀ U s hs ξ ζ, hFc _ _ _ hs ξ ζ, hFpos _ _ _ hs ξ ζ,
      fun q hq h0 c d hc hd => ?_⟩⟩
  · obtain ⟨a', a'', rfl⟩ : ∃ a' a'', v = ![a', a''] :=
      ⟨v 0, v 1, funext fun i => by fin_cases i <;> rfl⟩
    set p' : P.E := op a • p with hp'
    have hproj : P.proj p' = P.proj p := P.proj_smul _ _
    obtain ⟨g, hg⟩ := ((ht p).smul a).eventually_eq_smul (ht p') (hWp p) (hproj ▸ hWp p')
    have h1 : op g • p' = p' := by
      have h := hg.self_of_nhds.2.2
      conv_lhs at h => rw [← hproj, htp p']
      rw [htp p] at h
      exact h.symm
    obtain rfl : g = 1 := P.eq_one_of_smul_eq h1
    have h := hsection (P.proj p') (W p') (t p') (ht p') p
      (extChartAt (𝓡 3) (P.proj p') (P.proj p')) (mem_extChartAt_target _)
      (by rw [hcenter]; exact hWp p') (by rw [hcenter]; exact hproj)
      (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G a ζ) ξ ζ (hBi a ξ ζ).symm
      (by
        filter_upwards [eventually_prod hg] with z hz _
        ext w
        show L (t p' z.1) (t p' z.2) w ξ ζ = L (t p z.1) (t p z.2) w _ _
        rw [hz.1.2.2, hz.2.2.2, op_one, one_smul, one_smul]
        exact hequiv a a _ _ w ξ ζ)
      e₀ he₀ a' a''
    rw [hcenter, tangentCoordChange_self (mem_extChartAt_source _),
      tangentCoordChange_self (mem_extChartAt_source _)] at h
    rw [hρ p']
    exact h
  · obtain ⟨a, a', rfl⟩ : ∃ a a', v = ![a, a'] :=
      ⟨v 0, v 1, funext fun i => by fin_cases i <;> rfl⟩
    rw [hρ, hρ]
    simp only [R, hB.eq ζ ξ]
    exact horizontalPart_eq_neg hτ (hFface _ _ _ (ht p) ξ ζ) (ht p).1 (hFc _ _ _ (ht p) ξ ζ)
      (hcl _ _ _ (ht p) ξ ζ) (hFc _ _ _ (ht p) ζ ξ).continuousOn (hFpos _ _ _ (ht p) ξ ζ)
      (hFpos _ _ _ (ht p) ζ ξ) (mem_extChartAt_target _) (by rw [hcenter]; exact hWp p)
      (fun z h1 h2 hne w => hanti _ _
        (by rw [((ht p).2.2 _ h1).1, ((ht p).2.2 _ h2).1]; exact hne) w ξ ζ) he₀ a a'
  · rw [face_apply hτ (hFface x₀ U s hs ξ ζ) hq h0 hc hd]
    have hx : (extChartAt (𝓡 3) x₀).symm q.1 ∈ U := hq.2.2.1
    have hp := (hs.2.2 _ hx).1
    obtain ⟨g, hg⟩ := hs.eventually_eq_smul (ht (s ((extChartAt (𝓡 3) x₀).symm q.1))) hx
      (by have h := hWp (s ((extChartAt (𝓡 3) x₀).symm q.1)); rwa [hp] at h)
    have h1 : op g • s ((extChartAt (𝓡 3) x₀).symm q.1) = s ((extChartAt (𝓡 3) x₀).symm q.1) := by
      have h' := htp (s ((extChartAt (𝓡 3) x₀).symm q.1))
      rw [hp] at h'
      exact hg.self_of_nhds.2.2.symm.trans h'
    obtain rfl : g = 1 := P.eq_one_of_smul_eq h1
    rw [hsection x₀ U s hs (s (chartPair x₀ q).1) q.1 hq.1 hx hp.symm ξ ζ ξ ζ rfl (by
      rw [show P.proj (s (chartPair x₀ q).1) = (extChartAt (𝓡 3) x₀).symm q.1 from hp]
      filter_upwards [eventually_prod hg] with z hz _
      ext w
      show L (s z.1) (s z.2) w ξ ζ = L (t _ z.1) (t _ z.2) w ξ ζ
      rw [show t (s (chartPair x₀ q).1) z.1 = op (1 : G) • s z.1 from hz.1.2.2,
        show t (s (chartPair x₀ q).1) z.2 = op (1 : G) • s z.2 from hz.2.2.2, op_one, one_smul,
        one_smul]) q.2.2 hq.2.2.2.2 c.1 d.1]
    rfl

end Gauge.AxelrodSinger

end
