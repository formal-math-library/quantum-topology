/-
The propagator kernel is unique off the diagonal.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Extension
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.KernelOn
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.PairingAlgebra
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.PointIntegral
import Canon.Lemmas.Gauge.AxelrodSinger.ParallelSection
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.ModelSpaceChart
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle
import Canon.Manifold.Orientation.Prod

/-!
# Uniqueness of the propagator kernel

When every smooth form of positive degree is a twisted Laplacian, two propagator kernels have the
same integral against every form supported in a small open set away from a given point; hence
their pairings, and with them the kernels, agree at every pair of distinct points.  The same holds
for kernels given over open sets of first points, at the pairs whose first point lies in both.

## Main results

* `Gauge.AxelrodSinger.eq_of_isKernelOn_of_exists`: kernels over open sets of first points.
* `Gauge.AxelrodSinger.eq_of_isPropagatorKernel`.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Module Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

open Jacobi.Diagram (IsIntegralOverConfigurations configurationChartFrame)

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

section Coordinates

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- The form with the constant reading `a` in the chart at `y₀`. -/
def chartForm (y₀ : M) (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] V) :
    (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] V :=
  Manifold.pullback (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) y₀) fun _ => a

/-- On vectors with coordinates in the chart at `y₀` the form takes the value `a`. -/
theorem chartForm_apply {y₀ y : M} (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) y₀).source)
    (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] V) (w : Fin k → EuclideanSpace ℝ (Fin 3)) :
    chartForm y₀ a y (fun i => tangentCoordChange (𝓡 3) y₀ y y (w i)) = a w := by
  have hys : y ∈ (extChartAt (𝓡 3) y₀).source := by rwa [extChartAt_source]
  refine (Manifold.pullback_apply _ _ y _).trans ?_
  refine congrArg a (funext fun i => ?_)
  rw [Manifold.mfderiv_extChartAt_eq_tangentCoordChange hy]
  exact (tangentCoordChange_comp ⟨⟨hys, mem_extChartAt_source y⟩, hys⟩).trans
    (tangentCoordChange_self hys)

/-- The form is smooth on the chart. -/
theorem isSmoothFormOn_chartForm {y₀ : M} {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f)
    (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] V) {W : Set M}
    (hW : W ⊆ (chartAt (EuclideanSpace ℝ (Fin 3)) y₀).source) :
    ∀ y ∈ W, ContDiffWithinAt ℝ ∞
      (Manifold.formInChartB (𝓡 3) y fun x => f x • chartForm y₀ a x) (range (𝓡 3))
      (extChartAt (𝓡 3) y y) := by
  intro y hy
  have hev : ∀ᶠ x in 𝓝 y, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (extChartAt (𝓡 3) y₀) x :=
    eventually_of_mem ((chartAt E₃ y₀).open_source.mem_nhds (hW hy)) fun x hx =>
      contMDiffAt_extChartAt' (n := ∞) hx
  have hconst : Manifold.formInChartB (𝓡 3) (extChartAt (𝓡 3) y₀ y)
      (fun _ : E₃ => a) = fun _ => a := funext fun z => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    show a (fun i => tangentCoordChange (𝓡 3) _ _ _ (v i)) = a v
    refine congrArg a (funext fun i => ?_)
    rw [Manifold.tangentCoordChange_modelSpace_eq_id]
    rfl
  have h1 := Manifold.contDiffWithinAt_formInChart_pullback hev
    (η := fun _ : E₃ => a) (by rw [hconst]; exact contDiffWithinAt_const)
  have h2 : ContDiffWithinAt ℝ ∞ (fun z => f ((extChartAt (𝓡 3) y).symm z)) (range (𝓡 3))
      (extChartAt (𝓡 3) y y) := by
    have h := (contMDiffAt_iff.1 (hf.contMDiffAt (x := y))).2
    simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] using h
  exact (h2.smul h1).congr_of_eventuallyEq (Eventually.of_forall fun z => rfl) rfl

end Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [Group G] {P : PrincipalBundle G M} {k : ℕ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The pairing is homogeneous in the form. -/
theorem kernelPairing_smul
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    {ψ ψ' : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E} (c : ℝ) {p q : P.E}
    (h : ψ q = c • ψ' q) (ξ : E) (v : Fin k → EuclideanSpace ℝ (Fin 3))
    (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    kernelPairing L ψ p q ξ v w = c * kernelPairing L ψ' p q ξ v w := by
  simp only [kernelPairing, h, ContinuousAlternatingMap.smul_apply, map_smul, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- The pairing of one value of a kernel with one value of a form on the standard frame. -/
def pointPairing (Λ : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E) (ξ : E)
    (v : Fin k → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let u : Fin (2 + (k + 1)) → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := fun i =>
    Fin.append (fun j => (0, EuclideanSpace.single j (1 : ℝ))) (fun j => (v j, 0))
      (Fin.cast (by omega) i)
  ((2 * (k + 1).factorial : ℕ) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (2 + (k + 1))),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      Λ ![u (σ (Fin.castAdd (k + 1) 0)), u (σ (Fin.castAdd (k + 1) 1))] ξ
        (a fun j => (u (σ (Fin.natAdd 2 j))).2)

/-- The pairing at one pair depends continuously on the value of the kernel. -/
theorem continuous_pointPairing (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E) (ξ : E)
    (v : Fin k → EuclideanSpace ℝ (Fin 3)) :
    Continuous fun Λ : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ) => pointPairing Λ a ξ v :=
  continuous_const.mul <| continuous_finsetSum _ fun _σ _ => continuous_const.mul <|
    ((ContinuousLinearMap.apply ℝ ℝ _).continuous.comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ξ).continuous).comp
        (ContinuousAlternatingMap.apply ℝ _ _ _).continuous

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A pairing on the image of the standard frame is the pairing of the pulled back values. -/
theorem kernelPairing_eq_pointPairing
    {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    {ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E} {p q : P.E}
    {Λ : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    {a : EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    (S : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hL : ∀ b c : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      L p q ![(b.1, S b.2), (c.1, S c.2)] = Λ ![b, c])
    (hψ : ∀ z : Fin (k + 1) → EuclideanSpace ℝ (Fin 3), ψ q (fun j => S (z j)) = a z)
    (ξ : E) (v : Fin k → EuclideanSpace ℝ (Fin 3)) :
    kernelPairing L ψ p q ξ v (fun i => S (EuclideanSpace.single i 1)) =
      pointPairing Λ a ξ v := by
  set u : Fin (2 + (k + 1)) → E₃ × E₃ := fun i =>
    Fin.append (fun j => (0, EuclideanSpace.single j (1 : ℝ))) (fun j => (v j, 0))
      (Fin.cast (by omega) i) with hu
  have huu : ∀ i : Fin (2 + (k + 1)),
      Fin.append (fun j => ((0 : E₃), S (EuclideanSpace.single j (1 : ℝ)))) (fun j => (v j, 0))
        (Fin.cast (by omega : 2 + (k + 1) = 3 + k) i) = ((u i).1, S (u i).2) := fun i => by
    simp only [hu]
    induction Fin.cast (by omega : 2 + (k + 1) = 3 + k) i using Fin.addCases with
    | left e => simp [Fin.append_left]
    | right e => simp [Fin.append_right]
  simp only [kernelPairing, pointPairing, huu, hL, hψ]
  rfl

/-- The pairing with the form of constant reading, on the frame of the chart at `y₀`, is the
pairing of the kernel read in the product chart. -/
theorem kernelPairing_chartForm
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (s t : M → P.E) {x y₀ y : M} (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) y₀).source)
    (ht : P.proj (t y) = y) (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E) (ξ : E)
    (v : Fin k → EuclideanSpace ℝ (Fin 3)) :
    kernelPairing L (fun q => chartForm y₀ a (P.proj q)) (s x) (t y) ξ v
        (fun i => tangentCoordChange (𝓡 3) y₀ y y (EuclideanSpace.single i 1)) =
      pointPairing (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2)
        ((𝓡 3).prod (𝓡 3)) (x, y₀) (kernelSectionForm L s t)
        (extChartAt ((𝓡 3).prod (𝓡 3)) (x, y₀) (x, y))) a ξ v := by
  have hys : y ∈ (extChartAt (𝓡 3) y₀).source := by rwa [extChartAt_source]
  have hxy : (x, y) ∈ (extChartAt ((𝓡 3).prod (𝓡 3)) (x, y₀)).source := by
    rw [extChartAt_prod]
    exact ⟨mem_extChartAt_source x, hys⟩
  set T : E₃ × E₃ → E₃ × E₃ := fun w => (w.1, tangentCoordChange (𝓡 3) y₀ y y w.2) with hT
  have htcc : ∀ w, tangentCoordChange ((𝓡 3).prod (𝓡 3)) (x, y₀) (x, y) (x, y) w = T w := by
    intro w
    have e := tangentCoordChange_prod (I := 𝓡 3) (J := 𝓡 3) (p := (x, y₀)) (q := (x, y))
      (z := (x, y)) ⟨mem_extChartAt_source x, mem_extChartAt_source x⟩
      ⟨hys, mem_extChartAt_source y⟩
    refine (congrArg (fun A : E₃ × E₃ →L[ℝ] E₃ × E₃ => A w) e).trans ?_
    exact congrArg (fun a : E₃ => (a, tangentCoordChange (𝓡 3) y₀ y y w.2))
      (tangentCoordChange_self (I := 𝓡 3) (v := w.1) (mem_extChartAt_source x))
  refine kernelPairing_eq_pointPairing (tangentCoordChange (𝓡 3) y₀ y y) (fun b c => ?_)
    (fun z => ?_) ξ v
  · show _ = L (s ((extChartAt ((𝓡 3).prod (𝓡 3)) (x, y₀)).symm _).1)
      (t ((extChartAt ((𝓡 3).prod (𝓡 3)) (x, y₀)).symm _).2) (fun i => _)
    rw [PartialEquiv.left_inv _ hxy]
    refine congrArg (fun w => L (s x) (t y) w) (funext fun i => ?_)
    fin_cases i <;> exact (htcc _).symm
  · show chartForm y₀ a (P.proj (t y)) (fun j => _) = _
    rw [ht]
    exact chartForm_apply hy a z

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  [T2Space M] [CompactSpace M]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {B : LinearMap.BilinForm ℝ E}
  {L L' : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}

/-- A propagator kernel is one over all first points. -/
theorem IsKernelOn.of_isPropagatorKernel (hL : IsPropagatorKernel Θ g o B L) :
    IsKernelOn Θ g o B univ L where
  equivariant a b p q _ := hL.2.1 a b p q
  smooth U W s t hs ht _ := hL.2.2.1 U W s t hs ht
  integral k φ ψ η hφ hψ hlap hη p _ := hL.2.2.2 k φ ψ η hφ hψ hlap hη p

/-- **Two kernels over open sets of first points agree at every pair of distinct points whose
first point lies in both sets**, once every smooth form of positive degree is a twisted Laplacian
and parallel sections pass through every point. -/
theorem eq_of_isKernelOn_of_exists
    (hsec : ∀ (p : P.E) (V : Set M), IsOpen V → P.proj p ∈ V → ∃ (U : Set M) (s : M → P.E),
      U ⊆ V ∧ P.proj p ∈ U ∧ IsParallelSection Θ U s ∧ s (P.proj p) = p)
    (hex : ∀ (n : ℕ) (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (n + 1)]→L[ℝ] E),
      IsAdjointForm Θ ψ → ∃ φ, IsAdjointForm Θ φ ∧ IsTwistedLaplacian Θ g o φ ψ)
    {V V' : Set M} (hV : IsOpen V) (hV' : IsOpen V') (hL : IsKernelOn Θ g o B V L)
    (hL' : IsKernelOn Θ g o B V' L') {p q : P.E} (hp : P.proj p ∈ V) (hp' : P.proj p ∈ V')
    (hpq : P.proj p ≠ P.proj q) : L' p q = L p q := by
  classical
  set x := P.proj p with hx
  set y₀ := P.proj q with hy₀
  obtain ⟨U, s, hUV, hxU, hs, hsp⟩ := hsec p (V ∩ V') (hV.inter hV') ⟨hp, hp'⟩
  obtain ⟨W, t, hWV, hyW, ht, htq⟩ := hsec q ((chartAt E₃ y₀).source ∩ {x}ᶜ)
    ((chartAt E₃ y₀).open_source.inter isOpen_compl_singleton)
    ⟨mem_chart_source E₃ y₀, Ne.symm hpq⟩
  have hWy : W ⊆ (chartAt E₃ y₀).source := hWV.trans inter_subset_left
  have : Nonempty P.E := ⟨p⟩
  let sec : M → P.E := fun y => if y ∈ W then t y else Function.invFun P.proj y
  refine eq_of_kernelPairing_eq (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis fun n ψ₀ ξ v => ?_
  have hsur : Function.Surjective P.proj := P.surjective_proj
  have hsec' : ∀ y, P.proj (sec y) = y := fun y => by
    show P.proj (if y ∈ W then t y else Function.invFun P.proj y) = y
    split_ifs with h
    · exact (ht.2.2 y h).1
    · exact Function.invFun_eq (hsur y)
  set a : E₃ [⋀^Fin (n + 1)]→L[ℝ] E := ψ₀ q
  let G₀ : (P.E → P.E → (E₃ × E₃) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) →
      (Fin 1 → M) → (Fin 1 × Fin 3 → E₃) → ℝ := fun K z u =>
    kernelPairing K (fun r => chartForm y₀ a (P.proj r)) p (sec (z 0)) ξ v fun i => u (0, i)
  have hcont : ∀ (K : P.E → P.E → (E₃ × E₃) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) (N : Set M),
      IsKernelOn Θ g o B N K → U ⊆ N →
      ContinuousOn (fun z => G₀ K (fun _ => (extChartAt (𝓡 3) y₀).symm z)
        (configurationChartFrame (fun _ : Fin 1 => y₀) fun _ => (extChartAt (𝓡 3) y₀).symm z))
        ((extChartAt (𝓡 3) y₀).target ∩ (extChartAt (𝓡 3) y₀).symm ⁻¹' W) := by
    intro K N hK hUN
    refine ((continuous_pointPairing a ξ v).comp_continuousOn
      ((hK.smooth U W s t hs ht hUN (x, y₀)).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id : ContinuousOn (fun z : E₃ =>
          (extChartAt (𝓡 3) x x, z)) _) fun z hz => ?_)).congr fun z hz => ?_
    · refine ⟨by rw [extChartAt_prod]; exact ⟨mem_extChartAt_target x, hz.1⟩, ?_⟩
      rw [mem_preimage, extChartAt_prod]
      show (extChartAt (𝓡 3) x).symm (extChartAt (𝓡 3) x x) ∈ U ∧ _ ∈ W ∧
        (extChartAt (𝓡 3) x).symm (extChartAt (𝓡 3) x x) ≠ (extChartAt (𝓡 3) y₀).symm z
      rw [extChartAt_to_inv]
      exact ⟨hxU, hz.2, fun h => (hWV hz.2).2 h.symm⟩
    · have hzW : (extChartAt (𝓡 3) y₀).symm z ∈ W := hz.2
      show kernelPairing K _ p (sec ((extChartAt (𝓡 3) y₀).symm z)) ξ v _ = _
      rw [show sec ((extChartAt (𝓡 3) y₀).symm z) = t ((extChartAt (𝓡 3) y₀).symm z) from
        if_pos hzW, ← hsp]
      refine (kernelPairing_chartForm K s t (hWy hzW) (ht.2.2 _ hzW).1 a ξ v).trans ?_
      rw [extChartAt_prod]
      show pointPairing (Manifold.formInChartB _ _ _
        (extChartAt (𝓡 3) x x, extChartAt (𝓡 3) y₀ ((extChartAt (𝓡 3) y₀).symm z))) a ξ v = _
      rw [(extChartAt (𝓡 3) y₀).right_inv hz.1]
      rfl
  have key := eq_of_isIntegralOverConfigurations_smul (o := o) (F := G₀ L') (F' := G₀ L)
    ht.1 hyW hWy (hcont L' V' hL' fun y hy => (hUV hy).2)
    (hcont L V hL fun y hy => (hUV hy).1) fun f hf hfs => by
      set β : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin (n + 1)]→L[ℝ] E :=
        fun y => f y • chartForm y₀ a y with hβ
      set ψ := sectionExtension I W t β
      have hψ : IsAdjointForm Θ ψ := isAdjointForm_sectionExtension ht (isClosed_tsupport f) hfs
        (isSmoothFormOn_chartForm hf a hWy) fun y _ hy => by
          simp [hβ, image_eq_zero_of_notMem_tsupport hy]
      obtain ⟨φ, hφ, hlap⟩ := hex n ψ hψ
      obtain ⟨η, b, c, d, hη, hrest⟩ := hlap
      have hread : ∀ K : P.E → P.E → (E₃ × E₃) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ),
          (fun (z : Fin 1 → M) (u : Fin 1 × Fin 3 → E₃) =>
            kernelPairing K ψ p (sec (z 0)) ξ v fun i => u (0, i)) =
          fun z u => f (z 0) * G₀ K z u := fun K => by
        funext z u
        refine kernelPairing_smul K (f (z 0)) ?_ ξ v _
        show ψ (sec (z 0)) = f (z 0) • chartForm y₀ a (P.proj (sec (z 0)))
        rw [hsec']
        by_cases hz : z 0 ∈ W
        · rw [show sec (z 0) = t (z 0) from if_pos hz]
          exact sectionForm_sectionExtension ht hz
        · rw [image_eq_zero_of_notMem_tsupport fun h => hz (hfs h), zero_smul]
          exact sectionExtension_of_not_mem (by rwa [hsec'])
      have hlap' : IsTwistedLaplacian Θ g o φ ψ := ⟨η, b, c, d, hη, hrest⟩
      refine ⟨B (η p v) ξ, ?_, ?_⟩
      · rw [← hread L']
        exact hL'.integral n φ ψ η hφ hψ hlap' hη p hp' ξ v sec hsec'
      · rw [← hread L]
        exact hL.integral n φ ψ η hφ hψ hlap' hη p hp ξ v sec hsec'
  have hval : ∀ K : P.E → P.E → (E₃ × E₃) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ),
      G₀ K (fun _ => y₀) (fun r => EuclideanSpace.single r.2 1) =
        kernelPairing K ψ₀ p q ξ v (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := fun K => by
    show kernelPairing K _ p (sec y₀) ξ v _ = _
    rw [show sec y₀ = t y₀ from if_pos hyW, htq]
    refine (kernelPairing_smul (ψ' := ψ₀) K 1 ?_ ξ v _).trans ?_
    · rw [one_smul]
      refine ContinuousAlternatingMap.ext fun w => ?_
      refine Eq.trans ?_ (chartForm_apply (mem_chart_source E₃ y₀) a w)
      show chartForm y₀ a (P.proj q) w = _
      rw [← hy₀]
      refine congrArg _ (funext fun i => ?_)
      exact (tangentCoordChange_self (I := 𝓡 3) (v := w i) (mem_extChartAt_source y₀)).symm
    · rw [one_mul]
      congr 1
      funext i
      simp
  rw [← hval L', ← hval L]
  exact key

/-- **Two propagator kernels agree at every pair of distinct points**, once every smooth form of
positive degree is a twisted Laplacian and parallel sections pass through every point. -/
theorem eq_of_isPropagatorKernel_of_exists
    (hsec : ∀ (p : P.E) (V : Set M), IsOpen V → P.proj p ∈ V → ∃ (U : Set M) (s : M → P.E),
      U ⊆ V ∧ P.proj p ∈ U ∧ IsParallelSection Θ U s ∧ s (P.proj p) = p)
    (hex : ∀ (n : ℕ) (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (n + 1)]→L[ℝ] E),
      IsAdjointForm Θ ψ → ∃ φ, IsAdjointForm Θ φ ∧ IsTwistedLaplacian Θ g o φ ψ)
    (hL : IsPropagatorKernel Θ g o B L) (hL' : IsPropagatorKernel Θ g o B L') {p q : P.E}
    (hpq : P.proj p ≠ P.proj q) : L' p q = L p q :=
  eq_of_isKernelOn_of_exists hsec hex isOpen_univ isOpen_univ (.of_isPropagatorKernel hL)
    (.of_isPropagatorKernel hL') (mem_univ _) (mem_univ _) hpq

end Gauge.AxelrodSinger

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {B : LinearMap.BilinForm ℝ E}
  {L L' : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}

/-- **The propagator kernel is unique off the diagonal**, once every smooth form of positive
degree is a twisted Laplacian. -/
theorem eq_of_isPropagatorKernel
    (hex : ∀ (n : ℕ) (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (n + 1)]→L[ℝ] E),
      IsAdjointForm Θ ψ → ∃ φ, IsAdjointForm Θ φ ∧ IsTwistedLaplacian Θ g o φ ψ)
    (hL : IsPropagatorKernel Θ g o B L) (hL' : IsPropagatorKernel Θ g o B L') {p q : P.E}
    (hpq : P.proj p ≠ P.proj q) : L' p q = L p q :=
  eq_of_isPropagatorKernel_of_exists
    (fun p _ hV hp => exists_isParallelSection Θ p hV hp) hex hL hL' hpq

end Gauge.AxelrodSinger

end
