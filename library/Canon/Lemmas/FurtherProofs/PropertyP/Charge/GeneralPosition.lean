/-
Twisted functions with non-degenerate zeros.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.TwistedExtension
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.MeasureTheory.Function.Jacobian
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.GeneralPosition.Basic

/-!
# Twisted functions in general position

A twisted function is changed near an orbit by a multiple of a bump function, so that its zeros
there become non-degenerate; the other zeros stay non-degenerate.  So every twisted function has a
change with non-degenerate zeros, if its values are in a space with the dimension of the manifold.

## Main definitions

* `FurtherProofs.PropertyP.IsRegularAt I v x`: the point is no degenerate zero of the function.

## Main results

* `FurtherProofs.PropertyP.exists_regular_value`: Sard's theorem for an open set in a chart.
* `FurtherProofs.PropertyP.IsTwist.exists_disjoint_translates_of_finite`: small neighbourhoods of
  finitely many orbits.
* `FurtherProofs.PropertyP.IsTwist.exists_isRegularAt_of_submodule`,
  `FurtherProofs.PropertyP.IsTwist.exists_isRegularAt`: general position on a compact set.
* `FurtherProofs.PropertyP.IsTwist.exists_isRegularAt_eq_compl`: a change with compact support.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Module Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Sard's theorem** for a function on an open set in a chart: there is a regular value in any
subspace with the dimension of the manifold. -/
theorem exists_regular_value [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
    {S : Submodule ℝ ℍ[ℝ]} (hS : finrank ℝ S = finrank ℝ E) {W : Set M} (hW : IsOpen W) {c : M}
    (hWc : W ⊆ (chartAt H c).source) {f : M → ℍ[ℝ]}
    (hf : ∀ x ∈ W, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ f x) :
    ∃ y ∈ S, ∀ x ∈ W, f x = y → Function.Injective (mfderiv I 𝓘(ℝ, ℍ[ℝ]) f x) := by
  borelize E
  let L₀ : S ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hS
  let L : ℍ[ℝ] →L[ℝ] E := L₀.toContinuousLinearMap.comp S.orthogonalProjectionOnto
  set φ := extChartAt I c with hφ
  let T : Set E := φ.target ∩ φ.symm ⁻¹' W
  let g : E → E := fun z => L (f (φ.symm z))
  have hT : IsOpen T :=
    (continuousOn_extChartAt_symm c).isOpen_inter_preimage (isOpen_extChartAt_target c) hW
  have hg : ∀ z ∈ T, ContDiffAt ℝ ∞ g z := fun z hz =>
    L.contDiff.contDiffAt.comp z (contMDiffAt_iff_contDiffAt.1 ((hf _ hz.2).comp z
      ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) c).contMDiffAt
        ((isOpen_extChartAt_target c).mem_nhds hz.1))))
  have hnull : Measure.addHaar (g '' {z ∈ T | (fderiv ℝ g z).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _ (fun z hz =>
      ((hg z hz.1).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) fun z hz => hz.2
  obtain ⟨y, hy⟩ : ∃ y, y ∉ g '' {z ∈ T | (fderiv ℝ g z).det = 0} := by
    by_contra! h
    exact (isOpen_univ.measure_pos Measure.addHaar univ_nonempty).ne'
      (measure_mono_null (fun y _ => h y) hnull)
  have hLy : L (L₀.symm y) = y := by
    simp [L]
  refine ⟨L₀.symm y, (L₀.symm y).2, fun x hx hxy => ?_⟩
  have hxc : x ∈ φ.source := by rw [hφ, extChartAt_source]; exact hWc hx
  have hinv : φ.symm (φ x) = x := φ.left_inv hxc
  have hxT : φ x ∈ T := ⟨φ.map_source hxc, show φ.symm (φ x) ∈ W by rwa [hinv]⟩
  have hd : (fderiv ℝ g (φ x)).det ≠ 0 := fun h0 => hy ⟨φ x, ⟨hxT, h0⟩, by
    simp only [g, hinv, hxy, hLy]⟩
  have hinj : Function.Injective (fderiv ℝ g (φ x)) :=
    ((fderiv ℝ g (φ x)).toContinuousLinearEquivOfDetNeZero hd).injective
  have hφx : MDifferentiableAt I 𝓘(ℝ, E) φ x := mdifferentiableAt_extChartAt (by
    rwa [← extChartAt_source I])
  have h1 : (fun z => L (f z)) =ᶠ[𝓝 x] g ∘ φ := by
    filter_upwards [(isOpen_extChartAt_source (I := I) c).mem_nhds hxc] with z hz
    simp only [g, Function.comp_apply, φ.left_inv hz]
  have h2 := (mfderiv_comp x ((hg _ hxT).differentiableAt (by simp)).mdifferentiableAt
    hφx).symm.trans h1.mfderiv_eq.symm
  have h3 := mfderiv_comp x L.differentiableAt.mdifferentiableAt
    ((hf x hx).mdifferentiableAt (by simp))
  have h4 := (isInvertible_mfderiv_extChartAt hxc).injective
  rw [mfderiv_eq_fderiv] at h2
  have h5 : Function.Injective (mfderiv I 𝓘(ℝ, E) (fun z => L (f z)) x) := by
    rw [← h2]
    exact hinj.comp h4
  intro v w hvw
  refine h5 ?_
  have h6 := fun u => DFunLike.congr_fun h3 u
  exact (h6 v).trans ((congrArg (mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, E) L (f x))
    hvw).trans (h6 w).symm)

section Twist

variable {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {v : M → ℍ[ℝ]}

/-- Non-degenerate zeros of twisted functions come in orbits. -/
theorem IsTwist.isRegularAt_of_smul (h : IsTwist e q) (hv : IsTwisted q v)
    (hd : MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) v) {g : G} {x : M} (hx : IsRegularAt I v (g • x)) :
    IsRegularAt I v x := by
  intro h0
  have hm : ∀ (g : G) (z : M), MDifferentiableAt I I (fun y : M => g • y) z := fun g z =>
    (h.contMDiff_smul g z).mdifferentiableAt (by simp)
  let C : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (q g) (q g)⁻¹
  have h1 : v ∘ (fun y => g • y) = C ∘ v := funext fun y => by
    simp only [Function.comp_apply, hv g y, C, ContinuousLinearMap.mulLeftRight_apply]
  have h2 := mfderiv_comp x (hd (g • x)) (hm g x)
  rw [h1, mfderiv_comp x C.differentiableAt.mdifferentiableAt (hd x)] at h2
  have h3 : Function.Injective (mfderiv I I (fun y : M => g • y) x) := by
    have h4 := mfderiv_comp x (hm g⁻¹ (g • x)) (hm g x)
    rw [show (fun y : M => g⁻¹ • y) ∘ (fun y => g • y) = id from
      funext fun y => inv_smul_smul g y, mfderiv_id] at h4
    exact Function.LeftInverse.injective (g := mfderiv I I (fun y : M => g⁻¹ • y) (g • x))
      fun w => (DFunLike.congr_fun h4 w).symm
  have h5 : Function.Injective (mfderiv I 𝓘(ℝ, ℍ[ℝ]) v (g • x)) := hx (by rw [hv g x, h0]; simp)
  exact fun a b hab => h3 (h5 ((DFunLike.congr_fun h2 a).symm.trans
    ((congrArg (mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) C (v x)) hab).trans (DFunLike.congr_fun h2 b))))

/-- **Functions with support in a small open set extend to twisted functions**, which vanish away
from the translates of the support. -/
theorem IsTwist.exists_isTwisted_of_support [Finite G] (h : IsTwist e q) {V C : Set M}
    (hVo : IsOpen V) (hV : ∀ g : G, ∀ y ∈ V, g • y ∈ V → g = 1) (hC : IsClosed C) (hCV : C ⊆ V)
    {s : M → ℍ[ℝ]} (hs : ∀ x ∈ V, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ s x) (hsC : ∀ x ∈ V \ C, s x = 0) :
    ∃ F : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ F ∧ IsTwisted q F ∧ (∀ x ∈ V, F x = s x) ∧
      ∀ x, (∀ g : G, g • x ∉ C) → F =ᶠ[𝓝 x] 0 := by
  classical
  have := Fintype.ofFinite G
  let t : M → ℍ[ℝ] := C.indicator s
  have htV : ∀ x ∈ V, t x = s x := fun x hx => by
    by_cases hxC : x ∈ C
    · exact indicator_of_mem hxC s
    · exact (indicator_of_notMem hxC s).trans (hsC x ⟨hx, hxC⟩).symm
  have ht : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ t := fun x => by
    by_cases hx : x ∈ V
    · refine (hs x hx).congr_of_eventuallyEq ?_
      filter_upwards [hVo.mem_nhds hx] with z hz using htV z hz
    · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isOpen_compl.mem_nhds fun hxC => hx (hCV hxC)] with z hz
      exact indicator_of_notMem hz s
  refine ⟨fun x => ∑ g : G, (q g)⁻¹ * t (g • x) * q g, contMDiff_finsetSum fun g _ =>
    (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (q g)⁻¹ (q g)).contMDiff.comp
      (ht.comp (h.contMDiff_smul g)), fun k x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight k) _ _ fun g => ?_
    rw [Equiv.coe_mulRight, mul_smul]
    have h1 := h.ne_zero g
    have h2 := h.ne_zero k
    rcases h.mul g k with h3 | h3 <;> rw [h3] <;> simp [mul_assoc, h2]
  · have h1 : q 1 = 1 ∨ q 1 = -1 := by
      rcases h.mul 1 1 with h2 | h2 <;> rw [one_mul] at h2
      · exact Or.inl (mul_left_cancel₀ (h.ne_zero 1) (h2.symm.trans (mul_one _).symm))
      · exact Or.inr (mul_left_cancel₀ (h.ne_zero 1) (by rw [mul_neg_one, neg_eq_iff_eq_neg.2 h2]))
    refine (Finset.sum_eq_single 1 (fun g _ hg => ?_) fun h2 => (h2 (Finset.mem_univ _)).elim).trans
      ?_
    · rw [show t (g • x) = 0 from indicator_of_notMem (fun h2 => hg (hV g x hx (hCV h2))) s,
        mul_zero, zero_mul]
    · rw [one_smul, htV x hx]
      rcases h1 with h1 | h1 <;> simp [h1]
  · have h1 : ∀ᶠ z in 𝓝 x, ∀ g : G, g • z ∉ C := eventually_all.2 fun g =>
      (h.contMDiff_smul g).continuous.continuousAt.eventually (hC.isOpen_compl.mem_nhds (hx g))
    filter_upwards [h1] with z hz
    exact Finset.sum_eq_zero fun g _ => by
      rw [show t (g • z) = 0 from indicator_of_notMem (hz g) s, mul_zero, zero_mul]

/-- **Small neighbourhoods of finitely many orbits**: an open set which contains a point of each of
the given finitely many orbits, with disjoint translates. -/
theorem IsTwist.exists_disjoint_translates_of_finite [T2Space M] [Finite G] (h : IsTwist e q)
    {Z : Set M} (hZ : Z.Finite) :
    ∃ V : Set M, IsOpen V ∧ (∀ x ∈ Z, ∃ g : G, g • x ∈ V) ∧
      ∀ g : G, ∀ x ∈ V, g • x ∈ V → g = 1 := by
  set Z' : Set M := ⋃ g : G, (fun x => g • x) '' Z with hZ'
  have hmem : ∀ (g : G), ∀ x ∈ Z, g • x ∈ Z' := fun g x hx => mem_iUnion.2 ⟨g, x, hx, rfl⟩
  obtain ⟨U, hU, hd⟩ := (Set.finite_iUnion fun g : G => hZ.image fun x => g • x).t2_separation
  have hsep : ∀ x ∈ Z', ∀ y ∈ Z', ∀ z ∈ U x, z ∈ U y → x = y := fun x hx y hy z hzx hzy => by
    by_contra hxy
    exact disjoint_left.1 (hd hx hy hxy) hzx hzy
  -- a point of every orbit
  let r : M → M := fun x => (Quotient.mk (MulAction.orbitRel G M) x).out
  have hr : ∀ x, ∃ g : G, g • x = r x := fun x =>
    MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel G M) x)
  have hrr : ∀ (g : G) (x y : M), g • r x = r y → g • r x = r x := fun g x y hxy => by
    have h1 : (Quotient.mk (MulAction.orbitRel G M) (r x)) =
        Quotient.mk (MulAction.orbitRel G M) (r y) :=
      (Quotient.sound (s := MulAction.orbitRel G M)
        (MulAction.orbitRel_apply.2 ⟨g, hxy⟩ : MulAction.orbitRel G M (r y) (r x))).symm
    simp only [r, Quotient.out_eq] at h1 hxy ⊢
    rw [hxy, h1]
  refine ⟨⋃ x ∈ Z, ⋂ g : G, (fun y => g • y) ⁻¹' U (g • r x), isOpen_biUnion fun x _ =>
    isOpen_iInter_of_finite fun g => (hU _).2.preimage (h.contMDiff_smul g).continuous,
    fun x hx => ?_, fun g y hy hgy => ?_⟩
  · obtain ⟨g, hg⟩ := hr x
    exact ⟨g, mem_iUnion₂.2 ⟨x, hx, mem_iInter.2 fun k => by
      rw [hg]
      exact (hU _).1⟩⟩
  · obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨x', hx', hgy⟩ := mem_iUnion₂.1 hgy
    have h1 := mem_iInter.1 hy g
    have h2 := mem_iInter.1 hgy 1
    simp only [mem_preimage, one_smul] at h1 h2
    obtain ⟨k, hk⟩ := hr x
    obtain ⟨k', hk'⟩ := hr x'
    refine h.eq_one_of_smul_eq g (r x) (hrr g x x' (hsep _ ?_ _ ?_ _ h1 h2))
    · rw [← hk, smul_smul]
      exact hmem _ x hx
    · rw [← hk']
      exact hmem _ x' hx'

/-- **Twisted functions get non-degenerate zeros near an orbit** by a change near it. -/
theorem IsTwist.exists_isRegularAt_near [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
    [T2Space M] [Finite G] (h : IsTwist e q) {S : Submodule ℝ ℍ[ℝ]}
    (hS : finrank ℝ S = finrank ℝ E) (hqS : ∀ g, ∀ z ∈ S, q g * z * (q g)⁻¹ ∈ S) {O : Set M}
    {x₀ : M} (hO : O ∈ 𝓝 x₀) :
    ∃ N ∈ 𝓝 x₀, ∀ v : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v → IsTwisted q v →
      ∃ w : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w ∧ IsTwisted q w ∧ (∀ x, v x - w x ∈ S) ∧
        (∀ x, (∀ g : G, g • x ∉ O) → w x = v x) ∧ (∀ x ∈ N, IsRegularAt I w x) ∧
          ∀ x, IsRegularAt I v x → IsRegularAt I w x := by
  obtain ⟨V, hVO, hVo, hxV, hV⟩ := exists_disjoint_translates h hO
  obtain ⟨β, -, hβV⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.1
    (hVo.mem_nhds hxV)
  refine ⟨Function.support β, β.support_mem_nhds, fun v hv hvt => ?_⟩
  have hβ : ContMDiff I 𝓘(ℝ) ∞ β := β.contMDiff
  have hvd : ∀ x, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) v x := fun x => (hv x).mdifferentiableAt (by simp)
  have hβd : ∀ x, MDifferentiableAt I 𝓘(ℝ) β x := fun x => (hβ x).mdifferentiableAt (by simp)
  -- a regular value of the quotient by the square of the bump function
  obtain ⟨y, hyS, hy⟩ := exists_regular_value (I := I) hS β.isOpen_support β.support_subset_source
    (f := fun x => (β x)⁻¹ • (β x)⁻¹ • v x) fun x hx =>
      ((hβ x).inv₀ hx).smul (((hβ x).inv₀ hx).smul (hv x))
  -- the change
  let s : M → ℍ[ℝ] := fun x => β x • β x • y
  have hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s := hβ.smul (hβ.smul contMDiff_const)
  obtain ⟨F, hFs, hFt, hFV, hF0⟩ := h.exists_isTwisted_of_support hVo hV (isClosed_tsupport β) hβV
    (fun x _ => hs x) fun x hx => by simp [s, image_eq_zero_of_notMem_tsupport hx.2]
  have hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => v x - F x := hv.sub hFs
  have hwt : IsTwisted q fun x => v x - F x := hvt.sub hFt
  have hwV : ∀ x ∈ V, (fun x => v x - F x) =ᶠ[𝓝 x] fun z => v z - s z := fun x hx => by
    filter_upwards [hVo.mem_nhds hx] with z hz
    rw [hFV z hz]
  -- derivatives along a vector
  let D : E → Unit → (x : M) → TangentSpace I x := fun u _ _ => u
  have hinj : ∀ {f : M → ℍ[ℝ]} {x : M}, Function.Injective (mfderiv I 𝓘(ℝ, ℍ[ℝ]) f x) ↔
      ∀ u : E, frameDeriv (D u) () f x = 0 → u = 0 := fun {f x} =>
    injective_iff_map_eq_zero (mfderiv I 𝓘(ℝ, ℍ[ℝ]) f x)
  have hsub : ∀ (x : M) (u : E) (f g : M → ℍ[ℝ]), ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ f x →
      ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ g x → frameDeriv (D u) () (fun z => f z - g z) x =
        frameDeriv (D u) () f x - frameDeriv (D u) () g x := fun x u f g hf hg =>
    congrArg (fun L : TangentSpace I x →L[ℝ] ℍ[ℝ] => L u)
      ((hf.mdifferentiableAt (by simp)).hasMFDerivAt.sub
        (hg.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have hsm : ∀ (x : M) (u : E) (f : M → ℍ[ℝ]), ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ f x →
      frameDeriv (D u) () (fun z => β z • f z) x =
        β x • frameDeriv (D u) () f x + frameDeriv (D u) () β x • f x := fun x u f hf =>
    frameDeriv_fun_smul _ () (hβd x) (hf.mdifferentiableAt (by simp))
  have hregV : ∀ x ∈ V, (β x = 0 → IsRegularAt I v x) →
      IsRegularAt I (fun x => v x - F x) x := fun x hx hx0 => by
    refine IsRegularAt.congr (v := fun z => v z - s z) (fun h0 => hinj.2 fun u hu => ?_) (hwV x hx)
    rw [sub_eq_zero] at h0
    by_cases hb : β x = 0
    · have h1 : frameDeriv (D u) () s x = 0 := by
        rw [hsm x u (fun z => β z • y) ((hβ x).smul contMDiffAt_const), hb, zero_smul, zero_smul,
          smul_zero, add_zero]
      rw [hsub x u v s (hv x) (hs x), h1, sub_zero] at hu
      exact hinj.1 (hx0 hb (by simpa [s, hb] using h0)) u hu
    · let f : M → ℍ[ℝ] := fun x => (β x)⁻¹ • (β x)⁻¹ • v x
      have hf : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ f x :=
        ((hβ x).inv₀ hb).smul (((hβ x).inv₀ hb).smul (hv x))
      have hfy : f x = y := by
        simp only [f, inv_smul_eq_iff₀ hb]
        exact h0
      have h1 : (fun z => v z - s z) =ᶠ[𝓝 x] fun z => β z • β z • (f z - y) := by
        filter_upwards [β.isOpen_support.mem_nhds hb] with z hz
        simp only [f, s, smul_sub, smul_inv_smul₀ (show β z ≠ 0 from hz)]
      have h2 : frameDeriv (D u) () (fun z => v z - s z) x =
          frameDeriv (D u) () (fun z => β z • β z • (f z - y)) x :=
        congrArg (fun L : E →L[ℝ] ℍ[ℝ] => L u) h1.mfderiv_eq
      rw [hu, hsm x u (fun z => β z • (f z - y)) ((hβ x).smul (hf.sub contMDiffAt_const)),
        hsm x u (fun z => f z - y) (hf.sub contMDiffAt_const), hfy, sub_self, smul_zero, smul_zero,
        add_zero, smul_zero, add_zero, eq_comm, smul_eq_zero_iff_right hb,
        smul_eq_zero_iff_right hb, hsub x u f _ hf contMDiffAt_const, frameDeriv_fun_const,
        sub_zero] at h2
      exact hinj.1 (hy x hb hfy) u h2
  have hFS : ∀ x, F x ∈ S := fun x => by
    by_cases h1 : ∃ g : G, g • x ∈ V
    · obtain ⟨g, hg⟩ := h1
      rw [← inv_smul_smul g x, hFt, hFV _ hg]
      exact hqS _ _ (S.smul_mem _ (S.smul_mem _ hyS))
    · rw [(hF0 x fun g hg => h1 ⟨g, hβV hg⟩).eq_of_nhds]
      exact S.zero_mem
  refine ⟨_, hw, hwt, fun x => by rw [sub_sub_cancel]; exact hFS x, fun x hx => ?_,
    fun x hx => hregV x (hβV (subset_tsupport _ hx)) fun h0 => (hx h0).elim, fun x hx => ?_⟩
  · rw [(hF0 x fun g hg => hx g (hVO (hβV hg))).eq_of_nhds, Pi.zero_apply, sub_zero]
  · by_cases h1 : ∃ g : G, g • x ∈ V
    · obtain ⟨g, hg⟩ := h1
      refine h.isRegularAt_of_smul hwt (hw.mdifferentiable (by simp)) (g := g)
        (hregV _ hg fun _ => ?_)
      exact h.isRegularAt_of_smul hvt (hv.mdifferentiable (by simp)) (g := g⁻¹)
        (by rwa [inv_smul_smul])
    · refine hx.congr ?_
      filter_upwards [hF0 x fun g hg => h1 ⟨g, hβV hg⟩] with z hz
      rw [hz, Pi.zero_apply, sub_zero]

/-- **General position in a subspace**: a twisted function has a change by a function with values in
a subspace with the dimension of the manifold, such that the zeros near a given compact set are not
degenerate. -/
theorem IsTwist.exists_isRegularAt_of_submodule [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [Finite G] (h : IsTwist e q) {S : Submodule ℝ ℍ[ℝ]}
    (hS : finrank ℝ S = finrank ℝ E) (hqS : ∀ g, ∀ z ∈ S, q g * z * (q g)⁻¹ ∈ S) {K O : Set M}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hOG : ∀ (g : G), ∀ x, g • x ∈ O → x ∈ O)
    (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hvt : IsTwisted q v) (hvK : ∀ x ∉ K, IsRegularAt I v x) :
    ∃ w : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w ∧ IsTwisted q w ∧ (∀ x, v x - w x ∈ S) ∧
      (∀ x ∉ O, w x = v x) ∧ ∀ x, IsRegularAt I w x := by
  choose! N hN hw using fun x (hx : x ∈ K) =>
    h.exists_isRegularAt_near hS hqS (hO.mem_nhds (hKO hx))
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover N hN
  have key : ∀ s : Finset M, (∀ x ∈ s, x ∈ K) → ∃ w : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w ∧
      IsTwisted q w ∧ (∀ x, v x - w x ∈ S) ∧ (∀ x ∉ O, w x = v x) ∧
        (∀ y ∈ s, ∀ x ∈ N y, IsRegularAt I w x) ∧ ∀ x, IsRegularAt I v x → IsRegularAt I w x := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨v, hv, hvt, fun x => by simp, fun _ _ => rfl, by simp, fun _ => id⟩
    | insert a s _ ih =>
      intro hs
      obtain ⟨w, h1, h2, h0, h3, h4, h5⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
      obtain ⟨w', h1', h2', h0', h3', h4', h5'⟩ :=
        hw a (hs a (Finset.mem_insert_self a s)) w h1 h2
      refine ⟨w', h1', h2', fun x => sub_add_sub_cancel (v x) (w x) (w' x) ▸
        S.add_mem (h0 x) (h0' x), fun x hx => (h3' x fun g hg => hx (hOG g x hg)).trans (h3 x hx),
        fun y hy x hx => ?_, fun x hx => h5' x (h5 x hx)⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact h4' x hx
      · exact h5' x (h4 y hy x hx)
  obtain ⟨w, h1, h2, h0, h3, h4, h5⟩ := key t htK
  refine ⟨w, h1, h2, h0, h3, fun x => ?_⟩
  by_cases hx : x ∈ K
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hKt hx)
    exact h4 y hy x hxy
  · exact h5 x (hvK x hx)

/-- **General position**: a twisted function on a four-manifold has a change with non-degenerate
zeros near a given compact set. -/
theorem IsTwist.exists_isRegularAt [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
    [T2Space M] [Finite G] (h : IsTwist e q) (hE : finrank ℝ E = 4) {K O : Set M}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hOG : ∀ (g : G), ∀ x, g • x ∈ O → x ∈ O)
    (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hvt : IsTwisted q v) (hvK : ∀ x ∉ K, IsRegularAt I v x) :
    ∃ w : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w ∧ IsTwisted q w ∧ (∀ x ∉ O, w x = v x) ∧
      ∀ x, IsRegularAt I w x := by
  obtain ⟨w, h1, h2, -, h3, h4⟩ := h.exists_isRegularAt_of_submodule (S := ⊤)
    (by rw [finrank_top, Quaternion.finrank_eq_four, hE]) (fun _ _ _ => Submodule.mem_top) hK hO hKO
    hOG hv hvt hvK
  exact ⟨w, h1, h2, h3, h4⟩

/-- **General position without a given set**: a twisted function on a four-manifold which has no
zeros outside a compact set has a change with compact support and non-degenerate zeros. -/
theorem IsTwist.exists_isRegularAt_eq_compl [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [Finite G] (h : IsTwist e q) (hE : finrank ℝ E = 4)
    (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hvt : IsTwisted q v) {K : Set M} (hK : IsCompact K)
    (hvK : ∀ x ∉ K, v x ≠ 0) :
    ∃ (w : M → ℍ[ℝ]) (L : Set M), ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w ∧ IsTwisted q w ∧ IsCompact L ∧
      K ⊆ L ∧ (∀ x ∉ L, w x = v x) ∧ ∀ x, IsRegularAt I w x := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  let O : Set M := ⋃ g : G, (fun x => g • x) ⁻¹' interior K'
  have hO : IsOpen O := isOpen_iUnion fun g =>
    isOpen_interior.preimage (h.contMDiff_smul g).continuous
  have hKO : K ⊆ O := fun x hx => mem_iUnion.2 ⟨1, by simpa using hKK' hx⟩
  have hOL : O ⊆ ⋃ g : G, (fun x => g • x) '' K' := fun x hx => by
    obtain ⟨g, hg⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨g⁻¹, g • x, interior_subset hg, inv_smul_smul g x⟩
  obtain ⟨w, hw, hwt, hwO, hwr⟩ := h.exists_isRegularAt hE hK hO hKO (fun g x hx => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨k * g, by simpa [mul_smul] using hk⟩) hv hvt fun x hx h0 =>
      (hvK x hx h0).elim
  exact ⟨w, _, hw, hwt, isCompact_iUnion fun g => hK'.image (h.contMDiff_smul g).continuous,
    hKO.trans hOL, fun x hx => hwO x fun h1 => hx (hOL h1), hwr⟩

end Twist

end FurtherProofs.PropertyP
