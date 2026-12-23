import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.NonemptyFibres
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Kahler
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.AmbientRegion
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.CoreRegion
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ClusterTangents
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.NormalPair

/-!
# The core of the two sphere bundles

Over three close points the two sphere bundles over submanifolds of a fibre of the smaller slice
meet in the core alone.  Near it there are two normal coordinates, whose product is real on the
sphere bundles.

## Main results

* `SeidelSmith.IsClusterRegion.exists_isCore`: the core.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function HeegaardFloer Manifold Matrix
  FurtherProofs.SeidelSmith Set SymplecticKhovanov
open scoped ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

variable {n : ℕ} {i : Fin n} {B C : Matrix (Fin 2) (Fin 2) ℂ} {ε η : ℝ} {O : Set (Slice (n + 1))}
  {S T : Set (Slice n)} {G : Slice (n + 1) → Slice n × Matrix (Fin 2) (Fin 2) ℂ}

/-- The derivative of a product at a zero of one factor. -/
theorem fderiv_smul_of_eq_zero {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {f : E → V} {g : E → ℂ} {y : E}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (w : E) :
    (f y = 0 → fderiv ℝ (fun y => g y • f y) y w = g y • fderiv ℝ f y w) ∧
      (g y = 0 → fderiv ℝ (fun y => g y • f y) y w = fderiv ℝ g y w • f y) := by
  rw [fderiv_fun_smul hg hf]
  exact ⟨fun h0 => by simp [h0], fun h0 => by simp [h0]⟩

/-- The derivative of the trace of a product with a fixed matrix. -/
theorem hasFDerivAt_trace_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix (Fin 2) (Fin 2) ℂ} {y : E} (hf : DifferentiableAt ℝ f y)
    (C : Matrix (Fin 2) (Fin 2) ℂ) : DifferentiableAt ℝ (fun y => (f y * C).trace) y ∧
      ∀ w, fderiv ℝ (fun y => (f y * C).trace) y w = (fderiv ℝ f y w * C).trace := by
  let Λ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ := ((Matrix.traceLinearMap (Fin 2) ℝ ℂ).comp
    (LinearMap.mulRight ℝ C)).toContinuousLinearMap
  have h : HasFDerivAt (fun y => (f y * C).trace) (Λ.comp (fderiv ℝ f y)) y :=
    Λ.hasFDerivAt.comp y hf.hasFDerivAt
  exact ⟨h.differentiableAt, fun w => DFunLike.congr_fun h.fderiv w⟩

/-- **The product of the normal coordinates is definite** on the tangent vectors of the sphere
bundles. -/
theorem IsClusterRegion.fderiv_normalPair_eq_zero (h : IsClusterRegion i O G)
    (hi : Injective (withPoint i 0)) (hη : 0 < η)
    (hη' : ∀ k, withPoint i 0 k ≠ η ∧ withPoint i 0 k ≠ -η) (hS : S ⊆ fibre n (withPoint i 0))
    (hε : ε ≠ 0) (hK : LiesInRegion i O G ε η S) {Q : Slice n} (hQ : Q ∈ S)
    (hBC : (coreProjection i Q * B * (1 - coreProjection i Q) * C).trace ≠ 0) {y₀ w : Slice (n + 1)}
    (hy₀ : y₀ = clusterCore i η Q) (hw : w ∈ tangent (clusterSphere i ε η S) y₀)
    (h0 : (fderiv ℝ (fun y => normalPair i B C (G y)) y₀ w).1 *
      (fderiv ℝ (fun y => normalPair i B C (G y)) y₀ w).2 = 0) :
    fderiv ℝ (fun y => normalPair i B C (G y)) y₀ w = 0 := by
  subst hy₀
  have hyK := clusterCore_mem (i := i) ε hη.le hQ
  have hO := (hK _ hyK).1
  have hG := h.apply_clusterCore hi hη.ne' hη' (hS hQ) hO
  have hGd : DifferentiableAt ℝ G (clusterCore i η Q) :=
    (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hO)).differentiableAt (by simp)
  obtain ⟨-, hw', -⟩ := h.fderiv_of_mem_tangent hi hη hη' hS hK hQ hw
  obtain ⟨hP₀, hP₀'⟩ := coreProjection_spec hi (hS hQ)
  have hP₁ := mul_self_of_trace_eq_one hP₀ hP₀'
  set y₀ := clusterCore i η Q
  have hP : DifferentiableAt ℝ (fun y => coreProjection i (G y).1) y₀ :=
    (((contDiff_coreProjection i).differentiable (by simp) _).restrictScalars ℝ).comp y₀ hGd.fst
  have hR := (differentiableAt_const (1 : Matrix (Fin 2) (Fin 2) ℂ)).sub hP
  have hU : DifferentiableAt ℝ (upperBlock i G) y₀ := (hP.mul hGd.snd).mul hR
  have hL : DifferentiableAt ℝ (lowerBlock i G) y₀ := (hR.mul hGd.snd).mul hP
  have hU0 : upperBlock i G y₀ = 0 := by
    simp [upperBlock, hG, hP₁, mul_one_sub_self hP₁]
  have hL0 : lowerBlock i G y₀ = 0 := by
    simp [lowerBlock, hG, one_sub_mul_self hP₁]
  obtain ⟨hUs, hUs'⟩ := hasFDerivAt_trace_mul hU C
  obtain ⟨hLs, hLs'⟩ := hasFDerivAt_trace_mul hL B
  have hβ : DifferentiableAt ℝ
      (fun y => coreProjection i (G y).1 * B * (1 - coreProjection i (G y).1)) y₀ :=
    (hP.mul (differentiableAt_const B)).mul hR
  have hγ : DifferentiableAt ℝ
      (fun y => (1 - coreProjection i (G y).1) * C * coreProjection i (G y).1) y₀ :=
    (hR.mul (differentiableAt_const C)).mul hP
  have hτ := (hasFDerivAt_trace_mul hβ C).1
  have he : DifferentiableAt ℝ (fun y => (coreProjection i (G y).1 * (G y).2).trace) y₀ :=
    ((contDiff_trace.differentiable (by simp) _).restrictScalars ℝ).comp y₀ (hP.mul hGd.snd)
  have he0 : (coreProjection i (G y₀).1 * (G y₀).2).trace ≠ 0 := by
    simp [hG, hP₁, hP₀, hη.ne']
  have hτ0 : (coreProjection i (G y₀).1 * B * (1 - coreProjection i (G y₀).1) * C).trace ≠ 0 := by
    rwa [hG]
  -- the mixed blocks are multiples of fixed ones
  have h1 : (upperBlock i G y₀ * C).trace = 0 := by rw [hU0]; simp
  have h2 : (lowerBlock i G y₀ * B).trace = 0 := by rw [hL0]; simp
  have h3 := fderiv_apply_eq_of_eqOn (hτ.fun_smul hU) (hUs.fun_smul hβ) (fun y hy => by
    obtain ⟨h4, h5⟩ := coreProjection_spec hi (hS (hK y hy).2.1)
    exact smul_upper_block h4 h5 B C _) hyK hw
  have h4 := fderiv_apply_eq_of_eqOn (hτ.fun_smul hL) (hLs.fun_smul hγ) (fun y hy => by
    obtain ⟨h4, h5⟩ := coreProjection_spec hi (hS (hK y hy).2.1)
    exact smul_lower_block h4 h5 B C _) hyK hw
  rw [(fderiv_smul_of_eq_zero hU hτ w).1 hU0, (fderiv_smul_of_eq_zero hβ hUs w).2 h1, hUs' w] at h3
  rw [(fderiv_smul_of_eq_zero hL hτ w).1 hL0, (fderiv_smul_of_eq_zero hγ hLs w).2 h2, hLs' w] at h4
  have hz : fderiv ℝ (fun y => normalPair i B C (G y)) y₀ w =
      ((coreProjection i (G y₀).1 * (G y₀).2).trace⁻¹ • (fderiv ℝ (upperBlock i G) y₀ w * C).trace,
        (coreProjection i (G y₀).1 * B * (1 - coreProjection i (G y₀).1) * C).trace⁻¹ •
          (fderiv ℝ (lowerBlock i G) y₀ w * B).trace) := by
    rw [← hUs' w, ← hLs' w, ← (fderiv_smul_of_eq_zero hUs (he.fun_inv he0) w).1 h1,
      ← (fderiv_smul_of_eq_zero hLs (hτ.fun_inv hτ0) w).1 h2]
    have h5 : (fun y => normalPair i B C (G y)) = fun y =>
        ((coreProjection i (G y).1 * (G y).2).trace⁻¹ • (upperBlock i G y * C).trace,
        (coreProjection i (G y).1 * B * (1 - coreProjection i (G y).1) * C).trace⁻¹ •
          (lowerBlock i G y * B).trace) := funext fun y =>
      Prod.ext (div_eq_inv_mul _ _) (div_eq_inv_mul _ _)
    rw [h5, ((he.fun_inv he0).fun_smul hUs).fderiv_prodMk ((hτ.fun_inv hτ0).fun_smul hLs)]
    rfl
  have hU1 : fderiv ℝ (upperBlock i G) y₀ w = 0 := by
    rw [hz] at h0
    rcases mul_eq_zero.1 h0 with h5 | h5
    · rw [(smul_eq_zero.1 h5).resolve_left (inv_ne_zero he0), zero_smul] at h3
      exact (smul_eq_zero.1 h3).resolve_left hτ0
    · rw [(smul_eq_zero.1 h5).resolve_left (inv_ne_zero hτ0), zero_smul] at h4
      have h6 := (smul_eq_zero_iff_right hε).1
        (hw'.symm.trans ((smul_eq_zero.1 h4).resolve_left hτ0))
      exact eq_zero_of_blockAdjoint_mul_self (by rw [h6, Matrix.zero_mul])
  rw [hz, hw', hU1]
  simp [blockAdjoint]

/-- **The core** of the two sphere bundles. -/
theorem IsClusterRegion.exists_isCore (h : IsClusterRegion i O G) (hi : Injective (withPoint i 0))
    (hη : 0 < η) (hη' : ∀ k, withPoint i 0 k ≠ η ∧ withPoint i 0 k ≠ -η)
    (hS : S ⊆ fibre n (withPoint i 0)) (hKS : LiesInRegion i O G 1 η S)
    (hKT : LiesInRegion i O G (-1) η T) {Z X : Type*}
    [TopologicalSpace Z] [ChartedSpace (Fin (2 * n) → ℂ) Z] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ Z]
    [TopologicalSpace X] [ChartedSpace (Fin (2 * (n + 1)) → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin (2 * (n + 1)) → ℂ) ∞ X] {ι' : Z → Slice n}
    (hι' : IsKahlerEmbedding (d := 2 * n) ι') (hr' : range ι' = fibre n (withPoint i 0))
    {ι : X → Slice (n + 1)} (hι : IsKahlerEmbedding (d := 2 * (n + 1)) ι)
    (hr : range ι = fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ))) :
    ∃ (j : C(Z, X)) (π : X → Z), (∀ ζ, ι (j ζ) = clusterCore i η (ι' ζ)) ∧
      (∀ x, ι x ∈ O → ι' (π x) = (G (ι x)).1) ∧
      IsCore (2 * n) (2 * (n + 1)) j π (fun x => blockValue i (G (ι x))) (ι ⁻¹' O)
        (ι ⁻¹' clusterSphere i 1 η S) (ι ⁻¹' clusterSphere i (-1) η T) := by
  have hn : 1 ≤ n := by have := i.2; omega
  have hz : ∀ ζ, ι' ζ ∈ fibre n (withPoint i 0) := fun ζ => hr' ▸ mem_range_self ζ
  have hx : ∀ x, ι x ∈ fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) :=
    fun x => hr ▸ mem_range_self x
  obtain ⟨j, hj, hjs, hjJ⟩ := exists_coreMap hi hη.ne' (fun k => (hη' k).1) hι' hr' hι hr
  obtain ⟨π, hπ⟩ : ∃ π : X → Z, ∀ x, ι x ∈ O → ι' (π x) = (G (ι x)).1 := by
    obtain ⟨Q, hQ⟩ := nonempty_fibre hn (withPoint i 0)
    obtain ⟨ζ, -⟩ : Q ∈ range ι' := hr' ▸ hQ
    have : ∀ x, ∃ ζ', ι x ∈ O → ι' ζ' = (G (ι x)).1 := fun x => by
      by_cases hxO : ι x ∈ O
      · obtain ⟨ζ', h1⟩ : (G (ι x)).1 ∈ range ι' := hr' ▸ h.mem_fibre η _ ⟨hxO, hx x⟩
        exact ⟨ζ', fun _ => h1⟩
      · exact ⟨ζ, fun h => absurd h hxO⟩
    exact ⟨fun x => (this x).choose, fun x => (this x).choose_spec⟩
  have hG : ∀ {x}, ι x ∈ O → (G (ι x)).1 ∈ fibre n (withPoint i 0) := fun {x} hxO =>
    h.mem_fibre η _ ⟨hxO, hx x⟩
  have hP : ∀ {x}, ι x ∈ O → (coreProjection i (G (ι x)).1).trace = 1 ∧
      coreProjection i (G (ι x)).1 * coreProjection i (G (ι x)).1 = coreProjection i (G (ι x)).1 :=
    fun hxO => by
      obtain ⟨h1, h2⟩ := coreProjection_spec hi (hG hxO)
      exact ⟨h1, mul_self_of_trace_eq_one h1 h2⟩
  -- the core in coordinates
  have hcore : ∀ {x}, ι x ∈ O → (G (ι x)).2 = -η ^ 2 • coreProjection i (G (ι x)).1 → j (π x) = x :=
    fun {x} hxO h1 => hι.1.isEmbedding.injective (by
      rw [hj, hπ x hxO, clusterCore, ← h1]
      exact h.coreChart_apply _ hxO)
  have hcore' : ∀ {ζ}, ι (j ζ) ∈ O → G (ι (j ζ)) = (ι' ζ, -η ^ 2 • coreProjection i (ι' ζ)) :=
    fun {ζ} hζ => by
      rw [hj] at hζ ⊢
      exact h.apply_clusterCore hi hη.ne' hη' (hz ζ) hζ
  -- the values on the sphere bundles
  have hval : ∀ {ε : ℝ} {U : Set (Slice n)}, ε ≠ 0 → LiesInRegion i O G ε η U → ∀ {x},
      ι x ∈ clusterSphere i ε η U → ∃ a : ℝ, ε * a ∈ Icc (-η) 0 ∧ blockValue i (G (ι x)) = a ∧
        (a = 0 → x ∈ range j) := fun {ε U} hε hK {x} hxU => by
    obtain ⟨h1, -, h2⟩ := hK _ hxU
    obtain ⟨a, h3, h4, h5⟩ := h2.exists_real hε (hP h1).2 (hP h1).1
    exact ⟨a, h3, h4, fun h0 => ⟨π x, hcore h1 (h5 h0)⟩⟩
  refine ⟨j, π, hj, hπ, ⟨⟨hjs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hjJ, ?_, ?_⟩⟩
  · exact h.isOpen.preimage hι.1.contMDiff.continuous
  · exact contMDiffOn_of_ambient hι' hι h.isOpen h.contDiffOn.fst hπ
  · intro ζ hζ
    refine hι'.1.isEmbedding.injective ?_
    rw [hπ _ hζ, hcore' hζ]
  · exact fun x hx => (hKS _ hx).1
  · exact fun x hx => (hKT _ hx).1
  · intro x hx
    rw [mem_preimage, Function.comp_apply, hj, hπ _ (hKS _ hx).1]
    exact clusterCore_mem 1 hη.le (hKS _ hx).2.1
  · intro x hx
    rw [mem_preimage, Function.comp_apply, hj, hπ _ (hKT _ hx).1]
    exact clusterCore_mem (-1) hη.le (hKT _ hx).2.1
  · intro x hx
    obtain ⟨a, -, h1, -⟩ := hval one_ne_zero hKS hx
    rw [h1, Complex.ofReal_im]
  · intro x hx
    obtain ⟨a, -, h1, -⟩ := hval (by norm_num) hKT hx
    rw [h1, Complex.ofReal_im]
  · intro x hx y hy hxy
    obtain ⟨a, h1, h2, h3⟩ := hval one_ne_zero hKS hx
    obtain ⟨b, h4, h5, h6⟩ := hval (by norm_num) hKT hy
    have h7 : a = b := Complex.ofReal_injective (by rw [← h2, ← h5, hxy])
    have h8 : a = 0 := by
      have h9 := h1.2
      have h10 := h4.2
      linarith
    exact ⟨h3 h8, h6 (h7 ▸ h8)⟩
  · intro x hx
    have h1 := (((contDiff_blockValue i).differentiable (by simp) _).comp (ι x)
      (h.differentiableOn.differentiableAt (h.isOpen.mem_nhds hx))).hasFDerivAt
    refine ⟨_, hasMFDerivAt_comp_embedding hι (h1.restrictScalars ℝ), fun s _ v => ?_⟩
    exact (congrArg (fderiv ℂ (blockValue i ∘ G) (ι x)) (hι.2.2 x v)).trans (map_smul _ _ _)
  · intro ζ hζ
    obtain ⟨hP₀, hP₀'⟩ := coreProjection_spec hi (hz ζ)
    obtain ⟨B, C, hBC⟩ := exists_trace_ne_zero (P := coreProjection i (ι' ζ)) (fun h0 => by
      rw [h0, Matrix.trace_zero] at hP₀
      exact zero_ne_one hP₀) fun h0 => by
        have h1 := congrArg Matrix.trace h0
        rw [Matrix.trace_sub, hP₀, Matrix.trace_one, Fintype.card_fin, Matrix.trace_zero] at h1
        norm_num at h1
    let W : Set (Slice n × Matrix (Fin 2) (Fin 2) ℂ) :=
      {w | (coreProjection i w.1 * w.2).trace ≠ 0 ∧
        (coreProjection i w.1 * B * (1 - coreProjection i w.1) * C).trace ≠ 0}
    have hW : IsOpen W := by
      have h1 : Continuous fun w : Slice n × Matrix (Fin 2) (Fin 2) ℂ => coreProjection i w.1 :=
        (contDiff_coreProjection i).continuous.comp continuous_fst
      exact (isOpen_ne_fun (h1.matrix_mul continuous_snd).matrix_trace continuous_const).inter
        (isOpen_ne_fun ((((h1.matrix_mul continuous_const).matrix_mul
          (continuous_const.sub h1)).matrix_mul continuous_const).matrix_trace) continuous_const)
    have hOW : IsOpen (O ∩ G ⁻¹' W) := h.contDiffOn.continuousOn.isOpen_inter_preimage h.isOpen hW
    have hnp : ∀ x, ι x ∈ O ∩ G ⁻¹' W → _ := fun x hxW => normalMatrix_normalPair (B := B) (C := C)
      (η := η) hi (hG hxW.1) ((h.coreChart_apply _ hxW.1).symm ▸ hx x) hxW.2.1 hxW.2.2
    refine ⟨fun x => normalPair i B C (G (ι x)), ι ⁻¹' (O ∩ G ⁻¹' W), ⟨hζ, ?_⟩, fun x hx => hx.1,
      ⟨?_, fun x hxW => ?_, fun x hxW => (hnp x hxW).1, ?_⟩⟩
    · change G (ι (j ζ)) ∈ W
      rw [hcore' hζ]
      refine ⟨?_, hBC⟩
      change (coreProjection i (ι' ζ) * (-η ^ 2 • coreProjection i (ι' ζ))).trace ≠ 0
      rw [Matrix.mul_smul, mul_self_of_trace_eq_one hP₀ hP₀', Matrix.trace_smul, hP₀]
      simpa using hη.ne'
    · have h1 := h.contDiffOn.mono (inter_subset_left (t := G ⁻¹' W))
      have h2 := h.differentiableOn.mono (inter_subset_left (t := G ⁻¹' W))
      have h3 : ∀ w ∈ W, ContDiffAt ℂ ω (normalPair i B C) w := fun w hw =>
        contDiffAt_normalPair hw.1 hw.2
      refine isProductRegion_preimage hι' hι hOW h1.fst h2.fst (fun y hy =>
        (((h3 _ hy.2).restrict_scalars ℝ).of_le le_top).comp_contDiffWithinAt y (h1 y hy))
        (fun y hy => ((h3 _ hy.2).differentiableAt (by simp)).comp_differentiableWithinAt y
          (h2 y hy))
        (fun x hxW => hπ x hxW.1) (H := fun w => coreChart i (w.1, normalMatrix i B C η w))
        (fun x hxW => ⟨?_, ?_⟩) ?_
      · have h4 := contDiffAt_normalMatrix (w := ((G (ι x)).1, normalPair i B C (G (ι x)))) η
          hxW.2.2
        exact (((contDiff_coreChart i).differentiable (by simp) _).comp _
          (differentiableAt_fst.prodMk (h4.differentiableAt (by simp)))).restrictScalars ℝ
      · exact (congrArg (fun m => coreChart i ((G (ι x)).1, m)) (hnp x hxW).2).trans
          (h.coreChart_apply _ hxW.1)
      · simp only [Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
    · constructor
      · rintro ⟨ζ', rfl⟩
        have h1 := (hP hxW.1).2
        rw [hcore' hxW.1] at h1 ⊢
        simp [normalPair, h1, mul_one_sub_self h1, one_sub_mul_self h1]
      · intro h1
        refine ⟨π x, hcore hxW.1 ?_⟩
        rw [← (hnp x hxW).2, h1, ← Complex.coe_smul]
        simp [normalMatrix]
    · rintro _ ⟨hxW, ζ', rfl⟩ v hv h0
      have hK : ι (j ζ') ∈ clusterSphere i 1 η S := by
        obtain ⟨c, -, hc, h1, -⟩ := hv
        exact h1 ▸ hc (mem_range_self 0)
      have hQ := (hKS _ hK).2.1
      rw [hcore' hxW.1] at hQ
      have h1 : DifferentiableAt ℝ (fun y => normalPair i B C (G y)) (ι (j ζ')) :=
        (((contDiffAt_normalPair hxW.2.1 hxW.2.2).differentiableAt (by simp)).restrictScalars
          ℝ).comp (ι (j ζ')) ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hxW.1)).differentiableAt
            (by simp))
      have h2 := DFunLike.congr_fun (hasMFDerivAt_comp_embedding hι h1.hasFDerivAt).mfderiv v
      have h3 := differentialAt_mem_tangent hι hv
      have h4 := hxW.2.2
      rw [hcore' hxW.1] at h4
      refine h2.trans (h.fderiv_normalPair_eq_zero hi hη hη' hS one_ne_zero hKS hQ h4 (hj ζ') h3 ?_)
      exact (congrArg (fun p : ℂ × ℂ => p.1 * p.2) h2).symm.trans h0

end SeidelSmith
