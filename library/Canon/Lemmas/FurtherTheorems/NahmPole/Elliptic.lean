/-
The elliptic weights of the linearisation at a Nahm pole.
-/
import Canon.Lemmas.FurtherTheorems.NahmPole.IndicialRoot
import Canon.Lemmas.FurtherTheorems.NahmPole.PlaneWave

/-!
# The elliptic weights at a Nahm pole

The model system is invertible for the weights between the indicial roots next to zero, and for no
other weight.

## Main results

* `FurtherTheorems.NahmPole.exists_equiv_iff_abs_lt`: the normal operator in one chart.
* `FurtherTheorems.NahmPole.isEllipticWeight_of_model`: these weights are elliptic.
* `FurtherTheorems.NahmPole.abs_lt_of_isEllipticWeight`: there are no others.
-/

open Set Filter Topology MeasureTheory KapustinWitten NahmPole
open scoped Manifold ContDiff Bundle Matrix RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace FurtherTheorems.NahmPole

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The data of the model system in a basis of the coordinates. -/
theorem poleData_standard {bas : Option (Fin 3) → Coord}
    (h : bas none 3 = 1 ∧ ∀ j, bas (some j) 3 = 0) {cl : Fin 3 → V →ₗ[ℝ] V}
    (hskew : ∀ a p q, ⟪cl a p, q⟫ = -⟪p, cl a q⟫) (htr : IsTriple cl)
    (hC : ∀ p, 2 * ⟪p, p⟫ ≤ ⟪p, casimir cl p⟫) :
    PoleData normalCoord (bas none) (fun i => bas (some i)) (poleMap cl)
      (fun i _ => symbolMap (Pi.single i.castSucc 1)) (fun i j _ => (1 : Matrix _ _ ℝ) i j) 1 := by
  have h1 : ∀ i, (1 : Matrix (Fin 4) (Fin 4) ℝ) i = Pi.single i 1 := fun i => by
    funext j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  have h2 := poleData_blocks (t := normalCoord) h.1 h.2 hskew htr hC (F := fun _ => 1)
    (fun i a => contDiff_const) fun x i => Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne
  simp only [h1, single_one_dotProduct, Pi.single_apply, Fin.castSucc_inj] at h2
  simpa only [Matrix.one_apply, eq_comm] using h2

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → 𝔸} {F : Fields P}

section OneChart

variable {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V} {cl : Fin 3 → V →ₗ[ℝ] V} {x : W}
  {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i : P.ι} {lam : ℝ}

/-- **The normal operator at a Nahm pole** where the Casimir is at least two exists in every chart,
and `s⁻¹` times it is an isomorphism for the weights between `-1` and `1`. -/
theorem exists_isNormalOperator_and_equiv (hpole : IsNahmPole g o t F)
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hcl : ∀ a X, inc (cl a X) = t a * inc X - inc X * t a)
    (hskew : ∀ a p q, ⟪cl a p, q⟫ = -⟪p, cl a q⟫) (htr : IsTriple cl)
    (hC : ∀ p, 2 * ⟪p, p⟫ ≤ ⟪p, casimir cl p⟫) (hx : x ∈ (𝓡∂ 4).boundary W)
    (hφ : IsOrientedChart o φ) (hxφ : x ∈ φ.source) (hi : φ.source ⊆ P.baseSet i)
    (hlam : |lam| < 1) :
    (∃ a b, IsNormalOperator φ (scaledLinearization g F φ i) (coords φ x) a b) ∧
      ∀ a b, IsNormalOperator φ (scaledLinearization g F φ i) (coords φ x) a b →
        ∃ T : HalfSpaceSobolev (fieldValues G) (lam + 1 / 2) ≃L[ℝ]
            HalfSpaceLebesgue (equationValues G) (lam - 1 / 2),
          ∀ f, ∀ᵐ z ∂volume.restrict openHalfSpace,
            (T f z : Target 𝔸) = (z 3)⁻¹ • (∑ μ, a μ ((f.1 z).2 μ) + b (f.1 z).1) := by
  have hz := coords_mem_domain hxφ
  have hz0 := FurtherTheory.NahmPole.coords_normal_eq_zero hφ.1 hxφ hx
  obtain ⟨ε, hε, hchart⟩ := hpole.exists_isPoleChart
  obtain ⟨M, N, bas, hbas, hab, hM⟩ := exists_normalFrame
    (by rw [param_coords hxφ]; exact ⟨ε, hε, hchart x hx⟩) hpole.1.1 hφ hi hz hz0 hinc hproj hlie
    hcl
  have hD := poleData_standard hbas hskew htr hC
  have hpos : ∀ p : Fin 3 → Blocks V, 1 * ∑ i, ‖p i‖ ^ 2 ≤
      ∑ i, ∑ j, (1 : Matrix _ _ ℝ) i j * ⟪p i, p j⟫ := fun p => by
    simp [Matrix.one_apply]
  refine ⟨hab, fun a b hab => (exists_equiv_iff M bas N (hM a b hab)).2 ?_⟩
  obtain ⟨C, hsol⟩ := exists_model_solution (μ := volume) hD one_pos hpos hlam
  refine ⟨⟨C, fun z hz o => ?_⟩, fun k => (hsol k).imp fun z hz => ⟨hz.1, hz.2.1⟩⟩
  obtain ⟨z', hz', hzz', hbound⟩ := hsol (modelMap volume normalCoord (poleMap cl)
    (fun i => symbolMap (Pi.single i.castSucc 1)) z)
  have h0 := eq_zero_of_model hD one_pos hpos hlam (hz.sub hz') (by rw [map_sub, hzz', sub_self])
  exact sub_eq_zero.1 h0 ▸ hbound o

/-- **A weight at which the normal operator in one chart is an isomorphism** lies between `-1` and
`1`, at a Nahm pole that is not zero. -/
theorem abs_lt_of_equiv (hpole : IsNahmPole g o t F) (ht : t ≠ 0)
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hcl : ∀ a X, inc (cl a X) = t a * inc X - inc X * t a)
    (hskew : ∀ a p q, ⟪cl a p, q⟫ = -⟪p, cl a q⟫) (htr : IsTriple cl)
    (hC : ∀ p, 2 * ⟪p, p⟫ ≤ ⟪p, casimir cl p⟫) (hx : x ∈ (𝓡∂ 4).boundary W)
    (hφ : IsOrientedChart o φ) (hxφ : x ∈ φ.source) (hi : φ.source ⊆ P.baseSet i)
    {a : Fin 4 → fieldValues G →L[ℝ] Target 𝔸} {b : fieldValues G →L[ℝ] Target 𝔸}
    (hab : IsNormalOperator φ (scaledLinearization g F φ i) (coords φ x) a b)
    (hT : ∃ T : HalfSpaceSobolev (fieldValues G) (lam + 1 / 2) ≃L[ℝ]
        HalfSpaceLebesgue (equationValues G) (lam - 1 / 2),
      ∀ f, ∀ᵐ z ∂volume.restrict openHalfSpace,
        (T f z : Target 𝔸) = (z 3)⁻¹ • (∑ μ, a μ ((f.1 z).2 μ) + b (f.1 z).1)) : |lam| < 1 := by
  obtain ⟨ε, hε, hchart⟩ := hpole.exists_isPoleChart
  obtain ⟨M, N, bas, hbas, -, hM⟩ := exists_normalFrame
    (by rw [param_coords hxφ]; exact ⟨ε, hε, hchart x hx⟩) hpole.1.1 hφ hi hab.1.1 hab.1.2 hinc
    hproj hlie hcl
  have hD := poleData_standard hbas hskew htr hC
  obtain ⟨⟨p, hp, hp1⟩, q, hq, hq1⟩ := exists_poleMap_eq_of_commutator ht hpole.1 hinc hproj hcl
  obtain ⟨⟨C, hC⟩, hsurj⟩ := (exists_equiv_iff M bas N (hM a b hab)).1 hT
  refine abs_lt.2 ⟨lt_of_norm_testJet_le hD hp hp1 fun ψ => hC _ (isModelJet_testJet ψ) none,
    neg_lt_neg_iff.1 (lt_of_norm_testJet_le hD.neg hq (by simp [hq1]) (C := |C|) fun ψ => ?_)⟩
  -- the formal adjoint has a lower bound, as the system has a solution for every right side
  have h0 : testJet volume normalCoord bas (-lam) ψ none =
      weightClass volume normalCoord (lam - 1 / 2) ψ := by
    show weightClass _ _ (- -lam - 1 / 2) ψ = _
    rw [neg_neg]
  obtain ⟨z, hz, hzk⟩ := hsurj (weightClass volume normalCoord (lam - 1 / 2) ψ)
  have h1 := inner_modelMap_testJet hD.symm (fun i => hD.skew i 0) hz ψ
  have h2 := (hC z hz none).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
  rw [hzk] at h1 h2
  rw [h0]
  rcases eq_or_ne (weightClass volume normalCoord (lam - 1 / 2) ψ) 0 with hψ | hψ
  · rw [hψ, norm_zero]
    positivity
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hψ)
  calc _ = |⟪_, z none⟫| := by rw [h1, abs_neg, real_inner_self_eq_norm_mul_norm, abs_mul_self]
    _ ≤ _ := abs_real_inner_le_norm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := by ring

/-- **The weights at which the normal operator in one chart is an isomorphism** are those between
`-1` and `1`, at a Nahm pole that is not zero, where the Casimir is at least two. -/
theorem exists_equiv_iff_abs_lt (hpole : IsNahmPole g o t F) (ht : t ≠ 0)
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hcl : ∀ a X, inc (cl a X) = t a * inc X - inc X * t a)
    (hskew : ∀ a p q, ⟪cl a p, q⟫ = -⟪p, cl a q⟫) (htr : IsTriple cl)
    (hC : ∀ p, 2 * ⟪p, p⟫ ≤ ⟪p, casimir cl p⟫) (hx : x ∈ (𝓡∂ 4).boundary W)
    (hφ : IsOrientedChart o φ) (hxφ : x ∈ φ.source) (hi : φ.source ⊆ P.baseSet i)
    {a : Fin 4 → fieldValues G →L[ℝ] Target 𝔸} {b : fieldValues G →L[ℝ] Target 𝔸}
    (hab : IsNormalOperator φ (scaledLinearization g F φ i) (coords φ x) a b) :
    (∃ T : HalfSpaceSobolev (fieldValues G) (lam + 1 / 2) ≃L[ℝ]
        HalfSpaceLebesgue (equationValues G) (lam - 1 / 2),
      ∀ f, ∀ᵐ z ∂volume.restrict openHalfSpace,
        (T f z : Target 𝔸) = (z 3)⁻¹ • (∑ μ, a μ ((f.1 z).2 μ) + b (f.1 z).1)) ↔ |lam| < 1 :=
  ⟨abs_lt_of_equiv hpole ht hinc hproj hlie hcl hskew htr hC hx hφ hxφ hi hab, fun h =>
    (exists_isNormalOperator_and_equiv hpole hinc hproj hlie hcl hskew htr hC hx hφ hxφ hi h).2
      a b hab⟩

end OneChart

/-- **The weights between `-1` and `1` are elliptic** at a Nahm pole, where the Casimir is at least
two. -/
theorem isEllipticWeight_of_model (hpole : IsNahmPole g o t F)
    {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {cl : Fin 3 → V →ₗ[ℝ] V} (hcl : ∀ a X, inc (cl a X) = t a * inc X - inc X * t a)
    (hskew : ∀ a p q, ⟪cl a p, q⟫ = -⟪p, cl a q⟫) (htr : IsTriple cl)
    (hC : ∀ p, 2 * ⟪p, p⟫ ≤ ⟪p, casimir cl p⟫) {lam : ℝ} (hlam : |lam| < 1) :
    IsEllipticWeight P o (scaledLinearization g F) lam := fun x hx φ hφ hxφ i hi => by
  obtain ⟨⟨a, b, hab⟩, h⟩ :=
    exists_isNormalOperator_and_equiv hpole hinc hproj hlie hcl hskew htr hC hx hφ hxφ hi hlam
  exact ⟨a, b, hab, h a b hab⟩

/-- **The elliptic weights** at a Nahm pole that is not zero lie between `-1` and `1`. -/
theorem abs_lt_of_isEllipticWeight (hpole : IsNahmPole g o t F) (ht : t ≠ 0)
    {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {cl : Fin 3 → V →ₗ[ℝ] V} (hcl : ∀ a X, inc (cl a X) = t a * inc X - inc X * t a)
    (hskew : ∀ a p q, ⟪cl a p, q⟫ = -⟪p, cl a q⟫) (htr : IsTriple cl)
    (hC : ∀ p, 2 * ⟪p, p⟫ ≤ ⟪p, casimir cl p⟫) {x : W} (hx : x ∈ (𝓡∂ 4).boundary W) {lam : ℝ}
    (h : IsEllipticWeight P o (scaledLinearization g F) lam) : |lam| < 1 := by
  obtain ⟨ε, hε, hchart⟩ := hpole.exists_isPoleChart
  obtain ⟨φ, i, hxφ, hφ⟩ := hchart x hx
  obtain ⟨a, b, hab, hT⟩ := h x hx φ hφ.isOrientedChart hxφ i hφ.source_subset
  exact abs_lt_of_equiv hpole ht hinc hproj hlie hcl hskew htr hC hx hφ.isOrientedChart hxφ
    hφ.source_subset hab hT

end FurtherTheorems.NahmPole
