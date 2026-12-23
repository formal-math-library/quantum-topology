/-
The normal operator of the linearisation at a Nahm pole as the model system.
-/
import Canon.Lemmas.FurtherTheorems.NahmPole.BoundaryFrame
import Canon.FurtherTheorems.NahmPole.EllipticWeight

/-!
# The normal operator at a Nahm pole

In every oriented chart round a boundary point and every trivialisation over it the normal operator
of `y L` at fields with a Nahm pole is the model system, after linear changes of the values and of
the coordinates.

## Main results

* `FurtherTheorems.NahmPole.exists_isNormalOperator`: the normal operator exists.
* `FurtherTheorems.NahmPole.exists_normalFrame`: it is the model system.
-/

open Set Filter Topology KapustinWitten NahmPole
open scoped Manifold ContDiff Bundle Matrix RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace FurtherTheorems.NahmPole

section Pointwise

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {g J K : Matrix (Fin 4) (Fin 4) ℝ} {σ σ' : 𝔸 →ₗ[ℝ] 𝔸} {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}

/-- At the pole the linearisation is the model system in the symbols of the rows of `Kᵀ`. -/
theorem linearization_pole (hJ : 0 < J.det) (hg : g = J * Jᵀ) (hJK : J * K = 1)
    (hm : ∀ X Y, σ (X * Y) = σ X * σ Y) (hσ : σ ∘ₗ σ' = LinearMap.id)
    (hσ' : σ' ∘ₗ σ = LinearMap.id) (hproj : ∀ X, proj (inc X) = X)
    (hσr : ∀ X ∈ LinearMap.range inc, σ X ∈ LinearMap.range inc)
    (hσr' : ∀ X ∈ LinearMap.range inc, σ' X ∈ LinearMap.range inc)
    (hbr : ∀ X ∈ LinearMap.range inc, ∀ Y ∈ LinearMap.range inc,
      X * Y - Y * X ∈ LinearMap.range inc) {cl : Fin 3 → V →ₗ[ℝ] V} {t : Fin 3 → 𝔸}
    (hcl : ∀ a X, inc (cl a X) = t a * inc X - inc X * t a) (ht : ∀ a, t a ∈ LinearMap.range inc)
    (r : ℝ) (w : Blocks V) (dw : Fin 4 → Blocks V) :
    jetLinearization g 0 0 (formChange J σ (r • ![t 0, t 1, t 2, 0]))
        (valueJet (fieldMap J σ inc w) + derivJet fun μ => fieldMap J σ inc (dw μ)) =
      valueMap J σ inc (r • poleMap cl w + ∑ μ, symbolMap (Kᵀ μ) (dw μ)) := by
  have hKJ : K * J = 1 := mul_eq_one_comm.1 hJK
  set X : Fin 4 → 𝔸 := r • ![t 0, t 1, t 2, 0]
  have hX : ∀ μ, X μ ∈ LinearMap.range inc := fun μ => Submodule.smul_mem _ _ <| by
    fin_cases μ
    exacts [ht 0, ht 1, ht 2, zero_mem _]
  have hX' : ∀ μ, formChange J σ X μ ∈ LinearMap.range inc := fun μ =>
    show ∑ a, J μ a • σ (X a) ∈ _ from
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hσr _ (hX a))
  have key := linearization_fieldMap hJ hg hJK hm hσ hproj hσr hσr' hbr 0 (A := 0)
    (fun μ => zero_mem _) hX' (dM := 0) (fun μ x ν => ⟨zero_mem _, zero_mem _⟩) w dw
  have h0 : jetLinearization (𝔸 := 𝔸) g 0 0 0 0 = 0 := (linearizationMap g 0 0 0).map_zero
  simp only [Pi.zero_apply, LinearMap.zero_apply, add_zero] at key
  rw [key, zeroOrder_eq hJ hg hJK hm hσ hσ' hproj hcl r, formChange_formChange hKJ hσ', sub_self,
    map_zero]
  simp [add_comm, ← Pi.zero_def, ← Prod.zero_eq_mk, h0]

end Pointwise

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → 𝔸} {F : Fields P} {i : P.ι} {z : Coord}

omit [FiniteDimensional ℝ 𝔸] in
/-- Where `y A → 0` and `y Φ` has a limit, `y L` is continuous as a map of the edge jets. -/
theorem exists_continuousOn_linearization (hφ : IsOrientedChart o φ) (hi : φ.source ⊆ P.baseSet i)
    (hz : z ∈ domain φ) (h0 : z 3 = 0) {X : Fin 4 → 𝔸}
    (hX : ∀ μ,
      Tendsto (fun w => w 3 • F.connectionIn φ i w μ) (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 0) ∧
      Tendsto (fun w => w 3 • F.higgsIn φ i w μ) (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 (X μ))) :
    ∃ L : Coord → OneJet 𝔸 × OneJet 𝔸 →ₗ[ℝ] Target 𝔸, L z = linearizationMap (gram g φ z) 0 0 X ∧
      (∀ J, ContinuousOn (fun w => L w J) (insert z (domain φ ∩ {w | 0 < w 3}))) ∧
      ∀ (u : Coord → fieldValues G), ∀ w ∈ domain φ, 0 < w 3 →
        scaledLinearization g F φ i u w = L w (valueJet (u w : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) +
          derivJet fun μ => (w 3 • fderiv ℝ u w (Pi.single μ 1) : fieldValues G)) := by
  classical
  set B := domain φ ∩ {w : Coord | 0 < w 3}
  have hzB : z ∉ B := fun h => h.2.ne' h0
  have hS : insert z B \ {z} = B := by simp [hzB]
  have hSd : insert z B ⊆ domain φ := insert_subset hz inter_subset_left
  have hupd : ∀ {f : Coord → Fin 4 → 𝔸} {Y : Fin 4 → 𝔸}, (∀ w ∈ B, ∀ μ, ContinuousAt (f · μ) w) →
      (∀ μ, Tendsto (fun w => w 3 • f w μ) (𝓝[B] z) (𝓝 (Y μ))) → ∀ μ, ContinuousOn
        (fun w => Function.update (fun w => w 3 • f w) z Y w μ) (insert z B) := by
    intro f Y hf hY
    refine continuousOn_pi.1 (continuousOn_update_iff.2 ⟨?_, fun _ => ?_⟩) <;> rw [hS]
    · exact (continuous_apply 3).continuousOn.smul
        (continuousOn_pi.2 fun μ w hw => (hf w hw μ).continuousWithinAt)
    · exact tendsto_pi_nhds.2 hY
  have hF := fun w (hw : w ∈ B) μ => continuousAt_connectionIn_higgsIn F hφ.1 hi hw.1 hw.2 μ
  refine ⟨fun w => linearizationMap (gram g φ w) (w 3 • divCoeff (gram g φ) (domain φ) w)
    (Function.update (fun w => w 3 • F.connectionIn φ i w) z 0 w)
    (Function.update (fun w => w 3 • F.higgsIn φ i w) z X w), by simp [h0], fun J =>
      contDiffOn_zero.1 <| contDiffOn_linearization
        (((contDiffOn_sqrt_det g hφ).of_le (by simp)).mono hSd)
        (fun μ ν => ((contDiffOn_gram_inv g hφ μ ν).of_le (by simp)).mono hSd)
        (fun ν => contDiffOn_zero.2 <|
          ((continuous_apply 3).continuousOn.smul (continuousOn_divCoeff g hφ ν)).mono hSd)
        (fun μ => contDiffOn_zero.2 (hupd (fun w hw μ => (hF w hw μ).1) (fun μ => (hX μ).1) μ))
        (fun μ => contDiffOn_zero.2 (hupd (fun w hw μ => (hF w hw μ).2) (fun μ => (hX μ).2) μ))
        contDiffOn_const, fun u w hw hw3 => ?_⟩
  have hne : w ≠ z := fun h => hw3.ne' (h ▸ h0)
  set p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸) := (u w : (Fin 4 → 𝔸) × (Fin 4 → 𝔸))
  set q : Fin 4 → (Fin 4 → 𝔸) × (Fin 4 → 𝔸) := fun μ => fderiv ℝ u w (Pi.single μ 1)
  have h1 := smul_linearization (gram g φ w) (divCoeff (gram g φ) (domain φ) w)
    (F.connectionIn φ i w) (F.higgsIn φ i w) (w 3) p q
  have h2 := smul_linearization (gram g φ w) (w 3 • divCoeff (gram g φ) (domain φ) w)
    (w 3 • F.connectionIn φ i w) (w 3 • F.higgsIn φ i w) 1 p fun μ => w 3 • q μ
  simp only [one_smul] at h2
  rw [FurtherTheory.scaledLinearization_of_pos u hw3]
  refine (h1.trans h2.symm).trans ?_
  simp only [Function.update_of_ne hne]
  exact congrArg (jetLinearization _ _ _ _) (by simp [valueJet, derivJet, q])

/-- Where `y A → 0` and `y Φ` has a limit, `y L` has a normal operator. -/
theorem exists_isNormalOperator (hφ : IsOrientedChart o φ) (hi : φ.source ⊆ P.baseSet i)
    (hz : z ∈ domain φ) (h0 : z 3 = 0) {X : Fin 4 → 𝔸}
    (hX : ∀ μ,
      Tendsto (fun w => w 3 • F.connectionIn φ i w μ) (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 0) ∧
      Tendsto (fun w => w 3 • F.higgsIn φ i w μ) (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 (X μ))) :
    ∃ a b, IsNormalOperator φ (scaledLinearization g F φ i) z a b := by
  obtain ⟨L, -, hL, hLe⟩ := exists_continuousOn_linearization (g := g) hφ hi hz h0 hX
  let c : Coord → (fieldValues G →ₗ[ℝ] OneJet 𝔸 × OneJet 𝔸) → fieldValues G →L[ℝ] Target 𝔸 :=
    fun w T => LinearMap.toContinuousLinearMap (L w ∘ₗ T)
  have hc : ∀ T, Tendsto (fun w => c w T) (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 (c z T)) := fun T =>
    ((continuousOn_clm_apply.2 fun p => hL (T p) : ContinuousOn (fun w => c w T) _) z
      (mem_insert _ _)).mono_left (nhdsWithin_mono _ (subset_insert _ _))
  let T₁ : Fin 4 → fieldValues G →ₗ[ℝ] OneJet 𝔸 × OneJet 𝔸 := fun μ =>
    derivJet ∘ₗ LinearMap.single ℝ _ μ ∘ₗ (fieldValues G).subtype
  refine ⟨fun μ => c z (T₁ μ), c z (valueJet ∘ₗ (fieldValues G).subtype), ⟨hz, h0⟩,
    fun μ w => c w (T₁ μ), fun w => c w (valueJet ∘ₗ (fieldValues G).subtype),
    fun μ => hc _, hc _, fun u w hw hw3 _ => ?_⟩
  rw [hLe u w hw hw3, map_add, add_comm]
  refine congrArg₂ (· + ·) ?_ rfl
  simp only [c, T₁, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, ← map_sum]
  exact congrArg (fun D => L w (derivJet D)) (Finset.univ_sum_single _).symm

omit [FiniteDimensional ℝ 𝔸] in
/-- **The normal operator at a Nahm pole**: the linearisation at the leading term of the fields. -/
theorem IsNormalOperator.apply_eq (hφ : IsOrientedChart o φ) (hi : φ.source ⊆ P.baseSet i)
    {a : Fin 4 → fieldValues G →L[ℝ] Target 𝔸} {b : fieldValues G →L[ℝ] Target 𝔸}
    (h : IsNormalOperator φ (scaledLinearization g F φ i) z a b) {X : Fin 4 → 𝔸}
    (hX : ∀ μ,
      Tendsto (fun w => w 3 • F.connectionIn φ i w μ) (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 0) ∧
      Tendsto (fun w => w 3 • F.higgsIn φ i w μ) (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 (X μ)))
    (p : fieldValues G) (q : Fin 4 → fieldValues G) :
    ∑ μ, a μ (q μ) + b p = jetLinearization (gram g φ z) 0 0 X
      (valueJet (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) + derivJet fun μ => (q μ : _)) := by
  obtain ⟨⟨hz, h0⟩, A, B, hA, hB, hAB⟩ := h
  obtain ⟨L, hLz, hL, hLe⟩ := exists_continuousOn_linearization (g := g) hφ hi hz h0 hX
  have := FurtherTheory.nhdsWithin_pos_neBot (φ := φ) hz
  have happ : ∀ (x : fieldValues G) {C : Coord → fieldValues G →L[ℝ] Target 𝔸} {c},
      Tendsto C (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 c) →
      Tendsto (fun w => C w x) (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 (c x)) := fun x C c hC =>
    ((ContinuousLinearMap.apply ℝ (Target 𝔸) x).continuous.tendsto c).comp hC
  refine tendsto_nhds_unique ((tendsto_finsetSum _ fun μ _ => happ (q μ) (hA μ)).add (happ p hB))
    (Tendsto.congr' (eventually_of_mem self_mem_nhdsWithin fun w hw => ?_) ((congrArg 𝓝
      (LinearMap.congr_fun hLz _)) ▸ (hL _ z (mem_insert _ _)).mono_left
        (nhdsWithin_mono _ (subset_insert _ _))))
  obtain ⟨u, hu, hu0, hu1⟩ := exists_function_jet w p fun μ => (w 3)⁻¹ • q μ
  have hw3 : w 3 ≠ 0 := ne_of_gt hw.2
  have key := hAB u w hw.1 hw.2 hu
  simp only [hLe u w hw.1 hw.2, hu0, hu1, smul_inv_smul₀ hw3] at key
  exact key

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The symbol of a covector in the symbols of the coframe. -/
theorem symbolMap_eq_sum (ξ : Fin 4 → ℝ) (x : Blocks V) :
    symbolMap ξ x = ξ 3 • x + ∑ j : Fin 3, ξ j.castSucc • symbolMap (Pi.single j.castSucc 1) x := by
  conv_lhs => rw [pi_eq_sum_univ' ξ]
  simp only [map_sum, map_smul, sum_apply, smul_apply]
  rw [Fin.sum_univ_castSucc, add_comm]
  congr 2
  exact DFunLike.congr_fun symbolMap_normal x

/-- **The normal operator at a Nahm pole is the model system**, after linear changes of the values
and of the coordinates. -/
theorem exists_normalFrame
    (hpole : ∃ ε > (0 : ℝ), ∃ ψ j, param φ z ∈ ψ.source ∧ IsPoleChart g o t F ε ψ j)
    (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) (hφ : IsOrientedChart o φ)
    (hi : φ.source ⊆ P.baseSet i) (hz : z ∈ domain φ) (h0 : z 3 = 0)
    {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {cl : Fin 3 → V →ₗ[ℝ] V} (hcl : ∀ a X, inc (cl a X) = t a * inc X - inc X * t a) :
    ∃ (M : Blocks V ≃L[ℝ] fieldValues G) (N : Blocks V ≃L[ℝ] equationValues G)
      (bas : Module.Basis (Option (Fin 3)) ℝ Coord),
      (bas none 3 = 1 ∧ ∀ j, bas (some j) 3 = 0) ∧
      (∃ a b, IsNormalOperator φ (scaledLinearization g F φ i) z a b) ∧
      ∀ a b, IsNormalOperator φ (scaledLinearization g F φ i) z a b →
        ∀ (w : Blocks V) (D : Fin 4 → Blocks V),
          ∑ μ, a μ (M (D μ)) + b (M w) = N (∑ μ, bas none μ • D μ + poleMap cl w +
            ∑ j : Fin 3, symbolMap (Pi.single j.castSucc 1) (∑ μ, bas (some j) μ • D μ)) := by
  obtain ⟨e, c, u, v, ⟨hc, he, hg, he3⟩, ⟨hu, hv, huv, hvu⟩, hlim⟩ :=
    exists_boundaryFrame hpole hφ hi hz h0
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  obtain ⟨hm, hσ, hσ'⟩ := mulLeftRight_automorphism huv hvu
  set σ := LinearMap.mulLeftRight ℝ (u, v)
  set σ' := LinearMap.mulLeftRight ℝ (v, u)
  have hdet : IsUnit e.det := isUnit_iff_ne_zero.2 he.ne'
  have hJK : eᵀ * (e⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.transpose_one]
  have hKJ : (e⁻¹)ᵀ * eᵀ = 1 := mul_eq_one_comm.1 hJK
  have hσr : ∀ X ∈ LinearMap.range inc, σ X ∈ LinearMap.range inc := by
    rw [hinc]
    exact fun X hX => Gauge.units_conj_mem_span_lieAlgebra ⟨u, v, huv, hvu⟩ hu hv hX
  have hσr' : ∀ X ∈ LinearMap.range inc, σ' X ∈ LinearMap.range inc := by
    rw [hinc]
    exact fun X hX => Gauge.units_conj_mem_span_lieAlgebra ⟨v, u, hvu, huv⟩ hv hu hX
  have hbr := hlie
  rw [← hinc] at hbr
  -- the changes of the values
  let M : Blocks V ≃ₗ[ℝ] fieldValues G := LinearEquiv.ofLinearMap
    ((fieldMap eᵀ σ inc).codRestrict _ fun x ν => by rw [← hinc]; exact fieldMap_mem hσr x ν)
    (fieldInv (e⁻¹)ᵀ σ' proj ∘ₗ (fieldValues G).subtype)
    (LinearMap.ext fun p => Subtype.ext
      (fieldMap_fieldInv hJK hσ hproj hσr' fun ν => by rw [hinc]; exact p.2 ν))
    (LinearMap.ext fun x => fieldInv_fieldMap hKJ hσ' hproj x)
  let N : Blocks V ≃ₗ[ℝ] equationValues G := LinearEquiv.ofLinearMap
    ((valueMap eᵀ σ inc).codRestrict _ fun x => by
      have := valueMap_mem (J := eᵀ) hσr x
      rw [hinc] at this
      exact this)
    (valueInv (e⁻¹)ᵀ σ' proj ∘ₗ (equationValues G).subtype)
    (LinearMap.ext fun p => Subtype.ext
      (valueMap_valueInv hJK hσ hproj hσr' (by rw [hinc]; exact p.2)))
    (LinearMap.ext fun x => valueInv_valueMap hKJ hσ' hproj x)
  -- the change of the coordinates
  have h1 : c • e⁻¹ * c⁻¹ • e = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ hc.ne', Matrix.nonsing_inv_mul _ hdet]
  let bas := ((Pi.basisFun ℝ (Fin 4)).map
    (Matrix.toLin'OfInv (mul_eq_one_comm.1 h1) h1)).reindex finSuccEquivLast
  have hbas : ∀ i μ, bas i μ = c * e⁻¹ μ (finSuccEquivLast.symm i) := fun i μ => by
    simp [bas, Matrix.toLin'OfInv]
  have h3 : ∀ k, c * e⁻¹ 3 k = (1 : Matrix (Fin 4) (Fin 4) ℝ) 3 k := fun k => by
    rw [← Matrix.mul_nonsing_inv _ hdet, Matrix.mul_apply]
    simp [he3, Pi.single_apply]
  have hX : ∀ μ,
      Tendsto (fun w => w 3 • F.connectionIn φ i w μ) (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 0) ∧
      Tendsto (fun w => w 3 • F.higgsIn φ i w μ) (𝓝[domain φ ∩ {w | 0 < w 3}] z)
        (𝓝 (formChange eᵀ σ (c⁻¹ • ![t 0, t 1, t 2, 0]) μ)) := fun μ => by
    refine ⟨(hlim μ).1, ?_⟩
    convert (hlim μ).2 using 2
    simp [formChange, pullOne, σ, Fin.sum_univ_four, Fin.sum_univ_three, mul_add, add_mul,
      smul_add, smul_comm c⁻¹]
  refine ⟨M.toContinuousLinearEquiv, (N.trans
    (LinearEquiv.smulOfNeZero ℝ _ c⁻¹ (inv_ne_zero hc.ne'))).toContinuousLinearEquiv, bas,
    ⟨?_, fun j => ?_⟩, exists_isNormalOperator hφ hi hz h0 hX, fun a b hab w D => ?_⟩
  · rw [hbas, h3]
    rfl
  · rw [hbas, h3, finSuccEquivLast_symm_some]
    exact Matrix.one_apply_ne (Fin.castSucc_lt_last j).ne'
  · refine (hab.apply_eq hφ hi hX (M w) fun μ => M (D μ)).trans
      ((linearization_pole (by rwa [Matrix.det_transpose])
        (by rw [Matrix.transpose_transpose, hg]) hJK hm hσ hσ' hproj hσr hσr' hbr hcl
        (by rwa [hinc]) c⁻¹ w D).trans ?_)
    have hN : ∀ x, ((N.trans (LinearEquiv.smulOfNeZero ℝ _ c⁻¹ (inv_ne_zero
        hc.ne'))).toContinuousLinearEquiv x : Target 𝔸) = valueMap eᵀ σ inc (c⁻¹ • x) := fun x =>
      ((valueMap eᵀ σ inc).map_smul c⁻¹ x).symm
    rw [hN]
    congr 1
    simp only [Matrix.transpose_transpose, symbolMap_eq_sum (e⁻¹ _), hbas,
      finSuccEquivLast_symm_some, finSuccEquivLast_symm_none, map_sum, map_smul, smul_add,
      Finset.smul_sum, smul_smul, inv_mul_cancel_left₀ hc.ne', Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
    show _ + (∑ μ, e⁻¹ μ (Fin.last 3) • D μ + _) = _
    abel

end FurtherTheorems.NahmPole
