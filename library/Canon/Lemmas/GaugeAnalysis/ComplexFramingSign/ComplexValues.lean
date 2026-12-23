/-
The complex structure on the weighted pairs of a cobordism.
-/
import Canon.Lemmas.GaugeAnalysis.ComplexFramingSign.Cobordism

/-!
# The complex structure on the weighted pairs of a cobordism

An almost complex structure acts on the pairs of a section and a self-dual 2-form.  This action
changes with the charts as these pairs do, and on an end it does not depend on the time, so it is
bounded there with all derivatives.  Hence it carries the weighted Sobolev spaces of pairs over a
cobordism to themselves.

## Main result

* `GaugeAnalysis.ComplexCobordism.valueI_mem_values`.
-/

open scoped Manifold ContDiff Matrix
open Set Filter InstantonWeb FarTopology.Excision GaugeAnalysis.FourComplex

noncomputable section

namespace GaugeAnalysis.FourComplex

variable {G J P : Matrix (Fin 4) (Fin 4) ℝ} (h : IsAdapted G J P) (c : ℝ)
  {β : Matrix (Fin 4) (Fin 4) ℝ}
include h

theorem IsAdapted.eq_of_mul {X Y : Matrix (Fin 4) (Fin 4) ℝ}
    (hXY : Pᵀ * X * P = Pᵀ * Y * P) : X = Y := by
  have hu : IsUnit P.det := h.pos.ne'.isUnit
  have hu' : IsUnit Pᵀ.det := by rwa [Matrix.det_transpose]
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul_cancel_left _ _ hu']
    using congrArg (fun X => Pᵀ⁻¹ * X * P⁻¹) hXY

/-- The two-form part is antisymmetric. -/
private theorem IsAdapted.transpose_valueSnd (hβ : βᵀ = -β) :
    (valueSnd G J c β)ᵀ = -valueSnd G J c β := by
  refine h.eq_of_mul ?_
  have h1 : Pᵀ * (valueSnd G J c β)ᵀ * P = (Pᵀ * valueSnd G J c β * P)ᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hγ : (Pᵀ * β * P)ᵀ = -(Pᵀ * β * P) := by
    simp [Matrix.transpose_mul, hβ, Matrix.mul_assoc]
  rw [h1, Matrix.mul_neg, Matrix.neg_mul, h.valueSnd_eq]
  generalize Pᵀ * β * P = γ at hγ
  have a : ∀ k l, γ l k = -γ k l := fun k l => congrFun (congrFun hγ k) l
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [valueSnd, Matrix.mul_apply, Fin.sum_univ_four, stdJ] <;>
    linarith [a 0 0, a 1 1, a 2 2, a 3 3, a 0 1, a 0 2, a 0 3, a 1 2, a 1 3, a 2 3]

/-- The two-form part is self-dual. -/
private theorem IsAdapted.hodge_valueSnd (hβ : βᵀ = -β) (hsd : hodge G β = β) :
    hodge G (valueSnd G J c β) = valueSnd G J c β := by
  refine h.eq_of_mul ?_
  have hγ : (Pᵀ * β * P)ᵀ = -(Pᵀ * β * P) := by
    simp [Matrix.transpose_mul, hβ, Matrix.mul_assoc]
  have hs : hodge 1 (Pᵀ * β * P) = Pᵀ * β * P := by rw [← h.transpose_hodge, hsd]
  have hv : (valueSnd 1 stdJ c (Pᵀ * β * P))ᵀ = -valueSnd 1 stdJ c (Pᵀ * β * P) := by
    rw [← h.valueSnd_eq]
    simp [Matrix.transpose_mul, h.transpose_valueSnd c hβ, Matrix.mul_assoc]
  rw [h.transpose_hodge, h.valueSnd_eq, hodge_one _ hv]
  rw [hodge_one _ hγ] at hs
  generalize Pᵀ * β * P = γ at hγ hs
  have a : ∀ k l, γ l k = -γ k l := fun k l => congrFun (congrFun hγ k) l
  have s01 := congrFun (congrFun hs 0) 1
  have s02 := congrFun (congrFun hs 0) 2
  have s03 := congrFun (congrFun hs 0) 3
  simp at s01 s02 s03
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [valueSnd, Matrix.mul_apply, Fin.sum_univ_four, stdJ] <;>
    linarith [a 0 0, a 1 1, a 2 2, a 3 3, a 0 1, a 0 2, a 0 3, a 1 2, a 1 3, a 2 3]

variable {G' J' D : Matrix (Fin 4) (Fin 4) ℝ} (hG : Dᵀ * G' * D = G) (hJ : D * J = J' * D)
  (hD : 0 < D.det)
include hG hJ hD

private theorem IsAdapted.mul : IsAdapted G' J' (D * P) where
  orthonormal := by rw [← h.orthonormal, ← hG]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
  standard := by rw [← Matrix.mul_assoc, ← hJ, Matrix.mul_assoc, h.standard, Matrix.mul_assoc]
  pos := by rw [Matrix.det_mul]; exact mul_pos hD h.pos

private theorem IsAdapted.valueFst_mul (β : Matrix (Fin 4) (Fin 4) ℝ) :
    valueFst G' J' β = valueFst G J (Dᵀ * β * D) := by
  rw [(h.mul hG hJ hD).valueFst_eq, h.valueFst_eq]
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

private theorem IsAdapted.valueSnd_mul (β : Matrix (Fin 4) (Fin 4) ℝ) :
    Dᵀ * valueSnd G' J' c β * D = valueSnd G J c (Dᵀ * β * D) := by
  refine h.eq_of_mul ?_
  have h1 := (h.mul hG hJ hD).valueSnd_eq c β
  rw [h.valueSnd_eq]
  simpa [Matrix.transpose_mul, Matrix.mul_assoc] using h1

end GaugeAnalysis.FourComplex

namespace GaugeAnalysis.ComplexField

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S₄} {g : BifoldMetric A} (J : FarTopology.Excision.ComplexField g)
  {P : BifoldBundle A} {v : FrameZeroForm A × FrameTwoForm A}

/-- Self-dual forms in terms of real ones. -/
theorem hodge_component {i : A.Index} {z : Coord 4} {β : FrameTwoForm A}
    (c : End3 →ₗ[ℝ] ℝ) : (∀ μ ν, c (selfDual g β i z μ ν) = c (β i z μ ν)) ↔
      hodge (g.gram i z) (component c β i z) = component c β i z := by
  have h (μ ν : Fin 4) : c (selfDual g β i z μ ν) = (2 : ℝ)⁻¹ * (component c β i z μ ν +
      hodge (g.gram i z) (component c β i z) μ ν) :=
    congrFun (congrFun (component_selfDual c β) μ) ν
  refine ⟨fun h1 => Matrix.ext fun μ ν => ?_, fun h1 μ ν => ?_⟩
  · have h2 : _ = component c β i z μ ν := (h μ ν).symm.trans (h1 μ ν)
    linarith
  · rw [h, h1]
    show (2 : ℝ)⁻¹ * (c (β i z μ ν) + c (β i z μ ν)) = _
    ring

variable (ho : A.IsOriented) (hv : P.IsZeroForm v.1) (hv' : P.IsTwoForm v.2)

include ho hv hv' in
/-- How the complex structure on pairs changes with the chart. -/
private theorem valueI_lift {i j : A.Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (hl : A.IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) (hf : IsFree (A.axes i) r) :
    (J.valueI v).1 j (ψ r) * P.transition i j r (ψ r) =
        P.transition i j r (ψ r) * (J.valueI v).1 i r ∧
      ∀ μ ν, (∑ α, ∑ β, (jacobian ψ r α μ * jacobian ψ r β ν) • (J.valueI v).2 j (ψ r) α β) *
        P.transition i j r (ψ r) = P.transition i j r (ψ r) * (J.valueI v).2 i r μ ν := by
  set T := P.transition i j r (ψ r)
  set D := jacobian ψ r
  obtain ⟨Q, hQ⟩ := exists_adapted_at J (hl.2.1 hr)
  have hG : Dᵀ * g.gram j (ψ r) * D = g.gram i r := g.gram_lift _ _ _ _ hl _ hr
  have hJ : D * J.toFun i r = J.toFun j (ψ r) * D := J.comm_lift _ _ _ _ hl _ hr
  have hD : 0 < D.det := ho _ _ _ _ hl _ hr
  let C := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))
  let R : End3 →ₗ[ℝ] End3 := (C.flip T).toLinearMap
  let L : End3 →ₗ[ℝ] End3 := (C T).toLinearMap
  let c₁ (c : End3 →ₗ[ℝ] ℝ) : End3 →ₗ[ℝ] ℝ := c ∘ₗ R
  let c₂ (c : End3 →ₗ[ℝ] ℝ) : End3 →ₗ[ℝ] ℝ := c ∘ₗ L
  have h1 (c : End3 →ₗ[ℝ] ℝ) : c₁ c (v.1 j (ψ r)) = c₂ c (v.1 i r) :=
    congrArg c (hv.2.2.2 i j U ψ hl r hr hf)
  have key (a : FrameTwoForm A) (c : End3 →ₗ[ℝ] ℝ) (μ ν : Fin 4) :
      c ((∑ α, ∑ β, (D α μ * D β ν) • a j (ψ r) α β) * T) =
        (Dᵀ * component (c₁ c) a j (ψ r) * D) μ ν := by
    have h3 : c₁ c (∑ α, ∑ β, (D α μ * D β ν) • a j (ψ r) α β) =
        ∑ α, ∑ β, D α μ * D β ν * c₁ c (a j (ψ r) α β) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    refine h3.trans (Finset.sum_comm.trans ?_)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, component, Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring
  have h2 (c : End3 →ₗ[ℝ] ℝ) :
      Dᵀ * component (c₁ c) v.2 j (ψ r) * D = component (c₂ c) v.2 i r :=
    Matrix.ext fun μ ν => (key v.2 c μ ν).symm.trans
      (congrArg c (hv'.2.2.2.2 i j U ψ hl r hr hf μ ν))
  refine ⟨end3_ext fun c => ?_, fun μ ν => end3_ext fun c => ?_⟩
  · have h3 := map_valueI_fst J (i := j) (z := ψ r) (c₁ c) v
    have h4 := map_valueI_fst J (i := i) (z := r) (c₂ c) v
    rw [hQ.valueFst_mul hG hJ hD, h2] at h3
    exact h3.trans h4.symm
  · have h3 := congrFun (congrFun (component_valueI_snd J (i := i) (z := r) (c₂ c) v) μ) ν
    rw [key, component_valueI_snd, hQ.valueSnd_mul _ hG hJ hD, h2, h1]
    exact h3.symm

include ho hv hv'

/-- The complex structure on pairs keeps the values of operators: sections. -/
theorem isZeroForm_valueI : P.IsZeroForm (J.valueI v).1 := by
  refine ⟨fun i => ?_, fun i x hx => ?_, fun i x => ?_, fun i j U ψ hl r hr hf =>
    (valueI_lift J ho hv hv' hl hr hf).1⟩
  · exact (ContDiffOn.const_smul _ (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun α _ =>
      ContDiffOn.sum fun β _ => ((contDiffOn_inv_gram g i μ α).mul
        (J.contDiffOn_toFun i β μ)).smul (hv'.1 i α β))).neg
  · exact end3_ext fun c => by simp [FarTopology.Excision.ComplexField.valueI, hv'.2.1 i x hx]
  · let S : End3 →ₗ⋆[ℝ] End3 := ContinuousLinearMap.adjoint.toLinearEquiv.toLinearMap
    have hS (α β) : S (v.2 i x α β) = -v.2 i x α β := hv'.2.2.1 i x α β
    show S (-((4 : ℝ)⁻¹ • ∑ μ, ∑ α, ∑ β,
      ((g.gram i x)⁻¹ μ α * J.toFun i x β μ) • v.2 i x α β)) = _
    simp only [map_neg, map_sum, LinearMap.map_smulₛₗ, hS, smul_neg, Finset.sum_neg_distrib]
    rfl

/-- The complex structure on pairs keeps the values of operators: two-forms. -/
theorem isTwoForm_valueI : P.IsTwoForm (J.valueI v).2 := by
  refine ⟨fun i μ ν => ?_, fun i x hx => ?_, fun i x μ ν => ?_, fun i x μ ν => ?_,
    fun i j U ψ hl r hr hf => (valueI_lift J ho hv hv' hl hr hf).2⟩
  · have h1 : ContDiffOn ℝ ∞ (fun z => ((J.toFun i z)ᵀ * g.gram i z) μ ν) (A.domain i) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact ContDiffOn.sum fun k _ => (J.contDiffOn_toFun i k μ).mul (g.contDiffOn_gram i k ν)
    exact (h1.smul (hv.1 i)).sub (ContDiffOn.const_smul _ (ContDiffOn.sum fun α _ =>
      ((J.contDiffOn_toFun i α μ).smul (hv'.1 i α ν)).add
        ((J.contDiffOn_toFun i α ν).smul (hv'.1 i μ α))))
  · exact funext fun μ => funext fun ν => end3_ext fun c => by
      simp [FarTopology.Excision.ComplexField.valueI, hv.2.1 i x hx, hv'.2.1 i x hx]
  · let S : End3 →ₗ⋆[ℝ] End3 := ContinuousLinearMap.adjoint.toLinearEquiv.toLinearMap
    have hS (α β) : S (v.2 i x α β) = -v.2 i x α β := hv'.2.2.1 i x α β
    have hS' : S (v.1 i x) = -v.1 i x := hv.2.2.1 i x
    show S (((J.toFun i x)ᵀ * g.gram i x) μ ν • v.1 i x -
      (2 : ℝ)⁻¹ • ∑ α, (J.toFun i x α μ • v.2 i x α ν + J.toFun i x α ν • v.2 i x μ α)) = _
    simp only [map_sub, map_add, map_sum, LinearMap.map_smulₛₗ, hS, hS', smul_neg]
    refine end3_ext fun c => ?_
    simp [FarTopology.Excision.ComplexField.valueI, Fin.sum_univ_four]
    ring
  · by_cases hx : x ∈ A.domain i
    · obtain ⟨Q, hQ⟩ := exists_adapted_at J hx
      refine end3_ext fun c => ?_
      have h1 : (component c v.2 i x)ᵀ = -component c v.2 i x :=
        Matrix.ext fun k l => by simp [component, hv'.2.2.2.1 i x k l]
      have h2 := congrFun (congrFun (hQ.transpose_valueSnd (c (v.1 i x)) h1) μ) ν
      rw [← component_valueI_snd] at h2
      rw [map_neg]
      exact h2
    · exact end3_ext fun c => by
        simp [FarTopology.Excision.ComplexField.valueI, hv.2.1 i x hx, hv'.2.1 i x hx]

omit ho hv in
/-- The complex structure on pairs keeps self-dual two-forms. -/
theorem selfDual_valueI {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i)
    (h : ∀ μ ν, selfDual g v.2 i z μ ν = v.2 i z μ ν) (μ ν : Fin 4) :
    selfDual g (J.valueI v).2 i z μ ν = (J.valueI v).2 i z μ ν := by
  obtain ⟨Q, hQ⟩ := exists_adapted_at J hz
  refine end3_ext fun c => (hodge_component c).2 ?_ μ ν
  have h1 : (component c v.2 i z)ᵀ = -component c v.2 i z :=
    Matrix.ext fun k l => by simp [component, hv'.2.2.2.1 i z k l]
  rw [component_valueI_snd]
  exact hQ.hodge_valueSnd _ h1 ((hodge_component c).1 fun μ ν => congrArg c (h μ ν))

omit ho hv hv'

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M}
  {A₃ : BifoldAtlas 3 (𝓡 3) M S} {g₃ : BifoldMetric A₃} {collar : ℝ × M → W} {T T' : Set ℝ}
  (e : CylindricalEnd g g₃ collar T)

/-- The complex structure on pairs at a point. -/
private def valueMap (i : A.Index) (z : Coord 4) :
    (End3 × (Fin 4 → Fin 4 → End3)) →L[ℝ] End3 × (Fin 4 → Fin 4 → End3) :=
  let p (α β : Fin 4) : (End3 × (Fin 4 → Fin 4 → End3)) →L[ℝ] End3 :=
    (ContinuousLinearMap.proj β ∘L ContinuousLinearMap.proj α) ∘L .snd ℝ End3 _
  .prod (-((4 : ℝ)⁻¹ • ∑ μ, ∑ α, ∑ β, ((g.gram i z)⁻¹ μ α * J.toFun i z β μ) • p α β))
    (.pi fun μ => .pi fun ν => ((J.toFun i z)ᵀ * g.gram i z) μ ν • .fst ℝ End3 _ -
      (2 : ℝ)⁻¹ • ∑ α, (J.toFun i z α μ • p α ν + J.toFun i z α ν • p μ α))

private theorem valueMap_apply (v : FrameZeroForm A × FrameTwoForm A) (i : A.Index) (z : Coord 4) :
    valueMap J i z (valueAt v i z) = valueAt (J.valueI v) i z := by
  refine Prod.ext ?_ (funext fun μ => funext fun ν => ?_)
  · simp [valueMap, valueAt, FarTopology.Excision.ComplexField.valueI]
  · simp [valueMap, valueAt, FarTopology.Excision.ComplexField.valueI]

private theorem contDiffOn_valueMap (i : A.Index) :
    ContDiffOn ℝ ∞ (valueMap J i) (A.domain i) := by
  refine contDiffOn_clm_apply.2 fun v => ?_
  have h1 (μ ν : Fin 4) :
      ContDiffOn ℝ ∞ (fun z => ((J.toFun i z)ᵀ * g.gram i z) μ ν) (A.domain i) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun k _ => (J.contDiffOn_toFun i k μ).mul (g.contDiffOn_gram i k ν)
  refine ContDiffOn.congr (f := fun z => ((-((4 : ℝ)⁻¹ • ∑ μ, ∑ α, ∑ β,
    ((g.gram i z)⁻¹ μ α * J.toFun i z β μ) • v.2 α β),
      fun μ ν => ((J.toFun i z)ᵀ * g.gram i z) μ ν • v.1 -
        (2 : ℝ)⁻¹ • ∑ α, (J.toFun i z α μ • v.2 α ν + J.toFun i z α ν • v.2 μ α)) :
          End3 × (Fin 4 → Fin 4 → End3))) ?_ fun z _ => ?_
  · exact (ContDiffOn.const_smul _ (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun α _ =>
      ContDiffOn.sum fun β _ => ((contDiffOn_inv_gram g i μ α).mul
        (J.contDiffOn_toFun i β μ)).smul contDiffOn_const)).neg.prodMk
      (contDiffOn_pi.2 fun μ => contDiffOn_pi.2 fun ν => ((h1 μ ν).smul contDiffOn_const).sub
        (ContDiffOn.const_smul _ (ContDiffOn.sum fun α _ =>
          ((J.contDiffOn_toFun i α μ).smul contDiffOn_const).add
            ((J.contDiffOn_toFun i α ν).smul contDiffOn_const))))
  · refine Prod.ext ?_ (funext fun μ => funext fun ν => ?_) <;> simp [valueMap]

/-- It is bounded with all derivatives on an end. -/
private theorem exists_bound_valueMap (hT : IsOpen T) (hT' : T' ⊆ T) {ξ : OrbifoldField g₃}
    (hξ : e.HasField J ξ) {i : A₃.Index} {C : Set (Coord 3)} (h : C ⊆ A₃.domain i)
    (hC : IsCompact C) (j : ℕ) : ∃ c : ℝ, ∀ z ∈ {z : Coord 4 | z 0 ∈ T' ∧ spacePart z ∈ C},
      ‖iteratedFDeriv ℝ j (valueMap J (e.index i)) z‖ ≤ c :=
  exists_bound_of_time hT hT' (A₃.isOpen_domain i) h hC
    (by simpa only [e.domain_index] using contDiffOn_valueMap J (e.index i))
    (fun t ht t' ht' x hx => by
      simp only [valueMap, ComplexCobordism.toFun_eq_of_time e hξ ht ht' hx,
        e.gram_index i t ht x hx, e.gram_index i t' ht' x hx]) j

end GaugeAnalysis.ComplexField

namespace GaugeAnalysis.ComplexCobordism

open GaugeAnalysis.ComplexField

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  (X : CobordismData a b left right S₄ w₄ φ₄) (c : MarkedConnection X.atlas univ w₄)

/-- The complex structure carries the weighted Sobolev spaces of pairs to themselves. -/
theorem valueI_mem_values {ε : ℝ} {v : FrameZeroForm X.atlas × FrameTwoForm X.atlas}
    (hv : v ∈ X.values c ε) : X.complexField.valueI v ∈ X.values c ε := by
  obtain ⟨φ, hφ, h⟩ := hv
  have h' := h.apply (fun n => contDiffOn_valueAt (hφ n).1 (hφ n).2.1)
    (contDiffOn_valueMap X.complexField)
    (fun i C hC hc j _ => exists_bound_valueMap X.complexField X.leftEnd isOpen_Iio
      (Iic_subset_Iio.2 (by norm_num)) X.hasField_left hC hc j)
    (fun i C hC hc j _ => exists_bound_valueMap X.complexField X.rightEnd isOpen_Ioi
      (Ici_subset_Ioi.2 (by norm_num)) X.hasField_right hC hc j)
  simp only [valueMap_apply] at h'
  exact ⟨fun n => X.complexField.valueI (φ n), fun n =>
    ⟨isZeroForm_valueI X.complexField X.isOriented (hφ n).1 (hφ n).2.1,
      isTwoForm_valueI X.complexField X.isOriented (hφ n).1 (hφ n).2.1,
      fun i z hz μ ν => selfDual_valueI X.complexField (hφ n).2.1 hz ((hφ n).2.2.1 i z hz) μ ν,
      (hφ n).2.2.2.mono fun i z _ hz => by rw [← valueMap_apply, hz, map_zero]⟩, h'⟩

end GaugeAnalysis.ComplexCobordism
