/-
The linearisation in a chart with a gauge and an orthonormal coframe as a system on blocks.
-/
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Coframe
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Pointwise
import Canon.Lemmas.Gauge.NahmPole.Components
import Canon.Lemmas.Gauge.NahmPole.Operator
import Canon.Lemmas.Gauge.Stabilizer

/-!
# The local model in a chart

In an oriented chart, a gauge and an orthonormal coframe of positive determinant, both smooth up
to the boundary, turn pairs of one-forms with values in the Lie algebra into blocks and the values
of the equations into blocks, and the linearisation becomes `∑ a_μ ∂_μ + b` with the symbols of
the rows of the inverse coframe, a system of Dirac type for the inverse Gram matrix.

## Main definitions

* `KapustinWitten.IsGaugedCoframe g φ G e u v`: the data.
* `KapustinWitten.frameField`, `KapustinWitten.frameReading`: the blocks of pairs of one-forms.
* `KapustinWitten.frameValue`, `KapustinWitten.frameValueInv`: the blocks of values.
* `KapustinWitten.frameSymbol`, `KapustinWitten.frameZero`: the coefficients of the system.

## Main results

* `KapustinWitten.IsGaugedCoframe.linearizationAt_frameField`: the system.
* `KapustinWitten.IsGaugedCoframe.frameSystem_reading`: the system on readings.
* `KapustinWitten.IsGaugedCoframe.inner_frameSymbol_add`: the relations of Dirac type.
-/

open Set Filter Topology NahmPole
open scoped Manifold ContDiff Bundle Matrix RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The pairs of one-forms with given blocks in the coframe `e` and the gauge `u`. -/
def frameField (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (u v : Coord → 𝔸) (inc : V →ₗ[ℝ] 𝔸)
    (z : Coord) : Blocks V →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸) :=
  LinearMap.toContinuousLinearMap (fieldMap (e z)ᵀ (LinearMap.mulLeftRight ℝ (u z, v z)) inc)

/-- The blocks of a pair of one-forms in the coframe `e` and the gauge `u`. -/
def frameReading (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (u v : Coord → 𝔸) (proj : 𝔸 →ₗ[ℝ] V)
    (z : Coord) : (Fin 4 → 𝔸) × (Fin 4 → 𝔸) →L[ℝ] Blocks V :=
  LinearMap.toContinuousLinearMap (fieldInv ((e z)⁻¹)ᵀ (LinearMap.mulLeftRight ℝ (v z, u z)) proj)

/-- The values of the equations with given blocks in the coframe `e` and the gauge `u`. -/
def frameValue (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (u v : Coord → 𝔸) (inc : V →ₗ[ℝ] 𝔸)
    (z : Coord) : Blocks V →L[ℝ] Target 𝔸 :=
  LinearMap.toContinuousLinearMap (valueMap (e z)ᵀ (LinearMap.mulLeftRight ℝ (u z, v z)) inc)

/-- The blocks of a value of the equations in the coframe `e` and the gauge `u`. -/
def frameValueInv (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (u v : Coord → 𝔸) (proj : 𝔸 →ₗ[ℝ] V)
    (z : Coord) : Target 𝔸 →L[ℝ] Blocks V :=
  LinearMap.toContinuousLinearMap (valueInv ((e z)⁻¹)ᵀ (LinearMap.mulLeftRight ℝ (v z, u z)) proj)

/-- The symbol of the system along the `μ`-th coordinate. -/
def frameSymbol (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4) (z : Coord) :
    Blocks V →L[ℝ] Blocks V :=
  symbolMap ((e z)⁻¹ μ)

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}

/-- The zero order term of the system. -/
def frameZero (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (F : Fields P) (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι)
    (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (u v : Coord → 𝔸) (inc : V →ₗ[ℝ] 𝔸)
    (proj : 𝔸 →ₗ[ℝ] V) (z : Coord) : Blocks V →L[ℝ] Blocks V :=
  LinearMap.toContinuousLinearMap (zeroOrder (gram g φ z) (divCoeff (gram g φ) (domain φ) z)
    (F.connectionIn φ i z) (F.higgsIn φ i z)
    (fieldMap (e z)ᵀ (LinearMap.mulLeftRight ℝ (u z, v z)) inc)
    (fun μ => (fderivWithin ℝ (frameField e u v inc) (domain φ) z (Pi.single μ 1)).toLinearMap)
    (valueInv ((e z)⁻¹)ᵀ (LinearMap.mulLeftRight ℝ (v z, u z)) proj))

/-- A gauge and an orthonormal coframe of positive determinant on the chart `φ`, smooth up to the
boundary. -/
structure IsGaugedCoframe (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞
      (EuclideanSpace ℝ (Fin 4)) (fun x : W => TangentSpace (𝓡∂ 4) x))
    (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (G : Submonoid 𝔸)
    (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (u v : Coord → 𝔸) : Prop where
  /-- The coframe is smooth. -/
  contDiffOn_coframe : ∀ a b, ContDiffOn ℝ ∞ (fun z => e z a b) (domain φ)
  /-- The gauge is smooth. -/
  contDiffOn_gauge : ContDiffOn ℝ ∞ u (domain φ) ∧ ContDiffOn ℝ ∞ v (domain φ)
  /-- The coframe is positively oriented. -/
  det_pos : ∀ z ∈ domain φ, 0 < (e z).det
  /-- The coframe is orthonormal. -/
  transpose_mul_self : ∀ z ∈ domain φ, (e z)ᵀ * e z = gram g φ z
  /-- The gauge has values in the group and `v` is its inverse. -/
  gauge : ∀ z ∈ domain φ, u z ∈ G ∧ v z ∈ G ∧ u z * v z = 1 ∧ v z * u z = 1

section Smooth

variable {D : Set Coord} {k : WithTop ℕ∞}

omit [FiniteDimensional ℝ 𝔸] in
/-- A one-form moved by smooth factors is smooth. -/
theorem contDiffOn_formChange {J : Coord → Matrix (Fin 4) (Fin 4) ℝ}
    (hJ : ∀ a b, ContDiffOn ℝ k (fun z => J z a b) D) {u v : Coord → 𝔸}
    (hu : ContDiffOn ℝ k u D) (hv : ContDiffOn ℝ k v D) {p : Coord → Fin 4 → 𝔸}
    (hp : ∀ a, ContDiffOn ℝ k (fun z => p z a) D) :
    ContDiffOn ℝ k (fun z => formChange (J z) (LinearMap.mulLeftRight ℝ (u z, v z)) (p z)) D := by
  refine contDiffOn_pi.2 fun μ => ?_
  simp only [formChange, LinearMap.coe_mk, AddHom.coe_mk, pullOne, LinearMap.mulLeftRight_apply]
  exact ContDiffOn.sum fun a _ => (hJ μ a).smul ((hu.mul (hp a)).mul hv)

omit [FiniteDimensional ℝ 𝔸] in
/-- A value of the equations moved by smooth factors is smooth. -/
theorem contDiffOn_valueChange {J : Coord → Matrix (Fin 4) (Fin 4) ℝ}
    (hJ : ∀ a b, ContDiffOn ℝ k (fun z => J z a b) D) {u v : Coord → 𝔸}
    (hu : ContDiffOn ℝ k u D) (hv : ContDiffOn ℝ k v D) {p : Coord → Target 𝔸}
    (hp : ContDiffOn ℝ k p D) :
    ContDiffOn ℝ k (fun z => valueChange (J z) (LinearMap.mulLeftRight ℝ (u z, v z)) (p z)) D := by
  simp only [valueChange, LinearMap.coe_mk, AddHom.coe_mk, pullTarget, conjTarget,
    LinearMap.mulLeftRight_apply]
  refine ContDiffOn.prodMk (contDiffOn_pi.2 fun μ => contDiffOn_pi.2 fun ν =>
    ContDiffOn.sum fun κ _ => ContDiffOn.sum fun l _ => ((hJ μ κ).mul (hJ ν l)).smul
      ((hu.mul (contDiffOn_pi.1 (contDiffOn_pi.1 hp.fst κ) l)).mul hv))
    (ContDiffOn.prodMk ((hu.mul hp.snd.fst).mul hv) ((hu.mul hp.snd.snd).mul hv))

omit [FiniteDimensional ℝ 𝔸] in
/-- The linearisation of smooth jets at smooth data is smooth. -/
theorem contDiffOn_linearization {h : Coord → Matrix (Fin 4) (Fin 4) ℝ}
    (hd : ContDiffOn ℝ k (fun z => Real.sqrt (h z).det) D)
    (hi : ∀ μ ν, ContDiffOn ℝ k (fun z => (h z)⁻¹ μ ν) D) {c : Coord → Fin 4 → ℝ}
    (hc : ∀ ν, ContDiffOn ℝ k (fun z => c z ν) D) {A Φ : Coord → Fin 4 → 𝔸}
    (hA : ∀ μ, ContDiffOn ℝ k (fun z => A z μ) D) (hΦ : ∀ μ, ContDiffOn ℝ k (fun z => Φ z μ) D)
    {j : Coord → OneJet 𝔸 × OneJet 𝔸} (hj : ContDiffOn ℝ k j D) :
    ContDiffOn ℝ k (fun z => jetLinearization (h z) (c z) (A z) (Φ z) (j z)) D := by
  have ha : ∀ ν, ContDiffOn ℝ k (fun z => (j z).1.1 ν) D := fun ν => contDiffOn_pi.1 hj.fst.fst ν
  have hp : ∀ ν, ContDiffOn ℝ k (fun z => (j z).2.1 ν) D := fun ν => contDiffOn_pi.1 hj.snd.fst ν
  have hda : ∀ μ ν, ContDiffOn ℝ k (fun z => (j z).1.2 μ ν) D := fun μ ν =>
    contDiffOn_pi.1 (contDiffOn_pi.1 hj.fst.snd μ) ν
  have hdp : ∀ μ ν, ContDiffOn ℝ k (fun z => (j z).2.2 μ ν) D := fun μ ν =>
    contDiffOn_pi.1 (contDiffOn_pi.1 hj.snd.snd μ) ν
  have hbr : ∀ {p q : Coord → 𝔸}, ContDiffOn ℝ k p D → ContDiffOn ℝ k q D →
      ContDiffOn ℝ k (fun z => p z * q z - q z * p z) D := fun hp hq =>
    (hp.mul hq).sub (hq.mul hp)
  have hdiv : ∀ {p : Fin 4 → Coord → 𝔸} {q : Fin 4 → Fin 4 → Coord → 𝔸},
      (∀ ν, ContDiffOn ℝ k (p ν) D) → (∀ μ ν, ContDiffOn ℝ k (q μ ν) D) →
      ContDiffOn ℝ k (fun z => divergence (h z)⁻¹ (c z) (A z)
        ((fun ν => p ν z, fun μ ν => q μ ν z) : OneJet 𝔸)) D := fun hp hq =>
    (ContDiffOn.sum fun ν _ => (hc ν).smul (hp ν)).add (ContDiffOn.sum fun μ _ =>
      ContDiffOn.sum fun ν _ => (hi μ ν).smul ((hq μ ν).add (hbr (hA μ) (hp ν))))
  simp only [jetLinearization]
  refine ContDiffOn.prodMk (contDiffOn_pi.2 fun μ => contDiffOn_pi.2 fun ν => ?_)
    (ContDiffOn.prodMk ?_ ?_)
  · refine ((((((hda μ ν).sub (hda ν μ)).add (hbr (hA μ) (ha ν))).sub (hbr (hA ν) (ha μ))).sub
      ((hbr (hΦ μ) (hp ν)).sub (hbr (hΦ ν) (hp μ))))).add ?_
    simp only [starTwo]
    exact (hd.div_const 2).smul (ContDiffOn.sum fun γ _ => ContDiffOn.sum fun δ _ =>
      ContDiffOn.sum fun κ _ => ContDiffOn.sum fun l _ =>
      ((contDiffOn_const.mul (hi γ κ)).mul (hi δ l)).smul
        (((((hdp κ l).sub (hdp l κ)).add (hbr (hA κ) (hp l))).sub (hbr (hA l) (hp κ))).add
          ((hbr (ha κ) (hΦ l)).sub (hbr (ha l) (hΦ κ)))))
  · exact (hdiv hp hdp).add (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (hi μ ν).smul (hbr (ha μ) (hΦ ν)))
  · exact ((hdiv ha hda).add (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (hi μ ν).smul (hbr (hΦ μ) (hp ν)))).neg

end Smooth

omit [FiniteDimensional ℝ 𝔸] in
/-- The conjugation by a unit is an automorphism with the conjugation by the inverse. -/
theorem mulLeftRight_automorphism {u v : 𝔸} (huv : u * v = 1) (hvu : v * u = 1) :
    (∀ X Y, LinearMap.mulLeftRight ℝ (u, v) (X * Y) =
        LinearMap.mulLeftRight ℝ (u, v) X * LinearMap.mulLeftRight ℝ (u, v) Y) ∧
      LinearMap.mulLeftRight ℝ (u, v) ∘ₗ LinearMap.mulLeftRight ℝ (v, u) = LinearMap.id ∧
      LinearMap.mulLeftRight ℝ (v, u) ∘ₗ LinearMap.mulLeftRight ℝ (u, v) = LinearMap.id := by
  refine ⟨fun X Y => ?_, LinearMap.ext fun X => ?_, LinearMap.ext fun X => ?_⟩ <;>
    simp only [LinearMap.mulLeftRight_apply, LinearMap.comp_apply, LinearMap.id_coe, id_eq]
  · simp only [mul_assoc]
    rw [← mul_assoc v u, hvu, one_mul]
  · rw [← mul_assoc, ← mul_assoc, huv, one_mul, mul_assoc, huv, mul_one]
  · rw [← mul_assoc, ← mul_assoc, hvu, one_mul, mul_assoc, hvu, mul_one]

namespace IsGaugedCoframe

variable {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {o : Manifold.Orientation (𝓡∂ 4) W}
  {e : Coord → Matrix (Fin 4) (Fin 4) ℝ} {u v : Coord → 𝔸}
  (h : IsGaugedCoframe g φ G e u v)
  {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}

include h

omit [FiniteDimensional ℝ 𝔸] in
/-- The entries of the inverse coframe are smooth. -/
theorem contDiffOn_inv_coframe (a b : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => (e z)⁻¹ a b) (domain φ) :=
  contDiffOn_inv_apply h.contDiffOn_coframe (fun z hz => (h.det_pos z hz).ne') a b

variable (inc proj) in
/-- The maps of the frame are smooth up to the boundary. -/
theorem contDiffOn_frame :
    ContDiffOn ℝ ∞ (frameField e u v inc) (domain φ) ∧
      ContDiffOn ℝ ∞ (frameReading e u v proj) (domain φ) ∧
      ContDiffOn ℝ ∞ (frameValue e u v inc) (domain φ) ∧
      ContDiffOn ℝ ∞ (frameValueInv e u v proj) (domain φ) := by
  obtain ⟨hu, hv⟩ := h.contDiffOn_gauge
  have hK : ∀ a b, ContDiffOn ℝ ∞ (fun z => ((e z)⁻¹)ᵀ a b) (domain φ) := fun a b =>
    h.contDiffOn_inv_coframe b a
  have hJ : ∀ a b, ContDiffOn ℝ ∞ (fun z => (e z)ᵀ a b) (domain φ) := fun a b =>
    h.contDiffOn_coframe b a
  refine ⟨contDiffOn_clm_apply.2 fun x => ?_, contDiffOn_clm_apply.2 fun x => ?_,
    contDiffOn_clm_apply.2 fun x => ?_, contDiffOn_clm_apply.2 fun x => ?_⟩
  · exact (contDiffOn_formChange hJ hu hv (p := fun _ => (unblock inc x).1)
      fun _ => contDiffOn_const).prodMk (contDiffOn_formChange hJ hu hv
        (p := fun _ => (unblock inc x).2) fun _ => contDiffOn_const)
  · exact (LinearMap.toContinuousLinearMap (reblock proj)).contDiff.comp_contDiffOn
      ((contDiffOn_formChange hK hv hu (p := fun _ => x.1) fun _ => contDiffOn_const).prodMk
        (contDiffOn_formChange hK hv hu (p := fun _ => x.2) fun _ => contDiffOn_const))
  · exact contDiffOn_valueChange hJ hu hv
      (p := fun _ => blockValue (mapPair inc (blockEquiv V x))) contDiffOn_const
  · exact (LinearMap.toContinuousLinearMap ((blockEquiv V).symm.toLinearMap ∘ₗ
      mapPair proj ∘ₗ valueBlock)).contDiff.comp_contDiffOn
        (contDiffOn_valueChange hK hv hu (p := fun _ => x) contDiffOn_const)

omit [FiniteDimensional ℝ 𝔸] in
/-- The symbols are smooth up to the boundary. -/
theorem contDiffOn_frameSymbol (μ : Fin 4) :
    ContDiffOn ℝ ∞ (frameSymbol (V := V) e μ) (domain φ) :=
  contDiffOn_symbolMap (contDiffOn_pi.2 fun a => h.contDiffOn_inv_coframe μ a)

omit [FiniteDimensional ℝ 𝔸] [FiniteDimensional ℝ V] in
theorem transpose_mul_inv {z : Coord} (hz : z ∈ domain φ) :
    (e z)ᵀ * ((e z)⁻¹)ᵀ = 1 ∧ ((e z)⁻¹)ᵀ * (e z)ᵀ = 1 ∧ 0 < (e z)ᵀ.det ∧
      gram g φ z = (e z)ᵀ * (e z)ᵀᵀ := by
  have hu : IsUnit (e z).det := isUnit_iff_ne_zero.2 (h.det_pos z hz).ne'
  refine ⟨?_, ?_, by rw [Matrix.det_transpose]; exact h.det_pos z hz,
    by rw [Matrix.transpose_transpose, h.transpose_mul_self z hz]⟩
  · rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hu, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hu, Matrix.transpose_one]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ 𝔸] in
/-- The gauge is an automorphism with the inverse gauge. -/
theorem gauge_automorphism {z : Coord} (hz : z ∈ domain φ) :
    (∀ X Y, LinearMap.mulLeftRight ℝ (u z, v z) (X * Y) =
        LinearMap.mulLeftRight ℝ (u z, v z) X * LinearMap.mulLeftRight ℝ (u z, v z) Y) ∧
      LinearMap.mulLeftRight ℝ (u z, v z) ∘ₗ LinearMap.mulLeftRight ℝ (v z, u z) =
        LinearMap.id ∧
      LinearMap.mulLeftRight ℝ (v z, u z) ∘ₗ LinearMap.mulLeftRight ℝ (u z, v z) =
        LinearMap.id :=
  mulLeftRight_automorphism (h.gauge z hz).2.2.1 (h.gauge z hz).2.2.2

omit [FiniteDimensional ℝ V] in
/-- The gauge keeps the span of the Lie algebra. -/
theorem gauge_mem (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    {z : Coord} (hz : z ∈ domain φ) :
    (∀ X ∈ LinearMap.range inc, LinearMap.mulLeftRight ℝ (u z, v z) X ∈ LinearMap.range inc) ∧
      ∀ X ∈ LinearMap.range inc, LinearMap.mulLeftRight ℝ (v z, u z) X ∈ LinearMap.range inc := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  obtain ⟨hu, hv, huv, hvu⟩ := h.gauge z hz
  rw [hinc]
  exact ⟨fun X hX => Gauge.units_conj_mem_span_lieAlgebra ⟨u z, v z, huv, hvu⟩ hu hv hX,
    fun X hX => Gauge.units_conj_mem_span_lieAlgebra ⟨v z, u z, hvu, huv⟩ hv hu hX⟩

/-- The reading of the fields of blocks. -/
theorem frameReading_frameField (hproj : ∀ X, proj (inc X) = X) {z : Coord} (hz : z ∈ domain φ)
    (x : Blocks V) : frameReading e u v proj z (frameField e u v inc z x) = x :=
  fieldInv_fieldMap (h.transpose_mul_inv hz).2.1 (h.gauge_automorphism hz).2.2 hproj x

/-- The fields of the reading of a pair with values in the Lie algebra. -/
theorem frameField_frameReading (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X) {z : Coord} (hz : z ∈ domain φ)
    {p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)} (hp : p ∈ fieldValues G) :
    frameField e u v inc z (frameReading e u v proj z p) = p :=
  fieldMap_fieldInv (h.transpose_mul_inv hz).1 (h.gauge_automorphism hz).2.1 hproj
    (h.gauge_mem hinc hz).2 fun ν => by rw [hinc]; exact hp ν

/-- The fields of blocks have values in the Lie algebra. -/
theorem frameField_mem (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    {z : Coord} (hz : z ∈ domain φ) (x : Blocks V) :
    frameField e u v inc z x ∈ fieldValues G := fun ν => by
  rw [← hinc]
  exact fieldMap_mem (h.gauge_mem hinc hz).1 x ν

/-- The blocks of the values of blocks. -/
theorem frameValueInv_frameValue (hproj : ∀ X, proj (inc X) = X) {z : Coord} (hz : z ∈ domain φ)
    (x : Blocks V) : frameValueInv e u v proj z (frameValue e u v inc z x) = x :=
  valueInv_valueMap (h.transpose_mul_inv hz).2.1 (h.gauge_automorphism hz).2.2 hproj x

/-- The values of the blocks of a value of the equations. -/
theorem frameValue_frameValueInv
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X) {z : Coord} (hz : z ∈ domain φ) {w : Target 𝔸}
    (hw : w ∈ equationValues G) :
    frameValue e u v inc z (frameValueInv e u v proj z w) = w :=
  valueMap_valueInv (h.transpose_mul_inv hz).1 (h.gauge_automorphism hz).2.1 hproj
    (h.gauge_mem hinc hz).2 (by rw [hinc]; exact hw)

/-- The derivatives of the fields of blocks have values in the Lie algebra. -/
theorem fderivWithin_frameField_mem
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X) {z : Coord} (hz : z ∈ domain φ) (ξ : Coord) (x : Blocks V) :
    fderivWithin ℝ (frameField e u v inc) (domain φ) z ξ x ∈ fieldValues G := by
  let L : 𝔸 →ₗ[ℝ] 𝔸 := inc ∘ₗ proj
  let Pj : (Fin 4 → 𝔸) × (Fin 4 → 𝔸) →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸) :=
    LinearMap.toContinuousLinearMap (mapPair L)
  have hM := (h.contDiffOn_frame inc proj).1
  have hfix : ∀ p ∈ fieldValues G, Pj p = p := fun p hp => by
    have hL : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), L X = X := fun X hX => by
      rw [← hinc] at hX
      obtain ⟨Y, rfl⟩ := hX
      simp [L, hproj]
    exact Prod.ext (funext fun ν => hL _ (hp ν).1) (funext fun ν => hL _ (hp ν).2)
  have hd : HasFDerivWithinAt (frameField e u v inc) (fderivWithin ℝ (frameField e u v inc)
      (domain φ) z) (domain φ) z :=
    ((hM z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  set Q := fderivWithin ℝ (frameField e u v inc) (domain φ) z
  have hd1 := (ContinuousLinearMap.apply ℝ ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) x).hasFDerivAt
    |>.comp_hasFDerivWithinAt z hd
  have hd2 := Pj.hasFDerivAt.comp_hasFDerivWithinAt z hd1
  have heq : EqOn (Pj ∘ (ContinuousLinearMap.apply ℝ ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) x) ∘
      frameField e u v inc)
      ((ContinuousLinearMap.apply ℝ ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) x) ∘ frameField e u v inc)
      (domain φ) := fun y hy => hfix _ (h.frameField_mem hinc hy x)
  have key := ((uniqueDiffOn_domain φ) z hz).eq (hd2.congr (fun y hy => (heq hy).symm)
    (heq hz).symm) hd1
  have hk : Pj (Q ξ x) = Q ξ x := DFunLike.congr_fun key ξ
  rw [← hk]
  intro ν
  rw [← hinc]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

variable (F : Fields P) {i : P.ι}

omit h [FiniteDimensional ℝ V] [FiniteDimensional ℝ 𝔸] in
theorem connectionIn_higgsIn_mem_range
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι) (z : Coord) :
    (∀ μ, F.connectionIn φ i z μ ∈ LinearMap.range inc) ∧
      ∀ μ, F.higgsIn φ i z μ ∈ LinearMap.range inc := by
  rw [hinc]
  exact ⟨fun μ => (connectionIn_higgsIn_mem F φ i z μ).1,
    fun μ => (connectionIn_higgsIn_mem F φ i z μ).2⟩

/-- **The linearisation as a system on the blocks.** -/
theorem linearizationAt_frameField
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {z : Coord} (hz : z ∈ domain φ) (hpos : 0 < z 3) (x : Blocks V) (dx : Fin 4 → Blocks V) :
    linearization g F φ i z
        (((frameField e u v inc z x).1, fun μ => (frameField e u v inc z (dx μ) +
            fderiv ℝ (frameField e u v inc) z (Pi.single μ 1) x).1),
          ((frameField e u v inc z x).2, fun μ => (frameField e u v inc z (dx μ) +
            fderiv ℝ (frameField e u v inc) z (Pi.single μ 1) x).2)) =
      frameValue e u v inc z (∑ μ, frameSymbol e μ z (dx μ) +
        frameZero g F φ i e u v inc proj z x) := by
  have hdn : domain φ ∈ 𝓝 z :=
    mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hpos⟩) inter_subset_left
  rw [← fderivWithin_of_mem_nhds hdn]
  obtain ⟨hJK, -, hJ, hg⟩ := h.transpose_mul_inv hz
  obtain ⟨hm, hσ, -⟩ := h.gauge_automorphism hz
  obtain ⟨hA, hΦ⟩ := connectionIn_higgsIn_mem_range F hinc φ i z
  have key := linearization_fieldMap (g := gram g φ z) hJ hg hJK hm hσ hproj
    (h.gauge_mem hinc hz).1 (h.gauge_mem hinc hz).2 (by rw [hinc]; exact hlie)
    (divCoeff (gram g φ) (domain φ) z) hA hΦ
    (dM := fun μ => (fderivWithin ℝ (frameField e u v inc) (domain φ) z
      (Pi.single μ 1)).toLinearMap)
    (fun μ x ν => by
      rw [hinc]
      exact h.fderivWithin_frameField_mem hinc hproj hz _ x ν) x dx
  refine Eq.trans (congrArg (jetLinearization _ _ _ _) ?_) key
  simp [valueJet, derivJet, frameField]

/-- **The system reads the linearisation.** -/
theorem frameSystem_reading (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {z : Coord} (hz : z ∈ domain φ) (hpos : 0 < z 3) {p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
    (hp : p ∈ fieldValues G) {q : Fin 4 → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
    (hq : ∀ μ, q μ ∈ fieldValues G) :
    ∑ μ, frameSymbol e μ z (frameReading e u v proj z (q μ) +
          fderiv ℝ (frameReading e u v proj) z (Pi.single μ 1) p) +
        frameZero g F φ i e u v inc proj z (frameReading e u v proj z p) =
      frameValueInv e u v proj z (linearization g F φ i z
        ((p.1, fun μ => (q μ).1), (p.2, fun μ => (q μ).2))) := by
  have hO : domain φ ∩ {w | 0 < w 3} ∈ 𝓝 z :=
    (isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hpos⟩
  obtain ⟨hM, hN, -, -⟩ := h.contDiffOn_frame inc proj
  have hdn : domain φ ∈ 𝓝 z := mem_of_superset hO inter_subset_left
  have hdM : HasFDerivAt (frameField e u v inc) (fderiv ℝ (frameField e u v inc) z) z :=
    ((hM.contDiffAt hdn).differentiableAt (by simp)).hasFDerivAt
  have hdN : HasFDerivAt (frameReading e u v proj) (fderiv ℝ (frameReading e u v proj) z) z :=
    ((hN.contDiffAt hdn).differentiableAt (by simp)).hasFDerivAt
  have hd := hdM.clm_apply (hdN.clm_apply (hasFDerivAt_const p z))
  have hconst : HasFDerivAt (fun y => frameField e u v inc y (frameReading e u v proj y p))
      (0 : Coord →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) z :=
    (hasFDerivAt_const p z).congr_of_eventuallyEq
      (eventually_of_mem hO fun y hy => h.frameField_frameReading hinc hproj hy.1 hp)
  have key := hd.unique hconst
  have hzero : ∀ μ : Fin 4, frameField e u v inc z
      (fderiv ℝ (frameReading e u v proj) z (Pi.single μ 1) p) +
      fderiv ℝ (frameField e u v inc) z (Pi.single μ 1) (frameReading e u v proj z p) = 0 :=
    fun μ => by simpa using DFunLike.congr_fun key (Pi.single μ 1 : Coord)
  have hsys := h.linearizationAt_frameField F (i := i) hinc hproj hlie hz hpos
    (frameReading e u v proj z p)
    fun μ => frameReading e u v proj z (q μ) +
      fderiv ℝ (frameReading e u v proj) z (Pi.single μ 1) p
  rw [h.frameField_frameReading hinc hproj hz hp] at hsys
  have hjets : ∀ μ, frameField e u v inc z (frameReading e u v proj z (q μ) +
      fderiv ℝ (frameReading e u v proj) z (Pi.single μ 1) p) +
      fderiv ℝ (frameField e u v inc) z (Pi.single μ 1) (frameReading e u v proj z p) = q μ :=
    fun μ => by
      rw [map_add, add_assoc, hzero μ, add_zero, h.frameField_frameReading hinc hproj hz (hq μ)]
  simp only [hjets] at hsys
  rw [hsys, h.frameValueInv_frameValue hproj hz]

/-- The zero order term is smooth where `y > 0`. -/
theorem contDiffOn_frameZero (hφ : IsOrientedChart o φ) (hi : φ.source ⊆ P.baseSet i) :
    ContDiffOn ℝ ∞ (frameZero g F φ i e u v inc proj) (domain φ ∩ {z | 0 < z 3}) := by
  obtain ⟨hM, -, -, hI⟩ := h.contDiffOn_frame inc proj
  refine contDiffOn_clm_apply.2 fun x => ?_
  have hsub : domain φ ∩ {z | 0 < z 3} ⊆ domain φ := inter_subset_left
  refine (hI.mono hsub).clm_apply (contDiffOn_linearization
    ((contDiffOn_sqrt_det g hφ).mono hsub) (fun μ ν => (contDiffOn_gram_inv g hφ μ ν).mono hsub)
    (fun ν => (contDiffOn_divCoeff g hφ ν).mono hsub)
    (fun μ z hz => ((contDiffAt_connectionIn_higgsIn F hφ.1 hi hz.1 hz.2 μ).1).contDiffWithinAt)
    (fun μ z hz => ((contDiffAt_connectionIn_higgsIn F hφ.1 hi hz.1 hz.2 μ).2).contDiffWithinAt)
    ?_)
  have hMx : ContDiffOn ℝ ∞ (fun z => frameField e u v inc z x) (domain φ) :=
    hM.clm_apply contDiffOn_const
  have hdMx : ∀ μ : Fin 4, ContDiffOn ℝ ∞
      (fun z => fderivWithin ℝ (frameField e u v inc) (domain φ) z (Pi.single μ 1) x) (domain φ) :=
    fun μ => ((hM.fderivWithin (uniqueDiffOn_domain φ) le_rfl).clm_apply contDiffOn_const).clm_apply
      contDiffOn_const
  refine ((LinearMap.toContinuousLinearMap (valueJet (𝔸 := 𝔸))).contDiff.comp_contDiffOn
    (hMx.mono hsub)).add ((LinearMap.toContinuousLinearMap (derivJet (𝔸 := 𝔸))).contDiff
    |>.comp_contDiffOn (contDiffOn_pi.2 fun μ => (hdMx μ).mono hsub))

omit [FiniteDimensional ℝ 𝔸] in
/-- The symbols satisfy the relations of a system of Dirac type for the inverse Gram matrix. -/
theorem inner_frameSymbol_add {z : Coord} (hz : z ∈ domain φ) (μ ν : Fin 4) (x y : Blocks V) :
    ⟪frameSymbol e μ z x, frameSymbol e ν z y⟫ + ⟪frameSymbol e ν z x, frameSymbol e μ z y⟫ =
      2 * (gram g φ z)⁻¹ μ ν * ⟪x, y⟫ := by
  rw [frameSymbol, frameSymbol, inner_symbolMap_add, ← h.transpose_mul_self z hz,
    Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, Matrix.mul_apply]
  rfl

omit [FiniteDimensional ℝ 𝔸] [FiniteDimensional ℝ V] in
/-- The inverse Gram matrix is positive. -/
theorem sum_gram_inv_pos {z : Coord} (hz : z ∈ domain φ) {p : Fin 4 → Blocks V} (hp : p ≠ 0) :
    0 < ∑ μ, ∑ ν, (gram g φ z)⁻¹ μ ν * ⟪p μ, p ν⟫ := by
  obtain ⟨c, hc, hle⟩ := exists_form_bound (V := Blocks V) (K := {z}) isCompact_singleton
    (F := fun y => (e y)⁻¹) (continuousOn_singleton _ z) fun y hy => by
      rw [hy]
      exact (Matrix.isUnit_nonsing_inv_det _
        (isUnit_iff_ne_zero.2 (h.det_pos z hz).ne')).ne_zero
  obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hp
  have hlt : 0 < c * ∑ μ, ‖p μ‖ ^ 2 := mul_pos hc (Finset.sum_pos' (fun ν _ => sq_nonneg _)
    ⟨μ, Finset.mem_univ μ, by positivity⟩)
  refine hlt.trans_le ((hle z rfl p).trans_eq ?_)
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [← h.transpose_mul_self z hz, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
    Matrix.mul_apply]
  rfl

end IsGaugedCoframe

end KapustinWitten

end
