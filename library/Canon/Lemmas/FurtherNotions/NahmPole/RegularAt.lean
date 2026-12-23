/-
Fields that are polyhomogeneous near a boundary point.
-/
import Canon.Gauge.NahmPole.PolyhomogeneousFields
import Canon.Lemmas.FurtherNotions.NahmPole.CoreDomain
import Canon.Lemmas.FurtherNotions.NahmPole.PolyhomogeneousAt

/-!
# Fields that are polyhomogeneous near a boundary point

Polyhomogeneity near a boundary point depends neither on the chart nor on the trivialisation.

## Main definitions

* `FurtherNotions.NahmPole.IsRegularAt F x`: the fields are polyhomogeneous near the boundary point `x`.
-/

open Set Filter Gauge KapustinWitten KapustinWitten.StatementNotions
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace FurtherNotions.NahmPole

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- Fields in the gauge `u`, in the gauge `u⁻¹`. -/
theorem gauge_inverse {U : Set Coord} (hU : IsOpen U) {u v : Coord → 𝔸}
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) (huv : ∀ z ∈ U, u z * v z = 1) {z : Coord}
    (hz : z ∈ U) (a : 𝔸) (μ : Fin 4) :
    u z * (v z * a * u z + v z * fderiv ℝ u z (Pi.single μ 1)) * v z +
      u z * fderiv ℝ v z (Pi.single μ 1) = a := by
  have hd : ∀ p : Coord → 𝔸, ContDiffOn ℝ ∞ p U → DifferentiableAt ℝ p z := fun p hp =>
    (hp.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have he : (fun w => u w * v w) =ᶠ[𝓝 z] fun _ => 1 := mem_of_superset (hU.mem_nhds hz) huv
  have h0 := congrArg (fun L : Coord →L[ℝ] 𝔸 => L (Pi.single μ 1)) he.fderiv_eq
  simp only [fderiv_fun_mul' (hd u hu) (hd v hv), fderiv_fun_const, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    Pi.zero_apply, _root_.zero_apply] at h0
  simp only [mul_add, add_mul, ← mul_assoc, huv z hz, one_mul]
  rw [mul_assoc a, huv z hz, mul_one, add_assoc, add_comm (_ * v z), h0, add_zero]

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {F : Fields P}

/-- The fields are polyhomogeneous near the boundary point `x`, in every chart inside a member of
the cover. -/
def IsRegularAt (F : Fields P) (x : W) : Prop :=
  ∀ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W, ∀ i, φ.source ⊆ P.baseSet i → x ∈ φ.source →
    IsPolyhomogeneousNear F φ i x

/-- Fields equal near a boundary point are polyhomogeneous there together. -/
theorem IsRegularAt.congr [FiniteDimensional ℝ 𝔸] {F' : Fields P} {x : W} (hF : IsRegularAt F x)
    {O : Set W} (hO : IsOpen O) (hx : x ∈ O)
    (h : ∀ i, ∀ y : interiorOpens W, (y : W) ∈ O →
      F'.connection.form i y = F.connection.form i y ∧ F'.higgs.1 i y = F.higgs.1 i y) :
    IsRegularAt F' x := by
  intro φ hφ i hi hxφ
  obtain ⟨D, hD, hDe⟩ := exists_isOpen_domain_eq φ
  obtain ⟨U, hU, hUe⟩ := continuousOn_iff'.1 (contMDiffOn_param hφ).continuousOn O hO
  have hz : coords φ x ∈ domain φ := coords_mem_domain hxφ
  have hzU : coords φ x ∈ U ∩ domain φ := hUe.subset ⟨by rwa [mem_preimage, param_coords hxφ], hz⟩
  have key : ∀ z ∈ U ∩ D ∩ upperPart, F.connectionIn φ i z = F'.connectionIn φ i z ∧
      F.higgsIn φ i z = F'.higgsIn φ i z := fun z hz => by
    have hzd : z ∈ domain φ := hDe.superset ⟨hz.1.2, upperPart_subset hz.2⟩
    have hzO : param φ z ∈ O := (hUe.superset ⟨hz.1.1, hzd⟩).1
    have hm : param φ z ∈ interiorOpens W := (param_mem_interior_iff hφ hzd).2 hz.2
    obtain ⟨h1, h2⟩ := h i ⟨_, hm⟩ hzO
    constructor <;> funext μ
    · simp only [Fields.connectionIn, component, dif_pos hm, h1]
    · simp only [Fields.higgsIn, component, dif_pos hm, h2]
  have hp := hF φ hφ i hi hxφ
  have hzV : coords φ x ∈ U ∩ D := ⟨hzU.1, (hDe.subset hz).1⟩
  exact ⟨hp.1.congr (hU.inter hD) hzV fun z hz => (key z hz).1,
    hp.2.congr (hU.inter hD) hzV fun z hz => (key z hz).2⟩

end FurtherNotions.NahmPole

end
