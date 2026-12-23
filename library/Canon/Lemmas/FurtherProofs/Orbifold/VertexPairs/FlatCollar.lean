/-
Collars round the vertices of three-orbifolds over which a connection is flat.
-/
import Canon.Lemmas.Analysis.IncreasingEmbedding
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapFields
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FlatBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.InnerMap
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.RigidParts
import Canon.Lemmas.FurtherProofs.WebHomology.TurnoverBundle
import Canon.Lemmas.FurtherProofs.WebHomology.TurnoverFourfold

/-!
# Flat collars round a vertex

Two-spheres with three cone points lie round the vertices of a three-orbifold, with collars.  Let a
bundle of quaternion algebras over the orbifold be twisted at the singular points of such a collar,
and let a connection be flat over the collar.  Then over a shorter collar the bundle with this
connection comes from any given flat twisted bundle over the two-sphere.

## Main result

* `FurtherProofs.WebHomology.Turnover.exists_isBundleMap_of_isFlatOver`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open FurtherProofs.InstantonKnot (formMap formMap_apply_eq formMap_one_apply)

noncomputable section

namespace FurtherProofs.WebHomology.Turnover

open Orbifold Orbifold.OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]

/-- **Connections which are flat over a part** are carried to flat connections. -/
private theorem curvature_eq_zero {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [I'.Boundaryless] {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ}
    {T : MetricFrame I X n} {T' : MetricFrame I' X' n} {F : QuaternionBundle T}
    {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X' X} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {C : X' → Matrix (Fin n) (Fin n) ℝ} {c : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h : F'.IsBundleMap F j U C c) {S : Set X} (hS : IsOpen S)
    {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsFlatOver S A) {x : X'} (hx : x ∈ j.source)
    (hxS : j x ∈ S) (i l : Fin n) :
    F'.curvature (fun y => formMap (C y) (U y).symm (A (j y)) + c y) i l x = 0 := by
  obtain ⟨e, W, D, d, he⟩ := h.exists_lift hx
  have h1 := h.isFibreMap_forms.eventuallyEq he.isFibreLift_forms (hA.1.1.isDiffAt (j x))
  refine (InstantonKnot.QuaternionBundle.curvature_congr (h1.add (h.shift_eventuallyEq he))
    i l).trans (he.isBundleMap.curvature_eq_zero he.lift_mem_source
      (QuaternionBundle.isConnection_comp_proj_iff.2 hA.1) ?_ i l)
  have h2 : S ∈ 𝓝 (proj (e (lift x))) := by
    rw [he.apply_lift, proj_lift]
    exact hS.mem_nhds hxS
  filter_upwards [continuous_proj.continuousAt.preimage_mem_nhds h2] with y hy i l
  exact (QuaternionBundle.curvature_proj (hA.1.1.isDiffAt _) i l).trans (hA.2 i l _ hy)

/-- **The bundle with a flat connection over a collar** round a vertex is a given one, over a
shorter collar. -/
theorem exists_isBundleMap_of_isFlatOver {TS : MetricFrame (𝓡 2) Turnover 2}
    {G : QuaternionBundle TS} (hG : ∀ p : ℝ × Turnover,
      (lift p.2 : Cover (𝓡 2) Turnover) ∉ regular → G.cylinder.IsTwistedAt p)
    {B : ℝ × Turnover → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : G.cylinder.IsFlat B)
    {T : MetricFrame I X 3} {F : QuaternionBundle T} {w : OpenPartialHomeomorph (ℝ × Turnover) X}
    (hw : w.source = univ) (hT : TS.cylinder.IsPositive T w) (hF : ∀ p : ℝ × Turnover,
      (lift p.2 : Cover (𝓡 2) Turnover) ∉ regular → F.toMetricBundle.IsTwistedAt (w p))
    {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsFlatOver w.target A) {κ : ℝ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hκ' : ∀ t, 0 < deriv κ t) (hκ₁ : ∀ t, |κ t| < 1) :
    ∃ (v : OpenPartialHomeomorph (ℝ × Turnover) X) (m : ℝ × Turnover → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (C : ℝ × Turnover → Matrix (Fin 3) (Fin 3) ℝ)
      (c : ℝ × Turnover → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]), v.source = univ ∧
        (∀ p, v p = w (κ p.1, p.2)) ∧ TS.cylinder.IsPositive T v ∧
          G.cylinder.IsBundleMap F v m C c ∧
            ∀ p, formMap (C p) (m p).symm (A (v p)) + c p = B p := by
  obtain ⟨σ, hσ, rfl, -, hσ'⟩ := exists_openPartialHomeomorph_of_deriv_pos hκ hκ'
  obtain ⟨m, hm, h1⟩ := exists_isCovered G.cylinder F hw hT hG hF
  have h2 := (MetricBundle.AgreesAlong.refl G.toMetricBundle).prod (τ := σ) hκ.contDiffOn hσ'
    fun t _ => hκ' t
  set v := (σ.prod (.refl Turnover)).trans
    (w.restrOpen (Ioo (-1) 1 ×ˢ univ) (isOpen_Ioo.prod isOpen_univ))
  have hs : v.source = univ := eq_univ_of_forall fun p => ⟨⟨hσ ▸ mem_univ p.1, mem_univ _⟩,
    hw ▸ mem_univ _, abs_lt.1 (hκ₁ p.1), mem_univ _⟩
  have hv : TS.cylinder.IsPositive T v := h2.isPositive.trans (hT.restrOpen _)
  obtain ⟨C, c, h3, -⟩ := QuaternionBundle.exists_isBundleMap (F := F) (F' := G.cylinder) hv
    (fun p => hm (σ p.1, p.2)) (h2.isCovered.trans h1)
  -- the connection over the collar
  have h4 : G.cylinder.IsFlat
      fun p => formMap (C p) (m (σ p.1, p.2)).symm (A (v p)) + c p := by
    exact ⟨h3.isConnection hs hA.1, fun i l p => curvature_eq_zero h3 w.open_target hA
      (hs ▸ mem_univ p) (w.map_source (hw ▸ mem_univ _)) i l⟩
  have := simplyConnectedSpace_cover
  obtain ⟨g, hg, hgB⟩ := (isFourfold hG).isGaugeEquivalent h4.1 h4.2 hB.1 hB.2
  have h0 := QuaternionBundle.ne_zero_of_mem_gaugeGroup hg
  choose V hV using fun p => exists_forall_eq_mul_mul_inv (hg.2 p)
  have hV' (p : ℝ × Turnover) (q : ℍ[ℝ]) : (V p).symm q = (g p)⁻¹ * q * g p :=
    (V p).symm_apply_eq.2 (by simp [hV, mul_assoc, h0])
  have h5 := (QuaternionBundle.isBundleMap_of_mem_gaugeGroup hg hV').trans h3
  simp only [OpenPartialHomeomorph.refl_trans, OpenPartialHomeomorph.refl_apply, id, one_mul] at h5
  refine ⟨v, _, _, _, hs, fun p => rfl, hv, h5, fun p => ?_⟩
  refine Eq.trans (PiLp.ext fun i => ?_) (congrFun hgB p)
  have h6 : formMap (C p) ((V p).trans (m (σ p.1, p.2))).symm (A (v p)) i =
      (V p).symm (formMap (C p) (m (σ p.1, p.2)).symm (A (v p)) i) := by
    rw [formMap_apply_eq, formMap_apply_eq]
    rfl
  rw [PiLp.add_apply, PiLp.add_apply, h6, formMap_one_apply, hV', hV',
    QuaternionBundle.gaugeTransform_apply, QuaternionBundle.gaugeTransform_apply, PiLp.add_apply]
  simp only [Pi.zero_apply, PiLp.zero_apply, mul_zero, zero_mul, zero_add, mul_add, add_mul]
  abel

end FurtherProofs.WebHomology.Turnover
