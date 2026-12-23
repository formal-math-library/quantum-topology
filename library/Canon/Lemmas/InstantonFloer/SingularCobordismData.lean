/-
Singular cobordisms with the ends `t ≤ 0` and `1 ≤ t`.
-/
import Canon.Lemmas.InstantonFloer.CobordismEnds
import Canon.Lemmas.InstantonFloer.FamilyOrientation
import Canon.Lemmas.FurtherProofs.SingularCobordism.Frame
import Canon.Lemmas.FurtherProofs.SingularCobordism.Shear
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Singular cobordisms and the data of a cobordism

The singular cobordisms with the ends `t ≤ 0` and `1 ≤ t` are the cobordisms of pairs with singular
bundle data, an orbifold metric and a perturbation of `SingularInstanton.CobordismData`.  The two
notions ask for the metric of the ends at slightly different places, with and without the arc, and
agree since the metric is continuous off the surface.

## Main results

* `SingularInstanton.isSingularCobordism_zero_one_iff`: the equivalence.
-/

open Metric Set Filter
open scoped Quaternion ContDiff Topology

noncomputable section

namespace SingularInstanton

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {S : Set (ℝ × ℍ[ℝ])}
  {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {G : Gram4} {t : ℝ} {x : ℍ[ℝ]}

/-- Near every unit quaternion there are others that do not lie on the arc. -/
theorem ArcLink.frequently_normalize_ne_arc
    (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁) (hx : ‖x‖ = 1) :
    ∃ᶠ y in 𝓝 x, ∀ r, ‖y‖⁻¹ • y ≠ toQuaternion (Γ.arcCoe r) := by
  let f : ℝ × ℝ → ℍ[ℝ] := fun p => p.1 • toQuaternion (Γ.arcCoe p.2)
  have hf : ContDiff ℝ 1 f := by
    have h1 : ContDiff ℝ 1 fun r => toQuaternion (Γ.arcCoe r) := by
      simp only [toQuaternion_eq_symm]
      exact Quaternion.linearIsometryEquivTuple.symm.contDiff.comp
        (Γ.contDiff_arcCoe.of_le (by simp))
    exact contDiff_fst.smul (h1.comp contDiff_snd)
  have hd : Dense (range f)ᶜ := hf.dense_compl_range_of_finrank_lt_finrank (by
    rw [Module.finrank_prod, Module.finrank_self, Quaternion.finrank_eq_four]
    norm_num)
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (hx.trans_ne one_ne_zero)
  refine ((mem_closure_iff_frequently.1 (hd x)).and_eventually (isOpen_ne.mem_nhds hx0)).mono
    fun y hy r h => hy.1 ⟨(‖y‖, r), ?_⟩
  simp only [f, ← h]
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy.2), one_smul]

/-- Off its surface an orbifold metric is continuous. -/
theorem IsOrbifoldMetricAlong.continuousAt_normalize (h : IsOrbifoldMetricAlong S G)
    (hS : IsClosed S) (hx : ‖x‖ = 1) (hxS : (t, x) ∉ S) (μ ν : Fin 4) :
    ContinuousAt (fun y : ℍ[ℝ] => G t (‖y‖⁻¹ • y) μ ν) x := by
  have h1 := FurtherProofs.SingularCobordism.eventually_mem_sliceComplement hS isClosed_empty
    (show x ∈ sliceComplement S ∅ t from ⟨hx, hxS, notMem_empty _⟩)
  exact ((h.isSmoothOver (P := ∅) μ ν).contDiffAt h1).continuousAt.comp
    (f := fun y : ℍ[ℝ] => (t, y)) (continuousAt_const.prodMk continuousAt_id)

/-- A metric that is a product off the link and the arc is one on the arc too. -/
theorem IsOrbifoldMetricAlong.eq_productGram (h : IsOrbifoldMetricAlong S G) (hS : IsClosed S)
    (hs : Prod.mk t ⁻¹' S = {x | ∃ i θ, x = toQuaternion (Γ₁.link i θ)})
    (hG : ∀ x ∈ Γ₁.complement, G t x = productGram (a₁.metric x)) (hx : ‖x‖ = 1)
    (hx' : ∀ i θ, x ≠ toQuaternion (Γ₁.link i θ)) : G t x = productGram (a₁.metric x) := by
  obtain ⟨ζ, hζ, -⟩ := id a₁.isAdmissible.2.2.1
  have h1 : (t, x) ∉ S := fun hm => by
    obtain ⟨i, θ, e⟩ := (Set.ext_iff.1 hs x).1 hm
    exact hx' i θ e
  have h2 : (t, x) ∉ Γ₁.linkCylinder := fun ⟨i, θ, e⟩ => hx' i θ e
  have hr : ContinuousAt (fun y : ℍ[ℝ] => (t, ‖y‖⁻¹ • y)) x :=
    continuousAt_const.prodMk ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2
      (norm_ne_zero_iff.1 (hx.trans_ne one_ne_zero)))).smul continuousAt_id)
  have hn : ∀ᶠ y in 𝓝 x, (t, ‖y‖⁻¹ • y) ∉ S :=
    hr.preimage_mem_nhds (hS.isOpen_compl.mem_nhds (by simpa [hx] using h1))
  ext μ ν
  by_contra hne
  have hc := (h.continuousAt_normalize hS hx h1 μ ν).sub
    (a₁.isAdmissible.2.2.1.cylinder.continuousAt_normalize
      (ArcLink.isSurface_linkCylinder hζ).isClosed hx h2 μ ν)
  have hn' := hc.eventually_ne (y := 0) (by simpa [hx, sub_eq_zero] using hne)
  obtain ⟨y, hy, hy', hy0, hy1⟩ := ((Γ₁.frequently_normalize_ne_arc hx).and_eventually
    (hn'.and ((eventually_ne_nhds (norm_ne_zero_iff.1 (hx.trans_ne one_ne_zero))).and hn))).exists
  refine hy' (sub_eq_zero.2 (congrFun (congrFun (hG (‖y‖⁻¹ • y) ⟨?_, ?_⟩) μ) ν))
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)]
  rintro (⟨i, θ, e⟩ | ⟨r, -, e⟩)
  · exact hy1 ((Set.ext_iff.1 hs _).2 ⟨i, θ, e⟩)
  · exact hy r e

/-- **Singular cobordisms are cobordisms of pairs with singular bundle data.**  With the ends
`t ≤ 0` and `1 ≤ t` the slices, the metric, the perturbation term and the model connection are those
of a singular cobordism exactly when they are those of data on a cobordism
(`SingularInstanton.CobordismData`). -/
theorem isSingularCobordism_zero_one_iff {W : ℝ → Set ℍ[ℝ]} {P : ℝ → Form → Form}
    {A₀ : PairPath} : IsSingularCobordism W G P A₀ S 0 1 a₁ a₀ ↔ ∃ c : CobordismData S a₁ a₀,
      W = c.complement ∧ G = c.metric ∧ A₀ = c.model ∧
        ∀ t B k, ∀ x ∈ W t, P t B k x = c.perturbation t B k x := by
  constructor
  · rintro ⟨R, f₁, f₀, ⟨-, rfl⟩, ⟨hS, hR, hA, hG⟩, ⟨hf₁, hf₀⟩, h⟩
    refine ⟨⟨R, G, A₀, f₁, f₀, hS, ⟨fun t ht => ((h t).1 ht).1, fun t ht => ((h t).2.1 ht).1⟩, hR,
      ⟨fun t ht => ((h t).1 ht).2.1, fun t ht => ((h t).2.1 ht).2.1⟩, hG,
      ⟨fun t ht x hx hx' => hG.eq_productGram hS.isClosed ((h t).1 ht).1
          (fun x hx => (((h t).1 ht).2.2 x hx).1.1) hx hx',
        fun t ht x hx hx' => hG.eq_productGram hS.isClosed ((h t).2.1 ht).1
          (fun x hx => (((h t).2.1 ht).2.2 x hx).1.1) hx hx'⟩, hA,
      ⟨fun t ht x hx => (((h t).1 ht).2.2 x hx).1.2,
        fun t ht x hx => (((h t).2.1 ht).2.2 x hx).1.2⟩,
      hf₁, hf₀⟩, rfl, rfl, rfl, fun t B k x hx => ?_⟩
    rw [CobordismData.perturbation, endPerturbation]
    split_ifs with h1 h2
    · have := (((h t).1 h1).2.2 x (((h t).1 h1).sliceComplement_eq ▸ hx)).2 B k
      rwa [zero_sub] at this
    · exact (((h t).2.1 h2).2.2 x (((h t).2.1 h2).sliceComplement_eq ▸ hx)).2 B k
    · exact (h t).2.2 (not_le.1 h1) (not_le.1 h2) B k x hx
  · rintro ⟨c, rfl, rfl, rfl, hP⟩
    refine ⟨c.sheet, c.secondary₁, c.secondary₀, ⟨one_pos, rfl⟩,
      ⟨c.isSurface, c.isSheet, c.isSingularModelAlong, c.isOrbifoldMetricAlong⟩,
      ⟨c.isHolonomyPerturbation₁, c.isHolonomyPerturbation₀⟩, fun t => ⟨fun ht =>
        ⟨c.surface_ends.1 t ht, c.sheet_ends.1 t ht, fun x hx => ⟨⟨c.metric_of_nonpos ht hx,
          c.model_ends.1 t ht x hx⟩, fun B k => ?_⟩⟩, fun ht =>
        ⟨c.surface_ends.2 t ht, c.sheet_ends.2 t ht, fun x hx => ⟨⟨c.metric_of_one_le ht hx,
          c.model_ends.2 t ht x hx⟩, fun B k => ?_⟩⟩,
        fun ht ht' B k x hx => ?_⟩⟩
    · rw [hP t B k x (c.complement_of_nonpos ht ▸ hx), CobordismData.perturbation,
        endPerturbation, if_pos ht, zero_sub]
    · rw [hP t B k x (c.complement_of_one_le ht ▸ hx), CobordismData.perturbation,
        endPerturbation, if_neg (not_le.2 (one_pos.trans_le ht)), if_pos ht]
    · rw [hP t B k x hx, CobordismData.perturbation, endPerturbation, if_neg (not_le.2 ht),
        if_neg (not_le.2 ht')]
      rfl

end SingularInstanton

end
