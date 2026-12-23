/-
Fields on `T³ × [0, 1]` whose components depend on the height alone.
-/
import Canon.Gauge.NahmPole
import Canon.Lemmas.Gauge.NahmPole.Slab.Chart
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Invariant fields on the slab

A function `F` of the height with values in `𝔸⁴` gives the one-form `∑ F_μ(t) e^μ` on the interior
of the slab, with `e⁰, …, e³` the forms `dx⁰, dx¹, dx², dt`.

## Main definitions

* `KapustinWitten.NahmSlab.bundle G`: the product bundle.
* `KapustinWitten.NahmSlab.fields A Φ`: the fields with such a connection and such a one-form.

## Main results

* `KapustinWitten.NahmSlab.connectionIn_fields`, `KapustinWitten.NahmSlab.higgsIn_fields`: for
  functions compatible with the reflection `t ↦ 1 - t` the components in every flat chart are these
  functions of `y`.
-/

open Set Module FurtherTheory.IntervalProduct
open scoped Manifold ContDiff Bundle Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.NahmSlab

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (G : Submonoid 𝔸)

/-- The product bundle on the slab. -/
def bundle : Gauge.MatrixBundle.{0} (𝓡∂ 4) Slab G where
  ι := PUnit
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  exists_mem _ := ⟨PUnit.unit, trivial⟩
  transition _ _ _ := 1
  contMDiffOn_transition _ _ := contMDiffOn_const
  transition_mem _ _ _ _ := G.one_mem
  transition_self _ _ _ := rfl
  transition_mul _ _ _ _ _ := one_mul 1

/-- The height of interior points. -/
theorem height_mem_Ioo (x : interiorOpens Slab) : height x.1 ∈ Ioo (0 : ℝ) 1 := by
  have h : ∀ t : ℝ, height x.1 = t → t = 0 ∨ t = 1 → False := fun t ht h01 => by
    have hb := mem_boundary (proj x.1) (t := (toProd x.1).2)
      (h01.imp (fun h => ht.trans h) fun h => ht.trans h)
    rw [show ((proj x.1, (toProd x.1).2) : Manifold.FlatTorus 3 × Icc (0 : ℝ) 1) = toProd x.1 from
      rfl, Diffeomorph.symm_apply_apply, ← ModelWithCorners.compl_interior] at hb
    exact hb x.2
  obtain ⟨h0, h1⟩ := (toProd x.1).2.2
  exact ⟨lt_of_le_of_ne h0 fun e => h _ e.symm (.inl rfl),
    lt_of_le_of_ne h1 fun e => h _ e (.inr rfl)⟩

variable {G}

/-- The one-form `∑ F_μ(t) e^μ` on the interior. -/
def heightForm (F : ℝ → Fin 4 → 𝔸) (x : interiorOpens Slab) :
    TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] 𝔸 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E4 𝔸 0
    (∑ μ, ((ContinuousLinearMap.proj μ : Coord →L[ℝ] ℝ).comp (coframe x.1)).smulRight
      (F (height x.1) μ))

/-- Its values. -/
theorem heightForm_apply (F : ℝ → Fin 4 → 𝔸) (x : interiorOpens Slab) (v : Fin 1 → E4) :
    heightForm F x v = ∑ μ, coframe x.1 (v 0) μ • F (height x.1) μ := by
  show (∑ μ, ((ContinuousLinearMap.proj μ : Coord →L[ℝ] ℝ).comp (coframe x.1)).smulRight
    (F (height x.1) μ)) (v 0) = _
  simp [_root_.sum_apply]

/-- It is smooth when `F` is. -/
theorem contDiffOn_formInChartB_heightForm {F : ℝ → Fin 4 → 𝔸} (hF : ContDiffOn ℝ ∞ F (Ioo 0 1))
    (x₀ : interiorOpens Slab) :
    ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡∂ 4) x₀ (heightForm F))
      (extChartAt (𝓡∂ 4) x₀).target := by
  let K : (Fin 4 → 𝔸) →L[ℝ] (E4 [⋀^Fin 1]→L[ℝ] 𝔸) :=
    ∑ μ, ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E4)
        (F := 𝔸) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.smulRightL ℝ E4 𝔸
        ((ContinuousLinearMap.proj μ : Coord →L[ℝ] ℝ).comp (coframe x₀.1)))).comp
      (ContinuousLinearMap.proj μ)
  have hh : ContDiffOn ℝ ∞ (fun z => height ((extChartAt (𝓡∂ 4) x₀).symm z).1)
      (extChartAt (𝓡∂ 4) x₀).target :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiff_height.comp
      (contMDiff_subtype_val (U := interiorOpens Slab))).comp_contMDiffOn
        (contMDiffOn_extChartAt_symm x₀))
  refine (K.contDiff.comp_contDiffOn (hF.comp hh fun z _ => height_mem_Ioo _)).congr fun z hz => ?_
  set x := (extChartAt (𝓡∂ 4) x₀).symm z
  have hx : x ∈ (extChartAt (𝓡∂ 4) x₀).source := (extChartAt (𝓡∂ 4) x₀).map_target hz
  have hc : ∀ v : E4, coframe x.1 (tangentCoordChange (𝓡∂ 4) x₀ x x v) = coframe x₀.1 v :=
    fun v => by
      have h := coframe_tangentCoordChange (q₀ := x₀.1) (q := x.1)
        (by simpa [TopologicalSpace.Opens.chartAt_eq] using hx) (tangentCoordChange (𝓡∂ 4) x₀ x x v)
      rw [← h, ← Manifold.tangentCoordChange_opens]
      exact congrArg (coframe x₀.1) ((tangentCoordChange_comp
        ⟨⟨hx, mem_extChartAt_source x⟩, hx⟩).trans (tangentCoordChange_self hx))
  ext v
  show heightForm F x (fun i => tangentCoordChange (𝓡∂ 4) x₀ x x (v i)) = _
  rw [heightForm_apply, hc]
  simp [K, _root_.sum_apply]
  rfl

/-- The fields with connection `∑ A_μ(t) e^μ` and one-form `∑ Φ_μ(t) e^μ`. -/
def fields (hG : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), X ∈ Gauge.lieAlgebra G)
    (A Φ : ℝ → Fin 4 → 𝔸) (hA : ContDiffOn ℝ ∞ A (Ioo 0 1)) (hΦ : ContDiffOn ℝ ∞ Φ (Ioo 0 1))
    (mA : ∀ s μ, A s μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (mΦ : ∀ s μ, Φ s μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) : Fields (bundle G) where
  connection :=
    { form := fun _ => heightForm A
      smoothOn := fun _ x₀ => (contDiffOn_formInChartB_heightForm hA x₀).mono inter_subset_left
      mem_lieAlgebra := fun _ x _ v => hG _ (by
        show heightForm A x v ∈ _
        rw [heightForm_apply A x v]
        exact Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (mA _ μ))
      form_eq_zero := fun _ _ h => (h trivial).elim
      compatible := fun i j x _ v => by
        simp only [interiorBundle, bundle, mfderiv_const, one_mul, mul_one]
        exact (add_zero _).symm }
  higgs := ⟨fun _ => heightForm Φ,
    fun _ x₀ => (contDiffOn_formInChartB_heightForm hΦ x₀).mono inter_subset_left,
    fun _ x v => by
      show heightForm Φ x v ∈ _
      rw [heightForm_apply Φ x v]
      exact Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (mΦ _ μ),
    fun _ _ h => (h trivial).elim, fun _ _ _ _ _ => by simp [interiorBundle, bundle]⟩

/-- The function gives a one-form that the isometry `(x⁰, x¹, x², t) ↦ (-x⁰, x¹, x², 1 - t)`
preserves. -/
def IsReflected (F : ℝ → Fin 4 → 𝔸) : Prop :=
  ∀ s ∈ Ioo (0 : ℝ) 1, ∀ μ, F (1 - s) μ = (if μ = 0 ∨ μ = 3 then -1 else 1 : ℝ) • F s μ

variable {σ : ℝ} {φ : OpenPartialHomeomorph Slab (EuclideanHalfSpace 4)} {z : Coord}

/-- The normal coordinate of a flat chart is less than `1` in the interior. -/
theorem IsFlatChart.mem_Ioo (h : IsFlatChart σ φ) (hz : z ∈ domain φ) (hy : 0 < z 3) :
    z 3 ∈ Ioo (0 : ℝ) 1 := by
  have h1 := height_mem_Ioo ⟨param φ z, (param_mem_interior_iff h.mem hz).2 hy⟩
  have h2 := h.height_param z hz
  refine ⟨hy, ?_⟩
  rcases h.sign with rfl | rfl
  · linarith [h1.2]
  · linarith [h1.1]

/-- The components in flat charts. -/
theorem IsFlatChart.component_heightForm (h : IsFlatChart σ φ) {F : ℝ → Fin 4 → 𝔸}
    (hF : IsReflected F) (hz : z ∈ domain φ) (hy : 0 < z 3) :
    component φ (heightForm F) z = F (z 3) := by
  funext μ
  have hp : param φ z ∈ interiorOpens Slab := (param_mem_interior_iff h.mem hz).2 hy
  rw [component, dif_pos hp]
  refine (heightForm_apply F ⟨param φ z, hp⟩ ![frame φ z μ]).trans ((Finset.sum_congr rfl
    fun ν _ => congrArg (fun w : Coord => w ν • F (height (param φ z)) ν)
      (h.coframe_frame z hz μ)).trans ?_)
  rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [hν]) (by simp), h.height_param z hz]
  rcases h.sign with rfl | rfl
  · simp
  · rw [show (1 - -1) / 2 + -1 * z 3 = 1 - z 3 by ring, hF _ (h.mem_Ioo hz hy)]
    split_ifs <;> simp

section

variable {hG : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), X ∈ Gauge.lieAlgebra G}
  {A Φ : ℝ → Fin 4 → 𝔸} {hA : ContDiffOn ℝ ∞ A (Ioo 0 1)} {hΦ : ContDiffOn ℝ ∞ Φ (Ioo 0 1)}
  {mA : ∀ s μ, A s μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G)}
  {mΦ : ∀ s μ, Φ s μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G)}

/-- The components of the connection in flat charts. -/
theorem connectionIn_fields (h : IsFlatChart σ φ) (rA : IsReflected A) (i : PUnit)
    (hz : z ∈ domain φ) (hy : 0 < z 3) :
    (fields hG A Φ hA hΦ mA mΦ).connectionIn φ i z = A (z 3) :=
  h.component_heightForm rA hz hy

/-- The components of the one-form in flat charts. -/
theorem higgsIn_fields (h : IsFlatChart σ φ) (rΦ : IsReflected Φ) (i : PUnit)
    (hz : z ∈ domain φ) (hy : 0 < z 3) :
    (fields hG A Φ hA hΦ mA mΦ).higgsIn φ i z = Φ (z 3) :=
  h.component_heightForm rΦ hz hy

end

end KapustinWitten.NahmSlab

end
