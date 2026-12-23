/-
Continuous families of planes of `ℝ^∞` and of vectors in them.
-/
import Canon.Lemmas.CobordismProgram.Theta.InfiniteGrassmannian
import Canon.Lemmas.FurtherTheorems.TangentialFibration.FiniteSequences

/-!
# Continuous families of planes of `ℝ^∞`

A family of planes of dimension `d` that is spanned by vectors of `ℝ^∞`, continuous for the finest
vector space topology, is a continuous map to `BO(d)`.  Vectors of a continuous family of planes are
continuous for that topology when their coordinates are, and so are their images under linear maps
that are continuous on a spanning family.

## Main results

* `FurtherTheorems.TangentialFibration.exists_frame`: coordinates near a point.
* `FurtherTheorems.TangentialFibration.continuous_of_mem`: vectors of a continuous family of planes.
* `FurtherTheorems.TangentialFibration.continuous_map_of_span`: linear maps of a family of planes.
* `FurtherTheorems.TangentialFibration.continuous_of_span`: families of planes from vectors.
-/

open Set Filter Topology TopCat CobordismProgram.Theta

noncomputable section

namespace FurtherTheorems.TangentialFibration

attribute [local instance] finiteSequenceTopology

variable {d : ℕ} {Y ι : Type*} [TopologicalSpace Y]

/-- A plane is spanned by the columns of the projection to it. -/
theorem span_projColumn_eq_top (W : infiniteGrassmannian d) :
    Submodule.span ℝ (range fun m ↦ (⟨projColumn W m, (projColumn_spec W m).1⟩ : W.1)) = ⊤ := by
  refine Submodule.map_injective_of_injective W.1.injective_subtype ?_
  rw [Submodule.map_span, ← range_comp, Submodule.map_top, Submodule.range_subtype]
  exact span_projColumn W

/-- Near a point, the vectors of a family of planes are combinations of `d` vectors of a spanning
family, with coefficients that depend continuously on the vectors. -/
theorem exists_frame {F : Y → infiniteGrassmannian d} {u : ι → Y → ℕ →₀ ℝ}
    (hu : ∀ i n, Continuous fun y ↦ u i y n)
    (hF : ∀ y, Submodule.span ℝ (range fun i ↦ u i y) = (F y).1) (y₀ : Y) :
    ∃ (s : Fin d → ι) (a : Y → (ℕ →₀ ℝ) → Fin d → ℝ),
      (∀ᶠ y in 𝓝 y₀, LinearIndependent ℝ (fun j ↦ u (s j) y) ∧
        ∀ w ∈ (F y).1, ∑ j, a y w j • u (s j) y = w) ∧
      ∀ w : Y → ℕ →₀ ℝ, (∀ n, ContinuousAt (fun y ↦ w y n) y₀) →
        ContinuousAt (fun y ↦ a y (w y)) y₀ := by
  obtain ⟨q, b, hb⟩ := exists_mem_chartSet (F y₀)
  have hfin := finiteDimensional (F y₀)
  have hfin' : FiniteDimensional ℝ (Submodule.span ℝ (range fun i ↦ u i y₀)) := hF y₀ ▸ hfin
  obtain ⟨f, hf, hspan, hli⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℝ (range fun i ↦ u i y₀)
  have hd : Module.finrank ℝ (Submodule.span ℝ (range fun i ↦ u i y₀)) = d :=
    hF y₀ ▸ finrank_eq (F y₀)
  choose s hs using fun j : Fin d ↦ hf (finCongr hd.symm j)
  have hle : ∀ y, Submodule.span ℝ (range fun j ↦ u (s j) y) ≤ (F y).1 := fun y ↦ by
    rw [← hF y]
    exact Submodule.span_mono (range_subset_iff.2 fun j ↦ ⟨s j, rfl⟩)
  let M (y : Y) : Matrix (Fin d) (Fin d) ℝ := .of fun i j ↦ pairing b (u (s j) y) i
  have hM : Continuous M := continuous_matrix fun i j ↦ by
    simp only [M, Matrix.of_apply, pairing_apply]
    exact continuous_finsetSum _ fun m _ ↦ continuous_const.mul (hu _ _)
  have hcol : ∀ y, (M y).col = pairingFinsupp b ∘ fun j ↦ u (s j) y := fun y ↦ rfl
  have hdet : ∀ y, IsUnit (M y) ↔ (M y).det ≠ 0 := fun y ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have h₀ : (M y₀).det ≠ 0 := by
    rw [← hdet, ← Matrix.linearIndependent_cols_iff_isUnit, hcol]
    have e : (fun j ↦ u (s j) y₀) = f ∘ finCongr hd.symm := funext hs
    refine LinearIndependent.map (e ▸ hli.comp _ (finCongr hd.symm).injective)
      (Submodule.disjoint_def.2 fun w hw hbw ↦ ?_)
    have hw' : w ∈ (F y₀).1 := hle y₀ hw
    exact congrArg Subtype.val (hb.1 (a₁ := ⟨w, hw'⟩) (a₂ := 0) (hbw.trans (map_zero _).symm))
  refine ⟨s, fun y w ↦ (M y)⁻¹.mulVec (pairing b w), ?_, fun w hw ↦ ?_⟩
  · filter_upwards [hM.matrix_det.continuousAt.eventually_ne h₀] with y hy
    have hliy : LinearIndependent ℝ fun j ↦ u (s j) y := by
      rw [← hdet, ← Matrix.linearIndependent_cols_iff_isUnit, hcol] at hy
      exact hy.of_comp
    refine ⟨hliy, fun w hw ↦ ?_⟩
    have hfiny := finiteDimensional (F y)
    have hspany := Submodule.eq_of_le_of_finrank_eq (hle y) (by
      rw [finrank_span_eq_card hliy, Fintype.card_fin, finrank_eq])
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hspany.ge hw)
    have hc : pairing b (∑ j, c j • u (s j) y : ℕ →₀ ℝ) = (M y).mulVec c := by
      rw [← pairingFinsupp_apply, map_sum]
      ext i
      simp [M, Matrix.mulVec, dotProduct, pairingFinsupp_apply, mul_comm]
    rw [hc, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hy.isUnit, Matrix.one_mulVec]
  · have hR : ContinuousAt Ring.inverse (M y₀).det :=
      NormedRing.inverse_continuousAt (Units.mk0 _ h₀)
    have hinv : ContinuousAt (fun y ↦ (M y)⁻¹) y₀ :=
      ContinuousAt.comp (f := M) (continuousAt_matrix_inv (M y₀) hR) hM.continuousAt
    have hp : ContinuousAt (fun y ↦ pairing b (w y)) y₀ :=
      (pairing b).continuous.continuousAt.comp (continuousAt_pi.2 hw)
    exact (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp (hinv.prodMk hp)

/-- Linear maps of a family of planes are continuous when they are so on a spanning family. -/
theorem continuous_map_of_span {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    [ContinuousAdd Z] [ContinuousSMul ℝ Z] {F : Y → infiniteGrassmannian d} {u : ι → Y → ℕ →₀ ℝ}
    (hu : ∀ i n, Continuous fun y ↦ u i y n)
    (hF : ∀ y, Submodule.span ℝ (range fun i ↦ u i y) = (F y).1) (huF : ∀ i y, u i y ∈ (F y).1)
    (T : ∀ y, (F y).1 →ₗ[ℝ] Z) (hT : ∀ i, Continuous fun y ↦ T y ⟨u i y, huF i y⟩)
    {w : Y → ℕ →₀ ℝ} (hw : ∀ n, Continuous fun y ↦ w y n) (hwF : ∀ y, w y ∈ (F y).1) :
    Continuous fun y ↦ T y ⟨w y, hwF y⟩ := by
  refine continuous_iff_continuousAt.2 fun y₀ ↦ ?_
  obtain ⟨s, a, h, ha⟩ := exists_frame hu hF y₀
  have ha' := continuousAt_pi.1 (ha w fun n ↦ (hw n).continuousAt)
  have hsum : ContinuousAt (fun y ↦ ∑ j, a y (w y) j • T y ⟨u (s j) y, huF (s j) y⟩) y₀ :=
    tendsto_finsetSum _ fun j _ ↦ (ha' j).smul (hT (s j)).continuousAt
  refine hsum.congr (h.mono fun y hy ↦ ?_)
  simp only [← map_smul, ← map_sum]
  exact congrArg (T y) (Subtype.ext ((Submodule.coe_sum ..).trans (hy.2 _ (hwF y))))

/-- The columns of the projections to the planes are continuous. -/
theorem continuous_projColumn_finsupp (m : ℕ) :
    Continuous fun W : infiniteGrassmannian d ↦ projColumn W m := by
  have := IsModuleTopology.topologicalAddGroup ℝ (ℕ →₀ ℝ)
  refine (continuous_iff_frames _).2 fun q ↦ ?_
  simp only [projColumn_plane, frameColumn]
  have h (j : Fin d) : Continuous
      fun v : {v : Fin d → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v} ↦
        finiteCoordinates q (v.1 j) :=
    (LinearMap.continuous_of_finiteDimensional _).comp
      ((continuous_apply j).comp continuous_subtype_val)
  have hm := IsModuleTopology.continuous_of_linearMap (Finsupp.lapply m : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ)
  exact continuous_finsetSum _ fun j _ ↦ (hm.comp (h j)).smul (h j)

/-- Vectors of a continuous family of planes are continuous when their coordinates are. -/
theorem continuous_of_mem {F : Y → infiniteGrassmannian d} (hF : Continuous F)
    {w : Y → ℕ →₀ ℝ} (hw : ∀ n, Continuous fun y ↦ w y n) (hwF : ∀ y, w y ∈ (F y).1) :
    Continuous w :=
  have := IsModuleTopology.topologicalAddGroup ℝ (ℕ →₀ ℝ)
  continuous_map_of_span (fun m n ↦ (continuous_projColumn m n).comp hF)
    (fun y ↦ span_projColumn (F y)) (fun m y ↦ (projColumn_spec (F y) m).1)
    (fun y ↦ (F y).1.subtype) (fun m ↦ (continuous_projColumn_finsupp m).comp hF) hw hwF

/-- The frames of `ℝ^q` that span planes of an open set form an open set. -/
theorem isOpen_frames {U : Set (infiniteGrassmannian d)} (hU : IsOpen U) (q : ℕ) :
    IsOpen {c : Fin d → EuclideanSpace ℝ (Fin q) |
      LinearIndependent ℝ (fun i ↦ finiteCoordinates q (c i)) ∧
        ∃ W ∈ U, W.1 = Submodule.span ℝ (range fun i ↦ finiteCoordinates q (c i))} := by
  let G (c : {c : Fin d → EuclideanSpace ℝ (Fin q) // LinearIndependent ℝ c}) :
      infiniteGrassmannian d := plane d q
    ⟨InnerProductSpace.gramSchmidtNormed ℝ c.1, InnerProductSpace.gramSchmidtNormed_orthonormal c.2⟩
  have hG : Continuous G := (continuous_plane q).comp (Continuous.subtype_mk (continuous_pi fun i ↦
    continuousOn_iff_continuous_domRestrict.1
      (InnerProductSpace.continuousOn_gramSchmidtNormed_linearIndependent i)) _)
  have hG' : ∀ c, (G c).1 = Submodule.span ℝ (range fun i ↦ finiteCoordinates q (c.1 i)) :=
    fun c ↦ by
      change Submodule.span ℝ (range (finiteCoordinates q ∘ _)) =
        Submodule.span ℝ (range (finiteCoordinates q ∘ c.1))
      rw [range_comp, ← Submodule.map_span, InnerProductSpace.span_gramSchmidtNormed_range,
        InnerProductSpace.span_gramSchmidt, Submodule.map_span, ← range_comp]
  have hker : LinearMap.ker (finiteCoordinates q) = ⊥ :=
    LinearMap.ker_eq_bot.2 (finiteCoordinates_injective q)
  convert (isOpen_setOfPred_linearIndependent (𝕜 := ℝ)).isOpenMap_subtype_val _ (hU.preimage hG)
  ext c
  refine ⟨fun ⟨hc, W, hW, h⟩ ↦ ?_, ?_⟩
  · let c' : {c : Fin d → EuclideanSpace ℝ (Fin q) // LinearIndependent ℝ c} :=
      ⟨c, .of_comp _ hc⟩
    have e : W = G c' := Subtype.ext (h.trans (hG' c').symm)
    exact ⟨c', mem_preimage.2 (e ▸ hW), rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c.2.map' _ hker, _, hc, hG' c⟩

/-- **Families of planes from vectors.**  A family of planes that continuous vectors span is
continuous. -/
theorem continuous_of_span {F : Y → infiniteGrassmannian d} {u : ι → Y → ℕ →₀ ℝ}
    (hu : ∀ i, Continuous (u i))
    (hF : ∀ y, Submodule.span ℝ (range fun i ↦ u i y) = (F y).1) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun y₀ ↦ ?_
  obtain ⟨s, a, h, -⟩ := exists_frame (fun i n ↦ (IsModuleTopology.continuous_of_linearMap
    (Finsupp.lapply n : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ)).comp (hu i)) hF y₀
  have hspan : ∀ᶠ y in 𝓝 y₀, (F y).1 = Submodule.span ℝ (range fun j ↦ u (s j) y) :=
    h.mono fun y hy ↦ le_antisymm (fun w hw ↦ hy.2 w hw ▸ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)) (by
        rw [← hF y]
        exact Submodule.span_mono (range_subset_iff.2 fun j ↦ ⟨s j, rfl⟩))
  refine fun O hO ↦ ?_
  obtain ⟨U, hUO, hU, hF₀⟩ := mem_nhds_iff.1 hO
  let A : Set (Fin d → ℕ →₀ ℝ) :=
    {v | LinearIndependent ℝ v ∧ ∃ W ∈ U, W.1 = Submodule.span ℝ (range v)}
  have hA : ∀ᶠ y in 𝓝 y₀, (fun j ↦ u (s j) y) ∈ A :=
    (continuous_pi fun j ↦ hu (s j)).continuousAt (mem_nhds_of_isOpen (isOpen_frames hU)
      ⟨h.self_of_nhds.1, F y₀, hF₀, hspan.self_of_nhds⟩)
  refine mem_map.2 ((hA.and hspan).mono fun y ⟨⟨_, W, hW, e⟩, hFy⟩ ↦ hUO ?_)
  exact (Subtype.ext (hFy.trans e.symm) : F y = W) ▸ hW

end FurtherTheorems.TangentialFibration
