import Canon.Geometry.Manifold.Instances.Stiefel.Frames
import Canon.Lemmas.Checks.TangentialTypes.Frames
import Canon.Topology.Grassmannian

/-!
# The plane of a frame

The plane that the vectors of a frame span depends continuously on the frame, which gives a map
from the Stiefel manifold to the Grassmannian. In a space of the dimension of the frames a frame
has a sign, and both signs occur.

## Main definitions

* `FurtherTheorems.NormalTangles.framePlane E c`: the plane of a frame.

## Main results

* `FurtherTheorems.NormalTangles.exists_isClopen_frames`: frames of the whole space have two signs.
-/

open InnerProductSpace

noncomputable section

namespace FurtherTheorems.NormalTangles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {c : ℕ}

/-- The projection onto the span of an orthonormal family, in coordinates. -/
theorem starProjection_span_apply {v : Fin c → E} (hv : Orthonormal ℝ v) (x : E) :
    (Submodule.span ℝ (Set.range v)).starProjection x = ∑ i, inner ℝ (v i) x • v i := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))) fun w hw => ?_
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨j, rfl⟩ := hw
    rw [inner_sub_left, sum_inner]
    simp only [inner_smul_left, orthonormal_iff_ite.1 hv]
    simp [real_inner_comm]
  | zero => exact inner_zero_right _
  | add w w' _ _ h h' => rw [inner_add_right, h, h', add_zero]
  | smul r w _ h => rw [inner_smul_right, h, mul_zero]

variable (E c) in
/-- The plane that the vectors of a frame span, as a map from the Stiefel manifold to the
Grassmannian. -/
def framePlane : C(StiefelManifold.opens E c, RealGrassmannian c E) where
  toFun v := ⟨(Submodule.span ℝ (Set.range v.1)).starProjection, isStarProjection_starProjection, by
    rw [Submodule.range_starProjection]
    exact (finrank_span_eq_card v.2).trans (Fintype.card_fin c)⟩
  continuous_toFun := by
    have hg : ∀ i, Continuous fun v : StiefelManifold.opens E c => gramSchmidtNormed ℝ v.1 i :=
      fun i => by
        have h := Checks.TangentialTypes.continuous_gramSchmidt
          (F := fun v : StiefelManifold.opens E c => v.1) (fun i => (continuous_apply i).comp
            continuous_subtype_val) (fun v => v.2) i
        exact (h.norm.inv₀ fun v => norm_ne_zero_iff.2 (gramSchmidt_ne_zero i v.2)).smul h
    refine Continuous.subtype_mk (continuous_clm_apply.2 fun x => ?_) _
    have e : (fun v : StiefelManifold.opens E c =>
        (Submodule.span ℝ (Set.range v.1)).starProjection x) =
        fun v => ∑ i, inner ℝ (gramSchmidtNormed ℝ v.1 i) x • gramSchmidtNormed ℝ v.1 i :=
      funext fun v => by
        rw [← starProjection_span_apply (gramSchmidtNormed_orthonormal v.2),
          span_gramSchmidtNormed_range, span_gramSchmidt]
    rw [e]
    exact continuous_finsetSum _ fun i _ => ((hg i).inner continuous_const).smul (hg i)

/-- In a space of their dimension frames have two signs: the Stiefel manifold falls into two parts
that are open and closed. -/
theorem exists_isClopen_frames (hE : Module.finrank ℝ E = c) (hc : 0 < c) :
    ∃ U : Set (StiefelManifold.opens E c), IsClopen U ∧ U.Nonempty ∧ Uᶜ.Nonempty := by
  let b := Module.finBasisOfFinrankEq ℝ E hE
  have hdet : ∀ v : Fin c → E, LinearIndependent ℝ v ↔ b.det v ≠ 0 := fun v => by
    rw [← isUnit_iff_ne_zero, ← b.is_basis_iff_det]
    exact ⟨fun h => ⟨h, h.span_eq_top_of_card_eq_finrank' (by simp [hE])⟩, And.left⟩
  have hcont : Continuous fun v : StiefelManifold.opens E c => b.det v.1 := by
    simp only [Module.Basis.det_apply]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    exact (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp
      ((continuous_apply j).comp continuous_subtype_val)
  refine ⟨{v | 0 < b.det v.1}, ⟨?_, isOpen_lt continuous_const hcont⟩,
    ⟨⟨b, b.linearIndependent⟩, ?_⟩, ⟨⟨Function.update b ⟨0, hc⟩ (-b ⟨0, hc⟩), ?_⟩, ?_⟩⟩
  · convert isClosed_le continuous_const hcont using 2
    ext v
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h ((hdet v.1).1 v.2).symm⟩
  · exact (b.det_self.symm ▸ one_pos : 0 < b.det b)
  · refine (hdet _).2 ?_
    rw [AlternatingMap.map_update_neg, Function.update_eq_self, b.det_self]
    norm_num
  · change ¬ 0 < b.det (Function.update b _ _)
    rw [AlternatingMap.map_update_neg, Function.update_eq_self, b.det_self]
    norm_num

end FurtherTheorems.NormalTangles
