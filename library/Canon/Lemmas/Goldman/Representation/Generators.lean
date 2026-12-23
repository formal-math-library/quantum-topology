/-
Families of representations, determined by their values on generators.
-/
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Representations and their values on generators

The homomorphisms of a group `π` in a topological group are determined by their values on a
generating family, topologically as well, and a family of homomorphisms into a Lie group is smooth
when its values on the generators are.

## Main results

* `MonoidHom.isEmbedding_generators`: the values on generators embed the homomorphisms, with the
  topology of pointwise convergence, in a power of the group.
* `MonoidHom.contMDiff_of_generators`: smooth values on generators make all values smooth.
* `MonoidHom.mfderiv_eq_zero_of_generators`: a tangent vector killed on generators is killed
  everywhere.
-/

open scoped Manifold ContDiff

namespace MonoidHom

variable {π G ι : Type*} [Group π] [Group G] [TopologicalSpace G] {s : ι → π}

/-- The values on generators embed the homomorphisms in a power of the group. -/
theorem isEmbedding_generators [IsTopologicalGroup G] (hs : Subgroup.closure (Set.range s) = ⊤) :
    @Topology.IsEmbedding _ _
      (TopologicalSpace.induced (fun φ : π →* G => (φ : π → G)) inferInstance) _
      fun (φ : π →* G) i => φ (s i) := by
  let _ := TopologicalSpace.induced (fun φ : π →* G => (φ : π → G)) inferInstance
  refine ⟨⟨le_antisymm ?_ ?_⟩, fun φ φ' h => ?_⟩
  · exact continuous_iff_le_induced.1 (continuous_pi fun i =>
      (continuous_apply (s i)).comp continuous_induced_dom)
  · let _ := TopologicalSpace.induced (fun (φ : π →* G) i => φ (s i)) inferInstance
    refine continuous_iff_le_induced.1 (continuous_pi fun γ => ?_)
    have hγ : γ ∈ Subgroup.closure (Set.range s) := hs ▸ Subgroup.mem_top γ
    induction hγ using Subgroup.closure_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      exact (continuous_apply i).comp (continuous_induced_dom (f := fun (φ : π →* G) i => φ (s i)))
    | one =>
      simp only [map_one]
      exact continuous_const
    | mul _ _ _ _ ha hb =>
      simp only [map_mul]
      exact ha.mul hb
    | inv _ _ ha =>
      simp only [map_inv]
      exact ha.inv
  · exact MonoidHom.eq_of_eqOn_dense hs (Set.forall_mem_range.2 (congrFun h))

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [ChartedSpace H G] [LieGroup I ∞ G] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners 𝕜 F K} {M : Type*} [TopologicalSpace M]
  [ChartedSpace K M] {f : M → (π →* G)}

/-- A family of homomorphisms is smooth at all elements when it is smooth at generators. -/
theorem contMDiff_of_generators (hs : Subgroup.closure (Set.range s) = ⊤)
    (hf : ∀ i, ContMDiff J I ∞ fun x => f x (s i)) (γ : π) : ContMDiff J I ∞ fun x => f x γ := by
  have hγ : γ ∈ Subgroup.closure (Set.range s) := hs ▸ Subgroup.mem_top γ
  induction hγ using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact hf i
  | one =>
    simp only [map_one]
    exact contMDiff_const
  | mul _ _ _ _ ha hb =>
    simp only [map_mul]
    exact ha.mul hb
  | inv _ _ ha =>
    simp only [map_inv]
    exact ha.inv

/-- If the differentials at generators kill a tangent vector, all of them do. -/
theorem mfderiv_eq_zero_of_generators (hs : Subgroup.closure (Set.range s) = ⊤)
    (hf : ∀ i, ContMDiff J I ∞ fun x => f x (s i)) {x : M} {v : TangentSpace J x}
    (hv : ∀ i, mfderiv J I (fun y => f y (s i)) x v = 0) (γ : π) :
    mfderiv J I (fun y => f y γ) x v = 0 := by
  have hd : ∀ a, MDifferentiableAt J I (fun y => f y a) x := fun a =>
    (contMDiff_of_generators hs hf a).mdifferentiable (by simp) x
  have hγ : γ ∈ Subgroup.closure (Set.range s) := hs ▸ Subgroup.mem_top γ
  change @_root_.id E (mfderiv J I (fun y => f y γ) x v) = 0
  induction hγ using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact hv i
  | one =>
    rw [show (fun y => f y 1) = fun _ => 1 from funext fun y => map_one (f y), mfderiv_const]
    rfl
  | mul a b _ _ ha hb =>
    have h := mfderiv_comp_apply x (g := fun p : G × G => p.1 * p.2) (f := fun y => (f y a, f y b))
      ((contMDiff_mul I ∞).mdifferentiable (by simp) _) ((hd a).prodMk (hd b)) v
    rw [mfderiv_prodMk (hd a) (hd b)] at h
    rw [show (fun y => f y (a * b)) = (fun p : G × G => p.1 * p.2) ∘ fun y => (f y a, f y b) from
      funext fun y => map_mul (f y) a b]
    exact h.trans ((congrArg _ (Prod.ext ha hb)).trans (map_zero _))
  | inv a _ ha =>
    rw [show (fun y => f y a⁻¹) = (fun g : G => g⁻¹) ∘ fun y => f y a from
      funext fun y => map_inv (f y) a]
    exact (mfderiv_comp_apply x (g := fun g : G => g⁻¹) (f := fun y => f y a)
      ((contMDiff_inv I ∞).mdifferentiable (by simp) _) (hd a) v).trans
        ((congrArg _ ha).trans (map_zero _))

end MonoidHom
