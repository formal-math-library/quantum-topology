/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.KOrientedBundle
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The images of a family of projections are a vector bundle

A continuous equivariant family of projections of a finite-dimensional real representation is a
direct summand of a product bundle.  Near a point `x₀` the projections map the image over `x₀`
isomorphically to those over the other points, so the images form an equivariant vector bundle.

## Main definitions

* `KTheory.TrivialSummand G X`: equivariant families of projections.
* `KTheory.TrivialSummand.trivialisationAt`: the local trivialisations of the images.
* `KTheory.TrivialSummand.bundle`: the vector bundle of the images.
-/

noncomputable section

open Module Topology Bundle

namespace KTheory

/-- A **direct summand of a product bundle**: a continuous equivariant family of projections of a
finite-dimensional real representation. -/
structure TrivialSummand (G X : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] where
  /-- The space of the representation. -/
  Ambient : Type
  /-- It is a normed space. -/
  [normedAddCommGroup : NormedAddCommGroup Ambient]
  /-- The numbers are real. -/
  [normedSpace : NormedSpace ℝ Ambient]
  /-- It is finite-dimensional. -/
  [finiteDimensional : FiniteDimensional ℝ Ambient]
  /-- The representation. -/
  rep : G →* (Ambient →L[ℝ] Ambient)
  /-- It is continuous. -/
  continuous_rep : Continuous rep
  /-- The projection on the fibre over a point. -/
  proj : X → Ambient →L[ℝ] Ambient
  /-- The projections are continuous. -/
  continuous_proj : Continuous proj
  /-- They are idempotent. -/
  proj_mul_self : ∀ x, proj x * proj x = proj x
  /-- They are equivariant. -/
  proj_mul_rep : ∀ g x, proj (g • x) * rep g = rep g * proj x

namespace TrivialSummand

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  (E : TrivialSummand G X)

instance : NormedAddCommGroup E.Ambient := E.normedAddCommGroup

instance : NormedSpace ℝ E.Ambient := E.normedSpace

instance : FiniteDimensional ℝ E.Ambient := E.finiteDimensional

/-- The image of the projection over a point. -/
def Fibre (x : X) : Submodule ℝ E.Ambient :=
  (E.proj x).toLinearMap.eqLocus LinearMap.id

/-- The images of the projections lie in them. -/
theorem proj_mem (x : X) (v : E.Ambient) : E.proj x v ∈ E.Fibre x :=
  DFunLike.congr_fun (E.proj_mul_self x) v

/-- The pairs of a point and a vector of its fibre. -/
abbrev Total : Type _ :=
  TotalSpace ℝ fun x => E.Fibre x

/-- The total space is a subspace of the product with the representation. -/
instance : TopologicalSpace E.Total :=
  .induced (fun t => (t.1, (t.2 : E.Ambient))) instTopologicalSpaceProd

/-- The inclusion in this product is continuous. -/
theorem continuous_coe : Continuous fun t : E.Total => (t.1, (t.2 : E.Ambient)) :=
  continuous_induced_dom

/-- It is injective. -/
theorem coe_injective : Function.Injective fun t : E.Total => (t.1, (t.2 : E.Ambient)) := by
  rintro ⟨x, v⟩ ⟨y, w⟩ h
  obtain rfl : x = y := congrArg Prod.fst h
  exact congrArg (TotalSpace.mk x) (Subtype.ext (congrArg Prod.snd h))

/-- Its image is closed. -/
theorem isClosedEmbedding_coe : IsClosedEmbedding fun t : E.Total => (t.1, (t.2 : E.Ambient)) := by
  refine ⟨⟨⟨rfl⟩, E.coe_injective⟩, ?_⟩
  have he : Set.range (fun t : E.Total => (t.1, (t.2 : E.Ambient))) = {q | E.proj q.1 q.2 = q.2} :=
    Set.ext fun q => ⟨by rintro ⟨t, rfl⟩; exact t.2.2, fun h => ⟨⟨q.1, q.2, h⟩, rfl⟩⟩
  rw [he]
  exact isClosed_eq ((E.continuous_proj.comp continuous_fst).clm_apply continuous_snd)
    continuous_snd

/-! ### Local trivialisations -/

/-- The sum of the projections from the fibre over `x₀` to the fibre over `x` and from the kernel at
`x₀` to the kernel at `x`. -/
def transition (x₀ x : X) : E.Ambient →L[ℝ] E.Ambient :=
  E.proj x * E.proj x₀ + (1 - E.proj x) * (1 - E.proj x₀)

/-- At the point itself it is the identity. -/
theorem transition_self (x : X) : E.transition x x = 1 := by
  have h := E.proj_mul_self x
  simp [transition, sub_mul, mul_sub, h]

/-- It maps fibres to fibres. -/
theorem transition_mul_proj (x₀ x : X) :
    E.transition x₀ x * E.proj x₀ = E.proj x * E.proj x₀ := by
  have h := E.proj_mul_self x₀
  simp [transition, add_mul, mul_assoc, sub_mul, h]

/-- It maps kernels to kernels. -/
theorem proj_mul_transition (x₀ x : X) :
    E.proj x * E.transition x₀ x = E.proj x * E.proj x₀ := by
  have h := E.proj_mul_self x
  simp [transition, mul_add, ← mul_assoc, mul_sub, h]

/-- It depends continuously on the point. -/
theorem continuous_transition (x₀ : X) : Continuous (E.transition x₀) :=
  (E.continuous_proj.mul continuous_const).add
    ((continuous_const.sub E.continuous_proj).mul continuous_const)

/-- The points near `x₀` where it is invertible. -/
def near (x₀ : X) : Set X :=
  {x | IsUnit (E.transition x₀ x)}

/-- They form an open set. -/
theorem isOpen_near (x₀ : X) : IsOpen (E.near x₀) :=
  Units.isOpen.preimage (E.continuous_transition x₀)

/-- The point itself is one of them. -/
theorem mem_near (x : X) : x ∈ E.near x :=
  (congrArg IsUnit (E.transition_self x)).mpr isUnit_one

/-- The inverse of the projection from the fibre over `x₀` to the fibre over a near point `x`. -/
def retract (x₀ x : X) : E.Ambient →ₗ[ℝ] E.Fibre x₀ :=
  (E.proj x₀ * Ring.inverse (E.transition x₀ x)).toLinearMap.codRestrict (E.Fibre x₀) fun _ =>
    E.proj_mem x₀ _

/-- It is a left inverse. -/
theorem retract_proj {x₀ x : X} (hx : x ∈ E.near x₀) (v : E.Fibre x₀) :
    E.retract x₀ x (E.proj x v) = v := by
  have hv : E.proj x₀ v = v := v.2
  have h : E.proj x₀ * Ring.inverse (E.transition x₀ x) * (E.proj x * E.proj x₀) = E.proj x₀ := by
    rw [← transition_mul_proj, mul_assoc, Ring.inverse_mul_cancel_left _ _ hx, proj_mul_self]
  refine Subtype.ext (Eq.trans ?_ ((DFunLike.congr_fun h v.1).trans hv))
  change _ = E.proj x₀ (Ring.inverse (E.transition x₀ x) (E.proj x (E.proj x₀ v)))
  rw [hv]
  rfl

/-- It is a right inverse. -/
theorem proj_retract {x₀ x : X} (hx : x ∈ E.near x₀) (v : E.Fibre x) :
    E.proj x (E.retract x₀ x v) = v := by
  have h : E.proj x * E.proj x₀ * Ring.inverse (E.transition x₀ x) = E.proj x := by
    rw [← proj_mul_transition, Ring.mul_inverse_cancel_right _ _ hx]
  exact (DFunLike.congr_fun h v.1).trans v.2

/-- It depends continuously on `x`. -/
theorem continuousOn_retract (x₀ : X) :
    ContinuousOn (fun t : E.Total => E.retract x₀ t.1 t.2) (π ℝ _ ⁻¹' E.near x₀) := by
  refine continuousOn_of_forall_continuousAt fun t ht => ?_
  obtain ⟨u, hu⟩ := ht
  have hi : ContinuousAt (fun t : E.Total => Ring.inverse (E.transition x₀ t.1)) t :=
    ContinuousAt.comp (g := Ring.inverse) (hu ▸ NormedRing.inverse_continuousAt u)
      ((E.continuous_transition x₀).comp E.continuous_coe.fst).continuousAt
  exact IsInducing.subtypeVal.continuousAt_iff.2 ((E.proj x₀).continuous.continuousAt.comp
    (hi.clm_apply E.continuous_coe.snd.continuousAt))

/-- **The local trivialisation** of the bundle near a point `x₀`, with the fibre over `x₀`. -/
def trivialisationAt (x₀ : X) : Trivialization (E.Fibre x₀) (π ℝ fun x => E.Fibre x) where
  toFun t := (t.1, E.retract x₀ t.1 t.2)
  invFun q := ⟨q.1, E.proj q.1 q.2, E.proj_mem q.1 q.2⟩
  source := π ℝ (fun x => E.Fibre x) ⁻¹' E.near x₀
  target := E.near x₀ ×ˢ Set.univ
  map_source' _ ht := ⟨ht, trivial⟩
  map_target' _ hq := hq.1
  left_inv' t ht := E.coe_injective (Prod.ext rfl (E.proj_retract ht t.2))
  right_inv' q hq := Prod.ext rfl (E.retract_proj hq.1 q.2)
  open_source := (E.isOpen_near x₀).preimage E.continuous_coe.fst
  open_target := (E.isOpen_near x₀).prod isOpen_univ
  continuousOn_toFun := E.continuous_coe.fst.continuousOn.prodMk (E.continuousOn_retract x₀)
  continuousOn_invFun := (continuous_induced_rng.2 (continuous_fst.prodMk
    ((E.continuous_proj.comp continuous_fst).clm_apply
      (continuous_subtype_val.comp continuous_snd)))).continuousOn
  baseSet := E.near x₀
  open_baseSet := E.isOpen_near x₀
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-! ### The bundle -/

/-- The group maps fibres to fibres. -/
def smulMap (g : G) (x : X) : E.Fibre x →ₗ[ℝ] E.Fibre (g • x) :=
  (E.rep g).toLinearMap.restrict fun v hv =>
    (DFunLike.congr_fun (E.proj_mul_rep g x) v).trans (congrArg (E.rep g) hv)

instance : MulAction G E.Total where
  smul g t := ⟨g • t.1, E.smulMap g t.1 t.2⟩
  one_smul t := E.coe_injective (Prod.ext (one_smul G t.1) (DFunLike.congr_fun (map_one E.rep) _))
  mul_smul g h t := E.coe_injective
    (Prod.ext (mul_smul g h t.1) (DFunLike.congr_fun (map_mul E.rep g h) _))

instance [ContinuousSMul G X] : ContinuousSMul G E.Total :=
  ⟨continuous_induced_rng.2 ((continuous_fst.smul (E.continuous_coe.fst.comp continuous_snd)).prodMk
    ((E.continuous_rep.comp continuous_fst).clm_apply (E.continuous_coe.snd.comp continuous_snd)))⟩

/-- **The vector bundle of the images** of the projections. -/
def bundle [IsTopologicalGroup G] [ContinuousSMul G X] : EquivariantVectorBundle G X where
  Fibre x := E.Fibre x
  exists_trivialization x :=
    let e : E.Fibre x ≃L[ℝ] (Fin (finrank ℝ (E.Fibre x)) → ℝ) :=
      .ofFinrankEq (finrank_fin_fun ℝ).symm
    ⟨_, (E.trivialisationAt x).transFiberHomeomorph e.toHomeomorph, E.mem_near x, fun y _ =>
      (e.toLinearMap ∘ₗ E.retract x y ∘ₗ (E.Fibre y).subtype).isLinear⟩
  exists_linearMap_smul g x := ⟨E.smulMap g x, fun _ => rfl⟩

/-- Its fibres have the topology of subspaces of the representation. -/
theorem isInducing_coe_fibre [IsTopologicalGroup G] [ContinuousSMul G X] (x : X) :
    IsInducing fun v : E.bundle.Fibre x => (v.1 : E.Ambient) :=
  have h : IsInducing (TotalSpace.mk x : E.bundle.Fibre x → E.Total) := ⟨rfl⟩
  (IsInducing.of_comp_iff (isEmbedding_prodMkRight x).isInducing).1
    (E.isClosedEmbedding_coe.isInducing.comp h)

/-- The stabiliser of a point acts on its fibre by the representation. -/
theorem coe_smul [IsTopologicalGroup G] [ContinuousSMul G X] {x : X}
    (k : MulAction.stabilizer G x) (v : E.bundle.Fibre x) :
    ((k • v : E.bundle.Fibre x).1 : E.Ambient) = E.rep k v.1 :=
  congrArg (fun t : E.Total => (t.2 : E.Ambient)) (E.bundle.mk_smul k v)

end TrivialSummand

end KTheory
