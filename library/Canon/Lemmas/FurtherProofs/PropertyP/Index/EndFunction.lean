/-
Functions on a product end which are products of a function of the time with one on the slices.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.HalfLineShift
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ProductEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedField

/-!
# Products on an end

On a product end a function `k` of the time, a function `v` on the slices and a field `S` of
isometries of the values, such as the rotation between two frames, give the function
`k(t) S(y) v(y)` on the end, extended by zero.

## Main definitions

* `FurtherProofs.PropertyP.IsTurnField`: smooth fields of isometries compatible with an action.
* `FurtherProofs.PropertyP.endFunction`: the products.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.contMDiff_endFunction`: smooth products.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {S : N → V →L[ℝ] V}

variable (J) in
/-- The field `S` of isometries of the values is smooth and compatible with the action. -/
structure IsTurnField (S : N → V →L[ℝ] V) (r : G → V →L[ℝ] V) (V₀ : Submodule ℝ V) : Prop where
  contMDiff : ContMDiff J 𝓘(ℝ, V →L[ℝ] V) ∞ S
  norm_map (y : N) (v : V) : ‖S y v‖ = ‖v‖
  isTwistedField : IsTwistedField S r V₀ r V₀

namespace IsTurnField

variable [FiniteDimensional ℝ V] (hS : IsTurnField J S r V₀)
include hS

/-- The adjoint is the inverse. -/
theorem apply_adjoint (y : N) (v : V) : S y (ContinuousLinearMap.adjoint (S y) v) = v := by
  have h1 := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (S y)).1 (hS.norm_map y)
  have h2 : Function.Injective (S y).toLinearMap := (injective_iff_map_eq_zero _).2 fun w hw => by
    rw [← norm_eq_zero, ← hS.norm_map y]
    exact norm_eq_zero.2 hw
  obtain ⟨w, rfl⟩ := LinearMap.injective_iff_surjective.1 h2 v
  exact congrArg (S y) (DFunLike.congr_fun h1 w)

/-- The field commutes with the projection onto the subspace. -/
theorem map_starProjection (y : N) (v : V) :
    S y (V₀.starProjection v) = V₀.starProjection (S y v) := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hS.isTwistedField.mem y _ (V₀.starProjection_apply_mem v)) fun w hw => ?_).symm
  have h2 : Function.Injective ((S y).toLinearMap.restrict (hS.isTwistedField.mem y)) :=
    (injective_iff_map_eq_zero _).2 fun w hw => Subtype.ext (by
      have h3 : S y w = 0 := congrArg Subtype.val hw
      rw [ZeroMemClass.coe_zero, ← norm_eq_zero, ← hS.norm_map y, h3, norm_zero])
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 h2 ⟨w, hw⟩
  have hu' : S y u = w := congrArg Subtype.val hu
  rw [← hu', ← map_sub]
  exact ((LinearIsometry.mk (S y).toLinearMap (hS.norm_map y)).inner_map_map _ _).trans
    ((Submodule.mem_orthogonal' V₀ _).1 (V₀.sub_starProjection_mem_orthogonal v) _ u.2)

end IsTurnField

/-- The function `k(t) S(y) v(y)` on an end, extended by zero. -/
def endFunction (τ : M → ℝ) (j : OpenPartialHomeomorph (ℝ × N) M) (S : N → V →L[ℝ] V) (k : ℝ → ℝ)
    (v : N → V) : M → V :=
  {x | 0 < τ x}.indicator fun x => k (j.symm x).1 • S (j.symm x).2 (v (j.symm x).2)

variable {τ : M → ℝ} {j : OpenPartialHomeomorph (ℝ × N) M} {k : ℝ → ℝ} {v : N → V}

theorem endFunction_of_pos {x : M} (hx : 0 < τ x) :
    endFunction τ j S k v x = k (j.symm x).1 • S (j.symm x).2 (v (j.symm x).2) :=
  indicator_of_mem (show x ∈ {x | 0 < τ x} from hx) _

theorem endFunction_of_nonpos {x : M} (hx : ¬ 0 < τ x) : endFunction τ j S k v x = 0 :=
  indicator_of_notMem (show x ∉ {x | 0 < τ x} from hx) _

namespace IsProductEnd

variable {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} (h : IsProductEnd G f e τ R j)
include h

theorem endFunction_coord {p : ℝ × N} (hp : 0 < p.1) :
    endFunction τ j S k v (j p) = k p.1 • S p.2 (v p.2) := by
  rw [endFunction_of_pos (by rwa [h.height p hp]), j.left_inv (h.mem_source hp)]

/-- Products with twisted functions on the slices are twisted. -/
theorem isCarried_endFunction (hS : IsTurnField J S r V₀) (k : ℝ → ℝ) (hv : IsCarried r V₀ v) :
    IsCarried r V₀ (endFunction τ j S k v) where
  mem x := by
    by_cases hx : 0 < τ x
    · rw [endFunction_of_pos hx]
      exact V₀.smul_mem _ (hS.isTwistedField.mem _ _ (hv.mem _))
    · rw [endFunction_of_nonpos hx]
      exact V₀.zero_mem
  smul g x := by
    by_cases hx : 0 < τ x
    · rw [endFunction_of_pos hx, endFunction_of_pos ((h.pos_smul_iff g x).2 hx),
        (h.symm_smul g hx).1, hv.smul, hS.isTwistedField.smul, map_smul]
    · rw [endFunction_of_nonpos hx, endFunction_of_nonpos fun h' => hx ((h.pos_smul_iff g x).1 h'),
        map_zero]

variable [CompactSpace N] [T2Space M]

omit [T2Space M] in
/-- The support of a product with a test function. -/
theorem exists_isCompact_endFunction (k : halfLineTests) : ∃ K : Set M, IsCompact K ∧
    K ⊆ {x | 0 < τ x} ∧ ∀ (S : N → V →L[ℝ] V) (v : N → V), ∀ x ∉ K,
      endFunction τ j S k.1 v x = 0 := by
  refine ⟨j '' (tsupport k.1 ×ˢ univ), ?_, ?_, fun S v x hx => ?_⟩
  · refine (k.2.2.1.isCompact.prod isCompact_univ).image_of_continuousOn
      (j.continuousOn.mono fun p hp => h.mem_source (k.2.2.2 hp.1))
  · rintro _ ⟨p, hp, rfl⟩
    have hp' : 0 < p.1 := k.2.2.2 hp.1
    rwa [mem_ofPred_eq, h.height p hp']
  · by_cases hx0 : 0 < τ x
    · have h1 : j (j.symm x) = x := j.right_inv (h.target_eq ▸ hx0)
      rw [endFunction_of_pos hx0, image_eq_zero_of_notMem_tsupport fun h2 =>
        hx ⟨j.symm x, ⟨h2, mem_univ _⟩, h1⟩, zero_smul]
    · exact endFunction_of_nonpos hx0

/-- **Products of smooth functions** with test functions are smooth. -/
theorem contMDiff_endFunction (k : halfLineTests) (hS : ContMDiff J 𝓘(ℝ, V →L[ℝ] V) ∞ S)
    (hv : ContMDiff J 𝓘(ℝ, V) ∞ v) : ContMDiff I 𝓘(ℝ, V) ∞ (endFunction τ j S k.1 v) := by
  obtain ⟨K, hK, hKτ, hK0⟩ := h.exists_isCompact_endFunction (V := V) k
  intro x
  by_cases hx : x ∈ j.target
  · have h1 : ContMDiffAt I (𝓘(ℝ, ℝ).prod J) ∞ j.symm x :=
      h.contMDiffOn_symm.contMDiffAt (j.open_target.mem_nhds hx)
    have h2 : ContMDiffAt I 𝓘(ℝ, V) ∞
        (fun x => k.1 (j.symm x).1 • S (j.symm x).2 (v (j.symm x).2)) x :=
      (k.2.1.contMDiff.contMDiffAt.comp x (contMDiffAt_fst.comp x h1)).smul
        ((hS.contMDiffAt.comp x (contMDiffAt_snd.comp x h1)).clm_apply
          (hv.contMDiffAt.comp x (contMDiffAt_snd.comp x h1)))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [j.open_target.mem_nhds hx] with y hy
    exact endFunction_of_pos (h.target_eq ▸ hy : y ∈ {x | 0 < τ x})
  · refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h3 => hx (h.target_eq ▸ hKτ h3)] with y hy
    exact hK0 S v y hy

end IsProductEnd

end FurtherProofs.PropertyP
