import Canon.Geometry.Manifold.SubmanifoldTubularNeighborhood
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# A tubular neighbourhood of the plane in `ℝ⁴`

The plane `ℝ² × 0` with the tubular neighbourhood that adds the normal part of a vector to its base
point, and with the one that adds twice this part.
-/

open Bundle Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.PlaneTube

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

/-- The inclusion `(a, b) ↦ (a, b, 0, 0)` of the plane in `ℝ⁴`. -/
def inclL : ℝ² →L[ℝ] ℝ⁴ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => WithLp.toLp 2 ![a 0, a 1, 0, 0]
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun c a => by ext i; fin_cases i <;> simp }

/-- The tangential coordinates `(q₀, q₁)` of a point of `ℝ⁴`. -/
def tangentL : ℝ⁴ →L[ℝ] ℝ² :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => WithLp.toLp 2 ![q 0, q 1]
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun c a => by ext i; fin_cases i <;> simp }

/-- The normal part `(0, 0, q₂, q₃)` of a vector of `ℝ⁴`. -/
def normalL : ℝ⁴ →L[ℝ] ℝ⁴ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => WithLp.toLp 2 ![0, 0, q 2, q 3]
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun c a => by ext i; fin_cases i <;> simp }

theorem inclL_tangentL_add_normalL (q : ℝ⁴) : inclL (tangentL q) + normalL q = q := by
  ext i; fin_cases i <;> simp [inclL, tangentL, normalL]

theorem tangentL_inclL (a : ℝ²) : tangentL (inclL a) = a := by
  ext i; fin_cases i <;> simp [inclL, tangentL]

theorem tangentL_normalL (q : ℝ⁴) : tangentL (normalL q) = 0 := by
  ext i; fin_cases i <;> simp [normalL, tangentL]

theorem normalL_inclL (a : ℝ²) : normalL (inclL a) = 0 := by
  ext i; fin_cases i <;> simp [inclL, normalL]

theorem normalL_normalL (q : ℝ⁴) : normalL (normalL q) = normalL q := by
  ext i; fin_cases i <;> simp [normalL]

/-- The inclusion of the plane in `ℝ⁴` as a smooth map. -/
def incl : C^∞⟮𝓡 2, ℝ²; 𝓡 4, ℝ⁴⟯ := ⟨inclL, inclL.contMDiff⟩

theorem mfderiv_incl (x : ℝ²) : mfderiv (𝓡 2) (𝓡 4) incl x = inclL := by
  change mfderiv (𝓡 2) (𝓡 4) inclL x = inclL
  rw [mfderiv_eq_fderiv]
  exact inclL.fderiv

/-- The total space of the pullback of `T ℝ⁴` to the plane. -/
abbrev PullbackSpace : Type := TotalSpace ℝ⁴ (incl *ᵖ (TangentSpace (𝓡 4) : ℝ⁴ → Type))

/-- The vector of a point of the pullback of `T ℝ⁴` to the plane. -/
def vec (z : PullbackSpace) : ℝ⁴ := z.2

theorem trivializationAt_snd (x₀ : ℝ²) (z : PullbackSpace) :
    (trivializationAt ℝ⁴ (incl *ᵖ (TangentSpace (𝓡 4) : ℝ⁴ → Type)) x₀ z).2 = vec z := by
  have h : (trivializationAt ℝ⁴ (incl *ᵖ (TangentSpace (𝓡 4) : ℝ⁴ → Type)) x₀ z).2 =
      (trivializationAt ℝ⁴ (TangentSpace (𝓡 4) : ℝ⁴ → Type) (incl x₀) ⟨incl z.1, z.2⟩).2 := rfl
  rw [h]
  change (tangentBundleCore (𝓡 4) ℝ⁴).coordChange (achart _ (incl z.1)) (achart _ (incl x₀))
    (incl z.1) z.2 = _
  rw [tangentBundleCore_coordChange_model_space]
  rfl

theorem contMDiff_vec : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ⁴)) (𝓡 4) ∞ vec := by
  intro z₀
  have h : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ⁴)) ((𝓡 2).prod 𝓘(ℝ, ℝ⁴)) ∞
      (id : PullbackSpace → _) z₀ := contMDiffAt_id
  rw [contMDiffAt_totalSpace] at h
  exact h.2.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => (trivializationAt_snd _ z).symm)

/-- The point of the pullback with given base point and vector. -/
def pair (p : ℝ² × ℝ⁴) : PullbackSpace := ⟨p.1, p.2⟩

theorem contMDiff_pair {f : ℝ⁴ → ℝ² × ℝ⁴} (hf : ContDiff ℝ ∞ f) :
    ContMDiff (𝓡 4) ((𝓡 2).prod 𝓘(ℝ, ℝ⁴)) ∞ fun q => pair (f q) := by
  intro q
  rw [contMDiffAt_totalSpace]
  refine ⟨(contDiff_fst.comp hf).contMDiff q, ?_⟩
  exact ((contDiff_snd.comp hf).contMDiff q).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => trivializationAt_snd _ _)

/-- The subbundle of the vectors tangent to the plane. -/
abbrev tangentSub : ∀ x : ℝ², Submodule ℝ (TangentSpace (𝓡 4) (incl x)) :=
  (quotientNormalBundle (𝓡 2) (𝓡 4) incl).1

theorem mem_tangentSub {x : ℝ²} {w : ℝ⁴} : w ∈ tangentSub x ↔ normalL w = 0 := by
  change w ∈ LinearMap.range (mfderiv (𝓡 2) (𝓡 4) incl x).toLinearMap ↔ _
  rw [mfderiv_incl]
  constructor
  · rintro ⟨a, rfl⟩
    exact normalL_inclL a
  · intro h
    exact ⟨tangentL w, (by simpa [h] using inclL_tangentL_add_normalL w :
      inclL (tangentL w) = w)⟩

/-- The tubular neighbourhood of the plane: the class of `w` over `x` goes to `x` plus the normal
part of `w`. -/
def tube (p : quotientNormalBundle.Space (𝓡 4) incl tangentSub) : ℝ⁴ :=
  inclL p.1 + (tangentSub p.1).liftQ normalL.toLinearMap (fun _ h => mem_tangentSub.1 h) p.2

theorem tube_mk (x : ℝ²) (w : ℝ⁴) :
    tube (quotientNormalBundle.mk (𝓡 4) incl tangentSub x w) = inclL x + normalL w :=
  rfl

theorem contMDiff_tube : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ⁴)) (𝓡 4) ∞
    (tube ∘ quotientNormalBundle.ofPullback (𝓡 4) incl tangentSub) := by
  have h1 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ⁴)) (𝓡 4) ∞ fun z : PullbackSpace => inclL z.1 :=
    inclL.contMDiff.comp (contMDiff_proj (incl *ᵖ (TangentSpace (𝓡 4) : ℝ⁴ → Type)))
  have h2 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ⁴)) (𝓡 4) ∞ fun z : PullbackSpace => normalL (vec z) :=
    normalL.contMDiff.comp contMDiff_vec
  exact (contDiff_fst.add contDiff_snd).contMDiff.comp (h1.prodMk_space h2)

theorem continuous_tube : Continuous tube :=
  continuous_coinduced_dom.2 contMDiff_tube.continuous

/-- The inverse of the tubular neighbourhood of the plane. -/
def tubeInv (q : ℝ⁴) : quotientNormalBundle.Space (𝓡 4) incl tangentSub :=
  quotientNormalBundle.mk (𝓡 4) incl tangentSub (tangentL q) (normalL q)

theorem continuous_tubeInv : Continuous tubeInv :=
  (continuous_coinduced_rng (f := quotientNormalBundle.ofPullback (𝓡 4) incl tangentSub)).comp
    (contMDiff_pair (f := fun q => (tangentL q, normalL q))
      (tangentL.contDiff.prodMk normalL.contDiff)).continuous

theorem tube_tubeInv (q : ℝ⁴) : tube (tubeInv q) = q := by
  rw [tubeInv, tube_mk, normalL_normalL, inclL_tangentL_add_normalL]

theorem tubeInv_tube (p : quotientNormalBundle.Space (𝓡 4) incl tangentSub) :
    tubeInv (tube p) = p := by
  obtain ⟨x, v⟩ := p
  obtain ⟨w, rfl⟩ : ∃ w : ℝ⁴, Submodule.Quotient.mk (p := tangentSub x) w = v :=
    Submodule.Quotient.mk_surjective _ v
  have h1 : tangentL (inclL x + normalL w) = x := by
    rw [map_add, tangentL_inclL, tangentL_normalL, add_zero]
  have h2 : normalL (inclL x + normalL w) = normalL w := by
    rw [map_add, normalL_inclL, normalL_normalL, zero_add]
  have h3 : normalL (normalL w - w) = 0 := by rw [map_sub, normalL_normalL, sub_self]
  change tubeInv (inclL x + normalL w) = _
  rw [tubeInv, h1, h2]
  exact congrArg (Sigma.mk x) ((Submodule.Quotient.eq _).2 (mem_tangentSub.2 h3))

/-- The map `(x, [w]) ↦ x + (0, 0, w₂, w₃)` is a tubular neighbourhood of the plane in `ℝ⁴`. -/
theorem isTubularNeighborhood_tube : IsTubularNeighborhood (𝓡 2) (𝓡 4) incl tube where
  isEmbedding := (Homeomorph.mk ⟨tube, tubeInv, tubeInv_tube, tube_tubeInv⟩ continuous_tube
    continuous_tubeInv).isEmbedding
  contMDiff := contMDiff_tube
  surjective_mfderiv z := by
    let s : ℝ⁴ → PullbackSpace := fun q => pair (z.1 + tangentL q, vec z + normalL q)
    have hs : ContMDiff (𝓡 4) ((𝓡 2).prod 𝓘(ℝ, ℝ⁴)) ∞ s := contMDiff_pair
      ((contDiff_const.add tangentL.contDiff).prodMk (contDiff_const.add normalL.contDiff))
    have hs0 : s 0 = z := by
      simp only [s, map_zero, add_zero]
      rfl
    have hcomp : (tube ∘ quotientNormalBundle.ofPullback (𝓡 4) incl tangentSub) ∘ s =
        fun q => (inclL z.1 + normalL (vec z)) + q := by
      funext q
      change inclL (z.1 + tangentL q) + normalL (vec z + normalL q) = _
      rw [map_add, map_add, normalL_normalL, add_add_add_comm, inclL_tangentL_add_normalL]
    have h := mfderiv_comp (0 : ℝ⁴) (contMDiff_tube.mdifferentiableAt (by simp) (x := s 0))
      (hs.mdifferentiableAt (by simp))
    rw [hcomp, mfderiv_eq_fderiv, fderiv_const_add, fderiv_fun_id, hs0] at h
    exact fun v => ⟨mfderiv (𝓡 4) ((𝓡 2).prod 𝓘(ℝ, ℝ⁴)) s 0 v,
      (congrArg (fun L : ℝ⁴ →L[ℝ] ℝ⁴ => L v) h).symm⟩
  map_zero x := by
    change inclL x + normalL 0 = _
    rw [map_zero, add_zero]
    rfl
  map_boundary p hp := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
    exact hp.elim

/-- The map of `ℝ⁴` that doubles the normal coordinates. -/
def stretch : ℝ⁴ ≃L[ℝ] ℝ⁴ :=
  .equivOfInverse (.id ℝ ℝ⁴ + normalL) (.id ℝ ℝ⁴ - (2⁻¹ : ℝ) • normalL)
    (fun q => by ext i; fin_cases i <;> simp [normalL] <;> ring)
    (fun q => by ext i; fin_cases i <;> simp [normalL] <;> ring)

theorem stretch_apply (q : ℝ⁴) : stretch q = q + normalL q :=
  rfl

/-- The map `(x, [w]) ↦ x + 2 (0, 0, w₂, w₃)` is a tubular neighbourhood of the plane as well. -/
theorem isTubularNeighborhood_stretch :
    IsTubularNeighborhood (𝓡 2) (𝓡 4) incl (stretch ∘ tube) where
  isEmbedding := stretch.toHomeomorph.isEmbedding.comp isTubularNeighborhood_tube.isEmbedding
  contMDiff := stretch.contDiff.contMDiff.comp contMDiff_tube
  surjective_mfderiv z := by
    have h := mfderiv_comp z ((stretch.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
      (contMDiff_tube.mdifferentiableAt (by simp) (x := z))
    have h' := isTubularNeighborhood_tube.surjective_mfderiv z
    rw [Function.comp_assoc, h, mfderiv_eq_fderiv, stretch.fderiv]
    exact stretch.surjective.comp h'
  map_zero x := by
    refine (congrArg stretch (isTubularNeighborhood_tube.map_zero x)).trans ?_
    rw [stretch_apply]
    exact (congrArg (inclL x + ·) (normalL_inclL x)).trans (add_zero _)
  map_boundary p hp := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
    exact hp.elim

end Manifold.PlaneTube
