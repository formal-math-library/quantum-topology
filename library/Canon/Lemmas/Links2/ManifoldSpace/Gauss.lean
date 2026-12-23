import Canon.Lemmas.Links2.ManifoldSpace.Family
import Canon.Topology.Grassmannian

/-!
# The Gauss map of a continuous family of submanifolds

The tangent planes of the members of a continuous family of submanifolds depend continuously on the
parameter and the point. So a structure with values in the Grassmannian, which is to lift the Gauss
map along the identity, is no structure at all.

## Main results

* `Published2.ManifoldSpace.IsContinuousFamily.gauss`: the graphs of the Gauss maps of a continuous
  family are a family of submanifolds with structure.
-/

open Set Filter HigherBord ContinuousLinearMap
open scoped ContDiff Topology

namespace Published2.ManifoldSpace

section Kernel

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem isUnit_comp_adjoint {B : V →L[ℝ] E} (hB : Function.Surjective B) :
    IsUnit (B ∘L B.adjoint) := by
  have hinj : Function.Injective (B ∘L B.adjoint) := by
    refine (injective_iff_map_eq_zero _).2 fun e he => ?_
    have h1 : B.adjoint e = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ), adjoint_inner_left]
      have h2 : B (B.adjoint e) = 0 := he
      rw [h2, inner_zero_right]
    obtain ⟨v, rfl⟩ := hB e
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← adjoint_inner_left, h1, inner_zero_left]
  exact isUnit_iff_bijective.2
    ⟨hinj, LinearMap.surjective_of_injective (f := (B ∘L B.adjoint : E →ₗ[ℝ] E)) hinj⟩

private theorem starProjection_ker {B : V →L[ℝ] E} (hB : Function.Surjective B) :
    B.ker.starProjection = 1 - B.adjoint ∘L Ring.inverse (B ∘L B.adjoint) ∘L B := by
  have hu := Ring.mul_inverse_cancel _ (isUnit_comp_adjoint hB)
  ext v
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · have h1 : B (B.adjoint (Ring.inverse (B ∘L B.adjoint) (B v))) = B v := congr($hu (B v))
    refine LinearMap.mem_ker.2 ?_
    change B (v - B.adjoint (Ring.inverse (B ∘L B.adjoint) (B v))) = 0
    rw [map_sub, h1, sub_self]
  · have h1 : v - (1 - B.adjoint ∘L Ring.inverse (B ∘L B.adjoint) ∘L B) v =
        B.adjoint (Ring.inverse (B ∘L B.adjoint) (B v)) := sub_sub_cancel v _
    rw [h1, Submodule.mem_orthogonal]
    intro u hu
    have h2 : B u = 0 := hu
    rw [adjoint_inner_right, h2, inner_zero_left]

private theorem surjective_of_isUnit {B : V →L[ℝ] E} (hB : IsUnit (B ∘L B.adjoint)) :
    Function.Surjective B := fun e =>
  have ⟨v, hv⟩ := (isUnit_iff_bijective.1 hB).2 e
  ⟨B.adjoint v, hv⟩

private theorem continuousAt_starProjection_ker {B : V →L[ℝ] E} (hB : Function.Surjective B) :
    ContinuousAt (fun B : V →L[ℝ] E =>
      1 - B.adjoint ∘L Ring.inverse (B ∘L B.adjoint) ∘L B) B := by
  have h1 : ContinuousAt (fun B : V →L[ℝ] E => B ∘L B.adjoint) B :=
    (continuous_id.clm_comp (adjoint (𝕜 := ℝ) (E := V) (F := E)).continuous).continuousAt
  have h2 : ContinuousAt (fun B : V →L[ℝ] E => Ring.inverse (B ∘L B.adjoint)) B :=
    ContinuousAt.comp (g := Ring.inverse) (NormedRing.inverse_continuousAt
      (isUnit_comp_adjoint hB).unit) h1
  exact continuousAt_const.sub ((adjoint (𝕜 := ℝ) (E := V) (F := E)).continuous.continuousAt.clm_comp
    (h2.clm_comp continuousAt_id))

end Kernel

variable {P V : Type*} [TopologicalSpace P] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ∞} {d : ℕ} {U : Set V}

/-- A continuous family of submanifolds, with the graphs of the Gauss maps of its members: a family
of submanifolds with a structure whose kind is the Grassmannian itself. -/
theorem IsContinuousFamily.gauss {M : P → Set V} (h : IsContinuousFamily n d U M) (hn : 1 ≤ n) :
    IsStructuredFamily n d U (RealGrassmannian.toSubmodule (d := d) (E := V))
      fun p => {z | z.1 ∈ M p ∧ z.2.toSubmodule = tangentSpace (M p) z.1} := by
  have hinj : Function.Injective (RealGrassmannian.toSubmodule (d := d) (E := V)) := fun A B h =>
    Subtype.ext ((IsStarProjection.ext_iff A.2.1 B.2.1).2 h)
  have hval (A : RealGrassmannian d V) : A.1 = A.toSubmodule.starProjection :=
    (isStarProjection_iff_eq_starProjection_range.1 A.2.1).2
  have hM (p : P) : Prod.fst '' {z : V × RealGrassmannian d V | z.1 ∈ M p ∧
      z.2.toSubmodule = tangentSpace (M p) z.1} = M p := by
    ext x
    refine ⟨fun ⟨z, hz, hx⟩ => hx ▸ hz.1, fun hx => ?_⟩
    refine ⟨(x, ⟨(tangentSpace (M p) x).starProjection, isStarProjection_starProjection, ?_⟩),
      ⟨hx, Submodule.range_starProjection _⟩, rfl⟩
    rw [Submodule.range_starProjection]
    exact finrank_tangentSpace (h.isSubmanifold p) hx
  refine ⟨fun h1 h2 => hinj (h1.2.trans h2.2.symm), ?_, fun {p x y} hxy O hO => ?_,
    fun {p x y} hxy => ?_⟩
  · simp_rw [hM]
    exact h
  · obtain ⟨c, f, -, hf⟩ := h.exists_isFamilyEquation p x hxy.1
    let e : (Fin c → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin c) := (EuclideanSpace.equiv (Fin c) ℝ).symm
    let B : P × V → V →L[ℝ] EuclideanSpace ℝ (Fin c) := fun z =>
      (e : (Fin c → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin c)) ∘L fderiv ℝ (f z.1) z.2
    have hB : ContinuousAt B (p, x) := continuousAt_const.clm_comp (hf.continuousAt_fderiv hn)
    have hBs : Function.Surjective (B (p, x)) := e.surjective.comp hf.surjective
    have hker (z : P × V) : (B z).ker = (fderiv ℝ (f z.1) z.2).ker := by
      ext v
      simp [B]
    have htan : ∀ᶠ z in 𝓝 (p, x), z.2 ∈ M z.1 → Function.Surjective (B z) →
        tangentSpace (M z.1) z.2 = (B z).ker := by
      filter_upwards [hf.eventually_mem_iff.eventually_nhds] with z hz hzM hs
      have h1 : ∀ᶠ y in 𝓝 z.2, y ∈ M z.1 ↔ f z.1 y = 0 :=
        (show Continuous fun y : V => (z.1, y) by fun_prop).continuousAt.eventually hz
      obtain ⟨G, hG, hGo, hzG⟩ := mem_nhds_iff.1 h1
      rw [hker]
      refine tangentSpace_eq_ker ⟨hf.contDiff z.1, fun w => ?_, G, hGo, hzG, ?_⟩ hzM
      · obtain ⟨v, hv⟩ := hs (e w)
        exact ⟨v, e.injective hv⟩
      · ext y
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, and_congr_left_iff]
        exact fun hy => hG hy
    have hunit : ∀ᶠ z in 𝓝 (p, x), IsUnit (B z ∘L (B z).adjoint) := by
      have h1 : ContinuousAt (fun z => B z ∘L (B z).adjoint) (p, x) :=
        hB.clm_comp ((adjoint (𝕜 := ℝ) (E := V)).continuous.continuousAt.comp hB)
      exact h1.eventually_mem (Units.isOpen.mem_nhds (isUnit_comp_adjoint hBs))
    have hy : y.1 = 1 - (B (p, x)).adjoint ∘L
        Ring.inverse (B (p, x) ∘L (B (p, x)).adjoint) ∘L B (p, x) := by
      rw [← starProjection_ker hBs, hval, hxy.2]
      simp_rw [htan.self_of_nhds hxy.1 hBs]
    obtain ⟨O', hO', hsub⟩ := mem_nhds_induced _ y O |>.1 hO
    rw [hy] at hO'
    filter_upwards [htan, hunit, (ContinuousAt.comp (g := fun B : V →L[ℝ] EuclideanSpace ℝ (Fin c) =>
      1 - B.adjoint ∘L Ring.inverse (B ∘L B.adjoint) ∘L B) (continuousAt_starProjection_ker hBs)
        hB).eventually_mem hO'] with z h1 h2 h3 y' hy'
    refine hsub ?_
    have h4 := surjective_of_isUnit h2
    rw [mem_preimage, hval, hy'.2]
    simp_rw [h1 hy'.1 h4]
    rw [starProjection_ker h4]
    exact h3
  · rw [hM]
    exact hxy.2.symm

end Published2.ManifoldSpace
