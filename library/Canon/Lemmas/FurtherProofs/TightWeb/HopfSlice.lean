/-
The instanton homology of the Hopf link.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.HopfSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Timed
import Canon.Lemmas.FurtherProofs.SingularDetection.Hopf
import Canon.Lemmas.FurtherProofs.SingularDetection.HopfMapSphere
import Canon.Lemmas.FurtherProofs.TightWeb.HopfSum
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.EquationSystem.Exists
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Conformal
import Canon.Lemmas.FurtherProofs.WebHomology.HopfSphere
import Canon.Lemmas.FurtherProofs.WebHomology.LinkBundle
import Canon.Lemmas.FurtherProofs.WebHomology.LinkSlice

/-!
# The slice of the Hopf link

The three-sphere with a Hopf link has an odd number of orbits of critical connections.  So a cycle
pairs with a cocycle.

## Main result

* `FurtherProofs.TightWeb.IsHopfSphere.exists_floerSlice`
-/

open scoped Manifold Quaternion ContDiff ComplexConjugate RealInnerProductSpace
open Set Metric

namespace FurtherProofs.TightWeb

open Orbifold WebHomology
open Manifold (IsConformalAt contMDiffAt_complex_conj)

/-- **The slice of the Hopf link** has a cycle which pairs with a cocycle. -/
theorem IsHopfSphere.exists_floerSlice
    [OrbifoldSpace (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    {T₀ : MetricFrame (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
    {F₀ : QuaternionBundle T₀}
    {U₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h : IsHopfSphere F₀ U₀) :
    ∃ (H : FloerSlice) (a : H.Space → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (m : H.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (p q : ZMod 2) (χ η : H.Generator → ℂ),
      IsDivision (fun _ : Unit => H) F₀ (fun _ => a) (fun _ => m) ∧ H.IsCycle p χ ∧
        H.IsCocycle q η ∧ ∑ s, χ s * η s ≠ 0 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hF := h.isHopfOver
  have hψ := hF.isHopfMap
  obtain ⟨φ, hφ, -, hn, hl⟩ := exists_isHopfBall_sphere (one_pow 2)
  -- the functions of the sphere, one of them reflected
  let ψ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ × ℂ :=
    ((sphereMap x).1, conj (sphereMap x).2)
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => (sphereMap x).2 :=
    contDiff_snd.contMDiff.comp hψ.contMDiff
  have hc (x) : IsConformalAt (𝓡 3) (fun y => (ψ y).2) (fun y => (sphereMap y).2) x :=
    ⟨fun _ => 1, .of_forall fun _ => contMDiffAt_const, one_ne_zero,
      .inr (.of_forall fun _ => (one_mul _).symm)⟩
  have hψ' : IsHopfMap (𝓡 3) ψ := {
    contMDiff := fun x => (contDiff_fst.contMDiff.comp hψ.contMDiff x).prodMk_space
      (contMDiffAt_complex_conj (hs x))
    ne_zero := fun x h0 => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h0
      exact hψ.ne_zero x (Prod.ext h1 ((map_eq_zero _).1 h2))
    surjective_fst := hψ.surjective_fst
    surjective_snd := fun {x} hx => (hc x).surjective_mfderiv (hs x) ((map_eq_zero _).1 hx)
      (hψ.surjective_snd ((map_eq_zero _).1 hx)) }
  have hX : IsHopfSpace (𝓡 3) ψ := hF.isHopfSpace.of_isConformalAt (fun x => .refl _ x) hc
  obtain ⟨U, hU⟩ : ∃ U, F₀.IsHopfBy ψ U :=
    hF.toIsHopfBy.exists_of_algHom (.id ℝ ℂ) Complex.conjAe.toAlgHom
  -- they are those of the Hopf link of a ball
  have key (v : Space) : ∃ r : ℝ, 0 < r ∧ ψ (φ.symm v) = r • hopfFunctions v := by
    obtain ⟨r, hr, h1⟩ := hn v
    replace h1 : sphereMap (φ.symm v) = _ := h1
    exact ⟨r, hr, by simp [ψ, h1, Prod.ext_iff]⟩
  have hz {c : ℂ × ℂ →L[ℝ] ℂ} (hc : ∀ x, c (ψ x) = 0 → (sphereMap x).1 = 0 ∨ (sphereMap x).2 = 0)
      (x) : c (ψ x) = 0 ↔ x ∈ φ.symm '' {v | c (hopfFunctions v) = 0} := by
    constructor
    · intro hx
      obtain ⟨v, -, rfl⟩ := hl.ge (hc x hx)
      obtain ⟨r, hr, h1⟩ := key v
      rw [h1, map_smul] at hx
      exact ⟨v, (smul_eq_zero.1 hx).resolve_left hr.ne', rfl⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨r, -, h1⟩ := key v
      rw [h1, map_smul, show c (hopfFunctions v) = 0 from hv, smul_zero]
  have hn' (c : ℂ × ℂ →L[ℝ] ℂ) (x : unitPart φ) : c (ψ x) = 0 ∧ c (hopfFunctions (φ x)) = 0 ∨
      0 < ⟪c (ψ x), c (hopfFunctions (φ x))⟫ := by
    obtain ⟨r, hr, h1⟩ := key (φ x)
    rw [φ.left_inv x.2.1] at h1
    rw [h1, map_smul, real_inner_smul_left]
    refine or_iff_not_imp_left.2 fun h0 => mul_pos hr (real_inner_self_pos.2 fun h2 => h0 ?_)
    exact ⟨by rw [h2, smul_zero], h2⟩
  obtain ⟨H, j, G, hj, hj', hjF, hG, h1⟩ := hφ.exists_floerSlice isClosed_empty hψ' hX
    (fun x => (hz (c := .fst ℝ ℂ ℂ) (fun _ => .inl) x).trans (by rw [empty_union]; rfl))
    (fun x => hz (c := .snd ℝ ℂ ℂ) (fun _ h0 => .inr ((map_eq_zero (starRingEnd ℂ)).1 h0)) x) hF.isOver hU
    (isMarked_of_isHopfBy hφ.closedBall_subset hψ' hU ⟨hn' (.fst ℝ ℂ ℂ), hn' (.snd ℝ ℂ ℂ)⟩)
  obtain ⟨p, q, χ, η, h2⟩ := H.exists_pairing_of_odd hG h1
  exact ⟨H, j, fun _ => .refl ℝ _, p, q, χ, η, ⟨fun _ x =>
    (hjF.agreesAt (hj.ge (mem_univ x))).isCoveredAt, fun _ _ _ _ => rfl, fun x y hxy =>
      Sigma.ext rfl (heq_of_eq (j.injOn (hj.ge (mem_univ _)) (hj.ge (mem_univ _)) hxy)), fun y =>
        ⟨⟨(), j.symm y⟩, j.right_inv (hj'.ge (mem_univ y))⟩⟩, h2⟩

end FurtherProofs.TightWeb
