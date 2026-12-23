/-
Hitchin's tensor at the reducible classes of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Lift
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ProjectiveTwist
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.SolutionFamily
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.RatioPairing

/-!
# Hitchin's tensor at the reducible classes

Let the values of the tensor of a variation of the complex structure on the differentials of affine
coordinates of the moduli space be continuous through the reducible classes.  Then the values on the
ratios of the homogeneous coordinates extend continuously to the whole circle bundle: the twists
move every point to one where the affine coordinates are defined.

## Main results

* `FurtherTheory.Faithful.ProjectiveFrame.hasContinuousExtension_ratioPairing`
-/

open Complex FlatConnection Filter QuantumRep.SUn Topology
open scoped Manifold ContDiff Matrix MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {N : ℕ} {Q : QuantumModuli 2 2 0} [Nonempty (IrrTotal Q)] {C : TeichmullerCoordinates 2 N}
  {y : EuclideanSpace ℝ (Fin N)} {i : Fin N}
  (F : ProjectiveFrame Q (C.lift y) (C.isTeichmullerPoint_lift y) 4) {b : Fin 4}
  {c : SpecialUnitaryModuli 2 2 0 → Fin 4 → ℂ}
  (hc : ∀ p, F.toFun p b ≠ 0 → F.toFun p = F.toFun p b • c (Q.proj p))
  (hd : letI := Q.charted
    ∀ p : IrrTotal Q, F.toFun p.1 b ≠ 0 → ∀ j, IsHolomorphicFunctionAt (𝓡 (moduliDim 2 2))
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y))
      (fun x : irreducibleModuli 2 2 0 => c x.1 j) (Q.projIrr p))
  (hG : letI := Q.charted
    ∀ j k, ∃ G : Q.Total → ℂ, (∀ p, F.toFun p b ≠ 0 → ContinuousAt G p) ∧ ∀ p : IrrTotal Q,
      F.toFun p.1 b ≠ 0 → variationPairing Q C y i (Q.projIrr p)
        (dComplex (𝓡 (moduliDim 2 2)) (fun x : irreducibleModuli 2 2 0 => c x.1 j) (Q.projIrr p))
        (dComplex (𝓡 (moduliDim 2 2)) (fun x : irreducibleModuli 2 2 0 => c x.1 k) (Q.projIrr p)) =
          G p.1)

namespace ProjectiveFrame

include hc hd hG

omit [Nonempty (IrrTotal Q)] in
/-- The values of the tensor have limits where the affine coordinates are defined. -/
theorem exists_tendsto_ratioPairing {p₀ : Q.Total} (h0 : F.toFun p₀ b ≠ 0) (j k l o : Fin 4) :
    ∃ a, Tendsto (ratioPairing Q C y i (fun q => F.toFun q.1 j) (fun q => F.toFun q.1 k)
      (fun q => F.toFun q.1 l) fun q => F.toFun q.1 o) (comap Subtype.val (𝓝 p₀)) (𝓝 a) := by
  let := Q.charted
  choose G hGc hGv using hG
  have hF : ∀ j, Continuous fun p => F.toFun p j := fun j =>
    (continuous_apply j).comp F.continuous_toFun
  let R : Q.Total → ℂ := fun p => F.toFun p b ^ 2 * (F.toFun p j * F.toFun p l * G k o p -
    F.toFun p j * F.toFun p o * G k l p - F.toFun p k * F.toFun p l * G j o p +
      F.toFun p k * F.toFun p o * G j l p)
  have hR : ContinuousAt R p₀ := by
    have h1 : ∀ j k l o, ContinuousAt (fun p => F.toFun p j * F.toFun p k * G l o p) p₀ :=
      fun j k l o => ((hF j).continuousAt.mul (hF k).continuousAt).mul (hGc l o p₀ h0)
    exact ((hF b).continuousAt.pow 2).mul ((((h1 j l k o).sub (h1 j o k l)).sub
      (h1 k l j o)).add (h1 k o j l))
  refine ⟨R p₀, (hR.tendsto.comp tendsto_comap).congr' ?_⟩
  filter_upwards [preimage_mem_comap ((hF b).continuousAt.eventually_ne h0)] with p hp
  have hs : ∀ j, (fun q : IrrTotal Q => F.toFun q.1 j) ∈
    Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y) := F.mem_verlindeFibre
  have he : ∀ j, (fun q : IrrTotal Q => F.toFun q.1 j) =ᶠ[𝓝 p]
      fun q => c (Q.projIrr q).1 j * F.toFun q.1 b := fun j => by
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      ((hF b).continuousAt.eventually_ne hp)] with q hq
    exact (congrFun (hc q.1 hq) j).trans (mul_comm _ _)
  have hm : ∀ j, MDifferentiableAt (𝓡 (moduliDim 2 2)) 𝓘(ℝ, ℂ)
      (fun x : irreducibleModuli 2 2 0 => c x.1 j) (Q.projIrr p) := fun j =>
    (hd p hp j).1.mdifferentiableAt (by simp)
  have hb := (hs b).1.1.mdifferentiable (by simp) p
  have h1 : ∀ j k, ratioForm (fun q : IrrTotal Q => F.toFun q.1 j) (fun q => F.toFun q.1 k) p =
      _ := fun j k => ratioForm_mul ((hs j).2.1 p) ((hs k).2.1 p) hb (hm j) (hm k) (he j) (he k)
  rw [Function.comp_apply, ratioPairing, h1, h1, smul_sub, smul_sub, smul_smul, smul_smul,
    smul_smul, smul_smul, variationPairing_sub (hd p hp k).2 (hd p hp j).2 (hd p hp o).2
      (hd p hp l).2, hGv k o p hp, hGv k l p hp, hGv j o p hp, hGv j l p hp]
  have h2 : ∀ j, F.toFun p.1 j = c (Q.projIrr p).1 j * F.toFun p.1 b := fun j => (he j).self_of_nhds
  simp only [R]
  rw [h2 j, h2 k, h2 l, h2 o]
  ring

/-- **The values of the tensor extend continuously** through the reducible classes. -/
theorem hasContinuousExtension_ratioPairing {s s' t t' : IrrTotal Q → ℂ}
    (hs : s ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y))
    (hs' : s' ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y))
    (ht : t ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y))
    (ht' : t' ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y)) :
    HasContinuousExtension (fun p : IrrTotal Q => p.1) (ratioPairing Q C y i s s' t t') := by
  refine hasContinuousExtension_of_tendsto (F.dense_irreducible rfl) fun p₀ => ?_
  let Ψ : ∀ χ : Fin 2 × Fin 2 → ZMod 2, Q.BundleLift (QuantumModuli.IsTwist χ) := fun χ =>
    (nonempty_bundleLift_isTwist_genusTwo χ).some
  choose A hA using fun χ => F.exists_twistMatrix rfl (Ψ χ)
  obtain ⟨χ, hχ⟩ := F.exists_twist_ne_zero hA p₀ b
  have hF : ∀ j, (fun q : IrrTotal Q => F.toFun q.1 j) ∘ (Ψ χ).restrict ∈
      Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y) := fun j =>
    comp_twist_mem_verlindeFibre _ (F.mem_verlindeFibre j)
  -- the sections as linear combinations of the twisted coordinates
  have h1 : ∀ {s : IrrTotal Q → ℂ},
      s ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y) → ∃ a : Fin 4 → ℂ,
        s = fun q => ∑ j, a j * ((fun q : IrrTotal Q => F.toFun q.1 j) ∘ (Ψ χ).restrict) q :=
    fun hs => by
      obtain ⟨P, hP, hPs⟩ := F.exists_isHomogeneous rfl hs
      obtain ⟨a, ha⟩ := exists_eq_sum_of_isHomogeneous_one hP
      refine ⟨a ᵥ* (A χ)⁻¹, funext fun q => ?_⟩
      have h2 : F.toFun q.1 = (A χ)⁻¹ *ᵥ F.toFun ((Ψ χ).restrict q).1 := by
        rw [(Ψ χ).restrict_apply, hA, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
          ((Matrix.isUnit_iff_isUnit_det _).1 (F.isUnit_twistMatrix hA χ)), Matrix.one_mulVec]
      refine (hPs q).trans ((ha _).trans ?_)
      change a ⬝ᵥ F.toFun q.1 = (a ᵥ* (A χ)⁻¹) ⬝ᵥ F.toFun ((Ψ χ).restrict q).1
      rw [← Matrix.dotProduct_mulVec, ← h2]
  obtain ⟨a, rfl⟩ := h1 hs
  obtain ⟨a', rfl⟩ := h1 hs'
  obtain ⟨b, rfl⟩ := h1 ht
  obtain ⟨b', rfl⟩ := h1 ht'
  choose l hl using F.exists_tendsto_ratioPairing hc hd hG
    (p₀ := (Ψ χ).toHomeomorph p₀) (by rwa [hA])
  have h3 : Tendsto (Ψ χ).restrict (comap Subtype.val (𝓝 p₀))
      (comap Subtype.val (𝓝 ((Ψ χ).toHomeomorph p₀))) := by
    refine tendsto_comap_iff.2 ?_
    rw [show Subtype.val ∘ (Ψ χ).restrict = (Ψ χ).toHomeomorph ∘ Subtype.val from
      funext (Ψ χ).restrict_apply]
    exact ((Ψ χ).toHomeomorph.continuous.tendsto p₀).comp tendsto_comap
  refine ⟨_, (tendsto_finsetSum Finset.univ fun j _ => tendsto_finsetSum Finset.univ fun k _ =>
    tendsto_finsetSum Finset.univ fun l _ => tendsto_finsetSum Finset.univ fun o _ =>
      ((hl j k l o).comp h3).const_mul (a j * a' k * b l * b' o)).congr fun p => ?_⟩
  rw [ratioPairing_sum hF]
  simp only [Function.comp_apply, ratioPairing_twist _ (F.mem_verlindeFibre _)
    (F.mem_verlindeFibre _) (F.mem_verlindeFibre _) (F.mem_verlindeFibre _)]

end ProjectiveFrame

end FurtherTheory.Faithful

end
