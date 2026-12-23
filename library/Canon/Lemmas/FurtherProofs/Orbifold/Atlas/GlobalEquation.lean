/-
Links in the 3-sphere with given local equations.
-/
import Canon.Lemmas.Manifold.EquationSystem.Exists
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Cone
import Canon.Lemmas.FurtherProofs.SingularForms.Conical
import Canon.Lemmas.FurtherProofs.SingularForms.SphereMap

/-!
# Defining functions with given local equations

A link in the 3-sphere has a defining function.  If the 3-sphere has the cone angle `π` along the
link, given by local equations, there is one which agrees with all of them up to factors and
conjugation.

## Main results

* `FurtherProofs.Orbifold.isEquation_definingFunction`,
  `FurtherProofs.Orbifold.exists_isDefiningFunction_eq`: defining functions are equations.
* `FurtherProofs.Orbifold.ConeStructure.exists_isDefiningFunction`: the function for given local
  equations.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate RealInnerProductSpace
open Set Manifold Metric SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {ζ : ℍ[ℝ] → ℂ}

/-- The points of the 3-sphere are unit quaternions. -/
private theorem norm_toQuaternion_eq_one (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖toQuaternion x‖ = 1 :=
  (norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 x.2)

/-- **A defining function of a link** is an equation of it. -/
theorem isEquation_definingFunction (h : IsDefiningFunction Γ ζ) :
    IsEquation (𝓡 3) Γ.link.carrier
      fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ζ (toQuaternion x) where
  contMDiff := contMDiff_definingFunction h
  eq_zero_iff x := (definingFunction_eq_zero_iff h x).trans (by simp [Knot.Link.mem_carrier])
  surjective x hx c := by
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hx
    have hq := norm_toQuaternion_eq_one (Γ.link i t)
    obtain ⟨L, hL, hLu⟩ := exists_hasMFDerivAt h.simpleFunction.contDiff_extension (Γ.link i t)
    obtain ⟨a, b, hab⟩ := h.2.2 i t
    obtain ⟨w, hw, rfl⟩ := exists_inner_eq_zero_and_eq (q := toQuaternion (Γ.link i t))
      (D := fderiv ℝ h.simpleFunction.extension (toQuaternion (Γ.link i t))) ⟨a, b, by
        rwa [SimpleFunction.fderiv_extension _ hq, SimpleFunction.fderiv_extension _ hq]⟩ c
    obtain ⟨u, rfl⟩ := exists_toQuaternion_mfderiv_eq _ hw
    refine ⟨u, (DFunLike.congr_fun (hL.congr_of_eventuallyEq ?_).mfderiv u).trans (hLu u)⟩
    exact .of_forall fun y => (h.simpleFunction.extension_apply (norm_toQuaternion_eq_one y)).symm

/-- **An equation of a link** is a defining function. -/
theorem exists_isDefiningFunction_eq {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ}
    (hg : IsEquation (𝓡 3) Γ.link.carrier g) :
    ∃ ζ, IsDefiningFunction Γ ζ ∧ ∀ x, ζ (toQuaternion x.1) = g x := by
  obtain ⟨ζ, hζ, hζg⟩ := InstantonKnot.exists_contDiff_eq hg.contMDiff
  refine ⟨ζ, ⟨GaugeAnalysis.smoothOn_sphere hg.contMDiff hζg, fun q hq => ?_, fun i t => ?_⟩, hζg⟩
  · obtain ⟨x, rfl⟩ : ∃ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, toQuaternion x = q :=
      ⟨⟨Quaternion.linearIsometryEquivTuple q, mem_sphere_zero_iff_norm.2
        ((LinearIsometryEquiv.norm_map _ q).trans hq)⟩,
          Quaternion.linearIsometryEquivTuple.symm_apply_apply q⟩
    rw [hζg, hg.eq_zero_iff, Knot.Link.mem_carrier]
    exact exists_congr fun i => exists_congr fun t => ⟨fun h => by rw [h], fun h =>
      (Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective h)).symm⟩
  · obtain ⟨L, hL, hLu⟩ := exists_hasMFDerivAt hζ (Γ.link i t)
    have hq := norm_toQuaternion_eq_one (Γ.link i t)
    set q := toQuaternion (Γ.link i t)
    have hframe (a : Fin 3) : fderiv ℝ ζ q (q * imUnit a) = frameDeriv a ζ q :=
      (frameDeriv_eq_of_hasFDerivAt a (hζ.differentiable (by simp) q).hasFDerivAt).symm
    have hsum (c : ℂ) : ∃ r : Fin 3 → ℝ, ∑ a, r a • frameDeriv a ζ q = c := by
      obtain ⟨u, hu⟩ := hg.surjective (Γ.link i t) (Knot.Link.mem_carrier.2 ⟨i, t, rfl⟩) c
      obtain rfl : (fun y => ζ (toQuaternion y.1)) = g := funext hζg
      have h1 := (hLu u).symm.trans ((DFunLike.congr_fun hL.mfderiv u).symm.trans hu)
      rw [← sum_inner_smul_mul_imUnit hq (inner_toQuaternion_mfderiv _ u), map_sum] at h1
      exact ⟨_, (Finset.sum_congr rfl fun a _ => by rw [map_smul, hframe]).trans h1⟩
    by_contra! h
    obtain ⟨r, hr⟩ := hsum 1
    obtain ⟨s, hs⟩ := hsum Complex.I
    have h1 : (Complex.I * conj (1 : ℂ)).im = 0 := by
      rw [← hr, ← hs, map_sum, Finset.sum_mul_sum, Complex.im_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_mul_mul_comm,
        ← Complex.ofReal_mul, Complex.im_ofReal_mul, h, mul_zero]
    simp at h1

/-- **A global equation** of a link in the 3-sphere with given local equations. -/
theorem ConeStructure.exists_isDefiningFunction
    (C : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hC : C.zeros = Γ.link.carrier) : ∃ ζ : SimpleFunction, IsDefiningFunction Γ ζ.toFun ∧
      ∀ k, ∀ x ∈ C.source k,
        IsConformalAt (𝓡 3) (C.equation k) (fun y => ζ.toFun (toQuaternion y)) x := by
  obtain ⟨z, hz⟩ := GaugeAnalysis.exists_isDefiningFunction Γ
  obtain ⟨g, hg, hgC⟩ := (isEquation_definingFunction hz).exists_isConformalAt isClosed_univ
    (hC ▸ C.isEquationSystem) fun x _ => mem_iUnion.2 (C.exists_mem_source x)
  obtain ⟨ζ, hζ, hζg⟩ := exists_isDefiningFunction_eq hg
  refine ⟨hζ.simpleFunction, hζ, fun k x hx => ?_⟩
  obtain rfl : (fun y => ζ (toQuaternion y.1)) = g := funext hζg
  exact (hgC k x ⟨hx, trivial⟩).symm

end FurtherProofs.Orbifold
