/-
The classes of the meridians of a reading of a surgery tube.
-/
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.Bridge.Proofs.CGP.Torsion.PhaseDual.Meridian
import Canon.Bridge.Proofs.Manifold.LinkingForm.Complement
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.SingularHomology.LoopChain
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Divisible

/-!
# Meridian classes

For a surgery map `φ` on a tube `T`, the meridian `z ↦ φ (T j (0, z))` and every meridian of the
component of a reading of the tube in space have one class in `H₁(M; ℤ)`, and these classes
satisfy the relations of the linking matrix.

## Main results

* `FurtherTheory.ChargeChern.curveLoopClass_eq_of_isMeridianLoop`
* `FurtherTheory.ChargeChern.sum_linkingMatrix_zsmul_eq_zero`
* `FurtherTheory.ChargeChern.cycleClass_eq_curveLoopClass`
-/

noncomputable section

open AlgebraicTopology FundamentalGroup
open scoped Manifold ContDiff Real
open Metric (sphere)

namespace FurtherTheory.ChargeChern

variable {M : Type} [TopologicalSpace M]

/-- Elements that all homomorphisms to `ℂ / 2ℤ` send to one value are equal. -/
theorem eq_of_forall_hom_eq {A : Type} [AddCommGroup A] {a b : A}
    (h : ∀ c : A →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ), c a = c b) : a = b := by
  by_contra hne
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (sub_ne_zero.2 hne)
  let ι : AddCircle (1 : ℚ) →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
    QuotientAddGroup.map _ _ ((AddMonoidHom.mulLeft (2 : ℂ)).comp (Rat.castHom ℂ).toAddMonoidHom)
      (AddSubgroup.zmultiples_le_of_mem (AddSubgroup.mem_comap.2
        (AddSubgroup.mem_zmultiples_iff.2 ⟨1, by simp⟩)))
  have hι : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun q => by
    induction q using QuotientAddGroup.induction_on with | _ q
    intro hq
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 hq)
    refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨m, ?_⟩)
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, Rat.coe_castHom, zsmul_eq_mul] at hm
    rw [zsmul_eq_mul, mul_one]
    refine Rat.cast_injective (α := ℂ) (mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_)
    rw [← hm]
    push_cast
    ring
  exact hχ ((map_eq_zero_iff ι hι).1 (by
    rw [map_sub, map_sub]
    exact sub_eq_zero.2 (h (ι.comp χ))))

/-- Closed curves with one class in one homology theory have one class in the other. -/
theorem curveLoopClass_eq_of_loopHomologyClass_eq [PathConnectedSpace M] {γ γ' : C(Circle, M)}
    (h : Canon.loopHomologyClass γ = Canon.loopHomologyClass γ') :
    Canon.curveLoopClass γ = Canon.curveLoopClass γ' := by
  let q : Path (γ 1) (γ' 1) := PathConnectedSpace.somePath _ _
  set g := fundamentalGroupMulEquivOfPath q (Canon.curveClass γ)
  have hq : Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) (γ' 1)
      (Additive.ofMul g) = Canon.curveLoopClass γ :=
    Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ q _
  have hc : Canon.hurewiczHom (γ' 1) (Canon.abelianizedClass g) = Canon.loopHomologyClass γ := by
    show _ = Canon.hurewiczHom (γ 1) (Canon.abelianizedClass (Canon.curveClass γ))
    rw [Canon.hurewiczHom_eq_loopClass, Canon.hurewiczHom_eq_loopClass]
    exact Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ q _
  have he : Canon.abelianizedClass g = Canon.abelianizedClass (Canon.curveClass γ') :=
    (Canon.hurewiczHom_bijective (γ' 1)).1 (hc.trans h)
  rw [← hq, ← Canon.abelianizedHomologyEquiv_abelianizedClass, he,
    Canon.abelianizedHomologyEquiv_abelianizedClass]
  rfl

/-- The simplex once round a closed curve has the class of the curve. -/
theorem cycleClass_eq_curveLoopClass (γ : C(Circle, M)) (s : C(stdSimplex ℝ (Fin 2), M))
    (hs : ∀ x, s x = γ (Circle.exp (2 * π * (x : Fin 2 → ℝ) 1))) :
    cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 s) =
      Canon.curveLoopClass γ := by
  rw [show s = γ.comp Circle.loopSimplex from ContinuousMap.ext fun x =>
      (hs x).trans (congrArg γ (by rw [Circle.loopSimplex_apply]; rfl)),
    ← symm_loopChain, cycleClass_loopChain (g := Canon.curveClass γ)
      (representsLoop_fromPath _ γ fun _ => rfl)]
  rfl

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L}
  {o : Manifold.Orientation (𝓡 3) M} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ)
include hφ

/-- The meridians of a reading have the classes of the meridians of the tube. -/
theorem curveLoopClass_eq_of_isMeridianLoop [PathConnectedSpace M] (S : T.SpaceReading) (j : Fin n)
    {γ : C(Circle, ↥S.link.toLink.imageᶜ)} {γ' ν : C(Circle, M)}
    (hγ : Canon.IsMeridianLoop (Canon.standardOrientation 3) S.link.toLink.image
      (S.link.curve (S.index j)) Set.univ γ)
    (hγ' : ∀ z, γ' z = φ (S.toDiffeo.symm (Canon.toSphereThree (γ z))))
    (hν : ∀ z, ν z = φ (T j (0, (z : ℂ)))) :
    Canon.curveLoopClass γ' = Canon.curveLoopClass ν := by
  refine curveLoopClass_eq_of_loopHomologyClass_eq (eq_of_forall_hom_eq fun c => ?_)
  classical
  have hex : ∀ i : Fin n, ∃ a : ℂ, ∀ μ : C(Circle, M), (∀ z, μ z = φ (T i (0, (z : ℂ)))) →
      c (Canon.loopHomologyClass μ) = QuotientAddGroup.mk a := by
    intro i
    by_cases h : ∃ μ : C(Circle, M), ∀ z, μ z = φ (T i (0, (z : ℂ)))
    · obtain ⟨μ, hμ⟩ := h
      obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (c (Canon.loopHomologyClass μ))
      exact ⟨a, fun μ' hμ' => by
        rw [show μ' = μ from ContinuousMap.ext fun z => (hμ' z).trans (hμ z).symm, ← ha]⟩
    · exact ⟨0, fun μ hμ => absurd ⟨μ, hμ⟩ h⟩
  choose a ha using hex
  rw [ha j ν hν, ← S.isMeridianLift hφ ha (S.index j) γ γ' hγ hγ']
  simp

/-- A homomorphism from the fundamental group carries the meridians of the tube to elements that
satisfy the relations of the linking matrix. -/
private theorem sum_linkingMatrix_zsmul_eq_zero_of_hom {A : Type} [AddCommGroup A] {x : M}
    [PathConnectedSpace M] (f : Additive (FundamentalGroup M x) →+ A) (a : Fin n → A)
    (ha : ∀ i, ∀ μ : C(Circle, M), (∀ z, μ z = φ (T i (0, (z : ℂ)))) →
      f (Additive.ofMul (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (μ 1) x)
        (Canon.curveClass μ))) = a i) (j : Fin n) :
    ∑ i, L.linkingMatrix (fun i => (T.corePair i).sphereLinkingNumber 0 1) j i • a i = 0 := by
  refine hφ.sum_linkingMatrix_zsmul_eq_zero ((singularCohomologyOneEquivHom ℤ M A x).symm f)
    _ (fun i μ hμ => ?_) j
  have hg : RepresentsLoop (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (μ 1) x)
      (Canon.curveClass μ)) μ := (representsLoop_mulEquivOfPath_iff _).2
    (representsLoop_fromPath _ μ fun _ => rfl)
  refine (Manifold3.evalLoop_circleLoop_eq_of_representsLoop (x₀ := x) _ hg).trans ?_
  exact (DFunLike.congr_fun ((singularCohomologyOneEquivHom ℤ M A x).apply_symm_apply f)
    (Additive.ofMul _)).trans (ha i μ hμ)

/-- **The relations of the meridians.**  The classes of the meridians of the tube satisfy the
relations of the linking matrix. -/
theorem sum_linkingMatrix_zsmul_eq_zero [PathConnectedSpace M] (ν : Fin n → C(Circle, M))
    (hν : ∀ j z, ν j z = φ (T j (0, (z : ℂ)))) (j : Fin n) :
    ∑ i, L.linkingMatrix (fun i => (T.corePair i).sphereLinkingNumber 0 1) j i •
      Canon.curveLoopClass (ν i) = 0 :=
  sum_linkingMatrix_zsmul_eq_zero_of_hom hφ (x := Classical.arbitrary M)
    (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) _) _ (fun i μ hμ => by
      rw [show μ = ν i from ContinuousMap.ext fun z => (hμ z).trans (hν i z).symm]
      exact Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ _ _) j

end FurtherTheory.ChargeChern
