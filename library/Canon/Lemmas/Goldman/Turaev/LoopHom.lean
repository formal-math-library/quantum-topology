/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Goldman.LoopValue
import Canon.Homfly.ProjectedLink
import Canon.Lemmas.Goldman.Turaev.CoreHomotopy
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The projection of the framed HOMFLYPT skein algebra to the loops of the surface

Sending a link of `F × ℝ` to the product of the values of the free classes of its projected
components respects isotopy, and, when the parameters `a`, `z`, `δ` specialise to `1`, `0`, `N`,
the three relations.  It gives a ring homomorphism of the skein algebra onto the algebra of loops.

## Main definitions and results

* `Goldman.projectedClasses`: the value of a link.
* `Goldman.projectedClasses_eq_of_isotopic`: it is an invariant of isotopy.
* `Goldman.exists_loopHom`: the homomorphism.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

open Skein Homfly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The product of the values of the free classes of the projected cores of a family of bands in
`F × ℝ`. -/
def projectedClasses (N : ℕ) {n : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) : LoopAlgebra F :=
  ∏ i, loopValue N (FreeLoopClass.mk (ContinuousMap.fst.comp (hb.coreLoop i)))

/-- Projections of homotopic loops have the same class. -/
theorem mk_fst_comp_eq {κ κ' : C(Circle, F × ℝ)} (h : κ.Homotopic κ') :
    FreeLoopClass.mk (ContinuousMap.fst.comp κ) = FreeLoopClass.mk (ContinuousMap.fst.comp κ') :=
  Quotient.sound ((ContinuousMap.Homotopic.refl ContinuousMap.fst).comp h)

/-- Isotopic links have the same value. -/
theorem projectedClasses_eq_of_isotopic (N : ℕ)
    {L L' : OrientedFramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (h : OrientedFramedLink.Isotopic L L') :
    projectedClasses N L.2.2 = projectedClasses N L'.2.2 := by
  induction h with
  | rel L L' h =>
    obtain ⟨G, σ, e, hG, hGb, -, h0, h1⟩ := h
    refine Fintype.prod_equiv σ _ _ fun i => congrArg _ (mk_fst_comp_eq ?_)
    have hh := IsBandFamily.coreLoop_homotopic_of_family (fun i => (hG i).continuous) hGb i
    have e0 : (hGb 0 (by simp)).coreLoop i = L.2.2.coreLoop i :=
      L.2.2.eq_coreLoop i fun s => by rw [IsBandFamily.coreLoop_exp, h0]
    have e1 : (hGb 1 (by simp)).coreLoop i = L'.2.2.coreLoop (σ i) :=
      L'.2.2.eq_coreLoop _ fun s => by rw [IsBandFamily.coreLoop_exp, h1, mul_zero]
    rwa [e0, e1] at hh
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The value of two families placed beside each other is the product of the values, for any
families with the same projected cores. -/
theorem projectedClasses_append (N : ℕ) {n m : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    {c : Fin m → ℝ × ℝ → F × ℝ} {bc : Fin (n + m) → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c)
    (hbc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) bc)
    (hl : ∀ i s, (bc (Fin.castAdd m i) (s, 0)).1 = (b i (s, 0)).1)
    (hr : ∀ j s, (bc (Fin.natAdd n j) (s, 0)).1 = (c j (s, 0)).1) :
    projectedClasses N hbc = projectedClasses N hb * projectedClasses N hc := by
  rw [projectedClasses, Fin.prod_univ_add]
  refine congrArg₂ _ (Finset.prod_congr rfl fun i _ => congrArg _ (congrArg _ ?_))
    (Finset.prod_congr rfl fun j _ => congrArg _ (congrArg _ ?_)) <;>
  · ext z
    obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
    simp [IsBandFamily.coreLoop_exp, hl, hr]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F]

/-- **The projection to loops.**  If `a`, `z` and `δ` specialise to `1`, `0` and `N`, there is a
ring homomorphism of the skein algebra of `F × ℝ` to the algebra of loops of `F` which sends
scalars to their specialisations and a link to the product of the values of its projected
components. -/
theorem exists_loopHom (o : Manifold.Orientation I F) (N : ℕ) (a z δ : PowerSeries ℚ)
    (ha : PowerSeries.constantCoeff a = 1) (hz : PowerSeries.constantCoeff z = 0)
    (hδ : PowerSeries.constantCoeff δ = (N : ℚ)) :
    ∃ Φ : FramedSkein (thickenedOrientation o) a z δ →+* LoopAlgebra F,
      (∀ f : PowerSeries ℚ, Φ (algebraMap (PowerSeries ℚ) _ f) =
        MvPolynomial.C (PowerSeries.constantCoeff f)) ∧
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b),
        Φ (FramedSkein.mk (thickenedOrientation o) a z δ b hb) = projectedClasses N hb := by
  let c : PowerSeries ℚ →+* LoopAlgebra F := MvPolynomial.C.comp PowerSeries.constantCoeff
  let _ : Module (PowerSeries ℚ) (LoopAlgebra F) := Module.compHom _ c
  have hsmul : ∀ (f : PowerSeries ℚ) (p : LoopAlgebra F),
      f • p = MvPolynomial.C (PowerSeries.constantCoeff f) * p := fun _ _ => rfl
  let f : OrientedLinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) → LoopAlgebra F :=
    Quotient.lift (fun L : OrientedFramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) => projectedClasses N L.2.2)
      fun _ _ h => projectedClasses_eq_of_isotopic N h
  let φ := FramedSkein.lift (o := thickenedOrientation o) (a := a) (z := z) (δ := δ) f
    (fun n m bp bm bz hp hm hbz h => by
      rw [hsmul, hz, map_zero, zero_mul]
      refine sub_eq_zero.2 (Finset.prod_congr rfl fun i _ => congrArg _ (mk_fst_comp_eq ?_))
      exact h.homotopic_coreLoop hp hm i)
    (fun n b k g hb hg h => by
      rw [hsmul, ha, map_one, one_mul]
      exact Finset.prod_congr rfl fun i _ => congrArg _ (mk_fst_comp_eq
        (h.homotopic_coreLoop hb hg i)))
    (fun n b χ hb hb' hχ _ => by
      rw [hsmul, hδ]
      show projectedClasses N hb' = _ * projectedClasses N hb
      rw [projectedClasses, Fin.prod_univ_add, Fin.prod_univ_one, mul_comm]
      have htriv : (FreeLoopClass.mk (ContinuousMap.fst.comp
          (hb'.coreLoop (Fin.natAdd n (0 : Fin 1))))).IsTrivial :=
        ⟨(χ 0).1, mk_fst_comp_eq (homotopic_coreLoop_circleBand hχ.1.continuous hb' 0)⟩
      rw [loopValue, dif_pos htriv]
      refine congrArg _ (Finset.prod_congr rfl fun i _ => congrArg _ (congrArg _ ?_))
      rw [hb.eq_coreLoop i (c := hb'.coreLoop (Fin.castAdd 1 i)) fun s => by
        rw [IsBandFamily.coreLoop_exp, Fin.append_left]])
  have hφ : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b),
      φ (FramedSkein.mk (thickenedOrientation o) a z δ b hb) = projectedClasses N hb :=
    fun n b hb => FramedSkein.lift_mk f _ _ _ b hb
  have hone : φ 1 = 1 := (hφ 0 _ _).trans (Finset.prod_eq_one fun i _ => i.elim0)
  have hmul : ∀ x y, φ (x * y) = φ x * φ y := by
    let μ := FramedSkeinAlgebra.mul o a z δ
    let ν : LoopAlgebra F →ₗ[PowerSeries ℚ] LoopAlgebra F →ₗ[PowerSeries ℚ] LoopAlgebra F :=
      LinearMap.mk₂ _ (· * ·) add_mul
        (fun r p q => by rw [hsmul, hsmul, mul_assoc]) mul_add
        (fun r p q => by rw [hsmul, hsmul, mul_left_comm])
    have h : μ.compr₂ φ = ν.compl₁₂ φ φ :=
      FramedSkein.hom_ext fun n b hb => FramedSkein.hom_ext fun m b' hb' => by
        show φ (μ _ _) = φ _ * φ _
        rw [FramedSkeinAlgebra.mul_mk, hφ, hφ, hφ]
        exact projectedClasses_append N hb hb' (hb.stack hb') (fun i s => by simp)
          fun j s => by simp
    exact fun x y => LinearMap.congr_fun (LinearMap.congr_fun h x) y
  refine ⟨{ toFun := φ, map_one' := hone, map_mul' := hmul, map_zero' := map_zero φ,
            map_add' := map_add φ }, fun g => ?_, hφ⟩
  show φ (algebraMap (PowerSeries ℚ) _ g) = _
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hone, hsmul, mul_one]

/-- A link with given projection has the product of the values of the given loops. -/
theorem projectedClasses_of_isLinkWithProjection (o : Manifold.Orientation I F) (N : ℕ)
    {a z δ : PowerSeries ℚ} {Φ : FramedSkein (thickenedOrientation o) a z δ →+* LoopAlgebra F}
    (hΦ : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b),
      Φ (FramedSkein.mk (thickenedOrientation o) a z δ b hb) = projectedClasses N hb)
    {n : ℕ} {l : FramedSkein (thickenedOrientation o) a z δ} {c : Fin n → C(Circle, F)}
    (h : IsLinkWithProjection o a z δ l c) :
    Φ l = ∏ i, loopValue N (FreeLoopClass.mk (c i)) := by
  obtain ⟨b, hb, γ, hc, hγ, rfl⟩ := h
  rw [hΦ]
  refine Finset.prod_congr rfl fun i _ => congrArg _ ?_
  rw [← show FreeLoopClass.mk (γ i) = FreeLoopClass.mk (c i) from Quotient.sound (hγ i)]
  refine congrArg _ ?_
  ext w
  obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul w
  simp [IsBandFamily.coreLoop_exp, hc]

end Goldman
