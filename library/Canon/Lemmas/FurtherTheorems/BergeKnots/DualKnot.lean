/-
The dual knot of a surgery: existence, and its exponent when the result is a lens space.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.Exponent
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Lemmas.Manifold3.SurgeryMap

/-!
# The dual knot of a surgery

The cores of the new solid tori of a surgery form a link, so every surgery framed by a tube has a
dual knot.  It is freely homotopic to the reversed meridian of the knot, which generates the first
homology of the result; if this is a lens space of order `p`, the exponent of the dual knot is
prime to `p`.

## Main results

* `exists_dual_knot_hasExponent`: the dual knot and its exponents.
-/

open Metric Set Topology unitInterval FundamentalGroup
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheorems.BergeKnots

open Manifold3 Manifold3.ComplexSphere FloerLinks.Greene

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- **Every surgery framed by a tube has a dual knot**, and if the result is the lens space
`L(p, q)`, the exponent of the dual knot is prime to `p`. -/
theorem exists_dual_knot_hasExponent
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T ![0] ![1] oM g) :
    ∃ K' : Knot.Link (𝓡 3) M 1, K'.carrier = (g '' K.carrierᶜ)ᶜ ∧
      ∀ {p : ℕ} {q : ℤ}, 0 < p → IsCoprime (p : ℤ) q → ∀ h : M ≃ₜ LensSpace p q,
        ∃ a : ℤ, IsCoprime (p : ℤ) a ∧
          HasExponent (LensSpace.mk p q) p q (fun t => h (K' 0 t)) a := by
  obtain ⟨hT2, hTo, S, r, s, he, hes, heo, hSs, hSo, hcov, hdet, hglue, -, -⟩ := id hg
  have hbS : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i) x) := fun i x =>
    SurgeryData.bijective_mfderiv_of_preservesAt (hSo i x)
  obtain ⟨C, V, hV⟩ := SurgeryData.exists_tube he.isEmbedding hSs hbS hdet hglue
  have hr := SurgeryData.range_eq_complement he.isInducing (fun i => (hSs i).continuous) hcov hglue
    (K := C) fun i t => by rw [← V.core, hV]
  refine ⟨C, ?_, fun {p q} hp hq h => ?_⟩
  · have h : g '' K.carrierᶜ = C.carrierᶜ := (image_eq_range g K.carrierᶜ).trans hr
    rw [h, compl_compl]
  -- the meridian generates the homology
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  let e : C(K.complement, M) := ⟨fun y => g y, he.continuous⟩
  let y := T.basePoint 0
  let m : Path y y := T.torusLoop 0 1 0
  have hm : ∀ t : I, (m t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (0, Complex.exp (2 * π * t * Complex.I)) := fun t => by simp [m, Knot.Tube.torusLoop]
  have hgen := SurgeryData.zpowers_abelianization_map_meridian he.isEmbedding hSs hbS hcov hdet
    hglue m hm
  set g₀ := FundamentalGroup.map e y (fromPath (Path.Homotopic.Quotient.mk m)) with hg₀
  -- the dual knot represents the inverse of the meridian
  obtain ⟨c, hc⟩ := exists_circleMap (x := C 0 0)
    { toFun := fun u : I => C 0 (2 * π * u)
      continuous_toFun := (C.contMDiff 0).continuous.comp (by fun_prop)
      source' := by simp
      target' := by simpa using C.periodic 0 0 }
  have hrep : RepresentsLoop g₀⁻¹ c := by
    let μ : C(Circle, K.complement) :=
      ⟨fun v => ⟨T 0 (0, (v : ℂ)), T.mem_complement 0 0 v.coe_ne_zero⟩,
        ((T.continuous 0).comp (by fun_prop)).subtype_mk _⟩
    have hμ : RepresentsLoop g₀ (e.comp μ) := (representsLoop_fromPath m μ fun t => Subtype.ext (by
      rw [hm]
      show T 0 (0, _) = _
      rw [Circle.coe_exp]
      push_cast
      rfl)).map e
    refine (hμ.inv (γ' := (e.comp μ).comp ⟨fun v => v⁻¹, continuous_inv⟩) fun z => rfl).of_homotopic
      (ContinuousMap.Homotopic.symm ?_)
    have hr1 : r 0 = -1 := by simpa [neg_eq_iff_eq_neg] using hdet 0
    refine homotopic_of_square ⟨fun x => V 0 (2 * π * x.2, (x.1 : ℝ) * Complex.exp
      (-(s 0 * (2 * π * x.2)) * Complex.I)), (V.continuous 0).comp (by fun_prop)⟩ (fun w => ?_)
      (fun u => ?_) fun u => ?_
    · have h0 := V.periodic 0 0 (w : ℂ)
      rw [zero_add] at h0
      have h1 : Complex.exp (-(s 0 * (2 * π) * Complex.I)) = 1 := by
        rw [show -((s 0 : ℂ) * (2 * π) * Complex.I) = ((-s 0 : ℤ) : ℂ) * (2 * π * Complex.I) by
          push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
      simp [h1, h0]
    · refine (hc u).trans ?_
      simp [V.core]
    · have hy : ((μ (Circle.exp (2 * π * u))⁻¹ : K.complement) : sphere _ _) = T 0
          (((![1] : Fin 1 → ℤ) 0 : ℝ) * (-(s 0 * (2 * π * u))) + (s 0 : ℝ) * (2 * π * u),
            Complex.exp (((0 : ℝ) : ℂ) + ((((![0] : Fin 1 → ℤ) 0 : ℝ) * (-(s 0 * (2 * π * u))) +
              (r 0 : ℝ) * (2 * π * u) : ℝ) : ℂ) * Complex.I)) := by
        show T 0 (0, _) = _
        rw [← Circle.exp_neg, Circle.coe_exp]
        simp [hr1]
      refine (hglue 0 _ _ _ _ hy).trans ?_
      rw [← hV]
      simp
  -- the exponent homomorphism
  have hf : IsQuotientMap (LensSpace.mk p q) := isQuotientMap_quotient_mk'
  have hfib := LensSpace.mk_eq_mk_iff p q
  obtain ⟨χ, hχ⟩ := exists_exponentHom hf hp hq hfib (h (g y))
  let ψ : FundamentalGroup M (g y) →* Circle := χ.comp (FundamentalGroup.map ⟨h, h.continuous⟩ _)
  obtain ⟨a, ha⟩ := exists_hasExponent hf hp hq hfib (γ := fun t => h (C 0 t))
    (h.continuous.comp (C.contMDiff 0).continuous) (by simpa using congrArg h (C.periodic 0 0))
  have hψ : ψ g₀⁻¹ = Circle.exp (2 * π / p) ^ a := by
    refine hχ _ _ (hrep.map ⟨h, h.continuous⟩) a ?_
    obtain ⟨Γ, hΓ, hΓ2⟩ := ha
    refine ⟨Γ, fun t ht => (hΓ t ht).trans (congrArg h ?_), hΓ2⟩
    have := hc ⟨t / (2 * π), div_nonneg ht.1 Real.two_pi_pos.le,
      (div_le_one Real.two_pi_pos).2 ht.2⟩
    simpa [mul_div_cancel₀ _ Real.two_pi_pos.ne'] using this.symm
  -- a loop of exponent one
  obtain ⟨l, hl⟩ : ∃ l, ψ l = Circle.exp (2 * π / p) := by
    obtain ⟨x, hx⟩ := hf.surjective (h (g y))
    set R := rot (Circle.exp (2 * π / p)) (Circle.exp (2 * π / p) ^ q) with hR
    have hRx : LensSpace.mk p q (R x) = LensSpace.mk p q x :=
      ((hfib x _).2 ⟨1, by simp [hR], by simp [hR]⟩).symm
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
      ComplexSphere.simplyConnectedSpace
    obtain ⟨δ⟩ := PathConnectedSpace.joined x (R x)
    let d : Path (h (g y)) (h (g y)) := (δ.map hf.continuous).cast hx.symm (hRx.trans hx).symm
    obtain ⟨b, hb⟩ := exists_circleMap d
    obtain ⟨l, hl⟩ := (map_homeomorph_bijective h (g y)).2 (fromPath (Path.Homotopic.Quotient.mk d))
    refine ⟨l, (congrArg χ hl).trans
      ((hχ _ b (representsLoop_fromPath d b hb) 1 ?_).trans (zpow_one _))⟩
    refine ⟨δ.toContinuousMap.comp ⟨fun t => projIcc 0 1 zero_le_one (t / (2 * π)),
      continuous_projIcc.comp (by fun_prop)⟩, fun t ht => ?_, ?_⟩
    · have hmem : t / (2 * π) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht.1 Real.two_pi_pos.le, (div_le_one Real.two_pi_pos).2 ht.2⟩
      refine Eq.trans ?_ ((hb ⟨_, hmem⟩).symm.trans
        (congrArg (fun v => b (Circle.exp v)) (mul_div_cancel₀ t Real.two_pi_pos.ne')))
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, projIcc_of_mem zero_le_one hmem]
      rfl
    · simp [Real.two_pi_pos.ne', hR]
  refine ⟨a, ?_, ha⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Abelianization.of g₀ ^ k = Abelianization.of l :=
    Subgroup.mem_zpowers_iff.1 (hgen.symm ▸ Subgroup.mem_top _)
  have h1 := congrArg (Abelianization.lift ψ) hk
  rw [map_zpow, Abelianization.lift_apply_of, Abelianization.lift_apply_of, hl,
    ← inv_inv (ψ g₀), ← map_inv, hψ, ← zpow_neg, ← zpow_mul] at h1
  obtain ⟨j, hj⟩ := (modEq_of_zpow_exp_eq hp (h1.trans (zpow_one _).symm)).dvd
  exact ⟨j, -k, by linarith⟩

end FurtherTheorems.BergeKnots
