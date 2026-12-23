/-
The integral of a four-form over the product of the unit path with a chain of dimension three.
-/
import Canon.Lemmas.Analysis.PrismFubini
import Canon.Lemmas.Geometry.Manifold.ChainCross
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush

/-!
# Integrals over cylinders

The integral of a form of degree four over the product of the unit path with a chain of dimension
three is the integral over the chain of the form of degree three that is obtained by integrating
along the unit interval.

## Main results

* `Manifold.chainIntegral_crossOne_unitPath`: Fubini's theorem for `[0, 1] × c`.
-/

open MeasureTheory Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

open SmoothSimplex

/-- The point of the product under a point of the simplex number `j` of the prism over `τ`. -/
theorem affine_prismPair (τ : SmoothSimplex J N 3) (j : Fin 4) {x : Fin 4 → ℝ}
    (hx : x ∈ affineSimplex 4) :
    ((unitPath.comap (edgeMap j)).prod (τ.comap j.predAbove)).affine (𝓘(ℝ, ℝ).prod J) x =
      (AffineSimplex.prismMap j x 0, τ.affine J (Fin.tail (AffineSimplex.prismMap j x))) := by
  have hcell : (Fin.cons (AffineSimplex.prismMap j x 0)
      (Fin.tail (AffineSimplex.prismMap j x)) : Fin 4 → ℝ) ∈ AffineSimplex.prismCell j := by
    rw [Fin.cons_self_tail]
    exact ⟨x, hx, rfl⟩
  have ha : Fin.tail (AffineSimplex.prismMap j x) ∈ affineSimplex 3 :=
    ((AffineSimplex.mem_prismCell_iff j _ _).1 hcell).1
  rw [SmoothSimplex.affine_of_mem _ hx, τ.affine_of_mem ha]
  refine Prod.ext ?_ (congrArg τ.1 (Subtype.ext (funext fun l => ?_)))
  · show FunOnFinite.linearMap ℝ ℝ (edgeMap j) (Fin.cons (1 - ∑ i, x i) x) 1 = _
    rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
    obtain rfl | rfl | rfl | rfl :=
      (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) j
    all_goals
      simp [Fin.sum_univ_succ, edgeMap, AffineSimplex.prismMap_zero, AffineSimplex.prismMap_one,
        AffineSimplex.prismMap_two, AffineSimplex.prismMap_three]
    all_goals ring
  · show FunOnFinite.linearMap ℝ ℝ j.predAbove (Fin.cons (1 - ∑ i, x i) x) l =
      (Fin.cons (1 - ∑ i, Fin.tail (AffineSimplex.prismMap j x) i)
        (Fin.tail (AffineSimplex.prismMap j x)) : Fin 4 → ℝ) l
    rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
    obtain rfl | rfl | rfl | rfl :=
      (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) j
    all_goals fin_cases l
    all_goals
      simp +decide [Fin.sum_univ_succ, Fin.tail, Fin.predAbove, AffineSimplex.prismMap_zero,
        AffineSimplex.prismMap_one, AffineSimplex.prismMap_two, AffineSimplex.prismMap_three]
    all_goals ring

/-- An alternating form of degree four on `ℝ⁴` evaluated on the images of the coordinate vectors
under a linear map is its value on the coordinate vectors times the determinant. -/
theorem form_apply_linearMap_single (ξ : (Fin 4 → ℝ) [⋀^Fin 4]→L[ℝ] ℝ)
    (L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) :
    ξ (fun i => L (Pi.single i 1)) = LinearMap.det L * ξ fun i => Pi.single i 1 := by
  have hb : ⇑(Pi.basisFun ℝ (Fin 4)) = fun i => Pi.single i (1 : ℝ) :=
    funext fun i => Pi.basisFun_apply ℝ (Fin 4) i
  have h := congrArg
    (fun f : (Fin 4 → ℝ) [⋀^Fin 4]→ₗ[ℝ] ℝ => f fun i => L (Pi.basisFun ℝ (Fin 4) i))
    (AlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ (Fin 4)) ξ.toAlternatingMap)
  simp only [AlternatingMap.smul_apply, smul_eq_mul] at h
  have hd : (Pi.basisFun ℝ (Fin 4)).det (fun i => L (Pi.basisFun ℝ (Fin 4) i)) =
      LinearMap.det L := by
    rw [show (fun i => L (Pi.basisFun ℝ (Fin 4) i)) = L ∘ Pi.basisFun ℝ (Fin 4) from rfl,
      Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  rw [hd, mul_comm] at h
  simp only [hb] at h
  exact h

variable [IsManifold J ∞ N] {Ω : (p : ℝ × N) → TangentSpace (𝓘(ℝ, ℝ).prod J) p [⋀^Fin 4]→L[ℝ] ℝ}
  {β : (x : N) → TangentSpace J x [⋀^Fin 3]→L[ℝ] ℝ}

/-- **Fubini's theorem** on the product of the unit path with a simplex of dimension three. -/
theorem sum_integral_prismPair (hΩ : IsSmoothForm (𝓘(ℝ, ℝ).prod J) Ω)
    (hβ : ∀ (x : N) (v : Fin 3 → E), (show E [⋀^Fin 3]→L[ℝ] ℝ from β x) v =
      ∫ t in (0 : ℝ)..1, (show (ℝ × E) [⋀^Fin 4]→L[ℝ] ℝ from Ω (t, x))
        (Matrix.vecCons ((1, 0) : ℝ × E) fun i => (0, v i)))
    (τ : SmoothSimplex J N 3) :
    ∑ j : Fin 4, (-1 : ℝ) ^ (j : ℕ) *
        ((unitPath.comap (edgeMap j)).prod (τ.comap j.predAbove)).integral (𝓘(ℝ, ℝ).prod J) Ω =
      τ.integral J β := by
  obtain ⟨V, g, hV, hsub, hg, hτ⟩ := τ.exists_contMDiffOn_affine
  let π₀ : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let π₁ : (Fin 4 → ℝ) →L[ℝ] Fin 3 → ℝ :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
  let V' : Set (Fin 4 → ℝ) := π₁ ⁻¹' V
  have hV' : IsOpen V' := hV.preimage π₁.continuous
  let f : (Fin 4 → ℝ) → ℝ × N := fun y => (π₀ y, g (π₁ y))
  have hf : ContMDiffOn 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod J) ∞ f V' :=
    π₀.contMDiff.contMDiffOn.prodMk (hg.comp π₁.contMDiff.contMDiffOn fun _ h => h)
  let G : (Fin 4 → ℝ) → ℝ := fun y => (show (Fin 4 → ℝ) [⋀^Fin 4]→L[ℝ] ℝ from
    pullback 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod J) f Ω y) fun i => Pi.single i 1
  have hG : ContinuousOn G V' :=
    (ContinuousAlternatingMap.apply ℝ (Fin 4 → ℝ) ℝ
      fun i => Pi.single i (1 : ℝ)).continuous.comp_continuousOn (continuousOn_pullback hΩ hV' hf)
  have hcellV : ∀ j, AffineSimplex.prismCell j ⊆ V' := fun j y hy => by
    have hy' : (Fin.cons (y 0) (Fin.tail y) : Fin 4 → ℝ) ∈ AffineSimplex.prismCell j := by
      rwa [Fin.cons_self_tail]
    exact hsub ((AffineSimplex.mem_prismCell_iff j _ _).1 hy').1
  have hj : ∀ j : Fin 4,
      (-1 : ℝ) ^ (j : ℕ) *
        ((unitPath.comap (edgeMap j)).prod (τ.comap j.predAbove)).integral (𝓘(ℝ, ℝ).prod J) Ω =
      ∫ x in affineSimplex 4, G (AffineSimplex.prismMap j x) := by
    intro j
    have hsub' : affineSimplex 4 ⊆ AffineSimplex.prismMap j ⁻¹' V' :=
      fun x hx => hcellV j ⟨x, hx, rfl⟩
    have hσ : ∀ x ∈ affineSimplex 4,
        ((unitPath.comap (edgeMap j)).prod (τ.comap j.predAbove)).affine (𝓘(ℝ, ℝ).prod J) x =
          (f ∘ AffineSimplex.prismMap j) x := fun x hx => by
      rw [affine_prismPair τ j hx]
      have hy : (Fin.cons (AffineSimplex.prismMap j x 0)
          (Fin.tail (AffineSimplex.prismMap j x)) : Fin 4 → ℝ) ∈ AffineSimplex.prismCell j := by
        rw [Fin.cons_self_tail]
        exact ⟨x, hx, rfl⟩
      exact Prod.ext rfl (hτ _ ((AffineSimplex.mem_prismCell_iff j _ _).1 hy).1)
    unfold SmoothSimplex.integral
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (AffineSimplex.isClosed 4).measurableSet fun x hx => ?_
    have hm : mfderiv 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod J) (f ∘ AffineSimplex.prismMap j) x =
        (mfderiv 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod J) f (AffineSimplex.prismMap j x)).comp
          (AffineSimplex.prismMap j) := by
      have h1 := mfderiv_comp x
        (((hf _ (hsub' hx)).contMDiffAt (hV'.mem_nhds (hsub' hx))).mdifferentiableAt (by simp))
        ((AffineSimplex.prismMap j).contMDiff.contMDiffAt.mdifferentiableAt (n := ∞) (by simp))
      rw [(AffineSimplex.prismMap j).hasMFDerivAt.mfderiv] at h1
      exact h1
    have h2 := ((unitPath.comap (edgeMap j)).prod (τ.comap j.predAbove)).integrand_eq Ω
      (hV'.preimage (AffineSimplex.prismMap j).continuous) hsub'
      (hf.comp (AffineSimplex.prismMap j).contMDiff.contMDiffOn fun _ h => h) hσ hx
    show (-1 : ℝ) ^ (j : ℕ) * _ = G (AffineSimplex.prismMap j x)
    rw [h2]
    have h3 : (show (Fin 4 → ℝ) [⋀^Fin 4]→L[ℝ] ℝ from
        pullback 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod J) (f ∘ AffineSimplex.prismMap j) Ω x)
          (fun i => Pi.single i (1 : ℝ)) =
        (show (Fin 4 → ℝ) [⋀^Fin 4]→L[ℝ] ℝ from
          pullback 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod J) f Ω (AffineSimplex.prismMap j x))
          (fun i => (AffineSimplex.prismMap j : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) (Pi.single i 1)) := by
      show (show (ℝ × E) [⋀^Fin 4]→L[ℝ] ℝ from Ω ((f ∘ AffineSimplex.prismMap j) x))
          (fun i => mfderiv 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod J) (f ∘ AffineSimplex.prismMap j) x
            (Pi.single i (1 : ℝ))) = _
      rw [hm]
      rfl
    show (-1 : ℝ) ^ (j : ℕ) * (show (Fin 4 → ℝ) [⋀^Fin 4]→L[ℝ] ℝ from
        pullback 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod J) (f ∘ AffineSimplex.prismMap j) Ω x)
          (fun i => Pi.single i (1 : ℝ)) = _
    rw [h3, form_apply_linearMap_single, AffineSimplex.det_prismMap, ← mul_assoc, ← pow_add,
      Even.neg_one_pow ⟨(j : ℕ), rfl⟩, one_mul]
  rw [Finset.sum_congr rfl fun j _ => hj j]
  refine (AffineSimplex.sum_setIntegral_prismMap hcellV hG).trans ?_
  refine setIntegral_congr_fun (AffineSimplex.isClosed 3).measurableSet fun a ha => ?_
  show _ = β (τ.affine J a) _
  rw [τ.integrand_eq β hV hsub hg hτ ha]
  refine Eq.trans ?_ (hβ (g a) fun i => mfderiv 𝓘(ℝ, Fin 3 → ℝ) J g a (Pi.single i 1)).symm
  refine intervalIntegral.integral_congr fun t _ => ?_
  have ht : π₁ (Fin.cons t a) = a := funext fun i => by simp [π₁]
  have hm : HasMFDerivAt 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod J) f (Fin.cons t a)
      (π₀.prod ((mfderiv 𝓘(ℝ, Fin 3 → ℝ) J g a).comp π₁)) := by
    refine π₀.hasMFDerivAt.prodMk ?_
    have hga : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) J g a :=
      ((hg a (hsub ha)).contMDiffAt (hV.mem_nhds (hsub ha))).mdifferentiableAt (by simp)
    exact (ht ▸ hga.hasMFDerivAt : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) J g (π₁ (Fin.cons t a))
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) J g a)).comp _ π₁.hasMFDerivAt
  show (show (ℝ × E) [⋀^Fin 4]→L[ℝ] ℝ from Ω (f (Fin.cons t a)))
    (fun i => mfderiv 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod J) f (Fin.cons t a) (Pi.single i (1 : ℝ))) = _
  rw [hm.mfderiv]
  have hfa : f (Fin.cons t a) = (t, g a) := Prod.ext rfl (congrArg g ht)
  refine (form_apply_congr_point Ω hfa _).trans (congrArg _ (funext fun i => ?_))
  induction i using Fin.cases with
  | zero =>
    refine Prod.ext ?_ ?_
    · show (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) 0 = 1
      simp
    · show mfderiv 𝓘(ℝ, Fin 3 → ℝ) J g a (π₁ (Pi.single 0 1)) = 0
      rw [show π₁ (Pi.single (0 : Fin 4) 1) = 0 from funext fun l => by
        simp [π₁, Fin.succ_ne_zero]]
      exact map_zero _
  | succ i =>
    refine Prod.ext ?_ ?_
    · show (Pi.single i.succ (1 : ℝ) : Fin 4 → ℝ) 0 = 0
      simp [(Fin.succ_ne_zero i).symm]
    · show mfderiv 𝓘(ℝ, Fin 3 → ℝ) J g a (π₁ (Pi.single i.succ 1)) =
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) J g a (Pi.single i 1)
      rw [show π₁ (Pi.single i.succ 1) = Pi.single i 1 from funext fun l => by
        simp [π₁, Pi.single_apply, Fin.succ_inj]]

/-- **Fubini's theorem** for cylinders: the integral of a smooth four-form over `[0, 1] × c` is
the integral over `c` of the form integrated along the interval. -/
theorem chainIntegral_crossOne_unitPath (hΩ : IsSmoothForm (𝓘(ℝ, ℝ).prod J) Ω)
    (hβ : ∀ (x : N) (v : Fin 3 → E), (show E [⋀^Fin 3]→L[ℝ] ℝ from β x) v =
      ∫ t in (0 : ℝ)..1, (show (ℝ × E) [⋀^Fin 4]→L[ℝ] ℝ from Ω (t, x))
        (Matrix.vecCons ((1, 0) : ℝ × E) fun i => (0, v i)))
    (c : SmoothSimplex J N 3 →₀ ℤ) :
    chainIntegral (𝓘(ℝ, ℝ).prod J) Ω (crossOne 3 (Finsupp.single unitPath 1) c) =
      chainIntegral J β c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single τ n =>
    rw [crossOne_single, one_mul, map_smul, map_sum, chainIntegral_single, zsmul_eq_mul]
    congr 1
    refine Eq.trans ?_ (sum_integral_prismPair hΩ hβ τ)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, chainIntegral_single, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      one_mul]

end Manifold
