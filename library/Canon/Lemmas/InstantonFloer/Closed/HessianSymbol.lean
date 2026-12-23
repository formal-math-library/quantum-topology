/-
The extended Hessian of a connection is a system of Dirac type in the frame.
-/
import Canon.InstantonFloer.Closed.Trajectory
import Canon.Lemmas.InstantonFloer.ClosedConnection
import Canon.Lemmas.InstantonFloer.ClosedConnection.Core
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.Manifold.FrameDiracType.Garding

/-!
# The symbol of the extended Hessian

A pair `(γ, b)` is seen as a function with values in `ℍ⁴`.  The part of order one of the extended
Hessian is then `∑ i, σ i ∘ e i` for three skew operators `σ i` which satisfy the relations of
Clifford, and the rest is bounded.

* `InstantonFloer.Closed.hessianSymbol`: the operators `σ i`.
* `InstantonFloer.Closed.exists_norm_pairVec_extendedHessian_le`: the extended Hessian bounds the
  part of order one.
* `InstantonFloer.Closed.isSmoothPair_extendedHessian`: it preserves smooth pairs.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set

noncomputable section

namespace InstantonFloer.Closed

/-- The operators of the part of order one of the extended Hessian on `(γ, b 0, b 1, b 2)`. -/
def hessianSymbol (i : Fin 3) :
    PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) →L[ℝ] PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 <| (![![-p 1, p 0, -p 3, p 2], ![-p 2, p 3, p 0, -p 1],
        ![-p 3, -p 2, p 1, p 0]] : Fin 3 → Fin 4 → ℍ[ℝ]) i
      map_add' := fun p q => by
        ext k : 1
        fin_cases i <;> fin_cases k <;> simp [add_comm]
      map_smul' := fun c p => by
        ext k : 1
        fin_cases i <;> fin_cases k <;> simp }

/-- The operators are skew. -/
theorem inner_hessianSymbol (i : Fin 3) (p q : PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])) :
    ⟪hessianSymbol i p, q⟫ = -⟪p, hessianSymbol i q⟫ := by
  fin_cases i <;>
    · simp [hessianSymbol, PiLp.inner_apply, Fin.sum_univ_four]
      ring

/-- The operators satisfy the relations of Clifford. -/
theorem hessianSymbol_clifford (i j : Fin 3) (p : PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])) :
    hessianSymbol i (hessianSymbol j p) + hessianSymbol j (hessianSymbol i p) =
      (if i = j then (-2 : ℝ) else 0) • p := by
  ext k : 1
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [hessianSymbol] <;> module

variable {M : Type*}

/-- A pair at a point, as a vector of `ℍ⁴`. -/
def pairVec (u : Pair M) (x : M) : PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) :=
  WithLp.toLp 2 ![u.1 x, u.2 0 x, u.2 1 x, u.2 2 x]

/-- The inner product of vectors is the inner product of pairs. -/
theorem inner_pairVec (u v : Pair M) (x : M) :
    ⟪pairVec u x, pairVec v x⟫ = ⟪u.1 x, v.1 x⟫ + ∑ a, ⟪u.2 a x, v.2 a x⟫ := by
  simp [pairVec, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_three]
  ring

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The vector of a smooth pair is smooth. -/
theorem contMDiff_pairVec {u : Pair M} (h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u.1)
    (h2 : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (u.2 a)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])) ∞ (pairVec u) := by
  refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm :
    (Fin 4 → ℍ[ℝ]) →L[ℝ] PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])).contMDiff.comp ?_
  refine contMDiff_pi_space.2 fun k => ?_
  fin_cases k
  · exact h1
  · exact h2 0
  · exact h2 1
  · exact h2 2

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The derivative along a field of the vector of a pair, component by component. -/
theorem frameDeriv_pairVec {u : Pair M} (h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u.1)
    (h2 : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (u.2 a)) (i : Fin 3) (x : M) :
    Manifold.frameDeriv e.toFun i (pairVec u) x =
      WithLp.toLp 2 ![e.deriv i u.1 x, e.deriv i (u.2 0) x, e.deriv i (u.2 1) x,
        e.deriv i (u.2 2) x] := by
  ext k : 1
  have h := Manifold.frameDeriv_clm_apply e.toFun i
    (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) k)
    ((contMDiff_pairVec h1 h2).mdifferentiableAt (x := x) (by simp))
  refine h.symm.trans ?_
  fin_cases k <;> simp [pairVec] <;> rfl

/-- **The extended Hessian bounds its part of order one**, up to a multiple of the pair. -/
theorem exists_norm_pairVec_extendedHessian_le [CompactSpace M] {A : Form M}
    (hA : IsConnection A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Pair M, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u.1 →
      (∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (u.2 a)) → ∀ x,
      ‖∑ i, hessianSymbol i (Manifold.frameDeriv e.toFun i (pairVec u) x)‖ ≤
        ‖pairVec (extendedHessian e A u) x‖ + C * ‖pairVec u x‖ := by
  set g : M → ℝ := fun x => (∑ a, ‖A a x‖) +
    ∑ i, ∑ j, ∑ k, |Manifold.structureFunction e.isFrame i j k x| with hg
  have hgc : Continuous g := (continuous_finsetSum _ fun a _ => (hA a).1.continuous.norm).add
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ =>
        (Manifold.contMDiff_structureFunction e.isFrame i j k).continuous.abs)
  obtain ⟨K, hK⟩ := (isCompact_range hgc).bddAbove
  refine ⟨100 * max K 0, by positivity, fun u h1 h2 x => ?_⟩
  set K' : ℝ := max K 0 with hK'
  have hgK : g x ≤ K' := (hK ⟨x, rfl⟩).trans (le_max_left _ _)
  set N : ℝ := ‖pairVec u x‖ with hN
  have hu : ∀ k, ‖pairVec u x k‖ ≤ N := fun k => PiLp.norm_apply_le (pairVec u x) k
  have hu0 : ‖u.1 x‖ ≤ N := by simpa [pairVec] using hu 0
  have hub : ∀ a, ‖u.2 a x‖ ≤ N := fun a => by
    fin_cases a
    · simpa [pairVec] using hu 1
    · simpa [pairVec] using hu 2
    · simpa [pairVec] using hu 3
  have hN0 : 0 ≤ N := norm_nonneg _
  have hAa : ∀ a, ‖A a x‖ ≤ K' := fun a => by
    refine le_trans (le_trans ?_ (le_add_of_nonneg_right (by positivity))) hgK
    exact Finset.single_le_sum (f := fun a => ‖A a x‖) (fun a _ => norm_nonneg _) (Finset.mem_univ a)
  have hc : ∀ i j k, |Manifold.structureFunction e.isFrame i j k x| ≤ K' := fun i j k => by
    refine le_trans (le_trans ?_ (le_add_of_nonneg_left (by positivity))) hgK
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_univ i))
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun k => |Manifold.structureFunction e.isFrame i j k x|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ k)
  have hlie : ∀ a (q : ℍ[ℝ]), ‖q‖ ≤ N → ‖⁅A a x, q⁆‖ ≤ 2 * K' * N := fun a q hq => by
    rw [Ring.lie_def]
    refine (norm_sub_le _ _).trans ?_
    have h := norm_mul_le (A a x) q
    have h' := norm_mul_le q (A a x)
    nlinarith [mul_le_mul (hAa a) hq (norm_nonneg _) (le_max_right K 0), norm_nonneg q,
      norm_nonneg (A a x)]
  have hcs : ∀ i j k a, ‖Manifold.structureFunction e.isFrame i j k x • u.2 a x‖ ≤ K' * N :=
    fun i j k a => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hc i j k) (hub a) (norm_nonneg _) (le_max_right K 0)
  have hdiv : ∀ a, ‖Manifold.frameDivergence e.isFrame a x • u.2 a x‖ ≤ 3 * K' * N := fun a => by
    rw [Manifold.frameDivergence, Fin.sum_univ_three, add_smul, add_smul]
    refine (norm_add₃_le).trans ?_
    linarith [hcs 0 a 0 a, hcs 1 a 1 a, hcs 2 a 2 a]
  have hKN : 0 ≤ K' * N := mul_nonneg (le_max_right K 0) hN0
  set T := ∑ i, hessianSymbol i (Manifold.frameDeriv e.toFun i (pairVec u) x) with hT
  set L := pairVec (extendedHessian e A u) x with hL
  have hka : ∀ a : Fin 3, ‖(T - L) a.succ‖ ≤ 25 * K' * N := fun a => by
    have he : (T - L) a.succ = -(⁅A a x, u.1 x⁆ +
        -(∑ k, Manifold.structureFunction e.isFrame (a + 1) (a + 2) k x • u.2 k x) +
        (⁅A (a + 1) x, u.2 (a + 2) x⁆ + -⁅A (a + 2) x, u.2 (a + 1) x⁆)) := by
      simp only [hT, hL, frameDeriv_pairVec e h1 h2, Fin.sum_univ_three]
      fin_cases a <;>
        · simp [hessianSymbol, pairVec, extendedHessian, covDeriv, starCovCurl,
            Fin.sum_univ_three]
          abel
    rw [he, norm_neg]
    refine (norm_add₃_le).trans ?_
    have h3 : ‖∑ k, Manifold.structureFunction e.isFrame (a + 1) (a + 2) k x • u.2 k x‖ ≤
        3 * (K' * N) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hcs _ _ _ k).trans_eq ?_)
      simp
    rw [norm_neg]
    linarith [hlie a _ hu0, norm_add_le_of_le (hlie (a + 1) _ (hub (a + 2)))
      ((norm_neg ⁅A (a + 2) x, u.2 (a + 1) x⁆).trans_le (hlie (a + 2) _ (hub (a + 1))))]
  have hk : ∀ k, ‖(T - L) k‖ ≤ 25 * K' * N := by
    intro k
    refine Fin.cases ?_ hka k
    · simp only [hT, hL, frameDeriv_pairVec e h1 h2, Fin.sum_univ_three]
      simp only [hessianSymbol, pairVec, extendedHessian, covAdjoint, Fin.sum_univ_three]
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      simp
      refine le_trans (le_of_eq (congrArg norm (?_ : _ =
        (Manifold.frameDivergence e.isFrame 0 x • u.2 0 x + ⁅A 0 x, u.2 0 x⁆) +
        (Manifold.frameDivergence e.isFrame 1 x • u.2 1 x + ⁅A 1 x, u.2 1 x⁆) +
        (Manifold.frameDivergence e.isFrame 2 x • u.2 2 x + ⁅A 2 x, u.2 2 x⁆)))) ?_
      · abel
      · refine (norm_add₃_le).trans ?_
        linarith [norm_add_le_of_le (hdiv 0) (hlie 0 _ (hub 0)),
          norm_add_le_of_le (hdiv 1) (hlie 1 _ (hub 1)),
          norm_add_le_of_le (hdiv 2) (hlie 2 _ (hub 2))]
  calc ‖T‖ = ‖L + (T - L)‖ := by rw [add_sub_cancel]
    _ ≤ ‖L‖ + ‖T - L‖ := norm_add_le _ _
    _ ≤ ‖L‖ + 100 * K' * N := by
        refine add_le_add_right ?_ _
        have hsq : ‖T - L‖ ^ 2 ≤ (100 * K' * N) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hk 0) 2,
            pow_le_pow_left₀ (norm_nonneg _) (hk 1) 2, pow_le_pow_left₀ (norm_nonneg _) (hk 2) 2,
            pow_le_pow_left₀ (norm_nonneg _) (hk 3) 2]
        exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- The derivative along a field of an imaginary function is imaginary. -/
theorem re_deriv_eq_zero {f : M → ℍ[ℝ]} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f)
    (hre : ∀ x, (f x).re = 0) (a : Fin 3) (x : M) : (e.deriv a f x).re = 0 := by
  have h := e.deriv_star a (p := f) (hf.mdifferentiableAt (x := x) (by simp))
  have hs : (fun y => star (f y)) = fun y => (-1 : ℝ) • f y := by
    funext y
    ext <;> simp [hre y]
  have h2 : e.deriv a (fun y => (-1 : ℝ) • f y) x = (-1 : ℝ) • e.deriv a f x :=
    Manifold.frameDeriv_clm_apply e.toFun a ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ])
      (hf.mdifferentiableAt (by simp))
  rw [hs, h2] at h
  have h3 := congrArg (fun q : ℍ[ℝ] => q.re) h
  simp at h3
  linarith

/-- **The extended Hessian at a connection preserves smooth pairs.** -/
theorem isSmoothPair_extendedHessian {A : Form M} (hA : IsConnection A) {u : Pair M}
    (hu : IsSmoothPair u) : IsSmoothPair (extendedHessian e A u) := by
  obtain ⟨h1, h1r, h2⟩ := hu
  have hfr : ∀ a : Fin 3, ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x => (⟨x, e.toFun a x⟩ : TangentBundle (𝓡 3) M) := fun a =>
    contMDiffOn_univ.1 (e.isFrame.contMDiffOn a)
  have hd : ∀ (a : Fin 3) {F : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ F →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (e.deriv a F) := fun a _ hF =>
    Manifold.contMDiff_frameDeriv (hfr a) hF
  have hsc : ∀ i j k, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Manifold.structureFunction e.isFrame i j k) :=
    fun i j k => Manifold.contMDiff_structureFunction e.isFrame i j k
  have hdiv : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Manifold.frameDivergence e.isFrame i) :=
    fun i => contMDiff_finsetSum fun j _ => hsc j i j
  have hlie : ∀ {F G : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ F →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ G →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ⁅F x, G x⁆ := fun hF hG => by
    simp only [Ring.lie_def]
    exact (Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hF hG).sub
      (Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hG hF)
  have hlre : ∀ p q : ℍ[ℝ], p.re = 0 → q.re = 0 → (⁅p, q⁆ : ℍ[ℝ]).re = 0 := fun p q hp hq => by
    simp [Ring.lie_def, hp, hq]
    ring
  refine ⟨?_, fun x => ?_, fun a => ⟨?_, fun x => ?_⟩⟩
  · exact (contMDiff_finsetSum fun a _ => ((hd a (h2 a).1).add ((hdiv a).smul (h2 a).1)).add
      (hlie (hA a).1 (h2 a).1)).neg
  · simp [extendedHessian, covAdjoint, Fin.sum_univ_three,
      re_deriv_eq_zero e (h2 _).1 (h2 _).2, (h2 _).2, hlre _ _ ((hA _).2 x) ((h2 _).2 x)]
  · exact ((hd a h1).add (hlie (hA a).1 h1)).add
      (((((hd (a + 1) (h2 (a + 2)).1).sub (hd (a + 2) (h2 (a + 1)).1)).sub
        (contMDiff_finsetSum fun k _ => (hsc (a + 1) (a + 2) k).smul (h2 k).1)).add
          (hlie (hA (a + 1)).1 (h2 (a + 2)).1)).sub (hlie (hA (a + 2)).1 (h2 (a + 1)).1))
  · simp [extendedHessian, covDeriv, starCovCurl, Fin.sum_univ_three,
      re_deriv_eq_zero e h1 h1r, re_deriv_eq_zero e (h2 _).1 (h2 _).2, (h2 _).2,
      hlre _ _ ((hA _).2 x) (h1r x), hlre _ _ ((hA _).2 x) ((h2 _).2 x)]

end InstantonFloer.Closed

end
