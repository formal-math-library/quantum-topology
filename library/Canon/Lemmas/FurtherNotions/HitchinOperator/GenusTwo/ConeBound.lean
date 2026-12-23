/-
A bound for the density of homogeneous coordinates near the reducible classes of genus two.
-/
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.AbelianForm
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.FamilyCoordinates

/-!
# The density of homogeneous coordinates near the reducible classes

The volume of the moduli space for `(2, 2, 0)` by its homogeneous coordinates is at most a multiple
of the Liouville volume near a reducible class that is not central: the first is smooth in the
representation, the second has a positive density.

## Main result

* `FurtherNotions.HitchinOperator.exists_forall_le_of_exp_mul_sqrt_le`
-/

open FurtherTheory.Faithful FlatConnection Matrix FurtherNotions.HitchinFormula QuantumRep.SUn
open Metric Disproofs Topology
open scoped Manifold MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinOperator

/-- Complex multiples of a vector can be left out in an alternating form that contains the vector
and its product with `√-1`. -/
theorem map_sumElim_add_smul {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι]
    (β : V [⋀^Fin 2 ⊕ ι]→ₗ[ℝ] ℝ) (z : V) (u : ι → V) (b : ι → ℂ) :
    β (Sum.elim ![z, Complex.I • z] fun i => u i + b i • z) =
      β (Sum.elim ![z, Complex.I • z] u) := by
  classical
  suffices ∀ s : Finset ι, β (Sum.elim ![z, Complex.I • z]
      (s.piecewise (fun i => u i + b i • z) u)) = β (Sum.elim ![z, Complex.I • z] u) by
    simpa using this Finset.univ
  refine fun s => s.induction_on (by simp) fun i s hi hs => Eq.trans ?_ hs
  set w := Sum.elim ![z, Complex.I • z] (s.piecewise (fun i => u i + b i • z) u)
  have h1 : Sum.elim ![z, Complex.I • z] ((insert i s).piecewise (fun i => u i + b i • z) u) =
      Function.update w (.inr i)
        (w (.inr i) + ((b i).re • w (.inl 0) + (b i).im • w (.inl 1))) := by
    have h2 : b i • z = (b i).re • z + (b i).im • Complex.I • z := by
      conv_lhs => rw [← Complex.re_add_im (b i), add_smul, mul_smul, Complex.coe_smul,
        Complex.coe_smul]
    refine (Function.update_eq_iff.2 ⟨?_, ?_⟩).symm
    · simp [w, hi, h2]
    · rintro (j | j) hj
      · rfl
      · have hji : j ≠ i := fun h => hj (h ▸ rfl)
        simp [w, Finset.piecewise, hji]
  rw [h1, β.map_update_add, Function.update_eq_self, β.map_update_add, β.map_update_smul,
    β.map_update_smul, β.map_update_self _ (by simp), β.map_update_self _ (by simp)]
  simp

variable {c s ε : Fin 2 × Fin 2 → ℝ} {hε : ∀ x, ε x * ε x = 1} {x₀ : Fin 2 × Fin 2} {r : ℝ}
  {G : Tip.AbelianCoord → Tip.Rep} (hr : 0 < r)
  (hG : ∀ y ∈ ball (0 : Tip.AbelianCoord) r, Tip.IsRegularCoord c s y ∧
    Tip.IsSlit (Tip.abelianFamily c s y) ∧
      Tip.quad (G y) = Tip.shift hε x₀ (Tip.toRep (Tip.abelianFamily c s y)))
include hr hG

/-- The irreducible classes of the family, as a map to the irreducible locus. -/
theorem exists_irreducible_eq : ∃ f : Tip.AbelianCoord → irreducibleModuli 2 2 0,
    ∀ y ∈ ball (0 : Tip.AbelianCoord) r, y.2 ≠ 0 → (f y).1 = Quotient.mk'' (G y) := by
  classical
  have h1 : Quotient.mk'' (G (0, fun _ => r / 2)) ∈ irreducibleModuli 2 2 0 := by
    refine (mk_abelianRep_mem_iff hG ?_).2 fun h => (half_pos hr).ne' (congrFun h 0)
    rw [mem_ball_zero_iff, Prod.norm_mk, norm_zero, max_lt_iff, pi_norm_lt_iff hr]
    exact ⟨hr, fun _ => by rw [Real.norm_of_nonneg (by positivity)]; exact half_lt_self hr⟩
  exact ⟨fun y => if h : Quotient.mk'' (G y) ∈ irreducibleModuli 2 2 0 then ⟨_, h⟩ else ⟨_, h1⟩,
    fun y hy h0 => by simp only [dif_pos ((mk_abelianRep_mem_iff hG hy).2 h0)]⟩

/-- **The density is bounded above near the reducible classes** that are not central. -/
theorem exists_forall_le_of_exp_mul_sqrt_le (hcs : ∀ x, c x ^ 2 + s x ^ 2 = 1)
    (hs : 0 < s (0, 0)) {Q : QuantumModuli 2 2 0} {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
    {hh : IsTeichmullerPoint h} {W : Q.Total → Fin 4 → ℂ} (hW : Continuous W)
    (hWs : ∀ i, (fun p : IrrTotal Q => W p.1 i) ∈ Q.verlindeFibre 1 h hh) (hW0 : ∀ p, W p ≠ 0)
    (b : Module.Basis (Fin 2 ⊕ Fin (moduliDim 2 2)) ℝ (Fin 4 → ℂ))
    {φ : irreducibleModuli 2 2 0 → ℝ} {A : ℝ}
    (hφ : ∀ (p : IrrTotal Q)
      (v : Fin (moduliDim 2 2) → EuclideanSpace ℝ (Fin (moduliDim 2 2 + 1))),
      Real.exp (φ (Q.projIrr p)) * √(Matrix.of fun i j =>
        Q.curvatureForm (Q.projIrr p) (Q.dproj p (v i)) (Q.dproj p (v j))).det =
      A * |b.det (Sum.elim ![W p.1, Complex.I • W p.1] fun j =>
        rawDeriv (𝓡 (moduliDim 2 2 + 1)) 𝓘(ℝ, Fin 4 → ℂ) (fun p : IrrTotal Q => W p.1) p (v j))|) :
    ∃ K, ∀ᶠ y in 𝓝 (0 : Tip.AbelianCoord),
      ∀ m : irreducibleModuli 2 2 0, m.1 = Quotient.mk'' (G y) → φ m ≤ K := by
  let := Q.charted
  have := Q.isManifold
  let e : Module.Basis (Fin (moduliDim 2 2)) ℝ Tip.AbelianCoord :=
    Module.finBasisOfFinrankEq ℝ _ (by simp [Tip.AbelianCoord, moduliDim])
  obtain ⟨f, hf⟩ := exists_irreducible_eq hr hG
  obtain ⟨δ, hδ, hd⟩ := exists_le_gramDet hG hr hcs hs Q Real.two_pi_pos.ne' e hf
  obtain ⟨Z, hZ, hZ0, hWZ⟩ := exists_contDiffAt_coordinates hW hWs hW0
    (Tip.contDiffAt_quad_abelianRep hG (mem_ball_self hr))
  obtain ⟨R, hR⟩ := (isCompact_range hW).isBounded.exists_norm_le
  -- the derivatives of the coordinates are bounded
  obtain ⟨T, hT⟩ : ∃ T, ∀ᶠ y in 𝓝 (0 : Tip.AbelianCoord), ∀ i,
      ‖fderiv ℝ Z y (e i)‖ / ‖Z y‖ ≤ T := by
    have h1 : ContinuousAt (fun y => ∑ i, ‖fderiv ℝ Z y (e i)‖ / ‖Z y‖) 0 :=
      tendsto_finsetSum _ fun i _ => (((hZ.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
        continuousAt_const).norm).div hZ.continuousAt.norm (norm_ne_zero_iff.2 hZ0)
    exact ⟨_, (h1.eventually_lt continuousAt_const (lt_add_one _)).mono fun y hy i =>
      (Finset.single_le_sum (f := fun i => ‖fderiv ℝ Z y (e i)‖ / ‖Z y‖)
        (fun i _ => by positivity) (Finset.mem_univ i)).trans hy.le⟩
  have hb : Continuous fun u : Fin 2 ⊕ Fin (moduliDim 2 2) → Fin 4 → ℂ => A * |b.det u| := by
    simp only [b.det_apply]
    exact continuous_const.mul (Continuous.matrix_det (continuous_matrix fun i j =>
      (b.coord i).continuous_of_finiteDimensional.comp (continuous_apply j))).abs
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Fin 2 ⊕ Fin (moduliDim 2 2) → Fin 4 → ℂ)
    (max R (R * T))).exists_bound_of_continuousOn hb.continuousOn
  refine ⟨Real.log (K / √δ), ?_⟩
  filter_upwards [hd, hT, hWZ.eventually_nhds, ball_mem_nhds 0 hr,
    hZ.continuousAt.eventually_ne hZ0, (hZ.of_le (m := 1) (by simp)).eventually (by simp)]
    with y hd hT hWZ hyr hy0 hZ m hm
  have hy : y.2 ≠ 0 := (mk_abelianRep_mem_iff hG hyr).1 (hm ▸ m.2)
  obtain rfl : f y = m := Subtype.ext ((hf y hyr hy).trans hm.symm)
  obtain ⟨hfd, hδy⟩ := hd hy
  obtain ⟨p, hp⟩ := Q.isQuotientMap_proj.surjective (f y).1
  lift p to IrrTotal Q using (hp ▸ (f y).2 : Q.proj p ∈ irreducibleModuli 2 2 0)
  replace hp : Q.projIrr p = f y := Subtype.ext hp
  have hWZ' : ∀ᶠ y' in 𝓝 y, ∀ p : IrrTotal Q, Q.projIrr p = f y' → ∃ a : ℂ, W p.1 = a • Z y' := by
    filter_upwards [hWZ, isOpen_ball.mem_nhds hyr, continuousAt_snd.eventually_ne hy] with
      y' h1 h2 h3 p hp
    exact h1 p.1 ((congrArg Subtype.val hp).trans (hf y' h2 h3))
  obtain ⟨a, ha, hav⟩ := exists_rawDeriv_eq (W := fun p : IrrTotal Q => W p.1) hWs hfd
    (hZ.differentiableAt (by simp)) hy0 hWZ' hp
  choose v hv using fun i => Q.surjective_mfderiv_proj p
    (mfderiv 𝓘(ℝ, Tip.AbelianCoord) (𝓡 (moduliDim 2 2)) f y (e i))
  choose l hl using fun i => hav (v i) (e i) (hv i)
  have h1 := hφ p v
  rw [hp] at h1
  have h2 : (Matrix.of fun i j => Q.curvatureForm (f y) (Q.dproj p (v i)) (Q.dproj p (v j))).det =
      gramDet (fun m => (2 * Real.pi) • Q.symplecticForm m) e f y :=
    congrArg det <| funext fun i => funext fun j =>
      congrArg₂ (fun u w => (2 * Real.pi) • Q.symplecticForm (f y) u w) (hv i) (hv j)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hW0 p.1 (ha.trans (zero_smul ℂ _))
  have haR : ‖W p.1‖ ≤ R := hR _ ⟨p.1, rfl⟩
  have haT : ∀ i, ‖a • fderiv ℝ Z y (e i)‖ ≤ R * T := fun i => by
    have h3 : ‖a • fderiv ℝ Z y (e i)‖ = ‖W p.1‖ * (‖fderiv ℝ Z y (e i)‖ / ‖Z y‖) := by
      rw [ha, norm_smul, norm_smul]
      field_simp [norm_ne_zero_iff.2 hy0]
    rw [h3]
    exact mul_le_mul haR (hT i) (by positivity) ((norm_nonneg _).trans haR)
  have h3 : A * |b.det (Sum.elim ![W p.1, Complex.I • W p.1] fun j =>
      rawDeriv (𝓡 (moduliDim 2 2 + 1)) 𝓘(ℝ, Fin 4 → ℂ)
        (fun p : IrrTotal Q => W p.1) p (v j))| ≤ K := by
    have h4 : (fun j => rawDeriv (𝓡 (moduliDim 2 2 + 1)) 𝓘(ℝ, Fin 4 → ℂ)
        (fun p : IrrTotal Q => W p.1) p (v j)) =
          fun i => a • fderiv ℝ Z y (e i) + (l i * a⁻¹) • W p.1 := funext fun i => by
      rw [hl, ha, smul_smul, inv_mul_cancel_right₀ ha0]
    rw [h4, map_sumElim_add_smul]
    refine (le_abs_self _).trans (hK _ (mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonempty _).2 ?_)))
    rintro (i | i)
    · fin_cases i
      · exact le_max_of_le_left haR
      · exact le_max_of_le_left ((norm_smul _ _).trans_le (by simpa using haR))
    · exact le_max_of_le_right (haT i)
  rw [h2] at h1
  have h4 : Real.exp (φ (f y)) * √δ ≤ K :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδy) (Real.exp_pos _).le).trans
      (h1.trans_le h3)
  have h5 : Real.exp (φ (f y)) ≤ K / √δ := (le_div_iff₀ (Real.sqrt_pos.2 hδ)).2 h4
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h5)).2 h5

end FurtherNotions.HitchinOperator
