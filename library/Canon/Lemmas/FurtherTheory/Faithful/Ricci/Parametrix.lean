/-
A parametrix of the operator `∂̄` on equivariant maps, for families of groups and representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.OrbitSum
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Stability
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.CutPole

/-!
# The parametrix

The sum of the translates of the cut-off pole is an equivariant map with a pole at one orbit.  It
depends smoothly on the group, the representation and the pole.

## Main definitions

* `FurtherTheory.Faithful.parametrix`: the sum of the translates of the cut-off pole.
* `FurtherTheory.Faithful.parametrixBar`: its derivative `∂̄`.

## Main results

* `FurtherTheory.Faithful.dzbar_parametrix`: the derivative off the orbit of the pole.
* `FurtherTheory.Faithful.contDiffAt_parametrixBar`: the derivative is smooth everywhere.
* `FurtherTheory.Faithful.contDiffAt_parametrix_sub`: the parametrix near the diagonal.
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

section Sum

/-- The weighted sum of the inverses of the values of a representation. -/
def weightedSum (R : Γ →* (V ≃ₗᵢ[ℂ] V)) (k : Γ → ℂ) : V →L[ℂ] V :=
  ∑ᶠ γ, k γ • (R γ⁻¹ : V →L[ℂ] V)

variable {R : Γ →* (V ≃ₗᵢ[ℂ] V)} {k k' : Γ → ℂ}

/-- The weighted sum over a finite set that contains the support. -/
theorem weightedSum_eq_sum {S : Finset Γ} (hS : ∀ γ, k γ ≠ 0 → γ ∈ S) :
    weightedSum R k = ∑ γ ∈ S, k γ • (R γ⁻¹ : V →L[ℂ] V) :=
  finsum_eq_sum_of_support_subset _ fun γ hγ => hS γ fun h => hγ (by simp only [h, zero_smul])

/-- Weights translated on the right. -/
theorem weightedSum_mul_right (hk : k.support.Finite) (δ : Γ) :
    weightedSum R (fun γ => k (γ * δ)) = (R δ : V →L[ℂ] V) ∘L weightedSum R k := by
  classical
  rw [weightedSum_eq_sum (S := hk.toFinset.image (· * δ⁻¹)) fun γ hγ => Finset.mem_image.2
    ⟨γ * δ, hk.mem_toFinset.2 hγ, mul_inv_cancel_right _ _⟩,
    weightedSum_eq_sum (S := hk.toFinset) fun γ hγ => hk.mem_toFinset.2 hγ,
    Finset.sum_image fun _ _ _ _ e => mul_right_cancel e, ContinuousLinearMap.comp_finsetSum]
  refine Finset.sum_congr rfl fun γ _ => ContinuousLinearMap.ext fun Y => ?_
  simp [LinearIsometryEquiv.mul_def]

/-- Weights translated on the left. -/
theorem weightedSum_mul_left (hk : k.support.Finite) (δ : Γ) :
    weightedSum R (fun γ => k (δ⁻¹ * γ)) = weightedSum R k ∘L (R δ⁻¹ : V →L[ℂ] V) := by
  classical
  rw [weightedSum_eq_sum (S := hk.toFinset.image (δ * ·)) fun γ hγ => Finset.mem_image.2
    ⟨δ⁻¹ * γ, hk.mem_toFinset.2 hγ, mul_inv_cancel_left _ _⟩,
    weightedSum_eq_sum (S := hk.toFinset) fun γ hγ => hk.mem_toFinset.2 hγ,
    Finset.sum_image fun _ _ _ _ e => mul_left_cancel e, ContinuousLinearMap.finsetSum_comp]
  refine Finset.sum_congr rfl fun γ _ => ContinuousLinearMap.ext fun Y => ?_
  simp [LinearIsometryEquiv.mul_def]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

/-- Weighted sums of smooth families are smooth when near the point they are finite sums over one
set. -/
theorem contDiffAt_weightedSum {R : E → Γ →* (V ≃ₗᵢ[ℂ] V)} {k : E → Γ → ℂ} {S : Finset Γ}
    (hS : ∀ᶠ y in 𝓝 x, ∀ γ, k y γ ≠ 0 → γ ∈ S) (hk : ∀ γ, ContDiffAt ℝ ∞ (fun y => k y γ) x)
    (hR : ∀ γ, ContDiffAt ℝ ∞ (fun y => (R y γ : V →L[ℂ] V)) x) :
    ContDiffAt ℝ ∞ (fun y => weightedSum (R y) (k y)) x :=
  (ContDiffAt.sum (s := S) fun γ _ => (hk γ).smul (hR γ⁻¹)).congr_of_eventuallyEq
    (hS.mono fun _ hy => weightedSum_eq_sum hy)

/-- The derivative `∂̄` of a weighted sum. -/
theorem dzbar_weightedSum {k : ℂ → Γ → ℂ} {z : ℂ} {S : Finset Γ}
    (hS : ∀ᶠ y in 𝓝 z, ∀ γ, k y γ ≠ 0 → γ ∈ S) (hk : ∀ γ, DifferentiableAt ℝ (fun y => k y γ) z) :
    dzbar (fun y => weightedSum R (k y)) z = weightedSum R fun γ => dzbar (fun y => k y γ) z := by
  have h0 : ∀ γ, dzbar (fun y => k y γ) z ≠ 0 → γ ∈ S := fun γ => not_imp_comm.1 fun hγ => by
    have e : (fun y => k y γ) =ᶠ[𝓝 z] fun _ => 0 := hS.mono fun y hy => by_contra fun h =>
      hγ (hy γ h)
    rw [(dz_congr e).2]
    simp [dzbar]
  have e : (fun y => weightedSum R (k y)) =ᶠ[𝓝 z]
      fun y => ∑ γ ∈ S, k y γ • (R γ⁻¹ : V →L[ℂ] V) := hS.mono fun _ hy => weightedSum_eq_sum hy
  rw [(dz_congr e).2, weightedSum_eq_sum h0]
  refine (dz_eq_of_hasFDerivAt (a := ∑ γ ∈ S, dz (fun y => k y γ) z • (R γ⁻¹ : V →L[ℂ] V))
    (HasFDerivAt.fun_sum fun γ _ => ((hk γ).smul_const (R γ⁻¹ : V →L[ℂ] V)).hasFDerivAt)
    fun v => ?_).2
  simp only [FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib,
    fderiv_apply_eq_dz, (dz_smul_vec _ (hk _)).1, (dz_smul_vec _ (hk _)).2, dz_eq_wirtinger,
    dzbar_eq_wirtingerBar]

end Sum

section Parametrix

/-- The sum of the translates of the cut-off pole. -/
def parametrix (ι : Γ →* SL(2, ℝ)) (R : Γ →* (V ≃ₗᵢ[ℂ] V)) (z w : ℂ) : V →L[ℂ] V :=
  weightedSum R fun γ => cutPole (moebius (ι γ) z) w

/-- The derivative `∂̄` of the parametrix off the orbit of the pole. -/
def parametrixBar (ι : Γ →* SL(2, ℝ)) (R : Γ →* (V ≃ₗᵢ[ℂ] V)) (z w : ℂ) : V →L[ℂ] V :=
  weightedSum R fun γ => conj (deriv (moebius (ι γ)) z) * cutPoleBar (moebius (ι γ) z) w

variable {ι : Γ →* SL(2, ℝ)} {R : Γ →* (V ≃ₗᵢ[ℂ] V)} {z w : ℂ}

/-- Only finitely many translates of a point are near a given one. -/
theorem finite_support_diagCutoff (h : IsProperCocompact ι) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) : {γ | diagCutoff (moebius (ι γ) z) w ≠ 0}.Finite := by
  obtain ⟨L, hL, hLU, hev⟩ := exists_isCompact_diagCutoff hw
  exact (h.1 {z} L isCompact_singleton (singleton_subset_iff.2 hz) hL hLU).subset fun γ hγ =>
    ⟨z, rfl, hev.self_of_nhds _ hγ⟩

/-- The weights of the parametrix and of its derivative have finite support. -/
theorem finite_support_cutPole (h : IsProperCocompact ι) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) :
    (Function.support fun γ => cutPole (moebius (ι γ) z) w).Finite ∧
      (Function.support fun γ =>
        conj (deriv (moebius (ι γ)) z) * cutPoleBar (moebius (ι γ) z) w).Finite := by
  have hf := finite_support_diagCutoff h hz hw
  refine ⟨hf.subset fun γ hγ h0 => hγ (cutPole_eq_zero hw h0).1,
    hf.subset fun γ hγ h0 => hγ ?_⟩
  simp only [(cutPole_eq_zero hw h0).2, mul_zero]

/-- The parametrix is equivariant. -/
theorem parametrix_moebius (h : IsProperCocompact ι) (δ : Γ) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) :
    parametrix ι R (moebius (ι δ) z) w = (R δ : V →L[ℂ] V) ∘L parametrix ι R z w := by
  rw [parametrix, parametrix, ← weightedSum_mul_right (finite_support_cutPole h hz hw).1]
  simp only [map_mul, moebius_mul _ _ hz]

/-- The derivative of the parametrix is equivariant. -/
theorem parametrixBar_moebius (h : IsProperCocompact ι) (δ : Γ) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) :
    conj (deriv (moebius (ι δ)) z) • parametrixBar ι R (moebius (ι δ) z) w =
      (R δ : V →L[ℂ] V) ∘L parametrixBar ι R z w := by
  rw [parametrixBar, parametrixBar, ← weightedSum_mul_right (finite_support_cutPole h hz hw).2,
    weightedSum, weightedSum, smul_finsum]
  simp only [map_mul, moebius_mul _ _ hz, deriv_moebius_mul _ _ hz, smul_smul]
  exact finsum_congr fun γ => by ring_nf

/-- The derivative `∂̄` of the parametrix off the orbit of the pole. -/
theorem dzbar_parametrix (h : IsProperCocompact ι) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (hne : ∀ γ, moebius (ι γ) z ≠ w) :
    dzbar (fun y => parametrix ι R y w) z = parametrixBar ι R z w := by
  obtain ⟨L, hL, hLU, hev⟩ := exists_isCompact_diagCutoff hw
  obtain ⟨S, hS⟩ := exists_finset_nhds h hL hLU hz
  have hd : ∀ γ, DifferentiableAt ℝ (fun u => cutPole u w) (moebius (ι γ) z) := fun γ =>
    ((contDiffAt_cutPole hw (hne γ)).comp _ (f := fun u : ℂ => (u, w))
      (by fun_prop)).differentiableAt (by simp)
  refine (dzbar_weightedSum (S := S) ?_ fun γ => (hd γ).comp z
    ((differentiableAt_moebius _ hz).restrictScalars ℝ)).trans ?_
  · filter_upwards [hS] with y hy γ hγ using
      hy γ (hev.self_of_nhds _ fun h0 => hγ (cutPole_eq_zero hw h0).1)
  · refine congrArg _ (funext fun γ => ?_)
    rw [← dzbar_cutPole hw (hne γ)]
    exact (dz_comp (hd γ) (differentiableAt_moebius _ hz)).2

end Parametrix

section Family

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {q₀ : Q} {z₀ w₀ : ℂ}

/-- The translates of a point are smooth in the point and the matrix. -/
theorem contDiffAt_moebius_param {a : Q → SL(2, ℝ)}
    (ha : ∀ i j, ContDiffAt ℝ ∞ (fun q => (a q).1 i j) q₀) (hz : z₀ ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (fun p : Q × ℂ => moebius (a p.1) p.2) (q₀, z₀) ∧
      ContDiffAt ℝ ∞ (fun p : Q × ℂ => deriv (moebius (a p.1)) p.2) (q₀, z₀) := by
  have h : ∀ i j, ContDiffAt ℝ ∞ (fun p : Q × ℂ => ((a p.1 i j : ℝ) : ℂ)) (q₀, z₀) := fun i j =>
    ofRealCLM.contDiff.contDiffAt.comp (q₀, z₀) ((ha i j).comp (q₀, z₀) contDiffAt_fst)
  have hd : ∀ i, ContDiffAt ℝ ∞ (fun p : Q × ℂ => (a p.1 i 0 : ℂ) * p.2 + (a p.1 i 1 : ℂ))
      (q₀, z₀) := fun i => ((h i 0).mul contDiffAt_snd).add (h i 1)
  have hU : ∀ᶠ p : Q × ℂ in 𝓝 (q₀, z₀), p.2 ∈ upperHalfPlaneSet :=
    continuousAt_snd.eventually (isOpen_upperHalfPlaneSet.mem_nhds hz)
  refine ⟨(hd 0).mul ((hd 1).inv (denom_moebius_ne_zero (a q₀) hz)), ?_⟩
  exact (((hd 1).pow 2).inv (pow_ne_zero 2 (denom_moebius_ne_zero _ hz))).congr_of_eventuallyEq
    (hU.mono fun p hp => (hasDerivAt_moebius _ hp).deriv)

variable {ι : Q → Γ →* SL(2, ℝ)} {R : Q → Γ →* (V ≃ₗᵢ[ℂ] V)}

variable (h : IsProperCocompact (ι q₀))
  (hι : ∀ γ i j, ContDiffAt ℝ ∞ (fun q => (ι q γ).1 i j) q₀)
  (hR : ∀ γ, ContDiffAt ℝ ∞ (fun q => (R q γ : V →L[ℂ] V)) q₀)

include h hι

/-- Near given points the sums over the group are finite sums over one set. -/
theorem exists_finset_diagCutoff (hz : z₀ ∈ upperHalfPlaneSet) (hw : w₀ ∈ upperHalfPlaneSet) :
    ∃ S : Finset Γ, ∀ᶠ p : Q × ℂ × ℂ in 𝓝 (q₀, z₀, w₀),
      p.2.1 ∈ upperHalfPlaneSet ∧ p.2.2 ∈ upperHalfPlaneSet ∧
        ∀ γ, diagCutoff (moebius (ι p.1 γ) p.2.1) p.2.2 ≠ 0 → γ ∈ S := by
  obtain ⟨L, hL, hLU, hev⟩ := exists_isCompact_diagCutoff hw
  obtain ⟨K, hK, hKn, hKU⟩ := exists_compact_between (isCompact_singleton (x := z₀))
    isOpen_upperHalfPlaneSet (singleton_subset_iff.2 hz)
  obtain ⟨S, hS⟩ := exists_finset_moebius h (fun γ i j => (hι γ i j).continuousAt) hK hKU hL hLU
  refine ⟨S, ?_⟩
  have hK' : K ∈ 𝓝 z₀ := mem_interior_iff_mem_nhds.1 (hKn rfl)
  filter_upwards [continuousAt_fst.eventually hS,
    (continuousAt_fst.comp continuousAt_snd).eventually (eventually_mem_set.2 hK'),
    (continuousAt_snd.comp continuousAt_snd).eventually hev,
    (continuousAt_snd.comp continuousAt_snd).eventually
      (eventually_mem_set.2 (isOpen_upperHalfPlaneSet.mem_nhds hw))] with p h1 h2 h3 h4
  exact ⟨hKU h2, h4, fun γ hγ => h1 _ h2 γ (h3 _ hγ)⟩

include hR

/-- The parametrix is smooth in all variables off the orbits. -/
theorem contDiffAt_parametrix (hz : z₀ ∈ upperHalfPlaneSet) (hw : w₀ ∈ upperHalfPlaneSet)
    (hne : ∀ γ, moebius (ι q₀ γ) z₀ ≠ w₀) :
    ContDiffAt ℝ ∞ (fun p : Q × ℂ × ℂ => parametrix (ι p.1) (R p.1) p.2.1 p.2.2) (q₀, z₀, w₀) := by
  obtain ⟨S, hS⟩ := exists_finset_diagCutoff h hι hz hw
  refine contDiffAt_weightedSum (R := fun p : Q × ℂ × ℂ => R p.1) (S := S) ?_ (fun γ => ?_)
    fun γ => (hR γ).comp (q₀, z₀, w₀) contDiffAt_fst
  · filter_upwards [hS] with p hp γ hγ using hp.2.2 γ fun h0 =>
      hγ (cutPole_eq_zero hp.2.1 h0).1
  · have h1 := (contDiffAt_moebius_param (hι γ) hz).1.comp (q₀, z₀, w₀)
      (f := fun p : Q × ℂ × ℂ => (p.1, p.2.1)) (by fun_prop)
    exact (contDiffAt_cutPole hw (hne γ)).comp (q₀, z₀, w₀)
      (f := fun p : Q × ℂ × ℂ => (moebius (ι p.1 γ) p.2.1, p.2.2)) (h1.prodMk (by fun_prop))

/-- The derivative of the parametrix off the orbits is smooth in all variables everywhere. -/
theorem contDiffAt_parametrixBar (hz : z₀ ∈ upperHalfPlaneSet) (hw : w₀ ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (fun p : Q × ℂ × ℂ => parametrixBar (ι p.1) (R p.1) p.2.1 p.2.2)
      (q₀, z₀, w₀) := by
  obtain ⟨S, hS⟩ := exists_finset_diagCutoff h hι hz hw
  refine contDiffAt_weightedSum (R := fun p : Q × ℂ × ℂ => R p.1) (S := S) ?_ (fun γ => ?_)
    fun γ => (hR γ).comp (q₀, z₀, w₀) contDiffAt_fst
  · filter_upwards [hS] with p hp γ hγ using hp.2.2 γ fun h0 =>
      hγ (by rw [(cutPole_eq_zero hp.2.1 h0).2, mul_zero])
  · obtain ⟨h1, h2⟩ := contDiffAt_moebius_param (hι γ) hz
    have h1' := h1.comp (q₀, z₀, w₀) (f := fun p : Q × ℂ × ℂ => (p.1, p.2.1)) (by fun_prop)
    have h2' := h2.comp (q₀, z₀, w₀) (f := fun p : Q × ℂ × ℂ => (p.1, p.2.1)) (by fun_prop)
    exact (conjCLE.contDiff.contDiffAt.comp (q₀, z₀, w₀) h2').mul
      ((contDiffAt_cutPoleBar hw).comp (q₀, z₀, w₀)
        (f := fun p : Q × ℂ × ℂ => (moebius (ι p.1 γ) p.2.1, p.2.2)) (h1'.prodMk (by fun_prop)))

/-- Near the diagonal the parametrix is the pole up to a smooth term, for a free action. -/
theorem contDiffAt_parametrix_sub (hz : z₀ ∈ upperHalfPlaneSet)
    (hfree : ∀ γ, moebius (ι q₀ γ) z₀ = z₀ → γ = 1) :
    ContDiffAt ℝ ∞ (fun p : Q × ℂ × ℂ => parametrix (ι p.1) (R p.1) p.2.1 p.2.2 -
      (Real.pi * (p.2.1 - p.2.2) : ℂ)⁻¹ • ContinuousLinearMap.id ℂ V) (q₀, z₀, z₀) := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_diagCutoff h hι hz hz
  have hd : ∀ᶠ p : Q × ℂ × ℂ in 𝓝 (q₀, z₀, z₀),
      cutPole p.2.1 p.2.2 = (Real.pi * (p.2.1 - p.2.2) : ℂ)⁻¹ :=
    (continuousAt_snd (X := Q) (p := (q₀, z₀, z₀))).eventually (eventually_cutPole_eq hz)
  refine ContDiffAt.congr_of_eventuallyEq (f := fun p : Q × ℂ × ℂ => ∑ γ ∈ S.erase 1,
    cutPole (moebius (ι p.1 γ) p.2.1) p.2.2 • (R p.1 γ⁻¹ : V →L[ℂ] V))
    (ContDiffAt.sum fun γ hγ => ?_) ?_
  · have h1 := (contDiffAt_moebius_param (hι γ) hz).1.comp (q₀, z₀, z₀)
      (f := fun p : Q × ℂ × ℂ => (p.1, p.2.1)) (by fun_prop)
    exact ((contDiffAt_cutPole hz fun h =>
      (Finset.mem_erase.1 hγ).1 (hfree γ h)).comp (q₀, z₀, z₀)
      (f := fun p : Q × ℂ × ℂ => (moebius (ι p.1 γ) p.2.1, p.2.2)) (h1.prodMk (by fun_prop))).smul
      ((hR γ⁻¹).comp (q₀, z₀, z₀) contDiffAt_fst)
  · filter_upwards [hS, hd] with p hp hdp
    have h1 : ∀ γ, cutPole (moebius (ι p.1 γ) p.2.1) p.2.2 ≠ 0 → γ ∈ insert 1 (S.erase 1) :=
      fun γ hγ => by
        by_cases h : γ = 1
        · simp [h]
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h, hp.2.2 γ fun h0 =>
            hγ (cutPole_eq_zero hp.2.1 h0).1⟩)
    rw [parametrix, weightedSum_eq_sum h1, Finset.sum_insert (by simp), map_one,
      moebius_one hp.1, hdp, inv_one, map_one]
    exact add_sub_cancel_left _ _

end Family

end FurtherTheory.Faithful
