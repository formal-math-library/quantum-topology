import Canon.Lemmas.Checks.PoissonTheta
import Canon.Lemmas.Checks.Scattering.StructureConstants
import Canon.Lemmas.Cluster.Scattering.ThetaTranslation

/-!
# Entries of two frozen indices

The entries `ε i j` of a seed with both indices frozen are free.  They enter the pullback of the
coordinates `X i` to `A_prin`, but the theta functions on the cluster Poisson variety do not depend
on them.

## Main results

* `GarsideBaxter.isXThetaFunction_congr`
-/

open Checks.Scattering

namespace Cluster.ScatteringDiagram.IsClusterDiagram

variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k] [CharZero k] {ex : Finset ι}
  {B : Matrix ι ex ℤ} {𝔇 : ScatteringDiagram B k} {d : ι → ℕ+} {Q : ι → ℝ} {m s : ι → ℤ}

/-- An exponent that pairs to zero with all normals of walls translates theta functions. -/
theorem multiplierTheta_add_of_wallHeight_eq_zero (h : 𝔇.IsClusterDiagram d)
    (hQ : IsGenericOn 0 Q) (hm : IsMultiplierExponent d m) (hms : IsMultiplierExponent d (m + s))
    (hs : ∀ p : ex →₀ ℕ, wallHeight p s = 0) (a : ι → ℤ) :
    𝔇.multiplierTheta d Q (m + s) (a + s) = 𝔇.multiplierTheta d Q m a := by
  by_cases ha : ∃ ν : ex →₀ ℕ, a = m + wallExponent B ν
  · obtain ⟨ν, rfl⟩ := ha
    rw [multiplierTheta_add h hQ hm, add_right_comm, multiplierTheta_add h hQ hms,
      ← coeff_lineSeries, ← coeff_lineSeries,
      lineSeries_add_of_wallHeight_eq_zero h.skew (h.isConsistentFamily_rescale h.skew) hs m hQ]
  · have h₁ : 𝔇.multiplierTheta d Q m a = 0 := by
      by_contra hne
      exact ha (exists_of_multiplierTheta_ne_zero h hm hne)
    rw [h₁]
    by_contra hne
    obtain ⟨ν, hν⟩ := exists_of_multiplierTheta_ne_zero h hms hne
    exact ha ⟨ν, add_right_cancel (hν.trans (add_right_comm m s _))⟩

end Cluster.ScatteringDiagram.IsClusterDiagram

namespace GarsideBaxter

open Cluster

variable {J : Type*} [Fintype J] [DecidableEq J] {ε ε' : Matrix J J ℤ} {ex : Finset J}

/-- The exponent of a wall is the lift of an exponent in the exchangeable variables. -/
theorem exists_wallExponent_eq (ε : Matrix J J ℤ)
    (ν : (ex.map Function.Embedding.inl : Finset (J ⊕ J)) →₀ ℕ) :
    ∃ n : J → ℤ, (∀ j ∉ ex, n j = 0) ∧ wallExponent (principalCoefficientMatrix
      (Matrix.of fun i (j : ex) => ε j.1 i) fun _ => 1) ν = principalLift ε n := by
  obtain ⟨n, hn⟩ := Checks.PoissonTheta.exists_wallExponent_eq ε ν
  refine ⟨n, fun j hj => ?_, hn⟩
  have h : n j = wallExponent (principalCoefficientMatrix
      (Matrix.of fun i (j : ex) => ε j.1 i) fun _ => 1) ν (.inr j) := (congrFun hn (.inr j)).symm
  rw [h]
  refine Finset.sum_eq_zero fun e _ => ?_
  simp only [principalCoefficientMatrix, Matrix.of_apply, Sum.elim_inr]
  rw [if_neg, zero_mul]
  rintro rfl
  exact hj (elim_mem_of_mem_map_inl e)

/-- One direction of the agreement. -/
theorem isXThetaFunction_of_congr (h : ∀ i j, i ∈ ex ∨ j ∈ ex → ε i j = ε' i j) {l : J → ℤ}
    {θ : (J → ℤ) →₀ ℚ} (H : IsXThetaFunction ε ex l θ) : IsXThetaFunction ε' ex l θ := by
  obtain ⟨hskew, ⟨𝔇₀, h𝔇₀⟩, H⟩ := H
  have hB : (Matrix.of fun i (j : ex) => ε j.1 i) = Matrix.of fun i (j : ex) => ε' j.1 i :=
    Matrix.ext fun i j => h j.1 i (.inl j.2)
  unfold IsXThetaFunction IsThetaFunction
  rw [← hB]
  refine ⟨fun i hi j => ?_, ⟨𝔇₀, h𝔇₀⟩, fun 𝔇 h𝔇 Q hQ hli a => ?_⟩
  · rw [← h i j (.inl hi), ← h j i (.inr hi), hskew i hi j]
  have hg := IsGenericOn.of_linearIndependent hli
  have hone := OneExchangeable.isMultiplierExponent_const_one (ι := J ⊕ J)
  let s := principalLift ε' l - principalLift ε l
  have hs (p : (ex.map Function.Embedding.inl : Finset (J ⊕ J)) →₀ ℕ) : wallHeight p s = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with i | i
    · by_cases hi : i ∈ ex
      · refine mul_eq_zero_of_left (sub_eq_zero.2 ?_) _
        exact Finset.sum_congr rfl fun j _ => by rw [h j i (.inr hi)]
      · refine mul_eq_zero_of_right _ (Function.extend_apply' _ _ _ ?_)
        rintro ⟨j, hj⟩
        obtain ⟨b, hb, hb'⟩ := Finset.mem_map.1 j.2
        exact hi (Sum.inl_injective (hb'.trans hj) ▸ hb)
    · exact mul_eq_zero_of_left (sub_self (l i)) _
  have hinj' : Function.Injective (principalLift ε) :=
    fun _ _ e => funext fun j => congrFun e (.inr j)
  have hθ : ∀ m ∈ θ.support, principalLift ε' m = principalLift ε m + s := fun m hm => by
    rw [Finsupp.mem_support_iff, ← Finsupp.mapDomain_apply hinj' θ m, ← H 𝔇 h𝔇 Q hQ hli] at hm
    obtain ⟨ν, hν⟩ := exists_of_multiplierTheta_ne_zero h𝔇 (hone _) hm
    obtain ⟨n, hn, hn'⟩ := exists_wallExponent_eq ε ν
    rw [hn'] at hν
    refine eq_add_of_sub_eq' (funext fun x => ?_)
    rcases x with i | i
    · simp only [s, principalLift, Pi.sub_apply, Sum.elim_inl, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ ex
      · rw [h j i (.inl hj), sub_self, sub_self]
      · have e : m j = l j + n j := congrFun hν (.inr j)
        rw [e, hn j hj, add_zero]
    · exact (sub_self (m i)).trans (sub_self (l i)).symm
  have e : θ.mapDomain (principalLift ε') = (θ.mapDomain (principalLift ε)).mapDomain (· + s) :=
    (Finsupp.mapDomain_congr hθ).trans
      (Finsupp.mapDomain_comp (f := principalLift ε) (g := fun x => x + s))
  have e' : principalLift ε' l = principalLift ε l + s := (add_sub_cancel _ _).symm
  obtain ⟨a, rfl⟩ : ∃ b, a = b + s := ⟨a - s, (sub_add_cancel a s).symm⟩
  rw [e, e', h𝔇.multiplierTheta_add_of_wallHeight_eq_zero hg (hone _) (hone _) hs, H 𝔇 h𝔇 Q hQ hli,
    Finsupp.mapDomain_apply (add_left_injective s)]

/-- **The theta functions on the cluster Poisson variety do not depend on the entries of two frozen
indices.** -/
theorem isXThetaFunction_congr (h : ∀ i j, i ∈ ex ∨ j ∈ ex → ε i j = ε' i j) {l : J → ℤ}
    {θ : (J → ℤ) →₀ ℚ} : IsXThetaFunction ε ex l θ ↔ IsXThetaFunction ε' ex l θ :=
  ⟨isXThetaFunction_of_congr h, isXThetaFunction_of_congr fun i j hij => (h i j hij).symm⟩

end GarsideBaxter
