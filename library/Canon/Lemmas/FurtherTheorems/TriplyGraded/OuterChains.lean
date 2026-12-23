import Canon.Lemmas.FurtherTheorems.TriplyGraded.DifferenceCube
import Canon.Lemmas.FurtherTheorems.TriplyGraded.KoszulMatrix

/-!
# From the cube of resolutions to the Koszul chains over the differences

For a braid word `w` on `n + 1` strands, an element of the cube of resolutions of the closed braid,
over the polynomial ring on the marks, has coefficients at the sets of marks of level `0`. Their
classes in the model of the Rouquier complex over the differences form a Koszul chain in `n + 1`
variables, which is carried to a Koszul chain in the `n` differences.

## Main results

* `FurtherTheorems.TriplyGraded.exists_outerChains`.
-/

open MvPolynomial Soergel Soergel.BimoduleComplex KhovanovRozansky KhovanovRozansky.Rasmussen

noncomputable section

namespace FurtherTheorems.TriplyGraded

variable {N : ℕ} (w : List (Fin (N + 1 - 1) × Bool))

/-- The covector on the marks of a closed braid that takes the value `1` at the marks of level `0`
and `0` at the others. -/
def outerCovector {m : ℕ} (w : List (Fin (m - 1) × Bool)) (A : Type*) [CommRing A] (r : Mark w) :
    A :=
  if (ofLex r).1 = 0 then 1 else 0

/-- The contraction with the covector of the marks of level `0`, at a set of such marks. -/
theorem contract_outerCovector_outer {m : ℕ} (w : List (Fin (m - 1) × Bool)) {A : Type*}
    [CommRing A] (z : Finset (Mark w) → A) (J : Finset (Fin m)) :
    contract (outerCovector w A) z (outer w J) =
      ∑ s ∈ Jᶜ, KhovanovRozansky.Rasmussen.koszulSign s J * z (outer w (insert s J)) := by
  classical
  rw [contract_coeff, compl_outer, Finset.sum_union, Finset.sum_map]
  · rw [Finset.sum_eq_zero (s := Finset.univ.filter fun r : Mark w => (ofLex r).1 ≠ 0), add_zero]
    · refine Finset.sum_congr rfl fun s _ => ?_
      have h : outerCovector w A (outerMark w s) = 1 := if_pos rfl
      rw [koszulSign_outer, insert_outer, h, mul_one]
    · intro r hr
      rw [outerCovector, if_neg (Finset.mem_filter.1 hr).2, mul_zero, zero_mul]
  · rw [Finset.disjoint_left]
    intro r hr hr'
    exact (Finset.mem_filter.1 hr').2 ((mem_outer w).1 hr).1

/-- There is a linear map from the cube of resolutions to the Koszul chains of the model over the
differences that carries `d₊` to the Koszul differential and the differential of the cube to that of
the model, that maps the homogeneous elements onto those of every degree, and whose kernel is
described by the contraction with the covector of the marks of level `0`. -/
theorem exists_outerChains (n : ℕ) :
    ∃ Ω : CubeSpace w (MvPolynomial (Mark w) ℚ) →ₗ[ℚ]
        (Finset (Fin N) → (diffModel ℚ (N + 1) w).carrier),
      (∀ z, Ω (dPlus n w X z) = (diffModel ℚ (N + 1) w).hochschildDiff (Ω z)) ∧
      (∀ z z', (∀ ε J, z' ε (outer w J) = resolutionDiff w (fun ε => z ε (outer w J)) ε) →
        Ω z' = (diffModel ℚ (N + 1) w).vert (Ω z)) ∧
      (∀ z, Ω z = 0 ↔ ∀ ε J, contract (outerCovector w _) (z ε) (outer w J) ∈
        innerIdeal n w ε ⊔ Ideal.span {∑ s, X (outerMark w s)}) ∧
      (∀ i p b z, (∀ J, IsCubeHomogeneous w p b fun ε => z ε (outer w J)) →
        (∀ (J : Finset (Fin (N + 1))), (J.card : ℤ) ≠ i + 1 → ∀ ε, z ε (outer w J) = 0) →
          Ω z ∈ (diffModel ℚ (N + 1) w).koszulChains i p b) ∧
      ∀ i p b f, f ∈ (diffModel ℚ (N + 1) w).koszulChains i p b → ∃ z,
        (∀ J, IsCubeHomogeneous w p b fun ε => z ε (outer w J)) ∧
        (∀ ε I, (∀ J : Finset (Fin (N + 1)), (J.card : ℤ) = i + 1 → I ≠ outer w J) → z ε I = 0) ∧
          Ω z = f := by
  obtain ⟨q, hql, hqr, hqd, hq0, hqp, hqs⟩ := exists_diffCube w n
  obtain ⟨Ψ, hΨ, hΨg, hΨP, hΨs, hΨ0⟩ := exists_koszulDiff_differences (k := ℚ) (n := N)
    (diffModel ℚ (N + 1) w).carrier
  let Q : CubeSpace w (MvPolynomial (Mark w) ℚ) →ₗ[ℚ]
      (Finset (Fin (N + 1)) → (diffModel ℚ (N + 1) w).carrier) :=
    LinearMap.pi fun J => q ∘ₗ LinearMap.pi fun ε => (coeff w ε (outer w J)).restrictScalars ℚ
  have hQ : ∀ z J, Q z J = q fun ε => z ε (outer w J) := fun z J => rfl
  have hq : ∀ p p', (∀ ε, p ε - p' ε ∈ innerIdeal n w ε) → q p = q p' := fun p p' h =>
    sub_eq_zero.1 (by rw [← map_sub]; exact (hq0 _).2 fun ε => Ideal.mem_sup_left (h ε))
  -- the operators of the variables on the model over the differences
  set θ : Fin (N + 1) → (diffModel ℚ (N + 1) w).carrier →ₗ[ℚ] (diffModel ℚ (N + 1) w).carrier :=
    fun s => ∑ r, diffCoeff ℚ s r • (diffModel ℚ (N + 1) w).theta r with hθ
  have hθc : ∀ i j, θ i ∘ₗ θ j = θ j ∘ₗ θ i := fun i j =>
    sum_smul_comm (fun i j => LinearMap.ext fun m => theta_comm_apply _ i j m) _ _
  have hθq : ∀ s p, θ s (q p) = q fun ε => (X (outerMark w s) - X (lastMark w s)) * p ε := by
    intro s p
    have h : (fun ε => (X (outerMark w s) - X (lastMark w s)) * p ε) =
        (fun ε => X (outerMark w s) * p ε) - fun ε => X (lastMark w s) * p ε :=
      funext fun ε => sub_mul _ _ _
    rw [h, map_sub, hql, hqr, ← Finset.sum_sub_distrib, hθ, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [LinearMap.smul_apply, theta, LinearMap.sub_apply, smul_sub]
  have hθd : (fun i : Fin N => θ i.castSucc - θ i.succ) = (diffModel ℚ (N + 1) w).theta := by
    funext i
    have h1 : i.castSucc = lo (N + 1) i := rfl
    have h2 : i.succ = hi (N + 1) i := rfl
    rw [hθ, h1, h2]
    beta_reduce
    rw [← Finset.sum_sub_distrib]
    simp only [← sub_smul, diffCoeff_lo_sub_hi, ite_smul, one_smul, zero_smul]
    simp
  -- the element of the cube with given coefficients at the sets of marks of level `0`
  have hlift : ∀ g : Finset (Fin (N + 1)) → (Fin w.length → Bool) → MvPolynomial (Mark w) ℚ,
      ∃ z : CubeSpace w (MvPolynomial (Mark w) ℚ), (∀ ε J, z ε (outer w J) = g J ε) ∧
        ∀ ε I, (∀ J, I = outer w J → g J = 0) → z ε I = 0 := by
    classical
    intro g
    refine ⟨fun ε K => if K = outer w (K.image fun r : Mark w => (ofLex r).2) then
      g (K.image fun r : Mark w => (ofLex r).2) ε else 0, fun ε J => ?_, fun ε I hI => ?_⟩
    · change (if _ then _ else _) = _
      rw [image_snd_outer, if_pos rfl]
    · change (if _ then _ else _) = _
      split_ifs with h2
      · rw [hI _ h2]
        rfl
      · rfl
  refine ⟨Ψ ∘ₗ Q, fun z => ?_, fun z z' hz => ?_, fun z => ?_, fun i p b z h1 h2 => ?_,
    fun i p b f hf => ?_⟩
  · have h : Q (dPlus n w X z) = koszulDiff θ (Q z) := by
      funext J
      rw [koszulDiff_apply', hQ]
      simp only [hQ, hθq, ← map_zsmul, ← map_sum]
      refine hq _ _ fun ε => ?_
      have h0 := dPlus_outer_sub_mem n w ε z J
      rw [Finset.sum_apply]
      convert h0 using 2
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Pi.smul_apply, zsmul_eq_mul, mul_assoc]
      congr 1
      simp [Rasmussen.koszulSign, BimoduleComplex.koszulSign]
    rw [LinearMap.comp_apply, h, hΨ θ hθc]
    exact congrArg (fun θ => koszulDiff θ (Ψ (Q z))) hθd
  · have h : Q z' = (diffModel ℚ (N + 1) w).d.compLeft _ (Q z) := by
      funext J
      rw [LinearMap.compLeft_apply, Function.comp_apply, hQ, hQ, hqd]
      exact congrArg q (funext fun ε => hz ε J)
    rw [LinearMap.comp_apply, h]
    exact hΨg _ _
  · rw [LinearMap.comp_apply, hΨ0, funext_iff, forall_comm]
    refine forall_congr' fun J => ?_
    have h : koszulDiff (fun _ => (LinearMap.id : _ →ₗ[ℚ] _)) (Q z) J =
        q fun ε => contract (outerCovector w _) (z ε) (outer w J) := by
      rw [koszulDiff_apply']
      simp only [hQ, LinearMap.id_apply, ← map_zsmul, ← map_sum]
      congr 1
      funext ε
      rw [contract_outerCovector_outer, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Pi.smul_apply, zsmul_eq_mul]
      congr 1
      simp [Rasmussen.koszulSign, BimoduleComplex.koszulSign]
    rw [h, Pi.zero_apply, hq0]
  · rw [mem_koszulChains]
    have h := hΨP (fun c => if (c : ℤ) = i + 1 then (diffModel ℚ (N + 1) w).piece p b else ⊥) (Q z)
      fun J => by
        by_cases hJ : (J.card : ℤ) = i + 1
        · rw [if_pos hJ]
          exact hqp p b _ (h1 J)
        · rw [if_neg hJ, Submodule.mem_bot, hQ]
          exact (congrArg q (funext (h2 J hJ))).trans (map_zero q)
    intro J
    have hJ := h J
    constructor
    · intro hi
      rwa [if_pos (by push_cast; omega)] at hJ
    · intro hi
      rwa [if_neg (by push_cast; omega), Submodule.mem_bot] at hJ
  · rw [mem_koszulChains] at hf
    obtain ⟨f', hf', rfl⟩ := hΨs
      (fun c => if (c : ℤ) = i + 1 then (diffModel ℚ (N + 1) w).piece p b else ⊥) f fun J => by
        by_cases hJ : (J.card : ℤ) = i
        · rw [if_pos (by push_cast; omega)]
          exact (hf J).1 hJ
        · rw [if_neg (by push_cast; omega)]
          exact (hf J).2 hJ
    have h1 : ∀ J : Finset (Fin (N + 1)), ∃ g, IsCubeHomogeneous w p b g ∧ q g = f' J ∧
        ((J.card : ℤ) ≠ i + 1 → g = 0) := by
      intro J
      have hJ' := hf' J
      by_cases hJ : (J.card : ℤ) = i + 1
      · rw [if_pos hJ] at hJ'
        obtain ⟨g, hg, hgJ⟩ := hqs p b _ hJ'
        exact ⟨g, hg, hgJ, fun h => absurd hJ h⟩
      · rw [if_neg hJ, Submodule.mem_bot] at hJ'
        exact ⟨0, fun ε => ⟨fun _ => rfl, isWeightedHomogeneous_zero ℚ _ _⟩,
          by rw [map_zero, hJ'], fun _ => rfl⟩
    choose g hg hgJ hg0 using h1
    obtain ⟨z, hz, hz0⟩ := hlift g
    refine ⟨z, fun J => ?_, fun ε I hI => hz0 ε I fun J hJ => hg0 J fun h => hI J h hJ,
      congrArg Ψ (funext fun J => ?_)⟩
    · simp only [hz]
      exact hg J
    · rw [hQ]
      simp only [hz]
      exact hgJ J

end FurtherTheorems.TriplyGraded
