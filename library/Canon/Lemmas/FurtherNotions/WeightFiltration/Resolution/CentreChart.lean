/-
Local coordinates that contain a centre.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.CentreNear
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Exists
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Submanifold

/-!
# Local coordinates that contain a centre

The members of a centre that contains a point have independent differentials there, so they are a
part of a system of local coordinates.

## Main results

* `FurtherNotions.WeightFiltration.IsCentreNear.exists_isChart`
-/

open IsLocalRing

namespace FurtherNotions.WeightFiltration

/-- The members of a chain that vanish at a point have independent differentials there. -/
theorem IsChain.mem_maximalIdeal_of_sum_mem_sq {R : Type*} [CommRing R] [IsLocalRing R]
    [Algebra ℚ R] {P : List R} {E : Set (ℚ × R)} {l : List (R × ℚ)} (h : IsChain P E l)
    (hP : ∀ y ∈ P, y ∈ maximalIdeal R) (hl : ∀ p ∈ l, p.1 ∈ maximalIdeal R)
    {c : Fin l.length → R} {b : R} (hb : b ∈ Ideal.span {y | y ∈ P})
    (hc : ∑ i, c i * (l.get i).1 + b ∈ maximalIdeal R ^ 2) (i : Fin l.length) :
    c i ∈ maximalIdeal R := by
  induction h generalizing b with
  | nil => exact i.elim0
  | @cons P E y w l hw hy hD hlw _ ih =>
    obtain ⟨D, hDP, hDy⟩ := hD
    have hym : y ∈ maximalIdeal R := hl (y, w) List.mem_cons_self
    have hsum : ∑ i, c i * (((y, w) :: l).get i).1 =
        c 0 * y + ∑ i : Fin l.length, c i.succ * (l.get i).1 :=
      Fin.sum_univ_succ (n := l.length) fun i => c i * (((y, w) :: l).get i).1
    have ih' : ∀ i : Fin l.length, c i.succ ∈ maximalIdeal R := fun i => by
      refine ih ?_ (fun p hp => hl p (List.mem_cons_of_mem _ hp)) (c := fun i => c i.succ)
        (b := c 0 * y + b) ?_ ?_ i
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        exacts [hym, hP z hz]
      · exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span List.mem_cons_self))
          (Ideal.span_mono (fun z hz => List.mem_cons_of_mem _ hz) hb)
      · rw [hsum] at hc
        convert hc using 1
        ring
    have h0 : c 0 ∈ maximalIdeal R := by
      have h1 : c 0 * y + b ∈ maximalIdeal R ^ 2 := by
        have h2 : ∑ i : Fin l.length, c i.succ * (l.get i).1 ∈ maximalIdeal R ^ 2 := by
          rw [pow_two]
          exact sum_mem fun i _ => Ideal.mul_mem_mul (ih' i)
            (hl _ (List.mem_cons_of_mem _ (List.get_mem l i)))
        rw [hsum] at hc
        convert sub_mem hc h2 using 1
        ring
      have h3 := derivation_mem_pow D _ 1 h1
      rw [pow_one, map_add, D.leibniz, hDy, smul_eq_mul, mul_one, smul_eq_mul] at h3
      have h4 : D b ∈ maximalIdeal R :=
        apply_mem_of_mem_span hP (fun z hz => by rw [hDP z hz]; exact zero_mem _) hb
      have h5 := sub_mem (sub_mem h3 h4) (Ideal.mul_mem_right (D (c 0)) _ hym)
      convert h5 using 1
      ring
    exact Fin.cases h0 ih' i

attribute [local instance] RingHom.ker_isPrime

variable {A : Type*} [CommRing A] [Algebra ℂ A] [Algebra ℚ A] {E : Set (ℚ × A)} {φ : A →ₐ[ℂ] ℂ}
  {f : A} {l : List (A × ℚ)}

/-- **The members of a centre are a part of a system of local coordinates** at each point that the
centre contains. -/
theorem IsCentreNear.exists_isChart (h : IsCentreNear E φ f l) {κ : Type*} [Finite κ] {x : κ → A}
    (hx : IsChart φ x) :
    ∃ S : Set κ, IsChart φ (Sum.elim (fun i : Fin l.length => (l.get i).1) fun i : S => x i) := by
  classical
  have := Fintype.ofFinite κ
  have hl : ∀ i : Fin l.length, φ (l.get i).1 = 0 := fun i => h.apply_eq_zero _ (List.get_mem l i)
  refine hx.exists_extend hl (Fintype.linearIndependent_iff.2 fun c hc => ?_)
  -- a combination of the members of the centre without differential
  set a : A := ∑ i, c i • (l.get i).1 with ha
  have hsq : a ∈ RingHom.ker φ ^ 2 := by
    refine hx.mem_sq ?_ fun D => ?_
    · rw [ha, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hl, smul_zero]
    · have := congr_fun hc D
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at this
      rw [ha, map_sum, map_sum, ← this]
      exact Finset.sum_congr rfl fun i _ => by rw [D.map_smul, map_smul]
  set R := Localization.AtPrime (RingHom.ker φ)
  have hmem : ∀ b, algebraMap A R b ∈ maximalIdeal R ↔ φ b = 0 := fun b => by
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ (RingHom.ker φ), RingHom.mem_ker]
  have hR : algebraMap A R a ∈ maximalIdeal R ^ 2 := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (RingHom.ker φ), ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hsq
  have hlen : (l.map (Prod.map (algebraMap A R) id)).length = l.length := List.length_map _
  have key := (h.isCentre φ h.apply_ne_zero).isChain.mem_maximalIdeal_of_sum_mem_sq (b := 0)
    (c := fun i => algebraMap A R (algebraMap ℂ A (c (i.cast hlen)))) (by simp) (fun p hp => ?_)
    (zero_mem _) ?_
  · intro i
    have := (hmem _).1 (key (i.cast hlen.symm))
    simpa using this
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hp
    exact (hmem _).2 (h.apply_eq_zero p hp')
  · rw [add_zero]
    convert hR using 1
    rw [ha, map_sum]
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun i => ?_
    simp [Algebra.smul_def, R]

end FurtherNotions.WeightFiltration
