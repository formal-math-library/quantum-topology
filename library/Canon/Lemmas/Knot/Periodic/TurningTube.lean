/-
A zero-framed tube of an unknotted axis that a power of the periodic map turns by one step.
-/
import Canon.Knot.PeripheralPair
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Knot.PeripheralLoops
import Canon.Lemmas.Knot.PeripheralPairInvariance
import Canon.Lemmas.Knot.Periodic.PrimePeriod
import Canon.Lemmas.Knot.Periodic.RotationTube
import Canon.Lemmas.Knot.UnknotGroup

/-!
# Turning tubes of a periodic map

Let `h` be an orientation-preserving smooth map of the 3-sphere of exact order `p > 1` whose fixed
set is an unknotted circle `A`.  It turns the discs of some tube of `A` by a primitive root of
unity; conjugating the disc coordinate and twisting the tube keep this, and make the tube preserve
orientation and its parallel trivial in the complement.  A power of `h`, of which `h` is a power in
turn, turns the discs by `2π/p`.

## Main results

* `Knot.Link.IsotopicB.unknot_mul_comm`: the group of a knot isotopic to the unknot is
  commutative.
* `Knot.exists_turningTube`: the tube and the power.
-/

open Function Metric Set unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The group of a knot of the 3-sphere that is isotopic to the unknot is commutative. -/
theorem Link.IsotopicB.unknot_mul_comm
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : K.IsotopicB unknot.toSphere)
    {x : K.complement} (a b : FundamentalGroup K.complement x) : a * b = b * a := by
  obtain ⟨c, -⟩ := h.exists_homeomorph_isPeripheralPair
  obtain ⟨y, rfl⟩ := c.surjective x
  have hc := FundamentalGroup.map_homeomorph_bijective c y
  obtain ⟨a, rfl⟩ := hc.2 a
  obtain ⟨b, rfl⟩ := hc.2 b
  exact (map_mul _ a b).symm.trans
    ((congrArg _ (unknotGroup_mul_comm y a b)).trans (map_mul _ b a))

/-- The parallel of a zero-framed tube of a knot isotopic to the unknot is trivial in the group of
the knot. -/
theorem Tube.IsZeroFramed.parallelClass_eq_one
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K} (hT : T.IsZeroFramed)
    (h : K.IsotopicB unknot.toSphere) : T.parallelClass 0 = 1 := by
  have h1 := (T.isZeroFramed_iff_abelianization_of_eq_one (T.torusLoop 0 0 1)
    (T.coe_torusLoop_zero_one 0)).1 hT
  rw [← MonoidHom.mem_ker, Abelianization.ker_of, commutator_eq_closure,
    Subgroup.closure_eq_bot_iff.2, Subgroup.mem_bot] at h1
  · exact h1
  · rintro _ ⟨a, b, rfl⟩
    exact commutatorElement_eq_one_iff_mul_comm.2 (h.unknot_mul_comm a b)

/-- The powers of an orientation-preserving map of the 3-sphere of exact order `p`, other than the
identity, fix no point off a knot that the map fixes. -/
theorem mem_carrier_of_iterate_eq {p : ℕ}
    {h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hh : ContMDiff (𝓡 3) (𝓡 3) ∞ h)
    (hor : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h)
    (hp : p ≠ 0) (hper : h^[p] = id) (hmin : ∀ k, 0 < k → k < p → h^[k] ≠ id)
    {A : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hfix : ∀ x ∈ A.carrier, h x = x)
    {m : ℕ} (hm : ¬ p ∣ m) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : h^[m] x = x) :
    x ∈ A.carrier := by
  have hne : h^[m] ≠ id := fun hid =>
    hmin (m % p) (Nat.pos_of_ne_zero fun h0 => hm (Nat.dvd_of_mod_eq_zero h0))
      (Nat.mod_lt _ (Nat.pos_of_ne_zero hp)) (funext fun y =>
        ((show IsPeriodicPt h p y from congrFun hper y).iterate_mod_apply m).trans (congrFun hid y))
  obtain ⟨hs, ho⟩ := preserves_iterate hh hor m
  have hperm : (h^[m])^[p] = id := by rw [← iterate_mul, mul_comm, iterate_mul, hper, iterate_id]
  obtain ⟨K, hK⟩ := exists_knot_carrier_eq_fixedPoints hs hp hperm hne
    (fun y hy B hB => det_pos_of_preserves_of_fixed ho hy hB) ⟨x, hx⟩
  rw [A.carrier_eq_of_subset (K' := K) fun y hy => hK.ge (iterate_fixed (hfix y hy) m)]
  exact hK.ge hx

/-- **Turning tubes.**  An orientation-preserving smooth map `h` of the 3-sphere of exact order
`p > 1` whose fixed set is an unknotted circle has a power that generates the same group of maps
and turns the discs of a tube of the circle by `2π/p`; the tube preserves orientation, its
parallel is trivial in the complement, and the powers of the power are free off the circle. -/
theorem exists_turningTube {p : ℕ} (hp : 1 < p)
    {h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hh : ContMDiff (𝓡 3) (𝓡 3) ∞ h)
    (hor : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h)
    (hper : h^[p] = id) (hmin : ∀ k, 0 < k → k < p → h^[k] ≠ id)
    {A : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hA : A.IsotopicB unknot.toSphere) (hfix : A.carrier = {x | h x = x}) :
    ∃ (T : Tube A) (j k : ℕ), T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      T.parallelClass 0 = 1 ∧ k.Coprime p ∧ (h^[j])^[k] = h ∧
      (∀ x ∉ A.carrier, ∀ i, 0 < i → i < p → (h^[j])^[i] x ≠ x) ∧
      ∀ t w, h^[j] (T 0 (t, w)) = T 0 (t, Complex.exp (2 * Real.pi * Complex.I / p) * w) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have := Manifold.connectedSpace_sphere 3
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : NeZero p := ⟨Nat.ne_zero_of_lt hp⟩
  have hperiod : ∀ x, IsPeriodicPt h p x := fun x => congrFun hper x
  -- a tube turned by a primitive root of unity, made to preserve orientation and zero-framed
  obtain ⟨T₀, -⟩ := Tube.exists_isZeroFramed_sphere A
  obtain ⟨T₁, ζ, hζ, hT₁⟩ := T₀.exists_equivariant hh hp hper hmin
    (fun y hy B hB => det_pos_of_preserves_of_fixed hor hy hB) hfix.symm
  obtain ⟨n, hn⟩ := T₁.exists_isZeroFramed_twist
  obtain ⟨c, hc⟩ := (T₁.twist n).exists_conjOn_preserves (Manifold.sphereOrientation 3)
  set T := (T₁.twist n).conjOn c with hT
  have hz : T.IsZeroFramed := (T.isZeroFramed_iff_abelianization_of_eq_one (T.torusLoop 0 0 1)
    (T.coe_torusLoop_zero_one 0)).2 (((T₁.twist n).isZeroFramed_iff_abelianization_of_eq_one
      (T.torusLoop 0 0 1) fun s => (T.coe_torusLoop_zero_one 0 s).trans
        ((T₁.twist n).conjOn_apply_one c 0 _)).1 hn)
  have htwist : ∀ t w, h (T₁.twist n 0 (t, w)) = T₁.twist n 0 (t, ζ * w) := fun t w => by
    rw [Tube.twist_apply, Tube.twist_apply, hT₁, mul_left_comm]
  obtain ⟨ξ, hξ, hTξ⟩ : ∃ ξ : ℂ, IsPrimitiveRoot ξ p ∧ ∀ t w, h (T 0 (t, w)) = T 0 (t, ξ * w) := by
    simp only [hT, Tube.conjOn_apply]
    cases c 0
    · exact ⟨ζ, hζ, htwist⟩
    · refine ⟨starRingEnd ℂ ζ, hζ.map_of_injective (starRingEnd ℂ).injective, fun t w => ?_⟩
      refine (htwist t (starRingEnd ℂ w)).trans ?_
      show T₁.twist n 0 _ = T₁.twist n 0 (t, starRingEnd ℂ (starRingEnd ℂ ζ * w))
      rw [map_mul, Complex.conj_conj]
  -- the power of the map that turns the discs by one step
  obtain ⟨j, -, hj, hξj⟩ := hξ.isPrimitiveRoot_iff.1 (Complex.isPrimitiveRoot_exp p (NeZero.ne p))
  obtain ⟨k, -, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime hj hp
  refine ⟨T, j, k, hc, hz.parallelClass_eq_one hA, ?_, ?_, fun x hx i hi hip hxi => hx ?_,
    fun t w => ?_⟩
  · exact Nat.coprime_of_mul_modEq_one j (by
      rw [Nat.ModEq, mul_comm, hk, Nat.mod_eq_of_lt hp])
  · funext x
    rw [← iterate_mul, ← (hperiod x).iterate_mod_apply, hk, iterate_one]
  · rw [← iterate_mul] at hxi
    refine mem_carrier_of_iterate_eq hh hor (NeZero.ne p) hper hmin (fun y hy => hfix.le hy)
      (fun hdvd => ?_) hxi
    exact Nat.not_dvd_of_pos_of_lt hi hip (hj.symm.dvd_of_dvd_mul_left hdvd)
  · have hpow : ∀ i : ℕ, h^[i] (T 0 (t, w)) = T 0 (t, ξ ^ i * w) := fun i => by
      induction i with
      | zero => rw [iterate_zero_apply, pow_zero, one_mul]
      | succ i ih => rw [iterate_succ_apply', ih, hTξ, ← mul_assoc, ← pow_succ']
    rw [hpow, hξj]

end Knot
