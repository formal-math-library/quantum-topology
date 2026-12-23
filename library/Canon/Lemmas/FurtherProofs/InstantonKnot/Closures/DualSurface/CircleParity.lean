/-
The sign of a path transport on a closed curve, from the zeros of a twisted function.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.Analysis.SignedZeroCount
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CurveSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualSurface.TwistedFunction
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Zeros of a twisted function on a circle

Along a circle a twisted function changes its sign at its regular zeros only.  So the transport
once around the circle is the parity of their number, and so is the value on a closed curve.

## Main results

* `InstantonKnot.neg_one_pow_card_zeros`: the parity of the number of simple zeros of a real
  function.
* `InstantonKnot.toFun_circleLoop`: the transport around a circle.
* `InstantonKnot.IsTwisted.hasSign`: the value on a closed curve.
-/

open Filter Set Topology
open scoped ContDiff Manifold Real

namespace FurtherProofs.InstantonKnot

/-- The number of simple zeros of a function on an interval is even or odd as its values at the ends
have the same or opposite signs. -/
theorem neg_one_pow_card_zeros {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hz : ∀ s ∈ Icc a b, g s = 0 → deriv g s ≠ 0) (ha : g a ≠ 0) {ε : ℤˣ}
    (hb : g b = ((ε : ℤ) : ℝ) * g a) (S : Finset ℝ) (hS : ∀ s, s ∈ S ↔ s ∈ Icc a b ∧ g s = 0) :
    ε = (-1) ^ S.card := by
  classical
  have hb0 : g b ≠ 0 := by
    rw [hb]
    exact mul_ne_zero (by simp) ha
  have h := congrArg (Int.cast : ℤ → ZMod 2)
    (SignedZeroCount.sum_eq hab hg hz ha hb0 S hS)
  have h1 : ∀ s, ((SignedZeroCount.zeroSign g s : ℤ) : ZMod 2) = 1 := fun s => by
    rw [SignedZeroCount.zeroSign]
    split_ifs
    · simp
    · decide
  rw [Int.cast_sum, Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_const, nsmul_one] at h
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [Units.val_one, Int.cast_one, one_mul] at hb
    rw [hb, sub_self, Int.cast_zero, ZMod.natCast_eq_zero_iff_even] at h
    exact h.neg_one_pow.symm
  · have hb' : g b = -g a := by simpa using hb
    refine (Odd.neg_one_pow ((ZMod.natCast_eq_one_iff_odd).1 (h.trans ?_))).symm
    rcases ha.lt_or_gt with h0 | h0
    · rw [if_pos (by linarith), if_neg h0.not_gt]
      simp
    · rw [if_neg (by linarith), if_pos h0]
      decide

/-- **The transport around a circle.**  It is the parity of the number of zeros of a twisted
function on the circle, if they are regular. -/
theorem toFun_circleLoop {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {ρ : PathTransport Y ℤˣ} {f : Y → ℝ}
    (hf : IsTwisted ρ f) (c : C(Circle, Y))
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t : ℝ => c (Circle.exp t))
    (hreg : ∀ t, IsRegularAlong ρ f (fun t : ℝ => c (Circle.exp t)) t) :
    {z | f (c z) = 0}.Finite ∧
      ρ.toFun (FundamentalGroup.circleLoop c) = (-1) ^ {z | f (c z) = 0}.ncard := by
  set γ : ℝ → Y := fun t => c (Circle.exp t) with hγ
  have hγp : ∀ t, γ (t + 2 * π) = γ t := fun t => congrArg c (Circle.periodic_exp t)
  set τ := ρ.comap ⟨γ, hc.continuous⟩ with hτ
  have : ContractibleSpace (univ : Set ℝ) := convex_univ.contractibleSpace univ_nonempty
  obtain ⟨σ, hσ⟩ := τ.exists_isPotentialOn univ
  -- the potential along the line changes by the transport around the circle
  have hσp : ∀ t, σ (t + 2 * π) = ρ.toFun (FundamentalGroup.circleLoop c) * σ t := by
    have h1 : τ.IsPotentialOn univ fun t => σ (t + 2 * π) := fun a b p _ => by
      refine Eq.trans ?_ (hσ (p.map (continuous_add_const (2 * π))) fun _ => mem_univ _)
      exact ρ.toFun_congr _ _ fun t => (hγp (p t)).symm
    obtain ⟨e, he⟩ := hσ.exists_const_mul h1 isPathConnected_univ
    let p : Path (0 : ℝ) (0 + 2 * π) := ⟨⟨fun t => 2 * π * t, by fun_prop⟩, by simp, by simp⟩
    have h2 : τ.toFun p = ρ.toFun (FundamentalGroup.circleLoop c) :=
      ρ.toFun_congr _ _ fun t => rfl
    rw [hσ p fun _ => mem_univ _, he 0 (mem_univ _), Int.units_inv_eq_self, mul_left_comm,
      Int.units_mul_self, mul_one] at h2
    exact fun t => (he t (mem_univ t)).trans (by rw [h2])
  set v : ℝ → ℝ := fun t => ((σ t : ℤ) : ℝ) * f (γ t) with hv
  have hv0 : ∀ t, v t = 0 ↔ f (γ t) = 0 := fun t => by simp [hv]
  -- near each point it is a local potential times a constant
  have hloc : ∀ t, ContinuousAt v t ∧ (v t = 0 → deriv v t ≠ 0) := fun t => by
    obtain ⟨P, u, hP, htP, hu⟩ := exists_isPotentialOn_nhds ρ (γ t)
    have hu' : τ.IsPotentialOn (γ ⁻¹' P) fun t => u (γ t) := fun a b p hp =>
      hu (p.map hc.continuous) hp
    obtain ⟨e, he⟩ := exists_eventually_eq_const_mul (hP.preimage hc.continuous) isOpen_univ hu' hσ
      (x := t) htP (mem_univ t)
    have hev : v =ᶠ[𝓝 t] ((e : ℤ) : ℝ) • fun t => ((u (γ t) : ℤ) : ℝ) * f (γ t) := by
      filter_upwards [he] with s hs
      simp [hv, hs, mul_assoc]
    have hsm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t => ((u (γ t) : ℤ) : ℝ) * f (γ t)) t :=
      ((hf hP hu).contMDiffAt (hP.mem_nhds htP)).comp t (hc t)
    refine ⟨(continuousAt_congr hev).2 (hsm.continuousAt.const_smul _), fun h0 hd => ?_⟩
    refine hreg t ((hv0 t).1 h0) hP hu htP (ContinuousLinearMap.ext_ring ?_)
    have h1 : fderiv ℝ v t 1 = 0 := hd
    rw [hev.fderiv_eq, fderiv_const_smul_field, Pi.smul_apply,
      smul_apply] at h1
    exact (smul_eq_zero.1 h1).resolve_left (by simp)
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hloc t).1
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
    by_contra! h
    refine (hloc 0).2 (h 0) ?_
    rw [show v = fun _ => 0 from funext h, deriv_const]
  have hz := fun t (_ : t ∈ Icc a (a + 2 * π)) => (hloc t).2
  have hfin := SignedZeroCount.finite_zeros hvc.continuousOn hz
  have hb : v (a + 2 * π) = ((ρ.toFun (FundamentalGroup.circleLoop c) : ℤ) : ℝ) * v a := by
    simp only [hv, hσp, hγp, Units.val_mul, Int.cast_mul, mul_assoc]
  have hb0 : v (a + 2 * π) ≠ 0 := by
    rw [hb]
    exact mul_ne_zero (by simp) ha
  have key := neg_one_pow_card_zeros (by linarith [Real.pi_pos]) hvc.continuousOn hz ha hb
    hfin.toFinset fun s => by simp
  -- the zeros on the circle are the images of those on the interval
  have himg : {z | f (c z) = 0} = Circle.exp '' {s ∈ Icc a (a + 2 * π) | v s = 0} := by
    ext z
    refine ⟨fun hz => ?_, ?_⟩
    · have h1 := toIcoMod_mem_Ico Real.two_pi_pos a (z : ℂ).arg
      have h2 : Circle.exp (toIcoMod Real.two_pi_pos a (z : ℂ).arg) = z :=
        (Circle.periodic_exp.sub_zsmul_eq _).trans (Circle.exp_arg z)
      refine ⟨_, ⟨Ico_subset_Icc_self h1, (hv0 _).2 ?_⟩, h2⟩
      show f (c (Circle.exp _)) = 0
      rw [h2]
      exact hz
    · rintro ⟨s, ⟨-, hs⟩, rfl⟩
      exact (hv0 s).1 hs
  have hinj : InjOn Circle.exp {s ∈ Icc a (a + 2 * π) | v s = 0} :=
    InjOn.mono (fun s hs => mem_Ico.2 ⟨hs.1.1, hs.1.2.lt_of_ne fun e => hb0 (e ▸ hs.2)⟩)
      (Circle.exp_injOn_Ico (a := a) (b := a + 2 * π) (by linarith))
  refine ⟨himg ▸ hfin.image _, ?_⟩
  rw [himg, hinj.ncard_image, ncard_eq_toFinset_card _ hfin]
  exact key

/-- **The value on a closed curve.**  It is the parity of the number of zeros of a twisted function
on the curve, if they are regular. -/
theorem IsTwisted.hasSign {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {ρ : PathTransport Y ℤˣ} {f : Y → ℝ}
    (hf : IsTwisted ρ f) {n : ℕ} {k : Fin n → C(Circle, Y)} (hk : ∀ i, IsEmbedding (k i))
    (hd : Pairwise fun i j => Disjoint (range (k i)) (range (k j)))
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t : ℝ => k i (Circle.exp t))
    (hreg : ∀ i t, IsRegularAlong ρ f (fun t : ℝ => k i (Circle.exp t)) t) :
    HasSign ρ (⋃ i, range (k i)) ((-1) ^ ((⋃ i, range (k i)) ∩ {y | f y = 0}).ncard) := by
  have hsign := fun i => toFun_circleLoop hf (k i) (hc i) (hreg i)
  refine ⟨n, k, hk, hd, rfl, ?_⟩
  rw [Finset.prod_congr rfl fun i _ => (hsign i).2, Finset.prod_pow_eq_pow_sum]
  have hfin : ∀ i, Finite {z | f (k i z) = 0} := fun i => (hsign i).1
  simp only [← Nat.card_coe_set_eq]
  refine congrArg _ ((Nat.card_sigma (β := fun i => {z | f (k i z) = 0})).symm.trans
    (Nat.card_congr (Equiv.ofBijective (fun p => ⟨k p.1 p.2, mem_iUnion.2
      ⟨p.1, mem_range_self _⟩, p.2.2⟩) ⟨?_, ?_⟩)))
  · rintro ⟨i, z, hz⟩ ⟨j, z', hz'⟩ h
    have h1 : k i z = k j z' := congrArg Subtype.val h
    obtain rfl : i = j := by_contra fun hij => disjoint_left.1 (hd hij) (mem_range_self z)
      (h1 ▸ mem_range_self z')
    obtain rfl := (hk i).injective h1
    rfl
  · rintro ⟨y, hyw, hy⟩
    obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hyw
    exact ⟨⟨i, z, hy⟩, rfl⟩

end FurtherProofs.InstantonKnot
