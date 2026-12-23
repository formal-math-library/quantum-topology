/-
The angles on a covering of the closed manifold of a knot.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Abelian.PhaseSystem
import Canon.Lemmas.FurtherProofs.PropertyP.End.Proofs.StandardForm

/-!
# The angles on a covering of the closed manifold of a knot

On the covering of the labels `1` and `waistDual` the two dual functions and the angle of the closed
manifold give three maps to the circle, the second one with its square root.

## Main results

* `FurtherProofs.PropertyP.isPreconnected_angleCover`: the covering of the angles of the three
  maps is connected.
* `FurtherProofs.PropertyP.exists_isAbelianOn_cover`: flat connections are equivalent to abelian
  ones, if every representation of the group of the knot which is trivial on the longitude is
  abelian.
-/

open Set Filter Topology GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior
open InstantonFloer.Closed FarTopology.InstantonClosed.Casson
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

attribute [local instance] finrank_real_complex_fact'

/-- Paths in the covering of the angles. -/
theorem joinedIn_angleCover {M κ X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    [PathConnectedSpace X] {O : Set M} (hO : IsClopen O) {c : κ → M → ℂ} {x₀ : M} {j : X → M}
    (hj : Continuous j) {η : X → κ → ℝ} (hη : Continuous η) {d : κ → ℂ}
    (hd : ∀ k x, c k (j x) = d k * Complex.exp (η x k * Complex.I)) {y : κ → ℝ} {x : X}
    (hx : (y, j x) ∈ angleCover O c x₀) (x' : X) :
    JoinedIn (angleCover O c x₀) (y, j x) (y + (η x' - η x), j x') := by
  have hf : Continuous fun z => (y + (η z - η x), j z) := by fun_prop
  refine ((isPathConnected_range hf).joinedIn _ ⟨x, by simp⟩ _ ⟨x', rfl⟩).mono ?_
  rintro _ ⟨z, rfl⟩
  refine ⟨show z ∈ j ⁻¹' O from (hO.preimage hj).eq_univ ⟨x, hx.1⟩ ▸ mem_univ z, fun k => ?_⟩
  have h := hx.2 k
  simp only [hd] at h ⊢
  simp only [Pi.add_apply, Pi.sub_apply, Complex.ofReal_add, Complex.ofReal_sub, add_mul, sub_mul,
    Complex.exp_add, Complex.exp_sub]
  rw [← mul_assoc, ← h]
  field_simp

/-- Every point of the covering of the angles is joined to one over a given point. -/
theorem exists_joinedIn_angleCover {M W κ : Type*} [TopologicalSpace M] [TopologicalSpace W]
    [PathConnectedSpace W] {π : M → W} (hπ : IsCoveringMap π) {O : Set M} (hO : IsClopen O)
    {c : κ → M → ℂ} (hc : ∀ k, Continuous (c k)) (hc1 : ∀ k x, ‖c k x‖ = 1) {x₀ : M}
    {z : (κ → ℝ) × M} (hz : z ∈ angleCover O c x₀) (p : W) :
    ∃ w ∈ angleCover O c x₀, π w.2 = p ∧ JoinedIn (angleCover O c x₀) z w := by
  have : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  obtain ⟨γ⟩ := PathConnectedSpace.joined (π z.2) p
  obtain ⟨Γ, h2, h3⟩ := hπ.exists_path_lifts γ z.2 γ.source
  choose θ hθ using fun k => exists_angle_path ((hc k).comp Γ.continuous) fun s => hc1 k _
  have h4 := joinedIn_angleCover hO (c := c) (x₀ := x₀) Γ.continuous (η := fun s k => θ k s)
    (d := 1) (by fun_prop)
    (fun k s => (hθ k s).trans (by rw [Circle.coe_exp, Pi.one_apply, one_mul])) (x := 0)
    (y := z.1) (by rwa [h3]) 1
  rw [h3] at h4
  exact ⟨_, h4.target_mem, (congrFun h2 1).trans γ.target, h4⟩

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {a : RootData (Fin 2) (Closed T)}

/-- **Flat connections on the covering are equivalent to abelian ones.** -/
theorem exists_isAbelianOn_cover (h0 : a.toFun 0 = 1) (h1 : a.toFun 1 = waistDual T)
    {o : Manifold.Orientation (𝓡 3) a.Cover} {e : OrientedFrame o} (ht : IsTwist e.toFun pairTwist)
    {ψ : Closed T → ℂ} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ) (hψ1 : ∀ p, ‖ψ p‖ = 1)
    (hψT : ∀ y : piece, ψ ((gluing T).inr y) = torusCoord 0 y.1)
    (hT : T.parallelClass 0 ∈ commutator (FundamentalGroup K.complement (T.basePoint 0)))
    (H : ∀ ρ : FundamentalGroup K.complement (T.basePoint 0) →* unitary ℍ[ℝ],
      ρ (T.parallelClass 0) = 1 → ∀ x y, Commute (ρ x) (ρ y))
    {A : Form a.Cover} (hA : IsConnection (𝓡 3) pairTwist A)
    (hflat : ∀ x i, starCurvature e A i x = 0) (r : ℝ) (O : Set a.Cover) (x₀ : a.Cover) :
    ∃ (B : Form a.Cover) (t : Fin 3 → ℝ), IsConnection (𝓡 3) pairTwist B ∧
      IsGaugeEquivalent e.toFun pairTwist A B ∧
        IsAbelianOn e.toFun O
          ![fun p => narrowDual T r (a.proj p), a.root 1, fun p => ψ (a.proj p)] x₀ B t := by
  obtain ⟨t, -, h⟩ := exists_isGaugeEquivalent_cover h0 h1 ht hψ hψ1 hψT hT H hA hflat r
  have hv := isPhaseSystem_cover h0 hψ hψ1 r
  refine ⟨_, _, hv.isConnection e t ht, h, hv.isAbelianOn ht t O x₀ (n := ![1, 2, 1]) fun k y => ?_⟩
  fin_cases k
  · exact pow_one _
  · exact (RootData.root_sq 1 y).trans (congrFun h1 _)
  · exact pow_one _

variable (h0 : a.toFun 0 = 1)
include h0

/-- The sheets of the covering. -/
theorem isClopen_root_eq_one : IsClopen {p : a.Cover | a.root 0 p = 1} := by
  refine ⟨isClosed_eq (RootData.continuous_root 0) continuous_const, ?_⟩
  have h : {p : a.Cover | a.root 0 p = 1} = {p | a.root 0 p ≠ -1} := by
    ext p
    have h1 : a.root 0 p ^ 2 = 1 := (RootData.root_sq 0 p).trans (congrFun h0 _)
    rcases sq_eq_one_iff.1 h1 with h | h <;> norm_num [h]
  exact h ▸ isOpen_ne_fun (RootData.continuous_root 0) continuous_const

/-- **The covering of the angles is connected.** -/
theorem isPreconnected_angleCover (h1 : a.toFun 1 = waistDual T) {ψ : Closed T → ℂ}
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ) (hψ1 : ∀ p, ‖ψ p‖ = 1)
    (hψT : ∀ y : piece, ψ ((gluing T).inr y) = torusCoord 0 y.1) (r : ℝ) {x₀ : a.Cover}
    (hx₀ : a.root 0 x₀ = 1) :
    IsPreconnected (angleCover {p : a.Cover | a.root 0 p = 1}
      ![fun p => narrowDual T r (a.proj p), a.root 1, fun p => ψ (a.proj p)] x₀) := by
  have hv := isPhaseSystem_cover h0 hψ hψ1 r
  have hO := isClopen_root_eq_one h0
  set O := {p : a.Cover | a.root 0 p = 1}
  set c : Fin 3 → a.Cover → ℂ :=
    ![fun p => narrowDual T r (a.proj p), a.root 1, fun p => ψ (a.proj p)]
  set v : Fin 3 → a.Cover → ℂ := fun k p => ![narrowDual T r, waistDual T, ψ] k (a.proj p)
  let n : Fin 3 → ℕ := ![1, 2, 1]
  have hn : ∀ k, n k ≠ 0 := fun k => by fin_cases k <;> simp [n]
  have hcv : ∀ k p, c k p ^ n k = v k p := fun k p => by
    fin_cases k
    exacts [pow_one _, (RootData.root_sq 1 p).trans (congrFun h1 _), pow_one _]
  have hc : ∀ k, Continuous (c k) := fun k => by
    fin_cases k
    exacts [(hv.contMDiff 0).continuous, RootData.continuous_root 1, (hv.contMDiff 2).continuous]
  have hc1 : ∀ k p, ‖c k p‖ = 1 := fun k p => (pow_eq_one_iff_of_nonneg (norm_nonneg _) (hn k)).1
    (by rw [← norm_pow, hcv, hv.norm_eq_one])
  obtain ⟨g, h, K₁, K₂, φ, R, hco⟩ := exists_isCoordinates_cover h0 h1
  obtain ⟨d, θ₁, θ₂, hθ, hsum⟩ := hco.exists_angles (v := v) hψT (fun _ => rfl) (fun _ => rfl)
    fun _ => rfl
  set p₁ := a.proj (K₁ (0, -1))
  let S : AddSubmonoid (Fin 3 → ℝ) := {
    carrier := {u | ∀ y x, (y, x) ∈ angleCover O c x₀ → a.proj x = p₁ →
      ∃ x', a.proj x' = p₁ ∧ JoinedIn (angleCover O c x₀) (y, x) (y + u, x')}
    zero_mem' := fun y x hx hp => ⟨x, hp, by simpa using JoinedIn.refl hx⟩
    add_mem' := fun {u w} hu hw y x hx hp => by
      obtain ⟨x', hx', h1⟩ := hu y x hx hp
      obtain ⟨x'', hx'', h2⟩ := hw _ x' h1.target_mem hx'
      exact ⟨x'', hx'', by rw [← add_assoc]; exact h1.trans h2⟩ }
  have hS : ∀ {j : ℝ × ℝ → a.Cover} {η : Fin 3 → ℝ × ℝ → ℝ}, Continuous j →
      (∀ k, Continuous (η k)) → (∀ k z, v k (j z) = d k * Circle.exp (η k z)) →
      ∀ z z', a.proj (j z) = p₁ → a.proj (j z') = p₁ →
        (fun k => η k z' / n k - η k z / n k) ∈ S := fun {j η} hj hη hjη z z' hz hz' y x hx hxp => by
    obtain ⟨g, rfl⟩ := RootData.proj_eq_iff.1 (hz.trans hxp.symm)
    have hj' : Continuous fun w => g • j w :=
      (a.isQuotientCoveringMap_proj.continuous_const_smul g).comp hj
    have h3 : ∀ k w, c k (g • j w) * Complex.exp (-((η k w / n k : ℝ) * Complex.I)) =
        c k (g • j z) * Complex.exp (-((η k z / n k : ℝ) * Complex.I)) := fun k w => by
      refine isPreconnected_univ.constant_of_mapsTo (T := {u | u ^ n k = d k})
        (f := fun w => c k (g • j w) * Complex.exp (-((η k w / n k : ℝ) * Complex.I)))
        ((Polynomial.nthRoots (n k) (d k)).toFinset.finite_toSet.subset fun u hu => ?_).isDiscrete
        (by have := (hc k).comp hj'; have := hη k; fun_prop) (fun w _ => ?_) (mem_univ _)
        (mem_univ _)
      · exact Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots (Nat.pos_of_ne_zero (hn k))).2 hu)
      · have h4 : v k (g • j w) = v k (j w) := hv.smul_eq k g (j w)
        have h5 : (n k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hn k)
        show _ ^ _ = _
        rw [mul_pow, hcv, h4, hjη, Circle.coe_exp, ← Complex.exp_nat_mul, mul_assoc,
          ← Complex.exp_add, Complex.ofReal_div, Complex.ofReal_natCast, mul_neg, ← mul_assoc,
          mul_div_cancel₀ _ h5, add_neg_cancel, Complex.exp_zero, mul_one]
    refine ⟨g • j z', hz', joinedIn_angleCover hO hj' (η := fun w k => η k w / n k)
      (d := fun k => c k (g • j z) * Complex.exp (-((η k z / n k : ℝ) * Complex.I)))
      (continuous_pi fun k => (hη k).div_const _) (fun k w => ?_) hx z'⟩
    rw [← h3 k w, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  let u : Fin 3 → Fin 3 → ℝ := fun i k => (Pi.single k 1 : Fin 3 → ℝ) i * (2 * Real.pi) / n k
  have hu' : ∀ {i : Fin 3} {j : ℝ × ℝ → a.Cover} {η : Fin 3 → ℝ × ℝ → ℝ} {z : ℝ × ℝ},
      Continuous j → (∀ k, Continuous (η k)) → (∀ k z, v k (j z) = d k * Circle.exp (η k z)) →
      a.proj (j (0, -1)) = p₁ → a.proj (j z) = p₁ → (∀ k, η k (0, -1) = 0) →
      (∀ t : Fin 3 → ℝ, ∑ k, t k * η k z = t i * (2 * Real.pi)) → u i ∈ S ∧ -u i ∈ S :=
    fun {i j η z} hj hη hjη h3 h4 h5 h6 => by
      have h7 : u i = fun k => η k z / n k - η k (0, -1) / n k := funext fun k => by
        simp only [u, ← h6, h5, zero_div, sub_zero]
        simp [Pi.single_apply]
      refine ⟨h7 ▸ hS hj hη hjη _ _ h3 h4, ?_⟩
      convert hS hj hη hjη _ _ h4 h3 using 1
      rw [h7]
      ext k
      simp
  have hu : ∀ i, u i ∈ S ∧ -u i ∈ S := by
    have e1 := hco.fst_periodic 0 (-1)
    have e2 := hco.fst_add 0 (-1)
    have e3 := hco.snd_add 0 (-1)
    rw [zero_add] at e1
    rw [show (-1 + 4 : ℝ) = 3 by norm_num] at e2
    rw [show (-1 + 2 : ℝ) = 1 by norm_num, ← hco.fst_eq_snd] at e3
    intro i
    fin_cases i
    · exact hu' K₂.continuous (fun k => (hθ k).2.1) (fun k => (hθ k).2.2.2.1)
        (congrArg a.proj (hco.fst_eq_snd 0).symm) ((congrArg a.proj e3).trans rfl)
        (fun k => (hθ k).2.2.2.2.2) fun t => (hsum t).2.2
    · exact hu' K₁.continuous (fun k => (hθ k).1) (fun k => (hθ k).2.2.1) rfl
        ((congrArg a.proj e2).trans rfl) (fun k => (hθ k).2.2.2.2.1) fun t => (hsum t).2.1
    · exact hu' K₁.continuous (fun k => (hθ k).1) (fun k => (hθ k).2.2.1) rfl
        (congrArg a.proj e1) (fun k => (hθ k).2.2.2.2.1) fun t => (hsum t).1
  have := K.pathConnectedSpace_complement_knot
  have := pathConnectedSpace_closed T
  have key : ∀ z ∈ angleCover O c x₀, ∀ w ∈ angleCover O c x₀,
      JoinedIn (angleCover O c x₀) z w := fun z hz w hw => by
    have h3 := a.isQuotientCoveringMap_proj.isCoveringMap
    obtain ⟨⟨y, x⟩, hx, hxp, h4⟩ := exists_joinedIn_angleCover h3 hO hc hc1 hz p₁
    obtain ⟨⟨y', x'⟩, hx', hxp', h5⟩ := exists_joinedIn_angleCover h3 hO hc hc1 hw p₁
    refine h4.trans (JoinedIn.trans ?_ h5.symm)
    have h5 : ∀ k, ∃ m : ℤ, n k * y' k = n k * y k + m * (2 * Real.pi) := fun k => by
      refine Circle.exp_eq_exp.1 (Subtype.ext (mul_left_cancel₀ (hv.ne_zero k x₀) ?_))
      have h6 : ∀ {y x}, (y, x) ∈ angleCover O c x₀ →
          v k x = v k x₀ * (Circle.exp (n k * y k) : ℂ) := fun {y x} hx => by
        rw [← hcv, ← hcv, hx.2 k, mul_pow, Circle.coe_exp, ← Complex.exp_nat_mul, ← mul_assoc]
        push_cast
        rfl
      exact (h6 hx').symm.trans ((congrArg _ (hxp'.trans hxp.symm)).trans (h6 hx))
    choose m hm using h5
    have h6 : y' = y + ∑ i, m i • u i := funext fun k => by
      have h7 : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hn k)
      refine mul_left_cancel₀ h7 ((hm k).trans ?_)
      rw [Pi.add_apply, Finset.sum_apply, mul_add, Finset.mul_sum, Finset.sum_eq_single k
        (fun i _ hi => by simp [u, hi]) (by simp), Pi.smul_apply, zsmul_eq_mul]
      simp only [u, Pi.single_eq_same]
      field_simp
    have h7 : ∑ i, m i • u i ∈ S := S.sum_mem fun i _ => by
      obtain ⟨N, h | h⟩ := (m i).eq_nat_or_neg
      · simpa [h] using S.nsmul_mem (hu i).1 N
      · simpa [h] using S.nsmul_mem (hu i).2 N
    obtain ⟨x'', hx'', h8⟩ := h7 y x hx hxp
    rw [← h6] at h8
    rwa [show x'' = x' from RootData.Cover.ext (hx''.trans hxp'.symm) fun i => ?_] at h8
    fin_cases i
    · exact h8.target_mem.1.trans hx'.1.symm
    · exact (h8.target_mem.2 1).trans (hx'.2 1).symm
  have h2 : IsPathConnected (angleCover O c x₀) :=
    isPathConnected_iff.2 ⟨⟨(0, x₀), hx₀, fun i => by simp⟩, key⟩
  exact h2.isConnected.isPreconnected

end FurtherProofs.PropertyP

end
