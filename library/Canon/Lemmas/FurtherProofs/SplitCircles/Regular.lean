/-
The critical connections of an orbifold with split circles are non-degenerate.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CriticalKernel
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Coclosed
import Canon.Lemmas.FurtherProofs.SplitCircles.Flat
import Canon.Lemmas.FurtherProofs.SplitCircles.HolonomyDerivative
import Canon.Lemmas.FurtherProofs.SplitCircles.Irreducible
import Canon.Lemmas.FurtherProofs.SplitCircles.Isolated
import Canon.Lemmas.FurtherProofs.SplitCircles.Sections

/-!
# Non-degenerate critical connections

Let an orbifold have split coordinates off two circles, and let a Chern-Simons function be perturbed
by the holonomies through the discs.  Its critical connections are flat and non-degenerate.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.eq_zero_of_hessian_eq_zero`: the kernel of the
  Hessian, where some discs may have no weight.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.isRegular`: critical connections are
  non-degenerate.
-/

open scoped Manifold Quaternion
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace SplitCircles
open RegularPart (val)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [CompactSpace X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {q : ℝ × ℝ × ℝ → RegularPart I X} {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- The transport along the first angle does not depend on the value of a frame at the start. -/
private theorem mul_holonomy_mul {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]} {w : ℝ × ℝ × ℝ → ℍ[ℝ]}
    (hw : IsFrame A w) {x : ℝ × ℝ} {u : ℝ → ℍ[ℝ]}
    (hu : ∀ {t}, t ∈ Icc 0 (2 * Real.pi) → w (t, x) = u t * w (0, x)) {t : ℝ}
    (ht : t ∈ Icc 0 (2 * Real.pi)) (a : ℝ → ℍ[ℝ]) :
    w (t, x) * (holonomy w x * ∫ s in 0..2 * Real.pi, star (w (s, x)) * a s * w (s, x)) *
      star (w (t, x)) =
        u t * (u (2 * Real.pi) * ∫ s in 0..2 * Real.pi, star (u s) * a s * u s) * star (u t) := by
  have h0 := left_mem_Icc.2 Real.two_pi_pos.le
  have h1 := hw.mul_star_self h0 x
  have h2 (q : ℍ[ℝ]) : w (0, x) * (star (w (0, x)) * q) = q := by rw [← mul_assoc, h1, one_mul]
  have h3 : ∫ s in 0..2 * Real.pi, star (w (s, x)) * a s * w (s, x) =
      star (w (0, x)) * (∫ s in 0..2 * Real.pi, star (u s) * a s * u s) * w (0, x) := by
    rw [← conjEquiv_apply (hw.star_mul_self h0 x) h1,
      intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ← ContinuousLinearEquiv.integral_comp_comm]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [conjEquiv_apply, hu (Ioc_subset_Icc_self hs), star_mul]
    simp only [mul_assoc]
  rw [h3, holonomy, hu ht, hu (right_mem_Icc.2 Real.two_pi_pos.le), star_mul]
  simp only [mul_assoc, h2]

/-- **The critical connections are irreducible**: imaginary parallel sections vanish. -/
theorem QuaternionBundle.IsSplit.eq_zero_of_covForm_eq_zero {D : Set (ℝ × ℝ)}
    (h : F.IsSplit D q U) (hD : IsOpen D) (hD' : ∀ y z, (y + 2 * Real.pi, z) ∈ D ↔ (y, z) ∈ D)
    {x : ℝ × ℝ} (hx : x ∉ closure D) {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A)
    {w : ℝ × ℝ × ℝ → ℍ[ℝ]} (hw : IsFlatFrame D (T.onRegular.pullForm q U (A ∘ val)) w)
    {ξ : X → ℍ[ℝ]} (hξ : F.IsSmooth ξ) (hξ0 : ∀ x, (ξ x).re = 0) (h0 : F.covForm A ξ = 0) :
    ξ = 0 := by
  have hF := F.isBelow_onRegular
  have hξ' := hF.isSmooth_comp hξ
  have hg := h.isTwisted hD hD' hξ'
  have h1 : F.onRegular.covForm (A ∘ val) (ξ ∘ val) = 0 := funext fun x =>
    (PiLp.ext fun i => congrArg (· + ⁅A (val x) i, ξ (val x)⁆)
      (hF.deriv_comp (hξ.isSmoothAt _).isDiffAt i)).trans (congrFun h0 (val x))
  have h2 : Intertwines slab (T.onRegular.pullForm q U (A ∘ val))
      (T.onRegular.pullForm q U (A ∘ val)) fun p => U p ((ξ ∘ val) (q p)) := fun p hp => by
    have hp' : p ∈ wide D := .inl hp
    refine ⟨(hg.contDiffOn.contDiffAt (h.isOpen.mem_nhds hp')).differentiableAt (by simp),
      fun v => ?_⟩
    have h3 := h.pullForm_covForm hp' (u := ξ ∘ val) (A ∘ val) v
    have h4 : T.onRegular.pullForm q U 0 p v = 0 := (congrArg (U p) ((T.onRegular.value_apply _ _
      _).trans (Finset.sum_eq_zero fun i _ => smul_zero _))).trans (map_zero _)
    rw [h1, h4, (h.isSmoothAt hp' hg.contDiffOn (.of_forall fun _ => rfl)).2 v, Ring.lie_def] at h3
    rw [eq_neg_of_add_eq_zero_left h3.symm, neg_sub]
  have h3 (x : RegularPart I X) : ξ (val x) = 0 := by
    obtain ⟨p, hp, rfl⟩ := h.exists_eq x
    refine (U p).map_eq_zero_iff.1 (hw.eq_zero hD hx (fun p hp v => ?_) hg (fun p hp => ?_) h2 hp)
    · exact (h.isConnection hD hD' hA).re (.inl hp) v
    · exact (InstantonKnot.re_apply_of_map_mul (h.map_mul · · (.inl hp)) _).trans (hξ0 _)
  refine (isOpenQuotientMap_proj I X).surjective.injective_comp_right ?_
  refine InstantonKnot.MetricBundle.IsSmooth.eq_of_dense hξ
    InstantonKnot.MetricBundle.isSmooth_zero dense_regular fun y hy => h3 (RegularPart.below y hy)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] {S : SliceTerm F}

/-- **The Hessian on a one-form**, in split coordinates. -/
theorem QuaternionBundle.IsSplit.pullArea_hessian {D : Set (ℝ × ℝ)} (h : F.IsSplit D q U)
    {A a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A) (ha : F.IsConnection a)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ wide D) (u v : ℝ × ℝ × ℝ) :
    T.onRegular.pullArea q U ((fun x => (S.hessian hA (formPair ha) x).1.snd) ∘ val) p u v =
      curvatureDeriv (T.onRegular.pullForm q U (A ∘ val)) (T.onRegular.pullForm q U (a ∘ val)) p
        u v + T.onRegular.pullArea q U (S.deriv A a ∘ val) p u v := by
  rw [h.curvatureDeriv_pullForm ha.comp_val hp]
  simp only [InstantonKnot.MetricFrame.pullArea, ← map_add, ← Finset.sum_add_distrib, ← smul_add]
  refine congrArg (U p) (Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_)
  have h1 (i : Fin 3) : F.onRegular.forms.deriv i (a ∘ val) (q p) = F.forms.deriv i a (val (q p)) :=
    F.isBelow_onRegular.forms.deriv_comp (ha.1.isDiffAt _) i
  refine (S.hessian_formPair_snd hA ha (val (q p)) i).trans (congrArg (· + _) ?_)
  rw [covExtDeriv, MetricBundle.extDeriv, ← h1, ← h1]
  rfl

variable [T2Space X] [CompactSpace (Cover I X)] {K : Set ℝ} {r R : ℝ} {ψ : ℝ × ℝ → ℝ}
  (hK : IsRow K r R) (h : F.IsSplit (discs K r) q U)
  (ht : InstantonKnot.IsThin T.cover (regular : Set (Cover I X))ᶜ) (hS : S.IsDiscTerm q U ψ)
include hK h ht hS

/-- **The kernel at a critical connection.**  In a parallel frame the periods of its one-forms in
the discs have no part in the direction of `i`.  A pair in the kernel is zero if the periods vanish
in the discs where the integral of the weight is zero. -/
theorem QuaternionBundle.IsSplit.eq_zero_of_hessian_eq_zero (hψD : tsupport ψ ⊆ discs K r)
    {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : S.IsCritical A) {w : ℝ × ℝ × ℝ → ℍ[ℝ]}
    (hw : IsFlatFrame (discs K r) (T.onRegular.pullForm q U (A ∘ val)) w)
    (hs : ∀ c ∈ K, ∃ s : ℤˣ, ∀ x ∈ disc c r, holonomy w x = ((s : ℤ) : ℍ[ℝ]))
    {u : SmoothSection F.imaginaryPairs} (hu : S.hessian hA.1 u = 0) :
    let η (x : ℝ × ℝ) := ∫ t in 0..2 * Real.pi,
      inFrame w (T.onRegular.pullForm q U ((fun x => (u x).1.snd) ∘ val)) (t, x) (1, 0)
    (∀ x ∈ discs K r, (η x).re = 0 ∧ (η x).imI = 0) ∧
      ((∀ c ∈ K, ∫ x in disc c r, ψ x = 0 → ∃ x ∈ disc c r, η x = 0) → u = 0) := by
  intro η
  obtain ⟨h1, h2⟩ := hA.covForm_eq_zero hu
  have ha := isConnection_snd u
  set ξ : X → ℍ[ℝ] := fun x => (u x).1.fst
  set a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := fun x => (u x).1.snd
  have hD := isOpen_discs K r
  have hD' (y z : ℝ) := hK.add_mem_discs_iff (y := y) (z := z)
  have hc := h.isCritical hK hS hψD hA
  have hdiv (x : X) : F.divergence a x + ∑ i, ⁅A x i, a x i⁆ = 0 :=
    (S.hessian_formPair_fst hA.1 ha x).symm.trans
      (congrArg (fun w : SmoothSection F.imaginaryPairs => (w x).1.fst) h2)
  have hcd {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) (u v : ℝ × ℝ × ℝ) :
      curvatureDeriv (T.onRegular.pullForm q U (A ∘ val)) (T.onRegular.pullForm q U (a ∘ val)) p u v
        = -T.onRegular.pullArea q U (S.deriv A a ∘ val) p u v := by
    refine eq_neg_of_add_eq_zero_left ((h.pullArea_hessian hA.1 ha (.inl hp) u v).symm.trans ?_)
    rw [h2]
    refine (U p).map_eq_zero_iff.2 (Finset.sum_eq_zero fun i _ => smul_zero _)
  have h3 {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) :
      curvatureDeriv (T.onRegular.pullForm q U (A ∘ val)) (T.onRegular.pullForm q U (a ∘ val)) p
        (0, 1, 0) (0, 0, 1) = -(ψ p.2 • (w p * (holonomy w p.2 * η p.2) * star (w p))) := by
    have h4 := (h.pullArea_deriv hK hS hψD hA.1 ha hp.1 p.2).2
    set v := angleTransport (T.onRegular.pullForm q U (A ∘ val)) p.2
    have hv {t : ℝ} (hx : p.2 ∈ discs K r) (ht : t ∈ Icc 0 (2 * Real.pi)) :
        w (t, p.2) = v t * w (0, p.2) := hw.eq_angleTransport_mul hc.toIsConnection hD hx ht
    refine (hcd hp _ _).trans (congrArg Neg.neg ((h4 fun hx => ?_).trans ?_))
    · obtain ⟨c, hcK, hx'⟩ := mem_iUnion₂.1 hx
      obtain ⟨s, hs⟩ := hs c hcK
      rw [← mul_one (v _), ← hw.mul_star_self (left_mem_Icc.2 Real.two_pi_pos.le) p.2, ← mul_assoc,
        ← hv hx (right_mem_Icc.2 Real.two_pi_pos.le), hw.eq_mul_holonomy, hs p.2 hx']
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp [Quaternion.self_mul_star]
    · by_cases hx : p.2 ∈ discs K r
      · exact congrArg (ψ p.2 • ·)
          (mul_holonomy_mul hw.toIsFrame (hv hx) (Ioo_subset_Icc_self hp.1) _).symm
      · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hψD h), zero_smul, zero_smul]
  refine (hw.exists_isTwisted hK hψD hc.toIsConnection (h.isConnection hD hD' ha) hs
    (fun p hp v => (hcd hp _ _).trans (neg_eq_zero.2
      ((h.pullArea_deriv hK hS hψD hA.1 ha hp.1 p.2).1 v))) fun p hp => h3 hp).imp_right
        fun h5 hη => ?_
  obtain ⟨f, hf, -, hfd⟩ := h5 hη
  obtain ⟨φ, hφ, hφf, hφd⟩ := h.exists_isSmooth hD hD' hf
  have h3 : a = 0 := eq_zero_of_covForm_eq ht hA.1.1 ha.1 hdiv hφ fun x => PiLp.ext fun i => by
    obtain ⟨p, hp, rfl⟩ := h.exists_eq x
    obtain ⟨v, hv⟩ := h.exists_pullForm_eq hp i
    apply (U p).injective
    rw [← hv, h.pullForm_covForm hp, hφd p hp, hφf p hp, Ring.lie_def, ← hfd p hp]
    exact hv (a ∘ val)
  have hx : (0, r + 1) ∉ closure (discs K r) := hK.notMem_closure.2 fun c _ => by
    nlinarith [sq_nonneg (0 - c), hK.pos]
  have h4 : ξ = 0 := h.eq_zero_of_covForm_eq_zero hD hD' hx hA.1 hw
    (QuaternionBundle.isSmooth_imaginaryPairs.1 u.isSmooth).1 (fun x => (u x).2.1) h1
  refine DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
  · exact congrFun h4 x
  · exact congrFun h3 x

/-- **The critical connections are non-degenerate.** -/
theorem QuaternionBundle.IsSplit.isRegular (hψ : Continuous ψ) (hψD : tsupport ψ ⊆ discs K r)
    (hψ0 : ∀ c ∈ K, ∫ x in disc c r, ψ x ≠ 0 ∧ |∫ x in disc c r, ψ x| < Real.pi) :
    S.IsRegular := by
  intro A hA u hu
  obtain ⟨w, hw, hs⟩ := (h.isCritical hK hS hψD hA).exists_isFlatFrame hK hψ hψD
    (fun c hc => (hψ0 c hc).1) fun c hc => (hψ0 c hc).2
  exact (h.eq_zero_of_hessian_eq_zero hK ht hS hψD hA hw hs hu).2 fun c hc h0 =>
    ((hψ0 c hc).1 h0).elim

end FurtherProofs.Orbifold
