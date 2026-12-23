/-
The standard form of flat connections on a covering of the closed manifold of a knot.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.AbelianForm
import Canon.Lemmas.FurtherProofs.PropertyP.End.Proofs.Equivalence
import Canon.Lemmas.FurtherProofs.PropertyP.End.Proofs.RootCover
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.WaistCurve

/-!
# The standard form of flat connections

Let every representation of the group of a knot which is trivial on the longitude be abelian, and
let a covering of the closed manifold of the knot be trivial on the meridian, with a square root of
minus one which is twisted by its group.  Then the holonomies of a flat twisted connection round the
meridian and along the two circles of the torus part commute, and the connection is equivalent to an
abelian form of the three dual functions.

## Main results

* `FurtherProofs.PropertyP.IsCoordinates.commute_of_forall`: the holonomies commute.
* `FurtherProofs.PropertyP.IsPhaseSystem.exists_isGaugeEquivalent`: the standard form.
* `FurtherProofs.PropertyP.isPhaseSystem_cover`,
  `FurtherProofs.PropertyP.exists_isGaugeEquivalent_cover`,
  `FurtherProofs.PropertyP.exists_chernSimons_eq_cover`: the covering of the labels `1` and
  `waistDual`.
-/

open Set Filter Topology GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior
open InstantonFloer.Closed FarTopology.InstantonClosed.Casson
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

attribute [local instance] finrank_real_complex_fact'

/-- The angle of the collapsed coordinate along the circle. -/
theorem exists_angle_waist : ∃ θ : ℝ → ℝ, Continuous θ ∧ θ (-1) = 0 ∧ θ 3 = 2 * Real.pi ∧
    ∀ s : ℝ, waist (Circle.exp (Real.pi / 2 * s)) = Circle.exp (θ s) := by
  obtain ⟨θ, hθ, h1, h2⟩ := hasDegree_waist
  have h3 : ∀ s : ℝ, waist (Circle.exp (Real.pi / 2 * s)) =
      (Circle.exp (2 * Real.pi * θ (s / 4)) : ℂ) := fun s => by
    rw [show Real.pi / 2 * s = 2 * Real.pi * (s / 4) by ring, Circle.coe_exp (2 * Real.pi * θ _)]
    refine (h2 (s / 4)).trans ?_
    push_cast
    rfl
  have h4 : Circle.exp (2 * Real.pi * θ (-1 / 4)) = 1 := Subtype.ext (by
    rw [← h3]
    refine waist_of_re_nonneg ?_
    rw [mul_neg_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      Real.cos_pi_div_two])
  refine ⟨fun s => 2 * Real.pi * θ (s / 4) - 2 * Real.pi * θ (-1 / 4), by fun_prop, sub_self _, ?_,
    fun s => by rw [Circle.exp_sub, h4, div_one, h3]⟩
  have h5 := h1 (-1 / 4)
  rw [show (-1 / 4 + 1 : ℝ) = 3 / 4 by norm_num] at h5
  simp only [h5]
  push_cast
  ring

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

variable {N : Type} [TopologicalSpace N] {G : Type*} [Group G] [MulAction G N] {π : N → Closed T}
  {g h : G} {K₁ K₂ : C(ℝ × ℝ, N)} {φ : C(ℝ × EuclideanSpace ℝ (Fin 2), N)} {R : C(K.complement, N)}

/-- The angles of the dual functions along the coordinates of a covering. -/
theorem IsCoordinates.exists_angles (hco : IsCoordinates T π g h K₁ K₂ φ R) {r : ℝ}
    {ψ : Closed T → ℂ} (hψ : ∀ y : piece, ψ ((gluing T).inr y) = torusCoord 0 y.1)
    {v : Fin 3 → N → ℂ} (h0 : ∀ x, v 0 x = narrowDual T r (π x))
    (h1 : ∀ x, v 1 x = waistDual T (π x)) (h2 : ∀ x, v 2 x = ψ (π x)) :
    ∃ (c : Fin 3 → ℂ) (θ₁ θ₂ : Fin 3 → ℝ × ℝ → ℝ), (∀ k, Continuous (θ₁ k) ∧ Continuous (θ₂ k) ∧
      (∀ z, v k (K₁ z) = c k * Circle.exp (θ₁ k z)) ∧
      (∀ z, v k (K₂ z) = c k * Circle.exp (θ₂ k z)) ∧ θ₁ k (0, -1) = 0 ∧ θ₂ k (0, -1) = 0) ∧
      ∀ t : Fin 3 → ℝ, ∑ k, t k * θ₁ k (2 * Real.pi, -1) = t 2 * (2 * Real.pi) ∧
        ∑ k, t k * θ₁ k (0, 3) = t 1 * (2 * Real.pi) ∧
        ∑ k, t k * θ₂ k (0, 1) = t 0 * (2 * Real.pi) := by
  obtain ⟨θ, hθ, hθ0, hθ1, hw⟩ := exists_angle_waist
  have hd : ∀ {p : ℝ} {z : ℂ} {x : N}, π x = side T (squareInTorus (Circle.exp p) z) →
      z.im = -1 ∨ Real.cos (Real.pi / 2 * z.re) ≤ 0 →
      v 0 x = -narrow r (-(Circle.exp (Real.pi * z.im) : ℂ)) ∧ v 1 x = Circle.exp (θ z.re) ∧
        v 2 x = Circle.exp p := fun {p z x} hx hz => by
    have h3 : squareInTorus (Circle.exp p) z ∈ piece := hz.elim
      (fun h => squareInTorus_mem_piece_of_im _ (Or.inl h)) (squareInTorus_mem_piece_of_re _)
    have h4 := dual_side T h3 (squareInTorus_notMem_openSquare hz)
    refine ⟨?_, ?_, ?_⟩
    · rw [h0, narrowDual, hx, h4.2]
    · rw [h1, hx, h4.1, hw]
    · rw [h2, hx, side_of_mem T h3, hψ]
      exact congrArg (fun c : Circle => (c : ℂ)) (torusCoord_zero _ _ _)
  have hn : narrowAngle r 1 = 0 :=
    (narrowAngle_eventuallyEq (z := 1) (by simp) (by simp)).eq_of_nhds
  refine ⟨![-1, 1, 1], ![fun _ => 0, fun z => θ z.2, fun z => z.1],
    ![fun z => narrowAngle r (-(Circle.exp (Real.pi * z.2) : ℂ)) + Real.pi * z.2 + Real.pi,
      fun _ => 0, fun z => z.1], fun k => ?_, fun t => ?_⟩
  · fin_cases k
    · refine ⟨continuous_const, ?_, fun z => ?_, fun z => ?_, rfl, ?_⟩
      · exact ((contDiff_narrowAngle.continuous.comp (by fun_prop)).add (by fun_prop)).add
          continuous_const
      · refine (hd (hco.map_fst z.1 z.2) (Or.inl rfl)).1.trans ?_
        simp [narrow, hn]
      · refine (hd (hco.map_snd z.1 z.2) (Or.inr (by simp))).1.trans ?_
        simp [narrow]
      · simp [hn]
    · refine ⟨hθ.comp continuous_snd, continuous_const, fun z => ?_, fun z => ?_, hθ0, rfl⟩
      · exact (hd (hco.map_fst z.1 z.2) (Or.inl rfl)).2.1.trans (one_mul _).symm
      · refine (hd (hco.map_snd z.1 z.2) (Or.inr (by simp))).2.1.trans ?_
        simp [hθ0]
    · exact ⟨continuous_fst, continuous_fst,
        fun z => (hd (hco.map_fst z.1 z.2) (Or.inl rfl)).2.2.trans (one_mul _).symm,
        fun z => (hd (hco.map_snd z.1 z.2) (Or.inr (by simp))).2.2.trans (one_mul _).symm, rfl, rfl⟩
  · simp [Fin.sum_univ_three, hθ0, hθ1, hn, two_mul]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o} {A : Form N} {q : G → ℍ[ℝ]}

/-- The holonomies of a flat connection round the meridian and along the two circles commute, if
every representation of the group of the knot which is trivial on the longitude is abelian. -/
theorem IsCoordinates.commute_of_forall (hco : IsCoordinates T π g h K₁ K₂ φ R)
    (ht : IsTwist e.toFun q) {u : G → unitary ℍ[ℝ]} (hu : ∀ g, (u g : ℍ[ℝ]) = q g)
    (huu : Commute (u g) (u h))
    (hT : T.parallelClass 0 ∈ commutator (FundamentalGroup K.complement (T.basePoint 0)))
    (H : ∀ ρ : FundamentalGroup K.complement (T.basePoint 0) →* unitary ℍ[ℝ],
      ρ (T.parallelClass 0) = 1 → ∀ x y, Commute (ρ x) (ρ y))
    (hA : IsConnection (𝓡 3) q A) (hflat : ∀ x a, starCurvature e A a x = 0)
    {w₁ w₂ : ℝ × ℝ → unitary ℍ[ℝ]} (hw₁ : IsTransportPotential e A K₁ w₁)
    (hw₂ : IsTransportPotential e A K₂ w₂) (w10 : w₁ (0, -1) = 1) (w20 : w₂ (0, -1) = 1) :
    (∀ x ∈ ({w₁ (2 * Real.pi, -1), w₁ (0, 3) * u g, w₂ (0, 1) * u h} : Set (unitary ℍ[ℝ])),
      ∀ y ∈ ({w₁ (2 * Real.pi, -1), w₁ (0, 3) * u g, w₂ (0, 1) * u h} : Set (unitary ℍ[ℝ])),
      Commute x y) ∧
    ∀ σ : PathTransport K.complement (unitary ℍ[ℝ]), IsFlatTransport e A R σ →
      ∀ x y, Commute (σ.holonomyHom (T.basePoint 0) x) (σ.holonomyHom (T.basePoint 0) y) := by
  have hA' : InstantonFloer.Closed.IsConnection A := fun a => ⟨(hA a).1, (hA a).2.1⟩
  have hall : ∀ x, x ∈ flatPart e A := fun x => Eventually.of_forall fun y => hflat y
  obtain ⟨w, hw, w0⟩ := exists_isTransportPotential hA'
    (R.continuous.comp (peripheral T).continuous) (fun z => hall _) (0, -(3 * Real.pi / 4))
  obtain ⟨c1, c2⟩ := hco.commute ht hA (fun z => hall _) (fun z => hall _) hw₁ hw₂ w10 w20 (hu g)
    (hu h)
  have hl := hco.longitude_eq ht hu hA hflat hw₁ hw₂ hw w10 w20 w0
  have h1 : (u h)⁻¹ * (u g)⁻¹ * u h * u g = 1 := by
    rw [mul_assoc ((u h)⁻¹ * _), ← huu.eq]
    group
  rw [h1, mul_one] at hl
  have hρ : ∀ σ : PathTransport K.complement (unitary ℍ[ℝ]), IsFlatTransport e A R σ →
      σ.holonomyHom (T.basePoint 0) (T.parallelClass 0) =
        (w (0, 0))⁻¹ * (w (0, 5 * Real.pi / 4))⁻¹ * w (0, 0) := fun σ hσ =>
    (hco.holonomyHom_eq hA' (fun z => hall _) (fun z => hall _) hw₁ hw w10 w0 hσ).2
  have h2 : Commute (w₁ (0, 3) * u g) (w₂ (0, 1) * u h) := by
    by_cases hm : w₁ (2 * Real.pi, -1) ∈ Subgroup.center (unitary ℍ[ℝ])
    · obtain ⟨σ, hσ⟩ := exists_isFlatTransport_of_flat hA' R.continuous fun z => hall (R z)
      have h4 := hρ σ hσ
      rw [eq_one_of_mem_center (hco.holonomyHom_mem_center hA' hflat hw₁ w10 hm hσ) hT, eq_comm,
        mul_assoc, inv_mul_eq_one, right_eq_mul, inv_eq_one, hl, mul_inv_eq_one,
        mul_inv_eq_iff_eq_mul] at h4
      exact h4
    · exact commute_of_notMem_center hm c1.symm c2.symm
  refine ⟨?_, fun σ hσ => H _ ?_⟩
  · simp only [mem_insert_iff, mem_singleton_iff]
    rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl)
    exacts [.refl _, c1, c2, c1.symm, .refl _, h2, c2.symm, h2.symm, .refl _]
  · rw [hρ σ hσ, hl, h2.eq]
    group

/-- **The standard form of flat connections.**  Let a covering of the closed manifold of a knot be
trivial on the meridian, and let every representation of the group of the knot which is trivial on
the longitude be abelian.  Then every flat twisted connection is equivalent to an abelian form of
the three dual functions. -/
theorem IsPhaseSystem.exists_isGaugeEquivalent [T2Space N] {κ : N → ℍ[ℝ]} {v : Fin 3 → N → ℂ}
    (hv : IsPhaseSystem q κ v) {r : ℝ} {ψ : Closed T → ℂ} (h0 : ∀ x, v 0 x = narrowDual T r (π x))
    (h1 : ∀ x, v 1 x = waistDual T (π x)) (h2 : ∀ x, v 2 x = ψ (π x))
    (hψ : ∀ y : piece, ψ ((gluing T).inr y) = torusCoord 0 y.1) (hp : IsQuotientCoveringMap π G)
    (hco : IsCoordinates T π g h K₁ K₂ φ R) (ht : IsTwist e.toFun q)
    (hT : T.parallelClass 0 ∈ commutator (FundamentalGroup K.complement (T.basePoint 0)))
    (H : ∀ ρ : FundamentalGroup K.complement (T.basePoint 0) →* unitary ℍ[ℝ],
      ρ (T.parallelClass 0) = 1 → ∀ x y, Commute (ρ x) (ρ y))
    (hA : IsConnection (𝓡 3) q A) (hflat : ∀ x a, starCurvature e A a x = 0) :
    ∃ t : Fin 3 → ℝ, (∀ k, t k ∈ Ico (0 : ℝ) 1) ∧
      IsGaugeEquivalent e.toFun q A (abelianForm e κ v t) := by
  have hA' : InstantonFloer.Closed.IsConnection A := fun a => ⟨(hA a).1, (hA a).2.1⟩
  have hall : ∀ x, x ∈ flatPart e A := fun x => Eventually.of_forall fun y => hflat y
  obtain ⟨u, hu⟩ := exists_unitary_eq (M := G) ht.norm_eq_one
  obtain ⟨w₁, hw₁, w10⟩ := exists_isTransportPotential hA' K₁.continuous (fun z => hall _) (0, -1)
  obtain ⟨w₂, hw₂, w20⟩ := exists_isTransportPotential hA' K₂.continuous (fun z => hall _) (0, -1)
  have hk := hv.mul_self (K₁ (0, -1))
  have k1 := fun z => hv.apply_eq K₁.continuous z (0, -1)
  have k2 := fun z => (hv.apply_eq K₂.continuous z (0, -1)).trans
    (congrArg κ (hco.fst_eq_snd 0).symm)
  set κ₀ := κ (K₁ (0, -1))
  have hku : ∀ (k : G) x, κ (k • x) = κ₀ → κ x = κ₀ → (u k : ℍ[ℝ]) * κ₀ = κ₀ * u k :=
    fun k x h3 h4 => by
      have h5 := hv.isTwisted k x
      rw [h3, h4, eq_mul_inv_iff_mul_eq₀ (ht.ne_zero k), ← hu] at h5
      exact h5.symm
  obtain ⟨a, -, ha⟩ := exists_circleUnit_exp hk
    (hku g (K₁ (0, -1)) (by rw [← hco.fst_add]; exact k1 _) (k1 _))
  obtain ⟨b, -, hb⟩ := exists_circleUnit_exp hk
    (hku h (K₂ (0, -1)) (by rw [← hco.snd_add]; exact k2 _) (k2 _))
  have huu : Commute (u g) (u h) := by
    rw [← ha, ← hb]
    exact (Commute.all _ _).map _
  obtain ⟨hS, hab⟩ := hco.commute_of_forall ht hu huu hT H hA hflat hw₁ hw₂ w10 w20
  obtain ⟨c, hc⟩ := exists_conj_circleUnit hk hS
  obtain ⟨s₂, -, hs₂⟩ := hc (w₁ (2 * Real.pi, -1)) (by simp)
  obtain ⟨s₁, -, hs₁⟩ := hc (w₁ (0, 3) * u g) (by simp)
  obtain ⟨s₀, -, hs₀⟩ := hc (w₂ (0, 1) * u h) (by simp)
  have hr : ∀ s : ℝ, ∃ t ∈ Ico (0 : ℝ) 1, Circle.exp (t * (2 * Real.pi)) = Circle.exp s :=
    fun s => by
      obtain ⟨r, hr, hrs⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos s
      exact ⟨r / (2 * Real.pi), ⟨div_nonneg hr.1 Real.two_pi_pos.le,
        (div_lt_one Real.two_pi_pos).2 hr.2⟩, by rw [hrs, div_mul_cancel₀ _ Real.two_pi_pos.ne']⟩
  obtain ⟨t₀, ht₀, ht₀'⟩ := hr (s₀ - b)
  obtain ⟨t₁, ht₁, ht₁'⟩ := hr (s₁ - a)
  obtain ⟨t₂, ht₂, ht₂'⟩ := hr s₂
  obtain ⟨d, θ₁, θ₂, hθ, hsum⟩ := hco.exists_angles hψ h0 h1 h2
  set t : Fin 3 → ℝ := ![t₀, t₁, t₂]
  obtain ⟨e₂, e₁, e₀⟩ := hsum t
  have hv₁ := hv.isTransportPotential e t ht K₁.continuous hk k1 (fun k => (hθ k).1)
    fun k => (hθ k).2.2.1
  have hv₂ := hv.isTransportPotential e t ht K₂.continuous hk k2 (fun k => (hθ k).2.1)
    fun k => (hθ k).2.2.2.1
  refine ⟨t, fun k => by fin_cases k <;> assumption, hco.isGaugeEquivalent hp ht hu hA
    (hv.isConnection e t ht) hflat (fun x a => hv.starCurvature_eq_zero e t a x) hw₁ hw₂ hv₁ hv₂ w10
    w20 ?_ ?_ (c := c) ?_ ?_ ?_ hab fun σ hσ => hv.commute_holonomyHom e t ht R.continuous hσ⟩
  · simp [(hθ _).2.2.2.2.1]
  · simp [(hθ _).2.2.2.2.2]
  · rw [hs₂, e₂]
    exact congrArg (fun z => c * circleUnit hk z) ht₂'.symm
  · rw [hs₁, e₁, ← ha, ← map_mul]
    exact congrArg (fun z => c * circleUnit hk z)
      (by rw [← sub_add_cancel s₁ a, Circle.exp_add, ← ht₁']; simp [t])
  · rw [hs₀, e₀, ← hb, ← map_mul]
    exact congrArg (fun z => c * circleUnit hk z)
      (by rw [← sub_add_cancel s₀ b, Circle.exp_add, ← ht₀']; simp [t])

section Cover

variable {a : RootData (Fin 2) (Closed T)} (h0 : a.toFun 0 = 1)
include h0

/-- On the covering of the labels `1` and `waistDual` the root of `1` times `unitJ` is twisted. -/
theorem isPhaseSystem_cover {ψ : Closed T → ℂ} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ)
    (hψ1 : ∀ p, ‖ψ p‖ = 1) (r : ℝ) :
    IsPhaseSystem pairTwist (fun p : a.Cover => (a.root 0 p).re • unitJ)
      fun k p => ![narrowDual T r, waistDual T, ψ] k (a.proj p) := by
  have hr : ∀ p, a.root 0 p = 1 ∨ a.root 0 p = -1 := fun p => by
    have h := RootData.root_sq 0 p
    rw [h0, Pi.one_apply] at h
    exact sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans (one_pow 2).symm)
  refine ⟨fun p => ?_, (IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_, fun g p => ?_,
    fun k => ?_, fun k p => ?_, fun k g p => rfl⟩
  · rcases hr p with h | h <;> simp [h, unitJ_mul_self]
  · filter_upwards [(RootData.continuous_root 0).continuousAt.eventually
      (Metric.ball_mem_nhds (a.root 0 p) one_pos)] with y hy
    have h2 : a.root 0 y = a.root 0 p := by
      rw [dist_eq_norm] at hy
      rcases hr p with h | h <;> rcases hr y with h' | h' <;> rw [h, h'] at hy ⊢ <;> norm_num at hy
    rw [h2]
  · rw [eq_mul_inv_iff_mul_eq₀ (norm_ne_zero_iff.1 (by rw [norm_pairTwist]; exact one_ne_zero)),
      RootData.root_smul]
    have h1 : unitJ * (unitI * unitJ) = -(unitI * unitJ * unitJ) := by
      rw [← mul_assoc, unitJ_mul_unitI, neg_mul]
    rcases Int.units_eq_one_or (g 0) with h | h <;>
      rcases Int.units_eq_one_or (g 1) with h' | h' <;>
      simp [pairTwist, h, h', unitJ_mul_unitI, h1]
  · fin_cases k
    exacts [(contMDiff_narrowDual T r).comp RootData.contMDiff_proj,
      (contMDiff_waistDual T).comp RootData.contMDiff_proj, hψ.comp RootData.contMDiff_proj]
  · fin_cases k
    exacts [norm_narrowDual T r _, norm_waistDual T _, hψ1 _]

variable (h1 : a.toFun 1 = waistDual T)
include h1

/-- The coordinates of this covering. -/
theorem exists_isCoordinates_cover : ∃ (g h : Fin 2 → ℤˣ) (K₁ K₂ : C(ℝ × ℝ, a.Cover))
    (φ : C(ℝ × EuclideanSpace ℝ (Fin 2), a.Cover)) (R : C(K.complement, a.Cover)),
      IsCoordinates T a.proj g h K₁ K₂ φ R := by
  have h2 := fun p => (dual_side T (squareInTorus_mem_piece_of_im p (z := ⟨-1, -1⟩) (Or.inl rfl))
    (squareInTorus_notMem_openSquare (Or.inl rfl))).1
  have h3 : IsOddCover T a.proj fun _ : Fin 2 → ℤˣ => 0 := by
    refine ⟨a.isQuotientCoveringMap_proj, fun c hc => RootData.Cover.ext
      (by rw [hc, hc, Circle.exp_two_pi, Circle.exp_zero]) fun i => eq_of_sq_eq
        ((RootData.continuous_root i).comp c.continuous) (fun s => RootData.root_ne_zero i _)
          (fun s t => ?_) _ _, fun _ _ _ _ _ _ _ _ _ => by simp⟩
    simp only [Function.comp_apply, RootData.root_sq, hc]
    fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, h1, h2]
  obtain ⟨g, h, K₁, K₂, φ, R, hco, -⟩ := h3.exists_isCoordinates
  exact ⟨g, h, K₁, K₂, φ, R, hco⟩

variable {o : Manifold.Orientation (𝓡 3) a.Cover}
  {e : OrientedFrame o} (ht : IsTwist e.toFun pairTwist) {ψ : Closed T → ℂ}
  (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ) (hψ1 : ∀ p, ‖ψ p‖ = 1)
  (hψT : ∀ y : piece, ψ ((gluing T).inr y) = torusCoord 0 y.1)
  (hT : T.parallelClass 0 ∈ commutator (FundamentalGroup K.complement (T.basePoint 0)))
  (H : ∀ ρ : FundamentalGroup K.complement (T.basePoint 0) →* unitary ℍ[ℝ],
    ρ (T.parallelClass 0) = 1 → ∀ x y, Commute (ρ x) (ρ y))
  {A : Form a.Cover} (hA : IsConnection (𝓡 3) pairTwist A)
  (hflat : ∀ x i, starCurvature e A i x = 0)
include ht hψ hψ1 hψT hT H hA hflat

/-- **The standard form on the covering** of the labels `1` and `waistDual`. -/
theorem exists_isGaugeEquivalent_cover (r : ℝ) : ∃ t : Fin 3 → ℝ, (∀ k, t k ∈ Ico (0 : ℝ) 1) ∧
    IsGaugeEquivalent e.toFun pairTwist A (abelianForm e (fun p => (a.root 0 p).re • unitJ)
      (fun k p => ![narrowDual T r, waistDual T, ψ] k (a.proj p)) t) := by
  obtain ⟨g, h, K₁, K₂, φ, R, hco⟩ := exists_isCoordinates_cover h0 h1
  exact (isPhaseSystem_cover h0 hψ hψ1 r).exists_isGaugeEquivalent (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) hψT a.isQuotientCoveringMap_proj hco ht hT H hA hflat

/-- **The values of the Chern-Simons function** at the flat connections. -/
theorem exists_chernSimons_eq_cover [MeasurableSpace a.Cover] [BorelSpace a.Cover] :
    ∃ k : ℤ, chernSimons e A = Nat.card (Fin 2 → ℤˣ) * k := by
  obtain ⟨t, -, h⟩ := exists_isGaugeEquivalent_cover h0 h1 ht hψ hψ1 hψT hT H hA hflat 0
  exact (isPhaseSystem_cover h0 hψ hψ1 0).exists_chernSimons_eq_card_mul e t ht hA h

end Cover

end FurtherProofs.PropertyP

end
