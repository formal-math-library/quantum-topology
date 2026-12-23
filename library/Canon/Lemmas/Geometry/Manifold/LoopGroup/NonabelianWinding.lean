import Canon.Lemmas.Geometry.Manifold.LieGroup.UnitQuaternionWessZumino
import Canon.Lemmas.Geometry.Manifold.LoopGroup.OneParameter
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Action

/-!
# Windings in a non-abelian group

In the unit quaternions the circles through `i` and `j` are periodic one-parameter subgroups, and
each of `i`, `j` inverts the other circle.  So the adjoint action moves their velocities, a constant
factor on the left changes the logarithmic derivative of a loop, and the transport of `h⁻¹ h' = A`
is not that of `h' h⁻¹ = A`.

## Main results

* `LieGroup.exists_quaternion_windings`: the two circles.
* `LieGroup.exists_winding_adjointMap_ne`: a winding and an element moving its velocity.
* `LieGroup.exists_rightLogDeriv_mul_ne`: a constant factor on the left matters.
* `LieGroup.not_isHolonomy_right`: the two equations of transport differ.
-/

open Set Function SobolevCircle Filter Metric
open scoped Manifold ContDiff Topology Quaternion Matrix.Norms.L2Operator

noncomputable section

set_option maxSynthPendingDepth 3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere

namespace LieGroup

open ChartCalculus

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

omit [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G] in
/-- The velocity of a conjugated curve through the unit. -/
theorem mfderiv_conj_curve {c : ℝ → G} (hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0)
    (h0 : c 0 = 1) (g : G) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => g * c t * g⁻¹) 0 (1 : ℝ) =
      adjointMap E g (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 (1 : ℝ)) := by
  have hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a : G => g * a * g⁻¹) 1 :=
    ((contMDiff_mul_right (I := 𝓘(ℝ, E)) (n := ∞) (a := g⁻¹)).comp
      (contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞) (a := g)) 1).mdifferentiableAt (by simp)
  exact mfderiv_comp_apply_of_eq 0 hg hc h0 (1 : ℝ)

omit [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G] in
/-- An element that inverts a subgroup reverses its velocity. -/
theorem adjointMap_eq_neg {c : ℝ → G} (hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0)
    (h0 : c 0 = 1) {v : E} (hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 (1 : ℝ) = v) {g : G}
    (hg : ∀ t, g * c t * g⁻¹ = c (-t)) : adjointMap E g v = -v := by
  have h := mfderiv_conj_curve hc h0 g
  rw [show (fun t => g * c t * g⁻¹) = c ∘ fun t : ℝ => -t from funext hg] at h
  have hn : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) 0 (-ContinuousLinearMap.id ℝ ℝ) :=
    (hasFDerivAt_id (0 : ℝ)).neg.hasMFDerivAt
  have h1 := mfderiv_comp_apply_of_eq (g := c) 0 hc hn.mdifferentiableAt neg_zero (1 : ℝ)
  rw [hn.mfderiv] at h1
  refine Eq.trans ?_ ((congrArg (fun L : E => L) h.symm).trans (h1.trans ?_))
  · exact congrArg (adjointMap E g) hv.symm
  · exact ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0).map_neg 1).trans (congrArg Neg.neg hv)

/-- A constant factor on the right leaves the chain rule alone. -/
theorem SobolevLoop.IsRightLogDeriv.mul_of_forall_eq {γ δ : SobolevLoop E G s}
    {η : LoopConnection E s} {g : G}
    (h : γ.IsRightLogDeriv η) (hδ : ∀ x, δ x = g) : (γ * δ).IsRightLogDeriv η := by
  intro V _ _ _ f hf
  have hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ fun a : G => f (a * g) :=
    hf.comp (contMDiff_mul_right (I := 𝓘(ℝ, E)) (n := ∞) (a := g))
  have h' := h V inferInstance inferInstance inferInstance (fun a : G => f (a * g)) hf'
  rw [show (γ * δ).comp f hf = γ.comp (fun a : G => f (a * g)) hf' from
    Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => by simp [hδ],
    show (γ * δ).comp (rightDifferential (E := E) f) (contMDiff_rightDifferential hf) =
      γ.comp (rightDifferential (E := E) fun a : G => f (a * g))
        (contMDiff_rightDifferential hf') from
    Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => by
      simp only [SobolevLoop.vals_comp, SobolevLoop.mul_apply]
      unfold rightDifferential
      rw [hδ, show (fun k : G => f (k * (γ x * g))) = fun k : G => f (k * γ x * g) from
        funext fun k => by rw [mul_assoc]]]
  exact h'

/-- The transport of the velocities of a product of two subgroups. -/
theorem IsHolonomy.apply_mul {F : LoopConnection E s → ℝ → G} (hF : IsHolonomy F) {c d : ℝ → G}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c) (hch : ∀ t u, c (t + u) = c t * c u)
    (hd : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ d) (hdh : ∀ t u, d (t + u) = d t * d u)
    (hdp : Periodic d 1) {v w : E} (hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 (1 : ℝ) = v)
    (hw : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) d 0 (1 : ℝ) = w) :
    ∃ b : LoopAlgebra E s,
      (∀ t : ℝ, Vec.vals hs.out b (t : AddCircle (1 : ℝ)) = adjointMap E (d t)⁻¹ v + w) ∧
      ∀ t, F (Vec.incl (sub_le_self s zero_le_one) b) t = c t * d t := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, hAd⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  have hd0 : d 0 = 1 := mul_left_cancel (a := d 0) (by rw [← hdh, add_zero, mul_one])
  have hc0 : c 0 = 1 := mul_left_cancel (a := c 0) (by rw [← hch, add_zero, mul_one])
  have hinv : ∀ t, (d t)⁻¹ = d (-t) := fun t => inv_eq_of_mul_eq_one_right (by
    rw [← hdh, add_neg_cancel, hd0])
  have hsm : ContDiff ℝ ∞ fun t : ℝ => adjointMap E (d t)⁻¹ v + w := by
    simp only [hinv]
    exact (((ContinuousLinearMap.apply ℝ E v).contDiff.comp (contMDiff_iff_contDiff.1
      (contMDiff_adjointMap.comp (hd.comp contDiff_neg.contMDiff)))).add contDiff_const)
  obtain ⟨b, hb⟩ := Vec.exists_vals_eq (T := (1 : ℝ)) (s := s) hsm
    (fun t => by simp only [hdp t]) hs.out
  refine ⟨b, hb, fun t => ?_⟩
  let M := Matrix (Fin n) (Fin n) ℂ
  have he' : ∀ g X, (e (adjointMap E g X) : M) = ι g * e X * star (ι g) := fun g X => by
    rw [adjointMap, ← chartAd_eq_adjointRep]
    exact hAd g X
  have hC : IsLoopTransport (Vec.const (1 : ℝ) v : LoopAlgebra E s) c :=
    isLoopTransport_iff.2 ⟨hc0, fun u => by simpa using hasMFDerivAt_oneParameter hc hch hv u⟩
  have hD : IsLoopTransport (Vec.const (1 : ℝ) w : LoopAlgebra E s) d :=
    isLoopTransport_iff.2 ⟨hd0, fun u => by simpa using hasMFDerivAt_oneParameter hd hdh hw u⟩
  have hP : IsLoopTransport b fun u => c u * d u :=
    isLoopTransport_of_hasDerivAt hι hinj he (by rw [hc0, hd0, one_mul]) fun u => by
      refine ((hasDerivAt_rep_of_isLoopTransport hι he hC u).mul
        (hasDerivAt_rep_of_isLoopTransport hι he hD u)).congr_of_eventuallyEq
          (Eventually.of_forall fun z => map_mul ι _ _) |>.congr_deriv ?_
      rw [hb, Vec.vals_const, Vec.vals_const, map_add, Submodule.coe_add, he', map_mul, mul_add,
        ← LoopGauge.star_apply_eq_inv hu, star_star, mul_assoc (ι (c u)), mul_assoc (ι (c u)),
        ← mul_assoc (ι (d u)), ← mul_assoc (ι (d u)), (Unitary.mem_iff.1 (hu (d u))).2, one_mul,
        mul_assoc (ι (c u))]
  have hy := hF.2 b
  set y := F (Vec.incl (sub_le_self s zero_le_one) b)
  have hd₁ := hasDerivAt_rep_of_isLoopTransport hι he hy
  have hd₂ := hasDerivAt_rep_of_isLoopTransport hι he hP
  have hz : ∀ u : ℝ, HasDerivAt (fun u => ι (y u) * star (ι (c u * d u))) 0 u := fun u => by
    refine ((hd₁ u).mul (hd₂ u).star).congr_deriv ?_
    rw [star_mul, LoopGauge.star_eq_neg_of_mem hu h𝔤 (e _).2]
    noncomm_ring
  have hk := is_const_of_deriv_eq_zero (fun u => (hz u).differentiableAt) (fun u => (hz u).deriv)
      t 0
  rw [hy.1, hc0, hd0, mul_one, map_one, star_one, mul_one] at hk
  refine hinj ?_
  have hm := congrArg (· * ι (c t * d t)) hk
  simp only [one_mul, mul_assoc] at hm
  rwa [(Unitary.mem_iff.1 (hu _)).1, mul_one] at hm

/-- If the inverse transport of minus the connection solves the equation as well then every value
of a connection commutes with its transport. -/
theorem IsHolonomy.commute_of_isHolonomy_right {F : LoopConnection E s → ℝ → G} (hF : IsHolonomy F)
    (hR : IsHolonomy fun A t => (F (-A) t)⁻¹) (b : LoopAlgebra E s) (t : ℝ) :
    adjointMap E (F (Vec.incl (sub_le_self s zero_le_one) b) t)
      (Vec.vals hs.out b (t : AddCircle (1 : ℝ))) = Vec.vals hs.out b (t : AddCircle (1 : ℝ)) := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, hAd⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  set a := Vec.incl (sub_le_self s zero_le_one) b with ha
  have heq : ∀ u, F (-a) u = (F a u)⁻¹ := fun u => by
    rw [← congrFun (congrFun (existsUnique_isHolonomy.unique hR hF) a) u, inv_inv]
  have h1 := hasDerivAt_rep_of_isLoopTransport hι he (hF.2 b) t
  have h2 := hasDerivAt_rep_of_isLoopTransport hι he (hF.2 (-b)) t
  rw [map_neg] at h2
  rw [← ha] at h1 h2
  have h3 := h1.star.congr_of_eventuallyEq (f₁ := fun u => ι (F (-a) u))
    (Eventually.of_forall fun u =>
      ((congrArg ι (heq u)).trans (LoopGauge.star_apply_eq_inv hu _).symm))
  have h4 := h2.unique h3
  rw [star_mul, LoopGauge.star_eq_neg_of_mem hu h𝔤 (e _).2, heq,
    ← LoopGauge.star_apply_eq_inv hu] at h4
  simp only [map_neg, ContinuousMap.neg_apply, Submodule.coe_neg, mul_neg, neg_mul, neg_inj] at h4
  refine e.injective (Subtype.ext ?_)
  rw [adjointMap, ← chartAd_eq_adjointRep, hAd, mul_assoc, ← h4, ← mul_assoc,
    (Unitary.mem_iff.1 (hu _)).2, one_mul]

end General

/-- The unit quaternion circles through `i` and `j`. -/
theorem exists_quaternion_windings : ∃ c d : ℝ → sphere (0 : ℍ[ℝ]) 1,
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c ∧ (∀ t u, c (t + u) = c t * c u) ∧ Periodic c 1 ∧
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ d ∧ (∀ t u, d (t + u) = d t * d u) ∧ Periodic d 1 ∧
    (∀ t, c (1 / 4) * d t * (c (1 / 4))⁻¹ = d (-t)) ∧
    (∀ t, d (1 / 4) * c t * (d (1 / 4))⁻¹ = c (-t)) ∧
    c (1 / 4) ≠ d (1 / 4) ∧ c (1 / 4) * d (1 / 4) ≠ d (1 / 4) * c (1 / 4) := by
  obtain ⟨qi, hi₀, hi₁, hi₂, hi₃⟩ :
      ∃ q : ℍ[ℝ], q.re = 0 ∧ q.imI = 1 ∧ q.imJ = 0 ∧ q.imK = 0 := ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨qj, hj₀, hj₁, hj₂, hj₃⟩ :
      ∃ q : ℍ[ℝ], q.re = 0 ∧ q.imI = 0 ∧ q.imJ = 1 ∧ q.imK = 0 := ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  let C : ℍ[ℝ] → ℝ → ℍ[ℝ] := fun q t =>
    Real.cos (2 * Real.pi * t) • (1 : ℍ[ℝ]) + Real.sin (2 * Real.pi * t) • q
  have hmem : ∀ q : ℍ[ℝ], q = qi ∨ q = qj → ∀ t, C q t ∈ sphere (0 : ℍ[ℝ]) 1 := fun q hq t => by
    rw [mem_sphere_zero_iff_norm]
    have h : Quaternion.normSq (C q t) = 1 := by
      rcases hq with rfl | rfl <;>
        simp [C, hi₀, hi₁, hi₂, hi₃, hj₀, hj₁, hj₂, hj₃, Quaternion.normSq_def',
          Real.cos_sq_add_sin_sq]
    rw [Quaternion.normSq_eq_norm_mul_self] at h
    nlinarith [norm_nonneg (C q t)]
  have hadd : ∀ q : ℍ[ℝ], q = qi ∨ q = qj → ∀ t u, C q (t + u) = C q t * C q u :=
      fun q hq t u => by
    rcases hq with rfl | rfl <;>
      ext <;>
        simp [C, hi₀, hi₁, hi₂, hi₃, hj₀, hj₁, hj₂, hj₃, mul_add, Real.cos_add, Real.sin_add] <;>
        ring
  have hsm : ∀ q : ℍ[ℝ], ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) ∞ (C q) := fun q =>
    (((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).add
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)).contMDiff
  let c : ℝ → sphere (0 : ℍ[ℝ]) 1 := fun t => ⟨C qi t, hmem qi (.inl rfl) t⟩
  let d : ℝ → sphere (0 : ℍ[ℝ]) 1 := fun t => ⟨C qj t, hmem qj (.inr rfl) t⟩
  have hper : ∀ q t, C q (t + 1) = C q t := fun q t => by
    simp [C, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hq4 : (2 : ℝ) * Real.pi * (4 : ℝ)⁻¹ = Real.pi / 2 := by ring
  refine ⟨c, d, (hsm qi).codRestrict_sphere _, fun t u => Subtype.ext (hadd qi (.inl rfl) t u),
    fun t => Subtype.ext (hper qi t), (hsm qj).codRestrict_sphere _,
    fun t u => Subtype.ext (hadd qj (.inr rfl) t u), fun t => Subtype.ext (hper qj t),
    fun t => mul_inv_eq_iff_eq_mul.2 (Subtype.ext ?_),
    fun t => mul_inv_eq_iff_eq_mul.2 (Subtype.ext ?_), fun h => ?_, fun h => ?_⟩
  · rw [unitSphere.coe_mul, unitSphere.coe_mul]
    ext <;> simp [c, d, C, hi₀, hi₁, hi₂, hi₃, hj₀, hj₁, hj₂, hj₃, hq4, mul_neg]
  · rw [unitSphere.coe_mul, unitSphere.coe_mul]
    ext <;> simp [c, d, C, hi₀, hi₁, hi₂, hi₃, hj₀, hj₁, hj₂, hj₃, hq4, mul_neg]
  · have h' := congrArg (fun x : sphere (0 : ℍ[ℝ]) 1 => (x : ℍ[ℝ]).imI) h
    simp [c, d, C, hi₁, hj₁, hq4] at h'
  · have h' := congrArg (fun x : sphere (0 : ℍ[ℝ]) 1 => (x : ℍ[ℝ]).imK) h
    simp [c, d, C, hi₀, hi₁, hi₂, hi₃, hj₀, hj₁, hj₂, hj₃, hq4] at h'
    norm_num at h'

/-- A nonzero velocity: a subgroup of velocity zero is constant. -/
theorem oneParameter_velocity_ne_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G] {c : ℝ → G}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c) (hch : ∀ t u, c (t + u) = c t * c u) {t₀ : ℝ}
    (hne : c t₀ ≠ 1) : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 (1 : ℝ) : E) ≠ 0 := fun hv => by
  have : Fact ((1 : ℝ) / 2 < 1) := ⟨by norm_num⟩
  obtain ⟨F, hF, -⟩ := existsUnique_isHolonomy (E := E) (G := G) (s := 1)
  refine hne ((hF.apply_const hc hch hv t₀).symm.trans ?_)
  exact hF.apply_const contMDiff_const (fun _ _ => (mul_one 1).symm)
    (DFunLike.congr_fun (mfderiv_const (c := (1 : G)) (x := (0 : ℝ))) (1 : ℝ)) _

/-- **A winding and an element that moves its velocity.** -/
theorem exists_winding_adjointMap_ne :
    ∃ (c : ℝ → sphere (0 : ℍ[ℝ]) 1) (v : EuclideanSpace ℝ (Fin 3)) (g : sphere (0 : ℍ[ℝ]) 1),
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c ∧ (∀ t u, c (t + u) = c t * c u) ∧ Periodic c 1 ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 (1 : ℝ) = v ∧
      adjointMap (EuclideanSpace ℝ (Fin 3)) g v ≠ v := by
  obtain ⟨c, d, hc, hch, hcp, -, -, -, -, hinvc, -, hne⟩ := exists_quaternion_windings
  have hc0 : c 0 = 1 := mul_left_cancel (a := c 0) (by rw [← hch, add_zero, mul_one])
  refine ⟨c, _, d (1 / 4), hc, hch, hcp, rfl, fun h => ?_⟩
  have h2 : (2 : ℝ) • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.1
      ((adjointMap_eq_neg ((hc 0).mdifferentiableAt (by simp)) hc0 rfl hinvc).symm.trans h)
  exact oneParameter_velocity_ne_zero hc hch (t₀ := 1 / 4)
    (fun h1 => hne (by rw [h1, one_mul, mul_one]))
    ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

variable {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- **A constant factor on the left changes the logarithmic derivative.** -/
theorem exists_rightLogDeriv_mul_ne :
    ∃ (c d : SobolevLoop (EuclideanSpace ℝ (Fin 3)) (sphere (0 : ℍ[ℝ]) 1) s)
      (g : sphere (0 : ℍ[ℝ]) 1)
      (η₁ η₂ : LoopConnection (EuclideanSpace ℝ (Fin 3)) s),
      (∀ x, d x = g) ∧ c.IsRightLogDeriv η₁ ∧ (d * c).IsRightLogDeriv η₂ ∧ η₁ ≠ η₂ := by
  obtain ⟨c, v, g, hc, hch, hcp, hv, hne⟩ := exists_winding_adjointMap_ne
  have hc0 : c 0 = 1 := mul_left_cancel (a := c 0) (by rw [← hch, add_zero, mul_one])
  have hcg : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => g * c t * g⁻¹ :=
    (contMDiff_mul_right (I := 𝓡 3) (n := ∞) (a := g⁻¹)).comp
      ((contMDiff_mul_left (I := 𝓡 3) (n := ∞) (a := g)).comp hc)
  obtain ⟨γ, hγ⟩ := SobolevLoop.exists_apply_eq (s := s) hc hcp
  obtain ⟨γ', hγ'⟩ := SobolevLoop.exists_apply_eq (s := s) hcg fun t => by simp only [hcp t]
  obtain ⟨δ, hδ⟩ := SobolevLoop.exists_apply_eq (E := EuclideanSpace ℝ (Fin 3)) (s := s)
    (c := fun _ : ℝ => g) contMDiff_const fun _ => rfl
  have hδ' : ∀ x, δ x = g := fun x => QuotientAddGroup.induction_on x hδ
  have hv' := (mfderiv_conj_curve ((hc 0).mdifferentiableAt (by simp)) hc0 g).trans
    (congrArg (adjointMap (EuclideanSpace ℝ (Fin 3)) g) hv)
  refine ⟨γ, δ, g, Vec.const (1 : ℝ) v,
    Vec.const (1 : ℝ) (adjointMap (EuclideanSpace ℝ (Fin 3)) g v), hδ',
    SobolevLoop.isRightLogDeriv_oneParameter hc hch hcp hv hγ, ?_, fun h => hne ?_⟩
  · rw [show δ * γ = γ' * δ from SobolevLoop.ext fun x =>
      QuotientAddGroup.induction_on x fun t => by
      simp [hγ, hγ', hδ]]
    exact (SobolevLoop.isRightLogDeriv_oneParameter hcg (fun t u => by rw [hch]; group)
      (fun t => by simp only [hcp t]) hv' hγ').mul_of_forall_eq hδ'
  · rw [← Vec.incl_const (1 : ℝ) (sub_le_self s zero_le_one),
      ← Vec.incl_const (1 : ℝ) (sub_le_self s zero_le_one)] at h
    simpa using (congrArg (fun w => Vec.vals hs.out w (0 : AddCircle (1 : ℝ)))
      (Vec.incl_injective _ h)).symm

/-- **The equation `h' h⁻¹ = A` has another transport.** -/
theorem not_isHolonomy_right :
    ¬ ∀ F : LoopConnection (EuclideanSpace ℝ (Fin 3)) s → ℝ → sphere (0 : ℍ[ℝ]) 1,
      IsHolonomy F → IsHolonomy fun A t => (F (-A) t)⁻¹ := fun hall => by
  obtain ⟨c, d, hc, hch, -, hd, hdh, hdp, hinvd, hinvc, hne, -⟩ := exists_quaternion_windings
  obtain ⟨F, hF, -⟩ := existsUnique_isHolonomy (E := EuclideanSpace ℝ (Fin 3))
    (G := sphere (0 : ℍ[ℝ]) 1) (s := s)
  obtain ⟨b, hb, hFb⟩ := hF.apply_mul hc hch hd hdh hdp rfl rfl
  have h := hF.commute_of_isHolonomy_right (hall F hF) b (1 / 4)
  rw [hFb, hb] at h
  have hc0 : c 0 = 1 := mul_left_cancel (a := c 0) (by rw [← hch, add_zero, mul_one])
  have hd0 : d 0 = 1 := mul_left_cancel (a := d 0) (by rw [← hdh, add_zero, mul_one])
  have hcd := (hc 0).mdifferentiableAt (n := ∞) (by simp)
  have hdd := (hd 0).mdifferentiableAt (n := ∞) (by simp)
  set v : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 (1 : ℝ) with hv
  set w : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) d 0 (1 : ℝ) with hw
  let A : sphere (0 : ℍ[ℝ]) 1 → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    adjointMap (EuclideanSpace ℝ (Fin 3))
  have hmul : ∀ g k : sphere (0 : ℍ[ℝ]) 1, ∀ X, A (g * k) X = A g (A k X) := fun g k X =>
    adjointRep_mul g k X
  have hcv : A (c (1 / 4)) v = v := (mfderiv_conj_curve hcd hc0 _).symm.trans <| by
    rw [show (fun t => c (1 / 4) * c t * (c (1 / 4))⁻¹) = c from funext fun t => by
      rw [← hch, add_comm, hch, mul_inv_cancel_right]]
    rfl
  have hdw : A (d (1 / 4)) w = w := (mfderiv_conj_curve hdd hd0 _).symm.trans <| by
    rw [show (fun t => d (1 / 4) * d t * (d (1 / 4))⁻¹) = d from funext fun t => by
      rw [← hdh, add_comm, hdh, mul_inv_cancel_right]]
    rfl
  have hdv : A (d (1 / 4))⁻¹ v = -v := adjointMap_eq_neg hcd hc0 rfl fun t => by
    have h1 := hinvc (-t)
    rw [neg_neg] at h1
    rw [inv_inv, ← h1]
    group
  have hcw : A (c (1 / 4)) w = -w := adjointMap_eq_neg hdd hd0 rfl hinvd
  change A (c (1 / 4) * d (1 / 4)) (A (d (1 / 4))⁻¹ v + w) = A (d (1 / 4))⁻¹ v + w at h
  rw [map_add, hmul _ _ w, hdw, hcw, hmul, ← hmul (d (1 / 4)), mul_inv_cancel,
    show A 1 v = v from adjointRep_one v, hcv, hdv] at h
  have hvw : v = w := by
    have h2 : (2 : ℝ) • v = (2 : ℝ) • w := by
      rw [two_smul, two_smul]
      linear_combination (norm := abel) h
    exact smul_right_injective _ two_ne_zero h2
  exact hne ((hF.apply_const hc hch hv.symm (1 / 4)).symm.trans (by
    rw [hvw]; exact hF.apply_const hd hdh hw.symm (1 / 4)))

end LieGroup

end
