/-
One-forms along paths of connections which cylinder functions do not see, at simple times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.IntervalSeparation
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Trajectories

/-!
# Hidden one-forms at simple times

Let finitely many paths of connections over a closed orbifold be given with one-forms along them,
such that the derivatives of all cylinder functions which vanish near some given connections have
integral zero.  Then at a time whose gauge class comes at no other time, the one-form is a multiple
of the velocity of the path, and the factor is constant to first order.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsHidden`: one-forms which no cylinder function sees.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.exists_eq_smul_velocity`: the multiple.
* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.deriv_eq_zero_of_eq_smul_velocity`: its factor.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory TopologicalSpace
open InstantonFloer.Closed (CylinderData OrientedFrame Form)
open FarTopology.InstantonClosed (IsFlatPath IsSmoothPath curveTransport formVelocity loopVariation)
open FurtherProofs.InstantonKnot (IsSeparated IsTestFunction exists_seq_cylinderData
  integrable_exp_neg_mul_abs measurable_deriv_eval pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} {A₀ : Form U} {κ : Type*} [Fintype κ]
  {a v : κ → ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {s : κ → Set ℝ}
  {b : κ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {Γ : Set (X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])}

variable (F e A₀) in
/-- The one-forms `v k` along the paths `a k` of connections, which vanish off the times in `s k`,
are seen by no cylinder function that vanishes near the connections in `Γ`.  At late times in `s k`
the path is near `b k`. -/
structure QuaternionBundle.IsHidden (a v : κ → ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (s : κ → Set ℝ) (b : κ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (Γ : Set (X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) : Prop where
  isConnectionPath (k : κ) : F.IsConnectionPath (a k)
  isConnectionPath_form (k : κ) : F.IsConnectionPath (v k)
  isClosed (k : κ) : IsClosed (s k)
  eq_zero (k : κ) (t : ℝ) : t ∉ s k → v k t = 0
  mem (k : κ) : b k ∈ Γ
  exists_norm_sub_le (k : κ) (η : ℝ) : 0 < η → ∃ R, ∀ t ∈ s k, R ≤ |t| → ∀ x, ‖a k t x - b k x‖ ≤ η
  finite : Γ.Finite
  isConnection : ∀ γ ∈ Γ, F.IsConnection γ
  sum_integral_eq_zero (D : CylinderData U) : (∀ γ ∈ Γ, ∃ ε > 0, ∀ b, F.IsConnection b →
    (∀ x, ‖b x - γ x‖ ≤ ε) → D.eval e (A₀ + onPart U b) = 0) →
      ∑ k, ∫ t, deriv (fun s : ℝ => D.eval e (A₀ + onPart U (a k t) + s • onPart U (v k t))) 0 = 0

namespace QuaternionBundle.IsPart

variable (h : F.IsPart e A₀)
include h

/-- Connections over the part. -/
private theorem isConnection_add {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : F.IsConnection b) :
    InstantonFloer.Closed.IsConnection (A₀ + onPart U b) :=
  h.isConnection.add (h.isConnection_onPart hb)

/-- Paths of connections over the part. -/
private theorem isSmoothPath_add {a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnectionPath a) : IsSmoothPath fun t => A₀ + onPart U (a t) := fun i =>
  ((h.isConnection i).1.comp contMDiff_snd).add (h.isSmoothPath_onPart ha i)

/-- If the derivatives of all cylinder functions which vanish near given connections have integral
zero along some paths, then so have those of the functions of transports which do. -/
private theorem sum_integral_loopVariation_eq_zero [CompactSpace X] [T2Space X]
    (hv : F.IsHidden e A₀ a v s b Γ) {l : ℕ} {x₀ : U} {c : Fin l → ℝ → U}
    {f : (Fin l → ℍ[ℝ]) → ℝ}
    (hf : IsTestFunction e ((fun γ => A₀ + onPart U γ) '' Γ) (x₀ := x₀) c f) :
    ∑ k, ∫ t, loopVariation e f c (A₀ + onPart U (a k t)) (onPart U (v k t)) = 0 := by
  have : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional (𝓡 3)
  obtain ⟨D, hD, ⟨K, hK⟩, hvan⟩ := exists_seq_cylinderData e hf.isFlatPath hf.contDiff hf.conj_eq
  have hv' (k : κ) (t : ℝ) := h.isConnection_onPart ((hv.isConnectionPath_form k).isConnection t)
  have ha' (k : κ) (t : ℝ) := h.isConnection_add ((hv.isConnectionPath k).isConnection t)
  have h1 (γ) (hγ : γ ∈ Γ) : ∃ ε > 0, ∀ᶠ n in atTop, ∀ b, F.IsConnection b →
      (∀ x, ‖b x - γ x‖ ≤ ε) → (D n).eval e (A₀ + onPart U b) = 0 := by
    obtain ⟨ε, hε, hz⟩ := hvan _ (h.isConnection_add (hv.isConnection γ hγ))
      (hf.eventually_eq_zero _ (mem_image_of_mem _ hγ))
    refine ⟨ε, hε, hz.mono fun n hn b hb hbγ => hn _ (h.isConnection_add hb) fun i x => ?_⟩
    rw [add_sub_add_left_eq_sub]
    exact (PiLp.norm_apply_le (b x.1.1 - γ x.1.1) i).trans (hbγ _)
  have h2 : ∀ᶠ n in atTop, ∀ γ ∈ Γ, ∃ ε > 0, ∀ b, F.IsConnection b → (∀ x, ‖b x - γ x‖ ≤ ε) →
      (D n).eval e (A₀ + onPart U b) = 0 :=
    (eventually_all_finite hv.finite).2 fun γ hγ => by
      obtain ⟨ε, hε, h3⟩ := h1 γ hγ
      exact h3.mono fun n hn => ⟨ε, hε, hn⟩
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun k _ => ?_)
    (tendsto_const_nhds.congr' (h2.mono fun n hn => (hv.sum_integral_eq_zero (D n) hn).symm))
  obtain ⟨ε, hε, h3⟩ := h1 _ (hv.mem k)
  obtain ⟨R, hR⟩ := hv.exists_norm_sub_le k (ε / 2) (half_pos hε)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_univ (X := X))).exists_bound_of_continuousOn
      (hv.isConnectionPath_form k).isSmooth.continuous_norm.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence ((Icc (-R) R).indicator fun _ => K * C)
    (.of_forall fun n => (measurable_deriv_eval e (D n) (h.isSmoothPath_add (hv.isConnectionPath k))
      (ha' k) (h.isSmoothPath_onPart (hv.isConnectionPath_form k)) (hv' k)).aestronglyMeasurable)
    (h3.mono fun n hn => .of_forall fun t => ?_)
    ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp)))
    (.of_forall fun t => hD _ _ (ha' k t) (hv' k t))
  by_cases ht : t ∈ Icc (-R) R
  · rw [indicator_of_mem ht]
    have h4 (x : X) : ‖v k t x‖ ≤ C := (norm_norm _).symm.trans_le (hC (t, x) ⟨ht, mem_univ x⟩)
    exact hK n _ _ _ (ha' k t) (hv' k t) ((norm_nonneg _).trans (h4 x₀.1.1)) fun i x =>
      (PiLp.norm_apply_le _ i).trans (h4 x.1.1)
  rw [indicator_of_notMem ht, norm_le_zero_iff]
  by_cases hts : t ∈ s k
  · refine HasDerivAt.deriv ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    have ha := (hv.isConnectionPath k).isConnection t
    have hw := (hv.isConnectionPath_form k).isConnection t
    obtain ⟨B, hB⟩ := (isCompact_range hw.1.continuous_norm).bddAbove
    have h4 : ∀ᶠ r : ℝ in 𝓝 0, |r| * |B| < ε / 2 :=
      (show Continuous fun r : ℝ => |r| * |B| by fun_prop).continuousAt.eventually_lt
        continuousAt_const (by simpa using half_pos hε)
    filter_upwards [h4] with r hr
    refine Eq.trans (congrArg _ ?_) (hn _ (ha.add (hw.const_smul r)) fun x => ?_)
    · exact add_assoc _ _ _
    · rw [Pi.add_apply, add_sub_right_comm]
      refine (norm_add_le _ _).trans ((add_le_add (hR t hts (not_lt.1 fun h5 => ht
        (abs_le.1 h5.le)) x) ?_).trans (add_halves ε).le)
      rw [Pi.smul_apply, norm_smul]
      exact (mul_le_mul_of_nonneg_left ((hB ⟨x, rfl⟩).trans (le_abs_self B))
        (abs_nonneg r)).trans hr.le
  · have h4 : onPart U (v k t) = 0 := by
      rw [hv.eq_zero k t hts]
      rfl
    simp [h4]

omit h in
/-- The velocity over the part. -/
private theorem formVelocity_add {a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnectionPath a) (t : ℝ) :
    formVelocity (fun t => A₀ + onPart U (a t)) t = onPart U (pathVelocity a t) :=
  funext fun i => funext fun x => (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℍ[ℝ])
    i).hasFDerivAt.comp_hasDerivAt t (MetricBundle.hasDerivAt_cylinder
      (ha.isSmooth.isDiffAt (t, x.1.1))).differentiableAt.hasDerivAt).const_add (A₀ i x)).deriv

omit h in
/-- Separation from finitely many sets. -/
private theorem isSeparated_iUnion [PreconnectedSpace U] [Nonempty U] {B : Form U}
    (hB : InstantonFloer.Closed.IsConnection B) {S : κ → Set (Form U)}
    (hS : ∀ k, ∀ γ ∈ S k, InstantonFloer.Closed.IsConnection γ) (h : ∀ k, IsSeparated e B (S k)) :
    IsSeparated e B (⋃ k, S k) := by
  classical
  have h1 (s : Finset κ) : IsSeparated e B (⋃ k ∈ s, S k) := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨x₁⟩ := ‹Nonempty U›
      exact ⟨x₁, 0, finZeroElim, fun j => j.elim0, 1, one_pos, by simp⟩
    | insert k s _ hs =>
      rw [Finset.set_biUnion_insert]
      exact .union (fun γ hγ => by
        obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hγ
        exact hS j γ hj) hB (h k) hs
  simpa using h1 Finset.univ

variable [CompactSpace X] [T2Space X] [ConnectedSpace X] (hv : F.IsHidden e A₀ a v s b Γ)
  {k₀ : κ} {t₀ : ℝ} (hΓ : ∀ γ ∈ Γ, ¬F.IsGaugeEquivalent (a k₀ t₀) γ)
  (hb : ∀ k, ¬F.IsGaugeEquivalent (a k₀ t₀) (b k))
  (hirr : ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm (a k₀ t₀) f = 0 → f = 0)
  (hne : ∀ k, ∀ t ∈ s k, (k = k₀ → t ≠ t₀) → ¬F.IsGaugeEquivalent (a k₀ t₀) (a k t))
include hv hΓ hb hirr hne

/-- Near a time whose class is met at no other time, the functions of transports which vanish near
given connections and near the other times annihilate the forms. -/
private theorem exists_isSeparated {d : ℝ} (hd : 0 < d) :
    ∃ S : Set (Form U), (∀ γ ∈ S, InstantonFloer.Closed.IsConnection γ) ∧
      IsSeparated e (A₀ + onPart U (a k₀ t₀)) S ∧
      ∀ (l : ℕ) (x₀ : U) (c : Fin l → ℝ → U) (f : (Fin l → ℍ[ℝ]) → ℝ),
        IsTestFunction e S (x₀ := x₀) c f → ∫ t in t₀ - d..t₀ + d,
          loopVariation e f c (A₀ + onPart U (a k₀ t)) (onPart U (v k₀ t)) = 0 := by
  have : PreconnectedSpace U := h.preconnectedSpace
  have ha := hv.isConnectionPath
  have hac (k : κ) (t : ℝ) := h.isConnection_add ((ha k).isConnection t)
  have hB := h.isIrreducible ((ha k₀).isConnection t₀) hirr
  obtain ⟨x₀, n, c₁, hc₁, η, hη, hsep⟩ := h.exists_separating ((ha k₀).isConnection t₀) hirr
    hv.finite fun γ hγ => ⟨hv.isConnection γ hγ, hΓ γ hγ⟩
  have : Nonempty U := ⟨x₀⟩
  have hgauge {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : F.IsConnection b)
      (h2 : ¬F.IsGaugeEquivalent (a k₀ t₀) b) (g : U → ℍ[ℝ])
      (hg : g ∈ InstantonFloer.Closed.gaugeGroup U) : InstantonFloer.Closed.gaugeTransform e g
        (A₀ + onPart U (a k₀ t₀)) ≠ A₀ + onPart U b := fun h1 => by
    obtain ⟨u, hu, -, hu'⟩ := h.exists_mem_gaugeGroup ((ha k₀).isConnection t₀) hb hg h1
    exact h2 ⟨u, hu, hu'⟩
  let J (k : κ) : Set ℝ := s k \ {t | k = k₀ ∧ t ∈ Ioo (t₀ - d) (t₀ + d)}
  have hJ (k : κ) : IsClosed (J k) := (hv.isClosed k).sdiff (isOpen_const.and isOpen_Ioo)
  have hJ0 (k : κ) (t : ℝ) (ht : t ∈ J k) : ¬F.IsGaugeEquivalent (a k₀ t₀) (a k t) :=
    hne k t ht.1 fun hk h1 => ht.2 ⟨hk, h1 ▸ ⟨by linarith, by linarith⟩⟩
  have h1 (k : κ) : IsSeparated e (A₀ + onPart U (a k₀ t₀))
      ((fun t => A₀ + onPart U (a k t)) '' J k) := by
    have hl (i : Fin 3) : TendstoUniformly (fun t => (A₀ + onPart U (a k t)) i)
        ((A₀ + onPart U (b k)) i) (comap (fun t : ℝ => |t|) atTop ⊓ 𝓟 (s k)) := by
      refine Metric.tendstoUniformly_iff.2 fun η hη => ?_
      obtain ⟨R, hR⟩ := hv.exists_norm_sub_le k (η / 2) (half_pos hη)
      refine eventually_inf_principal.2 ((tendsto_comap.eventually_ge_atTop R).mono
        fun t ht hts x => ?_)
      rw [dist_comm, dist_eq_norm]
      refine lt_of_le_of_lt ?_ (half_lt_self hη)
      rw [show (A₀ + onPart U (a k t)) i x - (A₀ + onPart U (b k)) i x =
        (a k t x.1.1 - b k x.1.1) i from add_sub_add_left_eq_sub _ _ _]
      exact (PiLp.norm_apply_le _ i).trans (hR t hts ht _)
    obtain ⟨t, ht, h2⟩ := InstantonKnot.exists_isSeparated_image (hac k₀ t₀) hB
      (fun t => hac k t) (h.isConnection_add (hv.isConnection _ (hv.mem k))) hl
      (hgauge (hv.isConnection _ (hv.mem k)) (hb k))
    obtain ⟨R, hR⟩ : ∃ R, ∀ r ∈ s k, R ≤ |r| → r ∈ t := by
      obtain ⟨u, hu, hut⟩ := mem_comap.1 (mem_inf_principal.1 ht)
      obtain ⟨R, hR⟩ := mem_atTop_sets.1 hu
      exact ⟨R, fun r hr hRr => hut (hR _ hRr) hr⟩
    have h3 := InstantonKnot.isSeparated_image (hac k₀ t₀) hB (h.isSmoothPath_add (ha k))
      (fun t => hac k t) ((isCompact_Icc (a := -R) (b := R)).inter_right (hJ k))
      fun t ht => hgauge ((ha k).isConnection t) (hJ0 k t ht.2)
    refine (h3.union (forall_mem_image.2 fun t _ => hac k t) (hac k₀ t₀) h2).mono ?_
    rw [← image_union]
    refine image_mono fun r hr => ?_
    rcases le_total |r| R with h4 | h4
    · exact .inl ⟨abs_le.1 h4, hr⟩
    · exact .inr (hR r hr.1 h4)
  have hΓc : ∀ γ ∈ (fun γ => A₀ + onPart U γ) '' Γ, InstantonFloer.Closed.IsConnection γ :=
    forall_mem_image.2 fun γ hγ => h.isConnection_add (hv.isConnection γ hγ)
  have hJc : ∀ γ ∈ ⋃ k, (fun t => A₀ + onPart U (a k t)) '' J k,
      InstantonFloer.Closed.IsConnection γ := fun γ hγ => by
    obtain ⟨k, t, -, rfl⟩ := mem_iUnion.1 hγ
    exact hac k t
  refine ⟨_, fun γ => Or.rec (hΓc γ) (hJc γ), .union hJc (hac k₀ t₀)
    ⟨x₀, n, c₁, hc₁, η, hη, forall_mem_image.2 hsep⟩ (isSeparated_iUnion (hac k₀ t₀)
      (fun k => forall_mem_image.2 fun t _ => hac k t) h1), fun l x₀ c f hf => ?_⟩
  have h2 := h.sum_integral_loopVariation_eq_zero hv
    ⟨hf.isFlatPath, hf.contDiff, hf.conj_eq, fun γ hγ => hf.eventually_eq_zero γ (.inl hγ)⟩
  have h3 (k : κ) (t : ℝ) (ht : ¬(k = k₀ ∧ t ∈ Ioo (t₀ - d) (t₀ + d))) :
      loopVariation e f c (A₀ + onPart U (a k t)) (onPart U (v k t)) = 0 := by
    by_cases hts : t ∈ s k
    · have h4 : f =ᶠ[𝓝 fun j => curveTransport e (A₀ + onPart U (a k t)) (c j) 1] fun _ => 0 :=
        hf.eventually_eq_zero _ (.inr (mem_iUnion.2 ⟨k, mem_image_of_mem _ ⟨hts, ht⟩⟩))
      rw [loopVariation, h4.fderiv_eq, fderiv_fun_const]
      rfl
    · have h4 : InstantonFloer.Closed.IsConnection (0 : Form U) :=
        fun i => ⟨contMDiff_const, fun _ => rfl⟩
      have h5 := InstantonKnot.loopVariation_smul_sub_smul e (h := f) (c := c)
        (fun j => (hf.isFlatPath j).1) (hac k t) h4 h4 0 0
      rw [zero_smul, sub_zero, zero_mul, sub_zero] at h5
      rw [hv.eq_zero k t hts]
      exact h5
  rw [Finset.sum_eq_single k₀ (fun k _ hk => by simp [h3 k _ fun h4 => hk h4.1]) (by simp)] at h2
  rw [intervalIntegral.integral_of_le (by linarith), setIntegral_eq_integral_of_forall_compl_eq_zero
    fun t ht => h3 k₀ t fun h4 => ht (Ioo_subset_Ioc_self h4.2)]
  exact h2

/-- **The forms at a simple time** are multiples of the velocity. -/
theorem exists_eq_smul_velocity (hs : s k₀ ∈ 𝓝 t₀) (h1 : pathVelocity (a k₀) t₀ ≠ 0)
    (h2 : F.covDivergence (a k₀ t₀) (pathVelocity (a k₀) t₀) = 0)
    (h3 : F.covDivergence (a k₀ t₀) (v k₀ t₀) = 0) :
    ∃ r : ℝ, v k₀ t₀ = r • pathVelocity (a k₀) t₀ := by
  have : PreconnectedSpace U := h.preconnectedSpace
  have ha := hv.isConnectionPath k₀
  have hw := hv.isConnectionPath_form k₀
  have hvc := ha.velocity.isConnection t₀
  obtain ⟨d, hd, hds⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hs
  rw [Real.closedBall_eq_Icc] at hds
  obtain ⟨S, hS, hsep, h0⟩ := h.exists_isSeparated hv hΓ hb hirr hne hd
  have hK {u : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hu : F.IsConnectionPath u) :
      ∃ K, ∀ t ∈ Icc (t₀ - d) (t₀ + d), ∀ x, ‖u t x‖ ≤ K := by
    obtain ⟨K, hK⟩ := ((isCompact_Icc (a := t₀ - d) (b := t₀ + d)).prod
      (isCompact_univ (X := X))).exists_bound_of_continuousOn
        hu.isSmooth.continuous_norm.continuousOn
    exact ⟨K, fun t ht x => (norm_norm _).symm.trans_le (hK (t, x) ⟨ht, mem_univ x⟩)⟩
  obtain ⟨K, hK1⟩ := hK ha.velocity
  obtain ⟨L, hL⟩ := hK hw
  have hgauge {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : F.IsConnection b)
      (h2 : ¬F.IsGaugeEquivalent (a k₀ t₀) b) (g : U → ℍ[ℝ])
      (hg : g ∈ InstantonFloer.Closed.gaugeGroup U) : InstantonFloer.Closed.gaugeTransform e g
        (A₀ + onPart U (a k₀ t₀)) ≠ A₀ + onPart U b := fun h1 => by
    obtain ⟨u, hu, -, hu'⟩ := h.exists_mem_gaugeGroup (ha.isConnection t₀) hb hg h1
    exact h2 ⟨u, hu, hu'⟩
  obtain ⟨r, ξ, hξ, -, hξv⟩ := InstantonKnot.exists_eq_smul_formVelocity e (C := max K L)
    (h.isSmoothPath_add ha) (fun t => h.isConnection_add (ha.isConnection t))
    (h.isSmoothPath_onPart hw) (fun t => h.isConnection_onPart (hw.isConnection t)) hd
    (fun t ht i x => ((PiLp.norm_apply_le _ i).trans (hL t ht x.1.1)).trans (le_max_right K L))
    (fun t ht i x => by
      rw [formVelocity_add ha]
      exact ((PiLp.norm_apply_le _ i).trans (hK1 t ht x.1.1)).trans (le_max_left K L))
    (h.isIrreducible (ha.isConnection t₀) hirr)
    (fun ξ hξ _ h4 => h1 (h.eq_zero_of_covDeriv (ha.isConnection t₀) hvc h2 hξ
      (h4.trans (formVelocity_add ha t₀))))
    (fun t ht ht0 => hgauge (ha.isConnection t) (hne k₀ t (hds ht) fun _ => ht0)) hS hsep h0
  have h4 := hvc.1.const_smul r
  refine ⟨r, sub_eq_zero.1 (h.eq_zero_of_covDeriv (ha.isConnection t₀)
    (b := v k₀ t₀ - r • pathVelocity (a k₀) t₀) ⟨(hw.isConnection t₀).1.sub h4,
      fun x i => ?_⟩ (funext fun x => ?_) hξ ?_)⟩
  · simp [(hw.isConnection t₀).2 x i, hvc.2 x i]
  · refine (QuaternionBundle.covDivergence_sub ((hw.isConnection t₀).1.isDiffAt x)
      (h4.isDiffAt x)).trans ?_
    have h5 := QuaternionBundle.covDivergence_smul (A := a k₀ t₀) (hvc.1.isDiffAt x) r
    rw [h2, Pi.zero_apply, smul_zero] at h5
    rw [h3, Pi.zero_apply, zero_sub, neg_eq_zero]
    exact h5
  · rw [formVelocity_add ha] at hξv
    rw [eq_sub_of_add_eq' hξv.symm]
    rfl

/-- **The factor is constant.** -/
theorem deriv_eq_zero_of_eq_smul_velocity (hs : s k₀ ∈ 𝓝 t₀) {r : ℝ → ℝ} (hr : ContDiffAt ℝ 1 r t₀)
    (h1 : ∀ᶠ t in 𝓝 t₀, v k₀ t = r t • pathVelocity (a k₀) t) : deriv r t₀ = 0 := by
  have : PreconnectedSpace U := h.preconnectedSpace
  have ha := hv.isConnectionPath k₀
  obtain ⟨d, hd, hds⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem hs (h1.and (hr.eventually (by simp))))
  rw [Real.closedBall_eq_Icc] at hds
  obtain ⟨S, hS, hsep, h0⟩ := h.exists_isSeparated hv hΓ hb hirr hne hd
  have hac (t : ℝ) := h.isConnection_add (ha.isConnection t)
  refine InstantonKnot.deriv_eq_zero_of_eq_smul e (h.isSmoothPath_add ha) hac hd
    (h.isIrreducible (ha.isConnection t₀) hirr) (fun t ht ht0 g hg h2 => ?_) hsep
    (fun t ht => (hds ht).2.2.contDiffWithinAt) fun l x₀ c f hf => ?_
  · obtain ⟨u, hu, -, hu'⟩ := h.exists_mem_gaugeGroup (ha.isConnection t₀) (ha.isConnection t) hg h2
    exact hne k₀ t (hds ht).1 (fun _ => ht0) ⟨u, hu, hu'⟩
  · refine (intervalIntegral.integral_congr fun t ht => ?_).trans (h0 l x₀ c f hf)
    rw [uIcc_of_le (by linarith)] at ht
    have h4 : InstantonFloer.Closed.IsConnection (0 : Form U) :=
      fun i => ⟨contMDiff_const, fun _ => rfl⟩
    have h5 := InstantonKnot.loopVariation_smul_sub_smul e (h := f) (c := c)
      (fun j => (hf.isFlatPath j).1) (hac t)
        (h.isConnection_onPart (ha.velocity.isConnection t)) h4 (r t) 0
    rw [zero_smul, sub_zero, zero_mul, sub_zero] at h5
    beta_reduce
    rw [formVelocity_add ha, (hds ht).2.1]
    exact h5.symm

end QuaternionBundle.IsPart

end FurtherProofs.Orbifold
