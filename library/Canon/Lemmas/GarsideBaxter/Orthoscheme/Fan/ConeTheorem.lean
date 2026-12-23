import Canon.Lemmas.GarsideBaxter.CATZero.ConeGeodesics
import Canon.Lemmas.GarsideBaxter.CATZero.Product
import Canon.Lemmas.GarsideBaxter.Orthoscheme.ClosedGap
import Canon.Lemmas.GarsideBaxter.Orthoscheme.Fan.Cone
import Canon.Lemmas.GarsideBaxter.Orthoscheme.Fan.LeafHeights
import Canon.Lemmas.GarsideBaxter.Orthoscheme.Fan.Proper

/-!
# The cone theorem for fans

A fan is the product of the line of constants and the cone of its centred points. If it satisfies
the midpoint inequality in small balls away from the constants, and each turning point has with
every other point a compatible leaf pair whose fan is CAT(0), then it is CAT(0): geodesics from
turning points are unique by the leaf heights, geodesics without turning points inside are
segments of flags, and the cone criterion applies.

* `GarsideBaxter.Orthoscheme.Fan.isMidpointCN_of_leaf`: the theorem.
-/

open Module Set EMetric
open GarsideBaxter.CATZero

namespace GarsideBaxter.Orthoscheme.Fan

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite V]
  {P : Set (Submodule K V)}

/-- Centring does not increase distances. -/
theorem dist_centre_le (p q : Fan P) : dist p.centre q.centre ≤ dist p q :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).1
    (by rw [dist_sq_eq_centre_add p q]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ)
      (finrank K V)) (sq_nonneg (p.flag.mean - q.flag.mean))])

/-- The centred points form a closed set. -/
theorem isClosed_centred : IsClosed {p : Fan P | p.flag.mean = 0} := by
  have h : Continuous fun p : Fan P => p.flag.mean := by
    have := (lipschitzWith_flag (P := P)).continuous
    unfold WeightedFlag.mean
    fun_prop
  exact isClosed_eq h continuous_const

/-- The centred points form a proper space. -/
instance : ProperSpace {p : Fan P // p.flag.mean = 0} :=
  ⟨fun c r => (isClosed_centred (P := P)).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_closedBall c.1 r)⟩

/-- Any two centred points are joined by a geodesic of centred points. -/
theorem exists_isGeodesic_centred (p q : {p : Fan P // p.flag.mean = 0}) :
    ∃ (γ : ℝ → {p : Fan P // p.flag.mean = 0}) (L : ℝ), IsGeodesic γ L p q := by
  obtain ⟨γ, hγ⟩ := exists_isGeodesic p.1 q.1
  have hfix : ∀ x : {p : Fan P // p.flag.mean = 0}, x.1.centre = x.1 := fun x =>
    Fan.ext (WeightedFlag.centre_eq_self x.2)
  refine ⟨fun t => ⟨(γ t).centre, mean_flag_centre _⟩, dist p.1 q.1, isGeodesic_of_dist_le hγ.1
    (Subtype.ext (by rw [hγ.2.1]; exact hfix p)) (Subtype.ext (by rw [hγ.2.2.1]; exact hfix q))
    (fun s t hs hst ht => ?_) le_rfl⟩
  refine (dist_centre_le (γ s) (γ t)).trans ?_
  rw [dist_geodesic hγ ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 hst)]

/-- A centred flag other than the constant `0` has a level other than `⊥` and `⊤`. -/
theorem _root_.GarsideBaxter.Orthoscheme.WeightedFlag.exists_level_ne {v : WeightedFlag K V}
    (h0 : v.mean = 0) (hne : v ≠ .const 0) : ∃ s, v.level s ≠ ⊥ ∧ v.level s ≠ ⊤ := by
  by_contra! h
  obtain ⟨b, a, -, hv, -⟩ := WeightedFlag.exists_common_adapted v v
  have hle : ∀ i j, a i ≤ a j := fun i j => le_of_not_gt fun hlt => by
    have hi : b i ∈ v.level (a i) := (hv.apply_basis i).ge
    have htop := h (a i) fun e => b.ne_zero i ((Submodule.mem_bot K).1 (e ▸ hi))
    have hj : b j ∈ v.level (a i) := htop ▸ Submodule.mem_top
    rw [WeightedFlag.mem_level, hv.apply_basis, WithTop.coe_le_coe] at hj
    exact hlt.not_ge hj
  refine hne (hv.eq ?_)
  have hz : ∀ i, a i = 0 := fun i => by
    have hm := WeightedFlag.mean_eq_of_adapted hv
    rw [h0, Finset.sum_congr rfl fun j _ => le_antisymm (hle j i) (hle i j), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _
        (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨i⟩).ne')] at hm
    exact hm.symm
  simpa [funext hz] using WeightedFlag.adapted_const b (0 : ℝ)

/-- The real line satisfies the midpoint inequality. -/
theorem isMidpointCN_real : IsMidpointCN ℝ := by
  intro z x y γ L h
  have hm : L / 2 ∈ Icc 0 L := ⟨by linarith [h.1], by linarith [h.1]⟩
  have hl := dist_geodesic h (left_mem_Icc.2 h.1) hm
  have hr := dist_geodesic h hm (right_mem_Icc.2 h.1)
  have hL := length_eq_dist h
  rw [h.2.1, Real.dist_eq] at hl
  rw [h.2.2.1, Real.dist_eq] at hr
  rw [Real.dist_eq] at hL
  have e₁ : (x - γ (L / 2)) ^ 2 = L ^ 2 / 4 := by
    rw [← sq_abs, hl, sq_abs]; ring
  have e₂ : (γ (L / 2) - y) ^ 2 = L ^ 2 / 4 := by
    rw [← sq_abs, hr, sq_abs]; ring
  have e₃ : (x - y) ^ 2 = L ^ 2 := by rw [← sq_abs, ← hL]
  simp only [← dist_edist, Real.dist_eq, sq_abs]
  have hmid : x + y - 2 * γ (L / 2) = 0 := by
    refine pow_eq_zero_iff two_ne_zero |>.1 ?_
    nlinarith
  rw [show γ (L / 2) = (x + y) / 2 by linarith]
  nlinarith

/-- A fan satisfies the midpoint inequality as soon as the cone of its centred points does. -/
theorem isMidpointCN_of_centred (h : IsMidpointCN {p : Fan P // p.flag.mean = 0}) :
    IsMidpointCN (Fan P) := by
  refine isMidpointCN_prod
    (π := fun p : Fan P => (⟨p.centre, mean_flag_centre p⟩ : {p : Fan P // p.flag.mean = 0}))
    (π' := fun p => √(finrank K V) * p.flag.mean) (fun f g => ?_) h isMidpointCN_real
  rw [dist_sq_eq_centre_add, Real.dist_eq, sq_abs, ← mul_sub, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rfl

/-- **The cone theorem.** A fan satisfies the midpoint inequality if it does so in small balls
about the points with a proper level and if every turning point has with each point a compatible
leaf pair, a line and a complementary hyperplane, whose fan satisfies it. -/
theorem isMidpointCN_of_leaf
    (hloc : ∀ p : Fan P, ∀ s, p.flag.level s ≠ ⊥ → p.flag.level s ≠ ⊤ → ∃ ρ > 0, IsCNBall p ρ)
    (hleaf : ∀ z w : Fan P, z.IsTurning → ∃ E H : Submodule K V, IsCompl E H ∧
      finrank K E = 1 ∧ (∀ W ∈ P, W ⊔ E ∈ P) ∧ (∀ W ∈ P, W ⊓ H ∈ P) ∧
      IsMidpointCN (Fan {W ∈ P | E ≤ W ∨ W ≤ H}) ∧
      ∀ v ∈ ({z, w} : Set (Fan P)), ∀ s, E ≤ v.flag.level s ∨ v.flag.level s ≤ H) :
    IsMidpointCN (Fan P) := by
  intro z x y γ L hγ
  refine isMidpointCN_of_centred ?_ z x y γ L hγ
  let o : {p : Fan P // p.flag.mean = 0} :=
    ⟨(z.const 0).centre, mean_flag_centre _⟩
  have ho : o.1.flag = WeightedFlag.const 0 := by
    have h0 : (WeightedFlag.const 0 : WeightedFlag K V).mean = 0 := by
      obtain ⟨b, a, -, -, -⟩ := WeightedFlag.exists_common_adapted z.flag z.flag
      rw [WeightedFlag.mean_eq_of_adapted (WeightedFlag.adapted_const b (0 : ℝ))]
      simp
    rw [flag_centre, flag_const, WeightedFlag.centre_eq_self h0]
  have hball : ∀ q : {p : Fan P // p.flag.mean = 0}, q ≠ o → ∃ ρ > 0, IsCNBall q.1 ρ := by
    intro q hq
    obtain ⟨s, h0, h1⟩ := WeightedFlag.exists_level_ne q.2 fun h =>
      hq (Subtype.ext (Fan.ext (h.trans ho.symm)))
    exact hloc q.1 s h0 h1
  have hι : Isometry (Subtype.val : {p : Fan P // p.flag.mean = 0} → Fan P) :=
    isometry_subtype_coe
  have hcomp : ∀ {g : ℝ → {p : Fan P // p.flag.mean = 0}} {ℓ : ℝ}
      {a b : {p : Fan P // p.flag.mean = 0}}, IsGeodesic g ℓ a b →
        IsGeodesic (fun t => (g t).1) ℓ a.1 b.1 := fun {g ℓ a b} h =>
    ⟨h.1, congrArg Subtype.val h.2.1, congrArg Subtype.val h.2.2.1, fun s hs t ht =>
      (hι.edist_eq _ _).trans (h.2.2.2 s hs t ht)⟩
  refine (isCone_centred ho).isMidpointCN exists_isGeodesic_centred (fun q hq => ?_)
    (fun q => q.1.IsTurning) ?_ ?_
  · obtain ⟨ρ, hρ, hb⟩ := hball q hq
    exact ⟨ρ, hρ, fun a _ b _ => exists_isGeodesic_centred a b,
      fun u hu a ha b hb' g ℓ hg =>
        hb.sq_dist_geodesic_mid_le u.1 hu a.1 ha b.1 hb' _ ℓ (hcomp hg)⟩
  · intro u w hu hsh g g' ℓ ℓ' hg hg' s hs
    obtain ⟨E, H, hEH, hE, hsup, hinf, hcn, hc⟩ := hleaf u.1 w.1 hu
    obtain ⟨e, he0, hespan⟩ := finrank_eq_one_iff'.1 hE
    have hEe : E = Submodule.span K {(e : V)} := by
      refine le_antisymm (fun r hr => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 e.2)
      obtain ⟨c, hc⟩ := hespan ⟨r, hr⟩
      exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩
    have : Module.Finite K V := Module.Finite.of_finite
    obtain ⟨φ, hφe, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (x := (e : V)) (p := H)
      (fun h => he0 (Subtype.ext (Submodule.disjoint_def.1 hEH.disjoint _ e.2 h))) inferInstance
    have hker : φ.ker = H := by
      refine le_antisymm (fun r hr => ?_) (LinearMap.le_ker_iff_map.2 hφ)
      obtain ⟨r₁, h₁, r₂, h₂, rfl⟩ := Submodule.mem_sup.1 (hEH.sup_eq_top ▸ Submodule.mem_top :
        r ∈ E ⊔ H)
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hEe ▸ h₁)
      have h₂' : φ r₂ = 0 := LinearMap.le_ker_iff_map.2 hφ h₂
      simp only [LinearMap.mem_ker, map_add, map_smul, h₂', add_zero, smul_eq_mul,
        mul_eq_zero] at hr
      simpa [hr.resolve_right hφe] using h₂
    have hmem : ∀ W : Submodule K V, E ≤ W ↔ (e : V) ∈ W := fun W =>
      ⟨fun h => h e.2, fun h => hEe.le.trans ((Submodule.span_singleton_le_iff_mem _ _).2 h)⟩
    subst hker
    simp only [hmem] at hc
    rw [show {W | W ∈ P ∧ (E ≤ W ∨ W ≤ φ.ker)} = {W | W ∈ P ∧ ((e : V) ∈ W ∨ W ≤ φ.ker)} from
      Set.ext fun W => by simp [hmem]] at hcn
    have hin : ∀ {g : ℝ → {p : Fan P // p.flag.mean = 0}} {ℓ : ℝ}, IsGeodesic g ℓ u w →
        ∀ r ∈ Ioo 0 ℓ, ∃ ρ > 0, IsCNBall (g r).1 ρ := by
      intro g ℓ hg r hr
      have hr' : r ∈ Icc 0 ℓ := Ioo_subset_Icc_self hr
      refine hball _ (hsh.of_between ?_).1
      rw [← length_eq_dist hg]
      conv_lhs => rw [← hg.2.1, ← hg.2.2.1]
      rw [dist_geodesic hg (left_mem_Icc.2 hg.1) hr', dist_geodesic hg hr' (right_mem_Icc.2 hg.1),
        zero_sub, abs_neg, abs_of_pos hr.1, abs_sub_comm, abs_of_nonneg (by linarith [hr.2])]
      ring
    exact Subtype.ext (geodesic_unique_of_compatible (hcomp hg) (hin hg) hφe
      (by simpa [hEe] using hsup) hinf hcn
      (fun a b => (exists_isGeodesic a b).imp fun _ h => ⟨_, h⟩)
      (hc u.1 (Or.inl rfl)) (hc w.1 (Or.inr rfl)) (hcomp hg') (hin hg') hs)
  · intro a b g g' ℓ _ hg hg' hn hn' s hs
    exact Subtype.ext (eqOn_of_not_isTurning (hcomp hg) (hcomp hg') hn hn' hs)

end GarsideBaxter.Orthoscheme.Fan
