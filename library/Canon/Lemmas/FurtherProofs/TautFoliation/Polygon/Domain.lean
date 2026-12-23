/-
The class of the disc of a polygon at the product structure and its one orbit.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Polygon.Model

/-!
# One orbit for a polygon

The disc of a polygon at the product structure takes each inner point of the polygon once, so its
domain is the indicator of the polygon.  Over all classes with this domain its translates are the
only orbit.

## Main results

* `FurtherProofs.TautFoliation.PolygonModel.exists_singleton`: the one orbit.
-/

noncomputable section

namespace FurtherProofs.TautFoliation

open Set Metric Complex Filter SymmetricProductSpace
open HeegaardFloer HeegaardFloer.ModelDisk FloerAnalysis
open FloerAnalysis.NICE
open scoped Manifold ContDiff Topology ComplexConjugate

variable {n : ℕ}

namespace PolygonAngles

variable (K : PolygonAngles n)

/-- Every point of the circle is on a side. -/
theorem exists_mem_arc {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (∃ k : Fin n, ζ ∈ arc (K.θ (2 * k)) (K.θ (2 * k + 1))) ∨
      ∃ k : Fin n, ζ ∈ arc (K.θ (2 * k + 1)) (K.θ (2 * k + 1 + 1)) := by
  obtain ⟨t, ht, rfl⟩ := exists_circlePoint_eq (K.θ 0) hζ
  have h2 : t < K.θ (2 * n) := by simpa [← K.add_turn] using ht.2
  classical
  have hex : ∃ m, t < K.θ m := ⟨_, h2⟩
  set m := Nat.find hex
  have hm : t < K.θ m := Nat.find_spec hex
  have hm0 : m ≠ 0 := fun h0 => absurd (h0 ▸ hm) (not_lt.2 ht.1)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hkt : K.θ k ≤ t := not_lt.1 (Nat.find_min hex (show k < m by omega))
  have hkn : k < 2 * n := K.strictMono.lt_iff_lt.1 (hkt.trans_lt h2)
  rw [hk] at hm
  rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
  · exact Or.inl ⟨⟨l, by omega⟩, t, ⟨hkt, hm.le⟩, rfl⟩
  · exact Or.inr ⟨⟨l, by omega⟩, t, ⟨hkt, hm.le⟩, rfl⟩

/-- The members of the pencil on the circle have different roots. -/
theorem nodup_roots_pencil {w : ℂ} (hw : ‖w‖ = 1) : (K.pencil w).roots.Nodup := by
  have key : ∀ K' : PolygonAngles n, w ∈ arc K'.total K'.rotate.total →
      (K'.pencil w).roots.Nodup := fun K' h => by
    obtain ⟨s, hs, hr⟩ := K'.exists_roots_pencil h
    rw [hr, Multiset.nodup_map_iff_inj_on Finset.univ.nodup]
    exact fun i _ j _ h => K'.injective_circlePoint hs h
  obtain ⟨t, ht, rfl⟩ := exists_circlePoint_eq K.total hw
  rcases le_total t K.rotate.total with h | h
  · exact key K ⟨t, ⟨ht.1, h⟩, rfl⟩
  · rw [← K.pencil_rotate]
    exact key K.rotate ⟨t, ⟨h, ht.2.le.trans K.total_rotate_rotate.ge⟩, rfl⟩

/-- The parameter of the member of the pencil that vanishes at a point. -/
def parameter (ζ : ℂ) : ℂ := -(K.base.eval ζ / K.slope.eval ζ)

/-- The member of the pencil through a point. -/
theorem eval_pencil_eq_zero_iff {ζ w : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    (K.pencil w).eval ζ = 0 ↔ w = K.parameter ζ := by
  have h := K.eval_slope_ne_zero hζ
  rw [parameter, ← neg_div, eq_div_iff h, pencil, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C]
  constructor <;> intro h' <;> linear_combination h'

/-- The parameter of an inner point is an inner point. -/
theorem norm_parameter_lt {ζ : ℂ} (hζ : ‖ζ‖ < 1) : ‖K.parameter ζ‖ < 1 := by
  rw [parameter, norm_neg, norm_div, div_lt_one (norm_pos_iff.2 (K.eval_slope_ne_zero hζ.le))]
  exact K.norm_eval_base_lt hζ

/-- The numerator of the derivative of the parameter. -/
def critical : Polynomial ℂ :=
  K.base.derivative * K.slope - K.base * K.slope.derivative

/-- The derivative of the parameter. -/
theorem hasDerivAt_parameter {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    HasDerivAt K.parameter (-(K.critical.eval ζ / K.slope.eval ζ ^ 2)) ζ := by
  exact ((K.base.hasDerivAt ζ).fun_div (K.slope.hasDerivAt ζ)
    (K.eval_slope_ne_zero hζ)).fun_neg.congr_deriv (by simp [critical])

/-- A point where the derivative of the parameter does not vanish is a simple root of the member
through it, and conversely. -/
theorem count_roots_pencil {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    (K.pencil (K.parameter ζ)).roots.count ζ = 1 ↔ K.critical.eval ζ ≠ 0 := by
  have hs := K.eval_slope_ne_zero hζ
  have h0 := (K.monic_pencil (K.parameter ζ)).ne_zero
  have hr : (K.pencil (K.parameter ζ)).IsRoot ζ := (K.eval_pencil_eq_zero_iff hζ).2 rfl
  have hpos := (Polynomial.rootMultiplicity_pos h0).2 hr
  have hd : (K.pencil (K.parameter ζ)).derivative.eval ζ * K.slope.eval ζ = K.critical.eval ζ := by
    simp only [pencil, parameter, critical, Polynomial.derivative_add, Polynomial.derivative_C_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub]
    field_simp
    ring
  rw [Polynomial.count_roots, ← hd, mul_ne_zero_iff_right hs]
  have h1 := Polynomial.one_lt_rootMultiplicity_iff_isRoot (p := K.pencil (K.parameter ζ)) (t := ζ)
    h0
  constructor
  · intro h h'
    exact absurd (h1.2 ⟨hr, h'⟩) (by omega)
  · intro h
    by_contra hne
    exact h (h1.1 (by omega)).2

/-- The derivative of the parameter vanishes at finitely many points. -/
theorem critical_ne_zero : K.critical ≠ 0 := fun h => by
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hs := K.eval_slope_ne_zero h1.le
  have hw : ‖K.parameter 1‖ = 1 := by
    rw [parameter, norm_neg, norm_div, K.norm_eval_base_eq h1, div_self (norm_ne_zero_iff.2 hs)]
  have hmem : (1 : ℂ) ∈ (K.pencil (K.parameter 1)).roots :=
    K.mem_roots_pencil.2 ((K.eval_pencil_eq_zero_iff h1.le).2 rfl)
  refine (K.count_roots_pencil h1.le).1 ?_ (by rw [h]; simp)
  exact Multiset.count_eq_one_of_mem (K.nodup_roots_pencil hw) hmem

/-- The parameter has an inverse near a point that is not critical. -/
theorem exists_inverse_parameter {ζ₀ : ℂ} (hζ : ‖ζ₀‖ < 1) (hne : K.critical.eval ζ₀ ≠ 0) :
    ∃ (L : ℂ → ℂ) (l : ℂ), l ≠ 0 ∧ HasDerivAt L l (K.parameter ζ₀) ∧
      L (K.parameter ζ₀) = ζ₀ ∧
      ∀ᶠ w in 𝓝 (K.parameter ζ₀), ‖L w‖ < 1 ∧ K.parameter (L w) = w := by
  have hder := K.hasDerivAt_parameter hζ.le
  have hne' : -(K.critical.eval ζ₀ / K.slope.eval ζ₀ ^ 2) ≠ 0 :=
    neg_ne_zero.2 (div_ne_zero hne (pow_ne_zero 2 (K.eval_slope_ne_zero hζ.le)))
  have hd : DifferentiableOn ℂ K.parameter (ball 0 1) := fun ζ h =>
    (K.hasDerivAt_parameter (mem_ball_zero_iff.1 h).le).differentiableAt.differentiableWithinAt
  have hstrict : HasStrictDerivAt K.parameter _ ζ₀ :=
    ((hd.analyticAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hζ))).contDiffAt (n := 1)
      ).hasStrictDerivAt' hder one_ne_zero
  have hl := hstrict.to_localInverse hne'
  have h0 : hstrict.localInverse K.parameter _ ζ₀ hne' (K.parameter ζ₀) = ζ₀ :=
    (hstrict.eventually_left_inverse hne').self_of_nhds
  refine ⟨_, _, inv_ne_zero hne', hl.hasDerivAt, h0, ?_⟩
  filter_upwards [hl.hasDerivAt.continuousAt.preimage_mem_nhds
    (isOpen_ball.mem_nhds (x := hstrict.localInverse K.parameter _ ζ₀ hne' (K.parameter ζ₀))
      (by rw [h0]; exact mem_ball_zero_iff.2 hζ)),
    hstrict.eventually_right_inverse hne'] with w hw hw'
  exact ⟨mem_ball_zero_iff.1 hw, hw'⟩

end PolygonAngles

namespace PolygonModel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {x y : SymmetricProductSpace S d} (M : PolygonModel n a b x y)

omit [Nonempty S] in
/-- The disc of a polygon crosses an inner point once when it is not critical. -/
theorem hasMultiplicity_one {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {p : ℂ → ℂ}
    (hp : IsDiscMap M.angles.total M.angles.rotate.total p)
    (hpts : ∀ z : closedBall (0 : ℂ) 1,
      points (u z) = (M.angles.pencil (p z)).roots.map M.chart.param + M.rest)
    {ζ₀ : ℂ} (hζ : ‖ζ₀‖ < 1) (hne : M.angles.critical.eval ζ₀ ≠ 0) :
    HasMultiplicity SymmetricProductSpace.mk (M.chart.param ζ₀) u 1 := by
  classical
  set K := M.angles
  set C := M.chart
  obtain ⟨z₀, hz₀, hpz, honly, k, hk, hpd⟩ :=
    hp.exists_preimage K.total_lt K.total_lt' (K.norm_parameter_lt hζ)
  obtain ⟨L, l, hl, hLd, hL0, hLev⟩ := K.exists_inverse_parameter hζ hne
  have hζc : ζ₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ.le
  have hz₀c : z₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz₀.le
  have hext : ∀ z ∈ closedBall (0 : ℂ) 1,
      points (diskExtension u z) = (K.pencil (p z)).roots.map C.param + M.rest := fun z hz => by
    rw [diskExtension, dif_pos hz]
    exact hpts ⟨z, hz⟩
  have hrest : C.param ζ₀ ∉ M.rest := fun h => M.rest_notMem _ h ⟨ζ₀, hζc, rfl⟩
  have hin : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ r ∈ (K.pencil (p z)).roots,
      r ∈ closedBall (0 : ℂ) 1 := fun z hz r hr => mem_closedBall_zero_iff.2
    (K.norm_le_of_eval (hp.norm_le K.total_lt K.total_lt' (mem_closedBall_zero_iff.1 hz))
      (K.mem_roots_pencil.1 hr))
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ N ≤ (K.pencil (p z)).roots,
      C.param ζ₀ ∈ N.map C.param + M.rest → ζ₀ ∈ N := fun z hz N hN h => by
    obtain ⟨r, hr, he⟩ := Multiset.mem_map.1 ((Multiset.mem_add.1 h).resolve_right hrest)
    rwa [← C.injOn (hin z hz r (Multiset.mem_of_le hN hr)) hζc he]
  have hroot : ζ₀ ∈ (K.pencil (p z₀)).roots := by
    rw [hpz]
    exact K.mem_roots_pencil.2 ((K.eval_pencil_eq_zero_iff hζ.le).2 rfl)
  refine NICE.hasMultiplicity_one C (mem_ball_zero_iff.2 hζ) hz₀
    (fun z hz => honly z z.2 ?_)
    (M := ((K.pencil (p z₀)).roots.erase ζ₀).map C.param + M.rest) ?_ (fun h => ?_)
    (hLd.comp_of_eq z₀ hpd hpz.symm) (mul_ne_zero hl hk)
    (by rw [Function.comp_apply, hpz, hL0]) ?_
  · rw [hpts] at hz
    exact (K.eval_pencil_eq_zero_iff hζ.le).1
      (K.mem_roots_pencil.1 (hmem z z.2 _ le_rfl hz))
  · rw [hext z₀ hz₀c, ← Multiset.cons_add, ← Multiset.map_cons, Multiset.cons_erase hroot]
  · have h1 := hmem z₀ hz₀c _ (Multiset.erase_le _ _) h
    rw [← Multiset.count_pos, Multiset.count_erase_self, hpz,
      (K.count_roots_pencil hζ.le).2 hne] at h1
    exact lt_irrefl _ h1
  · filter_upwards [(hpz ▸ hpd.continuousAt.tendsto).eventually hLev,
      isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₀)] with z hz hzb
    rw [hext z (ball_subset_closedBall hzb)]
    exact Multiset.mem_add.2 (Or.inl (Multiset.mem_map_of_mem _ (K.mem_roots_pencil.2
      ((K.eval_pencil_eq_zero_iff hz.1.le).2 hz.2.symm))))

/-- **One orbit for a polygon.** At the product structure a polygon has a holomorphic disc, with
domain the indicator of the polygon, and its translates are the only orbit over all classes with
this domain. -/
theorem exists_singleton (hac : ∀ k, IsClosed (a k)) (hbc : ∀ k, IsClosed (b k))
    (hda : Pairwise (Function.onFun Disjoint a)) (hdb : Pairwise (Function.onFun Disjoint b))
    (hd : Dense (offCurves a b)) {f : S → ℤ}
    (hf₁ : ∀ p ∈ offCurves a b, p ∈ M.chart.param '' ball 0 1 → f p = 1)
    (hf₀ : ∀ p ∈ offCurves a b, p ∉ M.chart.param '' closedBall 0 1 → f p = 0) :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (hW : IsWhitneyDisk (torus a) (torus b) x y u),
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u ∧
      IsDomain a b (Quot.mk _ ⟨u, hW⟩ : WhitneyClass (torus a) (torus b) x y) f ∧
      (⋃ (ψ : WhitneyClass (torus a) (torus b) x y) (_ : IsDomain a b ψ f),
        unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI (torus a) (torus b) x y ψ) =
      {{v | IsTranslate u v}} ∧
      ∃ p, IsDiscMap M.angles.total M.angles.rotate.total p ∧ ∀ z : closedBall (0 : ℂ) 1,
        points (u z) = (M.angles.pencil (p z)).roots.map M.chart.param + M.rest := by
  obtain ⟨u, hW, hu, p, hp, hpts⟩ := M.exists_whitneyDisk hda hdb
  have hrest : ∀ q ∈ M.rest, q ∉ offCurves a b := fun q hq =>
    notMem_offCurves M.mem_torus (M.points_eq ▸ Multiset.mem_add.2 (Or.inr hq))
  refine ⟨u, hW, hu, and_assoc.1 ⟨exists_singleton_of_isTranslate M.chart hd hrest
    (fun ζ hζ ho => ?_) hW hu (fun z q hq => ?_) (fun q hq hqU => ?_)
    (fun v hvW hv huU hvU => M.isTranslate hac hbc hda hdb hW hvW hu hv huU hvU) hf₁ hf₀,
    p, hp, hpts⟩⟩
  · rcases M.angles.exists_mem_arc hζ with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ho (Or.inl (mem_iUnion.2 ⟨_, M.sides.side k ζ hk⟩))
    · exact ho (Or.inr (mem_iUnion.2 ⟨_, M.sides'.side k ζ hk⟩))
  · rw [hpts, Multiset.mem_add] at hq
    refine hq.imp (fun h => ?_) id
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 h
    exact ⟨r, mem_closedBall_zero_iff.2 (M.angles.norm_le_of_eval (hp.norm_le M.angles.total_lt
      M.angles.total_lt' (mem_closedBall_zero_iff.1 z.2)) (M.angles.mem_roots_pencil.1 hr)), rfl⟩
  · -- the multiplicity is locally constant, and critical points are isolated
    obtain ⟨ζ₀, hζ₀, rfl⟩ := hqU
    have hoff : ∀ {r : S}, r ∈ offCurves a b → (∀ m, r ∉ a m) ∧ ∀ m, r ∉ b m := fun hr =>
      ⟨fun m h => hr (Or.inl (mem_iUnion.2 ⟨m, h⟩)), fun m h => hr (Or.inr (mem_iUnion.2 ⟨m, h⟩))⟩
    obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity (hoff hq).1 (hoff hq).2
      (Quot.mk _ ⟨u, hW⟩ : WhitneyClass (torus a) (torus b) x y)
    have hopen : IsOpen (offCurves a b) :=
      ((isClosed_iUnion_of_finite hac).union (isClosed_iUnion_of_finite hbc)).isOpen_compl
    have hcrit : ∀ᶠ ξ in 𝓝[≠] ζ₀, M.angles.critical.eval ξ ≠ 0 := by
      have hfin : {ξ : ℂ | M.angles.critical.eval ξ = 0}.Finite :=
        (M.angles.critical.roots.toFinset.finite_toSet).subset fun ξ hξ =>
          Multiset.mem_toFinset.2 ((Polynomial.mem_roots M.angles.critical_ne_zero).2 hξ)
      filter_upwards [nhdsWithin_le_nhds ((hfin.subset
        (sdiff_subset (t := {ζ₀}))).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl),
        self_mem_nhdsWithin] with ξ h1 h2 h3 using h1 ⟨h3, h2⟩
    have hev : ∀ᶠ ξ in 𝓝[≠] ζ₀, M.angles.critical.eval ξ ≠ 0 ∧ ξ ∈ ball (0 : ℂ) 1 ∧
        M.chart.param ξ ∈ offCurves a b ∧
        HasClassMultiplicity SymmetricProductSpace.mk a b (M.chart.param ξ)
          (Quot.mk _ ⟨u, hW⟩ : WhitneyClass (torus a) (torus b) x y) m := by
      filter_upwards [hcrit, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hζ₀),
        nhdsWithin_le_nhds (M.chart.continuous_param.continuousAt.preimage_mem_nhds
          (hopen.mem_nhds hq)),
        nhdsWithin_le_nhds (M.chart.continuous_param.continuousAt.eventually
          (CLS.eventually_hasClassMultiplicity hac hbc (hoff hq).1 (hoff hq).2 hm))]
        with ξ h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
    obtain ⟨ξ, hξne, hξ, hξoff, hξm⟩ := hev.exists
    have h1 : HasClassMultiplicity SymmetricProductSpace.mk a b (M.chart.param ξ)
        (Quot.mk _ ⟨u, hW⟩ : WhitneyClass (torus a) (torus b) x y) 1 :=
      ⟨u, hW, rfl, M.hasMultiplicity_one hp hpts (mem_ball_zero_iff.1 hξ) hξne⟩
    exact DiagramClasses.hasClassMultiplicity_unique (hoff hξoff).1 (hoff hξoff).2 hξm h1 ▸ hm

end PolygonModel

end FurtherProofs.TautFoliation
