/-
The jump of the windings of a disk across a closed curve of one boundary arc.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Jump
import Mathlib.Topology.TietzeExtension

/-!
# The jump across a circle

Let a disk of tuples run on a family of closed curves along its left boundary arc and in a closed
set along its right one.  At a point of a curve off the closed set the windings jump by the
passages of the left arc.  This is the jump formula of `FloerAnalysis.hasJump_upper` without a
second family of curves: on the closed set the ratio of the two side points stays near one, so that
its argument is a continuous function of the tuple.

## Main results

* `BorderedFloer.Isotopy.exists_continuous_sum`: sums of real functions over a tuple.
* `BorderedFloer.Isotopy.hasJump_circle`: the jump.
-/

open Set Filter Metric Topology Complex HeegaardFloer HeegaardFloer.ModelDisk
  HeegaardFloer.DivisorLift FloerAnalysis
open scoped Manifold ContDiff Real

noncomputable section

namespace BorderedFloer.Isotopy

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- A real function that is continuous on a closed set has a continuous sum over the tuples in the
set. -/
theorem exists_continuous_sum [NormalSpace S] {K : Set S} (hK : IsClosed K) {h : S → ℝ}
    (hh : ContinuousOn h K) (d : ℕ) : ∃ F : SymmetricProductSpace S d → ℝ, Continuous F ∧
      ∀ P : Fin d → S, (∀ k, P k ∈ K) → F (SymmetricProductSpace.mk P) = ∑ k, h (P k) := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK ⟨K.domRestrict h, hh.domRestrict⟩
  have hsum : Continuous fun P : Fin d → S => ∑ k, g (P k) := by fun_prop
  have hcongr : ∀ P P' : Fin d → S, SymmetricProductSpace.mk P = SymmetricProductSpace.mk P' →
      ∑ k, g (P k) = ∑ k, g (P' k) := fun P P' e => by
    obtain ⟨σ, rfl⟩ := (mk_fibres P P').1 e
    exact (Equiv.sum_comp σ fun k => g (P k)).symm
  have hq := SymmetricProductSpace.isQuotientMap_mk (S := S) (d := d)
  refine ⟨hq.lift ⟨_, hsum⟩ hcongr, (hq.lift ⟨_, hsum⟩ hcongr).continuous, fun P hP => ?_⟩
  have e1 : hq.lift ⟨_, hsum⟩ hcongr (SymmetricProductSpace.mk P) = ∑ k, g (P k) :=
    DFunLike.congr_fun (hq.lift_comp ⟨_, hsum⟩ hcongr) P
  rw [e1]
  exact Finset.sum_congr rfl fun k _ => DFunLike.congr_fun hg ⟨P k, hP k⟩

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [CompactSpace S]

/-- **The jump.** Let the disk run on the curves `b` with the angles `vb` along its left arc and in
the closed set `A` along its right one.  Across `b k₀` its windings jump off `A` by the passages of
the angles. -/
theorem hasJump_circle {b : Fin d → Circle → S} (hb : CurveFamily.IsCurveFamily b) {A : Set S}
    (hA : IsClosed A) {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {vb : Fin d → ℝ → ℝ} (hvb : IsBoundaryLift b u (π / 2) (3 * π / 2) vb)
    (hright : ∀ t ∈ Icc (-(π / 2)) (π / 2), ∀ P, SymmetricProductSpace.mk P =
      diskExtension u (Complex.exp (t * Complex.I)) → ∀ k, P k ∈ A) {f : S → ℤ}
    (hf : ∀ a ∉ A ∪ ⋃ k, range (b k), HasWindingAt a u (f a)) {k₀ : Fin d} {θ : ℝ}
    (hp : b k₀ (Circle.exp θ) ∉ A) :
    HasJump f (b k₀) θ (crossCount θ (vb k₀ (π / 2)) (vb k₀ (3 * π / 2))) := by
  have hπ := neg_pi_div_two_le_pi_div_two
  have hπ' := pi_div_two_le_three_pi_div_two
  set p := b k₀ (Circle.exp θ) with hpdef
  set K := A ∪ ⋃ j ∈ ({k₀}ᶜ : Set (Fin d)), range (b j) with hKdef
  have hK : IsClosed K := hA.union ((Set.toFinite _).isClosed_biUnion fun j _ =>
    (isCompact_range (hb.continuous j)).isClosed)
  have hpK : p ∉ K := by
    rintro (h | h)
    · exact hp h
    · simp only [mem_iUnion] at h
      obtain ⟨j, hj, hs⟩ := h
      exact Set.disjoint_left.1 (hb.disjoint (show j ≠ k₀ from hj)) hs ⟨_, rfl⟩
  have hcover : ∀ s ∈ A ∪ ⋃ k, range (b k), s ∈ K ∪ range (b k₀) := by
    rintro s (h | h)
    · exact .inl (.inl h)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      rcases eq_or_ne k k₀ with rfl | hne
      · exact .inr hk
      · exact .inl (.inr (mem_biUnion (x := k) hne hk))
  -- the tuples at the ends
  have htuple : ∀ t, t = π / 2 ∨ t = 3 * π / 2 → ∀ k, b k (Circle.exp (vb k t)) ∈ A := by
    rintro t (rfl | rfl)
    · exact hright _ (right_mem_Icc.2 hπ) _ (hvb.2 _ (left_mem_Icc.2 hπ'))
    · refine hright _ (left_mem_Icc.2 hπ) _ ((hvb.2 _ (right_mem_Icc.2 hπ')).trans ?_)
      rw [ModelDisk.exp_three_pi_div_two_mul_I, ModelDisk.exp_neg_pi_div_two_mul_I]
  have hangle : ∀ t, t = π / 2 ∨ t = 3 * π / 2 → ∀ i : ℤ, vb k₀ t ≠ θ + i * (2 * π) := by
    intro t ht i he
    refine hp ?_
    rw [hpdef, show Circle.exp θ = Circle.exp (vb k₀ t) from
      Circle.exp_eq_exp.2 ⟨-i, by rw [he]; push_cast; ring⟩]
    exact htuple t ht k₀
  -- a section of the lines
  obtain ⟨G, hG, hGl⟩ := exists_lift p SymmetricProductSpace.isQuotientMap_mk mk_fibres
    (isCompact_closedBall (0 : ℂ) 1)
    (fun z hz t ht => (convex_closedBall (0 : ℂ) 1).smul_mem_of_zero_mem
      (mem_closedBall_self zero_le_one) hz ht)
    (MultiplicityUnique.continuousOn_diskExtension u)
  have hcurve : ∀ z : ℂ, ‖z‖ = 1 → ∀ P, SymmetricProductSpace.mk P = diskExtension u z →
      ∀ k, P k ∈ A ∪ ⋃ k, range (b k) := by
    intro z hz P hP k
    have hz' : Complex.exp (z.arg * Complex.I) = z := by
      simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
    have hleft : ∀ t ∈ Icc (π / 2) (3 * π / 2), Complex.exp (t * Complex.I) = z →
        P k ∈ A ∪ ⋃ k, range (b k) := fun t ht e => by
      obtain ⟨σ, rfl⟩ := (mk_fibres _ P).1 ((hvb.2 t ht).trans (e ▸ hP.symm))
      exact .inr (mem_iUnion.2 ⟨σ k, _, rfl⟩)
    have h1 := Complex.neg_pi_lt_arg z
    have h2 := Complex.arg_le_pi z
    rcases le_total (π / 2) z.arg with h | h
    · exact hleft _ ⟨h, by linarith⟩ hz'
    rcases le_total (-(π / 2)) z.arg with h' | h'
    · exact .inl (hright _ ⟨h', h⟩ P (hP.trans (by rw [hz'])) k)
    · refine hleft (z.arg + 2 * π) ⟨by linarith, by linarith⟩ ?_
      rw [← hz']
      push_cast
      rw [hz', add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hz']
  obtain ⟨ε, hεt, hside⟩ := exists_sidePoint_eq (b k₀) θ
  filter_upwards [hside, hεt.eventually (eventually_sideRatio (hb.injective k₀) (hb.contMDiff k₀) θ
    (hb.velocity_ne_zero k₀ _) hK hpK)] with η ⟨h1, h2⟩ h
  obtain ⟨hforms, hre, hcont⟩ := h _ rfl
  set κ := (ε η : ℂ) * (Complex.I * velocity (b k₀) (Circle.exp θ)) with hκ
  have hwind : ∀ μ, μ = κ ∨ μ = -κ →
      HasWinding (fun z => pencilEval μ (G z)) (f (pencilPoint p μ)) := by
    intro μ hμ
    have hoff : ∀ s ∈ A ∪ ⋃ k, range (b k), s ≠ pencilPoint p μ := by
      intro s hs e
      have h := hforms s (hcover s hs)
      rcases hμ with rfl | rfl
      · exact h.1 ((pencilForm_eq_zero_iff p _).2 e)
      · exact h.2 ((pencilForm_eq_zero_iff p _).2 e)
    exact hasWinding_pencilEval_of_hasDiscWinding hG hGl
      (fun z hz P hP k => hoff _ (hcurve z (mem_sphere_zero_iff_norm.1 hz) P hP k))
      (hf _ fun hm => hoff _ hm rfl)
  -- the arguments along the two arcs
  set R := pencilRatio p κ
  have hcR : ∀ s ∈ K, ContinuousAt (fun s => (R s).arg) s := fun s hs =>
    ContinuousAt.comp (g := Complex.arg) (f := R)
      (continuousAt_arg (mem_slitPlane_iff.2 (.inl (hre s hs))))
      (continuousAt_pencilRatio (hforms s (.inl hs)).2)
  obtain ⟨F, hFc, hF⟩ := exists_continuous_sum hA (h := fun s => (R s).arg)
    (fun s hs => (hcR s (.inl hs)).continuousWithinAt) d
  set N : Fin d → ℝ → ℤ := fun k φ => if k = k₀ then ⌈(φ - θ) / (2 * π)⌉ - 1 else 0 with hN
  have hNc : ∀ k, Continuous fun φ : ℝ => (R (b k (Circle.exp φ))).arg + 2 * π * (N k φ : ℝ) := by
    intro k
    rcases eq_or_ne k k₀ with rfl | hne
    · simpa only [hN, if_pos] using hcont
    · simp only [hN, if_neg hne]
      refine Continuous.add (continuous_iff_continuousAt.2 fun φ => ?_) continuous_const
      exact ContinuousAt.comp (g := fun s => (R s).arg) (f := fun φ : ℝ => b k (Circle.exp φ))
        (hcR _ (.inr (mem_biUnion (x := k) hne ⟨_, rfl⟩)))
        ((hb.continuous k).comp Circle.exp.continuous).continuousAt
  set g : ℂ → ℂ := fun z => pencilEval κ (G z) / pencilEval (-κ) (G z) with hgdef
  have hgR : ∀ t : ℝ, ∀ P, SymmetricProductSpace.mk P =
      diskExtension u (Complex.exp (t * Complex.I)) →
      g (Complex.exp (t * Complex.I)) = ∏ k, R (P k) := fun t P hP => by
    obtain ⟨α, hα, e⟩ := hGl _ (by simp [Complex.norm_exp_ofReal_mul_I]) P hP
    simp only [hgdef, e, pencilEval_smul_coordVec, R, pencilRatio, Finset.prod_div_distrib]
    rw [mul_div_mul_left _ _ hα]
  have hRne : ∀ s ∈ A ∪ ⋃ k, range (b k), R s ≠ 0 := fun s hs =>
    div_ne_zero (hforms s (hcover s hs)).1 (hforms s (hcover s hs)).2
  have hexp : ∀ (t : ℝ) (P : Fin d → S) (m : Fin d → ℤ), SymmetricProductSpace.mk P =
      diskExtension u (Complex.exp (t * Complex.I)) →
      Complex.exp ((∑ k, ((R (P k)).arg + 2 * π * (m k : ℝ)) : ℝ) * Complex.I) =
        g (Complex.exp (t * Complex.I)) / ‖g (Complex.exp (t * Complex.I))‖ := fun t P m hP => by
    rw [hgR t P hP, norm_prod, Complex.ofReal_prod, ← Finset.prod_div_distrib]
    push_cast
    rw [Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [add_mul, Complex.exp_add,
      show 2 * (π : ℂ) * (m k : ℂ) * Complex.I = (m k : ℂ) * (2 * π * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hn : ((‖R (P k)‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2
      (hRne _ (hcurve _ (Complex.norm_exp_ofReal_mul_I t) P hP k)))
    rw [eq_div_iff hn, mul_comm, Complex.norm_mul_exp_arg_mul_I]
  have hg : HasWinding g (crossCount θ (vb k₀ (π / 2)) (vb k₀ (3 * π / 2))) := by
    refine ⟨fun t => F (diskExtension u (Complex.exp (t * Complex.I))), fun t =>
      ∑ k, ((R (b k (Circle.exp (vb k t)))).arg + 2 * π * (N k (vb k t) : ℝ)), ?_,
      continuousOn_finsetSum _ fun k _ => (hNc k).comp_continuousOn (hvb.1 k), fun t ht => ?_,
      fun t ht => hexp t _ _ (hvb.2 t ht), ?_⟩
    · exact hFc.comp_continuousOn ((MultiplicityUnique.continuousOn_diskExtension u).comp
        (by fun_prop) fun t _ => by simp [Complex.norm_exp_ofReal_mul_I])
    · obtain ⟨P, hP⟩ := SymmetricProductSpace.isQuotientMap_mk.surjective
        (diskExtension u (Complex.exp (t * Complex.I)))
      simp only
      rw [← hP, hF P (hright t ht P hP)]
      simpa using hexp t P (fun _ => 0) hP
    · have e1 := hF _ (htuple (π / 2) (.inl rfl))
      have e2 := hF _ (htuple (3 * π / 2) (.inr rfl))
      rw [hvb.2 _ (left_mem_Icc.2 hπ')] at e1
      rw [hvb.2 _ (right_mem_Icc.2 hπ'), ModelDisk.exp_three_pi_div_two_mul_I,
        ← ModelDisk.exp_neg_pi_div_two_mul_I] at e2
      have hs : ∀ t, ∑ k, (N k (vb k t) : ℝ) = ((⌈(vb k₀ t - θ) / (2 * π)⌉ - 1 : ℤ) : ℝ) :=
        fun t => by
        rw [Finset.sum_eq_single k₀ (fun k _ hk => by simp [hN, hk]) (by simp)]
        simp [hN]
      simp only [e1, e2, Finset.sum_add_distrib, ← Finset.mul_sum, hs,
        ← ceil_sub_ceil_eq_crossCount (hangle _ (.inl rfl)) (hangle _ (.inr rfl))]
      push_cast
      ring
  have := ((hg.mul (hwind (-κ) (.inr rfl))).congr (h := fun z => pencilEval κ (G z))
    fun z hz => by rw [div_mul_cancel₀ _ ((hwind (-κ) (.inr rfl)).ne_zero hz)]).unique
      (hwind κ (.inl rfl))
  rw [← h1, ← h2]
  show f (pencilPoint p κ) - f (pencilPoint p (-κ)) = _
  omega

end BorderedFloer.Isotopy
