/-
Separation of points of the plane by compact sets, through continuous logarithms.
-/
import Canon.Lemmas.ContinuousLog.Annulus
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.Clopen

/-!
# The Eilenberg criterion for separation in the plane

Let `K` be a compact subset of the complex plane and let `a`, `b` be points outside `K`.  Then
`a` and `b` lie in the same connected component of the complement of `K` if and only if the
function `z ↦ (z - a) / (z - b)` has a continuous logarithm on `K`.

## Main statements

* `Jordan.hasLogOn_div_of_mem_connectedComponentIn`: points in the same component give a
  function with a continuous logarithm (for every closed set `K`).
* `Jordan.eq_zero_of_hasLogOn_zpow_mul`: if `a` lies in a bounded component `U` of the complement
  of `K` and `(z - a) ^ d * h z` has a continuous logarithm on `K`, where `h` is continuous and
  nowhere zero on the closure of `U`, then `d = 0`.
* `Jordan.mem_connectedComponentIn_of_hasLogOn`: the converse of the criterion.
* `Jordan.mem_connectedComponentIn_union`: Janiszewski's theorem.  If two compact sets with
  connected intersection do not separate `a` from `b`, neither does their union.
* `Jordan.isPreconnected_compl_of_forall_hasLogOn`: a compact set on which every continuous
  nowhere vanishing function has a continuous logarithm does not separate the plane.
-/

open Set Metric ContinuousLog

namespace Jordan

/-! ### Preliminaries on components of the complement of a compact set -/

/-- The complement of a closed disc in the plane is preconnected. -/
theorem isPreconnected_compl_closedBall (c : ℂ) (r : ℝ) : IsPreconnected (closedBall c r)ᶜ := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [closedBall_eq_empty.2 hr, compl_empty]
    exact isPreconnected_univ
  have himg : (closedBall c r)ᶜ
      = (fun p : ℝ × ℝ => c + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ''
        (Ioi r ×ˢ (univ : Set ℝ)) := by
    ext z
    constructor
    · intro hz
      have hz' : r < ‖z - c‖ := by
        simpa [mem_closedBall, dist_eq_norm] using hz
      refine ⟨(‖z - c‖, Complex.arg (z - c)), ⟨hz', mem_univ _⟩, ?_⟩
      simp only
      rw [Complex.norm_mul_exp_arg_mul_I]
      ring
    · rintro ⟨⟨s, θ⟩, ⟨hs, -⟩, rfl⟩
      have hs0 : 0 ≤ s := hr.trans (le_of_lt hs)
      simp only [mem_compl_iff, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hs0, not_le]
      exact hs
  rw [himg]
  refine (isPreconnected_Ioi.prod isPreconnected_univ).image _ ?_
  fun_prop

/-- A connected component of an open set is open. -/
theorem isOpen_connectedComponentIn_compl {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    IsOpen (connectedComponentIn Kᶜ a) :=
  hK.isOpen_compl.connectedComponentIn

/-- The frontier of a connected component of the complement of a closed set `K` lies in `K`. -/
theorem frontier_connectedComponentIn_compl_subset {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    frontier (connectedComponentIn Kᶜ a) ⊆ K := by
  intro z hz
  by_contra hzK
  have hzo : IsOpen (connectedComponentIn Kᶜ z) := isOpen_connectedComponentIn_compl hK z
  have hzmem : z ∈ connectedComponentIn Kᶜ z := mem_connectedComponentIn hzK
  have hcl : z ∈ closure (connectedComponentIn Kᶜ a) := frontier_subset_closure hz
  obtain ⟨w, hwz, hwa⟩ := mem_closure_iff.1 hcl _ hzo hzmem
  have h1 : connectedComponentIn Kᶜ z = connectedComponentIn Kᶜ w := connectedComponentIn_eq hwz
  have h2 : connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ w := connectedComponentIn_eq hwa
  have hza : z ∈ connectedComponentIn Kᶜ a := by rw [h2, ← h1]; exact hzmem
  have hint : z ∈ interior (connectedComponentIn Kᶜ a) := by
    rw [(isOpen_connectedComponentIn_compl hK a).interior_eq]
    exact hza
  exact hz.2 hint

/-- The closure of a connected component of the complement of a closed set `K` is contained in
the union of the component and `K`. -/
theorem closure_connectedComponentIn_compl_subset {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    closure (connectedComponentIn Kᶜ a) ⊆ connectedComponentIn Kᶜ a ∪ K := by
  intro z hz
  by_cases hza : z ∈ connectedComponentIn Kᶜ a
  · exact Or.inl hza
  · refine Or.inr (frontier_connectedComponentIn_compl_subset hK a ⟨hz, ?_⟩)
    rw [(isOpen_connectedComponentIn_compl hK a).interior_eq]
    exact hza

/-- Two points outside a compact set `K` whose components in the complement are both unbounded
lie in the same component. -/
theorem mem_connectedComponentIn_of_not_isBounded {K : Set ℂ} (hK : IsCompact K) {a b : ℂ}
    (hUa : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a))
    (hUb : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ b)) :
    b ∈ connectedComponentIn Kᶜ a := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hV : IsPreconnected (closedBall (0 : ℂ) R)ᶜ := isPreconnected_compl_closedBall 0 R
  have hVK : (closedBall (0 : ℂ) R)ᶜ ⊆ Kᶜ := compl_subset_compl.2 hR
  have key : ∀ c : ℂ, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ c) →
      (closedBall (0 : ℂ) R)ᶜ ⊆ connectedComponentIn Kᶜ c := by
    intro c hc
    have : ¬ connectedComponentIn Kᶜ c ⊆ closedBall (0 : ℂ) R := fun h =>
      hc (isBounded_closedBall.subset h)
    obtain ⟨x, hxc, hxR⟩ := not_subset.1 this
    rw [connectedComponentIn_eq hxc]
    exact hV.subset_connectedComponentIn hxR hVK
  have hne : ((closedBall (0 : ℂ) R)ᶜ).Nonempty := by
    refine ⟨((|R| + 1 : ℝ) : ℂ), ?_⟩
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, Complex.norm_real, not_le]
    rw [Real.norm_of_nonneg (by positivity)]
    linarith [le_abs_self R]
  obtain ⟨x, hx⟩ := hne
  have hxa := key a hUa hx
  have hxb := key b hUb hx
  rw [connectedComponentIn_eq hxa, ← connectedComponentIn_eq hxb]
  exact mem_connectedComponentIn
    (connectedComponentIn_nonempty_iff.1 ⟨x, hxb⟩)

/-! ### From connectedness to logarithms -/

/-- If `a` is closer to `b` than to `z`, the quotient `(z - b) / (z - a)` lies in the slit
plane. -/
theorem div_mem_slitPlane {a b z : ℂ} (h : dist a b < dist z a) :
    (z - b) / (z - a) ∈ Complex.slitPlane := by
  have hza : z - a ≠ 0 := by
    have := (dist_nonneg (x := a) (y := b)).trans_lt h
    rw [dist_eq_norm] at this
    exact norm_pos_iff.1 this
  have e : (z - b) / (z - a) = 1 + (a - b) / (z - a) := by
    field_simp
    ring
  rw [e]
  refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
  have h1 : ‖(a - b) / (z - a)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hza), ← dist_eq_norm, ← dist_eq_norm]
    exact h
  have h2 : -‖(a - b) / (z - a)‖ ≤ ((a - b) / (z - a)).re :=
    neg_le_of_abs_le (Complex.abs_re_le_norm _)
  simp only [Complex.add_re, Complex.one_re]
  linarith

/-- If `a` is closer to `b` than to every point of `K`, the function `(z - b) / (z - a)` has a
continuous logarithm on `K`, namely its principal logarithm. -/
theorem hasLogOn_div_of_dist_lt {K : Set ℂ} {a b : ℂ} (h : ∀ z ∈ K, dist a b < dist z a) :
    HasLogOn (fun z => (z - b) / (z - a)) K := by
  have hne : ∀ z ∈ K, z - a ≠ 0 := by
    intro z hz
    have := (dist_nonneg (x := a) (y := b)).trans_lt (h z hz)
    rw [dist_eq_norm] at this
    exact norm_pos_iff.1 this
  have hslit : ∀ z ∈ K, (z - b) / (z - a) ∈ Complex.slitPlane := fun z hz =>
    div_mem_slitPlane (h z hz)
  refine ⟨fun z => Complex.log ((z - b) / (z - a)), ?_, fun z hz => ?_⟩
  · refine ContinuousOn.clog ?_ hslit
    exact ContinuousOn.div (by fun_prop) (by fun_prop) hne
  · rw [Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hz))]

/-- **Eilenberg's criterion, first half.** If `a` and `b` lie in the same connected component of
the complement of a closed set `K`, then `(z - a) / (z - b)` has a continuous logarithm on
`K`. -/
theorem hasLogOn_div_of_mem_connectedComponentIn {K : Set ℂ} (hK : IsClosed K) {a b : ℂ}
    (hb : b ∈ connectedComponentIn Kᶜ a) : HasLogOn (fun z => (z - a) / (z - b)) K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨fun _ => 0, continuousOn_empty _, fun x hx => (notMem_empty x hx).elim⟩
  have ha : a ∈ connectedComponentIn Kᶜ a :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨b, hb⟩)
  have hsub : connectedComponentIn Kᶜ a ⊆ Kᶜ := connectedComponentIn_subset _ _
  refine isPreconnected_connectedComponentIn.induction₂'
    (fun x y => HasLogOn (fun z => (z - x) / (z - y)) K) ?_ ?_ ha hb
  · intro x hx
    have hxK : x ∉ K := hsub hx
    have hr : 0 < infDist x K := (hK.notMem_iff_infDist_pos hKne).1 hxK
    have hball : ball x (infDist x K / 2) ∈ nhdsWithin x (connectedComponentIn Kᶜ a) :=
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity))
    filter_upwards [hball] with y hy
    rw [mem_ball] at hy
    have hdist : ∀ z ∈ K, infDist x K ≤ dist z x := fun z hz => by
      rw [dist_comm]; exact infDist_le_dist_of_mem hz
    constructor
    · refine hasLogOn_div_of_dist_lt fun z hz => ?_
      have h1 := hdist z hz
      have h2 : dist z x ≤ dist z y + dist y x := dist_triangle z y x
      linarith
    · refine hasLogOn_div_of_dist_lt fun z hz => ?_
      have h1 := hdist z hz
      rw [dist_comm x y]
      linarith
  · intro x y z _ hy _ hxy hyz
    have hyK : ∀ w ∈ K, w - y ≠ 0 := fun w hw h0 => hsub hy (by rwa [sub_eq_zero.1 h0] at hw)
    refine (hxy.mul hyz).congr fun w hw => ?_
    have := hyK w hw
    field_simp

/-! ### From logarithms to connectedness -/

/-- Let `U` be a bounded open set containing `a`, and let `G` be continuous and nowhere zero on
the closure of `U`.  If `G z = (z - a) ^ d` on the frontier of `U`, then `d = 0`. -/
theorem eq_zero_of_eqOn_frontier {U : Set ℂ} (hU : IsOpen U) (hb : Bornology.IsBounded U) {a : ℂ}
    (ha : a ∈ U) {G : ℂ → ℂ} (hG : ContinuousOn G (closure U)) (hG0 : ∀ z ∈ closure U, G z ≠ 0)
    {d : ℤ} (hfr : ∀ z ∈ frontier U, G z = (z - a) ^ d) : d = 0 := by
  classical
  obtain ⟨R, hR⟩ := hb.subset_closedBall a
  have hclR : closure U ⊆ closedBall a R := closure_minimal hR isClosed_closedBall
  have hR0 : 0 ≤ R := by
    have := hR ha
    simpa using this
  set F : ℂ → ℂ := (closure U).piecewise G (fun z => (z - a) ^ d) with hF
  have hFcont : Continuous F := by
    refine continuous_piecewise (fun z hz => ?_) (by rwa [closure_closure]) ?_
    · exact hfr z (frontier_closure_subset hz)
    · have hsub : closure (closure U)ᶜ ⊆ {z | z ≠ a} := by
        rw [closure_compl]
        intro z hz hza
        apply hz
        rw [hza]
        exact interior_mono subset_closure (by rwa [hU.interior_eq])
      refine ContinuousOn.mono ?_ hsub
      intro z hz
      exact ((continuousAt_id.sub continuousAt_const).zpow₀ d
        (Or.inl (sub_ne_zero.2 hz))).continuousWithinAt
  have hF0 : ∀ z, F z ≠ 0 := by
    intro z
    by_cases hz : z ∈ closure U
    · rw [hF, piecewise_eq_of_mem _ _ _ hz]
      exact hG0 z hz
    · rw [hF, piecewise_eq_of_notMem _ _ _ hz]
      refine zpow_ne_zero _ (sub_ne_zero.2 fun hza => hz ?_)
      rw [hza]
      exact subset_closure ha
  have hlog : HasLogOn F (closedBall a (R + 1)) :=
    hasLogOn_of_isCompact_convex (isCompact_closedBall a (R + 1)) (convex_closedBall a (R + 1))
      hFcont.continuousOn fun z _ => hF0 z
  have hsph : HasLogOn (fun p => (p - a) ^ d) (sphere a (R + 1)) := by
    refine (hlog.mono sphere_subset_closedBall).congr fun z hz => ?_
    have hz' : z ∉ closure U := fun h => by
      have h1 := hclR h
      rw [mem_closedBall] at h1
      rw [mem_sphere] at hz
      linarith
    rw [hF, piecewise_eq_of_notMem _ _ _ hz']
  exact eq_zero_of_hasLogOn_zpow_sphere (by linarith) hsph

/-- **Multiplicative independence over a bounded component.** Let `K` be compact and let `a` lie
in a bounded component `U` of the complement of `K`.  If `(z - a) ^ d * h z` has a continuous
logarithm on `K`, where `h` is continuous and nowhere zero on the closure of `U`, then
`d = 0`. -/
theorem eq_zero_of_hasLogOn_zpow_mul {K : Set ℂ} (hK : IsCompact K) {a : ℂ} (ha : a ∉ K)
    (hbdd : Bornology.IsBounded (connectedComponentIn Kᶜ a)) {h : ℂ → ℂ}
    (hh : ContinuousOn h (closure (connectedComponentIn Kᶜ a)))
    (hh0 : ∀ z ∈ closure (connectedComponentIn Kᶜ a), h z ≠ 0) {d : ℤ}
    (hlog : HasLogOn (fun z => (z - a) ^ d * h z) K) : d = 0 := by
  obtain ⟨φ, hφ, hφeq⟩ := hlog
  obtain ⟨Φ, hΦ⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    (⟨K.domRestrict φ, continuousOn_iff_continuous_domRestrict.1 hφ⟩ : C(K, ℂ))
  have hΦK : ∀ z ∈ K, Φ z = φ z := fun z hz => DFunLike.congr_fun hΦ ⟨z, hz⟩
  refine eq_zero_of_eqOn_frontier (isOpen_connectedComponentIn_compl hK.isClosed a) hbdd
    (mem_connectedComponentIn ha) (G := fun z => Complex.exp (Φ z) / h z) ?_ ?_ ?_
  · exact ContinuousOn.div (Complex.continuous_exp.comp Φ.continuous).continuousOn hh hh0
  · intro z hz
    exact div_ne_zero (Complex.exp_ne_zero _) (hh0 z hz)
  · intro z hz
    have hzK : z ∈ K := frontier_connectedComponentIn_compl_subset hK.isClosed a hz
    have hz0 := hh0 z (frontier_subset_closure hz)
    rw [hΦK z hzK, ← hφeq z hzK]
    field_simp

/-- **Eilenberg's criterion, second half.** If `(z - a) / (z - b)` has a continuous logarithm on
the compact set `K`, then `a` and `b` lie in the same connected component of the complement of
`K`. -/
theorem mem_connectedComponentIn_of_hasLogOn {K : Set ℂ} (hK : IsCompact K) {a b : ℂ}
    (ha : a ∉ K) (hb : b ∉ K) (h : HasLogOn (fun z => (z - a) / (z - b)) K) :
    b ∈ connectedComponentIn Kᶜ a := by
  by_contra hne
  have hne' : a ∉ connectedComponentIn Kᶜ b := fun h' => by
    apply hne
    rw [← connectedComponentIn_eq h']
    exact mem_connectedComponentIn hb
  have key : ∀ x y : ℂ, x ∉ K → y ∉ K → y ∉ connectedComponentIn Kᶜ x →
      HasLogOn (fun z => (z - x) / (z - y)) K →
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ x) := by
    intro x y hx hy hyx hlog hbdd
    have hycl : y ∉ closure (connectedComponentIn Kᶜ x) := fun hcl =>
      (closure_connectedComponentIn_compl_subset hK.isClosed x hcl).elim hyx hy
    have h0 : ∀ z ∈ closure (connectedComponentIn Kᶜ x), z - y ≠ 0 := fun z hz h0 =>
      hycl (by rwa [sub_eq_zero.1 h0] at hz)
    have := eq_zero_of_hasLogOn_zpow_mul hK hx hbdd (h := fun z => (z - y)⁻¹) (d := 1)
      (ContinuousOn.inv₀ (by fun_prop) h0) (fun z hz => inv_ne_zero (h0 z hz))
      (hlog.congr fun z _ => by rw [zpow_one, div_eq_mul_inv])
    exact one_ne_zero this
  have h1 := key a b ha hb hne h
  have h2 := key b a hb ha hne' (h.inv.congr fun z _ => by simp [inv_div])
  exact hne (mem_connectedComponentIn_of_not_isBounded hK h1 h2)

/-- **Eilenberg's criterion.** Two points outside a compact set `K` lie in the same component
of its complement exactly when `(z - a) / (z - b)` has a continuous logarithm on `K`. -/
theorem mem_connectedComponentIn_iff_hasLogOn {K : Set ℂ} (hK : IsCompact K) {a b : ℂ}
    (ha : a ∉ K) (hb : b ∉ K) :
    b ∈ connectedComponentIn Kᶜ a ↔ HasLogOn (fun z => (z - a) / (z - b)) K :=
  ⟨hasLogOn_div_of_mem_connectedComponentIn hK.isClosed,
    mem_connectedComponentIn_of_hasLogOn hK ha hb⟩

/-- **Janiszewski's theorem.** If two compact sets with preconnected intersection do not
separate `a` from `b`, neither does their union. -/
theorem mem_connectedComponentIn_union {K₁ K₂ : Set ℂ} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (hconn : IsPreconnected (K₁ ∩ K₂)) {a b : ℂ} (hb1 : b ∈ connectedComponentIn K₁ᶜ a)
    (hb2 : b ∈ connectedComponentIn K₂ᶜ a) : b ∈ connectedComponentIn (K₁ ∪ K₂)ᶜ a := by
  have ha1 : a ∉ K₁ := connectedComponentIn_nonempty_iff.1 ⟨b, hb1⟩
  have ha2 : a ∉ K₂ := connectedComponentIn_nonempty_iff.1 ⟨b, hb2⟩
  have hbK1 : b ∉ K₁ := connectedComponentIn_subset _ _ hb1
  have hbK2 : b ∉ K₂ := connectedComponentIn_subset _ _ hb2
  refine mem_connectedComponentIn_of_hasLogOn (h₁.union h₂) (by simp [ha1, ha2])
    (by simp [hbK1, hbK2]) ?_
  exact HasLogOn.union h₁.isClosed h₂.isClosed hconn
    (hasLogOn_div_of_mem_connectedComponentIn h₁.isClosed hb1)
    (hasLogOn_div_of_mem_connectedComponentIn h₂.isClosed hb2)

/-- A compact set on which every continuous nowhere vanishing function has a continuous
logarithm does not separate the plane. -/
theorem isPreconnected_compl_of_forall_hasLogOn {K : Set ℂ} (hK : IsCompact K)
    (h : ∀ f : ℂ → ℂ, ContinuousOn f K → (∀ z ∈ K, f z ≠ 0) → HasLogOn f K) :
    IsPreconnected Kᶜ := by
  rcases (Kᶜ).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · rw [h0]; exact isPreconnected_empty
  have : Kᶜ = connectedComponentIn Kᶜ a := by
    refine Subset.antisymm (fun b hb => ?_) (connectedComponentIn_subset _ _)
    refine mem_connectedComponentIn_of_hasLogOn hK ha hb (h _ ?_ ?_)
    · have h0 : ∀ z ∈ K, z - b ≠ 0 := fun z hz h0 => hb (by rwa [sub_eq_zero.1 h0] at hz)
      exact ContinuousOn.div (by fun_prop) (by fun_prop) h0
    · intro z hz
      have h1 : z - a ≠ 0 := fun h0 => ha (by rwa [sub_eq_zero.1 h0] at hz)
      have h2 : z - b ≠ 0 := fun h0 => hb (by rwa [sub_eq_zero.1 h0] at hz)
      exact div_ne_zero h1 h2
  rw [this]
  exact isPreconnected_connectedComponentIn

end Jordan
