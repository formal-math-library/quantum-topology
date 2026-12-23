/-
The two families of curves added to the diagram in the double.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.BandCircles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# The added curves

In the double the completed edges, a small circle across each of them and the short curves over
the ends make two families of disjoint closed curves, paired so that the curves of a pair meet.
They are transverse, their union meets the pushed copy of the surface in the edges, and they cover
the dips over the angles inside.

## Main results

* `FarFloer.Sutured.exists_addedCurves`.
-/

noncomputable section

open Set Filter Function Topology Surface
open HeegaardFloer.CurveFamily (IsCurveFamily Crosses)
open scoped Manifold ContDiff ComplexConjugate

namespace FarFloer.Sutured

/-- A small circle around the point of depth `-1/2` at the angle `a` of a band. -/
def smallCircle (ρ a : ℝ) (s : ℝ) : ℂ :=
  ((-(1 / 2) + ρ * Real.cos s : ℝ) : ℂ) + ((a + ρ * Real.sin s : ℝ) : ℂ) * Complex.I

@[simp] theorem smallCircle_re (ρ a s : ℝ) :
    (smallCircle ρ a s).re = -(1 / 2) + ρ * Real.cos s := by
  simp [smallCircle, Complex.cos_ofReal_re]

@[simp] theorem smallCircle_im (ρ a s : ℝ) :
    (smallCircle ρ a s).im = a + ρ * Real.sin s := by
  simp [smallCircle, Complex.sin_ofReal_re]

theorem periodic_smallCircle (ρ a : ℝ) : Periodic (smallCircle ρ a) (2 * Real.pi) := fun s =>
  Complex.ext (by simp) (by simp)

theorem contDiff_smallCircle (ρ a : ℝ) : ContDiff ℝ ∞ (smallCircle ρ a) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul Real.contDiff_cos))).add
    ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.add (contDiff_const.mul Real.contDiff_sin))).mul contDiff_const)

theorem deriv_smallCircle (ρ a s : ℝ) : deriv (smallCircle ρ a) s =
    ((-(ρ * Real.sin s) : ℝ) : ℂ) + ((ρ * Real.cos s : ℝ) : ℂ) * Complex.I := by
  have h1 : HasDerivAt (fun t => -(1 / 2) + ρ * Real.cos t) (-(ρ * Real.sin s)) s := by
    simpa using ((Real.hasDerivAt_cos s).const_mul ρ).const_add (-(1 / 2))
  have h2 : HasDerivAt (fun t => a + ρ * Real.sin t) (ρ * Real.cos s) s := by
    simpa using ((Real.hasDerivAt_sin s).const_mul ρ).const_add a
  exact (h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)).deriv

theorem dist_exp_le (x y : ℝ) : dist (Circle.exp x) (Circle.exp y) ≤ |x - y| := by
  show dist (Circle.exp x : ℂ) (Circle.exp y : ℂ) ≤ _
  rw [dist_eq_norm, Circle.coe_exp, Circle.coe_exp]
  have h : Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I) =
      Complex.exp (y * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem exp_eq_exp_of_trig {s t : ℝ} (hc : Real.cos s = Real.cos t) (hs : Real.sin s = Real.sin t) :
    Circle.exp s = Circle.exp t := by
  refine Subtype.ext (Complex.ext ?_ ?_)
  · simpa [Complex.exp_ofReal_mul_I_re] using hc
  · simpa [Complex.exp_ofReal_mul_I_im] using hs

/-- Angles with the same point of the circle are equal when less than a turn apart. -/
theorem eq_of_exp_eq_of_abs_sub_lt {x y : ℝ} (h : Circle.exp x = Circle.exp y)
    (hxy : |x - y| < 4) : x = y := by
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 h
  have h5 : |(j : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
    rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos,
      show (j : ℝ) * (2 * Real.pi) = x - y by linarith]
    linarith [Real.two_le_pi]
  have hj0 : j = 0 :=
    Int.abs_lt_one_iff.1 (by exact_mod_cast lt_of_mul_lt_mul_right h5 Real.two_pi_pos.le)
  simp [hj, hj0]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {C : _root_.Sutured.SurfaceCut S} {ι : Type} [Finite ι] {Y : Type} [TopologicalSpace Y]
  [ChartedSpace ℂ Y] [RiemannSurface Y] {G : StraightEnds C ι} (d : DoubledCollars G.collars Y)

omit [RiemannSurface S] [Finite ι] in
/-- A curve of completed edges runs along the lines in the bands. -/
theorem exists_velocity_on_line {c : Bool} {n : ℕ} {k : Fin n → Circle → Y} (hk : IsCurveFamily k)
    (hks : ∀ m, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => k m (Circle.exp θ))
    (hsub : ∀ m, range (k m) ⊆ d.completed (G.line c) (edgeOf C c)) (m : Fin n) {s : Circle}
    {i : ι} {w : ℂ} (hw : w ∈ bandStrip) (h : k m s = d.band i w) :
    ∃ u : ℂ, u.im = 0 ∧ u ≠ 0 ∧
      HeegaardFloer.velocity (k m) s = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (d.band i) w u := by
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective s
  obtain ⟨ℓ, hℓ, hℓ0, hev, hmem⟩ := exists_bandCoordinates d (hks m) hw h
  have hvel := velocity_eq_of_lift d hℓ (by rw [hℓ0]; exact hw) hev
  rw [hℓ0] at hvel
  refine ⟨deriv ℓ θ₀, ?_, fun h0 => hk.velocity_ne_zero m (Circle.exp θ₀) ?_, hvel⟩
  · -- the angle is locally constant
    set F : Set Circle := Circle.exp '' (G.line c i : Set ℝ) \ {Circle.exp w.im}
    have hF : IsClosed F := (((G.line c i).finite_toSet.image _).subset sdiff_subset).isClosed
    have hc : ContinuousAt (fun θ => Circle.exp (ℓ θ).im) θ₀ :=
      Circle.exp.continuous.continuousAt.comp (Complex.continuous_im.continuousAt.comp hℓ.continuousAt)
    have hconst : ∀ᶠ θ in 𝓝 θ₀, (ℓ θ).im = w.im := by
      filter_upwards [hev, hmem, hc.preimage_mem_nhds (hF.isOpen_compl.mem_nhds
        (show Circle.exp (ℓ θ₀).im ∈ Fᶜ by rw [hℓ0]; exact fun hh => hh.2 rfl)),
        (Complex.continuous_im.continuousAt.comp hℓ.continuousAt).preimage_mem_nhds
          (Ioo_mem_nhds (show w.im - 1 < (ℓ θ₀).im by rw [hℓ0]; linarith)
            (show (ℓ θ₀).im < w.im + 1 by rw [hℓ0]; linarith))] with θ h1 h2 h3 h4
      obtain ⟨a, ha, hea⟩ := (band_mem_completed_iff d c i h2).1
        (by rw [show d.band i (ℓ θ) = k m (Circle.exp θ) from h1.symm]
            exact hsub m (mem_range_self _))
      have he : Circle.exp (ℓ θ).im = Circle.exp w.im := by
        by_contra hne
        exact h3 ⟨⟨a, ha, hea.symm⟩, hne⟩
      have h4' : (ℓ θ).im ∈ Ioo (w.im - 1) (w.im + 1) := h4
      exact eq_of_exp_eq_of_abs_sub_lt he
        (abs_lt.2 ⟨by linarith [h4'.1], by linarith [h4'.2]⟩)
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ₀ hℓ.hasDerivAt).unique
      ((hasDerivAt_const θ₀ w.im).congr_of_eventuallyEq hconst)
  · exact hvel.trans ((congrArg _ h0).trans (map_zero _))

variable (L : ∀ i, CornerLayout (fun c => G.line c i) (G.inside i))
  {n : Bool → ℕ} {k : ∀ c, Fin (n c) → Circle → Y}

omit [RiemannSurface S] in
/-- **The added curves.**  From completed edges, each with an end in a band, and short curves over
the ends: two transverse families in pairs that meet, which meet the pushed copy in the edges,
cover the dips and leave a point free in each band. -/
theorem exists_addedCurves (hk : ∀ c, IsCurveFamily (k c))
    (hks : ∀ c m, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => k c m (Circle.exp θ))
    (hu : ∀ c, (⋃ m, range (k c m)) = d.completed (G.line c) (edgeOf C c))
    (hend : ∀ c m, ∃ i, ∃ a ∈ G.line c i,
      d.band i ((-(1 / 2) : ℝ) + (a : ℂ) * Complex.I) ∈ range (k c m)) :
    ∃ (num : ℕ) (added : Bool → Fin num → Circle → Y) (pad : Fin num → Y) (free : ι → ℝ),
      (∀ c, IsCurveFamily (added c)) ∧
      (∀ c i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => added c i (Circle.exp θ)) ∧
      Crosses (added false) (added true) ∧ (∀ c i, pad i ∈ range (added c i)) ∧
      (∀ c, range (pushedCopy d fun i => (L i).dip) ∩ (⋃ i, range (added c i)) =
        (pushedCopy d fun i => (L i).dip) '' edgeOf C c) ∧
      dipPoints d (fun i => (L i).dip) ⊆ ⋃ (c) (i), range (added c i) ∧
      ∀ i, d.band i ((-(3 / 4) : ℝ) + (free i : ℂ) * Complex.I) ∉ ⋃ (c) (m), range (added c m) := by
  classical
  have := Fintype.ofFinite ι
  have hsub : ∀ c m, range (k c m) ⊆ d.completed (G.line c) (edgeOf C c) := fun c m =>
    (subset_iUnion (fun m => range (k c m)) m).trans (hu c).subset
  choose ie ae hae hme using hend
  -- a radius less than the distances of different lines
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 16 ∧ ∀ i, ∀ a b, (∃ c, a ∈ G.line c i) →
      (∃ c, b ∈ G.line c i) → dist (Circle.exp a) (Circle.exp b) ≤ 2 * ρ → a = b := by
    set T : Finset ℝ := (Finset.univ : Finset ι).biUnion fun i =>
      ((G.line false i ∪ G.line true i) ×ˢ (G.line false i ∪ G.line true i)).image
        fun p => dist (Circle.exp p.1) (Circle.exp p.2)
    obtain ⟨μ, hμ, hμT⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ t ∈ T, 0 < t → μ ≤ t := by
      rcases (T.filter (0 < ·)).eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, fun t ht ht0 => by
          simpa [h] using Finset.mem_filter.2 ⟨ht, ht0⟩⟩
      · exact ⟨_, (Finset.mem_filter.1 (Finset.min'_mem _ h)).2,
          fun t ht ht0 => Finset.min'_le _ t (Finset.mem_filter.2 ⟨ht, ht0⟩)⟩
    refine ⟨min (1 / 16) (μ / 3), lt_min (by norm_num) (by linarith), min_le_left _ _,
      fun i a b ⟨ca, ha⟩ ⟨cb, hb⟩ hab => ?_⟩
    have hmem : ∀ x c, x ∈ G.line c i → x ∈ G.line false i ∪ G.line true i := fun x c hx => by
      cases c <;> simp [hx]
    have heq : Circle.exp a = Circle.exp b := by
      by_contra hne
      have := hμT _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2
        ⟨(a, b), Finset.mem_product.2 ⟨hmem a ca ha, hmem b cb hb⟩, rfl⟩⟩) (dist_pos.2 hne)
      linarith [min_le_right (1 / 16) (μ / 3)]
    exact G.injOn i (by simpa using hmem a ca ha) (by simpa using hmem b cb hb) heq
  -- the pairs and their curves in band coordinates
  let J := (Σ b : Bool, Fin (n b)) ⊕ Σ i, Fin (L i).num
  let place : J → ι := Sum.elim (fun bm => ie bm.1 bm.2) fun ij => ij.1
  let γ : Bool → J → ℝ → ℂ := fun c =>
    Sum.elim (fun bm => smallCircle ρ (ae bm.1 bm.2)) fun ij => (L ij.1).curve c ij.2
  let main : Bool → J → Prop := fun c j => ∃ m, j = Sum.inl ⟨c, m⟩
  let cur : Bool → J → Circle → Y := fun c j =>
    if h : main c j then k c h.choose else bandCircle d (place j) (γ c j)
  have cur_main : ∀ c m, cur c (Sum.inl ⟨c, m⟩) = k c m := fun c m => by
    have h : main c (Sum.inl ⟨c, m⟩) := ⟨m, rfl⟩
    have hm : m = h.choose := eq_of_heq (Sigma.mk.inj (Sum.inl.inj h.choose_spec)).2
    simp only [cur, dif_pos h]
    rw [← hm]
  have cur_band : ∀ c j, ¬ main c j → cur c j = bandCircle d (place j) (γ c j) :=
    fun c j h => dif_neg h
  have hnot : ∀ c b (m : Fin (n b)), ¬ main c (Sum.inl ⟨b, m⟩) → b = !c := fun c b m h => by
    by_contra hne
    have : b = c := by cases b <;> cases c <;> simp_all
    subst this
    exact h ⟨m, rfl⟩
  -- the properties of the band curves
  have hper : ∀ c j, Periodic (γ c j) (2 * Real.pi) := by
    rintro c (bm | ij)
    exacts [periodic_smallCircle _ _, (L ij.1).periodic c ij.2]
  have hsmooth : ∀ c j, ContDiff ℝ ∞ (γ c j) := by
    rintro c (bm | ij)
    exacts [contDiff_smallCircle _ _, (L ij.1).contDiff c ij.2]
  have hsm1 : ∀ x s : ℝ, |x * Real.sin s| ≤ |x| := fun x s => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one s)
  have hsmc : ∀ s : ℝ, |ρ * Real.cos s| ≤ 1 / 16 := fun s => by
    rw [abs_mul, abs_of_pos hρ0]
    exact (mul_le_of_le_one_right hρ0.le (Real.abs_cos_le_one s)).trans hρ1
  have hre : ∀ c j s, -(3 / 4) < (γ c j s).re ∧
      (γ c j s).re ≤ (L (place j)).dip 0 (γ c j s).im / 8 := by
    rintro c (bm | ij) s
    · have := (L (ie bm.1 bm.2)).isDip.neg_one_lt (γ c (Sum.inl bm) s).im
      obtain ⟨h1, h2⟩ := abs_le.1 (hsmc s)
      simp only [γ, place, Sum.elim_inl, smallCircle_re] at this ⊢
      exact ⟨by linarith, by linarith⟩
    · simp only [γ, place, Sum.elim_inr]
      exact ⟨by linarith [((L ij.1).re_mem c ij.2 s).1], ((L ij.1).re_mem c ij.2 s).2⟩
  have hdip0 : ∀ (i : ι) (θ : ℝ), (L i).dip 0 θ ≤ 0 := fun i θ =>
    ((L i).isDip.mono 0 1 θ le_rfl zero_le_one).trans_eq ((L i).isDip.apply_one θ)
  have hstrip : ∀ c j s, γ c j s ∈ bandStrip := fun c j s => mem_bandStrip
    (by linarith [(hre c j s).1]) (by linarith [(hre c j s).2, hdip0 (place j) (γ c j s).im])
  have hderiv : ∀ c j s, deriv (γ c j) s ≠ 0 := by
    rintro c (bm | ij) s
    · intro h
      simp only [γ, Sum.elim_inl, deriv_smallCircle] at h
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp [hρ0.ne', Complex.sin_ofReal_re, Complex.cos_ofReal_re] at h1 h2
      have := Real.sin_sq_add_cos_sq s
      simp [h1, h2] at this
    · exact (L ij.1).deriv_ne_zero c ij.2 s
  -- where two of them meet
  have hmeet : ∀ c c' j j' s t, ¬ main c j → ¬ main c' j' → place j = place j' →
      SamePoint (γ c j s) (γ c' j' t) →
      (c = c' → j = j' ∧ Circle.exp s = Circle.exp t) ∧
      (c = false → c' = true → (conj (deriv (γ c j) s) * deriv (γ c' j') t).im ≠ 0) := by
    rintro c c' (⟨b, m⟩ | ⟨i, u⟩) (⟨b', m'⟩ | ⟨i', u'⟩) s t hn hn' hp ⟨hr, him⟩
    · simp only [γ, place, Sum.elim_inl] at hp hr him ⊢
      have hd : dist (Circle.exp (ae b m)) (Circle.exp (ae b' m')) ≤ 2 * ρ := by
        have h1 := dist_exp_le (ae b m) (smallCircle ρ (ae b m) s).im
        have h2 := dist_exp_le (smallCircle ρ (ae b' m') t).im (ae b' m')
        rw [← him] at h2
        have h3 : |ae b m - (smallCircle ρ (ae b m) s).im| ≤ ρ := by
          simpa [abs_of_pos hρ0] using (hsm1 ρ s)
        have h4 : |(smallCircle ρ (ae b' m') t).im - ae b' m'| ≤ ρ := by
          simpa [abs_of_pos hρ0] using (hsm1 ρ t)
        linarith [dist_triangle (Circle.exp (ae b m)) (Circle.exp (smallCircle ρ (ae b m) s).im)
          (Circle.exp (ae b' m'))]
      have hab : ae b m = ae b' m' := hρ (ie b m) _ _ ⟨b, hae b m⟩
        ⟨b', hp ▸ hae b' m'⟩ hd
      have hbb : b = b' := by
        by_contra hne
        have h1 := hae b m
        have h2 : ae b m ∈ G.line b' (ie b m) := hab ▸ hp ▸ hae b' m'
        cases b <;> cases b' <;> first | exact hne rfl |
          exact Finset.disjoint_left.1 (G.disjoint_line (ie _ m)) ‹_› ‹_›
      subst hbb
      have hmm : m = m' := by
        by_contra hne
        refine disjoint_left.1 ((hk b).disjoint hne) (hme b m) ?_
        rw [hab, hp]
        exact hme b m'
      subst hmm
      refine ⟨fun hc => ⟨rfl, ?_⟩, fun hc hc' => ?_⟩
      · refine exp_eq_exp_of_trig ?_ ?_
        · simpa [hρ0.ne'] using hr
        · simp only [smallCircle_im] at him
          have h1 := abs_le.1 (hsm1 ρ s)
          have h2 := abs_le.1 (hsm1 ρ t)
          rw [abs_of_pos hρ0] at h1 h2
          have := eq_of_exp_eq_of_abs_sub_lt him
            (abs_lt.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)
          simpa [hρ0.ne'] using this
      · subst hc hc'
        have h1 := hnot false b m hn
        have h2 := hnot true b m hn'
        simp [h1] at h2
    · exfalso
      simp only [γ, Sum.elim_inl, Sum.elim_inr, smallCircle_re] at hr
      linarith [((L i').re_mem c' u' t).1, (abs_le.1 (hsmc s)).2]
    · exfalso
      simp only [γ, Sum.elim_inl, Sum.elim_inr, smallCircle_re] at hr
      linarith [((L i).re_mem c u s).1, (abs_le.1 (hsmc t)).2]
    · simp only [place, Sum.elim_inr] at hp
      subst hp
      refine ⟨fun hc => ?_, fun hc hc' => ?_⟩
      · subst hc
        obtain ⟨rfl, he⟩ := (L i).injective c u u' s t ⟨hr, him⟩
        exact ⟨rfl, he⟩
      · subst hc hc'
        exact (L i).crosses u u' s t ⟨hr, him⟩
  -- where they meet lines
  have hlines : ∀ c c' j s, ¬ main c j → ∀ a ∈ G.line c' (place j),
      Circle.exp (γ c j s).im = Circle.exp a → c' = (!c) ∧ (deriv (γ c j) s).im ≠ 0 := by
    rintro c c' (⟨b, m⟩ | ⟨i, u⟩) s hn a ha he
    · simp only [γ, place, Sum.elim_inl] at ha he ⊢
      have hd : dist (Circle.exp (ae b m)) (Circle.exp a) ≤ 2 * ρ := by
        rw [← he]
        refine (dist_exp_le _ _).trans ?_
        have := hsm1 ρ s
        rw [abs_of_pos hρ0] at this
        simp only [smallCircle_im, sub_add_cancel_left, abs_neg]
        linarith
      have hab := hρ (ie b m) _ _ ⟨b, hae b m⟩ ⟨c', ha⟩ hd
      have hbc : b = c' := by
        by_contra hne
        have h1 := hae b m
        have h2 : ae b m ∈ G.line c' (ie b m) := hab ▸ ha
        cases b <;> cases c' <;> first | exact hne rfl |
          exact Finset.disjoint_left.1 (G.disjoint_line (ie _ m)) ‹_› ‹_›
      subst hbc
      refine ⟨hnot c b m hn, ?_⟩
      have h1 := abs_le.1 (hsm1 ρ s)
      rw [abs_of_pos hρ0] at h1
      rw [smallCircle_im] at he
      have hsin : Real.sin s = 0 := by
        have := eq_of_exp_eq_of_abs_sub_lt he
          (abs_lt.2 ⟨by linarith [h1.1, hab], by linarith [h1.2, hab]⟩)
        simpa [hab, hρ0.ne'] using this
      simp only [deriv_smallCircle]
      simp [hρ0.ne', Complex.cos_ofReal_re]
      intro hc
      have := Real.sin_sq_add_cos_sq s
      simp [hsin, hc] at this
    · exact (L i).line_cross c c' u s a ha he
  -- completed edges and band curves
  have hmixed : ∀ c c' m j (s : Circle) (t : ℝ), ¬ main c' j →
      k c m s = d.band (place j) (γ c' j t) → c = (!c') ∧
      ∃ u : ℂ, u.im = 0 ∧ u ≠ 0 ∧ (deriv (γ c' j) t).im ≠ 0 ∧ HeegaardFloer.velocity (k c m) s =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (d.band (place j)) (γ c' j t) u := by
    intro c c' m j s t hn h
    obtain ⟨a, ha, he⟩ := (band_mem_completed_iff d c (place j) (hstrip c' j t)).1
      (h ▸ hsub c m (mem_range_self s))
    obtain ⟨hc, hi⟩ := hlines c' c j t hn a ha he
    obtain ⟨u, h1, h2, h3⟩ := exists_velocity_on_line d (hk c) (hks c) (hsub c) m (hstrip c' j t) h
    exact ⟨hc, u, h1, h2, hi, h3⟩
  have hrange : ∀ c j, ¬ main c j → range (cur c j) = d.band (place j) '' range (γ c j) :=
    fun c j h => by rw [cur_band c j h, range_bandCircle d _ (hper c j)]
  have hexp : ∀ c j (h : ¬ main c j) (s : ℝ), cur c j (Circle.exp s) = d.band (place j) (γ c j s) :=
    fun c j h s => by rw [cur_band c j h, bandCircle_exp d _ (hper c j)]
  have hsame : ∀ c c' j j' (s t : ℝ),
      d.band (place j) (γ c j s) = d.band (place j') (γ c' j' t) →
      place j = place j' ∧ SamePoint (γ c j s) (γ c' j' t) := fun c c' j j' s t h =>
    (d.band_eq_iff _ _ _ (hstrip c j s) _ (hstrip c' j' t)).1 h
  -- the families
  have hfam_disj : ∀ c j j', j ≠ j' → Disjoint (range (cur c j)) (range (cur c j')) := by
    intro c j j' hne
    by_cases hj : main c j <;> by_cases hj' : main c j'
    · obtain ⟨m, rfl⟩ := hj
      obtain ⟨m', rfl⟩ := hj'
      rw [cur_main, cur_main]
      exact (hk c).disjoint fun h => hne (h ▸ rfl)
    · obtain ⟨m, rfl⟩ := hj
      rw [cur_main, hrange c j' hj', disjoint_left]
      rintro _ ⟨s, rfl⟩ ⟨_, ⟨t, rfl⟩, he⟩
      obtain ⟨h, -⟩ := hmixed c c m j' s t hj' he.symm
      cases c <;> exact Bool.noConfusion h
    · obtain ⟨m, rfl⟩ := hj'
      rw [cur_main, hrange c j hj, disjoint_right]
      rintro _ ⟨s, rfl⟩ ⟨_, ⟨t, rfl⟩, he⟩
      obtain ⟨h, -⟩ := hmixed c c m j s t hj he.symm
      cases c <;> exact Bool.noConfusion h
    · rw [hrange c j hj, hrange c j' hj', disjoint_left]
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩ ⟨_, ⟨t, rfl⟩, he⟩
      obtain ⟨hp, hsp⟩ := hsame c c j' j t s he
      exact hne (((hmeet c c j' j t s hj' hj hp hsp).1 rfl).1).symm
  have hcur_smooth : ∀ c j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => cur c j (Circle.exp θ) := by
    intro c j
    by_cases hj : main c j
    · obtain ⟨m, rfl⟩ := hj
      rw [cur_main]
      exact hks c m
    · rw [cur_band c j hj]
      exact contMDiff_bandCircle d _ (hper c j) (hsmooth c j) (hstrip c j)
  have hvel : ∀ c j (hj : ¬ main c j) (s : ℝ), HeegaardFloer.velocity (cur c j) (Circle.exp s) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (d.band (place j)) (γ c j s) (deriv (γ c j) s) := fun c j hj s => by
    rw [cur_band c j hj, velocity_bandCircle d _ (hper c j) (hsmooth c j) (hstrip c j)]
  let e := Fintype.equivFin J
  set added : Bool → Fin (Fintype.card J) → Circle → Y := fun c i => cur c (e.symm i) with hadded
  have hfam : ∀ c, IsCurveFamily (added c) := fun c => by
    refine ⟨fun i s t h => ?_, fun i i' hne => hfam_disj c _ _ fun h => hne (e.symm.injective h),
      fun i => (hcur_smooth c _).of_le (by simp), fun i s => ?_⟩
    · simp only [added] at h
      by_cases hj : main c (e.symm i)
      · obtain ⟨m, hm⟩ := hj
        rw [hm, cur_main] at h
        exact (hk c).injective m h
      · obtain ⟨s, rfl⟩ := Circle.exp_surjective s
        obtain ⟨t, rfl⟩ := Circle.exp_surjective t
        rw [hexp c _ hj, hexp c _ hj] at h
        exact ((hmeet c c _ _ s t hj hj rfl (hsame c c _ _ s t h).2).1 rfl).2
    · simp only [added]
      by_cases hj : main c (e.symm i)
      · obtain ⟨m, hm⟩ := hj
        rw [hm, cur_main]
        exact (hk c).velocity_ne_zero m s
      · obtain ⟨s, rfl⟩ := Circle.exp_surjective s
        rw [hvel c _ hj]
        exact fun h0 => hderiv c _ s (injective_mfderiv_band d _ (hstrip c _ s)
          (h0.trans (map_zero _).symm))
  have hflat : ∀ u v : ℂ, u.im = 0 → u ≠ 0 → v.im ≠ 0 →
      (conj u * v).im ≠ 0 ∧ (conj v * u).im ≠ 0 := fun u v h0 hne hv => by
    have hre0 : u.re ≠ 0 := fun h => hne (Complex.ext h h0)
    simp [h0, hre0, hv]
  have hcross : Crosses (added false) (added true) := by
    intro i i' s t hst
    simp only [added] at hst ⊢
    generalize e.symm i = j at hst ⊢
    generalize e.symm i' = j' at hst ⊢
    obtain ⟨s, rfl⟩ := Circle.exp_surjective s
    obtain ⟨t, rfl⟩ := Circle.exp_surjective t
    by_cases hj : main false j <;> by_cases hj' : main true j'
    · obtain ⟨m, rfl⟩ := hj
      obtain ⟨m', rfl⟩ := hj'
      rw [cur_main, cur_main] at hst
      exact absurd (hst ▸ hsub false m (mem_range_self (Circle.exp s)))
        fun h => disjoint_left.1 (disjoint_completed d) h (hsub true m' (mem_range_self _))
    · obtain ⟨m, rfl⟩ := hj
      rw [cur_main, hexp true j' hj'] at hst
      rw [cur_main]
      obtain ⟨-, u, hu0, hune, hv, hvu⟩ := hmixed false true m j' _ t hj' hst
      exact transverse_of_lifts d (hstrip true j' t) (hflat u _ hu0 hune hv).1 hvu
        (hvel true j' hj' t)
    · obtain ⟨m', rfl⟩ := hj'
      rw [cur_main, hexp false j hj] at hst
      rw [cur_main]
      obtain ⟨-, u, hu0, hune, hv, hvu⟩ := hmixed true false m' j _ s hj hst.symm
      exact transverse_of_lifts d (hstrip false j s) (hflat u _ hu0 hune hv).2
        (hvel false j hj s) hvu
    · rw [hexp false j hj, hexp true j' hj'] at hst
      obtain ⟨hp, hsp⟩ := hsame false true j j' s t hst
      refine transverse_of_lifts d (hstrip false j s)
        ((hmeet false true j j' s t hj hj' hp hsp).2 rfl rfl) (hvel false j hj s) ?_
      rw [hvel true j' hj' t, ← hp]
      have hw := hsp.eq_band d (hstrip false j s) (hstrip true j' t) (i := place j)
      obtain ⟨k', hk'⟩ := Circle.exp_eq_exp.1 hsp.2
      exact mfderiv_band_eq_of_samePoint d (place j) (hstrip false j s) hsp _
  -- a pair of points for each index
  have hpad : ∀ i, ∃ y, ∀ c, y ∈ range (added c i) := by
    intro i
    simp only [added]
    generalize e.symm i = j
    rcases j with ⟨b, m⟩ | ⟨i, u⟩
    · refine ⟨d.band (ie b m) (smallCircle ρ (ae b m) 0), fun c => ?_⟩
      by_cases hbc : b = c
      · subst hbc
        rw [cur_main]
        -- the line near the end is one circle
        set σ : Set Y := (fun r : ℝ => d.band (ie b m) (r + (ae b m : ℂ) * Complex.I)) ''
          Icc (-(1 / 2)) (-(1 / 2) + ρ)
        have hcont : ContinuousOn (fun r : ℝ => d.band (ie b m) (r + (ae b m : ℂ) * Complex.I))
            (Icc (-(1 / 2)) (-(1 / 2) + ρ)) :=
          (d.contMDiffOn_band _).continuousOn.comp
            ((Complex.continuous_ofReal.add continuous_const).continuousOn) fun r hr =>
              mem_bandStrip (by simp; linarith [hr.1]) (by simp; linarith [hr.2, hρ1])
        have hσ : σ ⊆ ⋃ m', range (k b m') := by
          rintro _ ⟨r, hr, rfl⟩
          rw [hu b]
          exact (band_mem_completed_iff d b (ie b m) (mem_bandStrip (by simp; linarith [hr.1])
            (by simp; linarith [hr.2, hρ1]))).2 ⟨ae b m, hae b m, by simp⟩
        have hclosed : ∀ m', IsClosed (range (k b m')) := fun m' =>
          (isCompact_range ((hk b).continuous m')).isClosed
        have hσm : σ ⊆ range (k b m) := by
          have hpre : IsPreconnected σ := isPreconnected_Icc.image _ hcont
          by_contra h
          obtain ⟨y, hy, hyn⟩ := not_subset.1 h
          obtain ⟨m₁, hm₁⟩ := mem_iUnion.1 (hσ hy)
          have hother : IsClosed (⋃ m' ∈ {x | x ≠ m}, range (k b m')) :=
            Set.Finite.isClosed_biUnion (Set.toFinite _) fun m' _ => hclosed m'
          obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_closed_iff.1 hpre _ _ (hclosed m) hother
            (fun z hz => by
              obtain ⟨m', hm'⟩ := mem_iUnion.1 (hσ hz)
              by_cases h : m' = m
              · exact Or.inl (h ▸ hm')
              · exact Or.inr (mem_iUnion₂.2 ⟨m', h, hm'⟩))
            ⟨_, ⟨_, left_mem_Icc.2 (by linarith), rfl⟩, by simpa using hme b m⟩
            ⟨y, hy, mem_iUnion₂.2 ⟨m₁, fun h => hyn (h ▸ hm₁), hm₁⟩⟩
          obtain ⟨m', hne, hm'⟩ := mem_iUnion₂.1 hz2
          exact disjoint_left.1 ((hk b).disjoint hne) hm' hz1
        refine hσm ⟨-(1 / 2) + ρ, right_mem_Icc.2 (by linarith), ?_⟩
        exact congrArg (d.band _) (Complex.ext (by simp) (by simp))
      · have hn : ¬ main c (Sum.inl ⟨b, m⟩) := fun ⟨m', h⟩ =>
          hbc (congrArg Sigma.fst (Sum.inl.inj h))
        rw [hrange c _ hn]
        exact ⟨_, ⟨0, rfl⟩, rfl⟩
    · obtain ⟨s, t, hsp⟩ := (L i).meet u
      refine ⟨d.band i ((L i).curve false u s), fun c => ?_⟩
      have hn : ∀ c, ¬ main c (Sum.inr ⟨i, u⟩) := fun c ⟨m, h⟩ => by simp at h
      rw [hrange c _ (hn c)]
      cases c
      · exact ⟨_, ⟨s, rfl⟩, rfl⟩
      · exact ⟨_, ⟨t, rfl⟩, (hsp.eq_band d (hstrip false (Sum.inr ⟨i, u⟩) s)
          (hstrip true (Sum.inr ⟨i, u⟩) t)).symm⟩
  choose pad hpad using hpad
  -- free angles
  choose free hfree using fun i => show ∃ θ : ℝ, ∀ c, ∀ a ∈ G.line c i,
      Circle.exp θ ≠ Circle.exp a by
    have hfin : (Circle.exp '' ((G.line false i : Set ℝ) ∪ G.line true i)).Finite :=
      ((G.line false i).finite_toSet.union (G.line true i).finite_toSet).image _
    have hinj : InjOn Circle.exp (Ioo (0 : ℝ) 1) := fun x hx y hy h =>
      eq_of_exp_eq_of_abs_sub_lt h (abs_lt.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩)
    obtain ⟨_, ⟨θ, -, rfl⟩, hz⟩ :=
      ((Ioo_infinite (zero_lt_one (α := ℝ))).image hinj).exists_notMem_finite hfin
    refine ⟨θ, fun c a ha h => hz ⟨a, ?_, h.symm⟩⟩
    cases c
    exacts [Or.inl ha, Or.inr ha]
  have hline : ∀ i c, ∀ a ∈ G.line c i, (L i).dip 0 a = 0 := fun i c => (L i).dip_line c
  refine ⟨_, added, pad, free, hfam, fun c i => hcur_smooth c _, hcross,
    fun c i => hpad i c, fun c => ?_, ?_, ?_⟩
  · rw [image_edge d (fun i => (L i).isDip) hline c]
    refine Subset.antisymm ?_ (inter_subset_inter_right _ ?_)
    · rintro y ⟨hy, hy'⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hy'
      simp only [added] at hi
      by_cases hj : main c (e.symm i)
      · obtain ⟨m, hm⟩ := hj
        rw [hm, cur_main] at hi
        exact ⟨hy, hsub c m hi⟩
      · rw [hrange c _ hj] at hi
        obtain ⟨_, ⟨s, rfl⟩, rfl⟩ := hi
        exact absurd ((band_mem_range_pushedCopy_iff d (fun i => (L i).isDip) _
          (hstrip c _ s)).1 hy) (not_lt.2 (hre c _ s).2)
    · rw [← hu c]
      refine iUnion_subset fun m => ?_
      refine subset_iUnion_of_subset (e (Sum.inl ⟨c, m⟩)) ?_
      simp only [added, Equiv.symm_apply_apply, cur_main]
      exact subset_rfl
  · intro y hy
    obtain ⟨i, w, ⟨hw, hwe⟩, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨c, u, s, hr, hi⟩ := (L i).cover w.im hw
    refine mem_iUnion.2 ⟨c, mem_iUnion.2 ⟨e (Sum.inr ⟨i, u⟩), ?_⟩⟩
    simp only [added, Equiv.symm_apply_apply]
    rw [hrange c _ fun ⟨m, h⟩ => by simp at h]
    refine ⟨_, ⟨s, rfl⟩, ((d.band_eq_iff i i _ (hstrip c (Sum.inr ⟨i, u⟩) s) w ?_).2
      ⟨rfl, hr.trans hwe.symm, hi⟩)⟩
    have h0 := hdip0 i w.im
    have h1 := (L i).isDip.neg_one_lt w.im
    exact mem_bandStrip (by linarith) (by linarith)
  · intro i hmem
    obtain ⟨c, hc⟩ := mem_iUnion.1 hmem
    obtain ⟨m, hm⟩ := mem_iUnion.1 hc
    set w : ℂ := ((-(3 / 4) : ℝ) : ℂ) + (free i : ℂ) * Complex.I
    have hw : w ∈ bandStrip := mem_bandStrip (by simp [w]; norm_num) (by simp [w]; norm_num)
    simp only [added] at hm
    by_cases hj : main c (e.symm m)
    · obtain ⟨u, hu'⟩ := hj
      rw [hu', cur_main] at hm
      obtain ⟨a, ha, he⟩ := (band_mem_completed_iff d c i hw).1 (hsub c u hm)
      exact hfree i c a ha (by simpa [w] using he)
    · rw [hrange c _ hj] at hm
      obtain ⟨_, ⟨s, rfl⟩, he⟩ := hm
      have := ((d.band_eq_iff _ i _ (hstrip c _ s) w hw).1 he).2.1
      have h2 := (hre c (e.symm m) s).1
      simp [w] at this
      linarith

end FarFloer.Sutured

end
