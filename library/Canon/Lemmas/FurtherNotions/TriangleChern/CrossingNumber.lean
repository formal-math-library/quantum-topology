/-
The crossing number of a path of tuples with a closed curve is its pass number.
-/
import Canon.Lemmas.FurtherNotions.TriangleChern.DualSpider
import Canon.Lemmas.FurtherNotions.TriangleChern.PassNumber
import Canon.Lemmas.FurtherNotions.TriangleChern.TransverseCrossing

/-!
# Crossing numbers as pass numbers

A path of points that crosses a closed curve transversally meets it finitely many times, and the
number of its crossings, counted with signs, is its pass number.  So the crossing number of a path
of tuples does not depend on the moving points with which it is counted.

## Main results

* `FurtherNotions.TriangleChern.finite_meetings`: there are finitely many crossings.
* `FurtherNotions.TriangleChern.passNumber_single_eq_finsum`: their number is the pass number.
* `FurtherNotions.TriangleChern.HasCrossingNumber.eq_passNumber`: the same for tuples.
-/

noncomputable section

open Set Filter Complex HeegaardFloer FloerAnalysis FloerAnalysis.IND FloerAnalysis.Increment
  SymmetricProductSpace
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FurtherNotions.TriangleChern

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {p : ℝ → S} {γ : Circle → S}

/-- At a transverse crossing the path has a velocity. -/
theorem hasDerivAt_of_passSign_ne_zero {m : ℝ × Circle} (h : passSign p γ m ≠ 0) :
    HasDerivAt (fun x => chartAt ℂ (γ m.2) (p x))
      (deriv (fun x => chartAt ℂ (γ m.2) (p x)) m.1) m.1 := by
  refine (differentiableAt_of_deriv_ne_zero fun h0 => h ?_).hasDerivAt
  simp [passSign, h0]

/-- At a transverse crossing the curve has a velocity. -/
theorem hasDerivAt_curve_of_passSign_ne_zero {x θ : ℝ} (h : passSign p γ (x, Circle.exp θ) ≠ 0) :
    HasDerivAt (fun φ : ℝ => chartAt ℂ (γ (Circle.exp θ)) (γ (Circle.exp φ)))
      (velocity γ (Circle.exp θ)) θ := by
  have h0 : HasDerivAt (fun φ : ℝ => chartAt ℂ (γ (Circle.exp θ))
      (γ (Circle.exp θ * Circle.exp φ))) (velocity γ (Circle.exp θ)) 0 :=
    (differentiableAt_of_deriv_ne_zero fun h0 => h (by simp [passSign, velocity, h0])).hasDerivAt
  have h1 := HasDerivAt.comp_sub_const (x := θ) (a := θ) (by simpa using h0)
  simpa [← Circle.exp_add] using h1

/-- Transverse crossings are isolated. -/
theorem eventually_ne_of_passSign_ne_zero {x θ : ℝ} (h : passSign p γ (x, Circle.exp θ) ≠ 0) :
    ∀ᶠ z : ℝ × ℝ in 𝓝[≠] (x, θ), p z.1 ≠ γ (Circle.exp z.2) := by
  set A := deriv (fun y => chartAt ℂ (γ (Circle.exp θ)) (p y)) x with hA
  set B := velocity γ (Circle.exp θ) with hB
  have him : (conj B * A).im ≠ 0 := fun h0 => h (by simp [passSign, ← hA, ← hB, h0])
  have hd : HasFDerivAt (fun z : ℝ × ℝ => chartAt ℂ (γ (Circle.exp θ)) (γ (Circle.exp z.2)) -
      chartAt ℂ (γ (Circle.exp θ)) (p z.1)) ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight B -
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight A) (x, θ) := by
    refine ((HasFDerivAt.comp (f := Prod.snd) (x, θ)
      (hasDerivAt_curve_of_passSign_ne_zero h).hasFDerivAt hasFDerivAt_snd).sub
      (HasFDerivAt.comp (f := Prod.fst) (x, θ)
        (hasDerivAt_of_passSign_ne_zero h).hasFDerivAt hasFDerivAt_fst)).congr_fderiv ?_
    ext <;> simp [hA, hB]
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight B - (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight A :
      ℝ × ℝ →L[ℝ] ℂ) : ℝ × ℝ →ₗ[ℝ] ℂ) (LinearMap.ker_eq_bot'.2 fun z hz => by
        have hz' : (z.2 : ℂ) * B = z.1 * A := by
          simpa [sub_eq_zero] using hz
        have h1 : z.1 * (conj B * A).im = 0 := by
          have := congrArg (fun w => (conj B * w).im) hz'
          simp only [mul_left_comm (conj B), im_ofReal_mul] at this
          rw [← this, ← normSq_eq_conj_mul_self, ofReal_im, mul_zero]
        have h2 : z.1 = 0 := (mul_eq_zero.1 h1).resolve_right him
        have h3 : B ≠ 0 := fun h0 => him (by simp [h0])
        ext
        · exact h2
        · simpa [h2, h3] using hz')
  filter_upwards [(hd.eventually_ne ⟨K, hK⟩ (c := 0))] with z hz hz'
  exact hz (by simp [hz'])

/-- A path that crosses a closed curve transversally meets it finitely many times. -/
theorem finite_meetings [T2Space S] (hp : Continuous p) (hγ : Continuous γ)
    (h : ∀ m ∈ meetings p γ, passSign p γ m ≠ 0) : (meetings p γ).Finite := by
  set K : Set (ℝ × ℝ) := (Icc 0 1 ×ˢ Icc 0 (2 * π)) ∩ {z | p z.1 = γ (Circle.exp z.2)} with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_eq (by fun_prop) (hγ.comp (Circle.exp.continuous.comp continuous_snd)))
  have hmem : ∀ z ∈ K, (z.1, Circle.exp z.2) ∈ meetings p γ := fun z hz => ⟨hz.1.1, hz.2⟩
  have hfin : K.Finite := by
    by_contra hinf
    obtain ⟨z, hz, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hKc subset_rfl
    obtain ⟨w, hw, hwK⟩ := ((accPt_iff_frequently_nhdsNE.1 hacc).and_eventually
      (eventually_ne_of_passSign_ne_zero (h _ (hmem z hz)))).exists
    exact hwK hw.2
  refine (hfin.image fun z => (z.1, Circle.exp z.2)).subset fun m hm => ?_
  obtain ⟨θ, hθ, e⟩ : ∃ θ ∈ Icc 0 (2 * π), Circle.exp θ = m.2 := by
    by_cases h0 : Circle.exp 0 = m.2
    · exact ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, h0⟩
    · obtain ⟨θ, hθ, e⟩ := exists_exp_eq_mem_Ioo h0
      exact ⟨θ, Ioo_subset_Icc_self (by simpa using hθ), e⟩
  exact ⟨(m.1, θ), ⟨⟨hm.1, hθ⟩, by simpa [e] using hm.2⟩, by simp [e]⟩

variable [RiemannSurface S] [Nonempty S]

/-- **The number of the crossings is the pass number.** -/
theorem passNumber_single_eq_finsum (hp : Continuous p) (hγ : Continuous γ)
    (h : ∀ m ∈ meetings p γ, m.1 ∈ Ioo 0 1 ∧ passSign p γ m ≠ 0) (θ : ℝ) :
    passNumber (fun x => single (p x)) (fun _ => loopAt γ θ) =
      ∑ᶠ m ∈ meetings p γ, passSign p γ m := by
  classical
  have hfin := finite_meetings hp hγ fun m hm => (h m hm).2
  set X := hfin.toFinset with hXdef
  have hX : ∀ m, m ∈ X ↔ m ∈ meetings p γ := fun m => hfin.mem_toFinset
  -- a base point off the crossings
  have : Infinite Circle := @Infinite.of_injective _ _
    (Ioc_infinite (by linarith [Real.pi_pos] : -π < π)).to_subtype
    (fun t : Ioc (-π) π => Circle.exp t)
    fun s t h => Subtype.ext (Circle.exp_injOn_Ioc (by linarith) s.2 t.2 h)
  obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset (X.image Prod.snd)
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective t₀
  have hends : ∀ x ∈ Icc (0 : ℝ) 1, x ∉ Ioo (0 : ℝ) 1 → ∀ u, p x ≠ γ u := fun x hx hx' u e =>
    hx' (h (x, u) ⟨hx, e⟩).1
  have h₀ : ∀ u, p 0 ≠ γ u := hends 0 (by simp) (by simp)
  have h₁ : ∀ u, p 1 ≠ γ u := hends 1 (by simp) (by simp)
  -- the path stays at its ends
  set p' : ℝ → S := fun x => p (projIcc 0 1 zero_le_one x) with hp'def
  have hp'c : Continuous p' := hp.comp (continuous_subtype_val.comp continuous_projIcc)
  have hp' : ∀ x ∈ Icc (0 : ℝ) 1, p' x = p x := fun x hx => by
    simp only [hp'def, projIcc_of_mem _ hx]
  have hbase : ∀ x, p' x ≠ γ (Circle.exp θ₀) := fun x e => ht₀ (Finset.mem_image.2
    ⟨_, (hX (_, Circle.exp θ₀)).2 ⟨(projIcc (0 : ℝ) 1 zero_le_one x).2, e⟩, rfl⟩)
  -- the angles of the crossings
  have hex : ∀ t : Circle, ∃ τ : ℝ, Circle.exp θ₀ ≠ t →
      τ ∈ Ioo θ₀ (θ₀ + 2 * π) ∧ Circle.exp τ = t := fun t => by
    by_cases ht : Circle.exp θ₀ = t
    · exact ⟨0, fun h => absurd ht h⟩
    · obtain ⟨τ, hτ, e⟩ := exists_exp_eq_mem_Ioo ht
      exact ⟨τ, fun _ => ⟨hτ, e⟩⟩
  choose τ hτ using hex
  have hτX : ∀ m ∈ X, τ m.2 ∈ Ioo θ₀ (θ₀ + 2 * π) ∧ Circle.exp (τ m.2) = m.2 := fun m hm =>
    hτ _ fun e => ht₀ (Finset.mem_image.2 ⟨m, hm, e.symm⟩)
  have hinj : InjOn (fun m : ℝ × Circle => (m.1, τ m.2)) X := fun m hm m' hm' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.injEq .. ▸ e
    exact Prod.ext e₁ (by rw [← (hτX m hm).2, ← (hτX m' hm').2, e₂])
  set A : ℝ × ℝ → ℂ := fun q => deriv (fun x => chartAt ℂ (γ (Circle.exp q.2)) (p x)) q.1
  set B : ℝ × ℝ → ℂ := fun q => velocity γ (Circle.exp q.2)
  have hsign : ∀ m ∈ X, (SignType.sign (conj (A (m.1, τ m.2)) * B (m.1, τ m.2)).im : ℤ) =
      -passSign p γ m := fun m hm => by
    rw [passSign, ← SignType.coe_neg, ← Left.sign_neg]
    congr 2
    simp only [A, B, (hτX m hm).2, mul_im, conj_re, conj_im]
    ring
  have hsum : pairIncrement p' (γ ∘ Circle.exp) 0 1 θ₀ (θ₀ + 2 * π) =
      -((∑ q ∈ X.image fun m => (m.1, τ m.2), (SignType.sign (conj (A q) * B q).im : ℤ) : ℤ) : ℂ) *
        (2 * π * Complex.I) := by
    refine pairIncrement_eq_of_transverse hp'c (hγ.comp Circle.exp.continuous) zero_le_one
      (by linarith [Real.two_pi_pos]) _ (fun q hq => ?_) (fun x hx t ht e => ?_) fun q hq => ?_
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨(h m ((hX m).1 hm)).1, (hτX m hm).1⟩
    · have e' : p x = γ (Circle.exp t) := hp' x hx ▸ e
      have hm := (hX (x, Circle.exp t)).2 ⟨hx, e'⟩
      have hne : θ₀ ≠ t := fun h' => hbase x (h' ▸ e)
      obtain ⟨h₂, h₃⟩ := hτX _ hm
      exact Finset.mem_image.2 ⟨_, hm, Prod.ext rfl (Circle.exp_injOn_Ioc (by linarith)
        (Ioo_subset_Ioc_self h₂) ⟨lt_of_le_of_ne ht.1 hne, ht.2⟩ h₃)⟩
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨h₂, h₃⟩ := h m ((hX m).1 hm)
      have e := (hτX m hm).2
      have e' : p' m.1 = γ m.2 := (hp' _ (Ioo_subset_Icc_self h₂)).trans ((hX m).1 hm).2
      have hloc : p' =ᶠ[𝓝 m.1] p := by
        filter_upwards [Ioo_mem_nhds h₂.1 h₂.2] with x hx using hp' x (Ioo_subset_Icc_self hx)
      have h₄ : passSign p γ (m.1, Circle.exp (τ m.2)) ≠ 0 := by rwa [e]
      refine ⟨by simp [e, e'], ?_, ?_, ?_⟩
      · simp only [A, e, e']
        exact (hasDerivAt_of_passSign_ne_zero h₃).congr_of_eventuallyEq
          (hloc.fun_comp (chartAt ℂ (γ m.2)))
      · simp only [B, e', Function.comp_apply]
        simpa only [e] using hasDerivAt_curve_of_passSign_ne_zero h₄
      · intro h0
        have := hsign m hm
        rw [h0, sign_zero, SignType.coe_zero, zero_eq_neg] at this
        exact h₃ this
  rw [Finset.sum_image hinj, Finset.sum_congr rfl hsign, Finset.sum_neg_distrib, Int.cast_neg,
    neg_neg] at hsum
  have h₀' : ∀ u, p' 0 ≠ γ u := fun u => by rw [hp' 0 (by simp)]; exact h₀ u
  have h₁' : ∀ u, p' 1 ≠ γ u := fun u => by rw [hp' 1 (by simp)]; exact h₁ u
  have hoff : ∀ {x}, (∀ u, p' x ≠ γ u) → ∀ {θ}, IsOff (single (p' x)) (loopAt γ θ) :=
    fun h θ t _ e => h _ (mem_points_single.1 e).symm
  have key := passNumber_single_mul hp'c hγ hbase h₀' h₁'
  rw [hsum] at key
  rw [passNumber_loopAt hγ (IND.continuous_single hp).continuousOn
      (fun u e => h₀ u (mem_points_single.1 e).symm) (fun u e => h₁ u (mem_points_single.1 e).symm)
      θ θ₀,
    passNumber_congr (T := fun x => single (p' x)) (Δ := fun _ => loopAt γ θ₀)
      ⟨(IND.continuous_single hp'c).continuousOn,
        ((continuous_loopAt hγ θ₀).comp continuous_snd).continuousOn,
        fun _ _ => loopAt_zero_eq γ θ₀⟩ (hoff h₀') (hoff h₁')
      (fun x hx => by rw [hp' x hx]) fun _ _ _ _ => rfl]
  rw [← hfin.coe_toFinset, finsum_mem_coe_finset]
  exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero key

/-- Homotopic paths of tuples have one pass number. -/
theorem passNumber_eq_of_homotopic {A B : SymmetricProductSpace S d} {T T' : Path A B}
    (h : T.Homotopic T') (hγ : Continuous γ) (hA : ∀ u, γ u ∉ points A) (hB : ∀ u, γ u ∉ points B)
    (θ : ℝ) :
    passNumber T.extend (fun _ => loopAt γ θ) = passNumber T'.extend fun _ => loopAt γ θ := by
  obtain ⟨F⟩ := h
  have hA' : ∀ t, loopAt γ θ t ∉ points A := fun t => hA _
  have hB' : ∀ t, loopAt γ θ t ∉ points B := fun t => hB _
  have := passNumber_eq_of_homotopy (Δ := fun _ => loopAt γ θ)
    (H := fun z => F (projIcc 0 1 zero_le_one z.2, projIcc 0 1 zero_le_one z.1))
    ⟨by fun_prop, ((continuous_loopAt hγ θ).comp continuous_snd).continuousOn,
      fun _ _ => loopAt_zero_eq γ θ⟩ (fun r _ t _ => by simpa using hA' t)
    fun r _ t _ => by simpa using hB' t
  simp only [projIcc_left, projIcc_right] at this
  exact (congrArg (fun f => passNumber f _) (funext fun x => (F.apply_zero _).symm)).trans
    (this.trans (congrArg (fun f => passNumber f _) (funext fun x => F.apply_one _)))

/-- **The crossing number is the pass number**; so a path of tuples has at most one. -/
theorem HasCrossingNumber.eq_passNumber {A B : SymmetricProductSpace S d} {T : Path A B} {n : ℤ}
    (hγ : Continuous γ) (h : HasCrossingNumber T γ n) (θ : ℝ) :
    n = passNumber T.extend fun _ => loopAt γ θ := by
  obtain ⟨T', p, hT, hp, hT', hm, rfl⟩ := h
  have hoff : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, x ∉ Ioo (0 : ℝ) 1 → ∀ u, p k x ≠ γ u :=
    fun k x hx hx' u e => hx' (hm k (x, u) ⟨hx, e⟩).1
  have h₀ : ∀ k u, p k 0 ≠ γ u := fun k => hoff k 0 (by simp) (by simp)
  have h₁ : ∀ k u, p k 1 ≠ γ u := fun k => hoff k 1 (by simp) (by simp)
  have hA : A = mk fun k => p k 0 := by simpa using hT' 0
  have hB : B = mk fun k => p k 1 := by simpa using hT' 1
  have hA' : ∀ u, γ u ∉ points A := fun u hu => by
    obtain ⟨k, e⟩ := mem_points_mk.1 (hA ▸ hu)
    exact h₀ k u e
  have hB' : ∀ u, γ u ∉ points B := fun u hu => by
    obtain ⟨k, e⟩ := mem_points_mk.1 (hB ▸ hu)
    exact h₁ k u e
  rw [passNumber_eq_of_homotopic hT hγ hA' hB' θ,
    passNumber_congr (T := fun x => mk fun k => p k x) (Δ := fun _ => loopAt γ θ)
      ⟨(mk.continuous.comp (continuous_pi fun k => hp k)).continuousOn,
        ((continuous_loopAt hγ θ).comp continuous_snd).continuousOn,
        fun _ _ => loopAt_zero_eq γ θ⟩ (fun t _ => hA ▸ hA' _) (fun t _ => hB ▸ hB' _)
      (fun x hx => by rw [Path.extend_apply _ hx, hT']) fun _ _ _ _ => rfl,
    passNumber_mk (fun k => (hp k).continuousOn)
      ((continuous_loopAt hγ θ).comp continuous_snd).continuousOn (fun _ _ => loopAt_zero_eq γ θ)
      (fun k t _ e => h₀ k _ e.symm) fun k t _ e => h₁ k _ e.symm]
  exact Finset.sum_congr rfl fun k _ => (passNumber_single_eq_finsum (hp k) hγ (hm k) θ).symm

end FurtherNotions.TriangleChern

end
