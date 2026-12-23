/-
Lemmas only: classes of triangles at two waves in some of the bands.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.BandModel
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.Proofs.BandAdjust
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.Proofs.WaveTest
import Canon.Lemmas.FloerAnalysis.HS.EdgeMatching
import Canon.Lemmas.FloerAnalysis.SURG.ClassEdges
import Canon.Lemmas.FloerAnalysis.Stab.ModelTurns

/-!
# Classes of triangles at two waves in some of the bands

Let two families agree with two waves in some bands and let their other curves miss these bands.
Two classes of triangles with one first and second vertex and with no jumps across the other
curves of the second family differ by a disc of the first and third family and periodic classes of
these bands.  Where such discs are trivial and such periodic classes have no jumps the classes
agree.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_periodic_difference`: the difference.
* `FloerTheory.BorderedUniqueness.Lower.eq_thin_of_index_nonpos`: they agree.
* `FloerTheory.BorderedUniqueness.Lower.exists_band_jump_zero`: test points against periodic classes.
-/

open Set Function Filter Topology Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (IsBandFamily bandCurve wave topAngle)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ} {K : Set S}

section Difference

variable [Nonempty S] {ι : Type*} [Finite ι] {G : ι → ℝ × ℝ → S} {v v' : ℝ × ℝ}
  {a b c : Fin d → Circle → S} {e : ι → Fin d} {x y z₀ z : SymmetricProductSpace S d}
  (hG : IsBandFamily K G) (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1)
  (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b)
  (hbc : Crosses b c) (hac : Crosses a c) (he : Injective e)
  (hae : ∀ i, a (e i) = bandCurve G v i) (hbe : ∀ i, b (e i) = bandCurve G v' i)
  (hoff : ∀ k ∉ range e, ∀ i q, |(q : ℝ × ℝ).2| < 1 → G i q ∉ range (a k) ∪ range (b k))
  (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) (hy : y ∈ torus (range ∘ b) ∩ torus (range ∘ c))
  (hz₀ : z₀ ∈ torus (range ∘ a) ∩ torus (range ∘ c)) (hz : z ∈ torus (range ∘ a) ∩ torus (range ∘ c))

include hG hv hv' ha hb hc hab hbc hac he hae hbe hoff hx hy hz₀ hz

/-- **The difference of two classes.** -/
theorem exists_periodic_difference
    {ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y z₀}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y z}
    {μ₀ μ : ℤ} (hμ₀ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ₀ μ₀)
    (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ) {f₀ f : S → ℤ}
    (hf₀ : HS.IsTriangleMultiplicities a b c ψ₀ f₀) (hf : HS.IsTriangleMultiplicities a b c ψ f)
    (hjump : ∀ k ∉ range e, ∃ t, (∀ l, b k (Circle.exp t) ∉ range (a l)) ∧
      (∀ l, b k (Circle.exp t) ∉ range (c l)) ∧ HasJump f (b k) t 0 ∧ HasJump f₀ (b k) t 0) :
    ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) z₀ z) (g P : S → ℤ) (n : Fin d → ℤ),
      IsDomain (range ∘ a) (range ∘ c) φ g ∧ IsMaslovIndex (range ∘ a) (range ∘ c) φ (μ - μ₀) ∧
      (∀ p, p ∉ circleSet a → p ∉ circleSet b → p ∉ circleSet c → f p = g p + (P p + f₀ p)) ∧
      (∀ u ∈ offCurves (range ∘ a) (range ∘ b),
        ∀ u' ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) u, P u' = P u) ∧
      (∀ p ∈ offCurves (range ∘ a) (range ∘ b),
        (∀ i q, |(q : ℝ × ℝ).2| < 1 → G i q ≠ p) → P p = 0) ∧
      (∀ k ∉ range e, n k = 0) ∧
      (∀ k t, (∀ l, a k (Circle.exp t) ∉ range (b l)) → HasJump P (a k) t (n k)) ∧
      ∀ k t, (∀ l, b k (Circle.exp t) ∉ range (a l)) → HasJump P (b k) t (-n k) := by
  classical
  have hba : Crosses b a := Isotopy.crosses_swap hab
  have hsel : ∀ k, ∃ t j j₀, (∀ l, b k (Circle.exp t) ∉ range (a l)) ∧
      (∀ l, b k (Circle.exp t) ∉ range (c l)) ∧ HasJump f (b k) t j ∧ HasJump f₀ (b k) t j₀ ∧
      (k ∉ range e → j = j₀) := fun k => by
    by_cases hk : k ∈ range e
    · obtain ⟨t, hta, htc⟩ := HS.exists_angle_notMem_two ha hb hc hba hbc k
      obtain ⟨j, hj⟩ := HS.exists_hasJump_second ha hb hc hf hta htc
      obtain ⟨j₀, hj₀⟩ := HS.exists_hasJump_second ha hb hc hf₀ hta htc
      exact ⟨t, j, j₀, hta, htc, hj, hj₀, fun h => absurd hk h⟩
    · obtain ⟨t, hta, htc, hj, hj₀⟩ := hjump k hk
      exact ⟨t, 0, 0, hta, htc, hj, hj₀, fun _ => rfl⟩
  choose t j j₀ hta htc hj hj₀ heq using hsel
  obtain ⟨φ₁, P, hP, hφ₁, hout, hPa, hPb⟩ := hG.exists_periodicClass_of_bands hv hv' ha hb hab he
    hae hbe hoff hx.1 hx.2 (fun k => j₀ k - j k) fun k hk => by simp [heq k hk]
  have hoff' : ∀ {p}, p ∉ circleSet a → p ∉ circleSet b →
      p ∈ offCurves (range ∘ a) (range ∘ b) := fun h₁ h₂ h => h.elim h₁ h₂
  have hsum : HS.IsTriangleMultiplicities a b c (spliceFirst φ₁ ψ₀) (P + f₀) := fun p h₁ h₂ h₃ =>
    isTriangleMultiplicity_spliceFirst (a := range ∘ a) (b := range ∘ b) (c := range ∘ c) h₁ h₂ h₃
      ((hP p (hoff' (fun h => (mem_iUnion.1 h).elim h₁) fun h => (mem_iUnion.1 h).elim h₂) _).2 rfl)
      (hf₀ p h₁ h₂ h₃)
  have hμ₁ := Polygon.isTriangleIndex_spliceFirst ha hb hc hab hbc hac hφ₁ hμ₀
  rw [zero_add] at hμ₁
  obtain ⟨φ, hφ, hmult⟩ := HS.exists_class_difference_second ha hb hc hab hbc hac hx.1 hx.2 hy.1
    hy.2 hz₀.1 hz₀.2 hz.1 hz.2 hμ₁ hμ hsum hf fun k => ⟨t k, j k, hta k, htc k, hj k, by
      simpa only [neg_sub, sub_add_cancel] using (hPb k (t k) (hta k)).add (hj₀ k)⟩
  obtain ⟨g, hg⟩ := exists_isDomain φ
  refine ⟨φ, g, P, fun k => j₀ k - j k, hg, hφ, fun p h₁ h₂ h₃ => ?_, fun u hu u' hu' =>
    hP.eq_of_mem_connectedComponentIn (fun l => ha.isClosed_range l) (fun l => hb.isClosed_range l)
      hu hu', hout, fun k hk => by simp [heq k hk], hPa, hPb⟩
  have h := (hg p (fun h' => h'.elim h₁ h₃) _).1 (hmult p (fun k h' => h₁ (mem_iUnion.2 ⟨k, h'⟩))
    (fun k h' => h₂ (mem_iUnion.2 ⟨k, h'⟩)) fun k h' => h₃ (mem_iUnion.2 ⟨k, h'⟩))
  simp only [Pi.add_apply] at h
  omega

/-- **The classes of index at most zero agree** where the discs of the first and third family are
trivial and the periodic classes of the bands have no jumps. -/
theorem eq_thin_of_index_nonpos [PreconnectedSpace S]
    {ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y z₀}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y z}
    {μ : ℤ} (hμ₀ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ₀ 0)
    (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ) (hμ0 : μ ≤ 0) {f₀ f : S → ℤ}
    (hf₀ : HS.IsTriangleMultiplicities a b c ψ₀ f₀) (hf : HS.IsTriangleMultiplicities a b c ψ f)
    (hjump : ∀ k ∉ range e, ∃ t, (∀ l, b k (Circle.exp t) ∉ range (a l)) ∧
      (∀ l, b k (Circle.exp t) ∉ range (c l)) ∧ HasJump f (b k) t 0 ∧ HasJump f₀ (b k) t 0)
    {F M : Set S} {w₀ : S}
    (hcurves : ∀ q ∈ F ∪ M ∪ {w₀}, q ∉ circleSet a ∧ q ∉ circleSet b ∧ q ∉ circleSet c)
    (hfar : ∀ q ∈ F ∪ {w₀}, ∀ i r, |(r : ℝ × ℝ).2| < 1 → G i r ≠ q)
    (hnn : ∀ q ∈ F ∪ M, 0 ≤ f q) (hfw : f w₀ = 0) (hzero : ∀ q ∈ F ∪ M ∪ {w₀}, f₀ q = 0)
    (hdisc : ∀ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) z₀ z) (g : S → ℤ) (ν : ℤ),
      IsDomain (range ∘ a) (range ∘ c) φ g → IsMaslovIndex (range ∘ a) (range ∘ c) φ ν →
      (∀ q ∈ F, 0 ≤ g q) → g w₀ = 0 → ν ≤ 0 →
      z₀ = z ∧ ∀ q ∈ offCurves (range ∘ a) (range ∘ c), g q = 0)
    (hkill : ∀ (P : S → ℤ) (n : Fin d → ℤ),
      (∀ u ∈ offCurves (range ∘ a) (range ∘ b),
        ∀ u' ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) u, P u' = P u) →
      (∀ u ∈ M, 0 ≤ P u) →
      (∀ p ∈ offCurves (range ∘ a) (range ∘ b),
        (∀ i q, |(q : ℝ × ℝ).2| < 1 → G i q ≠ p) → P p = 0) →
      (∀ k ∉ range e, n k = 0) →
      (∀ k t, (∀ l, a k (Circle.exp t) ∉ range (b l)) → HasJump P (a k) t (n k)) →
      ∀ k, n k = 0) :
    z = z₀ ∧ ∀ p, p ∉ circleSet a → p ∉ circleSet b → p ∉ circleSet c → f p = f₀ p := by
  obtain ⟨φ, g, P, n, hg, hφ, hfg, hPk, hPout, hn0, hPa, hPb⟩ := exists_periodic_difference hG hv
    hv' ha hb hc hab hbc hac he hae hbe hoff hx hy hz₀ hz hμ₀ hμ hf₀ hf hjump
  have hfarP : ∀ q ∈ F ∪ {w₀}, g q = f q ∧ P q = 0 := fun q hq => by
    obtain ⟨h₁, h₂, h₃⟩ := hcurves q (hq.elim (fun h => Or.inl (Or.inl h)) Or.inr)
    have hP0 := hPout q (fun h => h.elim h₁ h₂) (hfar q hq)
    refine ⟨?_, hP0⟩
    rw [hfg q h₁ h₂ h₃, hP0, hzero q (hq.elim (fun h => Or.inl (Or.inl h)) Or.inr)]
    ring
  obtain ⟨rfl, hg0⟩ := hdisc φ g _ hg hφ
    (fun q hq => (hfarP q (Or.inl hq)).1.symm ▸ hnn q (Or.inl hq))
    ((hfarP w₀ (Or.inr rfl)).1.trans hfw) (by omega)
  refine ⟨rfl, fun p h₁ h₂ h₃ => ?_⟩
  have hfP : ∀ q, q ∉ circleSet a → q ∉ circleSet b → q ∉ circleSet c → f q = P q + f₀ q :=
    fun q h₁ h₂ h₃ => by rw [hfg q h₁ h₂ h₃, hg0 q fun h => h.elim h₁ h₃, zero_add]
  have hn : ∀ k, n k = 0 := hkill P n hPk (fun u hu => by
    obtain ⟨h₁, h₂, h₃⟩ := hcurves u (Or.inl (Or.inr hu))
    have h := hnn u (Or.inr hu)
    rwa [hfP u h₁ h₂ h₃, hzero u (Or.inl (Or.inr hu)), add_zero] at h) hPout hn0 hPa
  obtain ⟨hw₁, hw₂, -⟩ := hcurves w₀ (Or.inr rfl)
  have hU : (⋃ i : Bool, circleSet (cond i a b))ᶜ = offCurves (range ∘ a) (range ∘ b) := by
    ext q
    simp [offCurves, curveUnion, circleSet]
    tauto
  suffices hP0 : P p = 0 by rw [hfP p h₁ h₂ h₃, hP0, zero_add]
  refine HS.eq_zero_of_hasJump_zero (C := fun i : Bool => cond i a b)
    (by rintro (_ | _); exacts [hb, ha]) (finite_curves_inter ha hb hab) (g := P)
    (by
      rintro (_ | _) (_ | _) h
      exacts [absurd rfl h, fun q hq => ⟨hq.2, hq.1⟩, fun q hq => hq, absurd rfl h])
    (fun u hu u' hu' => hPk u (hU ▸ hu) u' (hU ▸ hu')) (fun i k θ hθ => ?_) (y₀ := w₀) ?_
    (fun h => hw₁ h.1) (hPout w₀ (fun h => h.elim hw₁ hw₂) (hfar w₀ (Or.inr rfl))) p ?_
  · cases i
    · exact neg_zero (G := ℤ) ▸ hn k ▸ hPb k θ fun l hl =>
        hθ ⟨mem_iUnion.2 ⟨l, hl⟩, mem_iUnion.2 ⟨k, _, rfl⟩⟩
    · exact hn k ▸ hPa k θ fun l hl => hθ ⟨mem_iUnion.2 ⟨k, _, rfl⟩, mem_iUnion.2 ⟨l, hl⟩⟩
  · intro h
    obtain ⟨_ | _, hi⟩ := mem_iUnion.1 h
    exacts [hw₂ hi, hw₁ hi]
  · rintro (h | h)
    · obtain ⟨_ | _, hi⟩ := mem_iUnion.1 h
      exacts [h₂ hi, h₁ hi]
    · exact h₁ h.1

end Difference

/-- **Test points against periodic classes.**  Below a bound there are finitely many test points
off the windows of the tops of a wave and the cores: a periodic function of two families that are
these in some bands, zero outside their thinner strips and non-negative at the test points in them,
has no jumps there when the other curves miss these bands. -/
theorem exists_band_jump_zero {G : Fin d → ℝ × ℝ → S} (hG : IsBandFamily K G)
    {A : Fin d → Circle → S} (hA : IsCurveFamily A)
    (hoff : ∀ i u, Real.sin u = 0 → G i (u, 0) ∉ circleSet A) :
    ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ {ε : ℝ}, 0 < ε → ∀ {t : ℝ}, t ≠ 0 → |t| < τ →
      ∀ {v v' : ℝ × ℝ}, v = 0 ∧ v' = (t, 0) ∨ v = (t, 0) ∧ v' = 0 →
      ∃ M : Set S, M.Finite ∧
        (∀ u ∈ M, u ∉ circleSet A ∧ u ∉ circleSet (bandCurve G v) ∧
          u ∉ circleSet (bandCurve G v') ∧
          (∀ i (q : ℝ × ℝ), |q.2| < 1 → ε - 1 < Real.cos (q.1 - topAngle G v v' i) → G i q ≠ u) ∧
          u ∈ ⋃ i, G i '' {q | |q.2| < 1}) ∧
        ∀ (a b : Fin d → Circle → S) (s : Set (Fin d)), IsCurveFamily a → IsCurveFamily b →
          (∀ i ∈ s, a i = bandCurve G v i ∧ b i = bandCurve G v' i) →
          (∀ k ∉ s, ∀ i ∈ s, ∀ q : ℝ × ℝ, |q.2| < 1 → G i q ∉ range (a k) ∪ range (b k)) →
          ∀ (P : S → ℤ) (n : Fin d → ℤ),
          (∀ u ∈ offCurves (range ∘ a) (range ∘ b),
            ∀ u' ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) u, P u' = P u) →
          (∀ u ∈ M, (∃ i ∈ s, ∃ q : ℝ × ℝ, |q.2| < 1 ∧ G i q = u) → 0 ≤ P u) →
          (∀ p ∈ offCurves (range ∘ a) (range ∘ b),
            (∀ i ∈ s, ∀ q : ℝ × ℝ, |q.2| < τ / 2 → G i q ≠ p) → P p = 0) →
          (∀ k ∉ s, n k = 0) →
          (∀ k θ, (∀ l, a k (Circle.exp θ) ∉ range (b l)) → HasJump P (a k) θ (n k)) →
          ∀ k, n k = 0 := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨τ, hτ, hwave⟩ := exists_wave_jump_zero hG hA hoff
  refine ⟨τ, hτ, fun {ε} hε {t} ht htτ {v v'} hvv' => ?_⟩
  obtain ⟨M, hM, hMprop, hkill⟩ := hwave hε ht htτ hvv'
  obtain ⟨hv, hv'⟩ : |v.1| + |v.2| < τ ∧ |v'.1| + |v'.2| < τ := by
    rcases hvv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [htτ, hτ.1]
  refine ⟨M, hM, fun u hu => ⟨(hMprop u hu).1, (hMprop u hu).2.1, (hMprop u hu).2.2.1,
    fun i q h₁ h₂ => interior_subset (hMprop u hu).2.2.2.1 i q h₁ h₂, (hMprop u hu).2.2.2.2⟩,
    fun a b s ha hb hs hmiss P n hP hnn hout hn0 hjump => ?_⟩
  set B : Set S := ⋃ i ∈ s, G i '' {q | |q.2| < τ} with hBdef
  have hlt : ∀ {q : ℝ × ℝ}, |q.2| < τ → |q.2| < 1 := fun h => h.trans_le hτ.2
  have hBo : IsOpen B := isOpen_biUnion fun i _ => (hG.isBand i).isOpen_image
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const) fun q hq => hlt hq
  have hO : IsOpen (offCurves (range ∘ a) (range ∘ b)) :=
    ((isClosed_iUnion_of_finite ha.isClosed_range).union
      (isClosed_iUnion_of_finite hb.isClosed_range)).isOpen_compl
  -- points of the strips off the waves are off the families
  have hBoff : ∀ p ∈ B, p ∉ circleSet (bandCurve G v) → p ∉ circleSet (bandCurve G v') →
      p ∈ offCurves (range ∘ a) (range ∘ b) := by
    intro p hp h₁ h₂
    obtain ⟨i, hi, q, hq, rfl⟩ := mem_iUnion₂.1 hp
    rintro (h | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h <;> by_cases hks : k ∈ s
    · exact h₁ (mem_iUnion.2 ⟨k, by simpa [(hs k hks).1] using hk⟩)
    · exact hmiss k hks i hi q (hlt hq) (Or.inl hk)
    · exact h₂ (mem_iUnion.2 ⟨k, by simpa [(hs k hks).2] using hk⟩)
    · exact hmiss k hks i hi q (hlt hq) (Or.inr hk)
  set P' : S → ℤ := fun p => if p ∈ B then P p else 0 with hP'def
  -- outside the closed strips of half the height it is zero
  set D : Set S := ⋃ i ∈ s, G i '' (Icc 0 (2 * π) ×ˢ Icc (-(τ / 2)) (τ / 2))
  have hDc : IsClosed D := (toFinite s).isClosed_biUnion fun i _ =>
    ((isCompact_Icc.prod isCompact_Icc).image (hG.isBand i).contMDiff.continuous).isClosed
  have hDmem : ∀ i ∈ s, ∀ q : ℝ × ℝ, |q.2| ≤ τ / 2 → G i q ∈ D := fun i hi q hq =>
    mem_iUnion₂.2 ⟨i, hi, (toIcoMod Real.two_pi_pos 0 q.1, q.2),
      ⟨⟨(toIcoMod_mem_Ico Real.two_pi_pos 0 q.1).1,
        by linarith [(toIcoMod_mem_Ico Real.two_pi_pos 0 q.1).2]⟩, abs_le.1 hq⟩, by
      rw [toIcoMod, zsmul_eq_mul]
      exact (show Periodic (fun u => G i (u, q.2)) (2 * π) from
        fun u => (hG.isBand i).periodic u _).sub_int_mul_eq _⟩
  have hDB : D ⊆ B := iUnion₂_subset fun i hi => by
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    exact mem_iUnion₂.2 ⟨i, hi, q, show |q.2| < τ by linarith [abs_le.2 hq, hτ.1], rfl⟩
  have hzero : ∀ p ∉ D, p ∉ circleSet (bandCurve G v) → p ∉ circleSet (bandCurve G v') →
      P' p = 0 := fun p hp h₁ h₂ => by
    simp only [hP'def]
    split_ifs with hB
    · exact hout p (hBoff p hB h₁ h₂) fun i hi q hq he => hp (he ▸ hDmem i hi q hq.le)
    · rfl
  have hW : IsOpen (offCurves (range ∘ bandCurve G v) (range ∘ bandCurve G v')) :=
    ((isClosed_iUnion_of_finite (hG.isCurveFamily_bandCurve
      (hv.trans_le hτ.2)).isClosed_range).union (isClosed_iUnion_of_finite
      (hG.isCurveFamily_bandCurve (hv'.trans_le hτ.2)).isClosed_range)).isOpen_compl
  -- it is locally constant off the waves
  have hloc : ∀ p ∈ offCurves (range ∘ bandCurve G v) (range ∘ bandCurve G v'),
      ∀ᶠ p' in 𝓝 p, P' p' = P' p := by
    intro p hp
    have h₁ : p ∉ circleSet (bandCurve G v) := fun h => hp (Or.inl h)
    have h₂ : p ∉ circleSet (bandCurve G v') := fun h => hp (Or.inr h)
    by_cases hB : p ∈ B
    · have hpo := hBoff p hB h₁ h₂
      filter_upwards [hBo.mem_nhds hB,
        hO.connectedComponentIn.mem_nhds (mem_connectedComponentIn hpo)] with p' hp'B hp'c
      simp only [hP'def, if_pos hB, if_pos hp'B]
      exact hP p hpo p' hp'c
    · have hD : p ∉ D := fun h => hB (hDB h)
      filter_upwards [hDc.isOpen_compl.mem_nhds hD, hW.mem_nhds hp] with p' h hp'
      rw [hzero p hD h₁ h₂, hzero p' h (fun h' => hp' (Or.inl h')) fun h' => hp' (Or.inr h')]
  refine hkill P' n (fun u hu u' hu' => ?_) (fun u hu => ?_)
    (fun p h₁ h₂ hp => if_neg fun hB => ?_) fun k θ hkθ => ?_
  · exact isPreconnected_connectedComponentIn.constant
      (fun p hp => ((tendsto_nhds_of_eventually_eq (hloc p (connectedComponentIn_subset _ _ hp))
        ).mono_left nhdsWithin_le_nhds)) hu' (mem_connectedComponentIn hu)
  · simp only [hP'def]
    split_ifs with hB
    · obtain ⟨i, hi, q, hq, rfl⟩ := mem_iUnion₂.1 hB
      exact hnn _ hu ⟨i, hi, q, hlt hq, rfl⟩
    · exact le_rfl
  · obtain ⟨i, -, q, hq, rfl⟩ := mem_iUnion₂.1 hB
    exact hp i q hq rfl
  · have hv1 := hv.trans_le hτ.2
    set x := bandCurve G v k (Circle.exp θ) with hx
    have hxe : x = G k (θ, wave v θ) := hG.bandCurve_exp hv1 k θ
    have hwτ : |wave v θ| < τ := (Isotopy.abs_wave_le v θ).trans_lt hv
    have ht' := tendsto_sidePoint (bandCurve G v k) θ
    have htn : ∀ {T : Set S}, T ∈ 𝓝 x → ∀ᶠ ε : ℝ in 𝓝[>] 0,
        sidePoint (bandCurve G v k) θ ε ∈ T ∧ sidePoint (bandCurve G v k) θ (-ε) ∈ T :=
      fun {T} hT => ((ht'.eventually hT).and ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually
        (ht'.eventually hT))).filter_mono nhdsWithin_le_nhds
    by_cases hks : k ∈ s
    · have hxB : x ∈ B := mem_iUnion₂.2 ⟨k, hks, _, hwτ, hxe.symm⟩
      have hjk := hjump k θ fun l hl => by
        rw [(hs k hks).1] at hl
        by_cases hls : l ∈ s
        · exact hkθ (mem_iUnion.2 ⟨l, by simpa [(hs l hls).2] using hl⟩)
        · rw [← hx, hxe] at hl
          exact hmiss l hls k hks _ (hlt hwτ) (Or.inr hl)
      rw [(hs k hks).1] at hjk
      filter_upwards [hjk, htn (hBo.mem_nhds hxB)] with ε h hb'
      simpa only [hP'def, if_pos hb'.1, if_pos hb'.2] using h
    · rw [hn0 k hks]
      have hxD : x ∉ D := fun h => by
        obtain ⟨i, hi, q, hq, he⟩ := mem_iUnion₂.1 h
        rw [hxe] at he
        exact hks (hG.eq_of_apply_eq i k q _ (by linarith [abs_le.2 hq.2, hτ.2, hτ.1])
          (hlt hwτ) he ▸ hi)
      have hv1' := hv'.trans_le hτ.2
      filter_upwards [htn (hDc.isOpen_compl.mem_nhds hxD),
        Stab.eventually_sidePoint_mem_offCurves (hG.isCurveFamily_bandCurve hv1)
          (hG.isCurveFamily_bandCurve hv1') fun l hl => hkθ (mem_iUnion.2 ⟨l, hl⟩)] with ε hD hc
      rw [hzero _ hD.1 (fun h => hc.1 (Or.inl h)) fun h => hc.1 (Or.inr h),
        hzero _ hD.2 (fun h => hc.2 (Or.inl h)) fun h => hc.2 (Or.inr h), sub_self]

end FloerTheory.BorderedUniqueness.Lower

end
