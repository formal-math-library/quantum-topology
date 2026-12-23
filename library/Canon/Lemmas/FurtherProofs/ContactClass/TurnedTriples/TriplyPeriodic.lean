/-
Triply periodic domains as multi-periodic domains.
-/
import Canon.Lemmas.FloerAnalysis.CLS.PeriodicCorners
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain
import Canon.Lemmas.FloerAnalysis.TRI.MultiDiagramDomains
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Translates

/-!
# Triply periodic domains

A function on the regions of three families of circles that jumps by one number along each circle
has no corner at the crossings.  So the triply periodic domains of a triple with one basepoint are
multi-periodic domains.

## Main results

* `FurtherProofs.ContactClass.exists_isCrossingChart_of_hasJump`: no corner at a crossing.
* `FurtherProofs.ContactClass.isMultiPeriodicDomain_of_isTriplyPeriodicDomain`.
* `FurtherProofs.ContactClass.eq_zero_of_isTriplyPeriodicDomain`: in an admissible triple.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open DomainBoundary
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b : Fin d → Circle → S} {B : Set S} {f : S → ℤ}

/-- A function on the regions that jumps by one number along a circle has no corner where it
crosses another one. -/
theorem exists_isCrossingChart_of_hasJump (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) (hB : IsClosed B)
    (hf : ∀ x ∉ (⋃ k, range (a k)) ∪ B, ∀ y ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ B)ᶜ x,
      f y = f x) {i j : Fin d} {θ φ : ℝ} (h : a i (Circle.exp θ) = b j (Circle.exp φ))
    (hBb : ∀ᶠ x in 𝓝 (a i (Circle.exp θ)), x ∈ B ↔ x ∈ ⋃ k, range (b k)) {n : ℤ}
    (hj : ∀ t, a i (Circle.exp t) ∉ B → HasJump f (a i) t n) :
    ∃ c, Manifold3.IsCrossingChart univ (⋃ k, range (a k)) B (a i (Circle.exp θ)) c ∧
      ∀ q : ZMod 4 → S, (∀ j, q j ∈ cornerSet c j) → ∑ j : ZMod 4, (-1) ^ j.val * f (q j) = 0 := by
  obtain ⟨r, σ, Ψ, hr, -, -, -, hΨ, hsub, hpar, -, hax⟩ := exists_straightening_crossing
    (n := 1) one_ne_zero ha hb hab ha.contMDiff hb.contMDiff h hBb
  have hax' : ∀ x ∈ Ψ.source, (x ∈ ⋃ k, range (a k) ↔ (Ψ x).im = 0) ∧ (x ∈ B ↔ (Ψ x).re = 0) :=
    fun x hx => ⟨(hax x hx).1, (hsub hx).trans (hax x hx).2⟩
  have hc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax'
  have key : ∀ (u : ℝ) (j k : ZMod 4), |u| < 1 → u ≠ 0 →
      (∀ e : ℝ, 0 < e → ‖(u : ℂ) + e * Complex.I‖ < 1 → (u : ℂ) + e * Complex.I ∈ sector j) →
      (∀ e : ℝ, 0 < e → ‖(u : ℂ) - e * Complex.I‖ < 1 → (u : ℂ) - e * Complex.I ∈ sector k) →
      f (quadrantPoint (CornerChart.onUniv Ψ) j) - f (quadrantPoint (CornerChart.onUniv Ψ) k) =
        n := by
    intro u j k hu hu0 hj' hk
    have hut : (u : ℂ) ∈ Ψ.target := by
      rw [hΨ.target_eq]
      simpa using hu
    have hoff : a i (Circle.exp (θ + r * u)) ∉ B := fun h => by
      rw [← hpar u hu] at h
      have h := (hax' _ (Ψ.map_target hut)).2.1 h
      rw [Ψ.right_inv hut] at h
      exact hu0 (by simpa using h)
    have hval : ∀ (l : ZMod 4) (s : ℂ), (∀ e : ℝ, 0 < e → ‖(u : ℂ) + e * s‖ < 1 →
        (u : ℂ) + e * s ∈ sector l) → ∀ᶠ e : ℝ in 𝓝[>] 0, f (Ψ.symm (u + e * s)) =
          f (quadrantPoint (CornerChart.onUniv Ψ) l) := by
      intro l s hs
      have hcn : ContinuousAt (fun e : ℝ => ‖(u : ℂ) + e * s‖) 0 := by fun_prop
      filter_upwards [nhdsWithin_le_nhds (hcn.preimage_mem_nhds
        (Iio_mem_nhds (by simpa using hu))), self_mem_nhdsWithin] with e he (he0 : 0 < e)
      exact CornerChart.apply_eq_quadrantPoint hf hc (hs e he0 he)
    refine (hasJump_of_axis (ha.injective i) (ha.contMDiff i) (ha.velocity_ne_zero i) hΨ hr hu hpar
      ?_ (hval j Complex.I hj') ?_).unique (hj _ hoff)
    · obtain ⟨U, hU, hpU, hUa⟩ := exists_isOpen_arc ha i (θ + r * u) (A := univ) univ_mem
      filter_upwards [hU.mem_nhds hpU, hB.isOpen_compl.mem_nhds hoff] with z hzU hzB hz
      refine eventually_eq_of_regions (isClosed_curves ha) hB hf ?_
      rintro (h | h)
      · obtain ⟨k, s, rfl⟩ := mem_iUnion.1 h
        obtain ⟨rfl, -⟩ := hUa k s hzU
        exact hz ⟨s, rfl⟩
      · exact hzB h
    · have := hval k (-Complex.I) fun e he hn => by
        simpa [sub_eq_add_neg] using hk e he (by simpa [sub_eq_add_neg] using hn)
      simpa [sub_eq_add_neg] using this
  refine ⟨_, hc, fun q hq => ?_⟩
  have hq' : ∀ l, f (q l) = f (quadrantPoint (CornerChart.onUniv Ψ) l) := fun l => by
    obtain ⟨z, hz, h⟩ := hq l
    exact h ▸ CornerChart.apply_eq_quadrantPoint hf hc hz
  have v1 : (1 : ZMod 4).val = 1 := rfl
  have v2 : (2 : ZMod 4).val = 2 := rfl
  have v3 : (3 : ZMod 4).val = 3 := rfl
  have h1 := key 2⁻¹ 0 3 (by norm_num [abs_of_pos]) (by norm_num)
    (fun e he hn => (Manifold3.mem_sector_iff 0 _).2 ⟨hn, by simp, by simpa using he⟩)
    fun e he hn => (Manifold3.mem_sector_iff 3 _).2 ⟨hn, by simp [v3], by simpa [v3] using he⟩
  have h2 := key (-2⁻¹) 1 2 (by norm_num [abs_of_pos]) (by norm_num)
    (fun e he hn => (Manifold3.mem_sector_iff 1 _).2 ⟨hn, by simp [v1], by simpa [v1] using he⟩)
    fun e he hn => (Manifold3.mem_sector_iff 2 _).2 ⟨hn, by simp [v2], by simpa [v2] using he⟩
  simp only [hq']
  rw [sum_neg_one_pow_val_mul fun l => f (quadrantPoint (CornerChart.onUniv Ψ) l)]
  linarith

/-- **Triply periodic domains are multi-periodic domains** of a triple with one basepoint. -/
theorem isMultiPeriodicDomain_of_isTriplyPeriodicDomain {N : MultiDiagram 3} {z : N.Surface}
    (hz : range N.w = {z}) {φ : N.Surface → ℤ}
    (hφ : IsTriplyPeriodicDomain (N.curve 0) (N.curve 1) (N.curve 2) z φ) :
    N.IsMultiPeriodicDomain φ := by
  obtain ⟨ja, jb, jc, hreg, h0, ha, hb, hc⟩ := hφ
  have : LocallyConnectedSpace N.Surface := ChartedSpace.locallyConnectedSpace ℂ N.Surface
  intro i
  set B : Set N.Surface := ⋃ m ∈ {m | m ≠ i}, ⋃ c, range (N.curve m c) with hBdef
  have hB : IsClosed B :=
    (Set.toFinite _).isClosed_biUnion fun m _ => isClosed_familySet N.isCurveFamily_curve m
  have hA : IsClosed (⋃ c, range (N.curve i c)) := isClosed_familySet N.isCurveFamily_curve i
  have hmem : ∀ x, x ∈ (⋃ c, range (N.curve i c)) ∪ B ↔ ∃ m, x ∈ ⋃ c, range (N.curve m c) := by
    intro x
    constructor
    · rintro (h | h)
      exacts [⟨i, h⟩, (mem_iUnion₂.1 h).imp fun _ h => h.2]
    · rintro ⟨m, h⟩
      by_cases hm : m = i
      exacts [.inl (hm ▸ h), .inr (mem_iUnion₂.2 ⟨m, hm, h⟩)]
  have hAB : ((⋃ c, range (N.curve i c)) ∪ B)ᶜ = offTriple (N.curve 0) (N.curve 1) (N.curve 2) := by
    refine congrArg compl (Set.ext fun x => (hmem x).trans ?_)
    rw [Fin.exists_fin_succ, Fin.exists_fin_two]
    exact or_assoc.symm
  have hf : ∀ x ∉ (⋃ k, range (N.curve i k)) ∪ B,
      ∀ y ∈ connectedComponentIn ((⋃ k, range (N.curve i k)) ∪ B)ᶜ x, φ y = φ x := by
    rw [hAB]
    exact fun x hx => hreg x (hAB ▸ hx)
  have hjump : ∃ M : Fin N.d → ℤ, ∀ k t, N.curve i k (Circle.exp t) ∉ B →
      HasJump φ (N.curve i k) t (M k) := by
    have key : ∀ {T : Set N.Surface} {j : Fin N.d → ℤ}, T ⊆ B →
        (∀ k, HasCircleJump φ (otherCircles (N.curve i) T k) (N.curve i k) (j k)) →
          ∃ M : Fin N.d → ℤ, ∀ k t, N.curve i k (Circle.exp t) ∉ B →
            HasJump φ (N.curve i k) t (M k) := by
      refine fun {T j} hT h => ⟨j, fun k t ht => Translates.hasJump_of_hasCircleJump (h k) ?_⟩
      rintro (h | h)
      · exact ht (hT h)
      · obtain ⟨l, hl, h⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (N.curve_disjoint i hl) h (mem_range_self _)
    have hsub : ∀ m, m ≠ i → Manifold3.circleSet (N.curve m) ⊆ B := fun m hm x hx =>
      mem_iUnion₂.2 ⟨m, hm, hx⟩
    fin_cases i
    · exact key (union_subset (hsub 1 (by decide)) (hsub 2 (by decide))) ha
    · exact key (union_subset (hsub 0 (by decide)) (hsub 2 (by decide))) hb
    · exact key (union_subset (hsub 0 (by decide)) (hsub 1 (by decide))) hc
  obtain ⟨M, hM⟩ := hjump
  refine isPeriodicDomain_of_isSplit (isSplit_of_forall_exists hA hB ?_ ?_) (by simp [hz, h0])
  · rw [← compl_eq_univ_sdiff]
    exact hf
  · rintro p ⟨hp, hpB⟩
    obtain ⟨k, s, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    obtain ⟨j, hji, hpj⟩ := mem_iUnion₂.1 hpB
    obtain ⟨k', s', hs'⟩ := mem_iUnion.1 hpj
    obtain ⟨θ', rfl⟩ := Circle.exp_surjective s'
    refine exists_isCrossingChart_of_hasJump (N.isCurveFamily_curve i) (N.isCurveFamily_curve j)
      (N.transverse i j (Ne.symm hji)) hB hf hs'.symm ?_ (hM k)
    have hoff : ∀ l, l ≠ i → l ≠ j → N.curve i k (Circle.exp θ) ∉ ⋃ c, range (N.curve l c) :=
      fun l hl hl' h => by
        obtain ⟨c, hc⟩ := mem_iUnion.1 h
        exact (N.no_triple_point i j l (Ne.symm hji) (Ne.symm hl') (Ne.symm hl) k k' c).le
          ⟨⟨mem_range_self _, hs' ▸ mem_range_self _⟩, hc⟩
    have hev : ∀ᶠ x in 𝓝 (N.curve i k (Circle.exp θ)), ∀ l, l ≠ i → l ≠ j →
        x ∉ ⋃ c, range (N.curve l c) := by
      simp only [eventually_all]
      exact fun l hl hl' =>
        (isClosed_familySet N.isCurveFamily_curve l).isOpen_compl.mem_nhds (hoff l hl hl')
    filter_upwards [hev] with x hx
    refine ⟨fun h => ?_, fun h => mem_iUnion₂.2 ⟨j, hji, h⟩⟩
    obtain ⟨l, hl, h⟩ := mem_iUnion₂.1 h
    by_cases hlj : l = j
    exacts [hlj ▸ h, absurd h (hx l hl hlj)]

/-- **No triply periodic domain of an admissible triple** has only one sign. -/
theorem eq_zero_of_isTriplyPeriodicDomain {N : MultiDiagram 3} (hN : N.IsAdmissible)
    {z : N.Surface} (hz : range N.w = {z}) {φ : N.Surface → ℤ}
    (hφ : IsTriplyPeriodicDomain (N.curve 0) (N.curve 1) (N.curve 2) z φ)
    (h : ∀ p ∈ offTriple (N.curve 0) (N.curve 1) (N.curve 2), 0 ≤ φ p) :
    ∀ p ∈ offTriple (N.curve 0) (N.curve 1) (N.curve 2), φ p = 0 := by
  have hC : offTriple (N.curve 0) (N.curve 1) (N.curve 2) = (⋃ i, ⋃ c, range (N.curve i c))ᶜ := by
    refine congrArg compl (Set.ext fun x => ?_)
    rw [mem_iUnion, Fin.exists_fin_succ, Fin.exists_fin_two]
    exact or_assoc
  rw [hC] at h ⊢
  by_contra! hne
  obtain ⟨-, p, hp, hlt⟩ := hN φ (isMultiPeriodicDomain_of_isTriplyPeriodicDomain hz hφ) hne
  exact hlt.not_ge (h p hp)

end FurtherProofs.ContactClass

end
