/-
Arcs parallel, one after another, to the side of the cylinder form a braid.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.MovingEnds

/-!
# Product squares give a braid

Rank the strands of an upward tangle.  If each strand is joined, by a square whose arcs run upwards
and avoid the strands of lower rank, to a strand of lower rank or to a rising path on the frontier
of the cylinder, then the tangle is a braid up to isotopy relative to the boundary: shrink the
square until its arc rises beside the lower one and extend this motion to the cylinder.  The
squares may meet one another and the strands of higher rank.

## Main results

* `FloerLinks.GrigsbyNi.exists_isotopy_rising_of_squares`
* `FloerLinks.GrigsbyNi.exists_braid_isotopicRelBoundary_of_squares`
-/

open Set Metric Topology Filter
open scoped ContDiff

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

open Knot IsotopyExtension

/-- A square of upward arcs from an edge, which is either a strand of lower rank or a rising path
on the frontier of the cylinder, to the strand `k`, off the strands of lower rank. -/
structure IsProductSquare {ι : Type*} (a : ι → ℝ → ℂ × ℝ) (rank : ι → ℕ) (k : ι)
    (E : ℝ → ℝ → ℂ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ fun p : ℝ × ℝ => E p.1 p.2
  isUpArc : ∀ s ∈ Ioc (0 : ℝ) 1, IsUpArc (E s)
  disjoint : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ i, rank i < rank k →
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, E s t ≠ a i t'
  one : EqOn (E 1) (a k) (Icc 0 1)
  edge : ((∀ t ∈ Icc (0 : ℝ) 1, E 0 t ∈ frontier cylinder) ∧ IsRising (E 0)) ∨
    ∃ i, rank i < rank k ∧ ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv φ t) ∧ EqOn (E 0) (a i ∘ φ) (Icc 0 1)

/-- The velocity of the arcs of a square depends continuously on both parameters. -/
theorem continuous_deriv_square {F : ℝ → ℝ → ℂ × ℝ} (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) :
    Continuous fun p : ℝ × ℝ => deriv (F p.1) p.2 := by
  have he : ∀ p : ℝ × ℝ, deriv (F p.1) p.2 = fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) p (0, 1) :=
    fun p => ((hF.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)) rfl).deriv
  simp only [he]
  exact (hF.continuous_fderiv (by simp)).clm_apply continuous_const

/-- Near an edge that rises the arcs of a square rise. -/
theorem eventually_isRising {F : ℝ → ℝ → ℂ × ℝ} (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2)
    (h0 : IsRising (F 0)) : ∀ᶠ s in 𝓝 (0 : ℝ), IsRising (F s) :=
  isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
    ((continuous_snd.comp (continuous_deriv_square hF)).tendsto (0, t)).eventually
      (eventually_gt_nhds (h0 t ht))

/-- **Squares make the arcs rise**: an ambient isotopy relative to the cylinder makes every arc of
the system rise. -/
theorem exists_isotopy_rising_of_squares {ι : Type*} [Fintype ι] {a : ι → ℝ → ℂ × ℝ}
    (ha : IsUpSystem a) (rank : ι → ℕ) (hrank : Function.Injective rank)
    (hsq : ∀ k, ∃ E, IsProductSquare a rank k E) :
    ∃ H : ℝ → ℂ × ℝ → ℂ × ℝ, IsAmbientIsotopyRel cylinder H ∧
      ∀ i, IsRising fun t => H 1 (a i t) := by
  suffices ∀ m, ∃ H : ℝ → ℂ × ℝ → ℂ × ℝ, IsAmbientIsotopyRel cylinder H ∧
      ∀ i, rank i < m → IsRising fun t => H 1 (a i t) by
    obtain ⟨H, hH, hr⟩ := this (Finset.univ.sup rank + 1)
    exact ⟨H, hH, fun i => hr i (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))⟩
  intro m
  induction m with
  | zero => exact ⟨fun _ x => x, IsAmbientIsotopyRel.refl _, fun i hi => absurd hi (by omega)⟩
  | succ m ih =>
    obtain ⟨H, hH, hr⟩ := ih
    by_cases hk : ∃ k, rank k = m
    swap
    · exact ⟨H, hH, fun i hi => hr i (lt_of_le_of_ne (Nat.le_of_lt_succ hi) fun e => hk ⟨i, e⟩)⟩
    obtain ⟨k, hk⟩ := hk
    obtain ⟨E, hE⟩ := hsq k
    have hlow : ∀ i, rank i ≤ m → i ≠ k → rank i < rank k := fun i hi hne =>
      lt_of_le_of_ne (hi.trans hk.ge) fun e => hne (hrank e)
    set E' : ℝ → ℝ → ℂ × ℝ := fun s t => H 1 (E s t)
    have hE's : ContDiff ℝ ∞ fun p : ℝ × ℝ => E' p.1 p.2 := (contDiff_stage hH 1).comp hE.contDiff
    have hai : ∀ i, ContDiff ℝ ∞ fun t => H 1 (a i t) := fun i =>
      (contDiff_stage hH 1).comp (ha.arc i).contDiff
    have hE0s : ContDiff ℝ ∞ (E 0) := hE.contDiff.comp (contDiff_const.prodMk contDiff_id)
    have hE'0s : ContDiff ℝ ∞ (E' 0) := hE's.comp (contDiff_const.prodMk contDiff_id)
    have hedge : IsRising (E' 0) := fun t ht => by
      rcases hE.edge with ⟨hfr, hup⟩ | ⟨i, hi, φ, hφ, hmaps, hφ', heq⟩
      · rw [deriv_eq_of_eqOn hE'0s hE0s (fun t ht => (hH.2.2 1).2.1 _ (hfr t ht)) ht]
        exact hup t ht
      · have hd : deriv (fun t => H 1 (a i (φ t))) t =
            deriv φ t • deriv (fun t => H 1 (a i t)) (φ t) :=
          (((hai i).differentiable (by simp) (φ t)).hasDerivAt.scomp t
            (hφ.differentiable (by simp) t).hasDerivAt).deriv
        rw [deriv_eq_of_eqOn hE'0s ((hai i).comp hφ) (fun t ht => congrArg (H 1) (heq ht)) ht]
        show 0 < (deriv (fun t => H 1 (a i (φ t))) t).2
        rw [hd, Prod.smul_snd, smul_eq_mul]
        exact mul_pos (hφ' t ht) (hr i (hi.trans_eq hk) _ (hmaps ht))
    obtain ⟨ε, hεr, hε0, hε1⟩ : ∃ ε : ℝ, IsRising (E' ε) ∧ 0 < ε ∧ ε ≤ 1 :=
      (((eventually_isRising hE's hedge).filter_mono nhdsWithin_le_nhds).and
        ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
          ((eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds))).exists
    set s : ℝ → ℝ := fun u => ε + (1 - ε) * Real.smoothTransition u with hs
    have hss : ContDiff ℝ ∞ s :=
      contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
    have hsI : ∀ u, s u ∈ Ioc (0 : ℝ) 1 := fun u => by
      have h0 := Real.smoothTransition.nonneg u
      have h1 := Real.smoothTransition.le_one u
      constructor <;> simp only [hs] <;> nlinarith
    classical
    set b : ℝ → {i // rank i ≤ m} → ℝ → ℂ × ℝ := fun u i =>
      if i.1 = k then E' (s u) else fun t => H 1 (a i.1 t) with hb
    have hbs : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => b p.1 i p.2 := fun i => by
      by_cases h : i.1 = k <;> simp only [hb, h, if_true, if_false]
      · exact hE's.comp (f := fun p : ℝ × ℝ => (s p.1, p.2))
          ((hss.comp contDiff_fst).prodMk contDiff_snd)
      · exact (hai i.1).comp contDiff_snd
    have hbup : ∀ u, IsUpSystem (b u) := fun u => by
      have hinj : Function.Injective (H 1) := by
        obtain ⟨⟨K, -, hl, -⟩, -⟩ := hH.2.2 1
        exact hl.injective
      refine ⟨fun i => ?_, fun i j t ht t' ht' he => ?_⟩
      · by_cases h : i.1 = k <;> simp only [hb, h, if_true, if_false]
        · exact (hE.isUpArc _ (hsI u)).comp_isotopy hH 1
        · exact (ha.arc i.1).comp_isotopy hH 1
      · by_cases h : i.1 = k <;> by_cases h' : j.1 = k
        · exact Subtype.ext (h.trans h'.symm)
        · simp only [hb, h, h', if_true, if_false] at he
          exact absurd (hinj he) (hE.disjoint _ (hsI u) _ (hlow _ j.2 h') t ht t' ht')
        · simp only [hb, h, h', if_true, if_false] at he
          exact absurd (hinj he).symm (hE.disjoint _ (hsI u) _ (hlow _ i.2 h) t' ht' t ht)
        · simp only [hb, h, h', if_false] at he
          exact Subtype.ext (ha.disjoint _ _ t ht t' ht' (hinj he))
    obtain ⟨G, hG, hGr⟩ := exists_isotopy_rising_of_motion b hbs hbup fun i => by
      by_cases h : i.1 = k <;> simp only [hb, h, if_true, if_false]
      · simpa [hs] using hεr
      · exact hr i.1 ((hlow _ i.2 h).trans_eq hk)
    refine ⟨fun u x => G u (H u x), hH.comp hG, fun i hi t ht => ?_⟩
    have hbi : EqOn (fun t => G 1 (H 1 (a i t)))
        (fun t => G 1 (b 1 ⟨i, Nat.le_of_lt_succ hi⟩ t)) (Icc 0 1) := fun t ht => by
      by_cases h : i = k <;> simp only [hb, h, if_true, if_false]
      · simp [hs, E', hE.one ht]
    have hd : deriv (fun t => G 1 (H 1 (a i t))) t =
        deriv (fun t => G 1 (b 1 ⟨i, Nat.le_of_lt_succ hi⟩ t)) t :=
      deriv_eq_of_eqOn ((contDiff_stage hG 1).comp (hai i))
        ((contDiff_stage hG 1).comp ((hbs ⟨i, Nat.le_of_lt_succ hi⟩).comp
          (contDiff_const.prodMk contDiff_id))) hbi ht
    show 0 < (deriv (fun t => G 1 (H 1 (a i t))) t).2
    rw [hd]
    exact hGr ⟨i, Nat.le_of_lt_succ hi⟩ t ht

/-- **Product squares give a braid**: an upward tangle without closed components whose strands
are joined by product squares, down the rank, to the frontier of the cylinder is isotopic relative
to the boundary to a braid. -/
theorem exists_braid_isotopicRelBoundary_of_squares {n : ℕ} (T : BalancedTangle n 0)
    (hT : T.IsUpwardOriented) (rank : Fin n → ℕ) (hrank : Function.Injective rank)
    (hsq : ∀ k, ∃ E, IsProductSquare T.arc rank k E) :
    ∃ B : BalancedTangle n 0, B.IsBraid ∧ T.IsotopicRelBoundary B := by
  obtain ⟨H, hH, hr⟩ := exists_isotopy_rising_of_squares (isUpSystem_arc T hT) rank hrank hsq
  exact exists_braid_isotopicRelBoundary_of_rising T hT hH hr

end GrigsbyNi

end FloerLinks
