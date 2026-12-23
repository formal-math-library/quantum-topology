/-
Nearby twisted curves with the same pattern of critical values have moved values.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.StratumTransfer
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.BoundaryFibres
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.Discs
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.LevelPieces
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.PuncturedLift
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.Transfer

/-!
# The transfer in a stratum

Let simple twisted curves have tautological maps converging to that of a simple twisted curve, and
let late ones have near each branch value of the limit at most one point with a fibre that is not
full, and none elsewhere.  Then for parameters tending to zero, of which only the constant
coefficients and the heights do not vanish, their sources are homeomorphic to the source of the
limit, the projections to the strip become the deformed projections, the punctures and the boundary
correspond, and the values on the surface converge.  The limit need not be embedded: its sheets are
told apart by their values off finitely many points.

## Main results

* `BorderedFloer.Isotopy.IsApproximation.exists_movedValues`: the moved values.
* `BorderedFloer.Isotopy.IsApproximation.exists_stratumTransfer`: **the transfer**.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric StripCover DiscBranchedCover EuclideanHalfSpace

noncomputable section

namespace BorderedFloer.Isotopy.IsApproximation

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedSequence Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}

/-- **The moved values.** Late curves have full fibres but over one point near each branch value,
which tends to it. -/
theorem exists_movedValues {ι κ : Type*} [Fintype ι]
    (hA : IsApproximation H J Jn x y ρs Pm Pp E u v w Pmn Ppn En un vn)
    (D : DeformationData v ι κ)
    (hnone : ∀ σ > 0, ∀ᶠ n in atTop, ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 →
      (∀ i, σ ≤ ‖c - D.value i‖) →
        {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = c}.ncard = H.genus)
    (hone : ∀ i, ∃ σ > 0, ∀ᶠ n in atTop, {c : ℂ | c.re ∈ Icc (0 : ℝ) 1 ∧
      ‖c - D.value i‖ < σ ∧ {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = c}.ncard ≠ H.genus}.Subsingleton) :
    ∃ γ : ℕ → ℂ → ℂ, (∀ i, Tendsto (fun n => γ n (D.value i)) atTop (𝓝 (D.value i))) ∧
      (∀ i n, (γ n (D.value i)).re ∈ Icc (0 : ℝ) 1) ∧
      ∀ᶠ n in atTop, ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → (∀ i, c ≠ γ n (D.value i)) →
        {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = c}.ncard = H.genus := by
  classical
  have := hA.toApproximationOn.borderedRiemannSurface
  have hre : ∀ i, (D.value i).re ∈ Icc (0 : ℝ) 1 := fun i => by
    have h0t : (0 : ℂ) ∈ (D.disc i).target :=
      D.closedBall_subset i (mem_closedBall_self (D.cut i).rOut_pos.le)
    have hp := (D.disc i).map_target h0t
    have h := hA.toApproximationOn.isStripMap.re_mem_Ioo (D.inside i _ hp)
    rw [D.eq_pow i _ hp, (D.disc i).right_inv h0t, zero_pow (D.order_pos i).ne', add_zero] at h
    exact Ioo_subset_Icc_self h
  choose σi hσi hsub using hone
  obtain ⟨σ, hσ, hσle⟩ : ∃ σ > 0, ∀ i, σ ≤ σi i ∧
      ∀ i', D.value i ≠ D.value i' → 2 * σ ≤ ‖D.value i - D.value i'‖ := by
    have hev : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ i, σ ≤ σi i ∧
        ∀ i', D.value i ≠ D.value i' → 2 * σ ≤ ‖D.value i - D.value i'‖ := by
      refine eventually_all.2 fun i => ((ge_mem_nhds (hσi i)).filter_mono nhdsWithin_le_nhds).and
        (eventually_all.2 fun i' => ?_)
      by_cases h : D.value i = D.value i'
      · exact .of_forall fun σ h' => absurd h h'
      · exact ((ge_mem_nhds (half_pos (norm_pos_iff.2 (sub_ne_zero.2 h)))).filter_mono
          nhdsWithin_le_nhds : ∀ᶠ σ in 𝓝[>] (0 : ℝ), σ ≤ ‖D.value i - D.value i'‖ / 2).mono
            fun σ hσ _ => by linarith
    obtain ⟨σ, hσ, h⟩ := (eventually_mem_nhdsWithin.and hev).exists
    exact ⟨σ, hσ, h⟩
  let bad : ℕ → ℂ → ℂ → Prop := fun n c₀ c => c.re ∈ Icc (0 : ℝ) 1 ∧ ‖c - c₀‖ < σ ∧
    {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = c}.ncard ≠ H.genus
  let γ : ℕ → ℂ → ℂ := fun n c₀ => if h : ∃ c, bad n c₀ c then h.choose else c₀
  refine ⟨γ, fun i => Metric.tendsto_nhds.2 fun ε hε => ?_, fun i n => ?_, ?_⟩
  · filter_upwards [hnone (min ε σ) (lt_min hε hσ)] with n hn
    by_cases h : ∃ c, bad n (D.value i) c
    · rw [show γ n (D.value i) = h.choose from dif_pos h, dist_eq_norm]
      obtain ⟨h1, h2, h3⟩ := h.choose_spec
      obtain ⟨i', hi'⟩ := not_forall.1 fun hall => h3 (hn _ h1 hall)
      rw [not_le] at hi'
      have heq : D.value i = D.value i' := by
        by_contra hne
        have := (hσle i).2 i' hne
        have := norm_sub_le_norm_sub_add_norm_sub (D.value i) h.choose (D.value i')
        rw [norm_sub_rev (D.value i) h.choose] at this
        linarith [min_le_right ε σ]
      exact (congrArg (fun y => ‖h.choose - y‖) heq).trans_lt (hi'.trans_le (min_le_left _ _))
    · rw [show γ n (D.value i) = D.value i from dif_neg h]
      simpa using hε
  · by_cases h : ∃ c, bad n (D.value i) c
    · rw [show γ n (D.value i) = h.choose from dif_pos h]
      exact h.choose_spec.1
    · rw [show γ n (D.value i) = D.value i from dif_neg h]
      exact hre i
  · filter_upwards [hnone σ hσ, eventually_all.2 hsub] with n hn hs c hc hne
    by_contra hfull
    obtain ⟨i, hi⟩ := not_forall.1 fun hall => hfull (hn c hc hall)
    rw [not_le] at hi
    have h : ∃ c, bad n (D.value i) c := ⟨c, hc, hi, hfull⟩
    refine hne i ?_
    rw [show γ n (D.value i) = h.choose from dif_pos h]
    exact hs i ⟨hc, hi.trans_le (hσle i).1, hfull⟩
      ⟨h.choose_spec.1, h.choose_spec.2.1.trans_le (hσle i).1, h.choose_spec.2.2⟩

/-- The deformed projection avoids, late, a moving value on a compact set whose points the
projection does not take to its limit. -/
theorem eventually_completion_deform_ne {ι κ : Type*} [Fintype ι] [Fintype κ]
    {D : DeformationData v ι κ} {b : ℕ → D.Parameter}
    (hA : IsApproximation H J Jn x y ρs Pm Pp E u v w Pmn Ppn En un vn)
    (hb : Tendsto b atTop (𝓝 0)) {L : Set X} (hL : IsCompact L)
    (hint : ∀ r ∈ L, r ∉ (𝓡∂ 2).boundary X) {c : ℂ} (hc : c.re ∈ Icc (0 : ℝ) 1)
    (hne : ∀ r ∈ L, v r ≠ c) {γ : ℕ → ℂ} (hγ : Tendsto γ atTop (𝓝 c)) :
    ∀ᶠ n in atTop, ∀ r ∈ L, completion (D.deform (b n)) Pm Pp r ≠ toDisc (γ n) := by
  have := hA.toApproximationOn.borderedRiemannSurface
  have hv := hA.toApproximationOn.isStripMap
  refine hL.induction_on
    (p := fun s => ∀ᶠ n in atTop, ∀ r ∈ s, completion (D.deform (b n)) Pm Pp r ≠ toDisc (γ n))
    (.of_forall fun n r hr => hr.elim) (fun s t hst h => h.mono fun n hn r hr => hn r (hst hr))
    (fun s t h h' => (h.and h').mono fun n hn r hr => hr.elim (hn.1 r) (hn.2 r)) fun r hr => ?_
  have hP : r ∉ Pm ∪ Pp := fun h => hint r hr (hv.subset_boundary h)
  have hlim : completion v Pm Pp r ≠ toDisc c := by
    rw [IsStripMap.completion_of_notMem hP]
    exact fun h => hne r hr (toDisc_inj (hv.strip r hP) hc h)
  have htd : Tendsto (fun a : ℕ × X => toDisc (γ a.1)) (atTop ×ˢ 𝓝 r) (𝓝 (toDisc c)) := by
    have h1 : ContinuousAt toDisc c :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (exp_add_I_ne_zero hc)
    exact h1.tendsto.comp (hγ.comp tendsto_fst)
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1
    (((hA.toApproximationOn.tendsto_completion D hb r).1.prodMk_nhds htd).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
        (show (completion v Pm Pp r, toDisc c) ∈ {a : ℂ × ℂ | a.1 ≠ a.2} from hlim)))
  exact ⟨{a | pb a}, mem_nhdsWithin_of_mem_nhds hpb, hpa.mono fun n hn a ha => hab hn ha⟩

variable {ι : Type*} [Fintype ι] {D : DeformationData v ι (Fin ρs.length)}

/-- **The transfer.** Late curves with one moved value near each branch value and no other are, for
parameters with constant coefficients tending to zero, maps of the deformed source. -/
theorem exists_stratumTransfer (hA : IsApproximation H J Jn x y ρs Pm Pp E u v w Pmn Ppn En un vn)
    {V : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hne : ∀ ρ ∈ ρs, ρ.Nonempty) (hord : ∀ i, 2 ≤ D.order i)
    {t : Fin ρs.length → ℝ} (ht : StrictMono t)
    (hcentre : ∀ l, D.centre l = 1 + t l * Complex.I)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (D.centre l) (D.bump l).rOut)
      (closedBall (D.centre l') (D.bump l').rOut))
    (hEt : ∀ q ∈ E, ∃ l, v q = D.centre l)
    (hnone : ∀ σ > 0, ∀ᶠ n in atTop, ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 →
      (∀ i, σ ≤ ‖c - D.value i‖) →
        {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = c}.ncard = H.genus)
    (hone : ∀ i, ∃ σ > 0, ∀ᶠ n in atTop, {c : ℂ | c.re ∈ Icc (0 : ℝ) 1 ∧
      ‖c - D.value i‖ < σ ∧ {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = c}.ncard ≠ H.genus}.Subsingleton) :
    ∃ (b : ℕ → D.Parameter) (Φ : ∀ n, X → Xn n), Tendsto b atTop (𝓝 0) ∧
      (∀ n i (j : Fin (D.order i - 1)), (j : ℕ) ≠ 0 → (b n).1 i j = 0) ∧
      (∀ n i i' (j : Fin (D.order i - 1)) (j' : Fin (D.order i' - 1)), D.value i = D.value i' →
        (j : ℕ) = 0 → (j' : ℕ) = 0 → (b n).1 i j = (b n).1 i' j') ∧
      (∀ᶠ n in atTop, IsHomeomorph (Φ n) ∧ Φ n '' Pm = Pmn n ∧ Φ n '' Pp = Ppn n ∧
        Φ n '' E = En n ∧
        (∀ r, Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X) ∧
        ∀ r ∉ Pm ∪ Pp, vn n (Φ n r) = D.deform (b n) r) ∧
      ∀ r, Tendsto (fun a : ℕ × X => un a.1 (Φ a.1 a.2)) (atTop ×ˢ 𝓝 r) (𝓝 (u r)) := by
  classical
  have := hA.toApproximationOn.borderedRiemannSurface
  have := hA.toApproximationOn.compactSpace
  have hv := hA.toApproximationOn.isStripMap
  have hsc := hA.curve
  set f := completion v Pm Pp
  obtain ⟨γ, hγlim, hγre, hγfull⟩ := hA.exists_movedValues D hnone hone
  -- the parameters of the values
  set bb : ℕ → ∀ i, Fin (D.order i - 1) → ℂ :=
    fun n i j => if (j : ℕ) = 0 then γ n (D.value i) - D.value i else 0
  have hbb : Tendsto bb atTop (𝓝 0) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
    by_cases hj : (j : ℕ) = 0
    · simpa [bb, hj] using (hγlim i).sub_const (D.value i)
    · simp [bb, hj]
  -- the exceptional points inside
  set centre : ι → X := fun i => (D.disc i).symm 0
  have h0t : ∀ i, (0 : ℂ) ∈ (D.disc i).target := fun i =>
    D.closedBall_subset i (mem_closedBall_self (D.cut i).rOut_pos.le)
  set T : Set X := range centre ∪ {q | q ∉ (𝓡∂ 2).boundary X ∧ ∃ r, r ≠ q ∧ f r = f q ∧ u r = u q}
  obtain ⟨hf, hnc, -, hcirc⟩ := hsc.exists_fibre_count
  have hinner : ∀ {q r : X}, q ∉ (𝓡∂ 2).boundary X → f r = f q →
      r ∉ (𝓡∂ 2).boundary X ∧ v r = v q := fun {q r} hq h => by
    have hr : r ∉ (𝓡∂ 2).boundary X := fun hr => hq (hf.mem_boundary_of_norm_eq_one hnc
      ((congrArg norm h).symm.trans (hf.norm_boundary r hr)))
    refine ⟨hr, ?_⟩
    have hqP : q ∉ Pm ∪ Pp := fun h => hq (hv.subset_boundary h)
    have hrP : r ∉ Pm ∪ Pp := fun h => hr (hv.subset_boundary h)
    simp only [f, IsStripMap.completion_of_notMem hqP, IsStripMap.completion_of_notMem hrP] at h
    exact toDisc_inj (hv.strip r hrP) (hv.strip q hqP) h
  have hTint : ∀ q ∈ T, q ∉ (𝓡∂ 2).boundary X := by
    rintro q (⟨i, rfl⟩ | h)
    · exact D.inside i _ ((D.disc i).map_target (h0t i))
    · exact h.1
  have hTfin : T.Finite := by
    refine (finite_range centre).union ((hsc.simple.image Prod.fst).subset ?_)
    rintro q ⟨hq, r, hrq, hf', hu⟩
    obtain ⟨hr, hvr⟩ := hinner hq hf'
    exact ⟨(q, r), ⟨hrq.symm, fun h => hq (hsc.punctures.2.1 h),
      fun h => hr (hsc.punctures.2.1 h), hu.symm, hvr.symm⟩, rfl⟩
  have hsepT : ∀ q ∉ E ∪ T, ∀ r, f r = f q → u r = u q → r = q := by
    intro q hq r hfr hur
    by_cases hqb : q ∈ (𝓡∂ 2).boundary X
    · by_cases hm : q ∈ Pm
      · simp only [f, IsStripMap.completion_of_mem_bot hm] at hfr
        exact hsc.asymptotic.1.1 (hv.completion_eq_one_iff.1 hfr) hm hur
      by_cases hp : q ∈ Pp
      · simp only [f, hv.completion_of_mem_top hp] at hfr
        exact hsc.asymptotic.2.1 (hv.completion_eq_neg_one_iff.1 hfr) hp hur
      have hqP : q ∉ Pm ∪ Pp := fun h => h.elim hm hp
      simp only [f, IsStripMap.completion_of_notMem hqP] at hfr
      obtain ⟨hrP, hvr⟩ := (hv.completion_fibre (hv.strip q hqP)).subset hfr
      refine (hsc.eq_of_edge hqP hrP ?_ hvr.symm hur.symm fun h =>
        hq (.inl ((hsc.eq_puncture_iff q).1 h))).symm
      exact hv.boundary q hqb hqP
    · by_contra hne'
      exact hq (.inr (.inr ⟨hqb, r, hne', hfr, hur⟩))
  -- the margin at the levels
  have hTfin' := hTfin.to_subtype
  obtain ⟨ρ, hρ, hρT⟩ : ∃ ρ > 0, ∀ q : T, ∀ l, ρ ≤ dist (v q) (D.centre l) := by
    have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ q : T, ∀ l, ρ ≤ dist (v q) (D.centre l) := by
      refine eventually_all.2 fun q => eventually_all.2 fun l =>
        (ge_mem_nhds (dist_pos.2 fun h => ?_)).filter_mono nhdsWithin_le_nhds
      have h1 := (hv.re_mem_Ioo (hTint q q.2)).2
      rw [h, hcentre] at h1
      simp at h1
    obtain ⟨ρ, hρ, h⟩ := (eventually_mem_nhdsWithin.and hev).exists
    exact ⟨ρ, hρ, h⟩
  have hline : ∀ l, ∀ q ∉ Pm ∪ Pp ∪ E, dist (v q) (D.centre l) < ρ → ∀ r,
      f r = f q → u r = u q → r = q := fun l q hq hd =>
    hsepT q fun h => h.elim (fun h => hq (.inr h)) fun h => (hρT ⟨q, h⟩ l).not_gt hd
  obtain ⟨δ, K', Ψ', hδ, hK'c, hK'E, hK', hΨ', hEn⟩ :=
    hA.exists_levelPieces hV hJ hne ht hcentre hsep hEt hρ hline hnone hbb
  set b : ℕ → D.Parameter := fun n => (bb n, δ n)
  have hb : Tendsto b atTop (𝓝 0) := hbb.prodMk_nhds hδ
  set G : ℕ → X → ℂ := fun n => completion (D.deform (b n)) Pm Pp
  -- full fibres off the moved values
  have hfullD : ∀ᶠ n in atTop, ∀ p ∉ (𝓡∂ 2).boundary X,
      (∀ i, G n p ≠ toDisc (γ n (D.value i))) →
        (completion (vn n) (Pmn n) (Ppn n) ⁻¹' {G n p}).ncard = H.genus := by
    filter_upwards [hγfull, hb.eventually (D.eventually_re_deform_mem hv)] with n hn hre p hp hne'
    have hP : p ∉ Pm ∪ Pp := fun h => hp (hv.subset_boundary h)
    simp only [G, IsStripMap.completion_of_notMem hP] at hne' ⊢
    rw [(hA.curves n).isStripMap.completion_fibre (hre p hP)]
    exact hn _ (hre p hP) fun i h => hne' i (congrArg toDisc h)
  -- the coordinates at the exceptional points
  have hdata : ∀ q ∈ T, ∀ N ∈ 𝓝 q, ∃ (Φ : OpenPartialHomeomorph X ℂ) (R : ℝ) (a : ℕ → ℂ)
      (Ω : Finset ℂ), Φ.symm 0 = q ∧ 0 < R ∧ closedBall (0 : ℂ) R ⊆ Φ.target ∧
        Φ.source ⊆ N ∧ (∀ p ∈ Φ.source, p ∉ (𝓡∂ 2).boundary X) ∧ Tendsto a atTop (𝓝 0) ∧
        (∀ ξ ∈ Ω, ξ ≠ 1 ∧ ‖ξ‖ = 1) ∧
        (∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) R, z ≠ a n →
          (completion (vn n) (Pmn n) (Ppn n) ⁻¹' {G n (Φ.symm z)}).ncard = H.genus) ∧
        (∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) R, ∀ ξ ∈ Ω,
          a n + ξ * (z - a n) ∈ closedBall (0 : ℂ) R →
            G n (Φ.symm (a n + ξ * (z - a n))) = G n (Φ.symm z)) ∧
        ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) R, ∀ z' ∈ closedBall (0 : ℂ) R,
          G n (Φ.symm z) = G n (Φ.symm z') → z' = z ∨ ∃ ξ ∈ Ω, z' - a n = ξ * (z - a n) := by
    intro q hq N hN
    by_cases hcq : ∃ i, centre i = q
    · -- a centre
      obtain ⟨i, rfl⟩ := hcq
      set m := D.order i
      have hm : 0 < m := D.order_pos i
      set c₀ := D.value i
      set Φ := (D.disc i).restrOpen (interior N) isOpen_interior
      have hΦs : Φ.source ⊆ (D.disc i).source ∩ interior N := by simp [Φ]
      have h0 : (0 : ℂ) ∈ Φ.target := by
        have h1 : centre i ∈ Φ.source := by
          simp only [Φ, OpenPartialHomeomorph.restrOpen_source]
          exact ⟨(D.disc i).map_target (h0t i), mem_interior_iff_mem_nhds.2 hN⟩
        have h2 := Φ.map_source h1
        rwa [show Φ (centre i) = 0 from (D.disc i).right_inv (h0t i)] at h2
      obtain ⟨ε, hε, hεt⟩ := nhds_basis_closedBall.mem_iff.1 (Φ.open_target.mem_nhds h0)
      obtain ⟨σ₀, hσ₀, hgap⟩ : ∃ σ₀ > 0, ∀ i', D.value i' ≠ c₀ → σ₀ ≤ ‖D.value i' - c₀‖ := by
        have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i', D.value i' ≠ c₀ → s ≤ ‖D.value i' - c₀‖ := by
          refine eventually_all.2 fun i' => ?_
          by_cases h : D.value i' = c₀
          · exact .of_forall fun s h' => absurd h h'
          · exact ((ge_mem_nhds (norm_pos_iff.2 (sub_ne_zero.2 h))).filter_mono
              nhdsWithin_le_nhds).mono fun s hs _ => hs
        obtain ⟨s, hs, h⟩ := (eventually_mem_nhdsWithin.and hev).exists
        exact ⟨s, hs, h⟩
      obtain ⟨R, hR, hRε, hRin, hR1, hRσ⟩ : ∃ R > 0, R ≤ ε ∧ R ≤ (D.cut i).rIn ∧ R ≤ 1 ∧
          R < σ₀ :=
        ⟨min (min ε (D.cut i).rIn) (min 1 (σ₀ / 2)), lt_min (lt_min hε (D.cut i).rIn_pos)
          (lt_min one_pos (half_pos hσ₀)), (min_le_left _ _).trans (min_le_left _ _),
          (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
          ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hσ₀)⟩
      have hball : closedBall (0 : ℂ) R ⊆ Φ.target :=
        (closedBall_subset_closedBall hRε).trans hεt
      have hsrc : ∀ z ∈ closedBall (0 : ℂ) R, Φ.symm z ∈ (D.disc i).source ∧
          D.disc i (Φ.symm z) = z := fun z hz =>
        ⟨(hΦs (Φ.map_target (hball hz))).1, Φ.right_inv (hball hz)⟩
      have hform : ∀ n, ∀ z ∈ closedBall (0 : ℂ) R,
          D.deform (b n) (Φ.symm z) = γ n c₀ + z ^ m ∧
            G n (Φ.symm z) = toDisc (γ n c₀ + z ^ m) := fun n z hz => by
        obtain ⟨hs, hd⟩ := hsrc z hz
        have hP : Φ.symm z ∉ Pm ∪ Pp := fun h => D.inside i _ hs (hv.subset_boundary h)
        have h1 : D.deform (b n) (Φ.symm z) = γ n c₀ + z ^ m := by
          rw [D.deform_of_mem _ hs, hd, unfolding_of_le_rIn _ _
            ((mem_closedBall_zero_iff.1 hz).trans hRin), Finset.sum_eq_single
              (⟨0, Nat.sub_pos_of_lt (hord i)⟩ : Fin (D.order i - 1))]
          · simp only [b, bb, if_pos, c₀, m]
            ring
          · intro j _ hj
            simp [b, bb, show (j : ℕ) ≠ 0 from fun h => hj (Fin.ext h)]
          · intro h
            exact absurd (Finset.mem_univ _) h
        exact ⟨h1, (IsStripMap.completion_of_notMem hP).trans (congrArg toDisc h1)⟩
      refine ⟨Φ, R, fun _ => 0, (Polynomial.nthRootsFinset m (1 : ℂ)).erase 1, rfl, hR, hball,
        fun p hp => interior_subset (hΦs hp).2, fun p hp => D.inside i p (hΦs hp).1,
        tendsto_const_nhds, fun ξ hξ => ?_, ?_, ?_, ?_⟩
      · obtain ⟨hne', hmem⟩ := Finset.mem_erase.1 hξ
        exact ⟨hne', Complex.norm_eq_one_of_pow_eq_one
          ((Polynomial.mem_nthRootsFinset hm _).1 hmem) hm.ne'⟩
      · -- the other moved values are away
        have hclose : ∀ᶠ n in atTop, ∀ i', ‖γ n (D.value i') - D.value i'‖ < (σ₀ - R) / 2 :=
          eventually_all.2 fun i' => ((tendsto_iff_norm_sub_tendsto_zero.1 (hγlim i')).eventually
            (gt_mem_nhds (half_pos (sub_pos.2 hRσ))))
        filter_upwards [hfullD, hclose, hb.eventually (D.eventually_re_deform_mem hv)]
          with n hn hc hre z hz hz0
        obtain ⟨hs, -⟩ := hsrc z hz
        refine hn _ (D.inside i _ hs) fun i' h => ?_
        rw [(hform n z hz).2] at h
        have hP : Φ.symm z ∉ Pm ∪ Pp := fun h => D.inside i _ hs (hv.subset_boundary h)
        have hre' := hre _ hP
        rw [(hform n z hz).1] at hre'
        have h1 := toDisc_inj hre' (hγre i' n) h
        by_cases hv' : D.value i' = c₀
        · rw [hv', add_eq_left, pow_eq_zero_iff hm.ne'] at h1
          exact hz0 h1
        · have hzm : ‖z ^ m‖ ≤ R := by
            rw [norm_pow]
            exact (pow_le_of_le_one (norm_nonneg _)
              ((mem_closedBall_zero_iff.1 hz).trans hR1) hm.ne').trans
                (mem_closedBall_zero_iff.1 hz)
          have h2 := hgap i' hv'
          have h3 : D.value i' - c₀ =
              (γ n c₀ - c₀) - (γ n (D.value i') - D.value i') + z ^ m := by
            linear_combination -h1
          rw [h3] at h2
          have h4 := (norm_add_le _ _).trans (add_le_add (norm_sub_le (γ n c₀ - c₀)
            (γ n (D.value i') - D.value i')) hzm)
          linarith [hc i, hc i']
      · refine .of_forall fun n z hz ξ hξ hmem => ?_
        simp only [sub_zero, zero_add] at hmem ⊢
        rw [(hform n _ hmem).2, (hform n z hz).2, mul_pow,
          (Polynomial.mem_nthRootsFinset hm _).1 (Finset.mem_erase.1 hξ).2, one_mul]
      · filter_upwards [hb.eventually (D.eventually_re_deform_mem hv)] with n hre z hz z' hz' h
        have hre' : ∀ y ∈ closedBall (0 : ℂ) R, (γ n c₀ + y ^ m).re ∈ Icc (0 : ℝ) 1 :=
          fun y hy => by
          rw [← (hform n y hy).1]
          exact hre _ fun h => D.inside i _ (hsrc y hy).1 (hv.subset_boundary h)
        rw [(hform n z hz).2, (hform n z' hz').2] at h
        have hp := add_left_cancel (toDisc_inj (hre' z hz) (hre' z' hz') h)
        rcases eq_or_ne z 0 with rfl | hz0
        · rw [zero_pow hm.ne'] at hp
          exact .inl ((pow_eq_zero_iff hm.ne').1 hp.symm)
        by_cases hzz : z' = z
        · exact .inl hzz
        refine .inr ⟨z' / z, Finset.mem_erase.2 ⟨?_, (Polynomial.mem_nthRootsFinset hm _).2 ?_⟩, ?_⟩
        · exact fun h' => hzz ((div_eq_one_iff_eq hz0).1 h')
        · rw [div_pow, ← hp, div_self (pow_ne_zero _ hz0)]
        · simp [div_mul_cancel₀ _ hz0]
    · -- another point
      have hqi := hTint q hq
      have hnc' : ∀ i, q ∈ (D.disc i).source → D.disc i q ≠ 0 := fun i hi h0 => hcq ⟨i, by
        show (D.disc i).symm 0 = q
        rw [← h0, (D.disc i).left_inv hi]⟩
      obtain ⟨U, hU, hUinj⟩ := D.exists_injOn_completion_deform hv
        (D.isSimplePoint_of_ne_centre hv hqi hnc') hnc'
      obtain ⟨m, Φ, hm, hqs, hΦq, hΦN, hΦv, -, -⟩ :=
        hv.exists_disc hqi (inter_mem hN hU)
      have hΦ0 : Φ.symm 0 = q := hΦq ▸ Φ.left_inv hqs
      obtain ⟨ε, hε, hεt⟩ := nhds_basis_closedBall.mem_iff.1
        (Φ.open_target.mem_nhds (hΦq ▸ Φ.map_source hqs))
      obtain ⟨σ₀, hσ₀, hgap⟩ : ∃ σ₀ > 0, ∀ i', D.value i' ≠ v q → σ₀ ≤ ‖D.value i' - v q‖ := by
        have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i', D.value i' ≠ v q → s ≤ ‖D.value i' - v q‖ := by
          refine eventually_all.2 fun i' => ?_
          by_cases h : D.value i' = v q
          · exact .of_forall fun s h' => absurd h h'
          · exact ((ge_mem_nhds (norm_pos_iff.2 (sub_ne_zero.2 h))).filter_mono
              nhdsWithin_le_nhds).mono fun s hs _ => hs
        obtain ⟨s, hs, h⟩ := (eventually_mem_nhdsWithin.and hev).exists
        exact ⟨s, hs, h⟩
      obtain ⟨R, hR, hRε, hR1, hRσ⟩ : ∃ R > 0, R ≤ ε ∧ R ≤ 1 ∧ R < σ₀ :=
        ⟨min ε (min 1 (σ₀ / 2)), lt_min hε (lt_min one_pos (half_pos hσ₀)), min_le_left _ _,
          (min_le_right _ _).trans (min_le_left _ _),
          ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hσ₀)⟩
      have hball : closedBall (0 : ℂ) R ⊆ Φ.target :=
        (closedBall_subset_closedBall hRε).trans hεt
      have hval : ∀ z ∈ closedBall (0 : ℂ) R, Φ.symm z ∉ (𝓡∂ 2).boundary X ∧
          v (Φ.symm z) = v q + z ^ m := fun z hz => by
        obtain ⟨h1, h2⟩ := hΦv _ (Φ.map_target (hball hz))
        exact ⟨h1, by rw [h2, Φ.right_inv (hball hz)]⟩
      have hothers : ∀ᶠ n in atTop, ∀ i, D.value i ≠ v q → ∀ z ∈ closedBall (0 : ℂ) R,
          G n (Φ.symm z) ≠ toDisc (γ n (D.value i)) := eventually_all.2 fun i => by
        by_cases hi : D.value i = v q
        · exact .of_forall fun n h => absurd hi h
        refine (hA.eventually_completion_deform_ne hb ((isCompact_closedBall (0 : ℂ) R
          ).image_of_continuousOn (Φ.continuousOn_symm.mono hball))
          (by rintro _ ⟨z, hz, rfl⟩; exact (hval z hz).1) (isClosed_Icc.mem_of_tendsto
            ((Complex.continuous_re.tendsto _).comp (hγlim i)) (.of_forall (hγre i)))
          ?_ (hγlim i)).mono fun n hn _ z hz => hn _ (mem_image_of_mem _ hz)
        · rintro _ ⟨z, hz, rfl⟩ h
          rw [(hval z hz).2] at h
          have h1 := hgap i hi
          rw [← h, add_sub_cancel_left, norm_pow] at h1
          have h2 := (pow_le_of_le_one (norm_nonneg _)
            ((mem_closedBall_zero_iff.1 hz).trans hR1) hm.ne').trans (mem_closedBall_zero_iff.1 hz)
          linarith
      set hit : ℕ → Prop := fun n =>
        ∃ z ∈ closedBall (0 : ℂ) R, ∃ i, G n (Φ.symm z) = toDisc (γ n (D.value i))
      set a : ℕ → ℂ := fun n => if h : hit n then h.choose else 0
      have hinjG : ∀ᶠ n in atTop, InjOn (fun z => G n (Φ.symm z)) (closedBall 0 R) :=
        (hb.eventually hUinj).mono fun n hn => hn.comp (Φ.symm.injOn.mono hball)
          fun z hz => (hΦN (Φ.map_target (hball hz))).2
      refine ⟨Φ, R, a, ∅, hΦ0, hR, hball, fun p hp => (hΦN hp).1, fun p hp => (hΦv p hp).1,
        Metric.tendsto_nhds.2 fun e he => ?_, by simp, ?_, by simp, ?_⟩
      · have hann : ∀ᶠ n in atTop, ∀ i, ∀ z ∈ closedBall (0 : ℂ) R, e ≤ ‖z‖ →
            G n (Φ.symm z) ≠ toDisc (γ n (D.value i)) := eventually_all.2 fun i => by
          by_cases hi : D.value i = v q
          · refine (hA.eventually_completion_deform_ne hb (L := Φ.symm '' (closedBall 0 R ∩
              {z | e ≤ ‖z‖})) (((isCompact_closedBall (0 : ℂ) R).inter_right (isClosed_le
                continuous_const continuous_norm)).image_of_continuousOn
                (Φ.continuousOn_symm.mono (inter_subset_left.trans hball)))
              (by rintro _ ⟨z, hz, rfl⟩; exact (hval z hz.1).1) (hi ▸ hv.strip q fun h =>
                hqi (hv.subset_boundary h)) ?_ (hγlim i)).mono fun n hn z hz hez =>
                  hn _ (mem_image_of_mem _ ⟨hz, hez⟩)
            rintro _ ⟨z, ⟨hz, hez⟩, rfl⟩ h
            rw [(hval z hz).2, hi, add_eq_left, pow_eq_zero_iff hm.ne'] at h
            rw [h, mem_ofPred_eq, norm_zero] at hez
            exact hez.not_gt he
          · exact hothers.mono fun n hn z hz _ => hn i hi z hz
        filter_upwards [hann] with n hn
        by_cases h : hit n
        · rw [show a n = h.choose from dif_pos h, dist_zero_right]
          by_contra hle
          obtain ⟨i, hi⟩ := h.choose_spec.2
          exact hn i _ h.choose_spec.1 (not_lt.1 hle) hi
        · rw [show a n = 0 from dif_neg h]
          simpa using he
      · filter_upwards [hfullD, hothers, hinjG] with n hn ho hi z hz hza
        refine hn _ (hval z hz).1 fun i h => hza ?_
        have hex : hit n := ⟨z, hz, i, h⟩
        rw [show a n = hex.choose from dif_pos hex]
        obtain ⟨i', hi'⟩ := hex.choose_spec.2
        have e1 : D.value i = v q := by_contra fun hne' => ho i hne' z hz h
        have e2 : D.value i' = v q := by_contra fun hne' => ho i' hne' _ hex.choose_spec.1 hi'
        refine hi hz hex.choose_spec.1 ?_
        show G n (Φ.symm z) = G n (Φ.symm hex.choose)
        rw [h, hi', e1, e2]
      · exact hinjG.mono fun n hn z hz z' hz' h => .inl (hn hz' hz h.symm)
  -- the neighbourhoods
  obtain ⟨O, hO, hOd⟩ := hTfin.t2_separation
  have hN : ∀ q : T, O q ∩ (K'ᶜ ∩ (T \ {(q : X)})ᶜ) ∈ 𝓝 (q : X) := fun q => by
    refine inter_mem ((hO q).2.mem_nhds (hO q).1) (inter_mem
      (hK'c.isClosed.isOpen_compl.mem_nhds fun h => ?_)
      ((hTfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
    obtain ⟨-, -, l, hd⟩ := hK' _ h
    exact (hρT q l).not_gt hd
  choose Φ R a Ω h0 hR hball hsrc hint ha hΩ hfull hsymm hfib using
    fun q : T => hdata q q.2 _ (hN q)
  have hoff : ∀ q : T, ∀ z ∈ closedBall (0 : ℂ) (R q), z ≠ 0 → (Φ q).symm z ∉ E ∪ T := by
    intro q z hz hz0 h
    have hs := (Φ q).map_target (hball q hz)
    rcases h with h | h
    · exact hint q _ hs (hsc.punctures.2.1 (.inr h))
    · by_cases hzq : (Φ q).symm z = q
      · exact hz0 ((Φ q).symm.injOn (hball q hz) (hball q (mem_closedBall_self (hR q).le))
          (hzq.trans (h0 q).symm))
      · exact (hsrc q hs).2.2 ⟨h, hzq⟩
  have hsimple : ∀ p ∉ E ∪ T, p ∉ (𝓡∂ 2).boundary X → IsSimplePoint f p := fun p hp hpb =>
    D.isSimplePoint_of_ne_centre hv hpb fun i hi h0' => hp (.inr (.inl ⟨i, by
      show (D.disc i).symm 0 = p
      rw [← h0', (D.disc i).left_inv hi]⟩))
  choose r hr hrR F hF using fun q : T => hA.exists_puncturedLift hb (hR q)
    ((Φ q).continuousOn_symm.mono (hball q)) ((Φ q).continuousOn.mono
      (image_subset_iff.2 fun z hz => (Φ q).map_target (hball q hz)))
    (fun z hz => (Φ q).right_inv (hball q hz))
    (fun z hz hz0 => hsimple _ (hoff q z hz hz0) (hint q _ ((Φ q).map_target (hball q hz))))
    (fun z hz hz0 => hsepT _ (hoff q z hz hz0)) (ha q) (hfull q) (Ω q) (hΩ q) (hsymm q) (hfib q)
  have hrb : ∀ q, closedBall (0 : ℂ) (r q) ⊆ closedBall 0 (R q) := fun q =>
    closedBall_subset_closedBall (hrR q)
  set K : Option T → Set X := fun o => o.elim K' fun q => (Φ q).symm '' closedBall 0 (r q)
  set Ψ : Option T → ∀ n, X → Xn n := fun o => o.elim Ψ' F
  have hKsrc : ∀ q, K (some q) ⊆ (Φ q).source := fun q =>
    image_subset_iff.2 fun z hz => (Φ q).map_target (hball q (hrb q hz))
  have hKc : ∀ o, IsCompact (K o) := by
    rintro (_ | q)
    · exact hK'c
    · exact (isCompact_closedBall _ _).image_of_continuousOn
        ((Φ q).continuousOn_symm.mono ((hrb q).trans (hball q)))
  have hdiscs : Pairwise fun q q' : T => Disjoint (Φ q).source (Φ q').source := fun q q' h =>
    (hOd q.2 q'.2 fun e => h (Subtype.ext e)).mono ((hsrc q).trans inter_subset_left)
      ((hsrc q').trans inter_subset_left)
  have hdisj : Pairwise fun o o' => Disjoint (K o) (K o') := by
    rintro (_ | q) (_ | q') hne'
    · exact absurd rfl hne'
    · exact disjoint_left.2 fun p hp hp' => (hsrc q' (hKsrc q' hp')).2.1 hp
    · exact disjoint_left.2 fun p hp hp' => (hsrc q (hKsrc q hp)).2.1 hp'
    · exact (hdiscs fun h => hne' (congrArg _ h)).mono (hKsrc q) (hKsrc q')
  have hlift : ∀ o, IsLift Pm Pp u D b Pmn Ppn un vn (K o) (Ψ o) := by
    rintro (_ | q)
    · exact hΨ'
    · exact hF q
  have hlevel : ∀ q : T, ∀ p ∈ K (some q), ∀ p' ∈ K', f p = f p' → u p ≠ u p' := by
    intro q p hp p' hp' hf' hu
    by_cases hpT : p ∈ E ∪ T
    · obtain ⟨z, hz, rfl⟩ := hp
      obtain rfl : z = 0 := by_contra fun h => hoff q z (hrb q hz) h hpT
      rw [h0 q] at hf'
      obtain ⟨-, -, l, hd⟩ := hK' p' hp'
      rw [(hinner (hTint q q.2) hf'.symm).2] at hd
      exact (hρT q l).not_gt hd
    · have := hsepT p hpT p' hf'.symm hu.symm
      exact disjoint_left.1 (hdisj (Option.some_ne_none q)) hp (this ▸ hp')
  have hdiff : Pairwise fun o o' => ∀ᶠ n in atTop,
      ∀ p ∈ K o, ∀ p' ∈ K o', Ψ o n p ≠ Ψ o' n p' := by
    rintro (_ | q) (_ | q') hne'
    · exact absurd rfl hne'
    · exact IsLift.eventually_ne (hF := hlift none) hA.toApproximationOn hb (hKc none)
        (hKc (some q'))
        (hlift (some q'))
        fun p hp p' hp' hf' hu => hlevel q' p' hp' p hp hf'.symm hu.symm
    · exact IsLift.eventually_ne (hF := hlift (some q)) hA.toApproximationOn hb (hKc (some q))
        (hKc none)
        (hlift none) (hlevel q)
    · exact IsLift.eventually_ne_of_discs (hF := hF q) hA hb (hint q) (hint q') (hr q) (hr q')
        ((hrb q).trans (hball q)) ((hrb q').trans (hball q'))
        (hdiscs fun h => hne' (congrArg _ h))
        (fun z hz hz0 => hsepT _ (hoff q z (hrb q hz) hz0))
        (fun z hz hz0 => hsepT _ (hoff q' z (hrb q' hz) hz0)) (ha q) (ha q')
        ((hfull q).mono fun n hn z hz => hn z (hrb q hz))
        ((hfull q').mono fun n hn z hz => hn z (hrb q' hz)) (hF q')
  obtain ⟨Ψu, hΨu, hΨeq⟩ := exists_isLift_iUnion hA.toApproximationOn.nonempty_source
    (fun o => (hKc o).isClosed) hdisj hlift hdiff
  obtain ⟨Θ, hΘ, hlim⟩ := hA.toApproximationOn.exists_homeomorphs hb
    (isClosed_iUnion_of_finite fun o => (hKc o).isClosed) (S := E ∪ T) (fun p hp => by
      rcases hp with hp | hp
      · exact mem_of_superset (hK'E p hp) (subset_iUnion K none)
      · refine mem_of_superset (((Φ ⟨p, hp⟩).isOpen_image_symm_of_subset_target isOpen_ball
          (ball_subset_closedBall.trans ((hrb ⟨p, hp⟩).trans (hball ⟨p, hp⟩)))).mem_nhds
            ⟨0, mem_ball_self (hr ⟨p, hp⟩), h0 ⟨p, hp⟩⟩) ?_
        exact (image_mono ball_subset_closedBall).trans (subset_iUnion K (some ⟨p, hp⟩)))
    (fun i => .inr (.inl (mem_range_self i))) hsepT hΨu (F := fun _ => E) (by
      filter_upwards [hEn] with n hn
      refine ⟨fun p hp => mem_iUnion.2 ⟨none, mem_of_mem_nhds (hK'E p hp)⟩, ?_⟩
      rw [← hn]
      exact image_congr fun p hp => hΨeq none n (mem_of_mem_nhds (hK'E p hp)))
  refine ⟨b, Θ, hb, fun n i j hj => if_neg hj, fun n i i' j j' hii hj hj' => ?_, hΘ, hlim⟩
  simp only [b, bb, if_pos hj, if_pos hj', hii]

end BorderedFloer.Isotopy.IsApproximation
