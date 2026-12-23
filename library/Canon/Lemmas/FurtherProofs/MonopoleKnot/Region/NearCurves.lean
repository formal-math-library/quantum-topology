/-
The differential as a sum over curves.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Cycles
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.GenericClock
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Passage

/-!
# The differential near curves

If the trajectories from a critical class to another one follow finitely many curves, the entry of
the differential is a sum over these curves.  Each term is the number of trajectories with a clock
in a region around a point of the curve.  These numbers form cycles and vanish on boundaries.

## Main results

* `FurtherProofs.MonopoleKnot.CountedDatum.differential_single_apply`: the sum over the curves.
* `FurtherProofs.MonopoleKnot.CountedDatum.differential_clockEntries_apply`: the cycles.
* `FurtherProofs.MonopoleKnot.CountedDatum.clockEntries_differential_apply`: the boundaries.
* `FurtherProofs.MonopoleKnot.exists_isClock_of_isFollowed`: clocks for given curves.
-/

open scoped Topology Uniformity
open Set Filter MonopoleFloer Module Function
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot SliceDatum

/-- The signed number of the elements of finitely many disjoint finite sets. -/
private theorem signedCount_iUnion {α Q : Type*} [Fintype Q] {S : Q → Set α}
    (hS : ∀ q, (S q).Finite) (hd : Pairwise fun q q' => Disjoint (S q) (S q'))
    (R : α → ℤ → Prop) : signedCount (⋃ q, S q) R = ∑ q, signedCount (S q) R := by
  rw [signedCount, if_pos (finite_iUnion hS), finsum_mem_iUnion hd hS, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun q _ => (if_pos (hS q)).symm

/-- An entry of the composite of two matrices of which all terms vanish. -/
private theorem mapOfMatrix_comp_apply_eq_zero {α : Type*} [Finite α] {m n : α → α → ℤ} {a c : α}
    (h : ∀ b, m a b ≠ 0 → n b c = 0) : (mapOfMatrix n ∘ₗ mapOfMatrix m) (.single a 1) c = 0 := by
  have := Fintype.ofFinite α
  rw [mapOfMatrix_comp, mapOfMatrix_single_apply, one_mul]
  exact Finset.sum_eq_zero fun b _ => mul_eq_zero.2 (or_iff_not_imp_left.2 (h b))

/-- Solutions of dimension zero on the cylinder are trajectories, in some gauge.  The index of these
is the number of the conditions. -/
theorem SliceDatum.IsRegular.exists_isFlowLine_of_hasDimension {D : SliceDatum} (hD : D.IsRegular)
    {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
    {C : Unit → (ℝ × D.Slice → PairSpace) → Φ} (hC : D.spinc.theory.IsCondition C)
    {z : Unit × (ℝ × D.Slice → PairSpace)} (hz : ((D.family Unit).problem C).IsSolution z)
    (h0 : ((D.family Unit).problem C).HasDimension z 0) {s t : D.CriticalClass}
    (hx : z.2 ∈ withLimits D.cylinder.toEnd (SliceDatum.limits s t)) :
    ∃ x y w, s.IsRepresentedBy x ∧ t.IsRepresentedBy y ∧
      IsFlowLine D.isLocalFrameOn D.field D.perturbation x y w ∧ D.flow x y = finrank ℝ Φ ∧
        D.spinc.theory.IsGaugeEquivalent z.2 (D.pathEquiv (0, w)) := by
  obtain ⟨x, y, w, hx, hy, hw, h1⟩ := hD.exists_isFlowLine hz.isField hz.equation_eq_zero
    ((between_eq s t).superset hx)
  have hx' := hD.isNondegenerate hx.isMonopole
  have hy' := hD.isNondegenerate hy.isMonopole
  obtain ⟨L, hL, -, h2⟩ := h0
  obtain ⟨L', hL', -, h3⟩ := ((D.family Unit).isGaugeInvariant_problem hC).hasDimension
    (hD.mem_between (C := C) (l := ()) hx hy hw).1 hz.isField
      (D.spinc.theory.equivalence.symm h1)
        (hasDimension_family (l := ()) hC hx' hy' (isAsymptotic_flowLine hw hx' hy'))
  rw [← hL.eq hL', h2, finrank_zero_of_subsingleton, Nat.cast_zero, add_zero] at h3
  exact ⟨x, y, w, hx, hy, hw, sub_eq_zero.1 h3.symm, h1⟩

/-- Solutions of dimension zero on the cylinder have the values of trajectories. -/
private theorem SliceDatum.IsObservable.exists_isFlowLine_eq {D : SliceDatum} {κ : Type*}
    {δ : κ → κ} {T : (ℝ × D.Slice → PairSpace) → κ → ℝ} (hT : D.IsObservable δ T)
    (hD : D.IsRegular) {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
    {C : Unit → (ℝ × D.Slice → PairSpace) → Φ} (hC : D.spinc.theory.IsCondition C)
    {z : Unit × (ℝ × D.Slice → PairSpace)} (hz : ((D.family Unit).problem C).IsSolution z)
    (h0 : ((D.family Unit).problem C).HasDimension z 0) {s t : D.CriticalClass}
    (hx : z.2 ∈ withLimits D.cylinder.toEnd (SliceDatum.limits s t)) :
    ∃ x y w, s.IsRepresentedBy x ∧ t.IsRepresentedBy y ∧
      IsFlowLine D.isLocalFrameOn D.field D.perturbation x y w ∧ D.flow x y = finrank ℝ Φ ∧
        T z.2 = T (D.pathEquiv (0, w)) := by
  obtain ⟨x, y, w, hx, hy, hw, h, h1⟩ := hD.exists_isFlowLine_of_hasDimension hC hz h0 hx
  exact ⟨x, y, w, hx, hy, hw, h, funext fun j =>
    (hT.isCondition j).eq_of_isGaugeEquivalent () hz.isField h1⟩

namespace CountedDatum

variable {N : CountedDatum}

/-- The numbers of trajectories with a clock come from trajectories of index one. -/
theorem IsClock.exists_isFlowLine {h b : (ℝ × N.Slice → PairSpace) → ℝ} (hN : N.IsClock h b)
    {s t : N.CriticalClass} (hst : N.clockEntries h b s t ≠ 0) :
    ∃ x y w, s.IsRepresentedBy x ∧ t.IsRepresentedBy y ∧
      IsFlowLine N.isLocalFrameOn N.field N.perturbation x y w ∧ N.flow x y = 1 := by
  obtain ⟨c, hc⟩ := not_forall.1 fun h => hst (finsum_eq_zero_of_forall_eq_zero h)
  obtain ⟨x, y, w, hx, hy, hw, h1, -⟩ := N.isRegular.exists_isFlowLine_of_hasDimension
    hN.isCondition c.out.2.1 (by_contra fun h => hc (if_neg fun hr => h hr.hasDimension))
      c.out.2.2.1
  exact ⟨x, y, w, hx, hy, hw, by simp [h1]⟩

/-- The differential only relates different classes. -/
private theorem ne_and_differential_ne_zero {a b : N.CriticalClass}
    (h : integralRigid N.orientation a b ≠ 0) : a ≠ b ∧ N.differential (.single a 1) b ≠ 0 := by
  have := N.isRegular.finite_criticalClass
  refine ⟨fun hab => h (hab ▸ N.integralRigid_self a), ne_of_eq_of_ne ?_ h⟩
  exact (mapOfMatrix_single_apply
    (fun a b : N.CriticalClass => integralRigid N.orientation a b) a 1 b).trans (one_mul _)

/-- There are finitely many trajectories of index one with a regular clock. -/
private theorem IsClock.finite_cutOrbits {h b : (ℝ × N.Slice → PairSpace) → ℝ}
    (hN : N.IsClock h b) {s t : N.CriticalClass} {c : ℤˣ} (hc : N.IsLocalCut s t h b c) :
    (N.cutOrbits s t h b).Finite := by
  let P := (N.family Unit).problem fun _ => h
  have hU : (N.family Unit).IsRegularOver N.cylinder (fun _ => h) univ 0 :=
    ⟨N.isRegular.hasRegularEnds_family hN.isCondition, isOpen_univ, isCompact_univ.closure,
      fun x z hz L hL hF hi => hN.isRegularTo x z ⟨hz.1, hz.2.1⟩ L hL hF (hi.trans zero_le_one),
        fun x z hz => by simp⟩
  have := hU.finite_quotient (by simp) (SliceDatum.limits s t)
    (hU.hasRegularEnds.hasSecondSlices _ 0 isOpen_univ)
  have h1 {w} (hw : N.IsCutAt s t h b w) : ((), N.pathEquiv (0, w)) ∈ P.solutions
      {z | z ∈ N.cylinder.ofDimension P (SliceDatum.limits s t) 0 ∧ z.1 ∈ closure univ} := by
    obtain ⟨x, y, hx, hy, hxy, h0⟩ := hw.exists_isFlowLine
    have h1 := h0.antisymm (N.isRegular.flow_pos hx.isGenerator hy.isGenerator hxy (by
      by_contra! h1
      have h2 : (fun θ => w (θ + 1)) = w := funext fun θ => (h1 _).trans (h1 θ).symm
      exact one_ne_zero (hc.eq_zero hw (h2.symm ▸ hw))))
    have hx' := N.isRegular.isNondegenerate hx.isMonopole
    have hy' := N.isRegular.isNondegenerate hy.isMonopole
    obtain ⟨hv, he, hv'⟩ := N.isRegular.mem_between (Λ := Unit) (C := fun _ => h) (l := ()) hx hy
      hxy
    have h2 := hasDimension_family (l := ()) hN.isCondition hx' hy'
      (isAsymptotic_flowLine hxy hx' hy')
    rw [h1, finrank_zero_of_subsingleton, finrank_self] at h2
    exact ⟨⟨hv, he, hw.eq_zero⟩, ⟨(between_eq s t).subset hv', by simpa using h2⟩, by simp⟩
  choose w hw hO using fun O : N.cutOrbits s t h b => O.2
  refine Finite.of_injective (fun O => (⟦⟨_, h1 (hw O)⟩⟧ : Quotient (P.setoid _))) fun O O' h => ?_
  obtain ⟨x, y, hx, hy, hxy, -⟩ := (hw O).exists_isFlowLine
  obtain ⟨x', y', hx', hy', hxy', -⟩ := (hw O').exists_isFlowLine
  obtain ⟨g, hg, h2⟩ := N.isGaugeEquivalent_pathEquiv_iff.1 (Quotient.exact (s := P.setoid _) h).2
  refine Subtype.ext ((hO O).trans (Eq.trans ?_ (hO O').symm))
  exact (unparametrisedOrbit_blowUp_eq_iff N.contMDiff_field N.field_ne_zero N.isTame hxy
    hx.isMonopole.spinor_ne_zero hxy' hx'.isMonopole.spinor_ne_zero).2
      ⟨0, g, hg, fun t => by rw [add_zero, h2]⟩

variable {κ Q : Type*} {δ : κ → κ} {T : (ℝ × N.Slice → PairSpace) → κ → ℝ}
  (hT : N.IsObservable δ T)
include hT

/-- Where no trajectory has the clock in the region, the number vanishes. -/
theorem clockEntries_eq_zero {s t : N.CriticalClass} {k : κ} {h : ℝ} {b : (κ → ℝ) → ℝ}
    (hs : ∀ {x y w}, s.IsRepresentedBy x → t.IsRepresentedBy y →
      IsFlowLine N.isLocalFrameOn N.field N.perturbation x y w → N.flow x y ≤ 2 →
        T (N.pathEquiv (0, w)) k = h → ¬b (T (N.pathEquiv (0, w))) ≤ 0) :
    N.clockEntries (fun v => T v k - h) (fun v => b (T v)) s t = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun c => if_neg fun hr => ?_
  obtain ⟨x, y, w, hx, hy, hw, h1, h2⟩ := hT.exists_isFlowLine_eq N.isRegular
    ((hT.isCondition k).comp (f := fun y => y.2 - h) (by fun_prop)) c.out.2.1 hr.hasDimension
      c.out.2.2.1
  exact hs hx hy hw (by simp [h1]) (h2 ▸ sub_eq_zero.1 c.out.2.1.condition_eq_zero)
    (h2 ▸ c.out.2.2.2.le)

variable {E : Set (κ → ℝ)} {c : Q → ℝ → κ → ℝ} {R : Set Q} {V : Set ((κ → ℝ) × (κ → ℝ))}
  {k : Q → κ} {h : Q → ℝ} {b : Q → (κ → ℝ) → ℝ}
  (hp : ∀ q, IsPassage δ E c V q (k q) (h q) (b q))
  (hN : ∀ q, N.IsClock (fun v => T v (k q) - h q) fun v => b q (T v)) {s t : N.CriticalClass}
  (hs : N.IsFollowed T s t c R V)
include hp hs

/-- Curves which are not followed have no part in the differential. -/
theorem clockEntries_eq_zero_of_notMem {q : Q} (hq : q ∉ R) :
    N.clockEntries (fun v => T v (k q) - h q) (fun v => b q (T v)) s t = 0 :=
  clockEntries_eq_zero hT fun hx hy hw h2 h0 hb => hq ((hp q).follows hs hx hy hw h2 h0 hb).1

include hN

/-- **The differential near curves** is a sum over them. -/
theorem differential_single_apply [Fintype Q] : N.differential (.single s 1) t =
    ∑ q, (if 0 < c q 0 (δ (k q)) then -1 else 1) *
      N.clockEntries (fun v => T v (k q) - h q) (fun v => b q (T v)) s t := by
  have := N.isRegular.finite_criticalClass
  refine (mapOfMatrix_single_apply
    (fun a b : N.CriticalClass => integralRigid N.orientation a b) s 1 t).trans ?_
  rw [one_mul, integralRigid_eq_signedCount, rigidTrajectories_eq_iUnion hp hs hT N.isRegular,
    signedCount_iUnion (fun q => (hN q).finite_cutOrbits ((hp q).isLocalCut hs hT))
      (pairwise_disjoint_cutOrbits hp hs hT N.isRegular)]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h1 := (((hp q).isLocalCut hs hT).number_eq N.isRegular (hN q).isCondition
    (hN q).isCondition_region N.hasOfficialSigns_normalSigns
      N.isCoherent_normalSigns.isInvariant).2
  rw [clockEntries, h1, ← mul_assoc]
  split_ifs <;> simp

/-- The parts near the curves anticommute with the differential. -/
private theorem differential_comp_add_apply (q : Q) :
    let f := mapOfMatrix (N.clockEntries (fun v => T v (k q) - h q) fun v => b q (T v))
    (N.differential ∘ₗ f + f ∘ₗ N.differential) (.single s 1) t = 0 :=
  (hN q).differential_comp_clockEntries fun z hz => by
    obtain ⟨x, y, w, hx, hy, hw, h1, h2⟩ := hT.exists_isFlowLine_eq N.isRegular
      ((hN q).isCondition.prodMk (hN q).isCondition_region) hz.1 hz.2.2 hz.2.1
    have h3 : (T z.2 (k q) - h q, b q (T z.2)) = 0 := hz.1.condition_eq_zero
    rw [h2, Prod.mk_eq_zero] at h3
    exact (((hp q).follows hs hx hy hw (by simp [h1]) (sub_eq_zero.1 h3.1) h3.2.le).2.1.trans_eq
      h3.2.symm).false

/-- **The parts near the curves are cycles** as far as trajectories which do not start at `s` stay
near the points of `E`. -/
theorem differential_clockEntries_apply (hsE : ∀ a ≠ s, N.differential (.single s 1) a ≠ 0 →
      ∀ {x y w}, a.IsRepresentedBy x → t.IsRepresentedBy y →
        IsFlowLine N.isLocalFrameOn N.field N.perturbation x y w → N.flow x y ≤ 2 →
          ∃ e ∈ E, (e, T (N.pathEquiv (0, w))) ∈ V) (q : Q) :
    N.differential (mapOfMatrix (N.clockEntries (fun v => T v (k q) - h q) fun v => b q (T v))
      (.single s 1)) t = 0 := by
  have := N.isRegular.finite_criticalClass
  refine (add_eq_left.2 (mapOfMatrix_comp_apply_eq_zero (m := fun a b : N.CriticalClass =>
    integralRigid N.orientation a b) (n := N.clockEntries _ _) fun a ha => clockEntries_eq_zero hT
      fun hx hy hw h1 h2 hb => ?_)).symm.trans (differential_comp_add_apply hT hp hN hs q)
  obtain ⟨h3, h4⟩ := ne_and_differential_ne_zero ha
  obtain ⟨e, he, h5⟩ := hsE a h3.symm h4 hx hy hw h1
  exact (hp q).notMem h2 hb e he h5

/-- **The parts near the curves vanish on boundaries** as far as trajectories which do not end at
`t` stay near the points of `E`. -/
theorem clockEntries_differential_apply (htE : ∀ a ≠ t, N.differential (.single a 1) t ≠ 0 →
      ∀ {x y w}, s.IsRepresentedBy x → a.IsRepresentedBy y →
        IsFlowLine N.isLocalFrameOn N.field N.perturbation x y w → N.flow x y ≤ 2 →
          ∃ e ∈ E, (e, T (N.pathEquiv (0, w))) ∈ V) (q : Q) :
    mapOfMatrix (N.clockEntries (fun v => T v (k q) - h q) fun v => b q (T v))
      (N.differential (.single s 1)) t = 0 := by
  have := N.isRegular.finite_criticalClass
  refine (add_eq_right.2 (mapOfMatrix_comp_apply_eq_zero (m := N.clockEntries _ _)
    (n := fun a b : N.CriticalClass => integralRigid N.orientation a b) fun a => not_imp_comm.1
      fun ha => clockEntries_eq_zero hT fun hx hy hw h1 h2 hb => ?_)).symm.trans
        (differential_comp_add_apply hT hp hN hs q)
  obtain ⟨h3, h4⟩ := ne_and_differential_ne_zero ha
  obtain ⟨e, he, h5⟩ := htE a h3 h4 hx hy hw h1
  exact (hp q).notMem h2 hb e he h5

end CountedDatum

/-- **Clocks for trajectories near curves.**  If the trajectories which start at `s` follow the
curves `c` and the later ones stay near the points of `E`, the differential is a sum of numbers of
trajectories with regular clocks, and each part is a cycle.  If the earlier ones stay near the
points of `E`, each part vanishes on the boundary of `s`.  Only trajectories of index at most two
have to do so. -/
theorem exists_isClock_of_isFollowed {κ Q : Type*} [Fintype Q] {δ : κ → κ} {E : Set (κ → ℝ)}
    {c : Q → ℝ → κ → ℝ} (hE : E.Finite)
    (hc : ∀ q k τ, HasDerivAt (fun τ => c q τ k) (c q τ (δ k)) τ)
    (hcE : ∀ q, ∃ e ∈ E, ∃ e' ∈ E, Tendsto (c q) atBot (𝓝 e) ∧ Tendsto (c q) atTop (𝓝 e'))
    (hci : Injective fun p : Q × ℝ => c p.1 p.2) (hcn : ∀ q τ, c q τ ∉ E) {k : Q → κ}
    (hk : ∀ q, c q 0 (δ (k q)) ≠ 0) :
    ∃ (A₀ : Q → Finset κ) (r₀ : Q → ℝ), (∀ q, 0 < r₀ q) ∧ ∀ (A : Q → Finset κ) (r : Q → ℝ),
      (∀ q, A₀ q ⊆ A q ∧ r q ∈ Ioo 0 (r₀ q)) → ∃ V ∈ 𝓤 (κ → ℝ), ∀ {N : CountedDatum}
        {T : (ℝ × N.Slice → PairSpace) → κ → ℝ}, N.IsObservable δ T → ∀ {ν : ℝ}, 0 < ν →
        ∃ h r' : Q → ℝ, (∀ q, |h q - c q 0 (k q)| < ν ∧ |r' q - r q| < ν) ∧
          let H q v := T v (k q) - h q
          let b q v := ∑ a ∈ A q, (T v a - c q 0 a) ^ 2 - r' q
          (∀ q, N.IsClock (H q) (b q)) ∧ ∀ {s t R}, N.IsFollowed T s t c R V →
            N.differential (.single s 1) t = ∑ q, (if 0 < c q 0 (δ (k q)) then -1 else 1) *
              N.clockEntries (H q) (b q) s t ∧
            (∀ q ∉ R, N.clockEntries (H q) (b q) s t = 0) ∧
            ((∀ a ≠ s, N.differential (.single s 1) a ≠ 0 → ∀ {x y w}, a.IsRepresentedBy x →
              t.IsRepresentedBy y → IsFlowLine N.isLocalFrameOn N.field N.perturbation x y w →
                N.flow x y ≤ 2 → ∃ e ∈ E, (e, T (N.pathEquiv (0, w))) ∈ V) → ∀ q, N.differential
                  (mapOfMatrix (N.clockEntries (H q) (b q)) (.single s 1)) t = 0) ∧
            ((∀ a ≠ t, N.differential (.single a 1) t ≠ 0 → ∀ {x y w}, s.IsRepresentedBy x →
              a.IsRepresentedBy y → IsFlowLine N.isLocalFrameOn N.field N.perturbation x y w →
                N.flow x y ≤ 2 → ∃ e ∈ E, (e, T (N.pathEquiv (0, w))) ∈ V) → ∀ q, mapOfMatrix
                  (N.clockEntries (H q) (b q)) (N.differential (.single s 1)) t = 0) := by
  choose A₀ r₀ hr₀ h1 using fun q => exists_isPassage hE hc hcE hci hcn q (hk q)
  refine ⟨A₀, r₀, hr₀, fun A r hA => ?_⟩
  choose ν hν V hV h2 using fun q => h1 q (A q) (hA q).1 (r q) (hA q).2
  refine ⟨⋂ q, V q, iInter_mem.2 hV, fun {N T} hT {μ} hμ => ?_⟩
  have h3 (q : Q) : ∃ h r', |h - c q 0 (k q)| < min μ (ν q) ∧ |r' - r q| < min μ (ν q) ∧
      N.IsClock (fun v => T v (k q) - h) fun v => ∑ a ∈ A q, (T v a - c q 0 a) ^ 2 - r' := by
    refine CountedDatum.exists_isClock (hT.isCondition (k q)) ?_ ⟨-1, fun v => ?_⟩ _ _
      (lt_min hμ (hν q))
    · simp only [← Finset.sum_coe_sort (A q)]
      exact Theory.IsCondition.sum fun a : A q => (hT.isCondition a).comp
        (f := fun y => (y.2 - c q 0 a) ^ 2) (by fun_prop)
    · exact neg_one_lt_zero.trans_le (Finset.sum_nonneg fun a _ => sq_nonneg _)
  choose h r' h3 h4 h5 using h3
  have h6 (q : Q) : IsPassage δ E c (⋂ q, V q) q (k q) (h q) fun y =>
      ∑ a ∈ A q, (y a - c q 0 a) ^ 2 - r' q :=
    (h2 q _ _ ((h3 q).trans_le (min_le_right _ _)) ((h4 q).trans_le (min_le_right _ _))).mono
      (iInter_subset V q)
  exact ⟨h, r', fun q => ⟨(h3 q).trans_le (min_le_left _ _), (h4 q).trans_le (min_le_left _ _)⟩, h5,
    fun hs => ⟨CountedDatum.differential_single_apply hT h6 h5 hs,
      fun q => CountedDatum.clockEntries_eq_zero_of_notMem hT h6 hs,
        CountedDatum.differential_clockEntries_apply hT h6 h5 hs,
          CountedDatum.clockEntries_differential_apply hT h6 h5 hs⟩⟩

end FurtherProofs.MonopoleKnot
