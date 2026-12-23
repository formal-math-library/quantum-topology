/-
Families over an orbifold which are the same far out have homotopic numbers of solutions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.RegularCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Along
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CoincidingSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Comparison
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Paths
import Canon.Lemmas.FurtherProofs.Orbifold.Faces.Step

/-!
# Families which are the same far out

Let two families of equations on a bordism have the same parameters and be the same for all but a
compact set of them.  A homotopy joins them, which moves only over a compact set.  So the difference
of their numbers of solutions is the boundary of the number of the homotopy.

## Main results

* `FurtherProofs.Orbifold.Bordism.ComparisonLaws.exists_sub_eq_of_agreesAt`
* `FurtherProofs.Orbifold.Bordism.ComparisonLaws.exists_sub_eq_of_coincidesAt`: families which are
  the same at connections.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {ι κ : Type}
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {W : F.Ends (slice N N') (endSign ι κ)} {Q : Perturbation F} {r : ι → ℕ} {r' : κ → ℕ}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))} {σ : SignSystem W Q r r'} {Λ : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-- **The numbers of solutions of two families which are the same far out** are homotopic. -/
private theorem exists_sub_eq (h : ComparisonLaws σ 𝒟) {P : ℤˣ → Family F Λ}
    (hP : ∀ i, (P i).IsIn W Q 𝒟) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hPP : ∀ l, ρ < ‖l‖ → (P (-1)).AgreesAt l (P 1) l)
    (hr : ∀ i x, ((P i).problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0)
    (hd : ∀ i x, ∀ z ∈ ((P i).problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x},
      ((P i).problem fun _ _ => ()).HasDimension z 0 → ‖z.1‖ ≤ ρ) :
    ∃ K : Entries N N', ∀ x y,
      σ.number (hP 1).toIsOver univ (limits x y) - σ.number (hP (-1)).toIsOver univ (limits x y) =
        homotopySign Λ *
          (K.differentialRight r x y + (-1) ^ finrank ℝ Λ * K.differentialLeft r' x y) := by
  obtain ⟨R₀, hR₀, -, hR₀'⟩ := Family.exists_homotopy h.isPathClosed (hP (-1)) (hP 1) hρ hPP
  -- near the boundary the homotopy is one of the two families
  have h1 (i : ℤˣ) {z : Λ × ℝ} (hz : 1 / 2 < (i : ℤ) * z.2 ∨ ρ + 1 < ‖z.1‖) :
      ∀ᶠ m in 𝓝 z, R₀.AgreesAt m (P i) m.1 := by
    have h2 : ∀ᶠ m : Λ × ℝ in 𝓝 z, 1 / 2 < (i : ℤ) * m.2 ∨ ρ + 1 < ‖m.1‖ := by
      have h3 : Continuous fun m : Λ × ℝ => ((i : ℤ) : ℝ) * m.2 := by fun_prop
      exact hz.elim (fun hz => (h3.continuousAt.eventually_const_lt hz).mono fun _ => .inl)
        fun hz => (continuous_fst.norm.continuousAt.eventually_const_lt hz).mono fun _ => .inr
    refine h2.mono fun m hm => ?_
    rcases Int.units_eq_one_or i with rfl | rfl
    · exact (hR₀' m.1 m.2).2 (hm.imp (fun h => by simpa using h.le) le_of_lt)
    · exact (hR₀' m.1 m.2).1 (hm.imp (fun h => by
        rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h
        linarith) le_of_lt)
  let U : Set (Λ × ℝ) := ball 0 (ρ + 3 / 2) ×ˢ ball 0 (3 / 4)
  let V : Set (Λ × ℝ) := (closedBall 0 (ρ + 1) ×ˢ closedBall 0 (1 / 2))ᶜ
  have hU : IsOpen U := isOpen_ball.prod isOpen_ball
  have hUc : IsCompact (closure U) := ((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _)).closure_of_subset (prod_mono ball_subset_closedBall
      ball_subset_closedBall)
  have hV : IsOpen V := (isClosed_closedBall.prod isClosed_closedBall).isOpen_compl
  have hUV {z : Λ × ℝ} (hz : z ∉ U) : z ∈ V := fun hc => hz ⟨closedBall_subset_ball
    (by linarith) hc.1, closedBall_subset_ball (by norm_num) hc.2⟩
  have h2 {z : Λ × ℝ} (hz : z ∈ V) : ∃ i : ℤˣ, 1 / 2 < (i : ℤ) * z.2 ∨ ρ + 1 < ‖z.1‖ := by
    by_cases hz' : ρ + 1 < ‖z.1‖
    · exact ⟨1, .inr hz'⟩
    have h3 : 1 / 2 < |z.2| := by
      by_contra! h3
      exact hz ⟨mem_closedBall_zero_iff.2 (not_lt.1 hz'), mem_closedBall_zero_iff.2 h3⟩
    rcases lt_abs.1 h3 with h3 | h3
    · exact ⟨1, .inl (by simpa using h3)⟩
    · exact ⟨-1, .inl (by simpa using h3)⟩
  obtain ⟨R, hR, ⟨K, hKU, hK, hRK⟩, hRr⟩ := h.exists_isRegularTo hR₀ hU hUc hV
    (fun z hz => hUV (hU.frontier_eq ▸ hz).2) le_rfl fun x z hz => by
      obtain ⟨i, hi⟩ := h2 hz.2.2
      exact isRegularTo_singleton (h1 i hi) (hr i x) hz.2.1 z ⟨hz.1, rfl⟩
  have h3 (i : ℤˣ) {z : Λ × ℝ} (hz : z ∉ K) (hi : 1 / 2 < (i : ℤ) * z.2 ∨ ρ + 1 < ‖z.1‖) :
      ∀ᶠ m in 𝓝 z, R.AgreesAt m (P i) m.1 := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz, h1 i hi] with m hm hm'
    exact (hRK m hm).trans hm'
  have h4 (i : ℤˣ) (l : Λ) : ∀ᶠ m in 𝓝 (l, ((i : ℤ) : ℝ)), R.AgreesAt m (P i) m.1 := by
    have h4 : ((i : ℤ) : ℝ) * (i : ℤ) = 1 ∧ ‖((i : ℤ) : ℝ)‖ = 1 := by
      rcases Int.units_eq_one_or i with rfl | rfl <;> norm_num
    refine h3 i (fun hc => ?_) (.inl (by rw [h4.1]; norm_num))
    have h5 := mem_ball_zero_iff.1 (hKU hc).2
    rw [h4.2] at h5
    norm_num at h5
  have h5 (x) : (R.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 1 := by
    intro z hz
    by_cases hzU : z.1 ∈ U
    · exact hRr x z ⟨hz.1, hz.2, subset_closure hzU⟩
    · obtain ⟨i, hi⟩ := h2 (hUV hzU)
      exact isRegularTo_singleton (h3 i (fun hc => hzU (hKU hc)) hi) (hr i x) hz.2 z ⟨hz.1, rfl⟩
  refine ⟨fun x y => σ.number hR.toIsOver univ (limits x y), fun x y => ?_⟩
  refine (h.sub_eq_of_homotopy hR.toIsOver (fun i => (hP i).toIsOver) h4 h5 (ρ := ρ + 2)
    (by linarith) (fun x z hz d hd1 hzd => ?_) (fun x z hz hz0 => ?_) x y).2
  · by_contra! hc
    have h7 : (R.problem fun _ _ => ()).AgreesNear (((P 1).problem fun _ _ => ()).comp Prod.fst)
        (z.1.1, z.1.2) := (h3 1 (z := z.1) (fun hz => by
      linarith [mem_ball_zero_iff.1 (hKU hz).1]) (.inr (by linarith))).mono
        fun m hm => ⟨hm.1, hm.2, rfl⟩
    have h8 := h7.hasDimension_iff.1 ((sub_add_cancel d 1).symm ▸ hzd)
    have h9 : (z.1.1, z.2) ∈ ((P 1).problem fun _ _ => ()).solutions
        {z | z.2 ∈ W.withLimits x} := ⟨h7.isSolution_iff.1 hz.1, hz.2⟩
    obtain rfl : d = 1 := by linarith [(hr 1 x).nonneg h9 h8 (by linarith)]
    linarith [hd 1 x _ h9 h8]
  · by_contra! hc
    have hzU : z.1 ∉ U := fun hz => by
      have h7 : |z.1.2| < 3 / 4 := mem_ball_zero_iff.1 hz.2
      linarith
    obtain ⟨i, hi⟩ := h2 (hUV hzU)
    exact not_hasDimension_zero (h5 x) hz (h3 i (fun hz => hzU (hKU hz)) hi) hz0

/-- **Families which are the same far out** have homotopic numbers of solutions. -/
theorem ComparisonLaws.exists_sub_eq_of_agreesAt (h : ComparisonLaws σ 𝒟) {P P' : Family F Λ}
    (hP : P.IsIn W Q 𝒟) (hP' : P'.IsIn W Q 𝒟) (hPc : P.IsAlmostComplete W)
    (hPc' : P'.IsAlmostComplete W) (hPP : ∀ᶠ l in cocompact Λ, P'.AgreesAt l P l) :
    ∃ K : Entries N N', ∀ x y,
      σ.number hP'.toIsOver univ (limits x y) - σ.number hP.toIsOver univ (limits x y) =
        homotopySign Λ *
          (K.differentialRight r x y + (-1) ^ finrank ℝ Λ * K.differentialLeft r' x y) := by
  obtain ⟨P, rfl, rfl⟩ : ∃ p : ℤˣ → Family F Λ, p (-1) = P ∧ p 1 = P' :=
    ⟨fun i => if i = 1 then P' else P, if_neg (by decide), if_pos rfl⟩
  have h1 (i : ℤˣ) : (P i).IsIn W Q 𝒟 ∧ (P i).IsAlmostComplete W := by
    rcases Int.units_eq_one_or i with rfl | rfl
    exacts [⟨hP', hPc'⟩, ⟨hP, hPc⟩]
  obtain ⟨K, hK, h2⟩ := hasBasis_cocompact.eventually_iff.1 (hPP.and (eventually_all.2 fun i =>
    (h1 i).2.hasDimensionsAlong.eventually (fun e => (Sum.elim N N' e).isMorse)
      (h1 i).1.toIsCylindrical))
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall 0
  have h3 {l : Λ} (hl : max ρ 0 < ‖l‖) := h2 (x := l) fun hl' =>
    ((mem_closedBall_zero_iff.1 (hρ hl')).trans (le_max_left ρ 0)).not_gt hl
  exact exists_sub_eq h (fun i => (h1 i).1) (le_max_right ρ 0) (fun l hl => (h3 hl).1.symm)
    (fun i => (h1 i).2.isRegularTo) fun i x z hz h0 => not_lt.1 fun hl =>
      absurd ((h3 hl).2 i z ⟨hz.1, hz.2, h0⟩ rfl) (by norm_num)

/-- **Families which coincide far out** have homotopic numbers of solutions. -/
theorem ComparisonLaws.exists_sub_eq_of_coincidesAt (h : ComparisonLaws σ 𝒟)
    (h𝒟 : ∀ {G τ τ'}, (G, τ) ∈ 𝒟 → (∀ A, F.IsConnection A → τ' A = τ A) → (G, τ') ∈ 𝒟)
    {P P' : Family F Λ} (hP : P.IsIn W Q 𝒟) (hP' : P'.IsIn W Q 𝒟) (hPc : P.IsAlmostComplete W)
    (hPc' : P'.IsAlmostComplete W) (hPP : ∀ᶠ l in cocompact Λ, P'.CoincidesAt l P l) :
    ∃ K : Entries N N', ∀ x y,
      σ.number hP'.toIsOver univ (limits x y) - σ.number hP.toIsOver univ (limits x y) =
        homotopySign Λ *
          (K.differentialRight r x y + (-1) ^ finrank ℝ Λ * K.differentialLeft r' x y) := by
  obtain ⟨K, hK, h1⟩ := hasBasis_cocompact.eventually_iff.1 hPP
  obtain ⟨b, hb0, hb⟩ := hK.isBounded.exists_pos_norm_le
  let f : ContDiffBump (0 : Λ) := ⟨b, b + 1, hb0, by linarith⟩
  obtain ⟨R, hR, -, hR'⟩ := hP'.exists_replaced hP h𝒟 (ψ := fun l => 1 - f l)
    (contDiff_const.sub f.contDiff) fun l => by
      by_cases hl : l ∈ K
      · left
        rw [f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (hb l hl)), sub_self]
      · exact .inr (h1 hl)
  have h2 : ∀ᶠ l in cocompact Λ, R.AgreesAt l P l := by
    filter_upwards [(isCompact_closedBall (0 : Λ) (b + 1)).compl_mem_cocompact] with l hl
    refine (hR' l).2.2 ?_
    rw [f.zero_of_le_dist (not_le.1 fun h => hl (mem_closedBall.2 h)).le, sub_zero]
  have h3 : R.IsAlmostComplete W :=
    ⟨fun x => (Family.coincides fun l => (hR' l).1).isRegularTo_iff.2 (hPc'.isRegularTo x),
      hPc'.hasDimensionsAlong.congr_of_coincidesAt (hR.fixedTerm_eq.trans hP'.fixedTerm_eq.symm)
        (.of_forall fun l => (hR' l).1)⟩
  obtain ⟨k, hk⟩ := h.exists_sub_eq_of_agreesAt hP hR hPc h3 h2
  refine ⟨k, fun x y => ?_⟩
  rw [← hk, σ.number_eq_of_coincidesAt hP'.toIsOver hR.toIsOver fun l => (hR' l).1]

end FurtherProofs.Orbifold.Bordism
