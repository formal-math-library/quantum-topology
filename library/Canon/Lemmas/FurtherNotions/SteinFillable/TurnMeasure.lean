/-
The Euler measure of the periodic domain of a wound longitude.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.EulerTurns
import Canon.Lemmas.FloerAnalysis.SURG.BandShiftIsotopy
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExtension
import Canon.Lemmas.FurtherNotions.SteinFillable.HalfEuler
import Canon.Lemmas.FurtherNotions.SteinFillable.TurnDomain

/-!
# The Euler measure of the domain of a wound longitude

The domain of a wound longitude jumps across two circles alone, the lower circle of angle one and
the longitude, and so does the domain before the winding, by the same numbers.  Four times an Euler
measure is the sum of the jumps times the turns of the circles against a section with zeros where
the domain vanishes, and the winding keeps these turns.  So the domain has the Euler measure of the
part of the surface between the two circles.

## Main results

* `FurtherNotions.SteinFillable.two_mul_eulerMeasure_turnDomain`: the Euler measure is half the Euler
  characteristic if the two circles halve the surface.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Surgery HeegaardFloer
  HeegaardFloer.CurveFamily
open Manifold3 (circleSet)
open FloerTheory.AbsoluteGrading (circleTurning)
open FurtherProofs.ContactClass (IsFrameAngle)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherNotions.SteinFillable

namespace TurnMeasure

/-- **A jump is local**: it depends on the function near the point and on the circle near the
parameter. -/
theorem hasJump_congr {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {f g : S → ℤ}
    {c c' : Circle → S} {θ : ℝ} {n : ℤ} (hf : f =ᶠ[𝓝 (c (Circle.exp θ))] g)
    (hc : c =ᶠ[𝓝 (Circle.exp θ)] c') (h : HasJump f c θ n) : HasJump g c' θ n := by
  have hv : velocity c' (Circle.exp θ) = velocity c (Circle.exp θ) := by
    unfold velocity
    rw [hc.eq_of_nhds]
    refine EventuallyEq.deriv_eq ?_
    have ht : Tendsto (fun t : ℝ => Circle.exp θ * Circle.exp t) (𝓝 0) (𝓝 (Circle.exp θ)) :=
      (by fun_prop : Continuous fun t : ℝ => Circle.exp θ * Circle.exp t).tendsto' _ _ (by simp)
    filter_upwards [ht.eventually hc] with t ht
    rw [ht]
  have hs : sidePoint c' θ = sidePoint c θ := funext fun ε => by
    rw [sidePoint, sidePoint, hv, hc.eq_of_nhds]
  unfold HasJump at h ⊢
  rw [hs]
  have ht := tendsto_sidePoint c θ
  filter_upwards [h, (ht.eventually hf).filter_mono nhdsWithin_le_nhds,
    ((ht.comp (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero)).eventually hf).filter_mono
      nhdsWithin_le_nhds] with ε h1 h2 h3
  simp only [comp_apply] at h3
  rw [← h2, ← h3, h1]

/-- A function that is continuous at a point of a circle does not jump there. -/
theorem hasJump_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {f : S → ℤ}
    {c : Circle → S} {θ : ℝ} (hf : ContinuousAt f (c (Circle.exp θ))) : HasJump f c θ 0 :=
  hasJump_congr (f := fun _ => f (c (Circle.exp θ)))
    ((hf.eventually_mem (isOpen_discrete {f (c (Circle.exp θ))} |>.mem_nhds rfl)).mono
      fun _ hy => hy.symm) EventuallyEq.rfl (hasJump_const _)

/-- A function that changes only at two disjoint closed sets splits. -/
theorem isSplit_of_disjoint {X : Type*} [TopologicalSpace X] {A B : Set X} {φ : X → ℤ}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hφ : ∀ p ∉ A, p ∉ B → ContinuousAt φ p) : IsSplit A B φ := by
  intro p
  by_cases hp : p ∈ B
  · exact ⟨Aᶜ, hA.isOpen_compl, disjoint_right.1 hAB hp, 0, φ, continuousOn_const,
      fun x hx => (hφ x hx.1 hx.2).continuousWithinAt, fun x _ => (zero_add _).symm⟩
  · exact ⟨Bᶜ, hB.isOpen_compl, hp, φ, 0, fun x hx => (hφ x hx.2 hx.1).continuousWithinAt,
      continuousOn_const, fun x _ => (add_zero _).symm⟩

section Measure

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]

/-- **The Euler measure of a function with two jumps.**  If a function changes only at one circle
of each family, then four times its Euler measure is the sum of its two jumps times the turns of
these circles. -/
theorem four_mul_eulerMeasure_of_continuousAt {d : ℕ} {a b : Fin d → Circle → S}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ)) {g : S → ℤ}
    {i j : Fin d} (hg : ∀ p ∉ range (a i), p ∉ range (b j) → ContinuousAt g p) {σ : S → ℂ}
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (IND.quarticComponent σ φ) φ.source)
    {Z : Finset S} (hσ0 : ∀ p ∉ Z, σ p ≠ 0) (hZ : ↑Z ⊆ offCurves (range ∘ a) (range ∘ b))
    (hgZ : ∀ q ∈ Z, g q = 0) {N M : ℤ}
    (hN : ∀ θ, a i (Circle.exp θ) ∉ circleSet b → HasJump g (a i) θ N)
    (hM : ∀ θ, b j (Circle.exp θ) ∉ circleSet a → HasJump g (b j) θ M) :
    4 * eulerMeasure (range ∘ a) (range ∘ b) g =
      N * circleTurning σ (a i) + M * circleTurning σ (b j) := by
  classical
  have h := FloerTheory.AbsoluteGrading.four_mul_eulerMeasure_eq ha hb hab hsa hsb (g := g) ?_ hσ
    hσ0 hZ hgZ (A := fun k => if k = i then N else 0) (B := fun k => if k = j then M else 0) ?_ ?_
  · simpa [ite_mul] using h
  · rintro _ ⟨x, hx, rfl⟩ s hs
    have hc : ContinuousOn g (connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) x) :=
      fun y hy => by
        have hy' := connectedComponentIn_subset _ _ hy
        exact (hg y (fun hm => hy' (Or.inl (mem_iUnion.2 ⟨i, hm⟩)))
          fun hm => hy' (Or.inr (mem_iUnion.2 ⟨j, hm⟩))).continuousWithinAt
    rw [regionValue, dif_pos ⟨s, hs⟩]
    exact isPreconnected_connectedComponentIn.constant hc hs (Nonempty.some_mem _)
  · intro k θ hk
    have hk' : a k (Circle.exp θ) ∉ circleSet b := by simpa [circleSet] using hk
    split_ifs with e
    · exact e ▸ hN θ (e ▸ hk')
    · exact hasJump_zero (hg _ (disjoint_left.1 (ha.disjoint e) (mem_range_self _)) (hk j))
  · intro k θ hk
    have hk' : b k (Circle.exp θ) ∉ circleSet a := by simpa [circleSet] using hk
    split_ifs with e
    · exact e ▸ hM θ (e ▸ hk')
    · exact hasJump_zero (hg _ (hk i) (disjoint_left.1 (hb.disjoint e) (mem_range_self _)))

end Measure

section Frame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {F : WindingFrame S d}
  {i₀ : Fin d} {A : C(S, Circle)} {δ : ℝ} {h : ℝ → ℝ}

/-- The multiplicities change only at the circle of angle one and at the wound longitude itself, not
at the other members of the family. -/
theorem continuousAt_turnDomain_self [T2Space S] (hA : IsFrameAngle F i₀ A)
    (hl : ∀ p, A p = Circle.exp F.s₀ ↔ p ∈ range F.long) (hh : IsShift δ h)
    (h0 : ∀ t, δ ≤ |t| → h t = 0) {p : S} (hp : p ∉ range (F.lower i₀))
    (hp' : p ∉ range (F.wound h F.μ)) : ContinuousAt (turnDomain F A h) p := by
  by_cases hw : p ∈ circleSet (F.wound h)
  swap
  · exact continuousAt_turnDomain hA hl hh h0 hp hw
  obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hw
  have hj : j ≠ F.μ := fun e => hp' ⟨u, by rw [e]⟩
  obtain ⟨-, s, -, e⟩ := (F.wound_cases hh j u).resolve_right fun h => h.elim (fun h => hj h.1)
    fun h => hj h.1
  have hs : |translateHeight s| < 1 := (translateHeight_spec.2.2 s).trans_lt (by norm_num)
  rw [e] at hp ⊢
  have hlong : F.band j (s, translateHeight s) ∉ range F.long := fun ⟨v, hv⟩ =>
    F.long_notMem_band j _ v hj hs hv
  refine ((continuousAt_sheet (mt (hA.eq_one_iff _).1 hp) (mt (hl _).1 hlong)).comp
    A.continuous.continuousAt).add ?_
  rcases exists_band_or (F := F) hh h0 (F.band j (s, translateHeight s)) with ⟨q, hq, hq'⟩ | h1
  · exact absurd (F.band_disjoint _ _ _ _ hq hs hq') hj.symm
  · exact continuousAt_const.congr (h1.mono fun y hy => hy.symm)

/-- Outside the middle of the band the multiplicities are those before the winding. -/
theorem turnDomain_eventuallyEq [T2Space S] (h0 : ∀ t, δ ≤ |t| → h t = 0) {p : S}
    (hp : p ∉ F.band F.μ '' (univ ×ˢ Icc (-δ) δ)) :
    turnDomain F A h =ᶠ[𝓝 p] fun y => sheet F.s₀ (A y) := by
  filter_upwards [(F.isBand F.μ).isClosed_image_middle.isOpen_compl.mem_nhds hp] with y hy
  rw [turnDomain, turnCount_eq_zero F h0 fun q hq e => hy ⟨q, ⟨mem_univ _, abs_le.1 hq.le⟩, e⟩,
    add_zero]

/-- The wound longitude leaves the longitude only in the middle of the band. -/
theorem wound_self_mem (hh : IsShift δ h) (u : Circle) :
    F.wound h F.μ u ∈ range F.long ∪ F.band F.μ '' (univ ×ˢ Icc (-δ) δ) := by
  by_cases hu : ∃ θ : ℝ, |θ| < δ ∧ u = Circle.exp θ
  · obtain ⟨θ, hθ, rfl⟩ := hu
    exact Or.inr ⟨_, ⟨mem_univ _, abs_le.1 hθ.le⟩, (F.wound_self_exp h (hθ.trans hh.lt_one)).symm⟩
  · push Not at hu
    exact Or.inl ⟨u, (F.wound_self_eq_long hh hu).symm⟩

/-- **The winding keeps the turns** of the longitude against a section without zeros on it and in
the middle of the band. -/
theorem circleTurning_wound_self [RiemannSurface S] (hh : IsShift δ h)
    (h0 : ∀ t, δ ≤ |t| → h t = 0) {σ : S → ℂ}
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (IND.quarticComponent σ φ) φ.source)
    (hσ0 : ∀ p ∈ range F.long ∪ F.band F.μ '' (univ ×ˢ Icc (-δ) δ), σ p ≠ 0) :
    circleTurning σ (F.wound h F.μ) = circleTurning σ F.long := by
  have hs : ∀ r : ℝ, IsShift δ fun t => r * h t := fun r =>
    ⟨hh.lt_one, contDiff_const.mul hh.contDiff, fun t ht => ⟨0, by simp [h0 t ht]⟩⟩
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) 1
      fun p : ℝ × Circle => F.wound (fun t => p.1 * h t) F.μ p.2 := by
    simp only [F.wound_self, comp_apply]
    exact (((F.isBand F.μ).contMDiff_bandShift_prod (σ := fun r t => r * h t)
      (contDiff_fst.mul (hh.contDiff.comp contDiff_snd)) hs).comp
        (contMDiff_fst.prodMk (F.isRadius.isSmoothEmbedding.contMDiff.comp
          contMDiff_snd))).of_le (by simp)
  have h := FloerTheory.AbsoluteGrading.circleTurning_eq_of_regular hσ hG
    (fun r _ t => (F.isCurveFamily_wound (hs r)).velocity_ne_zero F.μ t)
    fun r _ t => hσ0 _ (wound_self_mem (hs r) t)
  simp only [zero_mul, one_mul] at h
  rw [← h]
  congr 1
  funext t
  exact F.wound_self_eq_long (δ := 0) ⟨one_pos, contDiff_const, fun t _ => ⟨0, by simp⟩⟩
    fun θ hθ => absurd hθ (abs_nonneg θ).not_gt

end Frame

/-- The multiplicity is zero from the angle zero to `s₀` and one from there to a whole turn. -/
theorem sheet_exp_eq {s₀ s : ℝ} (h₀ : s₀ ∈ Ioo 0 (2 * π)) :
    (s ∈ Ioo 0 s₀ → sheet s₀ (Circle.exp s) = 0) ∧
      (s ∈ Ioo (s₀ - 2 * π) 0 → sheet s₀ (Circle.exp s) = 1) := by
  have hπ := Real.two_pi_pos
  have e : ∀ x : ℝ, x ∈ Ico (-(2 * π)) 0 → ⌊x / (2 * π)⌋ = -1 := fun x hx => by
    rw [Int.floor_eq_iff, le_div_iff₀ hπ, div_lt_iff₀ hπ]
    simpa using hx
  rw [sheet_exp]
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · rw [e _ ⟨by linarith [hs.1, h₀.2], by linarith [hs.2]⟩,
      Int.floor_eq_zero_iff.2 ⟨by have := hs.1; positivity, (div_lt_one hπ).2 (hs.2.trans h₀.2)⟩]
    simp
  · rw [e _ ⟨by linarith [hs.1], by linarith [hs.2, h₀.1]⟩, e _ ⟨by linarith [hs.1, h₀.1], hs.2⟩]
    simp

/-- The bump makes no turns outside the middle of the band. -/
theorem bumpShift_eq_zero (n : ℕ) {t : ℝ} (ht : 7 / 8 ≤ |t|) : bumpShift n t = 0 := by
  rcases le_abs.1 ht with h | h
  · simp [bumpShift, bumpTurns_of_seven_eighths_le n h]
  · simp [bumpShift, bumpTurns_of_nonpos n (by linarith : t ≤ 0)]

end TurnMeasure

open TurnMeasure

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S] {d : ℕ} {F : WindingFrame S d} {i₀ : Fin d} {A : C(S, Circle)}

/-- **The Euler measure of the domain of a wound longitude** is half the Euler characteristic, if
the parts of the surface over and under the longitude are homeomorphic. -/
theorem two_mul_eulerMeasure_turnDomain (hA : IsFrameAngle F i₀ A)
    (hl : ∀ p, A p = Circle.exp F.s₀ ↔ p ∈ range F.long) (n : ℕ)
    (e : ↥{p : S | ∃ s ∈ Ioo 0 F.s₀, A p = Circle.exp s} ≃ₜ
      ↥{p : S | ∃ s ∈ Ioo (F.s₀ - 2 * π) 0, A p = Circle.exp s}) :
    2 * eulerMeasure (range ∘ F.lower) (range ∘ F.wound (bumpShift n))
      (turnDomain F A (bumpShift n)) = AlgebraicTopology.eulerCharacteristic S := by
  have hh : IsShift (7 / 8) (bumpShift n) := isShift_bumpShift n
  have h0 : ∀ t, 7 / 8 ≤ |t| → bumpShift n t = 0 := fun t ht => bumpShift_eq_zero n ht
  have hab := (F.isWoundProfile_bumpShift n).crosses_lower
  have hs := F.isSmoothEmbedding_wound hh
  set w := F.wound (bumpShift n) with hw
  set G := turnDomain F A (bumpShift n)
  set g : S → ℤ := fun p => sheet F.s₀ (A p) with hg
  set K := F.band F.μ '' (univ ×ˢ Icc (-(7 / 8)) (7 / 8))
  have ha := F.isCurveFamily_lower
  have hb : IsCurveFamily w := F.isCurveFamily_wound hh
  have ha' : IsCurveFamily fun _ : Fin 1 => F.lower i₀ :=
    Diag.isCurveFamily_of_isSmoothEmbedding (fun _ => F.lower_isSmoothEmbedding i₀)
      fun i j h => absurd (Subsingleton.elim i j) h
  have hb' : IsCurveFamily fun _ : Fin 1 => F.long :=
    Diag.isCurveFamily_of_isSmoothEmbedding (fun _ => F.isRadius.isSmoothEmbedding)
      fun i j h => absurd (Subsingleton.elim i j) h
  have hdis : Disjoint (range (F.lower i₀)) (range F.long) :=
    disjoint_right.2 fun _ ⟨u, hu⟩ => hu ▸ hA.long_notMem u
  have hc : IsClosed (range (F.lower i₀)) := (isCompact_range (ha.continuous i₀)).isClosed
  have hc' : IsClosed (range F.long) := (isCompact_range (hb'.continuous 0)).isClosed
  have hcl : ∀ {m : ℕ} {c : Fin m → Circle → S}, IsCurveFamily c → IsClosed (circleSet c) :=
    fun hc => isClosed_iUnion_of_finite fun i => (isCompact_range (hc.continuous i)).isClosed
  have hone : ∀ c : Circle → S, circleSet (fun _ : Fin 1 => c) = range c := fun c => iUnion_const _
  have hgc : ∀ p ∉ range (F.lower i₀), p ∉ range F.long → ContinuousAt g p := fun p hp hp' =>
    (continuousAt_sheet (mt (hA.eq_one_iff p).1 hp) (mt (hl p).1 hp')).comp
      A.continuous.continuousAt
  have hGc : ∀ p ∉ range (F.lower i₀), p ∉ range (w F.μ) → ContinuousAt G p :=
    fun p hp hp' => continuousAt_turnDomain_self hA hl hh h0 hp hp'
  have hband : ∀ s : ℝ, F.band F.μ (s, 15 / 16) ∉ K := by
    rintro s ⟨q, ⟨-, hq⟩, hq'⟩
    have := ((F.isBand F.μ).injective q (s, 15 / 16) ((abs_le.2 hq).trans_lt (by norm_num))
      (by norm_num [abs_lt]) hq').1
    norm_num [this] at hq
  have hturn : ∀ s : ℝ, s ≠ 0 → |s| < 2 * π → ∀ k : ℤ, s ≠ k * (2 * π) := fun s hs0 hs k hk => by
    rw [hk, abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at hs
    have : |k| < 1 := by exact_mod_cast hs
    exact hs0 (by rw [hk, Int.abs_lt_one_iff.1 this]; simp)
  have hs₀ := hA.s₀_mem
  have hnot : ∀ s ∈ Ico 0 F.s₀, F.band F.μ (s, 15 / 16) ∉ circleSet w ∧
      F.band F.μ (s, 15 / 16) ∉ range F.long := fun s hs => by
    have hk := hturn (s - F.s₀) (sub_ne_zero.2 hs.2.ne)
      (abs_lt.2 ⟨by linarith [hs.1, hs₀.2], by linarith [hs.2, Real.two_pi_pos]⟩)
    refine ⟨fun hm => ?_, fun ⟨u, hu⟩ => ?_⟩
    · obtain ⟨k, hk'⟩ := (F.band_mem_wound_iff hh (by norm_num [abs_lt])).1 hm
      refine hk k ?_
      rw [h0 _ (by norm_num [abs_of_pos])] at hk'
      linarith
    · obtain ⟨-, k, hk'⟩ := F.eq_of_long_eq (by norm_num [abs_lt]) hu
      exact hk k hk'
  -- the jumps
  obtain ⟨N, hN⟩ := exists_hasJump_of_isSplit ha' (B := circleSet w) (hcl hb)
    (by rw [hone]; exact (finite_curves_inter ha hb hab).subset (inter_subset_inter_left _
      (subset_iUnion (fun i => range (F.lower i)) i₀)))
    (by rw [hone]; exact isSplit_turnDomain hA hl hh h0) 0
  obtain ⟨N', hN'⟩ := exists_hasJump_of_isSplit ha' hc'
    (by rw [hone, hdis.inter_eq]; exact finite_empty)
    (by rw [hone]; exact isSplit_of_disjoint hc hc' hdis hgc) 0
  have hsplit : IsSplit (circleSet w) (range (F.lower i₀)) G := fun p =>
    let ⟨V, hV, hpV, φ, ψ, hφ, hψ, hsum⟩ := isSplit_turnDomain hA hl hh h0 p
    ⟨V, hV, hpV, ψ, φ, hψ, hφ, fun x hx =>
      (hsum x ⟨hx.1, fun h => hx.2 h.symm⟩).trans (add_comm _ _)⟩
  obtain ⟨M, hM⟩ := exists_hasJump_of_isSplit hb hc
    (by rw [inter_comm]; exact (finite_curves_inter ha hb hab).subset (inter_subset_inter_left _
      (subset_iUnion (fun i => range (F.lower i)) i₀))) hsplit F.μ
  obtain ⟨M', hM'⟩ := exists_hasJump_of_isSplit hb' hc
    (by rw [hone, hdis.symm.inter_eq]; exact finite_empty)
    (by rw [hone]; exact isSplit_of_disjoint hc' hc hdis.symm fun p hp hp' => hgc p hp' hp) 0
  have hNN : N = N' := by
    obtain ⟨u, hu⟩ : F.band F.μ (0, 15 / 16) ∈ range (F.lower i₀) := by
      refine ((F.isRadial F.μ).mem_iff i₀ (0, 15 / 16) (by norm_num [abs_lt])).2
        (((F.isRadial F.μ).mem_iff i₀ (0, 0) (by simp)).1 ?_)
      rw [← hA.eq_one_iff, ← F.core_exp, hA.core_self, Circle.exp_zero]
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have h1 := hnot 0 ⟨le_rfl, hs₀.1⟩
    rw [← hu] at h1
    exact (hasJump_congr (turnDomain_eventuallyEq h0 (hu ▸ hband 0)) EventuallyEq.rfl
      (hN θ h1.1)).unique (hN' θ h1.2)
  have hMM : M = M' := by
    have h1 : |(15 / 16 : ℝ)| < 1 := by norm_num [abs_lt]
    have hp : F.long (Circle.exp (15 / 16)) = F.band F.μ (F.s₀, 15 / 16) :=
      F.isRadius.apply_exp _ h1
    have hp' : w F.μ (Circle.exp (15 / 16)) = F.band F.μ (F.s₀, 15 / 16) := by
      rw [hw, F.wound_self_exp _ h1, h0 _ (by norm_num [abs_of_pos]), add_zero]
    have hcirc : w F.μ =ᶠ[𝓝 (Circle.exp (15 / 16))] F.long := by
      have hn : Circle.exp (15 / 16) ∉ Circle.exp '' Icc (-(7 / 8)) (7 / 8) := by
        rintro ⟨θ, hθ, e⟩
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
        exact hturn (θ - 15 / 16) (by linarith [hθ.2]) (abs_lt.2
          ⟨by linarith [hθ.1, Real.pi_gt_three], by linarith [hθ.2, Real.pi_gt_three]⟩) m
          (by linarith)
      filter_upwards [(isCompact_Icc.image Circle.exp.continuous).isClosed.isOpen_compl.mem_nhds hn]
        with u hu
      exact F.wound_self_eq_long hh fun θ hθ e => hu ⟨θ, abs_le.1 hθ.le, e.symm⟩
    exact (hasJump_congr (turnDomain_eventuallyEq h0 (hp' ▸ hband F.s₀)) hcirc
      (hM _ fun hm => F.notMem_lower h1 (hp' ▸ mem_iUnion.2 ⟨i₀, hm⟩))).unique
        (hM' _ fun hm => F.notMem_lower h1 (hp ▸ mem_iUnion.2 ⟨i₀, hm⟩))
  -- a section with its zeros where the function vanishes
  set W := (circleSet F.lower ∪ circleSet w ∪ (range F.long ∪ K))ᶜ
  have hWo : IsOpen W := (((hcl ha).union (hcl hb)).union
    (hc'.union (F.isBand F.μ).isClosed_image_middle)).isOpen_compl
  have hWl : ∀ p ∈ W, p ∉ range (F.lower i₀) := fun p hp hm =>
    hp (Or.inl (Or.inl (mem_iUnion.2 ⟨i₀, hm⟩)))
  have hU : IsOpen (W ∩ g ⁻¹' {0}) := ContinuousOn.isOpen_inter_preimage (fun p hp =>
    (hgc p (hWl p hp) fun hm => hp (Or.inr (Or.inl hm))).continuousWithinAt) hWo (isOpen_discrete _)
  have hne : (W ∩ g ⁻¹' {0}).Nonempty := by
    have h1 : ∀ s : ℝ, |((s, 15 / 16) : ℝ × ℝ).2| < 1 := fun s => by norm_num [abs_lt]
    have hev : ∀ᶠ s in 𝓝 F.s₀, F.band F.μ (s, 15 / 16) ∉ circleSet F.lower :=
      ((F.isBand F.μ).contMDiff.continuous.comp (Continuous.prodMk_left _)).continuousAt.eventually
        ((hcl ha).isOpen_compl.mem_nhds (F.notMem_lower (h1 0)))
    obtain ⟨s, hs1, hs2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT hs₀.1)).exists
    have h2 := hnot s ⟨hs2.1.le, hs2.2⟩
    refine ⟨F.band F.μ (s, 15 / 16), ?_, ?_⟩
    · rintro ((h | h) | (h | h))
      exacts [hs1 h, h2.1 h, h2.2 h, hband s h]
    · exact (sheet_band hA hl (h1 s)).trans ((sheet_exp_eq hs₀).1 hs2)
  obtain ⟨σ, Z, hσ, hσ0, hZ⟩ := FloerTheory.AbsoluteGrading.exists_section_zeros_subset hU hne
  have hgZ : ∀ q ∈ Z, g q = 0 := fun q hq => (hZ hq).2
  have hZ1 : ↑Z ⊆ offCurves (range ∘ F.lower) (range ∘ w) := fun q hq h => (hZ hq).1 (Or.inl h)
  have hZ2 : ↑Z ⊆ offCurves (range ∘ fun _ : Fin 1 => F.lower i₀)
      (range ∘ fun _ : Fin 1 => F.long) := by
    rintro q hq (h | h)
    · exact hWl q (hZ hq).1 ((hone (F.lower i₀)).le h)
    · exact (hZ hq).1 (Or.inr (Or.inl ((hone F.long).le h)))
  have hex : ∀ {c : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ) := fun hc =>
    hc.contMDiff.comp contMDiff_circleExp
  have e1 := four_mul_eulerMeasure_of_continuousAt ha hb hab
    (fun i => hex (F.lower_isSmoothEmbedding i)) (fun i => hex (hs i)) hGc hσ hσ0 hZ1
    (fun q hq => (turnDomain_eventuallyEq h0 fun h =>
      (hZ hq).1 (Or.inr (Or.inr h))).eq_of_nhds.trans (hgZ q hq))
    hN fun θ h => hM θ fun hm => h (mem_iUnion.2 ⟨i₀, hm⟩)
  have e2 := four_mul_eulerMeasure_of_continuousAt ha' hb'
    (fun _ _ s t h => absurd ⟨s, h⟩ (hA.long_notMem t))
    (fun _ => hex (F.lower_isSmoothEmbedding i₀)) (fun _ => hex F.isRadius.isSmoothEmbedding)
    (i := 0) (j := 0) hgc hσ hσ0 hZ2 hgZ (fun θ h => hN' θ fun hm => h ((hone F.long).ge hm))
    fun θ h => hM' θ fun hm => h ((hone (F.lower i₀)).ge hm)
  have e3 := circleTurning_wound_self (F := F) hh h0 hσ fun p hp =>
    hσ0 p fun hq => (hZ hq).1 (Or.inr hp)
  -- the two halves
  have hopen : ∀ a b : ℝ, IsOpen {p : S | ∃ s ∈ Ioo a b, A p = Circle.exp s} := fun a b => by
    convert (Circle.isCoveringMap_exp.isOpenMap _ (isOpen_Ioo (a := a) (b := b))).preimage
      A.continuous using 1
    ext p
    exact exists_congr fun s => and_congr_right fun _ => eq_comm
  have hdisj : Disjoint {p : S | ∃ s ∈ Ioo (F.s₀ - 2 * π) 0, A p = Circle.exp s}
      {p : S | ∃ s ∈ Ioo 0 F.s₀, A p = Circle.exp s} :=
    disjoint_left.2 fun p ⟨s, hs, h⟩ ⟨r, hr, h'⟩ => by
      have h1 := (sheet_exp_eq hs₀).2 hs
      rw [← h, h', (sheet_exp_eq hs₀).1 hr] at h1
      exact zero_ne_one h1
  have hcover : {p : S | ∃ s ∈ Ioo (F.s₀ - 2 * π) 0, A p = Circle.exp s} ∪
      {p : S | ∃ s ∈ Ioo 0 F.s₀, A p = Circle.exp s} =
      offCurves (range ∘ fun _ : Fin 1 => F.lower i₀) (range ∘ fun _ : Fin 1 => F.long) := by
    have hoff : ∀ p, p ∈ offCurves (range ∘ fun _ : Fin 1 => F.lower i₀)
        (range ∘ fun _ : Fin 1 => F.long) ↔ A p ≠ 1 ∧ A p ≠ Circle.exp F.s₀ := fun p => by
      rw [Ne, Ne, hA.eq_one_iff, hl, ← not_or]
      exact not_congr (or_congr (hone (F.lower i₀) ▸ Iff.rfl) (hone F.long ▸ Iff.rfl))
    have hne : ∀ s ∈ Ioo (F.s₀ - 2 * π) F.s₀, s ≠ 0 →
        Circle.exp s ≠ 1 ∧ Circle.exp s ≠ Circle.exp F.s₀ := fun s hs h0' => by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h
        exact hturn s h0' (abs_lt.2 ⟨by linarith [hs.1, hs₀.1], by linarith [hs.2, hs₀.2]⟩) k hk
      · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
        exact hturn (s - F.s₀) (sub_ne_zero.2 hs.2.ne)
          (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2, Real.two_pi_pos]⟩) k (by linarith)
    ext p
    rw [hoff]
    constructor
    · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩) <;> rw [h]
      exacts [hne s ⟨hs.1, hs.2.trans hs₀.1⟩ hs.2.ne,
        hne s ⟨by linarith [hs.1, hs₀.2], hs.2⟩ hs.1.ne']
    · rintro ⟨h1, h2⟩
      obtain ⟨r, hr⟩ := Circle.exp_surjective (A p)
      obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos r (F.s₀ - 2 * π)
      have hs : Circle.exp (r + m • (2 * π)) = A p := by
        rw [← hr]
        exact Circle.exp_eq_exp.2 ⟨m, by simp⟩
      rw [sub_add_cancel] at hm
      rcases lt_trichotomy (r + m • (2 * π)) 0 with h | h | h
      · exact Or.inl ⟨_, ⟨hm.1, h⟩, hs.symm⟩
      · exact absurd (by rw [← hs, h, Circle.exp_zero]) h1
      · exact Or.inr ⟨_, ⟨h, hm.2.lt_of_ne fun h' => h2 (by rw [← hs, h'])⟩, hs.symm⟩
  have e4 := two_mul_eulerMeasure_half ha' hb' hdis (fun _ => hex (F.lower_isSmoothEmbedding i₀))
    (fun _ => hex F.isRadius.isSmoothEmbedding) (hopen _ _) (hopen _ _) hdisj hcover e.symm
  rw [← eulerMeasure_congr (f := g)] at e4
  · rw [e3, hMM, hNN, ← e2] at e1
    linarith
  · intro p hp
    rcases hcover.ge hp with h | h
    · obtain ⟨s, hs, h'⟩ := id h
      rw [indicator_of_mem h, hg]
      simp only [h', (sheet_exp_eq hs₀).2 hs, Pi.one_apply]
    · obtain ⟨s, hs, h'⟩ := id h
      rw [indicator_of_notMem (disjoint_right.1 hdisj h), hg]
      simp only [h', (sheet_exp_eq hs₀).1 hs]

end FurtherNotions.SteinFillable
