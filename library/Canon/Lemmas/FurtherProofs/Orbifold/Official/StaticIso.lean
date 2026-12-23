/-
Isomorphisms of bifold bundles which do not depend on the time far out on the ends.
-/
import Canon.Lemmas.TopologicalTheories.Excision.EndOperators
import Canon.Lemmas.FurtherProofs.KuperbergFramed.RotorLift
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ExtendedUnits

/-!
# Static isomorphisms

Let two bundles over a bifold with cylindrical ends be pulled back from the slices on the ends.  An
isomorphism of them may depend on the time there.  Its slices at different times differ by rotations
of the fibres which have unit quaternions over them, as the times form an interval.  So after a
gauge transformation of determinant one the isomorphism does not depend on the time far out.

## Main results

* `FurtherProofs.Orbifold.Official.IsPiece.isBundleIso_slice`,
  `FurtherProofs.Orbifold.Official.IsPiece.carries_slicePart`,
  `FurtherProofs.Orbifold.Official.IsPiece.exists_isUnitSection`: slices of isomorphisms.
* `FurtherProofs.Orbifold.Official.BifoldEnds.exists_static`: static isomorphisms.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb
open InstantonWeb.FlatModel (liftsRotation_one)
open FarTopology.Excision.CircleModel (eq_or_neg_of_lifts)
open FarTopology.Excision.EndOperators (pderiv_succ)
open FarTopology.Excision.FrameHolonomy (isRotation_star mul_star_of_isRotation)
open FarTopology.Excision.ParallelFrame
open GaugeAnalysis (contDiffAt_of_liftsRotation isRotation_mul)
open GaugeAnalysis.BifoldConnection (contDiff_star)
open FurtherProofs.InstantonKnot.Official (liftsRotation_quaternionTurn quaternionTurn)
open FurtherProofs.KuperbergFramed (exists_lift_rotor imag_injective imag_rotor rotor)

noncomputable section

namespace FurtherProofs.Orbifold.Official

/-! ### Lifts -/

/-- Smooth rotations over a convex set have smooth unit quaternions over them. -/
private theorem exists_contDiffOn_lifts {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {O : Set X} (hO : IsOpen O) (hc : Convex ℝ O) {R : X → End3} (hR : ContDiffOn ℝ ∞ R O)
    (hr : ∀ x ∈ O, IsRotation (R x)) :
    ∃ q : X → ℍ[ℝ], ContDiffOn ℝ ∞ q O ∧ ∀ x ∈ O, LiftsRotation (q x) (R x) := by
  classical
  rcases O.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, contDiffOn_const, fun x hx => hx.elim⟩
  have := hc.contractibleSpace hne
  have := hO.locallyPathConnectedSpace
  obtain ⟨q, hq, hq'⟩ := exists_lift_rotor (R := O.domRestrict R) hR.continuousOn.domRestrict
    fun x => by
      obtain ⟨q, hq⟩ := exists_lifts (hr x x.2)
      exact ⟨q, by rw [Quaternion.normSq_eq_norm_mul_self, hq.1, one_mul],
        ContinuousLinearMap.ext fun v => imag_injective ((hq.2 v).trans (imag_rotor q v).symm)⟩
  let p (x : X) : ℍ[ℝ] := if h : x ∈ O then q ⟨x, h⟩ else 0
  have hp (x : O) : p x = q x := dif_pos x.2
  have h1 (x) (hx : x ∈ O) : LiftsRotation (p x) (R x) := by
    obtain ⟨h1, h2⟩ := hq' ⟨x, hx⟩
    rw [hp ⟨x, hx⟩]
    refine ⟨?_, fun v => ?_⟩
    · rw [Quaternion.normSq_eq_norm_mul_self] at h1
      nlinarith [norm_nonneg (q ⟨x, hx⟩)]
    · rw [show R x = rotor (q ⟨x, hx⟩) from h2]
      exact imag_rotor _ v
  have h2 : ContinuousOn p O :=
    continuousOn_iff_continuous_domRestrict.2 (hq.congr fun x => (hp x).symm)
  exact ⟨p, fun x hx => (contDiffAt_of_liftsRotation (h2.continuousAt (hO.mem_nhds hx))
    (hR.contDiffAt (hO.mem_nhds hx)) (eventually_of_mem (hO.mem_nhds hx) h1)).contDiffWithinAt, h1⟩

/-! ### Product pieces -/

section Piece

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {K : Set W}
  {A : BifoldAtlas 4 I W K} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] {S : Set M} {A' : BifoldAtlas 3 J M S} {g : BifoldMetric A}
  {g' : BifoldMetric A'} {T : Set ℝ} {c : ℝ × M → W} {k : A'.Index → A.Index}
  {P P' : BifoldBundle A} {Q Q' : BifoldBundle A'} (h : IsPiece g g' T c k)
  (hP : IsPullBack P Q T k) (hP' : IsPullBack P' Q' T k) {τ : FrameZeroForm A}
  (hτ : P.IsBundleIso P' τ) {t₀ : ℝ} (ht₀ : t₀ ∈ T)

include h in
/-- The regular points of a piece. -/
private theorem IsPiece.isRegularPoint_timeCons {i : A'.Index} {x : Coord 3}
    (hx : A'.IsRegularPoint i x) {t : ℝ} (ht : t ∈ T) : A.IsRegularPoint (k i) (timeCons t x) :=
  ⟨h.timeCons_mem ht hx.1, h.isFree_iff.2 hx.2⟩

include h in
/-- Slices of corresponding connections correspond. -/
theorem IsPiece.carries_slicePart {σ : FrameZeroForm A}
    (hσ : ∀ i, ContDiffOn ℝ ∞ (σ i) (A.domain i)) {B B' : FrameOneForm A} (hB : Carries σ B B')
    {t : ℝ} (ht : t ∈ T) :
    Carries (fun i x => σ (k i) (timeCons t x)) (slicePart k B t) (slicePart k B' t) := by
  intro i x hx μ
  have hx' := h.timeCons_mem ht hx
  exact (hB _ _ hx' μ.succ).trans (congrArg _ (pderiv_succ (((hσ _).contDiffAt
    ((A.isOpen_domain _).mem_nhds hx')).differentiableAt (by simp)) μ))

include h hP hP' hτ

/-- An isomorphism on a piece at one time. -/
private theorem IsPiece.mul_slice {i j : A'.Index} {x y : Coord 3} (hx : A'.IsRegularPoint i x)
    (hy : A'.IsRegularPoint j y) (e : A'.chart i x = A'.chart j y) {t : ℝ} (ht : t ∈ T) :
    Q'.transition i j x y * τ (k i) (timeCons t x) =
      τ (k j) (timeCons t y) * Q.transition i j x y := by
  rw [← hP i j x y hx hy e t ht, ← hP' i j x y hx hy e t ht]
  refine hτ.2.2 _ _ _ _ (h.isRegularPoint_timeCons hx ht) (h.isRegularPoint_timeCons hy ht) ?_
  rw [h.chart_timeCons i ht hx.1, h.chart_timeCons j ht hy.1, e]

include ht₀

/-- **Slices of isomorphisms** are isomorphisms. -/
theorem IsPiece.isBundleIso_slice : Q.IsBundleIso Q' fun i x => τ (k i) (timeCons t₀ x) :=
  ⟨fun i => (hτ.1 (k i)).comp (timeEquiv.contDiff.comp
    (contDiff_const.prodMk contDiff_id)).contDiffOn fun _ hx => h.timeCons_mem ht₀ hx,
    fun _ _ hx => hτ.2.1 _ _ (h.timeCons_mem ht₀ hx),
    fun _ _ _ _ hx hy e => h.mul_slice hP hP' hτ hx hy e ht₀⟩

/-- **The slices at other times** differ from that at one time by unit quaternions. -/
private theorem IsPiece.exists_turn (hT : Convex ℝ T) (hA' : ∀ i, Convex ℝ (A'.domain i)) :
    ∃ f : A'.Index → Coord 4 → ℍ[ℝ], (∀ i, ContDiffOn ℝ ∞ (f i) (A.domain (k i))) ∧
      (∀ i, ∀ t ∈ T, ∀ x ∈ A'.domain i, LiftsRotation (f i (timeCons t x))
        (star (τ (k i) (timeCons t x)) * τ (k i) (timeCons t₀ x))) ∧
      (∀ i, ∀ x ∈ A'.domain i, f i (timeCons t₀ x) = 1) ∧
      ∀ {i j x y}, A'.IsRegularPoint i x → A'.IsRegularPoint j y → A'.chart i x = A'.chart j y →
        ∀ t ∈ T, quaternionTurn (Q.transition i j x y) (f i (timeCons t x)) =
          f j (timeCons t y) := by
  have hs : ContDiff ℝ ∞ fun z : Coord 4 => timeCons t₀ (spacePart z) :=
    timeEquiv.contDiff.comp (contDiff_const.prodMk (contDiff_snd.comp timeEquiv.symm.contDiff))
  have hm (i) : MapsTo (fun z => timeCons t₀ (spacePart z)) (A.domain (k i)) (A.domain (k i)) :=
    fun z hz => h.timeCons_mem ht₀ (h.domain_eq i ▸ hz).2
  have hr (i) {z} (hz : z ∈ A.domain (k i)) : IsRotation (τ (k i) z) := hτ.2.1 _ _ hz
  choose q hq hq' using fun i : A'.Index => exists_contDiffOn_lifts (A.isOpen_domain (k i))
    (h.domain_eq i ▸ (hT.prod (hA' i)).linear_preimage timeEquiv.symm.toLinearEquiv.toLinearMap)
    (R := fun z => star (τ (k i) z) * τ (k i) (timeCons t₀ (spacePart z)))
    ((contDiff_star.comp_contDiffOn (hτ.1 (k i))).clm_comp ((hτ.1 (k i)).comp hs.contDiffOn (hm i)))
    fun z hz => isRotation_mul (isRotation_star (hr i hz)) (hr i (hm i hz))
  have h1 (i) {x} (hx : x ∈ A'.domain i) : LiftsRotation (q i (timeCons t₀ x)) 1 := by
    have h1 := hq' i _ (h.timeCons_mem ht₀ hx)
    rwa [show star (τ (k i) (timeCons t₀ x)) * τ (k i) (timeCons t₀ (spacePart (timeCons t₀ x))) =
      1 from (hr i (h.timeCons_mem ht₀ hx)).1] at h1
  have h2 (i) {t} (ht : t ∈ T) {x} (hx : x ∈ A'.domain i) :
      LiftsRotation (q i (timeCons t x) * q i (timeCons t₀ x))
        (star (τ (k i) (timeCons t x)) * τ (k i) (timeCons t₀ x)) := by
    have h2 := lifts_mul (hq' i _ (h.timeCons_mem ht hx)) (h1 i hx)
    rwa [mul_one] at h2
  have h3 (i) {x} (hx : x ∈ A'.domain i) :
      q i (timeCons t₀ x) * q i (timeCons t₀ x) = 1 := by
    rcases eq_or_neg_of_lifts (h1 i hx) liftsRotation_one with e | e <;> simp [e]
  have hc (i) : ContDiffOn ℝ ∞ (fun z => q i z * q i (timeCons t₀ (spacePart z)))
      (A.domain (k i)) := (hq i).mul ((hq i).comp hs.contDiffOn (hm i))
  refine ⟨fun i z => q i z * q i (timeCons t₀ (spacePart z)), hc, fun i t ht x hx => h2 i ht hx,
    fun i x hx => h3 i hx, fun {i j x y} hx hy e t ht => ?_⟩
  beta_reduce
  have hQ := Q.isRotation i j x y hx hy e
  set u : ℝ → ℍ[ℝ] := fun t => quaternionTurn (Q.transition i j x y)
    (q i (timeCons t x) * q i (timeCons t₀ x))
  set v : ℝ → ℍ[ℝ] := fun t => q j (timeCons t y) * q j (timeCons t₀ y)
  have he {t} (ht : t ∈ T) : Q.transition i j x y * star (τ (k i) (timeCons t x)) =
      star (τ (k j) (timeCons t y)) * Q'.transition i j x y := by
    have h4 : star (τ (k j) (timeCons t y)) * (τ (k j) (timeCons t y) * Q.transition i j x y) =
        Q.transition i j x y := by
      rw [← mul_assoc, (hr j (h.timeCons_mem ht hy.1)).1, one_mul]
    rw [← h.mul_slice hP hP' hτ hx hy e ht] at h4
    rw [← h4, mul_assoc, mul_assoc, mul_star_of_isRotation (hr i (h.timeCons_mem ht hx.1)), mul_one]
  have h4 {t} (ht : t ∈ T) : LiftsRotation (u t * star (v t)) 1 := by
    have h4 := liftsRotation_quaternionTurn hQ (h2 i ht hx.1)
    have h5 := congrArg star (he ht₀)
    rw [star_mul, star_star, star_mul, star_star] at h5
    rw [← mul_assoc, he ht, mul_assoc, mul_assoc, h5, ← mul_assoc (Q'.transition i j x y),
      mul_star_of_isRotation (Q'.isRotation i j x y hx hy e), one_mul] at h4
    have h6 := lifts_star (h2 j ht hy.1)
    exact h6.2 ▸ lifts_mul h4 h6.1
  have h5 {i x} (hx : x ∈ A'.domain i) :
      ContinuousOn (fun t => q i (timeCons t x) * q i (timeCons t₀ x)) T :=
    (hc i).continuousOn.comp (g := fun z => q i z * q i (timeCons t₀ (spacePart z)))
      (timeEquiv.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      fun t ht => h.timeCons_mem ht hx
  have h6 := hT.isPreconnected.constant_of_mapsTo (toFinite ({1, -1} : Set ℍ[ℝ])).isDiscrete
    (f := fun t => u t * star (v t)) (((quaternionTurn _).continuous.comp_continuousOn
      (h5 hx.1)).mul (h5 hy.1).star) (fun t ht => eq_or_neg_of_lifts (h4 ht) liftsRotation_one)
      ht ht₀
  have h7 : u t * star (v t) = 1 := by
    rw [show u t * star (v t) = u t₀ * star (v t₀) from h6]
    simp only [u, v, h3 i hx.1, h3 j hy.1, quaternionTurn_apply_one hQ, star_one, mul_one]
  have h8 := (unit_mul_star (h2 j ht hy.1).1).2
  calc u t = u t * star (v t) * v t := by rw [mul_assoc, h8, mul_one]
    _ = v t := by rw [h7, one_mul]

/-- **The slices at two times** differ by rotations with unit quaternions over them. -/
theorem IsPiece.exists_isUnitSection (hT : Convex ℝ T) (hA' : ∀ i, Convex ℝ (A'.domain i)) {t : ℝ}
    (ht : t ∈ T) : ∃ q, IsUnitSection Q q ∧ ∀ i, ∀ x ∈ A'.domain i,
      τ (k i) (timeCons t₀ x) = τ (k i) (timeCons t x) * conjTurn (q i x) := by
  obtain ⟨f, hf, h1, -, h2⟩ := h.exists_turn hP hP' hτ ht₀ hT hA'
  refine ⟨fun i x => f i (timeCons t x), ⟨fun i => (hf i).comp (timeEquiv.contDiff.comp
    (contDiff_const.prodMk contDiff_id)).contDiffOn fun _ hx => h.timeCons_mem ht hx,
      fun hx => (h1 _ t ht _ hx).1, fun hx hy e => h2 hx hy e t ht⟩, fun i x hx => ?_⟩
  have h3 := h1 i t ht x hx
  rw [eq_of_lifts (liftsRotation_conjTurn h3.1) h3, ← mul_assoc,
    mul_star_of_isRotation (hτ.2.1 _ _ (h.timeCons_mem ht hx)), one_mul]

end Piece

/-! ### Bifolds with ends -/

/-- A smooth change of the time on an end which replaces its first part by one time. -/
private theorem exists_lateTime {ε ρ r t₀ : ℝ} (ht₀ : ρ < ε * t₀) (hr : 0 < r) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, ρ < ε * χ t) ∧
      (∀ t, ε * t < ρ + r / 2 → χ t = t₀) ∧ ∀ t, ρ + r ≤ ε * t → χ t = t := by
  let s (t : ℝ) : ℝ := Real.smoothTransition ((ε * t - (ρ + r / 2)) / (r / 2))
  have h0 (t) (ht : ε * t ≤ ρ + r / 2) : s t = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (by linarith))
  refine ⟨fun t => t₀ + s t * (t - t₀), ?_, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact contDiff_const.add ((Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)).mul
        (contDiff_id.sub contDiff_const))
  · have h1 : 0 ≤ s t := Real.smoothTransition.nonneg _
    have h2 : s t ≤ 1 := Real.smoothTransition.le_one _
    beta_reduce
    rcases h1.eq_or_lt with h | h
    · rwa [← h, zero_mul, add_zero]
    · have h3 := mul_pos h (show 0 < ε * t - ρ by linarith [not_le.1 (mt (h0 t) h.ne')])
      linear_combination h3 + mul_nonneg (sub_nonneg.2 h2) (sub_pos.2 ht₀).le
  · simp [h0 t ht.le]
  · have h1 : s t = 1 := Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2
      (by linarith))
    simp [h1]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {K : Set W} {A : BifoldAtlas 4 I W K} {κ : Type*} [Finite κ] {g : BifoldMetric A}
  {P P' : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}

/-- **Isomorphisms are static far out on the ends**, up to automorphisms of determinant one.  There
the slices are those at the times `t₀`. -/
theorem BifoldEnds.exists_static (D : BifoldEnds g P N ε ρ) {Q : ∀ e, BifoldBundle (N e).atlas}
    (hQ : ∀ e, IsPullBack P' (Q e) {t | ρ e < ε e * t} (D.index e)) {τ : FrameZeroForm A}
    (hτ : P.IsBundleIso P' τ) {t₀ : κ → ℝ} (ht₀ : ∀ e, ρ e < ε e * t₀ e) {r : ℝ} (hr : 0 < r) :
    ∃ q : A.Index → Coord 4 → ℍ[ℝ], IsUnitSection P q ∧ ∀ e i t, ρ e + r ≤ ε e * t →
      ∀ x ∈ (N e).atlas.domain i, τ (D.index e i) (timeCons t x) *
        conjTurn (q (D.index e i) (timeCons t x)) = τ (D.index e i) (timeCons (t₀ e) x) := by
  have hT (e) : Convex ℝ {t | ρ e < ε e * t} :=
    (convex_Ioi (ρ e)).linear_preimage (LinearMap.mulLeft ℝ (ε e))
  choose f hf hf₁ hf₂ hf₃ using fun e => (D.isPiece e).exists_turn (D.isPullBack e) (hQ e) hτ
    (ht₀ e) (hT e) (N e).convex_domain
  choose χ hχ hχ₁ hχ₂ hχ₃ using fun e => exists_lateTime (ht₀ e) hr
  have hs (e) : ContDiff ℝ ∞ fun z : Coord 4 => timeCons (χ e (z 0)) (spacePart z) :=
    timeEquiv.contDiff.comp (((hχ e).comp (contDiff_fst.comp timeEquiv.symm.contDiff)).prodMk
      (contDiff_snd.comp timeEquiv.symm.contDiff))
  have hm (e i) : MapsTo (fun z => timeCons (χ e (z 0)) (spacePart z)) (A.domain (D.index e i))
      (A.domain (D.index e i)) := fun z hz => (D.isPiece e).timeCons_mem (hχ₁ e _)
        ((D.isPiece e).domain_eq i ▸ hz).2
  have hz (e i) {z} (hz : z ∈ A.domain (D.index e i)) : z 0 ∈ {t | ρ e < ε e * t} ∧
      spacePart z ∈ (N e).atlas.domain i ∧ A.chart (D.index e i) z =
        D.collar e (z 0, (N e).atlas.chart i (spacePart z)) := by
    have h1 := (D.isPiece e).domain_eq i ▸ hz
    exact ⟨h1.1, h1.2, (congrArg _ (timeEquiv.apply_symm_apply z).symm).trans
      ((D.isPiece e).chart_timeCons i h1.1 h1.2)⟩
  let k (a : Σ e, (N e).atlas.Index) : A.Index := D.index a.1 a.2
  let F (a : Σ e, (N e).atlas.Index) (z : Coord 4) : ℍ[ℝ] :=
    f a.1 a.2 (timeCons (χ a.1 (z 0)) (spacePart z))
  have h1 {a b x y} (hx : A.IsRegularPoint (k a) x) (hy : A.IsRegularPoint (k b) y)
      (e : A.chart (k a) x = A.chart (k b) y) :
      quaternionTurn (P.transition (k a) (k b) x y) (F a x) = F b y := by
    obtain ⟨e₁, i⟩ := a
    obtain ⟨e₂, j⟩ := b
    obtain ⟨h1, h2, h3⟩ := hz e₁ i hx.1
    obtain ⟨h4, h5, h6⟩ := hz e₂ j hy.1
    have h7 := h3.symm.trans (e.trans h6)
    obtain rfl : e₁ = e₂ := by_contra fun h =>
      disjoint_left.1 (D.disjoint h) ⟨_, h1, rfl⟩ ⟨_, h4, h7.symm⟩
    have h8 := (D.isPiece e₁).injOn ⟨h1, trivial⟩ ⟨h4, trivial⟩ h7
    have h9 : IsFree ((N e₁).atlas.axes i) (spacePart x) := (D.isPiece e₁).isFree_iff.1 hx.2
    have h10 : IsFree ((N e₁).atlas.axes j) (spacePart y) := (D.isPiece e₁).isFree_iff.1 hy.2
    have h11 := D.isPullBack e₁ i j _ _ ⟨h2, h9⟩ ⟨h5, h10⟩ (congrArg Prod.snd h8) (x 0) h1
    have h12 : timeCons (x 0) (spacePart y) = y :=
      (congrArg (timeCons · (spacePart y)) (congrArg Prod.fst h8)).trans
        (timeEquiv.apply_symm_apply y)
    rw [show timeCons (x 0) (spacePart x) = x from timeEquiv.apply_symm_apply x, h12] at h11
    rw [show P.transition (k ⟨e₁, i⟩) (k ⟨e₁, j⟩) x y = _ from h11]
    refine (hf₃ e₁ ⟨h2, h9⟩ ⟨h5, h10⟩ (congrArg Prod.snd h8) _ (hχ₁ e₁ (x 0))).trans ?_
    exact congrArg (fun t => f e₁ j (timeCons (χ e₁ t) (spacePart y))) (congrArg Prod.fst h8)
  have h2 (a x) (hx : x ∈ A.domain (k a))
      (hC : A.chart (k a) x ∉ ⋃ e, D.collar e '' {p | ρ e + r / 2 ≤ ε e * p.1}) : F a x = 1 := by
    obtain ⟨h1, h2, h3⟩ := hz a.1 a.2 hx
    have h4 : ε a.1 * x 0 < ρ a.1 + r / 2 :=
      not_le.1 fun h => hC (mem_iUnion.2 ⟨a.1, _, h, h3.symm⟩)
    rw [show F a x = f a.1 a.2 (timeCons (χ a.1 (x 0)) (spacePart x)) from rfl, hχ₂ _ _ h4]
    exact hf₂ _ _ _ h2
  have h3 : ⋃ e, D.collar e '' {p | ρ e + r / 2 ≤ ε e * p.1} ⊆
      ⋃ a, A.chart (k a) '' A.domain (k a) := by
    refine iUnion_subset fun e => ?_
    rintro _ ⟨⟨t, m⟩, ht, rfl⟩
    obtain ⟨i, x, hx, rfl⟩ := (N e).atlas.exists_chart m
    have ht' : t ∈ {t | ρ e < ε e * t} := (show ρ e < ρ e + r / 2 by linarith).trans_le ht
    exact mem_iUnion.2 ⟨⟨e, i⟩, timeCons t x, (D.isPiece e).timeCons_mem ht' hx,
      (D.isPiece e).chart_timeCons i ht' hx⟩
  obtain ⟨q, hq, hq'⟩ := exists_isUnitSection_eq (P := P) (k := k) (f := F)
    (fun a => (hf a.1 a.2).comp (hs a.1).contDiffOn (hm a.1 a.2)) h1
    (fun a z hz' => (hf₁ a.1 a.2 _ (hχ₁ a.1 _) _ (hz a.1 a.2 hz').2.1).1)
    (isClosed_iUnion_of_finite fun e => D.isClosed e (by linarith)) h2 h3
  refine ⟨q, hq, fun e i t ht x hx => ?_⟩
  have ht' : t ∈ {t | ρ e < ε e * t} := (show ρ e < ρ e + r by linarith).trans_le ht
  have h4 := (D.isPiece e).timeCons_mem ht' hx
  have h5 : q (D.index e i) (timeCons t x) = f e i (timeCons t x) :=
    (hq' ⟨e, i⟩ _ h4).trans (congrArg (fun t => f e i (timeCons t x)) (hχ₃ e t ht))
  have h6 := hf₁ e i t ht' x hx
  rw [h5, eq_of_lifts (liftsRotation_conjTurn h6.1) h6, ← mul_assoc,
    mul_star_of_isRotation (hτ.2.1 _ _ h4), one_mul]

end FurtherProofs.Orbifold.Official
