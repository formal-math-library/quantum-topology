/-
Stars cut short and carried along by coordinate maps.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.Stars

/-!
# Stars cut short and carried along by coordinate maps

The arcs of a star of framed arcs can be cut short, and a coordinate map carries a star to one of
the image.  So being a web near a point does not depend on coordinates.

## Main definitions

* `FurtherTheorems.SLnInjective.IsOpenChart`: a map that is a diffeomorphism of an open set onto an
  open set.
* `FurtherTheorems.SLnInjective.Star.shrink`: a star with shorter arcs.
* `FurtherTheorems.SLnInjective.Star.image`: the image of a star.

## Main results

* `FurtherTheorems.SLnInjective.IsInnerWebAt.image`: the image of a web near a point.
* `FurtherTheorems.SLnInjective.isInnerWebAt_of_strand`: a strand is a web near its points.
-/

open Set Filter Skein
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

section AgreeNear

variable {A B C : Set (TangentPair J N)} {p : N}

theorem AgreeNear.refl (A : Set (TangentPair J N)) (p : N) : AgreeNear A A p :=
  Eventually.of_forall fun _ _ _ => Iff.rfl

theorem AgreeNear.symm (h : AgreeNear A B p) : AgreeNear B A p :=
  Eventually.mono h fun _ hq x hx => (hq x hx).symm

theorem AgreeNear.trans (h : AgreeNear A B p) (h' : AgreeNear B C p) : AgreeNear A C p := by
  filter_upwards [h, h'] with q hq hq' x hx
  exact (hq x hx).trans (hq' x hx)

/-- Sets with the same pairs over a neighbourhood of a point agree near it. -/
theorem AgreeNear.of_inter_eq {U : Set N} (hU : U ∈ 𝓝 p)
    (h : A ∩ pairsOver U = B ∩ pairsOver U) : AgreeNear A B p := by
  filter_upwards [hU] with q hq x hx
  have hx' : x.1 ∈ U := hx ▸ hq
  exact ⟨fun hA => (h.subset ⟨hA, hx'⟩).1, fun hB => (h.superset ⟨hB, hx'⟩).1⟩

end AgreeNear

variable [IsManifold J ∞ N] {A B : Set (TangentPair J N)} {p : N} {n : ℕ} {V V' : Set N}

/-- A star of a set is one of every set that agrees with it near the centre. -/
def Star.congr (s : Star A p) (h : AgreeNear A B p) : Star B p :=
  { s with near := h.symm.trans s.near }

theorem IsInnerWebAt.congr (hA : IsInnerWebAt A n V p) (h : AgreeNear A B p)
    (hV : p ∈ V ↔ p ∈ V') : IsInnerWebAt B n V' p := by
  obtain ⟨s, hs⟩ := hA
  refine ⟨s.congr h, ?_⟩
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨fun h3 => h1 (hV.2 h3), ⟨h2.bijective, h2.smooth⟩⟩
  · exact Or.inr ⟨hV.1 h1, ⟨h2.num_eq, h2.side_eq, h2.direction⟩⟩

section Shrink

/-- The end of an arc is the end of its part there. -/
theorem affineTime_endTime (b : Bool) (δ : ℝ) :
    affineTime (endLo b δ) (endHi b δ) (endTime b) = endTime b := by
  cases b <;> simp [affineTime, endLo, endHi, endTime]

theorem affineTime_mem {lo hi t : ℝ} (h : lo < hi) (ht : t ∈ Icc (0 : ℝ) 1) :
    affineTime lo hi t ∈ Icc lo hi :=
  image_affineTime h ▸ mem_image_of_mem _ ht

theorem affineTime_injective {lo hi : ℝ} (h : lo < hi) : Function.Injective (affineTime lo hi) := by
  intro t t' he
  simp only [affineTime, add_right_inj] at he
  exact mul_right_cancel₀ (sub_pos.2 h).ne' he

variable [T2Space N]

/-- A star with its arcs cut to the length `δ` in time. -/
def Star.shrink (s : Star A p) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) : Star A p where
  num := s.num
  side := s.side
  arm k := subArc (s.arm k) (endLo (s.side k) δ) (endHi (s.side k) δ)
  regular k := isRegularCurve_subArc (s.regular k) (endLo_lt_endHi h0) (Icc_endLo_endHi_subset h1)
  proj_end k := by
    unfold subArc
    rw [affineTime_endTime, s.proj_end]
  arm_end k k' := by
    unfold subArc
    rw [affineTime_endTime, affineTime_endTime, s.arm_end k k']
  embedded k k' t ht t' ht' he := by
    have hlt := fun k => endLo_lt_endHi (b := s.side k) h0
    rcases s.embedded k k' _ (Icc_endLo_endHi_subset h1 (affineTime_mem (hlt k) ht)) _
      (Icc_endLo_endHi_subset h1 (affineTime_mem (hlt k') ht')) he with ⟨rfl, h2⟩ | ⟨h2, h3⟩
    · exact Or.inl ⟨rfl, affineTime_injective (hlt k) h2⟩
    · rw [← affineTime_endTime (s.side k) δ] at h2
      rw [← affineTime_endTime (s.side k') δ] at h3
      exact Or.inr ⟨affineTime_injective (hlt k) h2, affineTime_injective (hlt k') h3⟩
  near := by
    have hlt := fun k => endLo_lt_endHi (b := s.side k) h0
    have hsub := fun k => Icc_endLo_endHi_subset (b := s.side k) h1
    set C : Set N := ⋃ k, (fun t => (s.arm k t).proj) ''
      (Icc 0 1 \ {t | |t - endTime (s.side k)| < δ})
    have hC : _root_.IsClosed C := isClosed_iUnion_of_finite fun k =>
      ((isCompact_Icc.of_isClosed_subset (isClosed_Icc.sdiff (isOpen_lt (by fun_prop)
        continuous_const)) sdiff_subset).image_of_continuousOn
        ((s.regular k).1.continuousOn.mono sdiff_subset)).isClosed
    have hpC : p ∉ C := by
      intro hc
      obtain ⟨k, t, ht, he⟩ := mem_iUnion.1 hc
      rcases s.embedded k k t ht.1 _ (endTime_mem_Icc (s.side k)) (he.trans (s.proj_end k).symm)
        with h2 | h2
      · exact ht.2 (by simpa [h2.2] using h0)
      · exact ht.2 (by simpa [h2.1] using h0)
    refine s.near.trans ?_
    filter_upwards [hC.isOpen_compl.mem_nhds hpC] with q hq x hx
    simp only [mem_iUnion]
    refine exists_congr fun k => ?_
    rw [mem_framedPoints_subArc (s.regular k) (hlt k) (hsub k)]
    constructor
    · rintro ⟨t, ht, hxt⟩
      refine ⟨t, mem_Icc_endLo_endHi ht (le_of_lt ?_), hxt⟩
      by_contra hne
      obtain ⟨a, b, c, -, -, rfl⟩ := hxt
      exact hq (mem_iUnion.2 ⟨k, t, ⟨ht, hne⟩, hx⟩)
    · rintro ⟨t, ht, hxt⟩
      exact ⟨t, hsub k ht, hxt⟩

variable {δ : ℝ} {s : Star A p}

theorem Star.IsJoint.shrink (h : s.IsJoint) (h0 : 0 < δ) (h1 : δ ≤ 1) :
    (s.shrink h0 h1).IsJoint := by
  refine ⟨h.bijective, fun i j hi hj => ?_⟩
  have hi' : s.side i = true := hi
  have hj' : s.side j = false := hj
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ) J ∞ (fun t : ℝ => if δ * t ≤ 0 then (s.arm i (1 + δ * t)).proj
      else (s.arm j (δ * t)).proj) 0 := by
    have hτ : ContDiff ℝ ∞ fun t : ℝ => δ * t := by fun_prop
    refine ContMDiffAt.comp (f := fun t : ℝ => δ * t)
      (g := fun t => if t ≤ 0 then (s.arm i (1 + t)).proj else (s.arm j t).proj) 0 ?_
      hτ.contMDiff.contMDiffAt
    rw [mul_zero]
    exact h.smooth i j hi' hj'
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  have h3 : δ * t ≤ 0 ↔ t ≤ 0 :=
    ⟨fun h => nonpos_of_mul_nonpos_right h h0, fun h => mul_nonpos_of_nonneg_of_nonpos h0.le h⟩
  simp only [h3]
  show (if t ≤ 0 then (subArc (s.arm i) (endLo (s.side i) δ) (endHi (s.side i) δ) (1 + t)).proj
    else (subArc (s.arm j) (endLo (s.side j) δ) (endHi (s.side j) δ) t).proj) = _
  rw [hi', hj']
  simp only [subArc, affineTime, endLo, endHi, if_true, Bool.false_eq_true, if_false]
  ring_nf

omit [IsManifold J ∞ N] [T2Space N] in
/-- The velocity of a part of an arc at its end. -/
theorem curveVelocity_subArc_endTime {F : ℝ → TangentBundle J N} {b : Bool}
    (hF : ContMDiffOn 𝓘(ℝ, ℝ) J ∞ (fun t => (F t).proj) (Icc 0 1)) (h0 : 0 < δ) (h1 : δ ≤ 1) :
    @Eq E (curveVelocity (subArc F (endLo b δ) (endHi b δ)) (Icc 0 1) (endTime b))
      (δ • (show E from curveVelocity F (Icc 0 1) (endTime b))) := by
  have h2 := curveVelocity_comp_affine (F := F) (endLo_lt_endHi (b := b) h0)
    (endTime_mem_Icc b) (Icc_endLo_endHi_subset h1)
    ((hF _ (by rw [affineTime_endTime]; exact endTime_mem_Icc _)).mdifferentiableWithinAt (by simp))
  have h3 : endHi b δ - endLo b δ = δ := by
    cases b <;> simp [endLo, endHi]
  rw [h3, affineTime_endTime] at h2
  exact h2

theorem Star.velocity_shrink (h0 : 0 < δ) (h1 : δ ≤ 1) (k : Fin s.num) :
    (s.shrink h0 h1).velocity k = δ • s.velocity k :=
  curveVelocity_subArc_endTime (s.regular k).1 h0 h1

theorem Star.framing_shrink (h0 : 0 < δ) (h1 : δ ≤ 1) (k : Fin s.num) :
    (s.shrink h0 h1).framing k = s.framing k := by
  show (show E from (s.arm k (affineTime (endLo (s.side k) δ) (endHi (s.side k) δ)
    (endTime (s.side k)))).2) = _
  rw [affineTime_endTime]
  rfl

theorem Star.IsVertex.shrink (h : s.IsVertex n) (h0 : 0 < δ) (h1 : δ ≤ 1) :
    (s.shrink h0 h1).IsVertex n := by
  refine ⟨h.num_eq, h.side_eq, fun k k' hk a r ha he => ?_⟩
  have he' : δ • s.velocity k = a • δ • s.velocity k' + r • s.framing k' :=
    (s.velocity_shrink h0 h1 k).symm.trans (he.trans (congrArg₂ (fun v f : E => a • v + r • f)
      (s.velocity_shrink h0 h1 k') (s.framing_shrink h0 h1 k')))
  refine h.direction k k' hk a (r / δ) ha ?_
  rw [← inv_smul_smul₀ h0.ne' (s.velocity k), he', smul_add, smul_comm, inv_smul_smul₀ h0.ne',
    smul_smul, inv_mul_eq_div]

end Shrink

section Strand

variable {F : ℝ → TangentBundle J N} {s : Set ℝ} {t₀ ρ : ℝ}

/-- The star of a strand at one of its points. -/
def strandStar (hρ : 0 < ρ) (hF : IsRegularCurve F s) (hsub : Icc (t₀ - ρ) (t₀ + ρ) ⊆ s)
    (hinj : InjOn (fun t => (F t).proj) (Icc (t₀ - ρ) (t₀ + ρ)))
    (hA : AgreeNear A {x | ∃ t ∈ Icc (t₀ - ρ) (t₀ + ρ), x ∈ framedPointsAt F s t} (F t₀).proj) :
    Star A (F t₀).proj where
  num := 2
  side := ![true, false]
  arm := ![subArc F (t₀ - ρ) t₀, subArc F t₀ (t₀ + ρ)]
  regular k := by
    have h1 := isRegularCurve_subArc hF (show t₀ - ρ < t₀ by linarith)
      ((Icc_subset_Icc_right (by linarith)).trans hsub)
    have h2 := isRegularCurve_subArc hF (show t₀ < t₀ + ρ by linarith)
      ((Icc_subset_Icc_left (by linarith)).trans hsub)
    fin_cases k
    · exact h1
    · exact h2
  proj_end k := by fin_cases k <;> simp [subArc, affineTime, endTime]
  arm_end k k' := by fin_cases k <;> fin_cases k' <;> simp [subArc, affineTime, endTime]
  embedded k k' t ht t' ht' he := by
    have h0 : ∀ t ∈ Icc (0 : ℝ) 1, affineTime (t₀ - ρ) t₀ t ∈ Icc (t₀ - ρ) (t₀ + ρ) := fun t ht =>
      Icc_subset_Icc_right (by linarith) (affineTime_mem (by linarith) ht)
    have h1 : ∀ t ∈ Icc (0 : ℝ) 1, affineTime t₀ (t₀ + ρ) t ∈ Icc (t₀ - ρ) (t₀ + ρ) := fun t ht =>
      Icc_subset_Icc_left (by linarith) (affineTime_mem (by linarith) ht)
    fin_cases k <;> fin_cases k'
    · exact Or.inl ⟨rfl, affineTime_injective (by linarith) (hinj (h0 t ht) (h0 t' ht') he)⟩
    · have h2 := hinj (h0 t ht) (h1 t' ht') he
      simp only [affineTime] at h2
      have h3 : t = 1 + t' := mul_right_cancel₀ hρ.ne' (by linarith)
      exact Or.inr ⟨show t = 1 by linarith [ht.2, ht'.1], show t' = 0 by linarith [ht.2, ht'.1]⟩
    · have h2 := hinj (h1 t ht) (h0 t' ht') he
      simp only [affineTime] at h2
      have h3 : t' = 1 + t := mul_right_cancel₀ hρ.ne' (by linarith)
      exact Or.inr ⟨show t = 0 by linarith [ht'.2, ht.1], show t' = 1 by linarith [ht'.2, ht.1]⟩
    · exact Or.inl ⟨rfl, affineTime_injective (by linarith) (hinj (h1 t ht) (h1 t' ht') he)⟩
  near := by
    refine hA.trans (Eventually.of_forall fun q x _ => ?_)
    simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mem_framedPoints_subArc hF (by linarith) ((Icc_subset_Icc_right (by linarith)).trans hsub),
      mem_framedPoints_subArc hF (by linarith) ((Icc_subset_Icc_left (by linarith)).trans hsub),
      ← exists_or]
    refine exists_congr fun t => ?_
    rw [← or_and_right, ← mem_union, Icc_union_Icc_eq_Icc (by linarith) (by linarith)]

theorem isJoint_strandStar (hρ : 0 < ρ) (hF : IsRegularCurve F s)
    (hsub : Icc (t₀ - ρ) (t₀ + ρ) ⊆ s)
    (hinj : InjOn (fun t => (F t).proj) (Icc (t₀ - ρ) (t₀ + ρ)))
    (hA : AgreeNear A {x | ∃ t ∈ Icc (t₀ - ρ) (t₀ + ρ), x ∈ framedPointsAt F s t} (F t₀).proj) :
    (strandStar hρ hF hsub hinj hA).IsJoint := by
  have h1 : ∀ k k' : Fin 2, ![true, false] k = ![true, false] k' → k = k' := by decide
  have h2 : ∀ b, ∃ k : Fin 2, ![true, false] k = b := by decide
  refine ⟨⟨h1, h2⟩, fun i j hi hj => ?_⟩
  obtain rfl : i = (0 : Fin 2) := h1 i 0 hi
  obtain rfl : j = (1 : Fin 2) := h1 j 1 hj
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ) J ∞ (fun t : ℝ => (F (t₀ + t * ρ)).proj) 0 := by
    have hτ : ContDiff ℝ ∞ fun t : ℝ => t₀ + t * ρ := by fun_prop
    refine ContMDiffAt.comp (f := fun t : ℝ => t₀ + t * ρ) (g := fun t => (F t).proj) 0 ?_
      hτ.contMDiff.contMDiffAt
    rw [zero_mul, add_zero]
    exact hF.1.contMDiffAt (mem_of_superset (Icc_mem_nhds (by linarith) (by linarith)) hsub)
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show (if t ≤ 0 then (F (affineTime (t₀ - ρ) t₀ (1 + t))).proj
    else (F (affineTime t₀ (t₀ + ρ) t)).proj) = (F (t₀ + t * ρ)).proj
  split_ifs <;> simp only [affineTime] <;> congr 2 <;> ring

/-- **A strand is a web near each of its inner points.** -/
theorem isInnerWebAt_of_strand (hρ : 0 < ρ) (hF : IsRegularCurve F s)
    (hsub : Icc (t₀ - ρ) (t₀ + ρ) ⊆ s)
    (hinj : InjOn (fun t => (F t).proj) (Icc (t₀ - ρ) (t₀ + ρ)))
    (hA : AgreeNear A {x | ∃ t ∈ Icc (t₀ - ρ) (t₀ + ρ), x ∈ framedPointsAt F s t} (F t₀).proj)
    (hV : (F t₀).proj ∉ V) : IsInnerWebAt A n V (F t₀).proj :=
  ⟨_, Or.inl ⟨hV, isJoint_strandStar hρ hF hsub hinj hA⟩⟩

end Strand

section Image

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'} {N' : Type*} [TopologicalSpace N']
  [ChartedSpace H' N']

variable (J J') in
/-- The map `φ` is a diffeomorphism of the open set `U` onto an open set. -/
structure IsOpenChart (φ : N → N') (U : Set N) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen U
  /-- The map is smooth there. -/
  contMDiffOn : ContMDiffOn J J' ∞ φ U
  /-- It is injective there. -/
  injOn : InjOn φ U
  /-- It is an immersion there. -/
  injective_mfderiv : ∀ q ∈ U, Function.Injective (mfderiv J J' φ q)
  /-- It is open there. -/
  isOpen_image : ∀ O ⊆ U, IsOpen O → IsOpen (φ '' O)

variable {φ : N → N'} {U : Set N} {F : ℝ → TangentBundle J N} {s : Set ℝ}

omit [IsManifold J ∞ N] in
theorem IsOpenChart.mdifferentiableAt (h : IsOpenChart J J' φ U) {q : N} (hq : q ∈ U) :
    MDifferentiableAt J J' φ q :=
  (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hq)).mdifferentiableAt (by simp)

omit [IsManifold J ∞ N] in
/-- The velocity of the image of a framed curve. -/
theorem IsOpenChart.curveVelocity (h : IsOpenChart J J' φ U)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ) J ∞ (fun t => (F t).proj) s) (hs : UniqueDiffOn ℝ s)
    (hU : ∀ t ∈ s, (F t).proj ∈ U) {t : ℝ} (ht : t ∈ s) :
    @Eq E' (Skein.curveVelocity (fun t => tangentMap J J' φ (F t)) s t)
      (mfderiv J J' φ (F t).proj (Skein.curveVelocity F s t)) := by
  have h2 := mfderiv_comp_mfderivWithin t (h.mdifferentiableAt (hU t ht))
    ((hF t ht).mdifferentiableWithinAt (by simp)) (hs t ht).uniqueMDiffWithinAt
  exact congrArg (fun L : ℝ →L[ℝ] E' => L 1) h2

omit [IsManifold J ∞ N] in
/-- The framed points of the image of a framed curve. -/
theorem IsOpenChart.framedPoints (h : IsOpenChart J J' φ U)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ) J ∞ (fun t => (F t).proj) s) (hs : UniqueDiffOn ℝ s)
    (hU : ∀ t ∈ s, (F t).proj ∈ U) :
    Skein.framedPoints (fun t => tangentMap J J' φ (F t)) s =
      tangentPairMap φ '' Skein.framedPoints F s := by
  ext x
  constructor
  · rintro ⟨t, ht, a, b, c, ha, hb, rfl⟩
    exact ⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩,
      tangentPairMap_framed rfl (h.curveVelocity hF hs hU ht) a b c⟩
  · rintro ⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, rfl⟩
    exact ⟨t, ht, a, b, c, ha, hb, tangentPairMap_framed rfl (h.curveVelocity hF hs hU ht) a b c⟩

variable [IsManifold J' ∞ N']

/-- The image of a regular framed curve. -/
theorem IsOpenChart.isRegularCurve (h : IsOpenChart J J' φ U) (hF : IsRegularCurve F s)
    (hs : UniqueDiffOn ℝ s) (hU : ∀ t ∈ s, (F t).proj ∈ U) :
    IsRegularCurve (fun t => tangentMap J J' φ (F t)) s := by
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J' 1 N' := IsManifold.of_le (n := ∞) (by simp)
  refine ⟨h.contMDiffOn.comp hF.1 hU, ?_, fun t ht => ?_⟩
  · have h1 := h.contMDiffOn.continuousOn_tangentMapWithin (by simp) h.isOpen.uniqueMDiffOn
    refine (h1.comp hF.2.1 hU).congr fun t ht => ?_
    exact (tangentMapWithin_eq_tangentMap (h.isOpen.uniqueMDiffOn _ (hU t ht))
      (h.mdifferentiableAt (hU t ht))).symm
  · have h1 := hF.2.2 t ht
    have h2 := h.curveVelocity hF.1 hs hU ht
    have key : ∀ (L : E →L[ℝ] E') (v f : E) (v' f' : E'), Function.Injective L → v' = L v →
        f' = L f → LinearIndependent ℝ ![v, f] → LinearIndependent ℝ ![v', f'] := by
      rintro L v f _ _ hL rfl rfl h3
      rw [LinearIndependent.pair_iff] at h3 ⊢
      intro a b hab
      exact h3 a b (hL (by rw [map_add, map_smul, map_smul, hab, map_zero]))
    exact key _ _ _ _ _ (h.injective_mfderiv _ (hU t ht)) h2 rfl h1

omit [IsManifold J ∞ N] [IsManifold J' ∞ N'] in
/-- The points of a framed curve. -/
theorem exists_of_mem_framedPoints {x : TangentPair J N} (hx : x ∈ Skein.framedPoints F s) :
    ∃ t ∈ s, x.1 = (F t).proj := by
  obtain ⟨t, ht, a, b, c, -, -, rfl⟩ := hx
  exact ⟨t, ht, rfl⟩

/-- The image of a star under a chart whose domain contains its arcs. -/
def Star.image (s : Star A p) (h : IsOpenChart J J' φ U) (hp : p ∈ U)
    (hU : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, (s.arm k t).proj ∈ U) :
    Star (tangentPairMap (J' := J') φ '' (A ∩ pairsOver U)) (φ p) where
  num := s.num
  side := s.side
  arm k t := tangentMap J J' φ (s.arm k t)
  regular k := h.isRegularCurve (s.regular k) uniqueDiffOn_Icc_zero_one (hU k)
  proj_end k := congrArg φ (s.proj_end k)
  arm_end k k' := congrArg _ (s.arm_end k k')
  embedded k k' t ht t' ht' he :=
    s.embedded k k' t ht t' ht' (h.injOn (hU k t ht) (hU k' t' ht') he)
  near := by
    obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 (Filter.Eventually.and s.near
      (h.isOpen.mem_nhds hp))
    filter_upwards [(h.isOpen_image O (fun q hq => (hO q hq).2) hOo).mem_nhds ⟨p, hpO, rfl⟩]
    rintro _ ⟨q, hq, rfl⟩ x hx
    simp only [mem_iUnion, h.framedPoints (s.regular _).1 uniqueDiffOn_Icc_zero_one (hU _)]
    constructor
    · rintro ⟨y, ⟨hyA, hyU⟩, rfl⟩
      have hy : y.1 = q := h.injOn hyU (hO q hq).2 hx
      obtain ⟨k, hk⟩ := mem_iUnion.1 (((hO q hq).1 y hy).1 hyA)
      exact ⟨k, y, hk, rfl⟩
    · rintro ⟨k, y, hy, rfl⟩
      obtain ⟨t, ht, hyt⟩ := exists_of_mem_framedPoints hy
      have hyU : y.1 ∈ U := hyt ▸ hU k t ht
      have hyq : y.1 = q := h.injOn hyU (hO q hq).2 hx
      exact ⟨y, ⟨((hO q hq).1 y hyq).2 (mem_iUnion.2 ⟨k, hy⟩), hyU⟩, rfl⟩

theorem Star.IsJoint.image {s : Star A p} (hs : s.IsJoint) (h : IsOpenChart J J' φ U) (hp : p ∈ U)
    (hU : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, (s.arm k t).proj ∈ U) : (s.image h hp hU).IsJoint := by
  refine ⟨hs.bijective, fun i j hi hj => ?_⟩
  have h1 := hs.smooth i j hi hj
  have h2 : (if (0 : ℝ) ≤ 0 then (s.arm i (1 + 0)).proj else (s.arm j 0).proj) = p := by
    have h3 := s.proj_end i
    rw [show s.side i = true from hi] at h3
    rw [if_pos le_rfl, add_zero]
    exact h3
  have h3 := (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hp))
  rw [← h2] at h3
  refine (h3.comp (0 : ℝ) h1).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show (if t ≤ 0 then φ (s.arm i (1 + t)).proj else φ (s.arm j t).proj) =
    φ (if t ≤ 0 then (s.arm i (1 + t)).proj else (s.arm j t).proj)
  split_ifs <;> rfl

theorem Star.IsVertex.image {s : Star A p} (hs : s.IsVertex n) (h : IsOpenChart J J' φ U)
    (hp : p ∈ U) (hU : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, (s.arm k t).proj ∈ U) :
    (s.image h hp hU).IsVertex n := by
  refine ⟨hs.num_eq, hs.side_eq, fun k k' hk a r ha he => hs.direction k k' hk a r ha ?_⟩
  set L : N → E →L[ℝ] E' := fun q => mfderiv J J' φ q with hL
  have hv : ∀ k : Fin s.num, (s.image h hp hU).velocity k = L p (s.velocity k) := fun k =>
    (h.curveVelocity (s.regular k).1 uniqueDiffOn_Icc_zero_one (hU k)
      (endTime_mem_Icc (s.side k))).trans
      (congrArg (fun q => L q (s.velocity k)) (s.proj_end k))
  have hf : ∀ k : Fin s.num, (s.image h hp hU).framing k = L p (s.framing k) := fun k =>
    congrArg (fun q => L q (s.framing k)) (s.proj_end k)
  have hinj : Function.Injective (L p) := h.injective_mfderiv p hp
  refine hinj ((hv k).symm.trans (he.trans ?_))
  rw [map_add, map_smul, map_smul]
  exact congrArg₂ (fun v f : E' => a • v + r • f) (hv k') (hf k')

variable [T2Space N]

/-- A star can be cut so short that its arcs lie in a given neighbourhood of its centre. -/
theorem Star.exists_shrink (s : Star A p) (hU : U ∈ 𝓝 p) : ∃ (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1),
    ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ((s.shrink h0 h1).arm k t).proj ∈ U := by
  have key : ∀ k, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, |t - endTime (s.side k)| ≤ δ →
      (s.arm k t).proj ∈ U := by
    intro k
    have h1 := (s.regular k).1.continuousOn _ (endTime_mem_Icc (s.side k))
    have h2 : ∀ᶠ t in 𝓝[Icc 0 1] endTime (s.side k), (s.arm k t).proj ∈ U :=
      h1 (show U ∈ 𝓝 (s.arm k (endTime (s.side k))).proj by rwa [s.proj_end k])
    obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
    filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ' t ht htd
    exact h3 ⟨by rw [Metric.mem_ball, Real.dist_eq]; exact htd.trans_lt hδ'.2, ht⟩
  obtain ⟨δ, hδ, h0, h1⟩ := ((eventually_all.2 key).and (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨δ, h0, h1.le, fun k t ht => hδ k _ ?_ (abs_sub_endTime_le (affineTime_mem
    (endLo_lt_endHi h0) ht))⟩
  exact Icc_endLo_endHi_subset h1.le (affineTime_mem (endLo_lt_endHi h0) ht)

/-- **Being a web near an inner point does not depend on coordinates.** -/
theorem IsInnerWebAt.image (hA : IsInnerWebAt A n V p) (h : IsOpenChart J J' φ U) (hp : p ∈ U)
    {B : Set (TangentPair J' N')} (hB : AgreeNear B (tangentPairMap φ '' (A ∩ pairsOver U)) (φ p))
    {V' : Set N'} (hV : p ∈ V ↔ φ p ∈ V') : IsInnerWebAt B n V' (φ p) := by
  obtain ⟨s, hs⟩ := hA
  obtain ⟨δ, h0, h1, hU⟩ := s.exists_shrink (h.isOpen.mem_nhds hp)
  refine IsInnerWebAt.congr (V := V') ⟨(s.shrink h0 h1).image h hp hU, ?_⟩ hB.symm Iff.rfl
  rcases hs with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact Or.inl ⟨fun h4 => h2 (hV.2 h4), (h3.shrink h0 h1).image h hp hU⟩
  · exact Or.inr ⟨hV.1 h2, (h3.shrink h0 h1).image h hp hU⟩

end Image

end FurtherTheorems.SLnInjective
