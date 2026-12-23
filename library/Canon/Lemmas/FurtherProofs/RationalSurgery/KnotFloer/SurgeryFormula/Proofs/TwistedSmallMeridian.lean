/-
The jumps along the twisted curves of a domain that is non-negative off a small support.
-/
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalIdentity
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedLevels
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSmall
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTieJumps

/-!
# No jumps along the twisted curves

A multi-periodic domain that is non-negative in the band of the meridian between the heights
`-5 / 8` and `1 / 4` is zero at the far points, so it does not jump across the lower circles and
its jumps across the two twisted curves are opposite, by the horizontal segment at the height
`-3 / 5`.  Just above the radius of the longitude it is the jump of the second curve.  From the
height `3 / 4` one reaches the height `1 / 2` beside a strand in the zone of the turns, and from
there the height `1 / 4` on a radius that crosses the second curve downwards only, where the
domain is so many times less this jump.  So there is no jump.

## Main results

* `KnotFloer.SurgeryFormula.eq_of_flat`: one value on a connected set without jumps.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_flat_lower`: the lower circles.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.hasJump_zero_curves`: the twisted curves.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.Isotopy (CutFamily crossing otherCuts union_otherCuts exists_cutFamily_of_circles
  CrossesSeparately exists_multiLift mem_otherCuts isClosed_otherCuts)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- **One value on a connected set without jumps.** -/
theorem eq_of_flat {X : Type*} [TopologicalSpace X] {C T : Set X} {f : X → ℤ} (hC : Dense Cᶜ)
    (hT : IsPreconnected T) (h : ∀ x ∈ T, ∃ V ∈ 𝓝 x, ∃ l, ∀ y ∈ V \ C, f y = l) {x y : X}
    (hx : x ∈ T \ C) (hy : y ∈ T \ C) : f x = f y :=
  FloerAnalysis.eq_of_forall_exists_nhds_eq (D := Cᶜ) hT (fun z _ => hC z) h hx hy

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {L : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube L} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {e : ℕ} {cs : Fin e → Circle → S} {Q K C : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S} {p : S}
  {R : Set ℝ}

omit [RiemannSurface S] in
/-- The slots of a fractional system lie off the levels of the lower circles. -/
theorem IsFractionalSystem.slot_off_level {N : ℤ} {Ls : ℤ → ℝ → ℝ}
    (E : IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b η Ls γ) (j : ℤ) (i : Fin (t + 1)) :
    b + slotLevel q ε j ∉ F.level F.μ i := fun h => by
  obtain ⟨k, hk⟩ := E.slots j
  refine (E.gap.level i _ h (2 * k)).not_gt ?_
  rw [show b + slotLevel q ε j - (F.s₀ + ((2 * k : ℤ) : ℝ) * π) =
    b + slotLevel q ε j - k * (2 * π) - F.s₀ by push_cast; ring]
  exact hk

omit [RiemannSurface S] in
/-- The slots of one turn stay a width below the end of their range. -/
theorem slotLevel_add_width_le (hq : 0 < q) (hε : 0 < ε) (j : ℤ) :
    slotLevel q ε j + ε ≤ 2 * π * (j / q : ℤ) + ε * q := by
  rw [slotLevel]
  have : ((j % q : ℤ) : ℝ) + 1 ≤ q := by
    exact_mod_cast Int.emod_lt_of_pos j (by exact_mod_cast hq)
  nlinarith

omit [RiemannSurface S] in
/-- Off the radius of the longitude the band of the meridian meets no core and no member of the
two upper families but that of the meridian. -/
theorem band_notMem_others {s θ : ℝ} (hθ : |θ| < 1) (h0 : θ ≠ 0) :
    F.band F.μ (s, θ) ∉ circleSet F.core ∧
      ∀ k, k ≠ F.μ → F.band F.μ (s, θ) ∉ range (shiftedFamily F φ γ k) ∧
        F.band F.μ (s, θ) ∉ range (fractionalFamily F δ k) := by
  refine ⟨F.band_notMem_core (j := F.μ) (p := (s, θ)) hθ h0, fun k hk =>
    ⟨fun ⟨u, hu⟩ => ?_, fun ⟨u, hu⟩ => ?_⟩⟩ <;> obtain ⟨r, rfl⟩ := Circle.exp_surjective u
  · rw [shiftedFamily_exp φ γ hk] at hu
    exact hk (F.band_disjoint k F.μ _ _
      (((shiftHeight_spec φ).2.2 r).trans_lt (by norm_num)) hθ hu)
  · rw [fractionalFamily_exp δ hk] at hu
    exact hk (F.band_disjoint k F.μ _ _
      ((translateHeight_spec.2.2 r).trans_lt (by norm_num)) hθ hu)

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

omit [RiemannSurface S] in
/-- A little to the right of a slot there is no level of the lower circles. -/
theorem beside_slot_off_level (j : ℤ) {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < ε + c) (i : Fin (t + 1)) :
    b + slotLevel q ε j + d ∉ F.level F.μ i := fun h => by
  obtain ⟨h1, -⟩ := slotLevel_mem D.first.strands.pos D.width_pos j
  have h3 := slotLevel_add_width_le (q := q) (ε := ε) D.first.strands.pos D.width_pos j
  refine (D.first.gap.level i _ h (2 * (j / q))).not_gt ?_
  push_cast
  exact abs_lt.2 ⟨by linarith [D.neg, D.radius_lt, D.first.gap.pos], by linarith [D.neg, D.lt_gap]⟩

omit [RiemannSurface S] in
/-- The radius beside a slot meets in the descent the second curve alone. -/
theorem descent_meets (J : ℤ) {d θ : ℝ} (hd₀ : 0 < d) (hd₁ : d < ε + c)
    (hθ : θ ∈ Icc (1 / 4 : ℝ) (1 / 2)) {i : Fin 4}
    (hi : F.band F.μ (b + slotLevel q ε J + d, θ) ∈ circleSet (families F φ γ δ i)) :
    i = 2 ∧ ∃ j, twistLevel q n m a ε (b + c) j θ = b + slotLevel q ε J + d := by
  have hq := D.first.strands.pos
  have hθ' : |θ| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hθ1 := hθ'.trans_lt (show (3 / 4 : ℝ) < 1 by norm_num)
  obtain ⟨hc₀, hk⟩ := band_notMem_others (F := F) (φ := φ) (γ := γ) (δ := δ)
    (s := b + slotLevel q ε J + d) hθ1 (show θ ≠ 0 by linarith [hθ.1])
  obtain ⟨k, hk'⟩ := mem_iUnion.1 hi
  fin_cases i
  · exact absurd (((F.isRadial F.μ).mem_iff k (_, θ) hθ1).1 hk')
      (D.beside_slot_off_level J hd₀ hd₁ k)
  · exfalso
    change _ ∈ range (shiftedFamily F φ γ k) at hk'
    rcases eq_or_ne k F.μ with rfl | hne
    · rw [shiftedFamily_self] at hk'
      obtain ⟨l, hl⟩ := (D.first.curve.band_mem_middle_iff D.first.strands D.first.frame
        D.first.injective hθ').1 hk'
      rw [turnLevel_of_le (by linarith [hθ.2])] at hl
      rcases lt_trichotomy l J with h | rfl | h
      · linarith [slotLevel_add_le hq D.width_pos D.width_le h, D.width_pos]
      · linarith
      · linarith [slotLevel_add_le hq D.width_pos D.width_le h, D.neg]
    · exact (hk k hne).1 hk'
  · refine ⟨rfl, ?_⟩
    change _ ∈ range (fractionalFamily F δ k) at hk'
    rcases eq_or_ne k F.μ with rfl | hne
    · rw [fractionalFamily_self] at hk'
      obtain ⟨l, hl⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
        D.second.injective hθ').1 hk'
      exact ⟨l, hl.symm⟩
    · exact absurd hk' (hk k hne).2
  · exact absurd hi hc₀

omit [RiemannSurface S] in
/-- The radius beside a slot meets the descending strands inside the descent only. -/
theorem descent_meets_mem (J : ℤ) {d θ : ℝ} (hd₀ : 0 < d) (hd₁ : d < ε + c)
    (hd₂ : d - c + ε * q < π) (hθ : θ ∈ Icc (1 / 4 : ℝ) (1 / 2)) (j : ℤ)
    (hj : twistLevel q n m a ε (b + c) j θ = b + slotLevel q ε J + d) :
    θ ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
  have hq := D.first.strands.pos
  rw [twistLevel, turnLevel_of_le (by linarith [hθ.2])] at hj
  refine ⟨hθ.1.lt_of_ne fun h => ?_, hθ.2.lt_of_ne fun h => ?_⟩
  · subst h
    rw [twistDescent_middle ⟨by norm_num, le_rfl⟩] at hj
    refine slotLevel_sub_ne_odd hq D.width_pos (c := d - c)
      (by rw [abs_of_pos (by linarith [D.neg])]; exact hd₂) j J (-(a + 1 : ℤ)) ?_
    push_cast
    linarith
  · subst h
    rw [twistDescent_of_ge le_rfl] at hj
    have e : slotLevel q ε (j + -(m : ℤ) * q) = slotLevel q ε J + (d - c) := by
      rw [slotLevel_add_mul hq]
      push_cast
      linarith
    rcases lt_trichotomy (j + -(m : ℤ) * q) J with h | h | h
    · linarith [slotLevel_add_le hq D.width_pos D.width_le h, D.neg]
    · rw [h] at e
      linarith [D.neg]
    · linarith [slotLevel_add_le hq D.width_pos D.width_le h]

omit [RiemannSurface S] in
/-- The radius beside a slot meets only finitely many descending strands. -/
theorem finite_descent_meets (J : ℤ) {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < ε + c) :
    {θ | θ ∈ Icc (1 / 4 : ℝ) (1 / 2) ∧
      ∃ j, twistLevel q n m a ε (b + c) j θ = b + slotLevel q ε J + d}.Finite := by
  have hq := D.first.strands.pos
  have hε := D.width_pos
  have hW : StrictMonoOn (twistDescent m a) (Icc (1 / 4) (1 / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_twistDescent.continuous.continuousOn
      fun w hw => by
        rw [interior_Icc] at hw
        exact deriv_twistDescent_pos D.turns_lt (Or.inr hw)
  refine ((Finset.Icc (J - (m + 1) * q) (J + (m + 1) * q)).finite_toSet.biUnion (t := fun j =>
    {θ | θ ∈ Icc (1 / 4 : ℝ) (1 / 2) ∧
      twistLevel q n m a ε (b + c) j θ = b + slotLevel q ε J + d}) fun j _ => ?_).subset
    fun θ hθ => ?_
  · refine Set.Subsingleton.finite fun θ hθ θ' hθ' => hW.injOn hθ.1 hθ'.1 ?_
    have h := hθ.2.trans hθ'.2.symm
    rw [twistLevel, twistLevel, turnLevel_of_le (by linarith [hθ.1.2]),
      turnLevel_of_le (by linarith [hθ'.1.2])] at h
    linarith
  · obtain ⟨hθ, j, hj⟩ := hθ
    refine mem_iUnion₂.2 ⟨j, Finset.mem_Icc.2 ⟨?_, ?_⟩, hθ, hj⟩ <;> by_contra! h
    all_goals
      rw [twistLevel, turnLevel_of_le (by linarith [hθ.2])] at hj
      have hlo := monotone_twistDescent D.turns_lt (show (-(1 / 2) : ℝ) ≤ θ by linarith [hθ.1])
      have hhi := monotone_twistDescent D.turns_lt hθ.2
      rw [twistDescent_of_le le_rfl] at hlo
      rw [twistDescent_of_ge le_rfl] at hhi
      have hs := slotLevel_add_le hq hε D.width_le h
    · rw [show J - ((m : ℤ) + 1) * q = J + -((m : ℤ) + 1) * q by ring,
        slotLevel_add_mul hq] at hs
      push_cast at hs
      nlinarith [D.neg, Real.pi_pos]
    · rw [slotLevel_add_mul hq] at hs
      push_cast at hs
      nlinarith [D.neg, D.width_le, Real.pi_pos]

end IsTwistedSystem

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  (P : IsFarPicture F cs Q K C circ lo hi ch qf z p R) (G : IsFarGap T φT ι F σ (K ∪ C) R η)
  {f : S → ℤ}

include D P G

variable [Nonempty S] (hf : (D.quadruple p (D.base_notMem P G)).IsMultiPeriodicDomain f)

include hf

/-- A multi-periodic domain is constant on the regions of the four families. -/
theorem apply_eq_of_mem_component :
    ∀ u ∈ (⋃ i, circleSet (families F φ γ δ i))ᶜ,
      ∀ v ∈ connectedComponentIn (⋃ i, circleSet (families F φ γ δ i))ᶜ u, f v = f u := by
  have hset : (univ \ ((⋃ k, range ((D.quadruple p (D.base_notMem P G)).curve 0 k)) ∪
      ⋃ j ∈ {j : Fin 4 | j ≠ 0}, ⋃ k, range ((D.quadruple p (D.base_notMem P G)).curve j k))) =
      (⋃ i, circleSet (families F φ γ δ i))ᶜ := by
    ext u
    refine ⟨fun hu hm => ?_, fun hu => ⟨trivial, fun hm => hu ?_⟩⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      rcases eq_or_ne i 0 with rfl | hne
      exacts [hu.2 (Or.inl hi), hu.2 (Or.inr (mem_biUnion hne hi))]
    · rcases hm with hm | hm
      · exact mem_iUnion.2 ⟨0, hm⟩
      · obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hm
        exact mem_iUnion.2 ⟨i, hi⟩
  intro u hu v hv
  exact (hf 0).1 u (hset ▸ hu) v (hset ▸ hv)

/-- Off the families a multi-periodic domain has one value nearby. -/
theorem exists_flat_off {x : S} (hx : x ∉ ⋃ i, circleSet (families F φ γ δ i)) :
    ∃ V ∈ 𝓝 x, ∃ l, ∀ y ∈ V \ ⋃ i, circleSet (families F φ γ δ i), f y = l :=
  ⟨_, HS.eventually_eq_of_components D.isClosed_families (D.apply_eq_of_mem_component P G hf) hx,
    f x, fun _ hy => hy.1⟩

omit hf in
/-- The four families leave a dense set free. -/
theorem dense_compl_families : Dense (⋃ i, circleSet (families F φ γ δ i))ᶜ :=
  (D.quadruple p (D.base_notMem P G)).dense_compl_curves

/-- One jump along a member of a family. -/
theorem exists_hasJump (i : Fin 4) (k : Fin (t + 1)) :
    ∃ N : ℤ, ∀ y, families F φ γ δ i k (Circle.exp y) ∉
        ⋃ j ∈ {j : Fin 4 | j ≠ i}, circleSet (families F φ γ δ j) →
      HasJump f (families F φ γ δ i k) y N := by
  set M := D.quadruple p (D.base_notMem P G)
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  refine exists_hasJump_of_isSplit (D.isCurveFamily i)
    ((toFinite _).isClosed_biUnion fun j _ => isClosed_iUnion_of_finite fun k =>
      (isCompact_range ((D.isCurveFamily j).continuous k)).isClosed) ?_ (hf.isSplit i) k
  rw [inter_iUnion₂]
  exact (toFinite _).biUnion fun l hl => M.finite_inter (Ne.symm hl)

/-- At a point of one family off the others with jump zero the domain has one value nearby. -/
theorem exists_flat_of_hasJump {i : Fin 4} {k : Fin (t + 1)} {y : ℝ}
    (hy : families F φ γ δ i k (Circle.exp y) ∉
      ⋃ j ∈ {j : Fin 4 | j ≠ i}, circleSet (families F φ γ δ j))
    (h : HasJump f (families F φ γ δ i k) y 0) :
    ∃ V ∈ 𝓝 (families F φ γ δ i k (Circle.exp y)), ∃ l,
      ∀ x ∈ V \ ⋃ i, circleSet (families F φ γ δ i), f x = l := by
  obtain ⟨-, l, hl⟩ := HS.exists_eventually_eq_of_hasJump_zero D.isClosed_families
    (D.apply_eq_of_mem_component P G hf) (D.isCurveFamily i)
    ((toFinite _).isClosed_biUnion fun j _ => isClosed_iUnion_of_finite fun k =>
      (isCompact_range ((D.isCurveFamily j).continuous k)).isClosed)
    (subset_iUnion (fun i => circleSet (families F φ γ δ i)) i)
    (fun x hx => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      rcases eq_or_ne j i with rfl | hne
      exacts [Or.inl hj, Or.inr (mem_biUnion hne hj)]) hy h
  exact ⟨_, hl, l, fun x hx => hx.1 hx.2⟩

variable {U : Set S} (hU : IsSmallSupport F (K ∪ C) U)
  (hpos : ∀ u ∉ ⋃ i, circleSet (families F φ γ δ i), u ∉ U → 0 ≤ f u)

include hU hpos

/-- The domain is zero at the far points. -/
theorem apply_far_eq_zero : ∀ u ∈ Q, f u = 0 := fun _ hu =>
  D.eq_zero_on_far P G (D.apply_eq_of_mem_component P G hf) (fun v hv => hpos v (fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact D.far_notMem P G (P.subset hv) i hi)
    (disjoint_right.1 hU.disjoint (Or.inl (P.far.subset (P.subset hv)))))
    (D.sum_eq_zero P G hf) hu

variable [CompactSpace S]

/-- **No jump across the lower circles.** -/
theorem exists_flat_lower {x : S}
    (hx' : x ∉ ⋃ i ∈ {i : Fin 4 | i ≠ 0}, circleSet (families F φ γ δ i)) :
    ∃ V ∈ 𝓝 x, ∃ l, ∀ y ∈ V \ ⋃ i, circleSet (families F φ γ δ i), f y = l := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set M := D.quadruple p (D.base_notMem P G)
  obtain ⟨Gc, hGc, hpaths⟩ := P.paths
  have hfam : ∀ i, ∃ B : CutFamily S (Fin (t + 1)), ∀ k,
      B.curve k = range (families F φ γ δ i k) := fun i =>
    exists_cutFamily_of_circles (c := families F φ γ δ i) (M.curve_isSmoothEmbedding i)
      (M.curve_disjoint i)
  choose B hB using hfam
  set C' : Fin 4 → CutFamily S (Fin (t + 1)) := Function.update B 0 Gc with hC'
  have hcurve : ∀ i k, (C' i).curve k = range (families F φ γ δ i k) := fun i k => by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [hC', update_self]; exact hGc k
    · rw [hC', update_of_ne hi]; exact hB i k
  have hu : ∀ i, (C' i).union = circleSet (families F φ γ δ i) := fun i => iUnion_congr (hcurve i)
  have hother : ∀ i, otherCuts C' i = ⋃ j ∈ {j | j ≠ i}, circleSet (families F φ γ δ j) :=
    fun i => by simp only [otherCuts, hu]
  have hX : CrossesSeparately C' := by
    intro i i' hne x hx
    rw [hu, hu] at hx
    refine ⟨?_, fun j hj hj' hxj => ?_⟩
    · rw [hu, hother]
      exact M.exists_isCrossingChart i ⟨hx.1, mem_iUnion₂.2 ⟨i', hne.symm, hx.2⟩⟩
    · rw [hu] at hxj
      obtain ⟨c₁, h₁⟩ := mem_iUnion.1 hx.1
      obtain ⟨c₂, h₂⟩ := mem_iUnion.1 hx.2
      obtain ⟨c₃, h₃⟩ := mem_iUnion.1 hxj
      exact (M.no_triple_point i i' j hne hj'.symm hj.symm c₁ c₂ c₃).le ⟨⟨h₁, h₂⟩, h₃⟩
  obtain ⟨N, Ll, hL⟩ := exists_multiLift hX (b := range M.w) (φ := f) fun i => by
    rw [hu, hother]
    exact hf i
  have hG0 : C' 0 = Gc := update_self ..
  have hN0 : ∀ k, N 0 k = 0 := fun k =>
    coeff_eq_zero_of_shortPaths hL 0 (Z := circleSet cs) (C := C) (fun u hu' => by
        rw [hu, hother] at hu' ⊢
        exact (hf 0).1 u hu')
      (D.apply_far_eq_zero P G hf hU hpos) (by
        rw [hother]
        simp only [disjoint_iUnion_left]
        exact fun i hi => (D.disjoint_compact P G hi).mono_right subset_union_right)
      (by rw [hu, hG0]; exact hpaths k)
  have hclosed : IsClosed (otherCuts C' 0) := isClosed_otherCuts (F := C') 0
  obtain ⟨g, hg, hge⟩ := exists_continuousOn_lift hL (C := otherCuts C' 0) fun i k hN => by
    rcases eq_or_ne i 0 with rfl | hi
    · exact absurd (hN0 k) hN
    · exact fun y hy => mem_otherCuts.2 ⟨i, hi, mem_iUnion.2 ⟨k, hy⟩⟩
  have hxo : x ∈ (otherCuts C' 0)ᶜ := by rwa [mem_compl_iff, hother]
  refine ⟨_, eventually_eq_of_continuousOn hclosed.isOpen_compl hg hxo, g x, fun y hy => ?_⟩
  rw [← hge y (by simp only [hu]; exact hy.2)]
  exact hy.1

omit [CompactSpace S] hU hpos in
/-- One coefficient on each of the two twisted curves. -/
theorem exists_hasJump_curves : ∃ k₁ k₂ : ℤ,
    (∀ y, γ (Circle.exp y) ∉ circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪
        circleSet F.core → HasJump f γ y k₁) ∧
      ∀ y, δ (Circle.exp y) ∉ circleSet F.lower ∪ circleSet (shiftedFamily F φ γ) ∪
        circleSet F.core → HasJump f δ y k₂ := by
  obtain ⟨k₁, hk₁⟩ := D.exists_hasJump P G hf 1 F.μ
  obtain ⟨k₂, hk₂⟩ := D.exists_hasJump P G hf 2 F.μ
  refine ⟨k₁, k₂, fun y hy => ?_, fun y hy => ?_⟩
  · have e : families F φ γ δ 1 F.μ = γ := shiftedFamily_self φ γ
    refine e ▸ hk₁ y (fun hm => hy ?_)
    obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
    rw [e] at hm
    fin_cases j
    exacts [Or.inl (Or.inl hm), absurd rfl hj, Or.inl (Or.inr hm), Or.inr hm]
  · have e : families F φ γ δ 2 F.μ = δ := fractionalFamily_self δ
    refine e ▸ hk₂ y (fun hm => hy ?_)
    obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
    rw [e] at hm
    fin_cases j
    exacts [Or.inl (Or.inl hm), Or.inl (Or.inr hm), absurd rfl hj, Or.inr hm]

variable {k₁ k₂ : ℤ}
  (hjγ : ∀ y, γ (Circle.exp y) ∉ circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪
    circleSet F.core → HasJump f γ y k₁)
  (hjδ : ∀ y, δ (Circle.exp y) ∉ circleSet F.lower ∪ circleSet (shiftedFamily F φ γ) ∪
    circleSet F.core → HasJump f δ y k₂)

include hjγ hjδ

omit [CompactSpace S] in
/-- **The horizontal segment**: the jumps of the two curves are opposite, and the second one is
not negative. -/
theorem jump_add_eq_zero : k₁ = -k₂ ∧ 0 ≤ k₂ := by
  have hconst := D.apply_eq_of_mem_component P G hf
  have hfar := D.apply_far_eq_zero P G hf hU hpos
  have hq := D.first.strands.pos
  have hε := D.width_pos
  have hεq : 0 ≤ ε * q := mul_nonneg hε.le (Nat.cast_nonneg q)
  have hcc : ∀ (y : ℝ) (k : ℤ), crossCount y 0 ((k : ℝ) * (2 * π)) = k := fun y k => by
    simpa using DomainDetermines.crossCount_add_int_mul y 0 k
  set top := (b + ε * q + min (F.s₀ + η) (F.s₀ + π)) / 2 with htop
  have htop' : b + ε * q < top ∧ top < F.s₀ + η ∧ top < F.s₀ + π := by
    have h1 := lt_min D.lt_gap D.lt_half
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith [min_le_left (F.s₀ + η) (F.s₀ + π), min_le_right (F.s₀ + η) (F.s₀ + π)]
  have hθm : (-(3 / 5) : ℝ) ∈ Icc (-(3 / 4)) (-(1 / 2)) := ⟨by norm_num, by norm_num⟩
  have hθ : |(-(3 / 5) : ℝ)| < 3 / 4 := by norm_num
  have hr : ∀ r : Fin q, 0 ≤ ε * (r : ℕ) := fun r => mul_nonneg hε.le (Nat.cast_nonneg _)
  have hslot : ∀ r : Fin q, slotLevel q ε ((r : ℕ) : ℤ) = ε * (r : ℕ) := fun r => by
    simpa using IsMiddleCluster.slotLevel_residue (ε := ε) (Int.natCast_nonneg (r : ℕ))
      (show ((r : ℕ) : ℤ) < q by exact_mod_cast r.2)
  have hJγ : ∀ r : Fin q, ∀ᶠ τ in 𝓝[>] 0, f (F.band F.μ (b + ε * (r : ℕ) + τ, -(3 / 5))) -
      f (F.band F.μ (b + ε * (r : ℕ) - τ, -(3 / 5))) = k₁ := fun r => by
    have hLr : b + turnLevel q n ε ((r : ℕ) : ℤ) (-(3 / 5)) = b + ε * (r : ℕ) := by
      rw [turnLevel_of_le (by norm_num), hslot]
    obtain ⟨hn, hloc⟩ := D.first_jump (f := f) (sγ := 0) (eγ := (k₁ : ℝ) * (2 * π))
      (fun y hy => by rw [hcc]; exact hjγ y hy) (j := ((r : ℕ) : ℤ)) hθ (by norm_num) fun i => by
        rw [hLr, ← hslot r]
        exact D.first.slot_off_level _ i
    rw [hcc] at hn
    have := D.first.eventually_sub_eq D.isCurveFamily_first (shiftedFamily_self φ γ)
      D.isClosed_families hconst hθ hn hloc
    simpa only [hLr] using this
  have hJδ : ∀ r : Fin q, ∀ᶠ τ in 𝓝[>] 0, f (F.band F.μ (b + c + ε * (r : ℕ) + τ, -(3 / 5))) -
      f (F.band F.μ (b + c + ε * (r : ℕ) - τ, -(3 / 5))) = k₂ := fun r => by
    have hLr : twistLevel q n m a ε (b + c) ((r : ℕ) : ℤ) (-(3 / 5)) = b + c + ε * (r : ℕ) := by
      rw [twistLevel, turnLevel_of_le (by norm_num), twistDescent_of_le (by norm_num), sub_zero,
        hslot]
    obtain ⟨hn, hloc⟩ := D.second_jump (f := f) (sδ := 0) (eδ := (k₂ : ℝ) * (2 * π))
      (fun y hy => by rw [hcc]; exact hjδ y hy) (j := ((r : ℕ) : ℤ)) hθ (by norm_num) fun i => by
        rw [hLr, ← hslot r]
        exact D.second.slot_off_level _ i
    rw [hcc] at hn
    have := D.second.eventually_sub_eq (D.second.curve.isCurveFamily D.second.strands D.second.frame
      D.second.injective D.second.gap D.second.slots) (fractionalFamily_self δ)
      D.isClosed_families hconst hθ hn hloc
    simpa only [hLr] using this
  have hsum := D.horizontal_sum (Jγ := fun _ => k₁) (Jδ := fun _ => k₂) hconst htop'.1.le htop'.2.1
    htop'.2.2 hJγ hJδ
  rw [D.band_top_eq_zero P G hconst hfar (Or.inl hθm) htop'.1 htop'.2.1 htop'.2.2,
    D.band_radius_eq_zero P G hconst hfar (Or.inl hθm), Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, sub_zero] at hsum
  refine ⟨?_, ?_⟩
  · have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
    have := mul_left_cancel₀ hq' (show (q : ℤ) * (k₁ + k₂) = q * 0 by linarith)
    omega
  -- just right of the first strand of the second curve
  obtain ⟨τ, hτ, hτ0, hτ1, hτ3⟩ : ∃ τ : ℝ,
      (f (F.band F.μ (b + c + τ, -(3 / 5))) - f (F.band F.μ (b + c - τ, -(3 / 5))) = k₂) ∧
      0 < τ ∧ τ < min (-c) (ε + c) ∧ τ < b + c - F.s₀ := by
    have h0 := hJδ ⟨0, hq⟩
    simp only [Nat.cast_zero, mul_zero, add_zero] at h0
    exact (h0.and ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      ((Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_mem_set.2 (Iio_mem_nhds
        (lt_min (neg_pos.2 D.neg) (show (0 : ℝ) < ε + c by linarith [D.neg_lt]))))).and
        (Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_mem_set.2
          (Iio_mem_nhds (sub_pos.2 D.radius_lt))))))).exists
  obtain ⟨hτ1, hτ2⟩ := lt_min_iff.1 hτ1
  have h1 : f (F.band F.μ (F.s₀, -(3 / 5))) = f (F.band F.μ (b + c - τ, -(3 / 5))) := by
    refine Plus.eq_of_isPreconnected hconst ((isPreconnected_Icc (a := F.s₀)
        (b := b + c - τ)).image (fun s => F.band F.μ (s, -(3 / 5)))
      (((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn)) ?_
      ⟨_, left_mem_Icc.2 (by linarith), rfl⟩ ⟨_, right_mem_Icc.2 (by linarith), rfl⟩
    rintro _ ⟨s, hs, rfl⟩ hm
    obtain ⟨r, h | h⟩ := D.horizontal_cases hs.1 (by linarith [hs.2, D.neg, D.lt_gap])
      (by linarith [hs.2, D.neg, D.lt_half]) hm <;>
      linarith [hs.2, hr r, D.neg]
  rw [D.band_radius_eq_zero P G hconst hfar (Or.inl hθm)] at h1
  have h2 : 0 ≤ f (F.band F.μ (b + c + τ, -(3 / 5))) := by
    refine hpos _ (fun hm => ?_) (hU.meridian _ _ ⟨by norm_num, by norm_num⟩)
    obtain ⟨r, h | h⟩ := D.horizontal_cases (x := b + c + τ) (by linarith [D.radius_lt])
      (by linarith [D.lt_gap, hεq, D.neg]) (by linarith [D.lt_half, hεq, D.neg]) hm
    · linarith [hr r]
    · rcases Nat.eq_zero_or_pos (r : ℕ) with h0 | h0
      · rw [h0, Nat.cast_zero, mul_zero, add_zero] at h
        linarith
      · have : (1 : ℝ) ≤ (r : ℕ) := by exact_mod_cast h0
        nlinarith [D.neg]
  omega

omit hjγ hjδ

/-- **Beside a strand in the zone of the turns**: from the height `3 / 4` down to `1 / 2` only
lower circles are met. -/
theorem apply_beside_strand {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < ε + c) :
    f (F.band F.μ (b + slotLevel q ε (n + (q - 1 : ℕ)) + d, 1 / 2)) = 0 := by
  have hconst := D.apply_eq_of_mem_component P G hf
  have hfar := D.apply_far_eq_zero P G hf hU hpos
  have hq := D.first.strands.pos
  have hε := D.width_pos
  set J : ℤ := n + (q - 1 : ℕ) with hJdef
  set Lp : ℝ → ℝ := fun θ => b + turnLevel q n ε J θ + d with hLp
  have hnot : ∀ θ (i : ℤ), Lp θ ≠ b + turnLevel q n ε i θ ∧
      Lp θ ≠ b + c + turnLevel q n ε i θ := by
    intro θ i
    simp only [hLp]
    rcases le_or_gt i J with hi | hi
    · have : turnLevel q n ε i θ ≤ turnLevel q n ε J θ := by
        rcases hi.eq_or_lt with rfl | h
        · exact le_rfl
        · linarith [turnLevel_add_le (n := n) (θ := θ) hq hε D.width_le h]
      exact ⟨by linarith, by linarith [D.neg]⟩
    · have := turnLevel_add_le (n := n) (θ := θ) hq hε D.width_le hi
      exact ⟨by linarith [D.neg], by linarith⟩
  have hupper : ∀ θ ∈ Icc (1 / 2 : ℝ) (3 / 4), F.band F.μ (Lp θ, θ) ∉
      ⋃ i ∈ {i : Fin 4 | i ≠ 0}, circleSet (families F φ γ δ i) := by
    intro θ hθ hm
    have hθ' : |θ| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hθ.1], hθ.2⟩
    obtain ⟨hc₀, hk⟩ := band_notMem_others (F := F) (φ := φ) (γ := γ) (δ := δ) (s := Lp θ)
      (hθ'.trans_lt (by norm_num)) (show θ ≠ 0 by linarith [hθ.1])
    obtain ⟨i, hi0, hi⟩ := mem_iUnion₂.1 hm
    obtain ⟨k, hk'⟩ := mem_iUnion.1 hi
    fin_cases i
    · exact hi0 rfl
    · change _ ∈ range (shiftedFamily F φ γ k) at hk'
      rcases eq_or_ne k F.μ with rfl | hne
      · rw [shiftedFamily_self] at hk'
        obtain ⟨l, hl⟩ := (D.first.curve.band_mem_middle_iff D.first.strands D.first.frame
          D.first.injective hθ').1 hk'
        exact (hnot θ l).1 hl
      · exact (hk k hne).1 hk'
    · change _ ∈ range (fractionalFamily F δ k) at hk'
      rcases eq_or_ne k F.μ with rfl | hne
      · rw [fractionalFamily_self] at hk'
        obtain ⟨l, hl⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
          D.second.injective hθ').1 hk'
        rw [twistLevel_of_ge hq hθ.1] at hl
        exact (hnot θ _).2 hl
      · exact (hk k hne).2 hk'
    · exact hc₀ hi
  -- its two ends are off the lower circles
  have hend : ∀ θ ∈ Icc (1 / 2 : ℝ) (3 / 4), ∀ j : ℤ,
      turnLevel q n ε J θ = slotLevel q ε j →
      F.band F.μ (Lp θ, θ) ∉ ⋃ i, circleSet (families F φ γ δ i) := by
    intro θ hθ j hj hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    rcases eq_or_ne i 0 with rfl | hi0
    swap
    · exact hupper θ hθ (mem_biUnion hi0 hi)
    obtain ⟨k, hk⟩ := mem_iUnion.1 hi
    have hlev := ((F.isRadial F.μ).mem_iff k (_, θ)
      (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)).1 hk
    simp only [hLp, hj] at hlev
    exact D.beside_slot_off_level j hd₀ hd₁ k hlev
  have hlast : slotLevel q ε ((q - 1 : ℕ) : ℤ) = ε * q - ε := by
    rw [IsMiddleCluster.slotLevel_residue (Int.natCast_nonneg _) (by omega), Int.cast_natCast,
      Nat.cast_sub hq, Nat.cast_one]
    ring
  have h34 : turnLevel q n ε J (3 / 4) = slotLevel q ε ((q - 1 : ℕ) : ℤ) := by
    rw [turnLevel_of_ge le_rfl, hJdef, add_sub_cancel_left]
  have h12 : turnLevel q n ε J (1 / 2) = slotLevel q ε J := turnLevel_of_le (by norm_num)
  rw [← h12]
  change f (F.band F.μ (Lp (1 / 2), 1 / 2)) = 0
  refine (eq_of_flat (T := (fun θ => F.band F.μ (Lp θ, θ)) '' Icc (1 / 2) (3 / 4))
    (D.dense_compl_families P G) (isPreconnected_Icc.image _
      ((F.isBand F.μ).contMDiff.continuous.comp
        (((continuous_const.add (contDiff_turnLevel (q := q) (n := n) (ε := ε) (j := J)).continuous
          ).add continuous_const).prodMk continuous_id)).continuousOn) ?_
    ⟨⟨_, ⟨le_rfl, by norm_num⟩, rfl⟩, hend _ ⟨le_rfl, by norm_num⟩ _ h12⟩
    (y := F.band F.μ (Lp (3 / 4), 3 / 4))
    ⟨⟨_, ⟨by norm_num, le_rfl⟩, rfl⟩, hend _ ⟨by norm_num, le_rfl⟩ _ h34⟩).trans ?_
  · rintro _ ⟨θ, hθ, rfl⟩
    by_cases hm : F.band F.μ (Lp θ, θ) ∈ ⋃ i, circleSet (families F φ γ δ i)
    · exact D.exists_flat_lower P G hf hU hpos (hupper θ hθ)
    · exact D.exists_flat_off P G hf hm
  -- from there to a far point
  set top := (b + ε * q + min (F.s₀ + η) (F.s₀ + π)) / 2 with htop
  have htop' : b + ε * q < top ∧ top < F.s₀ + η ∧ top < F.s₀ + π := by
    have h1 := lt_min D.lt_gap D.lt_half
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith [min_le_left (F.s₀ + η) (F.s₀ + π), min_le_right (F.s₀ + η) (F.s₀ + π)]
  rw [show Lp (3 / 4) = b + (ε * q - ε) + d by simp only [hLp, h34, hlast]]
  refine (Plus.eq_of_isPreconnected hconst ((isPreconnected_Icc (a := b + (ε * q - ε) + d)
      (b := top)).image (fun s => F.band F.μ (s, 3 / 4))
    (((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn)) ?_
    ⟨_, left_mem_Icc.2 (by linarith [D.neg, htop'.1]), rfl⟩
    ⟨_, right_mem_Icc.2 (by linarith [D.neg, htop'.1]), rfl⟩).trans
    (D.band_top_eq_zero P G hconst hfar (Or.inr rfl) htop'.1 htop'.2.1 htop'.2.2)
  rintro _ ⟨s, hs, rfl⟩ hm
  obtain ⟨i, hi⟩ := mem_iUnion.1 hm
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hs0 : F.s₀ < s := by nlinarith [hs.1, D.radius_lt, D.neg]
  refine D.band_notMem_families (by norm_num) (Or.inr (Or.inr rfl)) (fun k hk => ?_)
    (fun j => ?_) i hi
  · have := D.first.gap.level k s hk 0
    rw [Int.cast_zero, zero_mul, add_zero, abs_of_pos (by linarith)] at this
    linarith [hs.2, htop'.2.1]
  · have key : ∀ b', b' = b ∨ b' = b + c → s ≠ b' + slotLevel q ε j := fun b' hb he => by
      have h3 := slotLevel_add_width_le (q := q) (ε := ε) hq hε j
      have h1 := (slotLevel_mem hq hε j).1
      have hb' : F.s₀ < b' ∧ b' ≤ b := by
        rcases hb with rfl | rfl
        exacts [⟨by linarith [D.radius_lt, D.neg], le_rfl⟩,
          ⟨D.radius_lt, by linarith [D.neg]⟩]
      rcases le_or_gt (j / q : ℤ) 0 with hl | hl
      · have : ((j / q : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hl
        nlinarith [hs.1, Real.pi_pos]
      · have : (1 : ℝ) ≤ ((j / q : ℤ) : ℝ) := by exact_mod_cast hl
        nlinarith [hs.2, htop'.2.2, Real.pi_pos]
    exact ⟨key b (Or.inl rfl), key (b + c) (Or.inr rfl)⟩

include hjδ

/-- **The radius through the descent**: it crosses the second curve downwards only, so its jump is
not positive. -/
theorem jump_nonpos : k₂ ≤ 0 := by
  have hconst := D.apply_eq_of_mem_component P G hf
  have hq := D.first.strands.pos
  have hε := D.width_pos
  have hεq : 0 ≤ ε * q := mul_nonneg hε.le (Nat.cast_nonneg q)
  obtain ⟨d, hd₀, hd₁, hd₂⟩ : ∃ d, 0 < d ∧ d < ε + c ∧ d - c + ε * q < π := by
    refine ⟨min ((ε + c) / 2) ((π - (-c + ε * q)) / 2),
      lt_min (half_pos (by linarith [D.neg_lt])) (half_pos (by linarith [D.spread])),
      (min_le_left _ _).trans_lt (half_lt_self (by linarith [D.neg_lt])), ?_⟩
    linarith [min_le_right ((ε + c) / 2) ((π - (-c + ε * q)) / 2), D.spread]
  set J : ℤ := n + (q - 1 : ℕ) with hJdef
  set s₁ := b + slotLevel q ε J + d with hs₁
  set f₁ : ℝ → ℤ := fun θ => f (F.band F.μ (s₁, θ))
  have hmeet := fun θ (hθ : θ ∈ Icc (1 / 4 : ℝ) (1 / 2)) i hi =>
    D.descent_meets J hd₀ hd₁ hθ (i := i) hi
  have hEfin := D.finite_descent_meets J hd₀ hd₁
  set Es : Set ℝ := {θ | θ ∈ Icc (1 / 4 : ℝ) (1 / 2) ∧
    ∃ j, twistLevel q n m a ε (b + c) j θ = s₁}
  have hopen : ∀ θ ∈ Es, θ ∈ Ioo (1 / 4 : ℝ) (1 / 2) := fun θ hθ =>
    D.descent_meets_mem J hd₀ hd₁ hd₂ hθ.1 hθ.2.choose hθ.2.choose_spec
  have hjump : ∀ θ ∈ hEfin.toFinset, ∀ᶠ τ in 𝓝[>] 0, f₁ (θ + τ) - f₁ (θ - τ) = k₂ := by
    intro θ hθ
    rw [hEfin.mem_toFinset] at hθ
    have hθI := hopen θ hθ
    obtain ⟨hθc, j, hj⟩ := hθ
    have habs : |θ| < 3 / 4 := abs_lt.2 ⟨by linarith [hθI.1], by linarith [hθI.2]⟩
    have hoff : ∀ i', i' ≠ (2 : Fin 4) →
        F.band F.μ (s₁, θ) ∉ circleSet (families F φ γ δ i') :=
      fun i' hi' h => hi' (hmeet θ hθc i' h).1
    have hn : HasJump f δ ((a₀ + strandWindow q (n + q * m) j * (2 * π) - δ₀ * θ) / q) k₂ := by
      refine hjδ _ ?_
      rw [show Circle.exp ((a₀ + strandWindow q (n + q * m) j * (2 * π) - δ₀ * θ) / q) =
        strandParam a₀ δ₀ q (n + q * m) j θ from rfl, D.second.apply_strandParam j habs.le, hj]
      rintro ((h | h) | h)
      exacts [hoff 0 (by decide) h, hoff 1 (by decide) h, hoff 3 (by decide) h]
    have hloc := D.eventually_mem_range (i := 2) (y := F.band F.μ (s₁, θ)) hoff
      fun k hk => ((band_notMem_others (F := F) (φ := φ) (γ := γ) (δ := δ) (s := s₁) (θ := θ)
        (habs.trans (by norm_num)) (show θ ≠ 0 by linarith [hθI.1])).2 k hk).2
    have hd : deriv (twistLevel q n m a ε (b + c) j) θ < 0 := by
      have he : twistLevel q n m a ε (b + c) j =ᶠ[𝓝 θ]
          fun w => b + c + slotLevel q ε j - twistDescent m a w := by
        filter_upwards [Ioo_mem_nhds hθI.1 hθI.2] with w hw
        rw [twistLevel, turnLevel_of_le (by linarith [hw.2])]
      rw [he.deriv_eq, deriv_const_sub]
      linarith [deriv_twistDescent_pos D.turns_lt (θ := θ) (m := m) (a := a) (Or.inr hθI)]
    have := D.second.eventually_sub_eq_dir (D.second.curve.isCurveFamily D.second.strands
      D.second.frame D.second.injective D.second.gap D.second.slots) (fractionalFamily_self δ)
      D.isClosed_families hconst habs hn (by
        rw [hj]
        simpa only [show families F φ γ δ 2 F.μ = δ from fractionalFamily_self δ] using hloc)
      (e := ((0 : ℝ), (1 : ℝ))) (by simp only [mul_one]; linarith)
    simpa [f₁, hj] using this
  have hkey := sub_eq_sum_jumps (f := f₁) (J := fun _ => k₂) hEfin.toFinset
    (A := 1 / 4) (B := 1 / 2) (by norm_num) (fun θ hθ => hopen θ (hEfin.mem_toFinset.1 hθ))
    (fun u v hu huv hv hne => by
      refine (Plus.eq_of_isPreconnected hconst ((isPreconnected_Icc (a := u) (b := v)).image
        (fun x => F.band F.μ (s₁, x)) (((F.isBand F.μ).contMDiff.continuous.comp
          (by fun_prop)).continuousOn)) ?_ ⟨u, left_mem_Icc.2 huv, rfl⟩
        ⟨v, right_mem_Icc.2 huv, rfl⟩).symm
      rintro _ ⟨x, hx, rfl⟩ hm
      have hx' : x ∈ Icc (1 / 4 : ℝ) (1 / 2) := ⟨hu.trans hx.1, hx.2.trans hv⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact hne x (hEfin.mem_toFinset.2 ⟨hx', (hmeet x hx' i hi).2⟩) hx)
    hjump
  rw [Finset.sum_const, nsmul_eq_mul, show f₁ (1 / 2) = 0 from
    D.apply_beside_strand P G hf hU hpos hd₀ hd₁] at hkey
  have hpos₁ : 0 ≤ f₁ (1 / 4) := by
    refine hpos _ (fun hm => ?_) (hU.meridian _ _ ⟨by norm_num, le_rfl⟩)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    have := hopen (1 / 4) ⟨⟨le_rfl, by norm_num⟩, (hmeet _ ⟨le_rfl, by norm_num⟩ i hi).2⟩
    linarith [this.1]
  have hne : hEfin.toFinset.Nonempty := by
    have hc : Continuous fun θ => b + c + slotLevel q ε (J + m * q) - twistDescent m a θ :=
      continuous_const.sub contDiff_twistDescent.continuous
    obtain ⟨θ, hθ, he⟩ := intermediate_value_Icc' (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num)
      hc.continuousOn (show s₁ ∈ Icc (b + c + slotLevel q ε (J + m * q) - twistDescent m a (1 / 2))
        (b + c + slotLevel q ε (J + m * q) - twistDescent m a (1 / 4)) by
          have ha : (a : ℝ) + 1 ≤ m := by exact_mod_cast D.turns_lt
          rw [twistDescent_of_ge le_rfl, twistDescent_middle ⟨by norm_num, le_rfl⟩,
            slotLevel_add_mul hq, hs₁]
          push_cast
          constructor <;> nlinarith [Real.pi_pos, D.neg])
    exact ⟨θ, hEfin.mem_toFinset.2 ⟨hθ, J + m * q, by
      rw [twistLevel, turnLevel_of_le (by linarith [hθ.2])]; exact he⟩⟩
  have hcard : (1 : ℤ) ≤ (hEfin.toFinset.card : ℤ) := by exact_mod_cast hne.card_pos
  by_contra! h
  nlinarith

omit hjδ

/-- **No jumps across the twisted curves.** -/
theorem hasJump_zero_curves :
    (∀ y, γ (Circle.exp y) ∉ circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪
        circleSet F.core → HasJump f γ y 0) ∧
      ∀ y, δ (Circle.exp y) ∉ circleSet F.lower ∪ circleSet (shiftedFamily F φ γ) ∪
        circleSet F.core → HasJump f δ y 0 := by
  obtain ⟨k₁, k₂, hjγ, hjδ⟩ := D.exists_hasJump_curves P G hf
  obtain ⟨h1, h2⟩ := D.jump_add_eq_zero P G hf hU hpos hjγ hjδ
  obtain rfl : k₂ = 0 := le_antisymm (D.jump_nonpos P G hf hU hpos hjδ) h2
  obtain rfl : k₁ = 0 := by simpa using h1
  exact ⟨hjγ, hjδ⟩

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
