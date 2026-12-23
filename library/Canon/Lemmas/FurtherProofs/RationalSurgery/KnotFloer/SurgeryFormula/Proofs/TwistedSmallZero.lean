/-
The vanishing of the domains that are non-negative off a small support.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSmallMeridian

/-!
# Domains on small supports

A multi-periodic domain that is non-negative off a small support does not jump across the lower
circles and the two twisted curves.  Off the cores it can change only along the members in the
tunnels, and these stay in the middle quarters of their bands; as the cores do not separate, it is
zero outside these.  In a tunnel its values along a fibre are the sums of the three jumps from
below, and two opposite fibres that are free of the support meet the three members in opposite
orders.  So all jumps are zero and the domain vanishes.

## Main results

* `KnotFloer.SurgeryFormula.dense_generic_fibres`: almost every fibre of a tunnel is generic.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.eq_zero_of_nonneg_off`: the vanishing.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.isAdmissible_quadruple`: admissibility.
* `KnotFloer.SurgeryFormula.exists_isSmallTriangle_far`: the small triangles over far data.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

/-- The heights in a tunnel of the members of the three upper families: the two waves and the
core. -/
def waveHeight (φ : ℝ) : Fin 3 → ℝ → ℝ :=
  ![shiftHeight φ, translateHeight, fun _ => 0]

/-- The heights are at most a quarter. -/
theorem abs_waveHeight_le (φ : ℝ) (i : Fin 3) (s : ℝ) : |waveHeight φ i s| ≤ 1 / 4 := by
  fin_cases i
  exacts [((shiftHeight_spec φ).2.2 s).trans (by norm_num), translateHeight_spec.2.2 s,
    by simp [waveHeight]]

/-- The heights are differentiable. -/
theorem differentiable_waveHeight (φ : ℝ) (i : Fin 3) : Differentiable ℝ (waveHeight φ i) := by
  fin_cases i
  exacts [(shiftHeight_spec φ).1.differentiable (by simp),
    translateHeight_spec.1.differentiable (by simp), differentiable_const _]

/-- The heights are periodic. -/
theorem periodic_waveHeight (φ : ℝ) (i : Fin 3) : Periodic (waveHeight φ i) (2 * π) := by
  fin_cases i
  exacts [(shiftHeight_spec φ).2.1, translateHeight_spec.2.1, fun _ => rfl]

/-- A half turn changes the sign of every height. -/
theorem waveHeight_add_pi (φ : ℝ) (i : Fin 3) (s : ℝ) :
    waveHeight φ i (s + π) = -waveHeight φ i s := by
  fin_cases i
  · show shiftHeight φ (s + π) = -shiftHeight φ s
    rw [shiftHeight, shiftHeight, show s + π + φ = s + φ + π by ring, Real.sin_add_pi, neg_div]
  · show translateHeight (s + π) = -translateHeight s
    rw [translateHeight, translateHeight, Real.sin_add_pi, neg_div]
  · simp [waveHeight]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}

/-- **Almost every fibre is generic**: off the lower circles together with the opposite one, with
three different heights. -/
theorem dense_generic_fibres (F : WindingFrame S (t + 1)) {φ : ℝ} (hφ : Real.sin φ ≠ 0)
    (j : Fin (t + 1)) :
    Dense {s : ℝ | (∀ i, s ∉ F.level j i ∧ s + π ∉ F.level j i) ∧
      Injective fun i => waveHeight φ i s} := by
  have hlev : (⋃ i, F.level j i ∪ (fun s => s + π) ⁻¹' F.level j i).Countable :=
    countable_iUnion fun i => (countable_level F j i).union
      ((countable_level F j i).preimage (add_left_injective π))
  have hzero : ∀ ψ, {s : ℝ | Real.sin (s + ψ) = 0}.Countable := fun ψ =>
    (countable_setOf_sin_add_eq ψ 0).mono fun s hs => by
      simp only [mem_ofPred_eq] at hs ⊢
      rwa [add_comm] at hs
  have hmixed : {s : ℝ | Real.sin (s + φ) = 2 * Real.sin s}.Countable := by
    rcases {s : ℝ | Real.sin (s + φ) = 2 * Real.sin s}.eq_empty_or_nonempty with h | ⟨u, hu⟩
    · rw [h]
      exact countable_empty
    refine (countable_range fun k : ℤ => u + k * π).mono fun s hs => ?_
    have h1 : Real.sin (s - u) * Real.sin φ = 0 := by
      simp only [mem_ofPred_eq, Real.sin_add] at hs hu
      rw [Real.sin_sub]
      linear_combination (-Real.sin u) * hs + Real.sin s * hu
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 ((mul_eq_zero.1 h1).resolve_right hφ)
    exact ⟨k, by simp only; linarith⟩
  refine ((((hlev.union (hzero 0)).union (hzero φ)).union hmixed).dense_compl ℝ).mono
    fun s hs => ?_
  simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists, mem_preimage,
    mem_ofPred_eq, add_zero] at hs
  obtain ⟨⟨⟨hl, h0⟩, h1⟩, h2⟩ := hs
  refine ⟨hl, fun i i' h => ?_⟩
  fin_cases i <;> fin_cases i' <;> first
    | rfl
    | (exfalso
       simp only [waveHeight, shiftHeight, translateHeight, Fin.zero_eta, Fin.mk_one,
         Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
         Matrix.tail_cons, Matrix.head_cons] at h
       first
         | exact h2 (by linarith)
         | exact h1 (by linarith)
         | exact h0 (by linarith))

variable [RiemannSurface S] {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
  {L : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube L} {φT : Fin t → E3 → Y} {ι : S → Y}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ}
  {ε b c η φ : ℝ} {γ δ : Circle → S} {e : ℕ} {cs : Fin e → Circle → S} {Q K C : Set S}
  {circ : S → Fin (t + 1)} {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ}
  {qf : S → ZMod 4 → S} {z : Finset S} {p : S} {R : Set ℝ}

namespace IsTwistedSystem

omit [RiemannSurface S] in
/-- A member in a tunnel is the graph of its height. -/
theorem families_succ_exp {j : Fin (t + 1)} (hj : j ≠ F.μ) (i : Fin 3) (s : ℝ) :
    families F φ γ δ i.succ j (Circle.exp s) = F.band j (s, waveHeight φ i s) := by
  fin_cases i
  exacts [shiftedFamily_exp φ γ hj s, fractionalFamily_exp δ hj s, F.core_exp j s]

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

omit [RiemannSurface S] in
/-- The member at the meridian of an upper family misses the middle halves of the tunnels. -/
theorem band_ne_families_succ {j : Fin (t + 1)} (hj : j ≠ F.μ) {x : ℝ × ℝ} (hx : |x.2| ≤ 1 / 2)
    (i : Fin 3) (v : Circle) : F.band j x ≠ families F φ γ δ i.succ F.μ v := by
  fin_cases i
  · change F.band j x ≠ shiftedFamily F φ γ F.μ v
    rw [shiftedFamily_self]
    exact D.band_ne_first hj hx v
  · change F.band j x ≠ fractionalFamily F δ F.μ v
    rw [fractionalFamily_self]
    exact D.second.curve.band_ne D.second.strands D.second.frame D.second.injective D.second.gap
      D.second.slots hj (hx.trans (by norm_num)) v
  · intro h
    obtain ⟨r, rfl⟩ := Circle.exp_surjective v
    change F.band j x = F.core F.μ (Circle.exp r) at h
    rw [F.core_exp] at h
    exact hj (F.band_disjoint j F.μ x (r, 0) (hx.trans_lt (by norm_num)) (by simp) h)

omit [RiemannSurface S] in
/-- In the middle half of a tunnel an upper family is the graph of its height. -/
theorem band_mem_families_succ_iff {j : Fin (t + 1)} (hj : j ≠ F.μ) (i : Fin 3) (s : ℝ) {θ : ℝ}
    (hθ : |θ| ≤ 1 / 2) :
    F.band j (s, θ) ∈ circleSet (families F φ γ δ i.succ) ↔ θ = waveHeight φ i s :=
  band_mem_circleSet_iff (periodic_waveHeight φ i)
    (fun r => (abs_waveHeight_le φ i r).trans (by norm_num))
    (fun k hk r => families_succ_exp hk i r) hj (fun _ hx => D.band_ne_families_succ hj hx i)
    s hθ

omit [RiemannSurface S] in
/-- The four families in the middle half of a tunnel. -/
theorem band_mem_families_iff {j : Fin (t + 1)} (hj : j ≠ F.μ) (s : ℝ) {θ : ℝ}
    (hθ : |θ| ≤ 1 / 2) :
    F.band j (s, θ) ∈ (⋃ i, circleSet (families F φ γ δ i)) ↔
      (∃ k, s ∈ F.level j k) ∨ ∃ i, θ = waveHeight φ i s := by
  have hθ1 : |((s, θ) : ℝ × ℝ).2| < 1 := hθ.trans_lt (by norm_num)
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hi
      exact Or.inl ⟨k, ((F.isRadial j).mem_iff k (s, θ) hθ1).1 hk⟩
    · exact Or.inr ⟨i, (D.band_mem_families_succ_iff hj i s hθ).1 hi⟩
  · rintro (⟨k, hk⟩ | ⟨i, hi⟩)
    · exact mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨k, ((F.isRadial j).mem_iff k (s, θ) hθ1).2 hk⟩⟩
    · exact mem_iUnion.2 ⟨i.succ, (D.band_mem_families_succ_iff hj i s hθ).2 hi⟩

/-- Near a point of a member on a generic fibre only that member is met. -/
theorem eventually_mem_member {j : Fin (t + 1)} (hj : j ≠ F.μ) {s : ℝ}
    (hlev : ∀ k, s ∉ F.level j k) (hinj : Injective fun i => waveHeight φ i s) (i : Fin 3) :
    ∀ᶠ y in 𝓝 (F.band j (s, waveHeight φ i s)),
      y ∈ (⋃ i', circleSet (families F φ γ δ i')) → y ∈ range (families F φ γ δ i.succ j) := by
  have hh : |waveHeight φ i s| ≤ 1 / 2 := (abs_waveHeight_le φ i s).trans (by norm_num)
  have h : ∀ᶠ y in 𝓝 (F.band j (s, waveHeight φ i s)), ∀ i' k, ¬(i' = i.succ ∧ k = j) →
      y ∉ range (families F φ γ δ i' k) := by
    refine eventually_all.2 fun i' => eventually_all.2 fun k => ?_
    by_cases hik : i' = i.succ ∧ k = j
    · exact Eventually.of_forall fun y hne => absurd hik hne
    have hy : F.band j (s, waveHeight φ i s) ∉ range (families F φ γ δ i' k) := fun hm => by
      rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨l, rfl⟩
      · exact hlev k (((F.isRadial j).mem_iff k (s, _) (hh.trans_lt (by norm_num))).1 hm)
      · obtain rfl : l = i := (hinj ((D.band_mem_families_succ_iff hj l s hh).1
          (mem_iUnion.2 ⟨k, hm⟩))).symm
        exact disjoint_left.1 ((D.isCurveFamily _).disjoint (fun h => hik ⟨rfl, h⟩)) hm
          ⟨Circle.exp s, families_succ_exp hj l s⟩
    filter_upwards [(isCompact_range ((D.isCurveFamily i').continuous k)).isClosed.isOpen_compl
      |>.mem_nhds hy] with y hy' _
    exact hy'
  filter_upwards [h] with y hy hmem
  obtain ⟨i', hi'⟩ := mem_iUnion.1 hmem
  obtain ⟨k, hk⟩ := mem_iUnion.1 hi'
  by_cases hik : i' = i.succ ∧ k = j
  · rwa [hik.1, hik.2] at hk
  · exact absurd hk (hy i' k hik)

section Domain

variable (P : IsFarPicture F cs Q K C circ lo hi ch qf z p R) (G : IsFarGap T φT ι F σ (K ∪ C) R η)
  [Nonempty S] [CompactSpace S] {f : S → ℤ}
  (hf : (D.quadruple p (D.base_notMem P G)).IsMultiPeriodicDomain f) {U : Set S}
  (hU : IsSmallSupport F (K ∪ C) U)
  (hpos : ∀ u ∉ ⋃ i, circleSet (families F φ γ δ i), u ∉ U → 0 ≤ f u)

include P G hf hU hpos

/-- Beyond the members a tunnel has one value on either side. -/
theorem apply_band_eq_of_strip {j : Fin (t + 1)} (hj : j ≠ F.μ) {I : Set ℝ}
    (hI : IsPreconnected I) (hI' : ∀ θ ∈ I, 1 / 4 < |θ| ∧ |θ| ≤ 1 / 2) {s θ s' θ' : ℝ}
    (hθ : θ ∈ I) (hθ' : θ' ∈ I)
    (h : F.band j (s, θ) ∉ ⋃ i, circleSet (families F φ γ δ i))
    (h' : F.band j (s', θ') ∉ ⋃ i, circleSet (families F φ γ δ i)) :
    f (F.band j (s, θ)) = f (F.band j (s', θ')) := by
  refine eq_of_flat (T := F.band j '' (univ ×ˢ I)) (D.dense_compl_families P G)
    ((isPreconnected_univ.prod hI).image _ (F.isBand j).contMDiff.continuous.continuousOn)
    ?_ ⟨⟨(s, θ), ⟨trivial, hθ⟩, rfl⟩, h⟩ ⟨⟨(s', θ'), ⟨trivial, hθ'⟩, rfl⟩, h'⟩
  rintro _ ⟨⟨u, v⟩, ⟨-, hv⟩, rfl⟩
  by_cases hm : F.band j (u, v) ∈ ⋃ i, circleSet (families F φ γ δ i)
  swap
  · exact D.exists_flat_off P G hf hm
  refine D.exists_flat_lower P G hf hU hpos fun hm' => ?_
  obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.1 hm'
  obtain ⟨l, rfl⟩ := (Fin.eq_zero_or_eq_succ i).resolve_left hi
  have := (D.band_mem_families_succ_iff hj l u (hI' v hv).2).1 hi'
  linarith [(hI' v hv).1, (this ▸ abs_waveHeight_le φ l u : |v| ≤ 1 / 4)]

/-- **The domain vanishes outside the middle of the tunnels.** -/
theorem apply_eq_zero_outside {x : S} (hx : x ∉ ⋃ i, circleSet (families F φ γ δ i))
    (hx' : ∀ j, j ≠ F.μ → ∀ s θ, |θ| < 3 / 8 → F.band j (s, θ) ≠ x) : f x = 0 := by
  classical
  set U₄ := ⋃ i, circleSet (families F φ γ δ i)
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set M := D.quadruple p (D.base_notMem P G)
  obtain ⟨hzγ, hzδ⟩ := D.hasJump_zero_curves P G hf hU hpos
  choose sj hsj using fun j => ((dense_generic_fibres F D.phase.sin_ne j).inter_open_nonempty _
    isOpen_univ univ_nonempty)
  set side : Fin (t + 1) → ℝ → S := fun j θ =>
    F.band j (sj j, if 0 < θ then 7 / 16 else -(7 / 16)) with hside
  have hside' : ∀ j, j ≠ F.μ → ∀ θ, side j θ ∉ U₄ := fun j hj θ hm => by
    have habs : |if 0 < θ then (7 / 16 : ℝ) else -(7 / 16)| = 7 / 16 := by
      split_ifs <;> norm_num
    rcases (D.band_mem_families_iff hj (sj j) (habs.trans_le (by norm_num))).1 hm with
      ⟨k, hk⟩ | ⟨i, hi⟩
    · exact ((hsj j).2.1 k).1 hk
    · have := abs_waveHeight_le φ i (sj j)
      rw [← hi, habs] at this
      norm_num at this
  -- the values on the middle replaced by those beside it
  set H : S → Prop := fun y => ∃ x : Fin (t + 1) × ℝ × ℝ,
    x.1 ≠ F.μ ∧ 0 < |x.2.2| ∧ |x.2.2| < 3 / 8 ∧ F.band x.1 x.2 = y with hH
  set g : S → ℤ := fun y => if h : H y then f (side h.choose.1 h.choose.2.2) else f y with hg
  have hnotH : ∀ {y}, (∀ j, j ≠ F.μ → ∀ s θ, |θ| < 3 / 8 → F.band j (s, θ) ≠ y) → g y = f y :=
    fun {y} h => dif_neg fun ⟨x, h1, _, h3, h4⟩ => h x.1 h1 x.2.1 x.2.2 h3 h4
  have hgW : ∀ {j : Fin (t + 1)}, j ≠ F.μ → ∀ {s θ : ℝ}, 0 < |θ| → |θ| < 1 / 2 →
      F.band j (s, θ) ∉ U₄ → g (F.band j (s, θ)) = f (side j θ) := by
    intro j hj s θ h0 h1 hoff
    have hθ1 : |θ| < 1 := h1.trans (by norm_num)
    by_cases hHy : H (F.band j (s, θ))
    · obtain ⟨-, -, h3, h4⟩ := hHy.choose_spec
      have hj' := F.band_disjoint _ j _ (s, θ) (h3.trans (by norm_num)) hθ1 h4
      rw [hj'] at h4
      have hθ' := ((F.isBand j).injective _ (s, θ) (h3.trans (by norm_num)) hθ1 h4).1
      simp only [hg, dif_pos hHy, hj', hθ']
    rw [hg]
    simp only [dif_neg hHy]
    have h38 : 3 / 8 ≤ |θ| := by
      by_contra! h
      exact hHy ⟨(j, s, θ), hj, h0, h, rfl⟩
    rcases lt_or_gt_of_ne (abs_pos.1 h0) with hneg | hpos'
    · rw [abs_of_neg hneg] at h38 h1
      have hs : side j θ = F.band j (sj j, -(7 / 16)) := by simp [hside, hneg.not_gt]
      rw [hs]
      refine D.apply_band_eq_of_strip P G hf hU hpos hj (isPreconnected_Icc (a := -(1 / 2 : ℝ))
        (b := -(3 / 8))) (fun v hv => ?_) ⟨by linarith, by linarith⟩
        ⟨by norm_num, by norm_num⟩ hoff (hs ▸ hside' j hj θ)
      rw [abs_of_neg (show v < 0 by linarith [hv.2])]
      exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
    · rw [abs_of_pos hpos'] at h38 h1
      have hs : side j θ = F.band j (sj j, 7 / 16) := by simp [hside, hpos']
      rw [hs]
      refine D.apply_band_eq_of_strip P G hf hU hpos hj (isPreconnected_Icc (a := (3 / 8 : ℝ))
        (b := 1 / 2)) (fun v hv => ?_) ⟨by linarith, by linarith⟩
        ⟨by norm_num, by norm_num⟩ hoff (hs ▸ hside' j hj θ)
      rw [abs_of_pos (show 0 < v by linarith [hv.1])]
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  -- the crossings
  set X : Set S := ⋃ i : Fin 4, ⋃ i' : Fin 4, ⋃ (_ : i ≠ i'),
    circleSet (families F φ γ δ i) ∩ circleSet (families F φ γ δ i') with hX
  have hXfin : X.Finite := finite_iUnion fun i => finite_iUnion fun i' =>
    finite_iUnion fun h => M.finite_inter h
  have hX' : X ⊆ U₄ := fun y hy => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    obtain ⟨i', hi'⟩ := mem_iUnion.1 hi
    obtain ⟨-, h⟩ := mem_iUnion.1 hi'
    exact mem_iUnion.2 ⟨i, h.1⟩
  have hcore : IsClosed (circleSet F.core) := isClosed_iUnion_of_finite fun k =>
    (isCompact_range (F.isCurveFamily_core.continuous k)).isClosed
  have hTpre : IsPreconnected ((circleSet F.core)ᶜ \ X) :=
    Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
      (by rw [Complex.rank_real_complex]; norm_num) hcore.isOpen_compl F.core_isPreconnected
      (fun y _ => BoundarylessManifold.isInteriorPoint' y) hXfin
  have hflat : ∀ y ∈ (circleSet F.core)ᶜ \ X, ∃ V ∈ 𝓝 y, ∃ l, ∀ y' ∈ V \ U₄, g y' = l := by
    intro y hy
    by_cases hW : ∃ (j : Fin (t + 1)) (s θ : ℝ), j ≠ F.μ ∧ |θ| < 1 / 2 ∧ F.band j (s, θ) = y
    · obtain ⟨j, s, θ, hj, hθ, rfl⟩ := hW
      have h0 : θ ≠ 0 := fun h => hy.1 (mem_iUnion.2 ⟨j, Circle.exp s, by rw [F.core_exp, h]⟩)
      refine ⟨F.band j '' {w | |w.2| < 1 / 2 ∧ 0 < w.2 * θ}, ((F.isBand j).isOpen_image
        ((isOpen_lt (continuous_snd.abs) continuous_const).inter
          (isOpen_lt continuous_const (continuous_snd.mul continuous_const)))
        fun w hw => hw.1.trans (by norm_num)).mem_nhds
        ⟨(s, θ), ⟨hθ, mul_self_pos.2 h0⟩, rfl⟩, f (side j θ), ?_⟩
      rintro _ ⟨⟨⟨u, v⟩, ⟨hv, hvθ⟩, rfl⟩, hoff⟩
      simp only at hv hvθ
      rw [hgW hj (abs_pos.2 fun h => by simp [h] at hvθ) hv hoff]
      simp only [hside]
      have hiff : (0 < v) ↔ 0 < θ := by
        rcases mul_pos_iff.1 hvθ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        exacts [⟨fun _ => h2, fun _ => h1⟩,
          ⟨fun h => absurd h h1.not_gt, fun h => absurd h h2.not_gt⟩]
      simp only [hiff]
    -- elsewhere nothing is replaced
    obtain ⟨V, hV, hVH⟩ : ∃ V ∈ 𝓝 y, ∀ y' ∈ V, ∀ j, j ≠ F.μ → ∀ s θ, |θ| < 3 / 8 →
        F.band j (s, θ) ≠ y' := by
      by_cases hh : y ∈ halfBands F
      · obtain ⟨j, hj, ⟨s, θ⟩, hθ, rfl⟩ := mem_iUnion₂.1 hh
        have heq : 3 / 8 < |θ| := by
          by_contra! h
          exact hW ⟨j, s, θ, hj, h.trans_lt (by norm_num), rfl⟩
        refine ⟨_, ((F.isBand j).isOpen_image (O := {w | 3 / 8 < |w.2| ∧ |w.2| < 1})
          ((isOpen_lt continuous_const continuous_snd.abs).inter
            (isOpen_lt continuous_snd.abs continuous_const)) fun w hw => hw.2).mem_nhds
          ⟨(s, θ), ⟨heq, hθ.trans_lt (by norm_num)⟩, rfl⟩, ?_⟩
        rintro _ ⟨w, ⟨hw, hw'⟩, rfl⟩ j' - s' θ' hθ' he
        obtain rfl := F.band_disjoint j' j (s', θ') w (hθ'.trans (by norm_num)) hw' he
        have := ((F.isBand j').injective (s', θ') w (hθ'.trans (by norm_num)) hw' he).1
        simp only at this
        rw [this] at hθ'
        linarith
      · exact ⟨_, isClosed_halfBands.isOpen_compl.mem_nhds hh, fun y' hy' j hj s θ hθ he =>
          hy' (he ▸ band_mem_halfBands hj (p := (s, θ)) (hθ.le.trans (by norm_num)))⟩
    obtain ⟨V', hV', l, hl⟩ : ∃ V ∈ 𝓝 y, ∃ l, ∀ y' ∈ V \ U₄, f y' = l := by
      by_cases hyU : y ∈ U₄
      swap
      · exact D.exists_flat_off P G hf hyU
      obtain ⟨i, hi⟩ := mem_iUnion.1 hyU
      have honly : y ∉ ⋃ i' ∈ {i' : Fin 4 | i' ≠ i}, circleSet (families F φ γ δ i') := fun h => by
        obtain ⟨i', hne, h'⟩ := mem_iUnion₂.1 h
        exact hy.2 (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨i', mem_iUnion.2 ⟨hne.symm, hi, h'⟩⟩⟩)
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨l, rfl⟩
      · exact D.exists_flat_lower P G hf hU hpos honly
      obtain ⟨k, v, rfl⟩ := mem_iUnion.1 hi
      obtain ⟨r, rfl⟩ := Circle.exp_surjective v
      obtain rfl : k = F.μ := by
        by_contra hk
        exact hW ⟨k, r, _, hk, (abs_waveHeight_le φ l r).trans_lt (by norm_num),
          (families_succ_exp hk l r).symm⟩
      refine D.exists_flat_of_hasJump P G hf honly ?_
      fin_cases l
      · have he : families F φ γ δ 1 F.μ = γ := shiftedFamily_self φ γ
        change HasJump f (families F φ γ δ 1 F.μ) r 0
        change families F φ γ δ 1 F.μ (Circle.exp r) ∉ _ at honly
        rw [he] at honly ⊢
        refine hzγ r fun h => honly ?_
        rcases h with (h | h) | h
        exacts [mem_biUnion (x := (0 : Fin 4)) (by decide) h,
          mem_biUnion (x := (2 : Fin 4)) (by decide) h, mem_biUnion (x := (3 : Fin 4))
            (by decide) h]
      · have he : families F φ γ δ 2 F.μ = δ := fractionalFamily_self δ
        change HasJump f (families F φ γ δ 2 F.μ) r 0
        change families F φ γ δ 2 F.μ (Circle.exp r) ∉ _ at honly
        rw [he] at honly ⊢
        refine hzδ r fun h => honly ?_
        rcases h with (h | h) | h
        exacts [mem_biUnion (x := (0 : Fin 4)) (by decide) h,
          mem_biUnion (x := (1 : Fin 4)) (by decide) h, mem_biUnion (x := (3 : Fin 4))
            (by decide) h]
      · exact absurd (mem_iUnion.2 ⟨F.μ, mem_range_self _⟩) hy.1
    exact ⟨V ∩ V', inter_mem hV hV', l, fun y' hy' => by
      rw [hnotH (hVH y' hy'.1.1)]
      exact hl y' ⟨hy'.1.2, hy'.2⟩⟩
  have hmemT : ∀ {y}, y ∉ U₄ → y ∈ ((circleSet F.core)ᶜ \ X) \ U₄ := fun hy =>
    ⟨⟨fun h => hy (mem_iUnion.2 ⟨3, h⟩), fun h => hy (hX' h)⟩, hy⟩
  -- the reference point
  have hr : F.band F.μ (F.s₀, -(3 / 5)) ∉ U₄ := fun hm => by
    obtain ⟨r, h | h⟩ := D.horizontal_cases le_rfl (by linarith [D.first.gap.pos])
      (by linarith [Real.pi_pos]) hm <;>
    linarith [D.radius_lt, D.neg, mul_nonneg D.width_pos.le (Nat.cast_nonneg (r : ℕ))]
  rw [← hnotH hx', eq_of_flat (D.dense_compl_families P G) hTpre hflat (hmemT hx) (hmemT hr),
    hnotH fun j hj s θ hθ he =>
      hj (F.band_disjoint j F.μ (s, θ) (F.s₀, _) (hθ.trans (by norm_num)) (by norm_num) he),
    D.band_radius_eq_zero P G (D.apply_eq_of_mem_component P G hf)
      (D.apply_far_eq_zero P G hf hU hpos) (Or.inl ⟨by norm_num, by norm_num⟩)]

/-- **The values along a generic fibre**: the sums of the jumps from below. -/
theorem apply_fibre {j : Fin (t + 1)} (hj : j ≠ F.μ) {N : Fin 3 → ℤ}
    (hN : ∀ i y, families F φ γ δ i.succ j (Circle.exp y) ∉
        ⋃ i' ∈ {i' : Fin 4 | i' ≠ i.succ}, circleSet (families F φ γ δ i') →
      HasJump f (families F φ γ δ i.succ j) y (N i))
    {s : ℝ} (hlev : ∀ k, s ∉ F.level j k) (hinj : Injective fun i => waveHeight φ i s) {θ : ℝ}
    (hθ : θ ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) (hθ' : ∀ i, θ ≠ waveHeight φ i s) :
    f (F.band j (s, θ)) = ∑ i with waveHeight φ i s < θ, N i := by
  classical
  set h := fun i => waveHeight φ i s with hh
  have hconst := D.apply_eq_of_mem_component P G hf
  have hoff : ∀ {u : ℝ}, |u| ≤ 1 / 2 → (∀ i, u ≠ h i) →
      F.band j (s, u) ∉ ⋃ i, circleSet (families F φ γ δ i) := fun hu hne hm => by
    rcases (D.band_mem_families_iff hj s hu).1 hm with ⟨k, hk⟩ | ⟨i, hi⟩
    exacts [hlev k hk, hne i hi]
  have hh4 : ∀ i, -(1 / 4) ≤ h i ∧ h i ≤ 1 / 4 := fun i => abs_le.1 (abs_waveHeight_le φ i s)
  have hA : f (F.band j (s, -(1 / 2))) = 0 := by
    refine D.apply_eq_zero_outside P G hf hU hpos
      (hoff (by norm_num) fun i hi => by linarith [(hh4 i).1]) fun j' hj' s' θ' hθ'' he => ?_
    obtain rfl := F.band_disjoint j' j (s', θ') (s, _) (hθ''.trans (by norm_num)) (by norm_num) he
    have := ((F.isBand j').injective (s', θ') (s, _) (hθ''.trans (by norm_num)) (by norm_num) he).1
    simp only at this
    rw [this] at hθ''
    norm_num at hθ''
  have key := sub_eq_sum_jumps (f := fun u => f (F.band j (s, u)))
    (J := fun u => ∑ i, if h i = u then N i else 0) (({i | h i < θ} : Finset (Fin 3)).image h)
    (A := -(1 / 2)) (B := θ) hθ.1 ?_ ?_ ?_
  · rw [hA, sub_zero, Finset.sum_image hinj.injOn] at key
    rw [key]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hinj.eq_iff]
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
    exact ⟨by linarith [(hh4 i).1], (Finset.mem_filter.1 hi).2⟩
  · intro u v hu huv hv hne
    refine (Plus.eq_of_isPreconnected hconst ((isPreconnected_Icc (a := u) (b := v)).image
      (fun w => F.band j (s, w)) (((F.isBand j).contMDiff.continuous.comp
        (by fun_prop)).continuousOn)) ?_ ⟨u, left_mem_Icc.2 huv, rfl⟩
      ⟨v, right_mem_Icc.2 huv, rfl⟩).symm
    rintro _ ⟨w, hw, rfl⟩
    refine hoff (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2, hθ.2]⟩) fun i hi => ?_
    have hle : h i ≤ θ := hi ▸ hw.2.trans hv
    exact hne (h i) (Finset.mem_image_of_mem _ (Finset.mem_filter.2
      ⟨Finset.mem_univ i, hle.lt_of_ne fun he => hθ' i he.symm⟩)) (hi ▸ hw)
  intro u hu
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
  rw [show (∑ l, if h l = h i then N l else 0) = N i by simp [hinj.eq_iff]]
  have hsep : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 / 4 ∧ ∀ l, l ≠ i → τ < |h l - h i| := by
    refine Filter.Eventually.and (nhdsWithin_le_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))) (eventually_all.2 fun l => ?_)
    by_cases hl : l = i
    · exact Eventually.of_forall fun τ h => absurd hl h
    · filter_upwards [nhdsWithin_le_nhds
        (Iio_mem_nhds (abs_pos.2 (sub_ne_zero.2 (hinj.ne hl))))] with τ hτ _
      exact hτ
  filter_upwards [hsep, eventually_mem_nhdsWithin] with τ ⟨hτ1, hτ2⟩ hτ0
  have hfam := D.isCurveFamily i.succ
  have hpt : families F φ γ δ i.succ j (Circle.exp s) = F.band j (s, h i) :=
    families_succ_exp hj i s
  have hn : HasJump f (families F φ γ δ i.succ j) s (N i) := hN i s fun hm => by
    obtain ⟨i', hne, hi'⟩ := mem_iUnion₂.1 hm
    rw [hpt] at hi'
    rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨l, rfl⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hi'
      exact hlev k (((F.isRadial j).mem_iff k (s, h i)
        ((abs_waveHeight_le φ i s).trans_lt (by norm_num))).1 hk)
    · refine hne (congrArg Fin.succ (hinj ((D.band_mem_families_succ_iff hj l s ?_).1 hi').symm))
      exact (abs_waveHeight_le φ i s).trans (by norm_num)
  have := Plus.sub_eq_of_hasJump_coords (P := F.band j) D.isClosed_families hconst
    (c := families F φ γ δ i.succ j) (hfam.injective j) (hfam.contMDiff j)
    (hfam.velocity_ne_zero j) hn
    (by rw [hpt]; exact D.eventually_mem_member hj hlev hinj i)
    (γ := fun r => (r, waveHeight φ i r)) (v := (1, deriv (waveHeight φ i) s))
    ((hasDerivAt_id _).prodMk ((differentiable_waveHeight φ i) s).hasDerivAt)
    (families_succ_exp hj i) ((F.isBand j).contMDiff.mdifferentiableAt (by simp))
    (F.band_pos j _ ((abs_waveHeight_le φ i s).trans_lt (by norm_num)))
    (e := ((0 : ℝ), (1 : ℝ))) (by norm_num) (show (0 : ℝ) < τ from hτ0)
    ((F.isBand j).contMDiff.continuous.comp (by fun_prop)).continuousOn
    (fun r hr hr0 => by
      simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero]
      refine hoff (abs_le.2 ⟨by linarith [hr.1, (hh4 i).1], by linarith [hr.2, (hh4 i).2]⟩)
        fun l hl => ?_
      rcases eq_or_ne l i with rfl | hne
      · exact hr0 (by simpa [hh] using hl)
      · have := hτ2 l hne
        rw [← hl] at this
        simp only [hh, add_sub_cancel_left] at this
        linarith [abs_le.2 ⟨hr.1, hr.2⟩])
  simpa [hh, sub_eq_add_neg] using this

/-- **No jumps in the tunnels, so the domain vanishes.** -/
theorem apply_eq_zero {x : S} (hx : x ∉ ⋃ i, circleSet (families F φ γ δ i)) : f x = 0 := by
  classical
  by_cases hW : ∃ (j : Fin (t + 1)) (s θ : ℝ), j ≠ F.μ ∧ |θ| < 3 / 8 ∧ F.band j (s, θ) = x
  swap
  · exact D.apply_eq_zero_outside P G hf hU hpos hx fun j hj s θ hθ he =>
      hW ⟨j, s, θ, hj, hθ, he⟩
  obtain ⟨j, s, θ, hj, hθ, rfl⟩ := hW
  choose N hN using fun i : Fin 3 => D.exists_hasJump P G hf i.succ j
  have hθI : θ ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hθ
    constructor <;> linarith
  -- two opposite generic fibres off the support
  obtain ⟨s₀, hs₀⟩ := hU.tunnel j hj
  have hfree : ∀ d : ℝ, (∀ u ∈ Icc (-(1 / 2) : ℝ) (1 / 2), F.band j (s₀ + d, u) ∉ U) →
      ∀ᶠ r in 𝓝 s₀, ∀ u ∈ Icc (-(1 / 2) : ℝ) (1 / 2), F.band j (r + d, u) ∉ U := fun d hd =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu =>
      ((F.isBand j).contMDiff.continuous.comp
        (((continuous_fst.add (continuous_const (y := d))).prodMk continuous_snd) :
          Continuous fun w : ℝ × ℝ => (w.1 + d, w.2))).continuousAt (x := (s₀, u))
        |>.preimage_mem_nhds (hU.isClosed.isOpen_compl.mem_nhds (hd u hu))
  have hev := (hfree 0 fun u hu => by simpa using (hs₀ u (abs_le.2 hu)).1).and
    (hfree π fun u hu => (hs₀ u (abs_le.2 hu)).2)
  obtain ⟨O, hO, hOopen, hO₀⟩ := _root_.eventually_nhds_iff.1 hev
  obtain ⟨s₁, hs₁O, hlev, hinj⟩ :=
    (dense_generic_fibres F D.phase.sin_ne j).inter_open_nonempty O hOopen ⟨s₀, hO₀⟩
  obtain ⟨hfree₁, hfree₂⟩ := hO s₁ hs₁O
  have hinj' : Injective fun i => waveHeight φ i (s₁ + π) := fun i i' h =>
    hinj (by simpa [waveHeight_add_pi] using h)
  have htot : ∑ i, N i = 0 := by
    have h4 : ∀ i, waveHeight φ i s₁ < 1 / 2 := fun i =>
      ((le_abs_self _).trans (abs_waveHeight_le φ i s₁)).trans_lt (by norm_num)
    have h := D.apply_fibre P G hf hU hpos hj hN (fun k => (hlev k).1) hinj
      (θ := 1 / 2) ⟨by norm_num, le_rfl⟩ fun i => (h4 i).ne'
    rw [Finset.filter_true_of_mem fun i _ => h4 i] at h
    rw [← h]
    refine D.apply_eq_zero_outside P G hf hU hpos (fun hm => ?_) fun j' _ s' θ' hθ' he => ?_
    · rcases (D.band_mem_families_iff hj s₁ (by norm_num)).1 hm with ⟨k, hk⟩ | ⟨i, hi⟩
      exacts [(hlev k).1 hk, (h4 i).ne' hi]
    · obtain rfl := F.band_disjoint j' j (s', θ') (s₁, _) (hθ'.trans (by norm_num)) (by norm_num) he
      have := ((F.isBand j').injective (s', θ') (s₁, _) (hθ'.trans (by norm_num))
        (by norm_num) he).1
      simp only at this
      rw [this] at hθ'
      norm_num at hθ'
  have hsample : ∀ r, (∀ k, r ∉ F.level j k) → Injective (fun i => waveHeight φ i r) →
      (∀ u ∈ Icc (-(1 / 2) : ℝ) (1 / 2), F.band j (r, u) ∉ U) →
      ∀ u, u ∉ range (fun i => waveHeight φ i r) → 0 ≤ ∑ i with waveHeight φ i r < u, N i := by
    intro r hl hi hfree' u hu
    have hu' : ∀ i, u ≠ waveHeight φ i r := fun i h => hu ⟨i, h.symm⟩
    rcases lt_or_ge u (-(1 / 2)) with h1 | h1
    · rw [Finset.filter_false_of_mem fun i _ => by
        linarith [(abs_le.1 (abs_waveHeight_le φ i r)).1], Finset.sum_empty]
    rcases lt_or_ge (1 / 2) u with h2 | h2
    · rw [Finset.filter_true_of_mem fun i _ => by
        linarith [(abs_le.1 (abs_waveHeight_le φ i r)).2], htot]
    rw [← D.apply_fibre P G hf hU hpos hj hN hl hi ⟨h1, h2⟩ hu']
    refine hpos _ (fun hm => ?_) (hfree' u ⟨h1, h2⟩)
    rcases (D.band_mem_families_iff hj r (abs_le.2 ⟨h1, h2⟩)).1 hm with ⟨k, hk⟩ | ⟨i, hi'⟩
    exacts [hl k hk, hu' i hi']
  have hzero : ∀ i, N i = 0 := HS.eq_zero_of_reversed_samples N
    (u := fun i => waveHeight φ i s₁) (v := fun i => waveHeight φ i (s₁ + π)) hinj
    (fun i i' h => by simp only [waveHeight_add_pi]; linarith) htot
    (hsample s₁ (fun k => (hlev k).1) hinj (by simpa using hfree₁))
    (hsample (s₁ + π) (fun k => (hlev k).2) hinj' hfree₂)
  -- perturbing the point
  have hnear : ∀ᶠ r in 𝓝 s, F.band j (r, θ) ∉ (⋃ i, circleSet (families F φ γ δ i)) ∧
      f (F.band j (r, θ)) = f (F.band j (s, θ)) := by
    have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
    have hc : Continuous fun r : ℝ => F.band j (r, θ) :=
      (F.isBand j).contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
    exact Filter.Eventually.and
      (hc.continuousAt.preimage_mem_nhds (D.isClosed_families.isOpen_compl.mem_nhds hx))
      ((hc.tendsto s).eventually (HS.eventually_eq_of_components D.isClosed_families
        (D.apply_eq_of_mem_component P G hf) hx))
  obtain ⟨O', hO', hO'open, hsO'⟩ := _root_.eventually_nhds_iff.1 hnear
  obtain ⟨r, hrO, hlev', hinj''⟩ :=
    (dense_generic_fibres F D.phase.sin_ne j).inter_open_nonempty O' hO'open ⟨s, hsO'⟩
  obtain ⟨hrU, hre⟩ := hO' r hrO
  rw [← hre, D.apply_fibre P G hf hU hpos hj hN (fun k => (hlev' k).1) hinj'' hθI fun i hi =>
    hrU ((D.band_mem_families_iff hj r (hθ.le.trans (by norm_num))).2 (Or.inr ⟨i, hi⟩))]
  simp [hzero]

end Domain

variable (P : IsFarPicture F cs Q K C circ lo hi ch qf z p R)
  (G : IsFarGap T φT ι F σ (K ∪ C) R η) [Nonempty S]

include P G

/-- **A multi-periodic domain without negative values off a small support vanishes.** -/
theorem eq_zero_of_nonneg_off (hp : ∀ i, p ∉ circleSet (families F φ γ δ i)) :
    ∀ U, IsSmallSupport F (K ∪ C) U → ∀ f, (D.quadruple p hp).IsMultiPeriodicDomain f →
      (∀ u ∉ ⋃ i, ⋃ k, range ((D.quadruple p hp).curve i k), u ∉ U → 0 ≤ f u) →
      ∀ u ∉ ⋃ i, ⋃ k, range ((D.quadruple p hp).curve i k), f u = 0 := by
  intro U hU f hf hpos u hu
  have := F.isOfType.compactSpace
  exact D.apply_eq_zero P G hf hU hpos hu

/-- **The quadruple is admissible.** -/
theorem isAdmissible_quadruple (hp : ∀ i, p ∉ circleSet (families F φ γ δ i)) :
    (D.quadruple p hp).IsAdmissible := by
  intro f hf hne
  have hempty : IsSmallSupport F (K ∪ C) ∅ :=
    ⟨isClosed_empty, empty_disjoint _, fun _ _ _ h => h,
      fun _ _ => ⟨0, fun _ _ => ⟨fun h => h, fun h => h⟩⟩⟩
  obtain ⟨u, hu, hfu⟩ := hne
  constructor
  · by_contra! h
    have := D.eq_zero_of_nonneg_off P G hp ∅ hempty (-f) hf.neg
      (fun v hv _ => neg_nonneg.2 (h v hv)) u hu
    exact hfu (neg_eq_zero.1 this)
  · by_contra! h
    exact hfu (D.eq_zero_of_nonneg_off P G hp ∅ hempty f hf (fun v hv _ => h v hv) u hu)

end IsTwistedSystem

/-- **The small triangles over far data**: below a bound on the translations that does not depend
on the turns, every generator of the lower circles with the first family spans with the corner of
its residue and the matched generator a small triangle in the quadruple about the far basepoint,
if products are counted oddly. -/
theorem exists_isSmallTriangle_far [Nonempty S] [PreconnectedSpace S] {ρ : ℝ} {Gb : ℝ × ℝ → S}
    {Pl : Type*} [Finite Pl] {cP : Pl → Fin (t + 1)} {X : Pl → ℝ → ℝ}
    (hγ : IsFractionalSystem T φT ι F a₀ δ₀ σ q n ε b η (fun j θ => b + turnLevel q n ε j θ) γ)
    (hε : 0 < ε) (hεq : ε * q ≤ 2 * π)
    (hG : IsCurveBand T ι q (turnLoop a₀ δ₀ σ q n ε b) ρ Gb)
    (hX : IsGapPlaces T ι F a₀ δ₀ σ η cP X) (hη : b + ε * q ≤ F.s₀ + η / 2)
    (P : IsFarPicture F cs Q K C circ lo hi ch qf z p R) (G : IsFarGap T φT ι F σ (K ∪ C) R η) :
    ∃ c₁ > 0, ∀ (m a : ℕ) [NeZero m] (c φ : ℝ) (δ : Circle → S)
      (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ), -c < c₁ →
      ∀ (Δ : MultiAnalyticData (D.quadruple p (D.base_notMem P G))),
      HasTranslateCounts (D.quadruple p (D.base_notMem P G)) Δ 0 1 2 →
      ∀ (wt : FloerAnalysis.Degeneration.Gen F.lower F.core × Fin q → ZMod m)
        (x : FloerAnalysis.Degeneration.Gen F.lower (shiftedFamily F φ γ)),
        IsSmallTriangle (M := D.quadruple p (D.base_notMem P G)) Δ 0 1 2 x.1
          (D.firstCorner ((D.smallIndex hX hη x : ℕ) : ℤ)).1
          (D.generators hX hη wt (.inl x)).1 z := by
  by_cases hex : ∃ (m a : ℕ) (c φ : ℝ) (δ : Circle → S),
      IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ
  swap
  · exact ⟨1, one_pos, fun m a _ c φ δ D _ => absurd ⟨m, a, c, φ, δ, D⟩ hex⟩
  obtain ⟨m₀, a', c', φ', δ', D₀⟩ := hex
  have : CompactSpace S := F.isOfType.compactSpace
  have hZ : IsClosed (K ∪ C) := (P.far.isCompact.union P.isCompact).isClosed
  have hZγ : Disjoint (K ∪ C) (range γ) :=
    (D₀.disjoint_compact P G (i := 1) (by decide)).symm.mono_right fun y hy =>
      mem_iUnion.2 ⟨F.μ, by
        rwa [show IsTwistedSystem.families F φ' γ δ' 1 F.μ = γ from shiftedFamily_self φ' γ]⟩
  obtain ⟨c₁, hc₁, h⟩ := exists_isSmallTriangle_first hγ hε hεq hG hX hη hZ hZγ
    fun j _ x hx => P.strip j x (hx.trans (by norm_num))
  refine ⟨c₁, hc₁, fun m a _ c φ δ D hc Δ hcount wt x => ?_⟩
  refine h m a c φ δ D hc p (D.base_notMem P G) (Or.inl (P.far.subset P.base_mem)) Δ
    (D.isAdmissible_quadruple P G _) hcount (D.eq_zero_of_nonneg_off P G _) z
    (fun u hu => Or.inl (P.far.subset (P.subset hu))) ?_ wt x
  exact fun u hu i => D.far_notMem P G (P.subset hu) i

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
