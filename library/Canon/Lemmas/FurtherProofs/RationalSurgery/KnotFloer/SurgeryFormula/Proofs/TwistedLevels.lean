/-
Levels of the twisted surgery triangle and the domains that are zero at the far points.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExtension
import Canon.Lemmas.FloerAnalysis.SURG.TriangleLevels
import Canon.Lemmas.FloerAnalysis.TRI.Levels
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedFrame
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedQuadruple

/-!
# Levels in a twisted system with far data

In a twisted system over a far picture, inside a far gap, the upper families miss the compact
sets of the picture.  So the far basepoint gives a quadruple in which the weights of every
multi-periodic domain add up to zero, and there are levels with the weighted value of every
domain relation.  A non-negative domain of weight zero vanishes at the far points, so on the
radius of the longitude and on the radii just above the slots beside the turn zone, from where
one reaches a far point along a horizontal segment and a radius of the picture.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.disjoint_compact`, `base_notMem`.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_levels`: the levels.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.eq_zero_on_far`: weight zero.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.band_mem_region`, `exists_top_radius`: the ways to
  the far points.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.band_radius_eq_zero`, `band_top_eq_zero`: the band.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {L : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube L} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {e : ℕ} {cs : Fin e → Circle → S} {Q K C : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S} {p : S}
  {R : Set ℝ}

/-- The regions of the far picture, less the upper families, lie in those of the four families. -/
theorem apply_eq_of_mem_picture {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t e : ℕ}
    {F : WindingFrame S (t + 1)} {φ : ℝ} {γ δ : Circle → S} {cs : Fin e → Circle → S} {f : S → ℤ}
    (hconst : ∀ u ∈ (⋃ i, circleSet (IsTwistedSystem.families F φ γ δ i))ᶜ,
      ∀ v ∈ connectedComponentIn (⋃ i, circleSet (IsTwistedSystem.families F φ γ δ i))ᶜ u,
        f v = f u) :
    ∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet cs)) \
        (⋃ i ∈ {i : Fin 4 | i ≠ 0}, circleSet (IsTwistedSystem.families F φ γ δ i)),
      ∀ v ∈ connectedComponentIn ((univ \ (circleSet F.lower ∪ circleSet cs)) \
        (⋃ i ∈ {i : Fin 4 | i ≠ 0}, circleSet (IsTwistedSystem.families F φ γ δ i))) u,
          f v = f u := by
  intro u hu v hv
  have hsub : (univ \ (circleSet F.lower ∪ circleSet cs)) \
      (⋃ i ∈ {i : Fin 4 | i ≠ 0}, circleSet (IsTwistedSystem.families F φ γ δ i)) ⊆
        (⋃ i, circleSet (IsTwistedSystem.families F φ γ δ i))ᶜ := by
    intro x hx hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    rcases eq_or_ne i 0 with rfl | hne
    exacts [hx.1.2 (Or.inl hi), hx.2 (mem_biUnion hne hi)]
  exact hconst u (hsub hu) v (connectedComponentIn_mono u hsub hv)

omit [RiemannSurface S] in
/-- A radius of a far gap is at least the gap away from that of the longitude. -/
theorem IsFarGap.le_abs_radius {K : Set S} (G : IsFarGap T φT ι F σ K R η)
    (W : IsTubeFrame T φT ι F a₀ δ₀ σ) {r : ℝ} (hr : r ∈ R) (k : ℤ) :
    η ≤ |r + k * (2 * π) - F.s₀| := by
  by_contra! h
  refine G.radii a₀ (r + k * (2 * π)) 0 0 h (by norm_num) ⟨le_rfl, zero_le_one⟩ r hr 0 (by simp) ?_
  rw [W.level_band _ (by simp), W.angle_zero]
  refine torusPoint_eq_iff.2 ⟨⟨0, by simp⟩, -k, ?_⟩
  push_cast
  ring

omit [RiemannSurface S] in
/-- A curve of slots inside a far gap misses the radii beside the turn zone. -/
theorem IsFractionalSystem.band_radius_notMem {N : ℤ} {Ls : ℤ → ℝ → ℝ}
    (E : IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b η Ls γ) {K : Set S}
    (G : IsFarGap T φT ι F σ K R η) {r : ℝ} (hr : r ∈ R) (k : ℤ) {x : ℝ} (hx : 3 / 4 ≤ |x|)
    (hx1 : |x| < 1) : F.band F.μ (r + k * (2 * π), x) ∉ range γ := by
  intro hm
  obtain ⟨j, hj⟩ := (E.curve.band_mem_iff E.strands E.frame E.injective hx1).1 hm
  obtain ⟨j', hj'⟩ : ∃ j', Ls j x = b + slotLevel q ε j' := by
    rcases le_abs'.1 hx with h | h
    exacts [⟨j, E.strands.left j x h⟩, ⟨j - N, E.strands.right j x h⟩]
  obtain ⟨l, hl⟩ := E.slots j'
  rw [angleStrands, hj'] at hj
  set v := b + slotLevel q ε j' - l * (2 * π) with hv
  have hσ : ∀ u, σ (b + slotLevel q ε j', u) = σ (v, u) + l * (2 * π) := fun u => by
    rw [← angle_add_int_mul E.frame, hv, sub_add_cancel]
  have key : ∀ u w : ℝ, |u| ≤ 7 / 8 → w ∈ Icc (0 : ℝ) 1 →
      σ (r + k * (2 * π), x) ≠
        w * σ (b + slotLevel q ε j', u) + (1 - w) * (b + slotLevel q ε j') := by
    intro u w hu hw he
    refine G.radii (a₀ - δ₀ * x) v u w hl hu hw r hr x hx1.le ?_
    rw [E.frame.level_band _ hx1]
    refine torusPoint_eq_iff.2 ⟨⟨0, by simp⟩, l - k, ?_⟩
    rw [angle_add_int_mul E.frame, hσ] at he
    push_cast
    rw [hv] at he ⊢
    linear_combination he
  rcases le_or_gt |x| (7 / 8) with h | h
  · rw [clampedHeight, heightCutoff_of_le (r := 7 / 8) (by norm_num) h, mul_one] at hj
    exact key x _ h (heightCutoff_mem _ _ _) hj
  · rw [heightCutoff_of_ge (by norm_num) h.le] at hj
    exact key 0 0 (by norm_num) ⟨le_rfl, zero_le_one⟩ (by linear_combination hj)

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  (P : IsFarPicture F cs Q K C circ lo hi ch qf z p R) (G : IsFarGap T φT ι F σ (K ∪ C) R η)

include D

omit [RiemannSurface S] in
/-- **Points of the band off the families**: off the levels and both rows of slots, beside the
middle and outside the turn zone. -/
theorem band_notMem_families {s θ : ℝ} (hθ : |θ| ≤ 3 / 4)
    (hzone : θ ≤ -(1 / 2) ∨ 1 / 2 ≤ θ ∧ θ ≤ 5 / 8 ∨ θ = 3 / 4)
    (hlev : ∀ i, s ∉ F.level F.μ i)
    (hslot : ∀ j, s ≠ b + slotLevel q ε j ∧ s ≠ b + c + slotLevel q ε j) :
    ∀ i, F.band F.μ (s, θ) ∉ circleSet (families F φ γ δ i) := by
  have hθ1 : |θ| < 1 := hθ.trans_lt (by norm_num)
  have hturn : ∀ (b' : ℝ) (l : ℤ), (∀ j, s ≠ b' + slotLevel q ε j) →
      s ≠ b' + turnLevel q n ε l θ := by
    intro b' l h
    rcases (show θ ≤ 5 / 8 ∨ 3 / 4 ≤ θ by
      rcases hzone with h | ⟨-, h⟩ | h
      exacts [Or.inl (by linarith), Or.inl h, Or.inr h.ge]) with h' | h'
    · rw [turnLevel_of_le h']
      exact h l
    · rw [turnLevel_of_ge h']
      exact h (l - n)
  have hother : ∀ j, j ≠ F.μ → ∀ (x : ℝ × ℝ), |x.2| < 1 → F.band j x ≠ F.band F.μ (s, θ) :=
    fun j hj x hx e => hj (F.band_disjoint j F.μ x (s, θ) hx hθ1 e)
  have h₀ : F.band F.μ (s, θ) ∉ circleSet F.lower := by
    intro hm
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    exact hlev j (((F.isRadial F.μ).mem_iff j (s, θ) hθ1).1 hj)
  have h₁ : F.band F.μ (s, θ) ∉ circleSet (shiftedFamily F φ γ) := by
    intro hm
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 hm
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [shiftedFamily_self] at hu
      obtain ⟨l, hl⟩ := (D.first.curve.band_mem_middle_iff D.first.strands D.first.frame
        D.first.injective hθ).1 ⟨u, hu⟩
      exact hturn b l (fun j => (hslot j).1) hl
    · obtain ⟨r, rfl⟩ := Circle.exp_surjective u
      rw [shiftedFamily_exp φ γ hj] at hu
      exact hother j hj _ (((shiftHeight_spec φ).2.2 r).trans_lt (by norm_num)) hu
  have h₂ : F.band F.μ (s, θ) ∉ circleSet (fractionalFamily F δ) := by
    intro hm
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 hm
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [fractionalFamily_self] at hu
      obtain ⟨l, hl⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
        D.second.injective hθ).1 ⟨u, hu⟩
      rcases (show θ ≤ -(1 / 2) ∨ 1 / 2 ≤ θ by
        rcases hzone with h | ⟨h, -⟩ | h
        exacts [Or.inl h, Or.inr h, Or.inr (by linarith)]) with h' | h'
      · rw [twistLevel, twistDescent_of_le h', turnLevel_of_le (by linarith), sub_zero] at hl
        exact (hslot l).2 hl
      · rw [twistLevel_of_ge D.first.strands.pos h'] at hl
        exact hturn (b + c) _ (fun j => (hslot j).2) hl
    · obtain ⟨r, rfl⟩ := Circle.exp_surjective u
      rw [fractionalFamily_exp δ hj] at hu
      exact hother j hj _ ((translateHeight_spec.2.2 r).trans_lt (by norm_num)) hu
  intro i
  fin_cases i
  exacts [h₀, h₁, h₂, F.band_notMem_core hθ1 (by
    rcases hzone with h | ⟨h, -⟩ | h <;> intro h0 <;> simp only at h0 <;> linarith)]

omit [RiemannSurface S] in
/-- A slot lies just above a turn of the radius of the longitude. -/
theorem slot_mem {x : ℝ} (hx : x = b ∨ x = b + c) (j : ℤ) :
    ∃ l : ℤ, F.s₀ + l * (2 * π) < x + slotLevel q ε j ∧
      x + slotLevel q ε j < b + ε * q + l * (2 * π) := by
  obtain ⟨h1, h2⟩ := slotLevel_mem D.first.strands.pos D.width_pos j
  refine ⟨j / q, ?_, ?_⟩ <;> rcases hx with rfl | rfl <;>
    linarith [D.radius_lt, D.neg]

omit [RiemannSurface S] in
/-- Above the slots and less than a turn above the longitude there is no slot. -/
theorem top_ne_slot {s : ℝ} (h₁ : b + ε * q < s) (h₂ : s < F.s₀ + 2 * π) (j : ℤ) :
    s ≠ b + slotLevel q ε j ∧ s ≠ b + c + slotLevel q ε j := by
  have key : ∀ b', b' = b ∨ b' = b + c → s ≠ b' + slotLevel q ε j := fun b' hb' he => by
    obtain ⟨l, e1, e2⟩ := D.slot_mem hb' j
    rw [← he] at e1 e2
    rcases le_or_gt l 0 with h | h
    · have : (l : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith [Real.pi_pos]
    · have : (1 : ℝ) ≤ l := by exact_mod_cast h
      nlinarith [Real.pi_pos]
  exact ⟨key b (Or.inl rfl), key (b + c) (Or.inr rfl)⟩

include P G

omit [RiemannSurface S] in
/-- **The upper families miss the compact sets.** -/
theorem disjoint_compact {i : Fin 4} (hi : i ≠ 0) :
    Disjoint (circleSet (families F φ γ δ i)) (K ∪ C) := by
  have hcurve : ∀ {N : ℤ} {b' : ℝ} {Ls : ℤ → ℝ → ℝ} {g : Circle → S},
      IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b' η Ls g → ∀ u, g u ∉ K ∪ C := by
    intro N b' Ls g E u hu
    rcases E.curve.apply_cases E.strands E.frame E.injective u with ⟨s, θ, hθ, he⟩ | ⟨j, a', he⟩
    · exact P.strip F.μ (s, θ) hθ (he ▸ hu)
    · obtain ⟨k, hk⟩ := E.slots j
      exact G.avoid a' _ hk _ hu (he.trans (torusPoint_eq_iff.2 ⟨⟨0, by simp⟩, k, by ring⟩))
  have hband : ∀ j (s θ : ℝ), |θ| ≤ 1 / 2 → F.band j (s, θ) ∉ K ∪ C := fun j s θ hθ =>
    P.strip j (s, θ) (hθ.trans (by norm_num))
  refine disjoint_left.2 fun x hx => ?_
  obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  fin_cases i
  · exact absurd rfl hi
  · show shiftedFamily F φ γ j _ ∉ _
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [shiftedFamily_self]
      exact hcurve D.first _
    · rw [shiftedFamily_exp φ γ hj]
      exact hband j _ _ (((shiftHeight_spec φ).2.2 s).trans (by norm_num))
  · show fractionalFamily F δ j _ ∉ _
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [fractionalFamily_self]
      exact hcurve D.second _
    · rw [fractionalFamily_exp δ hj]
      exact hband j _ _ ((translateHeight_spec.2.2 s).trans (by norm_num))
  · show F.core j _ ∉ _
    rw [F.core_exp]
    exact hband j s 0 (by norm_num)

omit [RiemannSurface S] in
/-- The far points are off the families. -/
theorem far_notMem {u : S} (hu : u ∈ Q) (i : Fin 4) : u ∉ circleSet (families F φ γ δ i) := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact fun h => (P.far.off hu).2 (Or.inl h)
  · exact fun h => disjoint_left.1 (D.disjoint_compact P G hi) h (Or.inl (P.far.subset hu))

omit [RiemannSurface S] in
/-- The basepoint is off the families. -/
theorem base_notMem (i : Fin 4) : p ∉ circleSet (families F φ γ δ i) :=
  D.far_notMem P G P.base_mem i

/-- **Weights of multi-periodic domains add up to zero.** -/
theorem sum_eq_zero [Nonempty S] {φ' : S → ℤ}
    (hφ : (D.quadruple p (D.base_notMem P G)).IsMultiPeriodicDomain φ') :
    ∑ u ∈ z, φ' u = 0 := by
  obtain ⟨ψ, hψ, he⟩ := exists_periodicDomain_eqOn (M := D.quadruple p (D.base_notMem P G))
    (φ := φ') 0 P.far
    (fun i hi => (D.disjoint_compact P G hi).mono_right subset_union_left)
    (singleton_subset_iff.2 P.base_mem) (singleton_subset_iff.2 ⟨(0 : Fin 1), rfl⟩) hφ
  rw [← P.sum_eq_zero ψ hψ]
  exact Finset.sum_congr rfl fun u hu => (he (P.subset hu)).symm

/-- **The levels**: compatible levels in which every domain relation has its weight at the far
points. -/
theorem exists_levels [Nonempty S] :
    ∃ A, (D.quadruple p (D.base_notMem P G)).IsLevelSystem z A ∧
      ∀ r N, (D.quadruple p (D.base_notMem P G)).IsDomainRelation r N →
        Finsupp.linearCombination ℤ (fun g => A g.1.1 g.1.2 g.2) r =
          ((∑ u ∈ z, N u : ℤ) : ℚ) :=
  (D.quadruple p (D.base_notMem P G)).exists_isLevelSystem_relations
    (fun u hu hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact D.far_notMem P G (P.subset hu) i hi)
    fun _ hφ => D.sum_eq_zero P G hφ

omit [RiemannSurface S] in
/-- **A domain of weight zero vanishes at the far points.** -/
theorem eq_zero_on_far {f : S → ℤ}
    (hconst : ∀ u ∈ (⋃ i, circleSet (families F φ γ δ i))ᶜ,
      ∀ v ∈ connectedComponentIn (⋃ i, circleSet (families F φ γ δ i))ᶜ u, f v = f u)
    (hnn : ∀ u ∈ z, 0 ≤ f u) (hsum : ∑ u ∈ z, f u = 0) {x : S} (hx : x ∈ Q) : f x = 0 :=
  FloerAnalysis.Surgery.eq_zero_on_far P.far P.subset P.meets
    (D := ⋃ i ∈ {i : Fin 4 | i ≠ 0}, circleSet (families F φ γ δ i))
    (by simp only [disjoint_iUnion_left]
        exact fun i hi => (D.disjoint_compact P G hi).mono_right subset_union_left)
    (apply_eq_of_mem_picture hconst) hnn hsum hx

omit [RiemannSurface S] in
omit P in
/-- **The way to a far point**: from a point beside the middle of the band along a horizontal
segment off levels and slots, and along a radius of the picture. -/
theorem band_mem_region {s θ : ℝ} (hθ : θ ∈ Icc (-(3 / 4)) (-(1 / 2)) ∨ θ = 3 / 4) {r : ℝ}
    (hr : r ∈ R) (k : ℤ) (hseg : ∀ x ∈ uIcc s (r + k * (2 * π)),
      (∀ i, x ∉ F.level F.μ i) ∧
        ∀ j, x ≠ b + slotLevel q ε j ∧ x ≠ b + c + slotLevel q ε j) :
    F.band F.μ (r + k * (2 * π), if θ < 0 then -(15 / 16) else 15 / 16) ∈
      connectedComponentIn (⋃ i, circleSet (families F φ γ δ i))ᶜ (F.band F.μ (s, θ)) := by
  set U := (⋃ i, circleSet (families F φ γ δ i))ᶜ with hU
  set r' := r + k * (2 * π) with hr'
  have hcont : Continuous (F.band F.μ) := (F.isBand F.μ).contMDiff.continuous
  have habs : |θ| ≤ 3 / 4 := by
    rcases hθ with ⟨h1, h2⟩ | rfl
    · exact abs_le.2 ⟨h1, by linarith⟩
    · norm_num
  -- the height of the far point
  set θ' : ℝ := if θ < 0 then -(15 / 16) else 15 / 16 with hθ'
  have hvert : ∀ x ∈ uIcc θ θ', (|x| ≤ 3 / 4 ∧ (x ≤ -(1 / 2) ∨ x = 3 / 4)) ∨
      (3 / 4 ≤ |x| ∧ |x| < 1) := by
    intro x hx
    rcases hθ with ⟨h1, h2⟩ | rfl
    · rw [hθ', if_pos (by linarith), uIcc_of_ge (by linarith)] at hx
      rcases le_or_gt x (-(3 / 4)) with h | h
      · exact Or.inr (by rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith [hx.1]⟩)
      · exact Or.inl ⟨abs_le.2 ⟨h.le, by linarith [hx.2]⟩, Or.inl (hx.2.trans h2)⟩
    · rw [hθ', if_neg (by norm_num), uIcc_of_le (by norm_num)] at hx
      exact Or.inr (by rw [abs_of_pos (by linarith [hx.1])]; exact ⟨hx.1, by linarith [hx.2]⟩)
  set Z := (fun x => F.band F.μ (x, θ)) '' uIcc s r' ∪
    (fun x => F.band F.μ (r', x)) '' uIcc θ θ' with hZ
  have hZc : IsPreconnected Z := by
    refine IsPreconnected.union (F.band F.μ (r', θ)) ⟨r', right_mem_uIcc, rfl⟩
      ⟨θ, left_mem_uIcc, rfl⟩ ?_ ?_
    · exact isPreconnected_uIcc.image _ (hcont.comp (by fun_prop)).continuousOn
    · exact isPreconnected_uIcc.image _ (hcont.comp (by fun_prop)).continuousOn
  have hrad := hseg r' right_mem_uIcc
  have hZU : Z ⊆ U := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) hm <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    · refine D.band_notMem_families habs ?_ (hseg x hx).1 (hseg x hx).2 i hi
      rcases hθ with ⟨-, h⟩ | h
      exacts [Or.inl h, Or.inr (Or.inr h)]
    · rcases hvert x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact D.band_notMem_families h1 (h2.imp_right Or.inr) hrad.1 hrad.2 i hi
      · have hne : x ≠ 0 := fun h0 => by rw [h0, abs_zero] at h1; linarith
        obtain ⟨j, u, hu⟩ := mem_iUnion.1 hi
        obtain ⟨v, rfl⟩ := Circle.exp_surjective u
        have hband : ∀ (y : ℝ × ℝ), |y.2| < 1 → F.band j y = F.band F.μ (r', x) → j = F.μ :=
          fun y hy e => F.band_disjoint j F.μ y (r', x) hy h2 e
        fin_cases i
        · exact hrad.1 j (((F.isRadial F.μ).mem_iff j (r', x) h2).1 ⟨_, hu⟩)
        · change shiftedFamily F φ γ j _ = _ at hu
          rcases eq_or_ne j F.μ with rfl | hj
          · rw [shiftedFamily_self] at hu
            exact D.first.band_radius_notMem G hr k h1 h2 ⟨_, hu⟩
          · rw [shiftedFamily_exp φ γ hj] at hu
            exact hj (hband _ (((shiftHeight_spec φ).2.2 v).trans_lt (by norm_num)) hu)
        · change fractionalFamily F δ j _ = _ at hu
          rcases eq_or_ne j F.μ with rfl | hj
          · rw [fractionalFamily_self] at hu
            exact D.second.band_radius_notMem G hr k h1 h2 ⟨_, hu⟩
          · rw [fractionalFamily_exp δ hj] at hu
            exact hj (hband _ ((translateHeight_spec.2.2 v).trans_lt (by norm_num)) hu)
        · exact F.band_notMem_core h2 hne (mem_iUnion.2 ⟨j, _, hu⟩)
  have hs : F.band F.μ (s, θ) ∈ Z := Or.inl ⟨s, left_mem_uIcc, rfl⟩
  exact hZc.subset_connectedComponentIn hs hZU
    (show F.band F.μ (r', θ') ∈ Z from Or.inr ⟨θ', right_mem_uIcc, rfl⟩)

omit [RiemannSurface S] in
/-- **Beside the middle of the band** a domain that is zero at the far points is zero. -/
theorem band_eq_zero {f : S → ℤ}
    (hconst : ∀ u ∈ (⋃ i, circleSet (families F φ γ δ i))ᶜ,
      ∀ v ∈ connectedComponentIn (⋃ i, circleSet (families F φ γ δ i))ᶜ u, f v = f u)
    (hfar : ∀ u ∈ Q, f u = 0) {s θ : ℝ} (hθ : θ ∈ Icc (-(3 / 4)) (-(1 / 2)) ∨ θ = 3 / 4) {r : ℝ}
    (hr : r ∈ R) (k : ℤ) (hseg : ∀ x ∈ uIcc s (r + k * (2 * π)),
      (∀ i, x ∉ F.level F.μ i) ∧
        ∀ j, x ≠ b + slotLevel q ε j ∧ x ≠ b + c + slotLevel q ε j) :
    f (F.band F.μ (s, θ)) = 0 := by
  have h := D.band_mem_region G hθ hr k hseg
  rw [← hconst _ (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩) _ h]
  refine hfar _ ?_
  rw [(F.isBand F.μ).periodic_int]
  split_ifs
  exacts [(P.radii_far r hr).1, (P.radii_far r hr).2]

omit [RiemannSurface S] in
/-- **At the radius of the longitude** a domain that is zero at the far points is zero outside the
descent and at the end of the turn zone. -/
theorem band_radius_eq_zero {f : S → ℤ}
    (hconst : ∀ u ∈ (⋃ i, circleSet (families F φ γ δ i))ᶜ,
      ∀ v ∈ connectedComponentIn (⋃ i, circleSet (families F φ γ δ i))ᶜ u, f v = f u)
    (hfar : ∀ u ∈ Q, f u = 0) {θ : ℝ} (hθ : θ ∈ Icc (-(3 / 4)) (-(1 / 2)) ∨ θ = 3 / 4) :
    f (F.band F.μ (F.s₀, θ)) = 0 := by
  have hπ := Real.pi_pos
  have hη := G.pos
  set ζ := min η π / 2 with hζd
  have hζ : 0 < ζ ∧ ζ < η ∧ ζ < π := ⟨by positivity, by linarith [min_le_left η π, hζd],
    by linarith [min_le_right η π, hζd]⟩
  have hlev : ∀ i x, |x - F.s₀| < η → x ∉ F.level F.μ i := fun i x hx hm => by
    have := G.level i x hm 0
    rw [Int.cast_zero, zero_mul, add_zero] at this
    linarith
  obtain ⟨r, hr, k, hk⟩ := P.reach (F.s₀ - ζ)
    (fun i => hlev i _ (by rw [abs_lt]; constructor <;> linarith))
    (fun l hl => by
      rcases lt_trichotomy l 0 with h | h | h
      · have : (l : ℝ) ≤ -1 := by exact_mod_cast (show l ≤ -1 by omega)
        nlinarith
      · subst h; simp at hl; linarith
      · have : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
        nlinarith)
  set r' := r + k * (2 * π)
  have hlo : F.s₀ - 2 * π < r' := not_le.1 fun h =>
    (hk (F.s₀ - 2 * π) (mem_uIcc.2 (Or.inr ⟨h, by linarith⟩))).2 (-1) (by push_cast; ring)
  have hup : r' < F.s₀ := not_le.1 fun h =>
    (hk F.s₀ (mem_uIcc.2 (Or.inl ⟨by linarith, h⟩))).2 0 (by simp)
  have hlo' : F.s₀ - 2 * π + η ≤ r' := by
    have := G.le_abs_radius D.first.frame hr (k + 1)
    rw [abs_of_nonneg (by push_cast; linarith)] at this
    push_cast at this
    linarith
  refine D.band_eq_zero P G hconst hfar hθ hr k fun x hx => ?_
  rw [uIcc_of_ge (by linarith)] at hx
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases le_or_gt x (F.s₀ - ζ) with h | h
    · exact (hk x (mem_uIcc.2 (Or.inr ⟨hx.1, h⟩))).1 i
    · exact hlev i x (abs_lt.2 ⟨by linarith, by linarith [hx.2]⟩)
  · have key : ∀ b', b' = b ∨ b' = b + c → x ≠ b' + slotLevel q ε j := fun b' hb' he => by
      obtain ⟨l, h1, h2⟩ := D.slot_mem hb' j
      rw [← he] at h1 h2
      rcases le_or_gt 0 l with h | h
      · have : (0 : ℝ) ≤ l := by exact_mod_cast h
        nlinarith [hx.2]
      · have : (l : ℝ) ≤ -1 := by exact_mod_cast (show l ≤ -1 by omega)
        nlinarith [hx.1, D.lt_gap]
    exact ⟨key b (Or.inl rfl), key (b + c) (Or.inr rfl)⟩

omit [RiemannSurface S] in
/-- **A radius of the picture beside a point just above the slots**, with neither levels nor the
longitude nor slots between. -/
theorem exists_top_radius {s : ℝ} (hs : b + ε * q < s) (hsη : s < F.s₀ + η)
    (hsπ : s < F.s₀ + π) :
    ∃ r ∈ R, ∃ k : ℤ, ∀ x ∈ uIcc s (r + k * (2 * π)), (∀ i, x ∉ F.level F.μ i) ∧
      (∀ l : ℤ, x ≠ F.s₀ + l * (2 * π)) ∧
        ∀ j, x ≠ b + slotLevel q ε j ∧ x ≠ b + c + slotLevel q ε j := by
  have hπ := Real.pi_pos
  have hs₀ : F.s₀ < s := by
    nlinarith [D.radius_lt, D.neg, D.width_pos, (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  obtain ⟨r, hr, k, hk⟩ := P.reach s
    (fun i hm => by
      have := G.level i s hm 0
      rw [Int.cast_zero, zero_mul, add_zero, abs_of_pos (by linarith)] at this
      linarith)
    (fun l hl => by
      rcases le_or_gt l 0 with h | h
      · have : (l : ℝ) ≤ 0 := by exact_mod_cast h
        nlinarith
      · have : (1 : ℝ) ≤ l := by exact_mod_cast h
        nlinarith)
  set r' := r + k * (2 * π)
  have hlo : F.s₀ < r' := not_le.1 fun h =>
    (hk F.s₀ (mem_uIcc.2 (Or.inr ⟨h, hs₀.le⟩))).2 0 (by simp)
  have hup : r' < F.s₀ + 2 * π := not_le.1 fun h =>
    (hk (F.s₀ + 2 * π) (mem_uIcc.2 (Or.inl ⟨by linarith, h⟩))).2 1 (by simp)
  have hlo' : F.s₀ + η ≤ r' := by
    have := G.le_abs_radius D.first.frame hr k
    rw [abs_of_nonneg (by linarith)] at this
    linarith
  refine ⟨r, hr, k, fun x hx => ⟨(hk x hx).1, (hk x hx).2, ?_⟩⟩
  rw [uIcc_of_le (by linarith)] at hx
  exact D.top_ne_slot (by linarith [hx.1]) (by linarith [hx.2])

omit [RiemannSurface S] in
/-- **Just above the slots** a domain that is zero at the far points is zero there too. -/
theorem band_top_eq_zero {f : S → ℤ}
    (hconst : ∀ u ∈ (⋃ i, circleSet (families F φ γ δ i))ᶜ,
      ∀ v ∈ connectedComponentIn (⋃ i, circleSet (families F φ γ δ i))ᶜ u, f v = f u)
    (hfar : ∀ u ∈ Q, f u = 0) {s θ : ℝ} (hθ : θ ∈ Icc (-(3 / 4)) (-(1 / 2)) ∨ θ = 3 / 4)
    (hs : b + ε * q < s) (hsη : s < F.s₀ + η) (hsπ : s < F.s₀ + π) :
    f (F.band F.μ (s, θ)) = 0 := by
  obtain ⟨r, hr, k, hk⟩ := D.exists_top_radius P G hs hsη hsπ
  exact D.band_eq_zero P G hconst hfar hθ hr k fun x hx => ⟨(hk x hx).1, (hk x hx).2.2⟩

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
