import Canon.Knot.CobordismCategory
import Canon.Lemmas.Links3.Proofs.Knot.LinkCobordism
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.RegularTimes
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.TracedSlices
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.LinkFamilyNearby

/-!
# Isotopy classes of link cobordisms

Some proofs take a link cobordism to be any oriented surface in the slab `ℝ³ × [0, 1]` that is
neatly embedded and ends in the two links; the official ones are moreover cylinders on their links
near both ends. Every surface of the first kind can be straightened near the ends by an isotopy
that fixes the ends, so the two notions have the same classes under isotopy relative to the
boundary.

## Main results

* `Published3.Links.LinkCobordism.exists_isCollared_isIsotopicRelBoundary`: straightening.
* `Published3.Links.LinkCobordism.exists_toSlab_eq_iff`: the surfaces that are official cobordisms.
* `Published3.Links.LinkCobordism.bijective_toSlab`: the isotopy classes correspond.
* `Published3.Links.LinkCobordism.bijective_hom`: the morphisms of `Knot.LinkCob`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function
open Canon (SpaceTime tangentSpan)

namespace Published3.Links.LinkCobordism

section Straighten

variable {M₀ M₁ : Canon.Link} (T : Canon.LinkCobordism M₀ M₁)

/-- A surface in the slab has no critical point at an end. -/
theorem not_isCriticalPoint_of_end {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) :
    ∀ p ∈ T.carrier, p.2 = t₀ → ¬ T.IsCriticalPoint p := by
  rintro ⟨x, t⟩ hp rfl hc
  obtain ⟨M, hM⟩ : ∃ M, T.IsSliceAt t M := by
    rcases ht₀ with h | h
    · exact ⟨M₀, by rw [show t = 0 from h]; exact T.slice_zero⟩
    · exact ⟨M₁, by rw [show t = 1 from h]; exact T.slice_one⟩
  obtain ⟨i, s, rfl⟩ := M.exists_eq_curve (hM.1 ▸ hp : x ∈ M.image)
  obtain ⟨w, hw, hpos⟩ := hM.2 i s
  exact hw.ne' (hc.2 w (T.mem_tangentSpan_of_isPositiveFrame hpos).1)

/-- Near an end the slices of a surface in the slab are the members of a smooth family of closed
curves, which are embedded and disjoint also a little beyond the end. -/
theorem exists_family_at_end {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) :
    ∃ (n : ℕ) (K : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (ε : ℝ), 0 < ε ∧ ε ≤ 1 ∧
      (∀ i, ContDiff ℝ ∞ (uncurry (K i))) ∧ (∀ i u, Periodic (K i u) 1) ∧
      (∀ u, |u| < ε → (∀ i t, deriv (K i u) t ≠ 0) ∧
        ∀ i j s t, K i u s = K j u t → i = j ∧ ∃ k : ℤ, t = s + k) ∧
      ∀ u, |u| < ε → t₀ + u ∈ Icc (0 : ℝ) 1 →
        {x | (x, t₀ + u) ∈ T.carrier} = ⋃ i, range (K i u) := by
  obtain ⟨δ, hδ, hfam⟩ := T.exists_isSliceFamily_of_regular (t₀ := t₀)
    (by rcases ht₀ with rfl | rfl <;> simp) (not_isCriticalPoint_of_end T ht₀)
  set d := min δ 1 with hd
  have hd0 : 0 < d := lt_min hδ one_pos
  have hdδ : d ≤ δ := min_le_left _ _
  have hd1 : d ≤ 1 := min_le_right _ _
  obtain ⟨a, s₀, F, hs₀, hF, hts, hmem⟩ : ∃ (a s₀ : ℝ) (F : Canon.CurveFamily),
      s₀ ∈ Icc (0 : ℝ) 1 ∧ T.IsSliceFamily a (a + d) F ∧ a + s₀ * d = t₀ ∧
      ∀ u, |u| < d → t₀ + u ∈ Icc (0 : ℝ) 1 → s₀ + u / d ∈ Icc (0 : ℝ) 1 := by
    rcases ht₀ with rfl | rfl
    · obtain ⟨F, hF⟩ := hfam 0 (0 + d) (by linarith) fun t ht =>
        ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith [ht.1], by linarith [ht.2]⟩
      refine ⟨0, 0, F, by simp, hF, by simp, fun u hu h => ⟨?_, ?_⟩⟩
      · rw [zero_add]
        exact div_nonneg (by linarith [h.1]) hd0.le
      · rw [zero_add, div_le_one hd0]
        exact (le_abs_self u).trans hu.le
    · obtain ⟨F, hF⟩ := hfam (1 - d) (1 - d + d) (by linarith) fun t ht =>
        ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith [ht.1], by linarith [ht.2]⟩
      refine ⟨1 - d, 1, F, by simp, hF, by ring, fun u hu h => ⟨?_, ?_⟩⟩
      · have : -1 ≤ u / d := by
          rw [le_div_iff₀ hd0]
          linarith [neg_abs_le u]
        linarith
      · have : u / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [h.2]) hd0.le
        linarith
  let K : Fin F.numComponents → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun i u t =>
    !₂[(F.plane i (s₀ + u / d, t)).1, (F.plane i (s₀ + u / d, t)).2, F.height i (s₀ + u / d, t)]
  have hK : ∀ i, ContDiff ℝ ∞ (uncurry (K i)) := fun i => by
    have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => (s₀ + q.1 / d, q.2) :=
      (contDiff_const.add (contDiff_fst.div_const d)).prodMk contDiff_snd
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    · exact ((F.contDiff_plane i).comp hc).fst
    · exact ((F.contDiff_plane i).comp hc).snd
    · exact (F.contDiff_height i).comp hc
  have hper : ∀ i u, Periodic (K i u) 1 := fun i u t => by
    simp only [K, F.periodic_plane, F.periodic_height]
  have hK0 : ∀ i, K i 0 = (F.link hs₀).curve i := fun i => by
    funext t
    simp [K, Canon.CurveFamily.link]
  have hreg : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (K i u) t ≠ 0 :=
    eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      (Canon.continuous_deriv_family (hK i)).continuousAt.eventually_ne (by
        simp only [hK0]
        exact (F.link hs₀).deriv_ne_zero i t)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hreg.and ((F.link hs₀).eventually_eq_imp_of_family hK hper hK0))
  refine ⟨F.numComponents, K, min ε d, lt_min hε hd0, (min_le_right _ _).trans hd1, hK, hper,
    fun u hu => ?_, fun u hu h => ?_⟩
  · obtain ⟨h1, h2⟩ := hball (y := u) (by
      rw [Real.dist_eq, sub_zero]
      exact hu.trans_le (min_le_left _ _))
    refine ⟨fun i t => ?_, h2⟩
    rw [← Canon.periodic_one_fract (Canon.periodic_one_deriv (hper i u)) t]
    exact h1 i _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  · have hs := hmem u (hu.trans_le (min_le_right _ _)) h
    have e : a + (s₀ + u / d) * (a + d - a) = t₀ + u := by
      rw [add_sub_cancel_left, add_mul, div_mul_cancel₀ u hd0.ne', ← add_assoc, hts]
    have := (hF.2 _ hs).1
    rw [e] at this
    exact this

/-- A surface in the slab can be moved near one end, fixing both ends, so that it becomes a
cylinder there. -/
theorem exists_straight_end {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) :
    ∃ T' : Canon.LinkCobordism M₀ M₁, T.IsIsotopicRelBoundary T' ∧
      (∃ ε > 0, ∀ x t, |t - t₀| ≤ ε → t ∈ Icc (0 : ℝ) 1 →
        ((x, t) ∈ T'.carrier ↔ (x, t₀) ∈ T.carrier)) ∧
      ∀ x t, 1 / 3 ≤ |t - t₀| → ((x, t) ∈ T'.carrier ↔ (x, t) ∈ T.carrier) := by
  obtain ⟨n, K, ε, hε, hε1, hK, hper, hlink, hslice⟩ := exists_family_at_end T ht₀
  let χ : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by positivity, by linarith⟩
  let β : ContDiffBump (0 : ℝ) := ⟨ε / 6, ε / 3, by positivity, by linarith⟩
  let e : ℝ → ℝ → ℝ := fun v u => χ u * u * (1 - Real.smoothTransition v * β u)
  have hχ : ∀ u, |u| ≤ ε / 2 → χ u = 1 := fun u hu =>
    χ.one_of_mem_closedBall (by simpa [χ] using hu)
  have hβ1 : ∀ u, |u| ≤ ε / 6 → β u = 1 := fun u hu =>
    β.one_of_mem_closedBall (by simpa [β] using hu)
  have hβ0 : ∀ u, ε / 3 ≤ |u| → β u = 0 := fun u hu =>
    β.zero_of_le_dist (by simpa [β] using hu)
  have he : ∀ v u, |e v u| < ε := fun v u => by
    have h1 : |χ u * u| < ε := by
      rcases lt_or_ge |u| ε with h | h
      · rw [abs_mul, abs_of_nonneg χ.nonneg]
        exact (mul_le_of_le_one_left (abs_nonneg u) χ.le_one).trans_lt h
      · rw [χ.zero_of_le_dist (by simpa [χ] using h), zero_mul, abs_zero]
        exact hε
    have h2 : |1 - Real.smoothTransition v * β u| ≤ 1 := by
      have h3 := mul_nonneg (Real.smoothTransition.nonneg v) (β.nonneg (x := u))
      have h4 := mul_le_one₀ (Real.smoothTransition.le_one v) (β.nonneg (x := u)) β.le_one
      rw [abs_le]
      constructor <;> linarith
    show |χ u * u * _| < ε
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans_lt h1
  have hes : ContDiff ℝ ∞ fun q : ℝ × ℝ => e q.1 (q.2 - t₀) := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 - t₀ := contDiff_snd.sub contDiff_const
    exact ((χ.contDiff.comp h1).mul h1).mul (contDiff_const.sub
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (β.contDiff.comp h1)))
  let H : Fin n → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3) := fun i q =>
    K i (e q.1.1 (q.1.2 - t₀)) q.2
  have hH : ∀ i, ContDiff ℝ ∞ (H i) := fun i =>
    (hK i).comp ((hes.comp contDiff_fst).prodMk contDiff_snd)
  obtain ⟨F, hF, hG, h0, hsnd, hfix, hcar⟩ := Canon.LinkCobordism.exists_levelMotion hH
    (fun i p => hper i (e p.1 (p.2 - t₀))) (fun i p => (hlink _ (he p.1 (p.2 - t₀))).1 i)
    (fun i j p => (hlink _ (he p.1 (p.2 - t₀))).2 i j)
    (lam := fun _ => 1) contDiff_const fun _ => ⟨zero_le_one, le_rfl⟩
  have hfar : ∀ s x τ, 1 / 3 ≤ |τ - t₀| → F s (x, τ) = (x, τ) := fun s x τ hτ =>
    hfix s x τ (.inr fun i t u => by simp [H, e, hβ0 (τ - t₀) (by linarith)])
  have hnear : ∀ s x, F s (x, t₀) = (x, t₀) := fun s x =>
    hfix s x t₀ (.inr fun i t u => by simp [H, e])
  have hends : ∀ s x, F s (x, 0) = (x, 0) ∧ F s (x, 1) = (x, 1) := fun s x => by
    rcases ht₀ with rfl | rfl
    · exact ⟨hnear s x, hfar s x 1 (by norm_num)⟩
    · exact ⟨hfar s x 0 (by norm_num), hnear s x⟩
  have hsl : ∀ s p, (F s p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1 := fun s p => by rw [hsnd]
  refine ⟨_, T.isIsotopicRelBoundary_map F hF hG h0 hends hsl, ⟨ε / 6, by positivity,
    fun x t ht htI => ?_⟩, fun x t ht => ?_⟩
  · have ht' : |t - t₀| < ε := by linarith
    have hsl' := hslice (t - t₀) ht' (by rwa [add_sub_cancel])
    rw [add_sub_cancel] at hsl'
    have hsl₀ := hslice 0 (by simpa using hε)
      (by rw [add_zero]; rcases ht₀ with rfl | rfl <;> simp)
    rw [add_zero] at hsl₀
    have hmove : ∀ i s, F 1 (K i (t - t₀) s, t) = (K i 0 s, t) := fun i s => by
      have := hcar i t htI s
      simpa [H, e, hχ (t - t₀) (by linarith), hβ1 (t - t₀) ht] using this
    show (x, t) ∈ F 1 '' T.carrier ↔ x ∈ {x | (x, t₀) ∈ T.carrier}
    rw [hsl₀]
    constructor
    · rintro ⟨⟨y, τ⟩, hy, hyx⟩
      obtain rfl : τ = t := (hsnd 1 (y, τ)).symm.trans (congrArg Prod.snd hyx)
      have hy' : y ∈ ⋃ i, range (K i (τ - t₀)) := hsl' ▸ hy
      obtain ⟨i, s, rfl⟩ : ∃ i s, K i (τ - t₀) s = y := by simpa using hy'
      rw [hmove] at hyx
      exact mem_iUnion.2 ⟨i, s, congrArg Prod.fst hyx⟩
    · intro hx
      obtain ⟨i, s, rfl⟩ : ∃ i s, K i 0 s = x := by simpa using hx
      refine ⟨(K i (t - t₀) s, t), ?_, hmove i s⟩
      have : K i (t - t₀) s ∈ {x | (x, t) ∈ T.carrier} :=
        hsl' ▸ mem_iUnion.2 ⟨i, mem_range_self s⟩
      exact this
  · show (x, t) ∈ F 1 '' T.carrier ↔ _
    conv_lhs => rw [← hfar 1 x t ht]
    exact (F 1).injective.mem_set_image

/-- Every surface in the slab is isotopic relative to the boundary to one that is a cylinder on its
links near both ends. -/
theorem exists_isCollared_isIsotopicRelBoundary :
    ∃ T' : Canon.LinkCobordism M₀ M₁, T'.IsCollared ∧ T.IsIsotopicRelBoundary T' := by
  obtain ⟨T₁, h₁, ⟨a, ha, hnear₁⟩, -⟩ := exists_straight_end T (.inl rfl)
  obtain ⟨T₂, h₂, ⟨b, hb, hnear₂⟩, hfar₂⟩ := exists_straight_end T₁ (.inr rfl)
  refine ⟨T₂, ⟨min (min a b) (1 / 3), by positivity, fun x t => ⟨fun ht => ?_, fun ht => ?_⟩⟩,
    h₁.trans h₂⟩
  · have h3 := min_le_right (min a b) (1 / 3)
    have h4 := (min_le_left (min a b) (1 / 3)).trans (min_le_left a b)
    rw [hfar₂ x t (by rw [abs_sub_comm, abs_of_nonneg] <;> linarith [ht.2]),
      hnear₁ x t (by rw [sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])
        ⟨ht.1, by linarith [ht.2]⟩]
    exact Set.ext_iff.1 T.slice_zero.1 x
  · have h3 := min_le_right (min a b) (1 / 3)
    have h4 := (min_le_left (min a b) (1 / 3)).trans (min_le_right a b)
    rw [hnear₂ x t (by rw [abs_sub_comm, abs_of_nonneg] <;> linarith [ht.1, ht.2])
        ⟨by linarith [ht.1], ht.2⟩]
    exact Set.ext_iff.1 T₁.slice_one.1 x

end Straighten

variable {n₀ n₁ : ℕ}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The surfaces in the slab that are parts of official link cobordisms are those that are cylinders
on their links near both ends. -/
theorem exists_toSlab_eq_iff (T : Canon.LinkCobordism L₀.toPeriodOne L₁.toPeriodOne) :
    (∃ S : Knot.LinkCobordism L₀ L₁, S.toSlab = T) ↔ T.IsCollared :=
  ⟨by rintro ⟨S, rfl⟩; exact S.isCollared_toSlab, exists_toSlab_eq T⟩

/-- Two official link cobordisms are isotopic relative to the boundary exactly when their parts in
the slab are. -/
theorem isIsotopicRelBoundary_toSlab_iff (S S' : Knot.LinkCobordism L₀ L₁) :
    S.toSlab.IsIsotopicRelBoundary S'.toSlab ↔ S.IsotopicB S' := by
  rw [← isIsotopicRelCollars_toSlab_iff,
    Canon.LinkCobordism.isIsotopicRelCollars_iff_isIsotopicRelBoundary S.isCollared_toSlab
      S'.isCollared_toSlab]

/-- **Link cobordisms.** Cutting official link cobordisms to the slab gives a bijection between
their isotopy classes and the isotopy classes, relative to the boundary, of all oriented surfaces in
the slab between the two links. -/
theorem bijective_toSlab :
    Bijective (Quot.map Knot.LinkCobordism.toSlab
      fun _ _ h => Knot.LinkCobordism.isIsotopicRelBoundary_toSlab h :
        Quot (@Knot.LinkCobordism.IsotopicB _ _ L₀ L₁) →
          Quot (@Canon.LinkCobordism.IsIsotopicRelBoundary L₀.toPeriodOne L₁.toPeriodOne)) := by
  have heq : Equivalence (Canon.LinkCobordism.IsIsotopicRelBoundary
      (L₀ := L₀.toPeriodOne) (L₁ := L₁.toPeriodOne)) :=
    ⟨.refl, .symm, .trans⟩
  constructor
  · rintro ⟨S⟩ ⟨S'⟩ h
    exact Quot.sound ((isIsotopicRelBoundary_toSlab_iff S S').1
      (heq.eqvGen_iff.1 (Quot.eqvGen_exact h)))
  · rintro ⟨T⟩
    obtain ⟨T', hT', h⟩ := exists_isCollared_isIsotopicRelBoundary T
    obtain ⟨S, rfl⟩ := exists_toSlab_eq T' hT'
    exact ⟨Quot.mk _ S, (Quot.sound h).symm⟩

/-- **The category of link cobordisms.** Its morphisms are the isotopy classes, relative to the
boundary, of all oriented surfaces in the slab between the two links. -/
theorem bijective_hom (X Y : Knot.LinkCob) :
    Bijective (Quot.map Knot.LinkCobordism.toSlab
      fun _ _ h => Knot.LinkCobordism.isIsotopicRelBoundary_toSlab h : (X ⟶ Y) →
        Quot (@Canon.LinkCobordism.IsIsotopicRelBoundary X.2.toPeriodOne Y.2.toPeriodOne)) :=
  bijective_toSlab

end Published3.Links.LinkCobordism

end
